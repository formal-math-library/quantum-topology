import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.InfinityCat.RelativeLocalization.Opfibration

/-!
# Localization of an opfibration, and its base changes

Let `p : D ⥤ I` have strongly cocartesian lifts and let `W` be a stable class of vertical
morphisms.  The localization `E` of the nerve of `D` is a coCartesian fibration over the nerve of
`I` (Hinich, *Dwyer–Kan localization revisited*, 2.1.4); it is built from the comma category of
`p` over `I`, and so restricts along every functor `a : J ⥤ I`: the pullback of `E` to the nerve of `J` is
the localization of the nerve of `Comma p a` at the morphisms over equalities that are pushed
into `W`.

## Main definitions and results

* `InfinityCat.RelativeLocalization.commaMap`, `InfinityCat.RelativeLocalization.pushedAlong`.
* `InfinityCat.RelativeLocalization.isLocalizationAt_pushedAlong`, and over the pullback of the
  functors `InfinityCat.RelativeLocalization.isLocalizationAt_strictPullback`.
* `InfinityCat.RelativeLocalization.exists_localization_over`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat.RelativeLocalization

open Monadicity LocalizationExistence
open Export (relativeNerve)

variable {D I J : Type u} [SmallCategory D] [SmallCategory I] [SmallCategory J] {p : D ⥤ I}
  (a : J ⥤ I)

/-- The comma category over a functor, in the comma category over the identity. -/
@[simps]
def commaMap (p : D ⥤ I) (a : J ⥤ I) : Comma p a ⥤ Comma p (𝟭 I) where
  obj x := ⟨x.left, a.obj x.right, x.hom⟩
  map θ := { left := θ.left, right := a.map θ.right, w := θ.w }

/-- The morphisms of the comma category over an equality that are pushed into a class. -/
def pushedAlong (W : MorphismProperty D) (c : CocartesianLifts p) (a : J ⥤ I) :
    MorphismProperty (Comma p a) := fun x y θ =>
  (∃ h : x.right = y.right, θ.right = eqToHom h) ∧ W (c.push.map ((commaMap p a).map θ))

/-- The nerve of the comma category over a functor maps to the pullback of the relative nerve. -/
noncomputable def commaTotal :
    nerve (Comma p a) ⟶ (total (nerveMap.{u, u} a) (overNerves p) : SSet.{u}) :=
  totalLift (nerveMap.{u, u} (Comma.snd p a)) (nerveMap.{u, u} (commaMap p a) ≫ commaToRelative)
    rfl

/-- Chains in a comma category are equal when both components and their image over the base
are. -/
theorem commaAlong_ext {m : ℕ} {T T' : ComposableArrows (Comma p a) m}
    (hr : T ⋙ Comma.snd p a = T' ⋙ Comma.snd p a)
    (h : T ⋙ commaMap p a = T' ⋙ commaMap p a) : T = T' := by
  have key : ∀ (x y : Comma p a), x.right = y.right →
      (commaMap p a).obj x = (commaMap p a).obj y → x = y := by
    rintro ⟨l, r, f⟩ ⟨l', r', f'⟩ (rfl : r = r') h₂
    obtain ⟨rfl, -, hf⟩ := Comma.mk.inj h₂
    obtain rfl : f = f' := eq_of_heq hf
    rfl
  refine CategoryTheory.Functor.ext
    (fun i => key _ _ (Functor.congr_obj hr i) (Functor.congr_obj h i))
    fun i j g => CommaMorphism.ext ?_ ?_
  · have h' := congrArg CommaMorphism.left (Functor.congr_hom h g)
    simp only [Functor.comp_map, Comma.comp_left, Comma.eqToHom_left] at h' ⊢
    exact h'
  · simpa [Comma.eqToHom_right] using Functor.congr_hom hr g

/-- **The nerve of the comma category over a functor is the pullback of the relative nerve.** -/
theorem isIso_commaTotal : IsIso (commaTotal (p := p) a) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨n⟩
  rw [isIso_iff_bijective]
  refine ⟨fun T T' h => ?_, fun x => ?_⟩
  · refine commaAlong_ext a (congrArg (fun z => z.1.1) h) ?_
    exact (commaChain_commaToRelative _).symm.trans
      ((congrArg (fun z => commaChain (z.1.2)) h).trans (commaChain_commaToRelative _))
  · obtain ⟨⟨c, s⟩, hx⟩ := x
    let c' : ComposableArrows J n.len := c
    have hc : c' ⋙ a = s.chain := hx
    let S := commaChain s
    have key : ∀ {A A' B B' Z Z' : I} (hA : A = A') (hB : B = B') (g : A ⟶ B) (g' : A' ⟶ B')
        (f₀ : Z ⟶ A) (φ : Z ⟶ Z') (f₁ : Z' ⟶ B), g' = eqToHom hA.symm ≫ g ≫ eqToHom hB →
        φ ≫ f₁ = f₀ ≫ g → φ ≫ f₁ ≫ eqToHom hB = (f₀ ≫ eqToHom hA) ≫ g' := by
      rintro A A' B B' Z Z' rfl rfl g g' f₀ φ f₁ rfl h
      simpa using h
    let T : ComposableArrows (Comma p a) n.len :=
      { obj := fun i => ⟨(S.obj i).left, c'.obj i,
          (S.obj i).hom ≫ eqToHom (Functor.congr_obj hc i).symm⟩
        map := fun {i j} g =>
          { left := (S.map g).left
            right := c'.map g
            w := key (Functor.congr_obj hc i).symm (Functor.congr_obj hc j).symm (s.chain.map g)
              (a.map (c'.map g)) (S.obj i).hom (p.map (S.map g).left) (S.obj j).hom
              (Functor.congr_hom hc g) (S.map g).w }
        map_id := fun i => CommaMorphism.ext
          ((congrArg CommaMorphism.left (S.map_id i)).trans rfl) (c'.map_id i)
        map_comp := fun g g' => CommaMorphism.ext
          ((congrArg CommaMorphism.left (S.map_comp g g')).trans rfl) (c'.map_comp g g') }
    have hT : T ⋙ commaMap p a = S := by
      refine commaChain_ext (fun i => commaObj_ext rfl (Functor.congr_obj hc i) ?_) rfl hc
      exact ((congrArg (· ≫ (S.obj i).hom) (p.map_id _)).trans (Category.id_comp _)).trans
        ((Category.assoc _ _ _).trans ((congrArg ((S.obj i).hom ≫ ·)
          (eqToHom_trans _ _)).trans (Category.comp_id _))).symm
    refine ⟨T, Subtype.ext (Prod.ext rfl ?_)⟩
    exact (congrArg (fun z => commaToRelative.app (op n) z) hT).trans
      (commaToRelative_commaChain s)

/-- The pullback of a relative nerve is a pullback. -/
theorem isPullback_total {K : SSet.{u}} (b : K ⟶ nerve I) (F : I ⥤ SSet.{u}) :
    IsPullback (totalValue b F) (totalBase b F) (Export.relativeNerve.proj F) b := by
  refine IsPullback.of_forall_isPullback_app fun m => ?_
  rw [Limits.Types.isPullback_iff]
  exact ⟨congrArg (fun φ => φ.app m) (totalValue_proj b F),
    fun x y hxy => Subtype.ext (Prod.ext hxy.2 hxy.1),
    fun v w h => ⟨⟨(w, v), h.symm⟩, rfl, rfl⟩⟩

/-- A natural map of diagrams commutes with the inclusions of values. -/
theorem valueIncl_nerveMapNat {F G : I ⥤ SSet.{u}} (L : F ⟶ G) (i : I) :
    valueIncl F i ≫ nerveMapNat L = L.app i ≫ valueIncl G i := by
  refine hom_ext (b := SSet.const (objVertex i))
    ((Category.assoc _ _ _).trans ((congrArg (valueIncl _ i ≫ ·) (nerveMapNat_proj L)).trans
      (valueIncl_proj i))) (by rw [Category.assoc, valueIncl_proj, comp_const]) fun k x => ?_
  refine (Family.ofHom_nerveMapNat L _ (valueIncl_proj i) k x).trans ?_
  refine Eq.trans ?_ (Family.ofHom_comp _ (valueIncl_proj i) (L.app i) k x).symm
  have h : ∀ (F : I ⥤ SSet.{u}) (y : (F.obj i).obj (op k)),
      (Family.ofHom (valueIncl F i) (valueIncl_proj i)).val k y = y := fun F y =>
    congrArg (fun φ : Family _ F => φ.val k y) (constFamily F i).ofHom_toHom
  exact (congrArg ((L.app i).app (op k)) (h F x)).trans (h G _).symm

/-- The inclusion of a value in a pullback over a vertex. -/
noncomputable def fibreIncl {F : I ⥤ SSet.{u}} (j : J) :
    F.obj (a.obj j) ⟶ (total (nerveMap.{u, u} a) F : SSet.{u}) :=
  totalLift (SSet.const (objVertex j)) (valueIncl F (a.obj j))
    (by
      rw [valueIncl_proj, SSet.const_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl))

variable {W : MorphismProperty D} {c : CocartesianLifts p}

/-- An edge pushed into the class is an edge of a fibre that is pushed into the class. -/
theorem exists_fibre_of_pushedAlong (e : (nerve (Comma p a)) _⦋1⦌)
    (he : nerveEdges (pushedAlong W c a) e) :
    ∃ (j : J) (g : ((overNerves p).obj (a.obj j)) _⦋1⦌), pushedClass W c (a.obj j) g ∧
      (fibreIncl a j).app _ g = (commaTotal a).app _ e := by
  obtain ⟨⟨x, y, θ, rfl⟩⟩ : Nonempty (∃ (x y : Comma p a) (θ : x ⟶ y),
      e = ComposableArrows.mk₁ θ) :=
    ⟨⟨_, _, (show ComposableArrows (Comma p a) 1 from e).hom,
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm⟩⟩
  obtain ⟨⟨h, hθ⟩, hW'⟩ := he
  obtain ⟨l₀, r₀, f₀⟩ := x
  obtain ⟨l₁, r₁, f₁⟩ := y
  obtain rfl : r₀ = r₁ := h
  obtain ⟨θl, θr, w⟩ := θ
  obtain rfl : θr = 𝟙 r₀ := hθ
  have w' : p.map θl ≫ f₁ = f₀ :=
    w.trans (by rw [CategoryTheory.Functor.map_id, Category.comp_id])
  let g : ComposableArrows (CostructuredArrow p (a.obj r₀)) 1 := ComposableArrows.mk₁
    (CostructuredArrow.homMk θl w' : CostructuredArrow.mk f₀ ⟶ CostructuredArrow.mk f₁)
  have hmap : (commaMap p a).map ({ left := θl, right := 𝟙 r₀, w := w } :
      (⟨l₀, r₀, f₀⟩ : Comma p a) ⟶ ⟨l₁, r₀, f₁⟩) =
      (overInclusion p (a.obj r₀)).map g.hom :=
    CommaMorphism.ext rfl (a.map_id r₀)
  refine ⟨r₀, g, ?_, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change W (c.push.map _)
    rw [← hmap]
    exact hW'
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (valueIncl_overNerves (p := p) (a.obj r₀)) (op ⦋1⦌)) g).trans ?_
    refine congrArg (commaToRelative.app (op ⦋1⦌)) ?_
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact hmap.symm

/-- A vertical edge of the pullback comes from an edge pushed into the class. -/
theorem exists_pushedAlong_of_vertical
    (e : (total (nerveMap.{u, u} a) (overNerves p) : SSet.{u}) _⦋1⦌)
    (he : vertical (pushedClass W c) (nerveMap.{u, u} a) e) :
    ∃ b, nerveEdges (pushedAlong W c a) b ∧ (commaTotal a).app _ b = e := by
  have := isIso_commaTotal (p := p) a
  let T : ComposableArrows (Comma p a) 1 := (inv (commaTotal a)).app _ e
  have hT : (commaTotal a).app (op ⦋1⦌) T = e :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id (commaTotal a)) _) e
  obtain ⟨⟨v, hv⟩, hg⟩ := he
  let e' : (total (𝟙 (nerve I)) (overNerves p) : SSet.{u}) _⦋1⦌ :=
    ⟨((nerveMap.{u, u} a).app _ e.1.1, e.1.2), e.2⟩
  have he' : vertical (pushedClass W c) (𝟙 (nerve I)) e' :=
    ⟨⟨(nerveMap.{u, u} a).app _ v, (congrArg ((nerveMap.{u, u} a).app _) hv).trans
      (NatTrans.naturality_apply (nerveMap.{u, u} a) (SimplexCategory.σ 0).op v)⟩, hg⟩
  obtain ⟨i, g, hW', hgi⟩ := eq_valueIncl_of_vertical he'
  refine ⟨T, ⟨?_, ?_⟩, hT⟩
  · have hr : T ⋙ Comma.snd p a = (nerve J).σ 0 v := (congrArg (fun z => z.1.1) hT).trans hv
    let v' : ComposableArrows J 0 := v
    have hmap := Functor.congr_hom hr (homOfLE (zero_le_one (α := Fin 2)))
    have h0 : (T.obj 0).right = v'.obj 0 := Functor.congr_obj hr 0
    have h1 : (T.obj 1).right = v'.obj 0 := Functor.congr_obj hr 1
    refine ⟨h0.trans h1.symm, hmap.trans ?_⟩
    have key : ∀ {X Y Z : J} (hX : X = Y) (hZ : Y = Z) (g : Y ⟶ Y), g = 𝟙 Y →
        eqToHom hX ≫ g ≫ eqToHom hZ = eqToHom (hX.trans hZ) := by
      rintro X Y Z rfl rfl g rfl
      simp
    have hσ : ((nerve J).σ 0 v : ComposableArrows J 1).map (homOfLE (zero_le_one (α := Fin 2))) =
        𝟙 (v'.obj 0) := v'.map_id 0
    exact key h0 h1.symm _ hσ
  · have h : T ⋙ commaMap p a =
        (g : ComposableArrows (CostructuredArrow p i) 1) ⋙ overInclusion p i := by
      refine (commaChain_commaToRelative _).symm.trans
        (Eq.trans ?_ (commaChain_commaToRelative _))
      refine congrArg commaChain ?_
      refine (congrArg (fun z => z.1.2) hT).trans (hgi.symm.trans ?_)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (valueIncl_overNerves (p := p) i) _) g
    have key : ∀ (S S' : ComposableArrows (Comma p (𝟭 I)) 1), S = S' →
        W (c.push.map S'.hom) → W (c.push.map S.hom) := by
      rintro S S' rfl h
      exact h
    exact key _ _ h hW'

/-- The pullbacks of the map of relative nerves of localizations over the objects are
localizations. -/
theorem isLocalizationAt_pushedAlong (hW : IsStableVertical p W) {G : I ⥤ SSet.{u}}
    (L : overNerves p ⟶ G)
    (hL : ∀ i, Quasicategory (G.obj i) ∧ Mono (L.app i) ∧
      Function.Surjective ((L.app i).app (op ⦋0⦌)) ∧
        InvertsEdges (pushedClass W c i) (L.app i) ∧
          LiftsInverting (pushedClass W c i) (L.app i))
    {E' : SSet.{u}} (π : E' ⟶ relativeNerve G) (q' : E' ⟶ nerve J)
    (sq : IsPullback π q' (Export.relativeNerve.proj G) (nerveMap.{u, u} a))
    (L' : nerve (Comma p a) ⟶ E')
    (hπ : L' ≫ π = nerveMap.{u, u} (commaMap p a) ≫ commaToRelative ≫ nerveMapNat L)
    (hq' : L' ≫ q' = nerveMap.{u, u} (Comma.snd p a)) :
    IsLocalizationAt (nerveEdges (pushedAlong W c a)) L' := by
  have : ∀ i, Mono (L.app i) := fun i => (hL i).2.1
  have hq : ∀ i, Quasicategory (G.obj i) := fun i => (hL i).1
  have hin : InnerFibration (Export.relativeNerve.proj G) := innerFibration_proj G hq
  let b : nerve J ⟶ nerve I := nerveMap.{u, u} a
  have : InnerFibration (totalBase b G) :=
    ⟨MorphismProperty.of_isPullback (isPullback_total b G) hin.mem⟩
  have : Quasicategory (total b G : SSet.{u}) := quasicategory_of_innerFibration (totalBase b G)
  have := isIso_commaTotal (p := p) a
  let loc : nerve (Comma p a) ⟶ (total b G : SSet.{u}) := commaTotal a ≫ totalMap L b
  have hinv : InvertsEdges (nerveEdges (pushedAlong W c a)) loc := fun e he => by
    obtain ⟨j, g, hg, hge⟩ := exists_fibre_of_pushedAlong a e he
    have hinc : fibreIncl (F := overNerves p) a j ≫ totalMap L b =
        L.app (a.obj j) ≫ fibreIncl (F := G) a j :=
      total_hom_ext rfl (valueIncl_nerveMapNat L (a.obj j))
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hinc _) g
    rw [show loc.app _ e = (totalMap L b).app _ ((fibreIncl a j).app _ g) from
      congrArg ((totalMap L b).app _) hge.symm]
    exact h ▸ isInvertibleEdge_app (fibreIncl a j) ((hL _).2.2.2.1 g hg)
  have hlift : LiftsInverting (nerveEdges (pushedAlong W c a)) loc := by
    have h₁ := (liftsInverting_totalMap L (pushedClass_map c hW) (fun i => (hL i).2.2.2.2)
      (fun i => (hL i).2.2.1) b).of_isIso (inv (commaTotal a)) (𝟙 _) (i' := loc)
      (by rw [Category.comp_id, IsIso.inv_hom_id_assoc])
    intro E _ n u v huv hv
    refine h₁ E n u v huv fun k e he => hv k e ?_
    obtain ⟨e', he', rfl⟩ := he
    obtain ⟨x, hx, rfl⟩ := exists_pushedAlong_of_vertical a e' he'
    rw [show (inv (commaTotal a)).app _ ((commaTotal a).app _ x) = x from
      ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id (commaTotal a)) _) x]
    exact hx
  have hloc := isLocalizationAt_of_liftsInverting loc hinv hlift
  let φ := sq.isoIsPullback _ _ (isPullback_total b G)
  have e : L' = loc ≫ φ.inv := by
    refine sq.hom_ext ?_ ?_
    · rw [hπ, Category.assoc, IsPullback.isoIsPullback_inv_fst]
      rfl
    · rw [hq', Category.assoc, IsPullback.isoIsPullback_inv_snd]
      rfl
  rw [e]
  exact isLocalizationAt_comp_of_isEquivalence hloc (isEquivalence_of_isIso φ.inv)

/-- The objects of the comma category over a functor that lie at an equality: the pullback of
the two functors. -/
abbrev strictPullback {D I J : Type*} [Category D] [Category I] [Category J] (p : D ⥤ I)
    (a : J ⥤ I) : ObjectProperty (Comma p a) := fun x =>
  ∃ h : p.obj x.left = a.obj x.right, x.hom = eqToHom h

/-- The pullback lies over the base. -/
theorem strictPullback_fst {D I J : Type*} [Category D] [Category I] [Category J] (p : D ⥤ I)
    (a : J ⥤ I) :
    ((strictPullback p a).ι ⋙ Comma.fst p a) ⋙ p =
      ((strictPullback p a).ι ⋙ Comma.snd p a) ⋙ a := by
  refine CategoryTheory.Functor.ext (fun x => x.2.1) fun x y θ => ?_
  obtain ⟨hx, hx'⟩ := x.2
  obtain ⟨hy, hy'⟩ := y.2
  have h := θ.hom.w
  rw [hx', hy'] at h
  exact (by rw [← reassoc_of% h, eqToHom_trans, eqToHom_refl, Category.comp_id] :
    p.map θ.hom.left = eqToHom hx ≫ a.map θ.hom.right ≫ eqToHom hy.symm)

/-- The push of an object over a functor, in the pullback. -/
noncomputable def strictPush (c : CocartesianLifts p) :
    Comma p a ⥤ (strictPullback p a).FullSubcategory where
  obj x := ⟨⟨c.obj ((commaMap p a).obj x), x.right,
      eqToHom (c.obj_proj ((commaMap p a).obj x))⟩,
    c.obj_proj ((commaMap p a).obj x), rfl⟩
  map {x y} θ := ObjectProperty.homMk
    { left := c.push.map ((commaMap p a).map θ)
      right := θ.right
      w := by
        change p.map (c.mapLift ((commaMap p a).map θ)) ≫
            eqToHom (c.obj_proj ((commaMap p a).obj y)) =
          eqToHom (c.obj_proj ((commaMap p a).obj x)) ≫ a.map θ.right
        rw [IsHomLift.fac' p ((commaMap p a).map θ).right (c.mapLift ((commaMap p a).map θ))]
        have key : ∀ {A A' B B' : I} (h₁ : A = A') (h₂ : B' = B) (g : A' ⟶ B'),
            (eqToHom h₁ ≫ g ≫ eqToHom h₂) ≫ eqToHom h₂.symm = eqToHom h₁ ≫ g := by
          rintro A _ B _ rfl rfl g
          simp
        exact key _ _ _ }
  map_id x := ObjectProperty.hom_ext _ (CommaMorphism.ext
    ((congrArg c.push.map ((commaMap p a).map_id x)).trans (c.push.map_id _)) rfl)
  map_comp θ θ' := ObjectProperty.hom_ext _ (CommaMorphism.ext
    ((congrArg c.push.map ((commaMap p a).map_comp θ θ')).trans (c.push.map_comp _ _)) rfl)

/-- The vertical morphisms of the pullback in the class. -/
def strictClass {D I J : Type*} [Category D] [Category I] [Category J] {p : D ⥤ I}
    (a : J ⥤ I) (W : MorphismProperty D) :
    MorphismProperty (strictPullback p a).FullSubcategory := fun x y θ =>
  (∃ h : x.obj.right = y.obj.right, θ.hom.right = eqToHom h) ∧ W θ.hom.left

/-- An isomorphism over an equality is in a stable class. -/
theorem mem_of_map_eq (hW : IsStableVertical p W) {x y : D} (f : x ⟶ y) [IsIso f]
    (h : p.obj x = p.obj y) (hf : p.map f = eqToHom h) : W f :=
  hW.iso f (IsHomLift.of_fac p (𝟙 (p.obj x)) f rfl h.symm (by rw [hf]; simp))

/-- The lift at an object over an equality is in the class, and so is its inverse. -/
theorem mem_lift_of_eq (c : CocartesianLifts p) (hW : IsStableVertical p W) (y : Comma p (𝟭 I))
    (h : p.obj y.left = y.right) (hy : y.hom = eqToHom h) :
    ∃ _ : IsIso (c.lift y), W (c.lift y) ∧ W (inv (c.lift y)) := by
  obtain ⟨l, r, f⟩ := y
  obtain rfl : p.obj l = r := h
  obtain rfl : f = 𝟙 (p.obj l) := hy
  let y : Comma p (𝟭 I) := ⟨l, p.obj l, 𝟙 (p.obj l)⟩
  have hc : p.IsStronglyCocartesian (𝟙 (p.obj l)) (c.lift y) := c.cocartesian y
  have := hc.toIsHomLift
  have : IsIso (c.lift y) :=
    Functor.IsStronglyCocartesian.isIso_of_base_isIso p (𝟙 (p.obj l)) (c.lift y)
  have hmap : p.map (c.lift y) = eqToHom (c.obj_proj y).symm := by
    rw [IsHomLift.fac' p (𝟙 (p.obj l)) (c.lift y)]
    simp
  refine ⟨this, mem_of_map_eq hW _ _ hmap, mem_of_map_eq hW _ (c.obj_proj y) ?_⟩
  rw [Functor.map_inv]
  refine IsIso.inv_eq_of_hom_inv_id ?_
  rw [hmap]
  simp

/-- The lift at the objects of the pullback, as a transformation. -/
noncomputable def strictUnit (c : CocartesianLifts p) :
    𝟭 (strictPullback p a).FullSubcategory ⟶ (strictPullback p a).ι ⋙ strictPush a c where
  app x := ObjectProperty.homMk
    { left := c.lift ((commaMap p a).obj x.obj)
      right := 𝟙 x.obj.right
      w := by
        change p.map (c.lift _) ≫ eqToHom (c.obj_proj ((commaMap p a).obj x.obj)) =
          x.obj.hom ≫ a.map (𝟙 _)
        rw [IsHomLift.fac' p ((commaMap p a).obj x.obj).hom (c.lift ((commaMap p a).obj x.obj))]
        simp
        exact (Category.assoc _ _ _).trans
          ((congrArg (x.obj.hom ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)) }
  naturality x y θ := ObjectProperty.hom_ext _ (CommaMorphism.ext
    (c.lift_mapLift ((commaMap p a).map θ.hom)).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The lift at the objects over a functor, as a transformation. -/
noncomputable def strictCounit (c : CocartesianLifts p) :
    𝟭 (Comma p a) ⟶ strictPush a c ⋙ (strictPullback p a).ι where
  app x :=
    { left := c.lift ((commaMap p a).obj x)
      right := 𝟙 x.right
      w := by
        change p.map (c.lift _) ≫ eqToHom (c.obj_proj ((commaMap p a).obj x)) =
          x.hom ≫ a.map (𝟙 _)
        rw [IsHomLift.fac' p ((commaMap p a).obj x).hom (c.lift ((commaMap p a).obj x))]
        simp
        exact (Category.assoc _ _ _).trans
          ((congrArg (x.hom ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)) }
  naturality x y θ := CommaMorphism.ext
    (c.lift_mapLift ((commaMap p a).map θ)).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- **The pullback of an opfibration is localized to the base change of its localization.** -/
theorem isLocalizationAt_strictPullback (c : CocartesianLifts p) (hW : IsStableVertical p W)
    {E : SSet.{u}} [Quasicategory E] {L : nerve (Comma p a) ⟶ E}
    (hL : IsLocalizationAt (nerveEdges (pushedAlong W c a)) L) :
    IsLocalizationAt (nerveEdges (strictClass a W))
      (nerveMap.{u, u} (strictPullback p a).ι ≫ L) := by
  refine isLocalizationAt_nerveMap_comp_of_deformation hL _ (strictPush a c)
    (fun x y θ hθ => ⟨hθ.1, ?_⟩) (fun x y θ hθ => hθ)
    (strictUnit a c)
    (fun x => ⟨⟨rfl, rfl⟩,
      (mem_lift_of_eq c hW ((commaMap p a).obj x.obj) x.2.choose x.2.choose_spec).choose_spec.1⟩)
    (strictCounit a c)
    fun x => ⟨⟨rfl, rfl⟩, ?_⟩
  · obtain ⟨_, -, hx⟩ := mem_lift_of_eq c hW ((commaMap p a).obj x.obj) x.2.choose
      x.2.choose_spec
    obtain ⟨_, hy, -⟩ := mem_lift_of_eq c hW ((commaMap p a).obj y.obj) y.2.choose
      y.2.choose_spec
    change W (c.mapLift ((commaMap p a).map θ.hom))
    rw [show c.mapLift ((commaMap p a).map θ.hom) = inv (c.lift ((commaMap p a).obj x.obj)) ≫
      θ.hom.left ≫ c.lift ((commaMap p a).obj y.obj) by
        rw [IsIso.eq_inv_comp]; exact c.lift_mapLift _]
    exact hW.comp _ _ hx (hW.comp _ _ hθ.2 hy)
  · change W (c.mapLift ((commaMap p a).map ((strictCounit a c).app x)))
    let z := (commaMap p a).obj ((strictPush a c).obj x).obj
    obtain ⟨_, hy, -⟩ := mem_lift_of_eq c hW z (c.obj_proj ((commaMap p a).obj x)) rfl
    have hcc := c.cocartesian ((commaMap p a).obj x)
    have hm : p.IsHomLift (a.map (𝟙 x.right))
        (c.mapLift ((commaMap p a).map ((strictCounit a c).app x))) :=
      inferInstanceAs (p.IsHomLift ((commaMap p a).map ((strictCounit a c).app x)).right
        (c.mapLift _))
    have hl : p.IsHomLift (a.map (𝟙 x.right)) (c.lift z) := by
      refine IsHomLift.of_fac p _ _ (c.obj_proj _) (c.obj_proj z) ?_
      rw [IsHomLift.fac' p z.hom (c.lift z)]
      have key : ∀ {A B C G H P : I} (h₁ : A = B) (h₂ : B = C) (h₃ : C = G) (h₄ : G = H)
          (h₅ : H = P) (h : A = P), eqToHom h =
            eqToHom h₁ ≫ (eqToHom h₂ ≫ eqToHom h₃ ≫ eqToHom h₄) ≫ eqToHom h₅ := by
        rintro A _ _ _ _ _ rfl rfl rfl rfl rfl h
        simp
      refine (a.map_id _).trans ((eqToHom_refl _ rfl).symm.trans ?_)
      exact key _ _ (c.obj_proj ((commaMap p a).obj x)) _ _ _
    rwa [show c.mapLift ((commaMap p a).map ((strictCounit a c).app x)) = c.lift z from
      @Functor.IsStronglyCocartesian.ext _ _ _ _ p _ _ _ _ _ (c.lift ((commaMap p a).obj x)) hcc
        _ _ (a.map (𝟙 x.right)) _ _ hm hl (c.lift_mapLift _)]

/-- The push of an included morphism is in the class exactly when the morphism is. -/
theorem pushedAlong_include (c : CocartesianLifts p) (hW : IsStableVertical p W) ⦃a b : D⦄ (f : a ⟶ b) (hf : W f) :
    pushedAlong W c (𝟭 I) ((CocartesianLifts.include_ p).map f) := by
  have := hW.vertical f hf
  have h : p.obj a = p.obj b := (IsHomLift.codomain_eq p (𝟙 (p.obj a)) f).symm
  refine ⟨⟨h, ?_⟩, ?_⟩
  · change p.map f = eqToHom h
    rw [IsHomLift.fac' p (𝟙 (p.obj a)) f]
    simp
  · change W (c.mapLift ((CocartesianLifts.include_ p).map f))
    have e : c.mapLift ((CocartesianLifts.include_ p).map f) =
        inv (c.lift ((CocartesianLifts.include_ p).obj a)) ≫ f ≫
          c.lift ((CocartesianLifts.include_ p).obj b) := by
      rw [IsIso.eq_inv_comp, c.lift_mapLift]
      rfl
    rw [e]
    have := c.isIso_lift_include a
    have := c.isIso_lift_include b
    refine hW.comp _ _ (hW.iso (inv (c.lift ((CocartesianLifts.include_ p).obj a))) ?_)
      (hW.comp f (c.lift ((CocartesianLifts.include_ p).obj b)) hf
        (hW.iso (c.lift ((CocartesianLifts.include_ p).obj b)) (c.isHomLift_lift_include b)))
    have := c.isHomLift_lift_include a
    rw [show p.obj (c.obj ((CocartesianLifts.include_ p).obj a)) = p.obj a from c.obj_proj _]
    infer_instance

/-- The nerve of `D`, included in the comma category, followed by the map of relative nerves of
localizations over the objects, is the localization at the class. -/
theorem isLocalizationAt_include_localization {W : MorphismProperty D} (c : CocartesianLifts p)
    (hW : IsStableVertical p W) {G : I ⥤ SSet.{u}} (L : overNerves p ⟶ G)
    (hL : ∀ i, Quasicategory (G.obj i) ∧ Mono (L.app i) ∧
      Function.Surjective ((L.app i).app (op ⦋0⦌)) ∧
        InvertsEdges (pushedClass W c i) (L.app i) ∧
          LiftsInverting (pushedClass W c i) (L.app i)) :
    IsLocalizationAt (nerveEdges W)
      (nerveMap.{u, u} (CocartesianLifts.include_ p) ≫ commaToRelative ≫ nerveMapNat L) := by
  have := innerFibration_proj G fun i => (hL i).1
  have : Quasicategory (relativeNerve G) :=
    quasicategory_of_innerFibration (Export.relativeNerve.proj G)
  have : IsIso (nerveMap.{u, u} (𝟭 I)) := inferInstanceAs (IsIso (𝟙 (nerve I)))
  have hLq : (commaToRelative ≫ nerveMapNat L) ≫ Export.relativeNerve.proj G = commaProj p := by
    rw [Category.assoc, nerveMapNat_proj, Family.toHom_proj]
  have hloc : IsLocalizationAt (nerveEdges (pushedAlong W c (𝟭 I)))
      (commaToRelative ≫ nerveMapNat L) :=
    isLocalizationAt_pushedAlong (𝟭 I) hW L hL (𝟙 _) (Export.relativeNerve.proj G)
      (IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩)
      (commaToRelative ≫ nerveMapNat L) rfl hLq
  refine isLocalizationAt_nerveMap_comp_of_deformation
    hloc (CocartesianLifts.include_ p) c.push
    (fun a b f hf => pushedAlong_include c hW f hf) (fun a b f hf => hf.2) c.unitTrans
    (fun d => @IsStableVertical.iso _ _ _ _ _ _ hW _ _ _ (c.isIso_lift_include d)
      (c.isHomLift_lift_include d)) c.counitTrans fun x => ?_
  refine ⟨⟨(c.obj_proj x).symm, rfl⟩, ?_⟩
  change W (c.mapLift (c.counitTrans.app x))
  have e₁ : c.mapLift (c.counitTrans.app x) =
      c.lift ((CocartesianLifts.include_ p).obj (c.obj x)) := by
    have hl : p.IsHomLift (eqToHom (c.obj_proj x).symm)
        (c.lift ((CocartesianLifts.include_ p).obj (c.obj x))) := by
      have := c.isHomLift_lift_include (c.obj x)
      exact IsHomLift.of_fac p _ _ (c.obj_proj x) (c.obj_proj _) (by
        rw [IsHomLift.fac' p (𝟙 (p.obj (c.obj x))) (c.lift _)]
        simp
        exact (eqToHom_trans _ _).symm)
    have hm : p.IsHomLift (eqToHom (c.obj_proj x).symm) (c.mapLift (c.counitTrans.app x)) :=
      inferInstanceAs (p.IsHomLift (c.counitTrans.app x).right _)
    exact @Functor.IsStronglyCocartesian.ext _ _ _ _ p _ _ _ _ x.hom (c.lift x) (c.cocartesian x)
      _ _ (eqToHom (c.obj_proj x).symm) _ _ hm hl (c.lift_mapLift _)
  rw [e₁]
  have := c.isIso_lift_include (c.obj x)
  exact hW.iso (c.lift _) (c.isHomLift_lift_include (c.obj x))

/-- **Localization of an opfibration at vertical morphisms.** -/
theorem exists_localization_over (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    {W : MorphismProperty D} (hW : IsStableVertical p W) {S : SSet.{u}} (e : nerve I ⟶ S)
    [IsIso e] :
    ∃ (E : SSet.{u}) (L : nerve D ⟶ E) (q : E ⟶ S), Quasicategory E ∧
      IsCoCartesianFibration q ∧ L ≫ q = nerveMap.{u, u} p ≫ e ∧
        IsLocalizationAt (nerveEdges W) L := by
  obtain ⟨c⟩ := CocartesianLifts.nonempty p hp
  obtain ⟨G, L, hL⟩ := exists_functorialLocalization (pushedClass W c) (pushedClass_map c hW)
  have hq : ∀ i, Quasicategory (G.obj i) := fun i => (hL i).1
  have : InnerFibration (Export.relativeNerve.proj G) := innerFibration_proj G hq
  exact ⟨relativeNerve G,
    nerveMap.{u, u} (CocartesianLifts.include_ p) ≫ commaToRelative ≫ nerveMapNat L,
    Export.relativeNerve.proj G ≫ e, quasicategory_of_innerFibration (Export.relativeNerve.proj G),
    isCoCartesianFibration_proj_comp hq e, rfl, isLocalizationAt_include_localization c hW L hL⟩

end InfinityCat.RelativeLocalization
