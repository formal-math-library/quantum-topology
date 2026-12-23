import Canon.Lemmas.InfinityCat.CoCartesianChange
import Canon.Lemmas.InfinityCat.KanExtension.SplitLegs
import Canon.Lemmas.LanglandsSpectral.HK.Family.LastVertexExtension

/-!
# Extensions from a point and the objects away from it

Let `o` be an object of a category to which there is at most one arrow from every object.  Suppose
that the arrows from an object over `o` to the objects away from `o`, those without arrows to `o`,
factor uniquely through one of finitely many legs, and that these legs and the arrow to `o` split
the fibres of a coCartesian fibration.  Then maps over the base that send the legs and the arrows to
`o` to coCartesian edges extend from the objects away from `o` and the object `o` itself.

The extension is a right Kan extension on the category with a later copy of `o`, to which the
objects away from `o` have no arrows.

## Main definitions and results

* `InfinityCat.KanExtension.LaterCopy`
* `InfinityCat.KanExtension.exists_extension_of_awayFrom`
-/

universe u

open CategoryTheory Simplicial SSet Opposite Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.KanExtension

variable {G : Type u} [Category.{0} G]

/-- The objects without arrows to `o`. -/
abbrev AwayFrom (o : G) : G → Prop := fun x => IsEmpty (x ⟶ o)

/-- All objects at time `0` and `o` at time `1`. -/
def laterCopy (o : G) : ObjectProperty (G × Fin 2) := fun x => x.2 = 1 → x.1 = o

/-- The category with a later copy of the object `o`. -/
abbrev LaterCopy (o : G) : Type u := (laterCopy o).FullSubcategory

namespace LaterCopy

variable {o : G}

/-- The projection to the category. -/
def proj (o : G) : LaterCopy o ⥤ G := (laterCopy o).ι ⋙ CategoryTheory.Prod.fst _ _

/-- The inclusion at time `0`. -/
def incl (o : G) : G ⥤ LaterCopy o :=
  (laterCopy o).lift (Functor.prod' (𝟭 G) ((Functor.const _).obj 0))
    fun _ h => absurd h (show (0 : Fin 2) ≠ 1 by decide)

/-- The later copy of `o`. -/
def last (o : G) : LaterCopy o := ⟨(o, 1), fun _ => rfl⟩

/-- The objects away from `o` and the later copy of `o`. -/
def IsGiven (q : LaterCopy o) : Prop := AwayFrom o q.obj.1 ∨ q.obj.2 = 1

theorem eq_last {q : LaterCopy o} (h : q.obj.2 = 1) : q = last o :=
  ObjectProperty.FullSubcategory.ext (Prod.ext (q.property h) h)

theorem time_eq_zero {q : LaterCopy o} (h : AwayFrom o q.obj.1) : q.obj.2 = 0 := by
  have key : ∀ t : Fin 2, t ≠ 1 → t = 0 := by decide
  refine key _ fun h' => ?_
  rw [eq_last h'] at h
  exact h.elim (𝟙 o)

/-- There is at most one arrow to the later copy of `o`. -/
theorem hom_ext (ho : ∀ x : G, Subsingleton (x ⟶ o)) {q : LaterCopy o} (f g : q ⟶ last o) :
    f = g :=
  ObjectProperty.hom_ext _ (Prod.ext ((ho _).elim _ _) (Subsingleton.elim _ _))

variable {I : Type} {c : ∀ x : G, (x ⟶ o) → I → G} (a : ∀ x g i, x ⟶ c x g i)

/-- The targets of the legs. -/
def target (x : G) (g : x ⟶ o) (i : Option I) : LaterCopy o :=
  ⟨(i.elim o (c x g), i.elim 1 fun _ => 0), fun h => by
    cases i
    · rfl
    · exact absurd h (show (0 : Fin 2) ≠ 1 by decide)⟩

/-- An object that is not given has an arrow to `o`. -/
def toPoint {q : LaterCopy o} (hq : ¬ IsGiven q) : q.obj.1 ⟶ o :=
  (not_isEmpty_iff.1 (not_or.1 hq).1).some

/-- The legs of an object that is not given. -/
def leg (q : LaterCopy o) (hq : ¬ IsGiven q) (i : Option I) :
    q ⟶ target (c := c) q.obj.1 (toPoint hq) i :=
  ObjectProperty.homMk (addLeg (toPoint hq) (a _ _) i, homOfLE (by
    have key : ∀ s t : Fin 2, s ≠ 1 → s ≤ t := by decide
    exact key _ _ (not_or.1 hq).2))

theorem proj_leg {q : LaterCopy o} (hq : ¬ IsGiven q) (i : Option I) :
    (nerveMap (proj o)).app (op ⦋1⦌) (ComposableArrows.mk₁ (leg a q hq i)) =
      ComposableArrows.mk₁ (addLeg (toPoint hq) (a _ (toPoint hq)) i) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem areLegs (ho : ∀ x : G, Subsingleton (x ⟶ o))
    (ha : ∀ x g, AreLegs (AwayFrom o) (a x g)) (q : LaterCopy o) (hq : ¬ IsGiven q) :
    AreLegs IsGiven (leg a q hq) where
  mem i := by
    cases i
    · exact Or.inr rfl
    · exact Or.inl ((ha _ _).mem _)
  existsUnique {y} hy f := by
    by_cases h : y.obj.2 = 1
    · obtain rfl := eq_last h
      refine ⟨⟨none, 𝟙 _⟩, hom_ext ho _ _, ?_⟩
      rintro ⟨_ | i, k⟩ -
      · exact congrArg (Sigma.mk none) (hom_ext ho _ _)
      · exact ((ha _ _).mem i).elim k.hom.1
    · have hy := hy.resolve_right h
      obtain ⟨⟨i, k⟩, hk, hu⟩ := (ha _ (toPoint hq)).existsUnique hy f.hom.1
      refine ⟨⟨some i, ObjectProperty.homMk (k, homOfLE (Fin.zero_le _))⟩,
        ObjectProperty.hom_ext _ (Prod.ext hk (Subsingleton.elim _ _)), ?_⟩
      rintro ⟨_ | j, k'⟩ hk'
      · exact absurd (leOfHom k'.hom.2) (by
          rw [time_eq_zero hy]
          exact (by decide : ¬ (1 : Fin 2) ≤ 0))
      · have h' := hu ⟨j, k'.hom.1⟩ (congrArg (fun φ => φ.hom.1) hk')
        obtain rfl : j = i := congrArg Sigma.fst h'
        exact congrArg (Sigma.mk (some j)) (ObjectProperty.hom_ext _
          (Prod.ext (eq_of_heq (Sigma.ext_iff.1 h').2) (Subsingleton.elim _ _)))

/-- Maps that send the legs to coCartesian edges extend stably from the given objects. -/
theorem isStablyExtendable {X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) (ho : ∀ x : G, Subsingleton (x ⟶ o))
    (ha : ∀ x g, AreLegs (AwayFrom o) (a x g)) {v : nerve G ⟶ S}
    (hs : ∀ x g, SplitFibre p v (addLeg g (a x g))) :
    IsStablyExtendable p (chainsIn (opClass (IsGiven (o := o))))
      {e | ∃ q hq i, e = ComposableArrows.mk₁ (leg a q hq i)} (nerveMap (proj o) ≫ v) :=
  isStablyExtendable_of_legs hp (areLegs a ho ha) fun q hq => by
    obtain ⟨F, hF, hE⟩ := hs q.obj.1 (toPoint hq)
    refine ⟨F, fun i => ?_, hE⟩
    obtain ⟨h, hh, h₀, h₁⟩ := hF i
    refine ⟨h, (congrArg (fun e => IsCoCartesianTransformation p e h) ?_).mpr hh, h₀, h₁⟩
    exact congrArg (v.app (op ⦋1⦌)) (proj_leg a hq i)

/-- A chain of given objects is a chain of objects away from `o` or stays at the later copy. -/
theorem chain_cases (ho : ∀ x : G, Subsingleton (x ⟶ o)) {T : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    {x : (nerve (LaterCopy o)).obj d} (hx : x ∈ (chainsIn (opClass (IsGiven (o := o)))).obj d)
    (t : T.obj d) : (nerveMap (proj o)).app d x ∈ (chainsIn (opClass (AwayFrom o))).obj d ∨
      (SSet.const (nerveEquiv.symm (last o)) : T ⟶ _).app d t = x := by
  let c : ComposableArrows (LaterCopy o) d.unop.len := x
  by_cases h : (c.obj 0).obj.2 = 1
  · refine Or.inr ?_
    have hc : ∀ i, last o = c.obj i := fun i => (eq_last (le_antisymm (Fin.le_last _) (by
      rw [← h]
      exact leOfHom (c.map (homOfLE (Fin.zero_le i))).hom.2))).symm
    exact CategoryTheory.Functor.ext hc fun i j f => hom_ext ho _ _
  · refine Or.inl fun i => (hx i).resolve_right fun h' => ?_
    exact ((hx 0).resolve_right h).elim
      ((c.map (homOfLE (Fin.zero_le i))).hom.1 ≫ eqToHom ((c.obj i).property h'))

/-- The arrow from `o` to its later copy, as a map of the interval. -/
def arrow (o : G) : (Δ[1] : SSet.{u}) ⟶ nerve (LaterCopy o) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (X₀ := (incl o).obj o) (X₁ := last o)
    (ObjectProperty.homMk (𝟙 o, homOfLE (Fin.zero_le _))))

theorem not_isGiven_incl {x : G} (g : x ⟶ o) : ¬ IsGiven ((incl o).obj x) :=
  not_or.2 ⟨fun h => h.elim g, show (0 : Fin 2) ≠ 1 by decide⟩

theorem arrow_app (ho : ∀ x : G, Subsingleton (x ⟶ o)) (hq : ¬ IsGiven ((incl o).obj o)) :
    (arrow o).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _)) =
      ComposableArrows.mk₁ (leg a _ hq none) :=
  (show (arrow o).app (op ⦋1⦌) _ = SSet.yonedaEquiv (arrow o) from rfl).trans
    ((Equiv.apply_symm_apply SSet.yonedaEquiv _).trans
      (congrArg (ComposableArrows.mk₁ (X₁ := last o)) (hom_ext ho _ _)))

theorem const_zero_arrow {T : SSet.{u}} :
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : T ⟶ Δ[1]) ≫ arrow o =
      SSet.const (nerveEquiv.symm ((incl o).obj o)) :=
  (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

theorem const_one_arrow {T : SSet.{u}} :
    (SSet.const (stdSimplex.obj₀Equiv.symm 1) : T ⟶ Δ[1]) ≫ arrow o =
      SSet.const (nerveEquiv.symm (last o)) :=
  (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

theorem arrow_proj : arrow o ≫ nerveMap (proj o) = SSet.const (nerveEquiv.symm o) := by
  refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
    ((congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_))
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Values on the objects away from `o` and at `o`, relative to a part of the parameters, give
values on the given objects of the category with a later copy. -/
theorem exists_given (ho : ∀ x : G, Subsingleton (x ⟶ o)) {X S T : SSet.{u}} {p : X ⟶ S}
    {R : T.Subcomplex} {w : nerve G ⊗ T ⟶ S}
    (f : ((chainsIn (opClass (AwayFrom o))).unionProd R : SSet.{u}) ⟶ X)
    (hf : f ≫ p = Subcomplex.ι _ ≫ w) (y : T ⟶ X)
    (hy : y ≫ p = lift (SSet.const (nerveEquiv.symm o)) (𝟙 T) ≫ w)
    (hyf : ∀ (d : SimplexCategoryᵒᵖ) (t : T.obj d)
      (ht : ((SSet.const (nerveEquiv.symm o) : T ⟶ nerve G).app d t, t) ∈
        ((chainsIn (opClass (AwayFrom o))).unionProd R).obj d), y.app d t = f.app d ⟨_, ht⟩) :
    ∃ f' : ((chainsIn (opClass (IsGiven (o := o)))).unionProd R : SSet.{u}) ⟶ X,
      f' ≫ p = Subcomplex.ι _ ≫ nerveMap (proj o) ▷ T ≫ w ∧
      (∀ (d : SimplexCategoryᵒᵖ) (x : (nerve (LaterCopy o) ⊗ T).obj d) (hx) (hx'),
        f'.app d ⟨x, hx⟩ = f.app d ⟨((nerveMap (proj o)).app d x.1, x.2), hx'⟩) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (t : T.obj d) (hx),
        f'.app d ⟨((SSet.const (nerveEquiv.symm (last o)) : T ⟶ _).app d t, t), hx⟩ =
          y.app d t := by
  let N := (chainsIn (opClass (AwayFrom o))).unionProd R
  let π : nerve (LaterCopy o) ⊗ T ⟶ nerve G ⊗ T := nerveMap (proj o) ▷ T
  let φ : T ⟶ nerve (LaterCopy o) ⊗ T := lift (SSet.const (nerveEquiv.symm (last o))) (𝟙 T)
  obtain ⟨F, hF, hFy, hFp⟩ := exists_glue_family (N.preimage π)
    (fun _ : Unit => φ) (N.fromPreimage π ≫ f)
    (fun _ => y) p (π ≫ w) (by rw [Category.assoc, hf]; rfl) (fun _ => hy)
    (fun _ d t ht => hyf d t ht)
    (fun _ _ d t t' _ h => congrArg (Sigma.mk ()) (congrArg Prod.snd h))
  have hle : (chainsIn (opClass (IsGiven (o := o)))).unionProd R ≤
      N.preimage π ⊔ ⨆ _ : Unit, Subcomplex.range φ := by
    rintro d ⟨x, t⟩ hx
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with ht | hx
    · exact Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ht))
    rcases chain_cases ho hx t with h | h
    · exact Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
    · have hr : (x, t) ∈ (Subcomplex.range φ).obj d := ⟨t, Prod.ext h rfl⟩
      exact Or.inr (le_iSup (fun _ : Unit => Subcomplex.range φ) () d hr)
  refine ⟨Subcomplex.homOfLE hle ≫ F, ?_, fun d x hx hx' => ?_, fun d t hx => ?_⟩
  · rw [Category.assoc, hFp]
    rfl
  · exact congrArg (fun φ => φ.app d ⟨x, hx'⟩) hF
  · exact congrArg (fun φ => φ.app d t) (hFy ())

/-- A map on the category with a later copy that sends the legs to coCartesian edges does so at time
`0`. -/
theorem isCoCartesianEdge_incl {X S T : SSet.{u}} [Quasicategory S] {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) (ho : ∀ x : G, Subsingleton (x ⟶ o)) {a : ∀ x g i, x ⟶ c x g i}
    {w : nerve G ⊗ T ⟶ S} {F : nerve (LaterCopy o) ⊗ T ⟶ X}
    (hF : F ≫ p = nerveMap (proj o) ▷ T ≫ w)
    (hleg : ∀ q hq i t, IsCoCartesianEdge p
      (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (leg a q hq i), T.σ 0 t)))
    {x : G} (g : x ⟶ o) (i : Option I) (t : T _⦋0⦌) :
    IsCoCartesianEdge p ((nerveMap (incl o) ▷ T ≫ F).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (addLeg g (a x g) i), T.σ 0 t)) := by
  have hq := not_isGiven_incl g
  obtain rfl : g = toPoint hq := (ho x).elim _ _
  cases i with
  | some j =>
    refine (congrArg (fun z => IsCoCartesianEdge p (F.app (op ⦋1⦌) (z, _))) ?_).mpr
      (hleg _ hq (some j) t)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  | none =>
    have hq₀ := not_isGiven_incl (𝟙 o)
    let e₂ : (nerve (LaterCopy o)) _⦋2⦌ :=
      ComposableArrows.mk₂ ((incl o).map (toPoint hq)) (leg a _ hq₀ none)
    let t₂ : X _⦋2⦌ := F.app (op ⦋2⦌) (e₂, T.σ 0 (T.σ 0 t))
    have hT : ∀ i : Fin 3, T.δ i (T.σ 0 (T.σ 0 t)) = T.σ 0 t := by
      intro i
      fin_cases i
      · exact δ_comp_σ_self_apply (i := 0) _
      · exact δ_comp_σ_succ_apply (i := 0) _
      · exact (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
          (congrArg _ (δ_comp_σ_succ_apply (i := 0) t))
    have hδ : ∀ i : Fin 3, X.δ i t₂ = F.app (op ⦋1⦌) ((nerve _).δ i e₂, T.σ 0 t) := fun i =>
      (δ_naturality_apply F i _).symm.trans (congrArg (fun z => F.app (op ⦋1⦌) (_, z)) (hT i))
    have h₀ : IsCoCartesianEdge p (X.δ 0 t₂) := by
      refine (congrArg (IsCoCartesianEdge p) ((hδ 0).trans ?_)).mpr (hleg _ hq₀ none t)
      exact congrArg (fun z => F.app (op ⦋1⦌) (z, _)) (nerve.δ₀_mk₂_eq _ _)
    refine (congrArg (IsCoCartesianEdge p) ((hδ 2).trans ?_)).mp
      (LanglandsSpectral.isCoCartesianEdge_first hp.1 t₂
        (IsCoCartesianEdge.isInvertibleEdge_of_base hp.1 (Edge.mk' _) h₀ ?_)
        ((congrArg (IsCoCartesianEdge p) ((hδ 1).trans ?_)).mpr (hleg _ hq none t)))
    · refine congrArg (fun z => F.app (op ⦋1⦌) (z, _)) ((nerve.δ₂_mk₂_eq _ _).trans ?_)
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · have hb : p.app (op ⦋1⦌) (X.δ 0 t₂) = S.σ 0 (w.app (op ⦋0⦌) (nerveEquiv.symm o, t)) := by
        refine (congrArg (p.app (op ⦋1⦌)) (hδ 0)).trans ((congrArg (fun φ => φ.app (op ⦋1⦌)
          ((nerve (LaterCopy o)).δ 0 e₂, T.σ 0 t)) hF).trans
            (Eq.trans ?_ (σ_naturality_apply w 0 _)))
        refine congrArg (fun z => w.app (op ⦋1⦌) (z, _)) ?_
        exact ComposableArrows.ext₁ rfl rfl ((ho o).elim _ _)
      rw [Edge.mk'_edge, hb]
      exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
    · refine congrArg (fun z => F.app (op ⦋1⦌) (z, _)) ((nerve.δ₁_mk₂_eq _ _).trans ?_)
      exact congrArg (ComposableArrows.mk₁ (X₁ := last o)) (hom_ext ho _ _)

end LaterCopy

/-- **Extension over a simplex from the vertices.**  Marked maps extend over a simplex, relative to
the boundary, when they extend stably over its vertices. -/
theorem hasMarkedExtensions_unionProd_boundary {B X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) {A : B.Subcomplex} {M : Set (B _⦋1⦌)} {n : ℕ}
    (g : B ⊗ Δ[n] ⟶ S) (h : ∀ t, IsStablyExtendable p A M (lift (𝟙 B) (SSet.const t) ≫ g)) :
    HasMarkedExtensions p (A.unionProd ∂Δ[n])
      (markProd M (∅ : Set ((Δ[n] : SSet.{u}) _⦋1⦌))) g := by
  cases n with
  | zero =>
    have hg : fst B Δ[0] ≫ lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ g = g := by
      rw [← Category.assoc, comp_lift, Category.comp_id]
      conv_rhs => rw [← Category.id_comp g]
      exact congrArg (· ≫ g) (CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    have h' := h (stdSimplex.obj₀Equiv.symm 0) Δ[0] ∂Δ[0]
    rwa [hg] at h'
  | succ n => exact LanglandsSpectral.hasMarkedExtensions_unionProd_boundary_of_last hp g (h _)

/-- **Extension from a point and the objects away from it**, in a family over a simplex, relative to
the boundary. -/
theorem exists_extension_of_awayFrom {X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) {o : G} (ho : ∀ x : G, Subsingleton (x ⟶ o)) {I : Type}
    {c : ∀ x : G, (x ⟶ o) → I → G} {a : ∀ x g i, x ⟶ c x g i}
    (ha : ∀ x g, AreLegs (AwayFrom o) (a x g)) {n : ℕ} {w : nerve G ⊗ Δ[n] ⟶ S}
    (hs : ∀ t x g, SplitFibre p (lift (𝟙 _) (SSet.const t) ≫ w) (addLeg g (a x g)))
    (f : ((chainsIn (opClass (AwayFrom o))).unionProd ∂Δ[n] : SSet.{u}) ⟶ X)
    (hf : f ≫ p = Subcomplex.ι _ ≫ w)
    (hfM : ∀ x g i t ht, IsCoCartesianEdge p (f.app (op ⦋1⦌)
      ⟨(ComposableArrows.mk₁ (addLeg g (a x g) i), (Δ[n] : SSet.{u}).σ 0 t), ht⟩))
    (y : Δ[n] ⟶ X) (hy : y ≫ p = lift (SSet.const (nerveEquiv.symm o)) (𝟙 _) ≫ w)
    (hyf : ∀ d (t : (Δ[n] : SSet.{u}).obj d) ht, y.app d t =
      f.app d ⟨((SSet.const (nerveEquiv.symm o) : (Δ[n] : SSet.{u}) ⟶ nerve G).app d t, t), ht⟩) :
    ∃ F : nerve G ⊗ Δ[n] ⟶ X, Subcomplex.ι _ ≫ F = f ∧
      lift (SSet.const (nerveEquiv.symm o)) (𝟙 _) ≫ F = y ∧ F ≫ p = w ∧
      ∀ x g i t, IsCoCartesianEdge p (F.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (addLeg g (a x g) i), (Δ[n] : SSet.{u}).σ 0 t)) := by
  obtain ⟨f', hf'p, hf'f, hf'y⟩ := LaterCopy.exists_given ho f hf y hy hyf
  let Given : (nerve (LaterCopy o)).Subcomplex := chainsIn (opClass LaterCopy.IsGiven)
  have hmark : ∀ e : (Given.unionProd ∂Δ[n] : SSet.{u}) _⦋1⦌, e.1 ∈ markProd
      {e | ∃ q hq i, e = ComposableArrows.mk₁ (LaterCopy.leg a q hq i)}
      (∅ : Set ((Δ[n] : SSet.{u}) _⦋1⦌)) → IsCoCartesianEdge p (f'.app (op ⦋1⦌) e) := by
    rintro ⟨⟨x, s⟩, hxs⟩ (⟨⟨q, hq, i, hx⟩, t, ht⟩ | ⟨h, -⟩)
    · obtain rfl : x = _ := hx
      obtain rfl : s = _ := ht
      have hs' : (Δ[n] : SSet.{u}).σ 0 t ∈ ∂Δ[n].obj (op ⦋1⦌) :=
        ((Subcomplex.mem_unionProd_iff _ _ _).1 hxs).resolve_right fun h => hq (h 0)
      have h := hfM q.obj.1 (LaterCopy.toPoint hq) i t
        ((Subcomplex.mem_unionProd_iff _ _ (_, _)).2 (Or.inl hs'))
      refine (congrArg (IsCoCartesianEdge p) ((hf'f (op ⦋1⦌) (_, _) hxs
        ((Subcomplex.mem_unionProd_iff _ _ (_, _)).2 (Or.inl hs'))).trans ?_)).mpr h
      exact congrArg (f.app (op ⦋1⦌)) (Subtype.ext (Prod.ext (LaterCopy.proj_leg a hq i) rfl))
    · exact absurd h (Set.notMem_empty _)
  obtain ⟨F', hF', hF'p, hF'M⟩ := hasMarkedExtensions_unionProd_boundary hp
    (nerveMap (LaterCopy.proj o) ▷ Δ[n] ≫ w)
    (fun t => LaterCopy.isStablyExtendable a hp ho ha (hs t)) f' hf'p hmark
  have hleg : ∀ q hq i t, IsCoCartesianEdge p (F'.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (LaterCopy.leg a q hq i), (Δ[n] : SSet.{u}).σ 0 t)) :=
    fun q hq i t => hF'M _ (Or.inl ⟨⟨q, hq, i, rfl⟩, t, rfl⟩)
  let N := (chainsIn (opClass (AwayFrom o))).unionProd (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
  let F₀ : nerve G ⊗ Δ[n] ⟶ X := nerveMap (LaterCopy.incl o) ▷ Δ[n] ≫ F'
  have hF₀p : F₀ ≫ p = w := by
    rw [Category.assoc, hF'p]
    rfl
  have hF₀ : N.ι ≫ F₀ = f := by
    ext d ⟨⟨x, t⟩, hx⟩
    have hx' : ((nerveMap (LaterCopy.incl o)).app d x, t) ∈ (Given.unionProd ∂Δ[n]).obj d :=
      (Subcomplex.mem_unionProd_iff _ _ (_, _)).2
        (((Subcomplex.mem_unionProd_iff _ _ _).1 hx).imp id fun h i => Or.inl (h i))
    exact (congrArg (fun φ => φ.app d ⟨_, hx'⟩) hF').trans (hf'f d (_, _) hx' hx)
  let φ : Δ[n] ⟶ nerve G ⊗ Δ[n] := lift (SSet.const (nerveEquiv.symm o)) (𝟙 _)
  have hπ : ∀ d (s : (Δ[1] : SSet.{u}).obj d) (t : (Δ[n] : SSet.{u}).obj d),
      (nerveMap (LaterCopy.proj o)).app d ((LaterCopy.arrow o).app d s) =
        (SSet.const (nerveEquiv.symm o) : (Δ[n] : SSet.{u}) ⟶ nerve G).app d t := fun d s t =>
    congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ nerve G => φ.app d s) LaterCopy.arrow_proj
  have hkp : (LaterCopy.arrow o ▷ Δ[n] ≫ F') ≫ p = snd _ _ ≫ φ ≫ F₀ ≫ p := by
    rw [hF₀p, Category.assoc, hF'p]
    ext d ⟨s, t⟩
    exact congrArg (fun z => w.app d (z, t)) (hπ d s t)
  obtain ⟨F, hFp, hFN, hFφ, hFM⟩ := hp.exists_change N φ
    (fun d t t' h => congrArg Prod.snd (show (_, t) = (_, t') from h)) F₀
    (LaterCopy.arrow o ▷ Δ[n] ≫ F')
    (by
      have h : φ ≫ F₀ =
          lift (SSet.const (nerveEquiv.symm ((LaterCopy.incl o).obj o))) (𝟙 _) ≫ F' := by
        rw [lift_whiskerRight_assoc]
        exact congrArg (fun z => lift z (𝟙 _) ≫ F') (SSet.const_comp _ _)
      rw [lift_whiskerRight_assoc, LaterCopy.const_zero_arrow, h])
    hkp
    (by
      rintro d ⟨s, t⟩ hx
      have ht : t ∈ ∂Δ[n].obj d := ((Subcomplex.mem_unionProd_iff _ _ _).1 hx).resolve_right
        fun h => (h 0).elim (𝟙 o)
      have hx' : ((LaterCopy.arrow o).app d s, t) ∈ (Given.unionProd ∂Δ[n]).obj d :=
        (Subcomplex.mem_unionProd_iff _ _ (_, _)).2 (Or.inl ht)
      refine (congrArg (fun φ => φ.app d ⟨_, hx'⟩) hF').trans ((hf'f d (_, _) hx'
        ((Subcomplex.mem_unionProd_iff _ _ (_, _)).2 (Or.inl ht))).trans (Eq.trans ?_
          (congrArg (fun φ => φ.app d ⟨_, hx⟩) hF₀).symm))
      exact congrArg (f.app d) (Subtype.ext (Prod.ext (hπ d s t) rfl)))
    fun t => (congrArg (fun z => IsCoCartesianEdge p (F'.app (op ⦋1⦌) (z, _)))
      (LaterCopy.arrow_app a ho (LaterCopy.not_isGiven_incl (𝟙 o)))).mpr (hleg _ _ _ t)
  refine ⟨F, hFN.trans hF₀, hFφ.trans ?_, hFp.trans hF₀p, fun x g i t => hFM _ ?_⟩
  · rw [lift_whiskerRight_assoc, LaterCopy.const_one_arrow]
    ext d t
    have hx : ((SSet.const (nerveEquiv.symm (LaterCopy.last o)) : (Δ[n] : SSet.{u}) ⟶ _).app d t,
        t) ∈ (Given.unionProd ∂Δ[n]).obj d :=
      (Subcomplex.mem_unionProd_iff _ _ (_, _)).2 (Or.inr fun _ => Or.inr rfl)
    exact (congrArg (fun φ => φ.app d ⟨_, hx⟩) hF').trans (hf'y d t hx)
  · exact LaterCopy.isCoCartesianEdge_incl hp ho hF'p hleg g i t

end InfinityCat.KanExtension

end
