import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.PresheafElements
import Canon.Lemmas.InfinityCat.SiftedConnected
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# Products of sets commute with sifted colimits

For a sifted simplicial set `K` the nerve of the product functor `(A, B) ↦ A × B` of types
preserves the colimits of shape `K`.  A family of functions on the products `p₁ k × p₂ k` that
is compatible with the edges of `K` is a lift of the diagonal of `K` to the discrete right
fibration over `K ⊗ K` of functions on `p₁ k × p₂ l`; the diagonal is cofinal, so the family
extends uniquely to all pairs of vertices, and currying gives the function on the product of
the two colimits.

## Main definitions and results

* `InfinityCat.IsDiscreteRightFibration.of_isPullback`: base change of discrete right fibrations.
* `FoundationalLemmas.GoodTypes.prodFunctor`: the product functor of types.
* `FoundationalLemmas.GoodTypes.preservesColimitsOfShape_nerveMap_prodFunctor_of_isSifted`: it
  preserves sifted colimits.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- A base change of a discrete right fibration is a discrete right fibration. -/
theorem IsDiscreteRightFibration.of_isPullback {X' X S' S : SSet.{u}} {t : X' ⟶ X}
    {q' : X' ⟶ S'} {q : X ⟶ S} {g : S' ⟶ S} (sq : IsPullback t q' q g)
    (hq : IsDiscreteRightFibration q) : IsDiscreteRightFibration q' := by
  have hw : ∀ (Δ : SimplexCategoryᵒᵖ) (a : X'.obj Δ),
      q.app Δ (t.app Δ a) = g.app Δ (q'.app Δ a) :=
    fun Δ a => congrArg (fun φ => φ.app Δ a) sq.w
  intro n s x hx
  have hx' : q.app _ (t.app _ x) = vertexOf (g.app _ s) (Fin.last n) := by
    rw [hw, hx, vertexOf_app]
  obtain ⟨y, ⟨hy, hyv⟩, hu⟩ := hq n (g.app _ s) (t.app _ x) hx'
  obtain ⟨y', hy't, hy'q⟩ := exists_app_of_isPullback sq y s hy
  refine ⟨y', ⟨hy'q, app_ext_of_isPullback sq ?_ ?_⟩, ?_⟩
  · rw [← vertexOf_app, hy't, hyv]
  · rw [← vertexOf_app, hy'q, hx]
  · rintro z ⟨hz, hzv⟩
    refine app_ext_of_isPullback sq ?_ (hz.trans hy'q.symm)
    rw [hy't]
    exact hu _ ⟨(hw _ z).trans (congrArg _ hz), by rw [vertexOf_app, hzv]⟩

end InfinityCat

namespace FoundationalLemmas.GoodTypes

open InfinityCat

section Families

variable {D : Type (max u v)} [Category.{v} D] (P : Dᵒᵖ ⥤ Type (max u v)) {T : SSet.{max u v}}
  (Φ : T ⟶ nerve D)

/-- A family of elements of a presheaf at the vertices of a diagram, restricted to one another
along the edges. -/
def Families : Type (max u v) :=
  {φ : ∀ t : T _⦋0⦌, P.obj (op (nerveEquiv (Φ.app _ t))) //
    ∀ {t t' : T _⦋0⦌} (e : Edge t t'), P.map (nerve.homEquiv (e.map Φ)).op (φ t') = φ t}

/-- The map to the nerve of the elements of a presheaf given by a compatible family. -/
noncomputable def liftFamily (φ : Families P Φ) : T ⟶ nerve (PresheafElements P) :=
  nerveLift (fun t => ⟨nerveEquiv (Φ.app _ t), φ.1 t⟩)
    (fun e => ⟨nerve.homEquiv (e.map Φ), φ.2 e⟩)
    (fun t => PresheafElements.hom_ext
      ((congrArg nerve.homEquiv (Edge.map_id t Φ)).trans (nerve.homEquiv_id _)))
    (fun h => PresheafElements.hom_ext (nerve.homEquiv_comp (h.map Φ)))

/-- The map given by a family sends a vertex to the element of the family. -/
theorem liftFamily_app (φ : Families P Φ) (t : T _⦋0⦌) :
    (liftFamily P Φ φ).app _ t = nerveEquiv.symm ⟨nerveEquiv (Φ.app _ t), φ.1 t⟩ := by
  unfold liftFamily
  apply nerveLift_app_zero
  exact fun h => PresheafElements.hom_ext (nerve.homEquiv_comp (h.map Φ))

/-- The map given by a family lies over the diagram. -/
theorem liftFamily_comp_proj (φ : Families P Φ) :
    liftFamily P Φ φ ≫ nerveMap (PresheafElements.proj P) = Φ := by
  refine nerve_hom_ext_of_edges fun e => ?_
  have h : (liftFamily P Φ φ).app (op ⦋1⦌) (Edge.mk' e).edge =
      ComposableArrows.mk₁ (C := PresheafElements P)
        (show (⟨_, φ.1 _⟩ : PresheafElements P) ⟶ ⟨_, φ.1 _⟩ from
          ⟨nerve.homEquiv ((Edge.mk' e).map Φ), φ.2 (Edge.mk' e)⟩) := by
    unfold liftFamily
    apply nerveLift_app_edge
    exact fun h => PresheafElements.hom_ext (nerve.homEquiv_comp (h.map Φ))
  exact ((congrArg ((nerveMap (PresheafElements.proj P)).app (op ⦋1⦌)) h).trans
    (nerveMap_app_mk₁ _ _)).trans (mk₁_homEquiv_map Φ (Edge.mk' e))

/-- A map to the nerve of the elements of a presheaf gives a compatible family on its
composite with the projection. -/
theorem exists_family (s : T ⟶ nerve (PresheafElements P))
    (h : s ≫ nerveMap (PresheafElements.proj P) = Φ) : ∃ φ : Families P Φ,
      ∀ t : T _⦋0⦌, (nerveEquiv (s.app (op ⦋0⦌) t) : PresheafElements P) =
        ⟨nerveEquiv (Φ.app (op ⦋0⦌) t), φ.1 t⟩ := by
  subst h
  refine ⟨⟨fun t => (nerveEquiv (s.app (op ⦋0⦌) t)).elt, fun {t t'} e => ?_⟩, fun t => rfl⟩
  rw [homEquiv_map_comp_nerveMap s (PresheafElements.proj P) e]
  exact (nerve.homEquiv (e.map s)).2

variable {P Φ}

/-- Two elements at one object that give one object of the category of elements are equal. -/
theorem elt_eq {d : D} {a b : P.obj (op d)} (h : (⟨d, a⟩ : PresheafElements P) = ⟨d, b⟩) :
    a = b :=
  eq_of_heq (PresheafElements.mk.inj h).2

/-- A restricted family and another family lift to one map as soon as they do so at the
vertices. -/
theorem comp_liftFamily_eq {S : SSet.{max u v}} {d : S ⟶ T} {φ : Families P Φ}
    {ψ : Families P (d ≫ Φ)}
    (h : ∀ s : S _⦋0⦌, (d ≫ liftFamily P Φ φ).app _ s = (liftFamily P _ ψ).app _ s) :
    d ≫ liftFamily P Φ φ = liftFamily P _ ψ :=
  (isDiscreteRightFibration_nerveMap_proj P).hom_ext
    (by rw [Category.assoc, liftFamily_comp_proj, liftFamily_comp_proj]) h

/-- Along a cofinal map, restriction of compatible families is bijective: it extends every
family and two families that agree on the source are equal. -/
theorem existsUnique_family_extension {S : SSet.{max u v}} {d : S ⟶ T} (hd : IsCofinal d)
    (ψ : Families P (d ≫ Φ)) :
    ∃! φ : Families P Φ, ∀ s, φ.1 (d.app _ s) = ψ.1 s := by
  let q := Limits.pullback.snd (nerveMap (PresheafElements.proj P)) Φ
  let π := Limits.pullback.fst (nerveMap (PresheafElements.proj P)) Φ
  have sq : IsPullback π q (nerveMap (PresheafElements.proj P)) Φ :=
    IsPullback.of_hasPullback _ _
  have hq : IsDiscreteRightFibration q :=
    (isDiscreteRightFibration_nerveMap_proj P).of_isPullback sq
  obtain ⟨k, hk, hkd⟩ := hq.exists_section_of_isCofinal hd
    (sq.lift (liftFamily P _ ψ) d (liftFamily_comp_proj P _ ψ)) (sq.lift_snd _ _ _)
  have hw : (k ≫ π) ≫ nerveMap (PresheafElements.proj P) = Φ := by
    rw [Category.assoc, sq.w, ← Category.assoc, hk, Category.id_comp]
  obtain ⟨φ, hφ⟩ := exists_family P Φ (k ≫ π) hw
  refine ⟨φ, fun s => ?_, fun φ' hφ' => ?_⟩
  · have h₁ : (k ≫ π).app _ (d.app _ s) = (liftFamily P _ ψ).app _ s :=
      congrArg (fun f : S ⟶ nerve (PresheafElements P) => f.app _ s)
        (show d ≫ k ≫ π = liftFamily P _ ψ by
          rw [← Category.assoc, hkd, sq.lift_fst])
    exact elt_eq ((hφ _).symm.trans ((congrArg nerveEquiv (h₁.trans (liftFamily_app P _ ψ s))).trans
      (nerveEquiv.apply_symm_apply _)))
  · have hlifts : sq.lift (liftFamily P Φ φ') (𝟙 T)
        (by rw [Category.id_comp]; exact liftFamily_comp_proj P Φ φ') = k := by
      refine hq.section_ext_of_isCofinal hd (sq.lift_snd _ _ _) hk ?_
      rw [hkd]
      apply sq.hom_ext
      · rw [Category.assoc, sq.lift_fst, sq.lift_fst]
        refine comp_liftFamily_eq fun s => ?_
        exact (liftFamily_app P Φ φ' _).trans
          ((congrArg (fun a => nerveEquiv.symm (⟨_, a⟩ : PresheafElements P)) (hφ' s)).trans
            (liftFamily_app P _ ψ s).symm)
      · rw [Category.assoc, sq.lift_snd, sq.lift_snd, Category.comp_id]
    refine Subtype.ext (funext fun t => elt_eq ?_)
    refine Eq.trans ?_ (hφ t)
    rw [← hlifts, sq.lift_fst, liftFamily_app, Equiv.apply_symm_apply]

end Families

section Product

/-- The product of two types, as a functor of the pair. -/
def prodFunctor : Type u × Type u ⥤ Type u where
  obj X := X.1 × X.2
  map f := ↾(Prod.map f.1 f.2)

/-- The functions on the products, with values in a fixed type, as a presheaf on pairs of
types. -/
abbrev prodFunctions (b : Type u) : (Type u × Type u)ᵒᵖ ⥤ Type (u + 1) :=
  prodFunctor.op ⋙ yoneda.obj b ⋙ uliftFunctor.{u + 1, u}

/-- The pairs formed by the first components of a diagram and the second components of the
same diagram, at the pairs of vertices. -/
noncomputable def pairDiagram {K : SSet.{u + 1}} (p : K ⟶ nerve (Type u × Type u)) :
    K ⊗ K ⟶ nerve (Type u × Type u) :=
  ((p ≫ nerveMap (CategoryTheory.Prod.fst _ _)) ⊗ₘ
    (p ≫ nerveMap (CategoryTheory.Prod.snd _ _))) ≫ (nerveProdIso _ _).inv

/-- The arrow of the image of an edge under a functor is the image of the arrow of the edge. -/
theorem mk₁_map_homEquiv_map {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (G : C ⥤ D)
    {X : SSet.{u + 1}} (f : X ⟶ nerve C) {x y : X _⦋0⦌} (e : Edge x y) :
    (ComposableArrows.mk₁ (G.map (nerve.homEquiv (e.map f))) : (nerve D) _⦋1⦌) =
      (nerveMap G).app _ (f.app _ e.edge) :=
  (nerveMap_app_mk₁ G _).symm.trans
    (congrArg ((nerveMap G).app (op ⦋1⦌)) (mk₁_homEquiv_map f e))

/-- The morphism of an edge of pairs of vertices consists of the morphisms of the two
components. -/
theorem homEquiv_map_pairDiagram {K : SSet.{u + 1}} (p : K ⟶ nerve (Type u × Type u))
    {t t' : (K ⊗ K) _⦋0⦌} (e : Edge t t') :
    nerve.homEquiv (e.map (pairDiagram p)) =
      ((nerve.homEquiv ((e.map (fst K K)).map p)).1,
        (nerve.homEquiv ((e.map (snd K K)).map p)).2) := by
  refine Prod.ext (mk₁_injective ?_) (mk₁_injective ?_)
  · exact (mk₁_map_homEquiv_map (CategoryTheory.Prod.fst (Type u) (Type u)) (pairDiagram p) e).trans
      (mk₁_map_homEquiv_map (CategoryTheory.Prod.fst (Type u) (Type u)) p (e.map (fst K K))).symm
  · exact (mk₁_map_homEquiv_map (CategoryTheory.Prod.snd (Type u) (Type u)) (pairDiagram p) e).trans
      (mk₁_map_homEquiv_map (CategoryTheory.Prod.snd (Type u) (Type u)) p (e.map (snd K K))).symm

/-- The product of types preserves the colimits of every sifted shape. -/
theorem preservesColimitsOfShape_nerveMap_prodFunctor_of_isSifted {K : SSet.{u + 1}}
    (hK : IsSifted K) : PreservesColimitsOfShape K (nerveMap prodFunctor.{u}) := by
  refine preservesColimitsOfShape_nerveMap_of_legs.{u, u + 1} prodFunctor
    fun p a α hα hu b β hβ => ?_
  let A₁ : K _⦋0⦌ → Type u := fun k => (nerveEquiv (p.app _ k)).1
  let A₂ : K _⦋0⦌ → Type u := fun k => (nerveEquiv (p.app _ k)).2
  let m₁ : ∀ {k k' : K _⦋0⦌}, Edge k k' → A₁ k → A₁ k' :=
    fun e => ⇑(ConcreteCategory.hom (nerve.homEquiv (e.map p)).1)
  let m₂ : ∀ {k k' : K _⦋0⦌}, Edge k k' → A₂ k → A₂ k' :=
    fun e => ⇑(ConcreteCategory.hom (nerve.homEquiv (e.map p)).2)
  have hid₁ : ∀ (k : K _⦋0⦌) (x : A₁ k), m₁ (Edge.id k) x = x := fun k x =>
    ConcreteCategory.congr_hom (congrArg Prod.fst
      ((congrArg nerve.homEquiv (Edge.map_id k p)).trans (nerve.homEquiv_id _))) x
  have hid₂ : ∀ (k : K _⦋0⦌) (x : A₂ k), m₂ (Edge.id k) x = x := fun k x =>
    ConcreteCategory.congr_hom (congrArg Prod.snd
      ((congrArg nerve.homEquiv (Edge.map_id k p)).trans (nerve.homEquiv_id _))) x
  have hu₁ : ∀ (c : Type u) (γ : ∀ k, A₁ k → c),
      (∀ {k k' : K _⦋0⦌} (e : Edge k k') (x : A₁ k), γ k' (m₁ e x) = γ k x) →
        ∃! f : a.1 → c, ∀ k x, f ((α k).1 x) = γ k x := by
    intro c γ hγ
    obtain ⟨f, hf, hf'⟩ := hu (c, PUnit) (fun k => (↾γ k, ↾fun _ => PUnit.unit))
      (fun {k k'} e => Prod.ext (ConcreteCategory.hom_ext _ _ (hγ e)) rfl)
    refine ⟨⇑(ConcreteCategory.hom f.1),
      fun k x => ConcreteCategory.congr_hom (congrArg Prod.fst (hf k)) x, fun g hg => ?_⟩
    exact funext fun x => ConcreteCategory.congr_hom (congrArg Prod.fst
      (hf' (↾g, f.2) fun k => Prod.ext (ConcreteCategory.hom_ext _ _ (hg k))
        (show (α k).2 ≫ f.2 = _ from congrArg Prod.snd (hf k)))) x
  have hu₂ : ∀ (c : Type u) (γ : ∀ k, A₂ k → c),
      (∀ {k k' : K _⦋0⦌} (e : Edge k k') (x : A₂ k), γ k' (m₂ e x) = γ k x) →
        ∃! f : a.2 → c, ∀ k x, f ((α k).2 x) = γ k x := by
    intro c γ hγ
    obtain ⟨f, hf, hf'⟩ := hu (PUnit, c) (fun k => (↾fun _ => PUnit.unit, ↾γ k))
      (fun {k k'} e => Prod.ext rfl (ConcreteCategory.hom_ext _ _ (hγ e)))
    refine ⟨⇑(ConcreteCategory.hom f.2),
      fun k x => ConcreteCategory.congr_hom (congrArg Prod.snd (hf k)) x, fun g hg => ?_⟩
    exact funext fun x => ConcreteCategory.congr_hom (congrArg Prod.snd
      (hf' (f.1, ↾g) fun k => Prod.ext (show (α k).1 ≫ f.1 = _ from congrArg Prod.fst (hf k))
        (ConcreteCategory.hom_ext _ _ (hg k)))) x
  let d := lift (𝟙 K) (𝟙 K)
  have hpair : ∀ {t t' : (K ⊗ K) _⦋0⦌} (e : Edge t t') (x : A₁ t.1) (y : A₂ t.2),
      prodFunctor.map (nerve.homEquiv (e.map (pairDiagram p))) (x, y) =
        (m₁ (e.map (fst K K)) x, m₂ (e.map (snd K K)) y) := fun e x y => by
    rw [homEquiv_map_pairDiagram]
    rfl
  let ψ : Families.{u, u + 1} (prodFunctions b) (d ≫ pairDiagram p) :=
    ⟨fun k => ⟨β k⟩, fun {k k'} e => by
      refine congrArg ULift.up (ConcreteCategory.hom_ext _ _ fun z => ?_)
      have := hpair (e.map d) z.1 z.2
      exact (congrArg (β k') this).trans (ConcreteCategory.congr_hom (hβ e) z)⟩
  obtain ⟨φ, hφ, hφu⟩ := existsUnique_family_extension.{u, u + 1} hK.2 ψ
  let F : ∀ k l, A₁ k × A₂ l → b := fun k l => ⇑(ConcreteCategory.hom (φ.1 (k, l)).down)
  have hφ' : ∀ k, (φ.1 (k, k)).down = β k := fun k => congrArg ULift.down (hφ k)
  have hFd : ∀ k x y, F k k (x, y) = β k (x, y) := fun k x y =>
    congrFun (congrArg (fun f : (A₁ k × A₂ k) ⟶ b => ⇑(ConcreteCategory.hom f)) (hφ' k)) (x, y)
  have hprod : ∀ {k k' : K _⦋0⦌} (e : Edge k k') {l l' : K _⦋0⦌} (e' : Edge l l') (x : A₁ k)
      (y : A₂ l), F k' l' (m₁ e x, m₂ e' y) = F k l (x, y) := fun {k k'} e {l l'} e' x y => by
    let et : Edge (X := K ⊗ K) (k, l) (k', l') :=
      @Edge.mk (K ⊗ K) (k, l) (k', l') (e.edge, e'.edge) (Prod.ext e.src_eq e'.src_eq)
        (Prod.ext e.tgt_eq e'.tgt_eq)
    have h₀ : prodFunctor.map (nerve.homEquiv (et.map (pairDiagram p))) ≫ (φ.1 (k', l')).down =
        (φ.1 (k, l)).down := congrArg ULift.down (φ.2 et)
    have h := congrFun (congrArg (fun f : (A₁ k × A₂ l) ⟶ b => ⇑(ConcreteCategory.hom f)) h₀) (x, y)
    refine Eq.trans (congrArg (F k' l') ?_) h
    exact ((hpair et x y).trans (congrArg₂ (fun e₁ e₂ => (m₁ e₁ x, m₂ e₂ y))
      (show et.map (fst K K) = e from Edge.ext rfl)
      (show et.map (snd K K) = e' from Edge.ext rfl))).symm
  have hF₁ : ∀ {k k' : K _⦋0⦌} (e : Edge k k') (l : K _⦋0⦌) (x : A₁ k) (y : A₂ l),
      F k' l (m₁ e x, y) = F k l (x, y) := fun {k k'} e l x y =>
    (congrArg (fun y' => F k' l (m₁ e x, y')) (hid₂ l y).symm).trans (hprod e (Edge.id l) x y)
  have hF₂ : ∀ (k : K _⦋0⦌) {l l' : K _⦋0⦌} (e : Edge l l') (x : A₁ k) (y : A₂ l),
      F k l' (x, m₂ e y) = F k l (x, y) := fun k {l l'} e x y =>
    (congrArg (fun x' => F k l' (x', m₂ e y)) (hid₁ k x).symm).trans (hprod (Edge.id k) e x y)
  have hg : ∀ (l : K _⦋0⦌) (y : A₂ l), ∃! g : a.1 → b, ∀ k x, g ((α k).1 x) = F k l (x, y) :=
    fun l y => hu₁ b (fun k x => F k l (x, y)) fun e x => hF₁ e l x y
  choose g hgα hgu using hg
  obtain ⟨h, hhα, hhu⟩ := hu₂ (a.1 → b) g fun {l l'} e y => hgu l y _ fun k x => by
    rw [hgα]
    exact hF₂ k e x y
  refine ⟨↾fun z => h z.2 z.1, fun k => ?_, fun f hf => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun z => ?_
    change h ((α k).2 z.2) ((α k).1 z.1) = β k z
    rw [hhα, hgα]
    exact hFd k z.1 z.2
  · let φ' : Families.{u, u + 1} (prodFunctions b) (pairDiagram p) :=
      ⟨fun t => ⟨prodFunctor.map ((α t.1).1, (α t.2).2) ≫ f⟩, fun {t t'} e => by
        refine congrArg ULift.up (ConcreteCategory.hom_ext _ _ fun z => ?_)
        have h₁ : (α t'.1).1 (m₁ (e.map (fst K K)) z.1) = (α t.1).1 z.1 :=
          ConcreteCategory.congr_hom (congrArg Prod.fst (hα (e.map (fst K K)))) z.1
        have h₂ : (α t'.2).2 (m₂ (e.map (snd K K)) z.2) = (α t.2).2 z.2 :=
          ConcreteCategory.congr_hom (congrArg Prod.snd (hα (e.map (snd K K)))) z.2
        exact (congrArg (fun w => f ((α t'.1).1 w.1, (α t'.2).2 w.2)) (hpair e z.1 z.2)).trans
          (congrArg₂ (fun u v => f (u, v)) h₁ h₂)⟩
    have he : φ' = φ := hφu φ' fun k => congrArg ULift.up (hf k)
    have hFf : ∀ k l x y, F k l (x, y) = f ((α k).1 x, (α l).2 y) := fun k l x y =>
      congrFun (congrArg (fun g : (A₁ k × A₂ l) ⟶ b => ⇑(ConcreteCategory.hom g))
        (congrArg ULift.down (congrFun (congrArg Subtype.val he) (k, l))).symm) (x, y)
    have : (fun y x => f (x, y)) = h := hhu _ fun l y => hgu l y _ fun k x => (hFf k l x y).symm
    exact ConcreteCategory.hom_ext _ _ fun z => congrFun (congrFun this z.2) z.1

end Product

end FoundationalLemmas.GoodTypes
