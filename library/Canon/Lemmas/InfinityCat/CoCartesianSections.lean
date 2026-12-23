import Canon.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CoCartesianInitialExtension
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues

/-!
# Evaluating coCartesian sections at an initial object

For a coCartesian fibration `q : X ⟶ N(D)`, a category `P` with an initial object `x₀` and a map
`g : N(P) ⊗ Z ⟶ N(D)`, the coCartesian sections along `P` of `q` over `g` form a simplicial set
over `Z`, and evaluation at `x₀` is a trivial fibration from it to the pullback of `q` along
`g` at `x₀`.

## Main definitions and results

* `InfinityCat.exists_hom_coCartesianSections`
* `InfinityCat.IsCoCartesianFibration.exists_evaluation_trivialFibration`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MorphismProperty

namespace InfinityCat

variable {P D : Type u} [Category.{0} P] [Category.{0} D] {X Z : SSet.{u}}

/-- A map commutes with the inclusions at a vertex of the first factor. -/
theorem comp_lift_const {A K L : SSet.{u}} (a : A _⦋0⦌) (f : K ⟶ L) :
    f ≫ lift (SSet.const a) (𝟙 L) = lift (SSet.const a) (𝟙 K) ≫ A ◁ f := by
  ext : 1 <;> simp

/-- Restricting a map of two variables at a vertex commutes with maps of the second variable. -/
theorem comp_lift_const_assoc {A K L T : SSet.{u}} (a : A _⦋0⦌) (f : K ⟶ L) (φ : A ⊗ L ⟶ T) :
    f ≫ lift (SSet.const a) (𝟙 L) ≫ φ = lift (SSet.const a) (𝟙 K) ≫ A ◁ f ≫ φ := by
  rw [← Category.assoc, comp_lift_const, Category.assoc]

/-- A constant map sends an edge to the degenerate edge at its value. -/
theorem const_app_one {A K : SSet.{u}} (z : K _⦋0⦌) (e : A _⦋1⦌) :
    (SSet.const z : A ⟶ K).app _ e = K.σ 0 z :=
  congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => K.map r.op z) (Subsingleton.elim _ _)

/-- The inclusion at a vertex of the second factor sends an edge to the pair with the degenerate
edge at the vertex. -/
theorem lift_id_const_app_one {A K : SSet.{u}} (z : K _⦋0⦌) (e : A _⦋1⦌) :
    (lift (𝟙 A) (SSet.const z)).app _ e = (e, K.σ 0 z) :=
  Prod.ext rfl (const_app_one z e)

section General

variable {A B : SSet.{u}} {q : X ⟶ B} {g : A ⊗ Z ⟶ B}

/-- The family of a coCartesian section lies over `g`. -/
theorem coCartesianSections_ι_fst_comp :
    (coCartesianSections q g).ι ≫ fst _ _ ≫ (ihom A).map q =
      (coCartesianSections q g).ι ≫ snd _ _ ≫ MonoidalClosed.curry g := by
  ext Δ ⟨x, hx⟩
  exact hx.1

/-- The family of a map to coCartesian sections, as a map of two variables, lies over `g`. -/
theorem uncurry_coCartesianSections_comp {K : SSet.{u}}
    (k : K ⟶ (coCartesianSections q g : SSet.{u})) :
    MonoidalClosed.uncurry (k ≫ (coCartesianSections q g).ι ≫ fst _ _) ≫ q =
      A ◁ (k ≫ (coCartesianSections q g).ι ≫ snd _ _) ≫ g := by
  rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, Category.assoc,
    coCartesianSections_ι_fst_comp, ← Category.assoc, ← Category.assoc,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, Category.assoc]

/-- The family of a map to coCartesian sections has coCartesian edges along `A`. -/
theorem isCoCartesianEdge_uncurry_coCartesianSections {K : SSet.{u}}
    (k : K ⟶ (coCartesianSections q g : SSet.{u})) (e : A _⦋1⦌) (z : K _⦋0⦌) :
    IsCoCartesianEdge q ((MonoidalClosed.uncurry (k ≫ (coCartesianSections q g).ι ≫ fst _ _)).app _
      (e, K.σ 0 z)) := by
  have h : IsCoCartesianEdge q (((homVertexEquiv _ X).symm
      ((k ≫ (coCartesianSections q g).ι ≫ fst _ _).app _ z)).app _ e) :=
    (vertex_mem_fullSubcomplex_iff _).1 (k.app _ z).2.2 e
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, NatTrans.comp_app_apply,
    lift_id_const_app_one] at h
  exact h

/-- A family with coCartesian edges along `A` is the family of a map to coCartesian sections. -/
theorem exists_hom_coCartesianSections {L : SSet.{u}} (l : A ⊗ L ⟶ X) (c : L ⟶ Z)
    (hlq : l ≫ q = A ◁ c ≫ g)
    (hle : ∀ (e : A _⦋1⦌) (y : L _⦋0⦌), IsCoCartesianEdge q (l.app _ (e, L.σ 0 y))) :
    ∃ h : L ⟶ (coCartesianSections q g : SSet.{u}),
      MonoidalClosed.uncurry (h ≫ (coCartesianSections q g).ι ≫ fst _ _) = l ∧
        h ≫ (coCartesianSections q g).ι ≫ snd _ _ = c := by
  have hfull : ∀ y : L _⦋0⦌, (MonoidalClosed.curry l).app _ y ∈
      ({x | ∀ e : A _⦋1⦌, IsCoCartesianEdge q (((homVertexEquiv _ X).symm x).app _ e)} :
        Set (((ihom A).obj X) _⦋0⦌)) := fun y e => by
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry,
      NatTrans.comp_app_apply, lift_id_const_app_one]
    exact hle e y
  have heq : MonoidalClosed.curry l ≫ (ihom A).map q = c ≫ MonoidalClosed.curry g := by
    rw [← MonoidalClosed.curry_natural_right, hlq, MonoidalClosed.curry_natural_left]
  have hmem : Subcomplex.range (lift (MonoidalClosed.curry l) c) ≤ coCartesianSections q g := by
    rintro Δ _ ⟨z, rfl⟩
    refine ⟨?_, range_le_fullSubcomplex (MonoidalClosed.curry l) hfull Δ ⟨z, rfl⟩⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app heq Δ) z :)
  refine ⟨Subcomplex.lift _ hmem, ?_, ?_⟩
  · rw [Subcomplex.lift_ι_assoc, lift_fst, MonoidalClosed.uncurry_curry]
  · rw [Subcomplex.lift_ι_assoc, lift_snd]

/-- Maps to coCartesian sections are determined by their families and their projections. -/
theorem coCartesianSections_hom_ext {L : SSet.{u}}
    {h h' : L ⟶ (coCartesianSections q g : SSet.{u})}
    (e₁ : MonoidalClosed.uncurry (h ≫ (coCartesianSections q g).ι ≫ fst _ _) =
      MonoidalClosed.uncurry (h' ≫ (coCartesianSections q g).ι ≫ fst _ _))
    (e₂ : h ≫ (coCartesianSections q g).ι ≫ snd _ _ =
      h' ≫ (coCartesianSections q g).ι ≫ snd _ _) : h = h' := by
  rw [← cancel_mono (coCartesianSections q g).ι]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc]
    exact MonoidalClosed.uncurry_injective e₁
  · rw [Category.assoc, Category.assoc]
    exact e₂

end General

variable {q : X ⟶ nerve D} {g : nerve P ⊗ Z ⟶ nerve D}

/-- Evaluation of coCartesian sections at an initial object is a trivial fibration to the
pullback. -/
theorem IsCoCartesianFibration.exists_evaluation_trivialFibration
    (hq : IsCoCartesianFibration q) {x₀ : P} (h₀ : IsInitial x₀) {Y : SSet.{u}} {t : Y ⟶ X}
    {π : Y ⟶ Z}
    (sq : IsPullback t π q (lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 Z) ≫ g)) :
    ∃ e : (coCartesianSections q g : SSet.{u}) ⟶ Y,
      e ≫ π = (coCartesianSections q g).ι ≫ snd _ _ ∧
      e ≫ t = lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 _) ≫
        MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _) ∧
      (monomorphisms SSet.{u}).rlp e := by
  have hev : ∀ {K : SSet.{u}} (a : nerve P ⊗ K ⟶ X) (b : K ⟶ Z), a ≫ q = nerve P ◁ b ≫ g →
      (lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 K) ≫ a) ≫ q =
        b ≫ lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 Z) ≫ g := fun a b h => by
    rw [Category.assoc, h]
    exact congrArg (· ≫ g) (comp_lift_const (A := nerve P) (nerveEquiv.symm x₀) b).symm
  have hι := hev (MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _))
    ((coCartesianSections q g).ι ≫ snd _ _) (by
      have h := uncurry_coCartesianSections_comp (𝟙 (coCartesianSections q g : SSet.{u}))
      rwa [Category.id_comp, Category.id_comp] at h)
  refine ⟨sq.lift _ _ hι, sq.lift_snd _ _ hι, sq.lift_fst _ _ hι, ?_⟩
  intro K L i hi
  have : Mono i := hi
  constructor
  intro k b w
  let u := MonoidalClosed.uncurry (k ≫ (coCartesianSections q g).ι ≫ fst _ _)
  have w₁ : lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 K) ≫ u = i ≫ b ≫ t := by
    rw [← reassoc_of% w.w, sq.lift_fst, show u = nerve P ◁ k ≫
      MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _) from
        MonoidalClosed.uncurry_natural_left _ _]
    exact congrArg (· ≫ MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _))
      (comp_lift_const (A := nerve P) (nerveEquiv.symm x₀) k).symm
  have w₂ : k ≫ (coCartesianSections q g).ι ≫ snd _ _ = i ≫ b ≫ π := by
    rw [← reassoc_of% w.w, sq.lift_snd]
  obtain ⟨l, hlq, hli, hl₀, hle⟩ := hq.exists_family_extension h₀ i (nerve P ◁ (b ≫ π) ≫ g) u
    (b ≫ t)
    (by rw [uncurry_coCartesianSections_comp, w₂, MonoidalCategory.whiskerLeft_comp,
      Category.assoc])
    (by
      rw [Category.assoc, sq.w]
      exact congrArg (· ≫ g) (comp_lift_const (A := nerve P) (nerveEquiv.symm x₀) (b ≫ π)))
    w₁ fun e z => isCoCartesianEdge_uncurry_coCartesianSections k e z
  obtain ⟨h, h₁, h₂⟩ := exists_hom_coCartesianSections l (b ≫ π) hlq hle
  refine ⟨⟨h, ?_, ?_⟩⟩
  · refine coCartesianSections_hom_ext ?_ ?_
    · rw [Category.assoc, MonoidalClosed.uncurry_natural_left i, h₁, hli]
    · rw [Category.assoc, h₂, w₂]
  · apply sq.hom_ext
    · rw [MonoidalClosed.uncurry_natural_left h] at h₁
      rw [Category.assoc, sq.lift_fst, ← hl₀, ← h₁]
      exact comp_lift_const_assoc _ h _
    · rw [Category.assoc, sq.lift_snd, h₂]

end InfinityCat
