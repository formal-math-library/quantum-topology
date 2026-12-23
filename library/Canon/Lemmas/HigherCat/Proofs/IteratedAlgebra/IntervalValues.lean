import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.CartesianFamily
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.InertArrows
import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.InfinityCat.FamilyColimitLocalisation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.SectionTransformation
import Canon.Lemmas.SatakeTheory.Tori.Orbit.TransportAlong

/-!
# The values of a Cartesian structure at the intervals of an object

Let `q : Y ⟶ N(Δⁿ)ᵒᵖ` be a `Δⁿ`-monoidal infinity-category with a Cartesian structure `ϖ : Y ⟶ X`.
An object of `Y` over `I` has restrictions to the intervals of `I`, and their values under `ϖ` form
a functor from the intervals to `X`.  So `Y` maps to the family of such functors, and for algebras
this is the functor that the values of the algebra give.

See more: Lurie, *Higher algebra*, Construction 2.4.1.4 and Proposition 2.4.2.5.

## Main definitions and results

* `InfinityCat.InertArrow.functors n X`: the family of functors from the intervals to `X`.
* `InfinityCat.InertArrow.values`: the functors of the objects of `Y`.
* `InfinityCat.InertArrow.ofDiagram`: the functors of a diagram.
* `InfinityCat.InertArrow.areNaturallyEquivalentOver_comp_values`: they agree for algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  SatakeTheory

noncomputable section

namespace InfinityCat

namespace InertArrow

variable {n : ℕ} {K Y X : SSet.{u}} {q : Y ⟶ nerve (DeltaN.{u} n)ᵒᵖ} {ϖ : Y ⟶ X}

/-! ### Functors from the inert arrows out of an object -/

/-- The pairs of a simplex of `K` and a chain of inert arrows from its image. -/
abbrev pairs (σ : K ⟶ nerve (DeltaN.{u} n)ᵒᵖ) : SSet.{u} :=
  (matchedPairs σ (nerveMap (source.{u} n)) : SSet.{u})

/-- The simplex of a pair. -/
abbrev pairs.fst (σ : K ⟶ nerve (DeltaN.{u} n)ᵒᵖ) : pairs σ ⟶ K :=
  (matchedPairs σ (nerveMap (source.{u} n))).ι ≫ CartesianMonoidalCategory.fst _ _

/-- The chain of inert arrows of a pair. -/
abbrev pairs.snd (σ : K ⟶ nerve (DeltaN.{u} n)ᵒᵖ) : pairs σ ⟶ nerve (InertArrow.{u} n) :=
  (matchedPairs σ (nerveMap (source.{u} n))).ι ≫ CartesianMonoidalCategory.snd _ _

/-- The two parts of a pair have the same image. -/
theorem pairs.condition (σ : K ⟶ nerve (DeltaN.{u} n)ᵒᵖ) :
    pairs.fst σ ≫ σ = pairs.snd σ ≫ nerveMap (source n) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2

/-- The family of the functors to `X` from the inert arrows out of an object. -/
abbrev functors (n : ℕ) (X : SSet.{u}) : SSet.{u} :=
  sectionFamily (nerveMap (source.{u} n))
    (CartesianMonoidalCategory.snd X (nerve (InertArrow.{u} n)))

/-- The projection of the family. -/
abbrev functorsProj (n : ℕ) (X : SSet.{u}) : functors n X ⟶ nerve (DeltaN.{u} n)ᵒᵖ :=
  SectionFamily.proj _ _

/-- The map to the family with given values. -/
def ofValues {σ : K ⟶ nerve (DeltaN.{u} n)ᵒᵖ} (g : pairs σ ⟶ X) : K ⟶ functors n X :=
  SectionFamily.lift (σ := σ) (CartesianMonoidalCategory.lift g (pairs.snd σ)) (lift_snd _ _)

/-- This is a map over the base. -/
theorem ofValues_comp {σ : K ⟶ nerve (DeltaN.{u} n)ᵒᵖ} (g : pairs σ ⟶ X) :
    ofValues g ≫ functorsProj n X = σ :=
  rfl

/-- Naturally equivalent values give naturally equivalent maps to the family. -/
theorem areNaturallyEquivalentOver_ofValues [Quasicategory X] {σ : K ⟶ nerve (DeltaN.{u} n)ᵒᵖ}
    {g g' : pairs σ ⟶ X} (h : AreNaturallyEquivalent g g') :
    AreNaturallyEquivalentOver (functorsProj n X) (ofValues g) (ofValues g') :=
  SectionFamily.areNaturallyEquivalentOver_lift _ _ (isCoCartesianFibration_snd _ _)
    (areNaturallyEquivalentOver_snd (by rw [lift_snd, lift_snd]) (by rwa [lift_fst, lift_fst]))

/-- The pairs over a map. -/
def pairs.map {L : SSet.{u}} {σ : K ⟶ nerve (DeltaN.{u} n)ᵒᵖ} {τ : L ⟶ nerve (DeltaN.{u} n)ᵒᵖ}
    (a : L ⟶ K) (h : a ≫ σ = τ) : pairs τ ⟶ pairs σ :=
  Subcomplex.lift (CartesianMonoidalCategory.lift (pairs.fst τ ≫ a) (pairs.snd τ)) (by
    rintro d _ ⟨(y : (pairs τ).obj d), rfl⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h d) y.1.1).trans
      (SectionFamily.mem_matchedPairs.1 y.2))

/-- A composite with the map to the family is given by the composites of the values. -/
theorem comp_ofValues {L : SSet.{u}} {σ : K ⟶ nerve (DeltaN.{u} n)ᵒᵖ}
    {τ : L ⟶ nerve (DeltaN.{u} n)ᵒᵖ} (a : L ⟶ K) (h : a ≫ σ = τ) (g : pairs σ ⟶ X) :
    a ≫ ofValues g = ofValues (pairs.map a h ≫ g) := by
  refine SectionFamily.hom_ext h fun {d} z y h₁ h₂ => ?_
  refine (SectionFamily.eval_lift (CartesianMonoidalCategory.lift g (pairs.snd σ)) (lift_snd _ _)
    (a.app d z) y h₁ h₁.symm).trans ?_
  exact (SectionFamily.eval_lift (CartesianMonoidalCategory.lift (pairs.map a h ≫ g) (pairs.snd τ))
    (lift_snd _ _) z y h₂ h₂.symm).symm

/-- The map to the family carries an edge to a coCartesian edge if its values at the morphisms with
an active target part are invertible. -/
theorem isCoCartesianEdge_ofValues [Quasicategory X] {σ : K ⟶ nerve (DeltaN.{u} n)ᵒᵖ}
    (g : pairs σ ⟶ X) {e : K _⦋1⦌} (he : ∀ {a b : InertArrow.{u} n} (f : a ⟶ b) (h),
      (source n).IsCartesian ((source n).map f) f →
        X.IsInvertibleEdge (g.app _ ⟨(e, ComposableArrows.mk₁ f), h⟩)) :
    IsCoCartesianEdge (functorsProj n X) ((ofValues g).app _ e) :=
  SectionFamily.isCoCartesianEdge_lift (isCoCartesianFibration_snd _ _) _ _ e
    fun f h hf => isCoCartesianEdge_snd_of_invertible (he f h hf)

/-- The identities, as inert arrows. -/
def whole (n : ℕ) : (DeltaN.{u} n)ᵒᵖ ⥤ InertArrow.{u} n where
  obj I := ⟨Arrow.mk (𝟙 I), fun _ _ => (Nat.zero_add _).symm⟩
  map f := ObjectProperty.homMk (Arrow.homMk f f (by simp))

/-- The simplices of `K` with the identities. -/
def toPairs (σ : K ⟶ nerve (DeltaN.{u} n)ᵒᵖ) : K ⟶ pairs σ :=
  Subcomplex.lift (CartesianMonoidalCategory.lift (𝟙 K) (σ ≫ nerveMap (whole n))) (by
    rintro d _ ⟨y, rfl⟩
    rfl)

/-- The values at the identities. -/
def evalWhole (n : ℕ) (X : SSet.{u}) : functors n X ⟶ X :=
  SectionFamily.valueMap (𝟙 _) (functorsProj n X ≫ nerveMap (whole n)) (Category.id_comp _) ≫
    CartesianMonoidalCategory.fst _ _

/-- The value at the identities. -/
theorem ofValues_evalWhole {σ : K ⟶ nerve (DeltaN.{u} n)ᵒᵖ} (g : pairs σ ⟶ X) :
    ofValues g ≫ evalWhole n X = toPairs σ ≫ g := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun (z : K.obj d) => ?_
  let y : (nerve (InertArrow.{u} n)).obj d := (nerveMap (whole n)).app d (σ.app d z)
  have h : (nerveMap (source n)).app d y = σ.app d z := rfl
  exact congrArg Prod.fst (SectionFamily.eval_lift (CartesianMonoidalCategory.lift g (pairs.snd σ))
    (lift_snd _ _) z y h h.symm)

/-! ### The functors given by a diagram -/

variable (M : nerve (DeltaN.{u} n)ᵒᵖ ⟶ X)

/-- The functors from the inert arrows out of the objects that a diagram gives. -/
def ofDiagram : nerve (DeltaN.{u} n)ᵒᵖ ⟶ functors n X :=
  ofValues (pairs.snd (𝟙 (nerve (DeltaN.{u} n)ᵒᵖ)) ≫ nerveMap (target n) ≫ M)

/-- The functors that a diagram gives form a coCartesian edge over every inert edge. -/
theorem isCoCartesianEdge_ofDiagram [Quasicategory X] {e : (nerve (DeltaN.{u} n)ᵒᵖ) _⦋1⦌}
    (he : NDelta.IsInertEdge e) :
    IsCoCartesianEdge (functorsProj n X) ((ofDiagram M).app _ e) := by
  refine isCoCartesianEdge_ofValues _ fun {x y} f hf hf' => ?_
  have h₁ : e = (nerveMap (source n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := hf
  subst h₁
  have := isIso_right_of_isCartesian f hf' he
  obtain ⟨J⟩ : (nerve (DeltaN.{u} n)ᵒᵖ).IsInvertibleEdge (ComposableArrows.mk₁ f.hom.right) :=
    isInvertibleEdge_nerve_mk₁ _
  exact ⟨(J.map M).ofEq (congrArg (M.app (op ⦋1⦌)) (nerveMap_app_mk₁ (target n) f).symm)⟩

/-- The functors that a diagram gives have its values at the identities. -/
theorem ofDiagram_evalWhole : ofDiagram M ≫ evalWhole n X = M :=
  ofValues_evalWhole _

/-! ### The functors given by an object -/

/-- The objects of `Y` can be restricted to intervals. -/
theorem exists_push (hq : IsCoCartesianFibration q) : ∃ e : pairs q ⟶ Y,
    IsTransportOf q (restriction n) (pairs.snd q) (pairs.fst q) e ∧
      ∀ z : (pairs q) _⦋1⦌, IsCoCartesianEdge q z.1.1 → IsCoCartesianEdge q (e.app _ z) := by
  obtain ⟨H, hH, hH₀, -, hHe, hc⟩ := exists_transport_along hq (restriction n) _ _
    (pairs.condition q)
  exact ⟨_, ⟨H, hH, hH₀, rfl, hHe⟩, hc⟩

/-- The restrictions of the objects of `Y` to intervals. -/
def push (hq : IsCoCartesianFibration q) : pairs q ⟶ Y := (exists_push hq).choose

/-- Restriction is transport along the inert arrows. -/
theorem isTransportOf_push (hq : IsCoCartesianFibration q) :
    IsTransportOf q (restriction n) (pairs.snd q) (pairs.fst q) (push hq) :=
  (exists_push hq).choose_spec.1

/-- Restriction keeps coCartesian edges. -/
theorem isCoCartesianEdge_push (hq : IsCoCartesianFibration q) {e : (pairs q) _⦋1⦌}
    (he : IsCoCartesianEdge q e.1.1) : IsCoCartesianEdge q ((push hq).app _ e) :=
  (exists_push hq).choose_spec.2 e he

/-- The values of `ϖ` at the restrictions of the objects of `Y` to intervals. -/
def values (hq : IsCoCartesianFibration q) (ϖ : Y ⟶ X) : Y ⟶ functors n X :=
  ofValues (push hq ≫ ϖ)

/-- For a Cartesian structure the values send coCartesian edges to such edges. -/
theorem isCoCartesianEdge_values [Quasicategory X] (h : IsCartesianFamily q ϖ) {e : Y _⦋1⦌}
    (he : IsCoCartesianEdge q e) : IsCoCartesianEdge (functorsProj n X)
      ((values h.isDeltaMonoidal.isCoCartesianFibration ϖ).app _ e) := by
  have hq := h.isDeltaMonoidal.isCoCartesianFibration
  refine isCoCartesianEdge_ofValues _ fun {x y} f hf hf' =>
    h.isInvertibleEdge (isCoCartesianEdge_push hq he) ?_
  have h₁ : q.app _ ((push hq).app _ ⟨(e, ComposableArrows.mk₁ f), hf⟩) =
      (nerveMap (target n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (isTransportOf_push hq).comp_eq _)
      (⟨(e, ComposableArrows.mk₁ f), hf⟩ : (pairs q) _⦋1⦌)
  exact (congrArg NDelta.IsActiveEdge h₁).mpr (isActive_of_isCartesian f hf')

/-- Restriction to the whole interval does nothing. -/
theorem areNaturallyEquivalentOver_toPairs_push (hq : IsCoCartesianFibration q) :
    AreNaturallyEquivalentOver q (𝟙 Y) (toPairs q ≫ push hq) := by
  have h := (isTransportOf_push hq).comp_left (toPairs q)
  exact IsTransportOf.equivalent_of_id (F := 𝟭 _) (t := q) hq (h.whiskerLeft (u := whole n))

/-- The values at the identities. -/
theorem values_evalWhole (hq : IsCoCartesianFibration q) :
    values hq ϖ ≫ evalWhole n X = toPairs q ≫ push hq ≫ ϖ :=
  ofValues_evalWhole _

variable {A : nerve (DeltaN.{u} n)ᵒᵖ ⟶ Y} (hA : A ≫ q = 𝟙 _)
  (hA' : ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge q (A.app _ e))

include hA hA'

/-- An algebra is transported along the inert arrows to itself. -/
theorem isTransportOf_restriction : IsTransportOf q (restriction n)
    (𝟙 (nerve (InertArrow.{u} n))) (nerveMap (source n) ≫ A) (nerveMap (target n) ≫ A) := by
  refine ⟨nerveHomotopy (restriction n) ≫ A, ?_, ?_, ?_, fun k => ?_⟩
  · rw [Category.assoc, hA, Category.comp_id, id_whiskerRight, Category.id_comp]
  · rw [← Category.assoc, ι₀_nerveHomotopy]
  · rw [← Category.assoc, ι₁_nerveHomotopy]
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective k
    rw [← Category.assoc, SSet.yonedaEquiv_comp, component_nerveHomotopy]
    exact hA' _ a.property

/-- The functors that an algebra gives are those of its diagram. -/
theorem areNaturallyEquivalentOver_comp_values [Quasicategory X] (hq : IsCoCartesianFibration q) :
    AreNaturallyEquivalentOver (functorsProj n X) (A ≫ values hq ϖ) (ofDiagram (A ≫ ϖ)) := by
  rw [values, comp_ofValues A hA]
  refine areNaturallyEquivalentOver_ofValues ?_
  have h₁ := (isTransportOf_push hq).comp_left (pairs.map A hA)
  have h₂ := (isTransportOf_restriction hA hA').comp_left (pairs.snd (𝟙 (nerve (DeltaN.{u} n)ᵒᵖ)))
  have h₃ : pairs.map A hA ≫ pairs.fst q =
      pairs.snd (𝟙 (nerve (DeltaN.{u} n)ᵒᵖ)) ≫ nerveMap (source n) ≫ A :=
    (congrArg (· ≫ A) (pairs.condition (𝟙 _))).trans (Category.assoc _ _ _)
  rw [Category.comp_id] at h₂
  have := hq.1
  have h := h₁.equivalent hq h₂ (h₃ ▸ AreNaturallyEquivalentOver.refl q _)
  exact h.areNaturallyEquivalent.comp_right ϖ

end InertArrow

end InfinityCat
