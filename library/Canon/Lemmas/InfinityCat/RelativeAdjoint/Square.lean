import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.RelativeAdjoint.EndsUnion

/-!
# Lifting squares

A square over `T` is a map out of `Δ[1] ⊗ (Δ[1] ⊗ T)`. Given two opposite sides of it and the
square over a subobject of `T`, together with a third side, it lifts over a given square in the
base: from the end `1` when cylinders have relative transport, and from the end `0` when the
subobject contains all the vertices and the edges over the first vertices of the new simplices are
coCartesian.

## Main definitions and results

* `InfinityCat.cylinderEdge`: the edge which a cylinder traces at a vertex.
* `InfinityCat.HasRelativeTransport`: the lifting of cylinders from the end `1`.
* `InfinityCat.HasRelativeTransport.exists_square`: squares from the end `1`.
* `InfinityCat.exists_lift_square_zero`: squares from the end `0`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed

namespace InfinityCat

variable {C S T T₀ X K : SSet.{u}}

/-- The edge which a cylinder traces at a vertex. -/
noncomputable abbrev cylinderEdge (g : Δ[1] ⊗ K ⟶ X) (k : K _⦋0⦌) : X _⦋1⦌ :=
  SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ g)

/-- The edge of a composite cylinder. -/
theorem cylinderEdge_whiskerLeft (f : T ⟶ K) (g : Δ[1] ⊗ K ⟶ X) (k : T _⦋0⦌) :
    cylinderEdge ((Δ[1] : SSet.{u}) ◁ f ≫ g) k = cylinderEdge g (f.app _ k) := by
  rw [cylinderEdge, cylinderEdge, lift_whiskerLeft_assoc, const_comp]

/-- Cylinders lift from their ends `1`, relative to monomorphisms, with components in `𝒳`. -/
def HasRelativeTransport (p : X ⟶ S) (𝒳 : X _⦋1⦌ → Prop) : Prop :=
  ∀ ⦃A K : SSet.{u}⦄ (i : A ⟶ K) [Mono i] (a : K ⟶ X) (H : Δ[1] ⊗ K ⟶ S) (g : Δ[1] ⊗ A ⟶ X),
    endIncl 1 K ≫ H = a ≫ p → g ≫ p = (Δ[1] : SSet.{u}) ◁ i ≫ H → endIncl 1 A ≫ g = i ≫ a →
      (∀ k, 𝒳 (cylinderEdge g k)) →
        ∃ l : Δ[1] ⊗ K ⟶ X, l ≫ p = H ∧ (Δ[1] : SSet.{u}) ◁ i ≫ l = g ∧
          endIncl 1 K ≫ l = a ∧ ∀ k, 𝒳 (cylinderEdge l k)

/-- The sides and the square over a subobject glue to a map out of the cylinder on the union of
the ends with the cylinder on the subobject. -/
theorem exists_square_desc (i : T₀ ⟶ T) [Mono i] (u : Fin 2 → (Δ[1] ⊗ T ⟶ C))
    (c : Δ[1] ⊗ (Δ[1] ⊗ T₀) ⟶ C) (q : C ⟶ S) (w : Δ[1] ⊗ (Δ[1] ⊗ T) ⟶ S)
    (hc : ∀ ε, (Δ[1] : SSet.{u}) ◁ endIncl ε T₀ ≫ c = (Δ[1] : SSet.{u}) ◁ i ≫ u ε)
    (hu : ∀ ε, u ε ≫ q = (Δ[1] : SSet.{u}) ◁ endIncl ε T ≫ w)
    (hcq : c ≫ q = (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ i) ≫ w) :
    ∃ g : Δ[1] ⊗ (endsUnion i : SSet.{u}) ⟶ C,
      (∀ ε, (Δ[1] : SSet.{u}) ◁ endsUnion.ofEnd i ε ≫ g = u ε) ∧
        (Δ[1] : SSet.{u}) ◁ endsUnion.ofCylinder i ≫ g = c ∧
          g ≫ q = Δ[1] ◁ (endsUnion i).ι ≫ w := by
  obtain ⟨g', hg'u, hg'c⟩ := endsUnion.exists_desc (Z := (ihom (Δ[1] : SSet.{u})).obj C) i
    (fun ε => curry (u ε)) (curry c) fun ε => by
      rw [← curry_natural_left, ← curry_natural_left, hc]
  have hgu : ∀ ε, (Δ[1] : SSet.{u}) ◁ endsUnion.ofEnd i ε ≫ uncurry g' = u ε := fun ε => by
    rw [← uncurry_natural_left, hg'u, uncurry_curry]
  have hgc : (Δ[1] : SSet.{u}) ◁ endsUnion.ofCylinder i ≫ uncurry g' = c := by
    rw [← uncurry_natural_left, hg'c, uncurry_curry]
  refine ⟨uncurry g', hgu, hgc, curry_injective (endsUnion.hom_ext i (fun ε => ?_) ?_)⟩
  · rw [← curry_natural_left, ← curry_natural_left, ← Category.assoc _ (uncurry g') q, hgu,
      ← whiskerLeft_comp_assoc, endsUnion.ofEnd_ι, hu]
  · rw [← curry_natural_left, ← curry_natural_left, ← Category.assoc _ (uncurry g') q, hgc,
      ← whiskerLeft_comp_assoc, endsUnion.ofCylinder_ι, hcq]

/-- From the end `1`: a square lifts when two sides, the square over a subobject and the end are
given, with components of the transported class. -/
theorem HasRelativeTransport.exists_square {q : C ⟶ S} {𝒞 : C _⦋1⦌ → Prop}
    (hC : HasRelativeTransport q 𝒞) (i : T₀ ⟶ T) [Mono i] (u : Fin 2 → (Δ[1] ⊗ T ⟶ C))
    (c : Δ[1] ⊗ (Δ[1] ⊗ T₀) ⟶ C) (a : Δ[1] ⊗ T ⟶ C) (w : Δ[1] ⊗ (Δ[1] ⊗ T) ⟶ S)
    (hc : ∀ ε, (Δ[1] : SSet.{u}) ◁ endIncl ε T₀ ≫ c = (Δ[1] : SSet.{u}) ◁ i ≫ u ε)
    (hua : ∀ ε, endIncl 1 T ≫ u ε = endIncl ε T ≫ a)
    (hca : endIncl 1 _ ≫ c = (Δ[1] : SSet.{u}) ◁ i ≫ a)
    (hu : ∀ ε, u ε ≫ q = (Δ[1] : SSet.{u}) ◁ endIncl ε T ≫ w)
    (hcq : c ≫ q = (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ i) ≫ w)
    (haq : a ≫ q = endIncl 1 _ ≫ w)
    (hu𝒞 : ∀ ε k, 𝒞 (cylinderEdge (u ε) k)) (hc𝒞 : ∀ k, 𝒞 (cylinderEdge c k)) :
    ∃ H : Δ[1] ⊗ (Δ[1] ⊗ T) ⟶ C, H ≫ q = w ∧
      (∀ ε, (Δ[1] : SSet.{u}) ◁ endIncl ε T ≫ H = u ε) ∧
        (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ i) ≫ H = c ∧ endIncl 1 _ ≫ H = a := by
  obtain ⟨g, hgu, hgc, hgq⟩ := exists_square_desc i u c q w hc hu hcq
  obtain ⟨H, hHq, hHA, hHa, -⟩ := hC (endsUnion i).ι a w g haq.symm hgq
    (endsUnion.hom_ext i (fun ε => by
      rw [endIncl_naturality_assoc, hgu, ← Category.assoc _ (endsUnion i).ι, endsUnion.ofEnd_ι,
        hua])
      (by
      rw [endIncl_naturality_assoc, hgc, ← Category.assoc _ (endsUnion i).ι,
        endsUnion.ofCylinder_ι, hca]))
    (fun k => by
      rcases endsUnion.vertex_cases i (k := k) with ⟨ε, b, rfl⟩ | ⟨b, rfl⟩
      · rw [← cylinderEdge_whiskerLeft, hgu]
        exact hu𝒞 ε b
      · rw [← cylinderEdge_whiskerLeft, hgc]
        exact hc𝒞 b)
  refine ⟨H, hHq, fun ε => ?_, ?_, hHa⟩
  · rw [← endsUnion.ofEnd_ι i ε, whiskerLeft_comp_assoc, hHA, hgu]
  · rw [← endsUnion.ofCylinder_ι i, whiskerLeft_comp_assoc, hHA, hgc]

/-- From the end `0`: a square lifts when two sides, the square over a simplicial subset with all
the vertices and the end are given, and the edges over the first vertices of the new simplices
are coCartesian. -/
theorem exists_lift_square_zero {q : C ⟶ S} [InnerFibration q] {B : SSet.{u}} (A : B.Subcomplex)
    (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (u : Fin 2 → (Δ[1] ⊗ B ⟶ C))
    (c : Δ[1] ⊗ (Δ[1] ⊗ (A : SSet.{u})) ⟶ C) (a : Δ[1] ⊗ B ⟶ C)
    (w : Δ[1] ⊗ (Δ[1] ⊗ B) ⟶ S)
    (hc : ∀ ε, (Δ[1] : SSet.{u}) ◁ endIncl ε (A : SSet.{u}) ≫ c =
      (Δ[1] : SSet.{u}) ◁ A.ι ≫ u ε)
    (hua : ∀ ε, endIncl 0 B ≫ u ε = endIncl ε B ≫ a)
    (hca : endIncl 0 _ ≫ c = (Δ[1] : SSet.{u}) ◁ A.ι ≫ a)
    (hu : ∀ ε, u ε ≫ q = (Δ[1] : SSet.{u}) ◁ endIncl ε B ≫ w)
    (hcq : c ≫ q = (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ A.ι) ≫ w)
    (haq : a ≫ q = endIncl 0 _ ≫ w)
    (hedge : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∉ A.obj (op ⦋n + 1⦌) → ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge q (cylinderEdge c
        (t, ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hA _⟩))) :
    ∃ H : Δ[1] ⊗ (Δ[1] ⊗ B) ⟶ C, H ≫ q = w ∧
      (∀ ε, (Δ[1] : SSet.{u}) ◁ endIncl ε B ≫ H = u ε) ∧
        (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ A.ι) ≫ H = c ∧ endIncl 0 _ ≫ H = a := by
  obtain ⟨g, hgu, hgc, hgq⟩ := exists_square_desc A.ι u c q w hc hu hcq
  have hvert : ∀ b : (Δ[1] ⊗ B : SSet.{u}) _⦋0⦌, b ∈ (endsUnion A.ι).obj (op ⦋0⦌) := fun b =>
    Or.inr ⟨(b.1, ⟨b.2, hA _⟩), rfl⟩
  obtain ⟨H, hHA, hHa, hHq⟩ := exists_lift_homotopy_zero (p := q) (endsUnion A.ι) hvert g a w
    (endsUnion.hom_ext _ (fun ε => by
      rw [endIncl_naturality_assoc, hgu, ← Category.assoc _ (endsUnion A.ι).ι, endsUnion.ofEnd_ι,
        hua])
      (by
      rw [endIncl_naturality_assoc, hgc, ← Category.assoc _ (endsUnion A.ι).ι,
        endsUnion.ofCylinder_ι, hca]))
    hgq haq
    (fun k b _ hb => by
      have hb₂ : b.2 ∉ A.obj (op ⦋k + 1⦌) := fun h => hb (Or.inr ⟨(b.1, ⟨b.2, h⟩), rfl⟩)
      let z : (Δ[1] ⊗ (A : SSet.{u}) : SSet.{u}) _⦋0⦌ :=
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op b.1,
          ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op b.2, hA _⟩)
      have e : (⟨(Δ[1] ⊗ B : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op b,
          hvert _⟩ : (endsUnion A.ι : SSet.{u}) _⦋0⦌) = (endsUnion.ofCylinder A.ι).app _ z :=
        Subtype.ext (Prod.ext rfl rfl)
      refine (congrArg (fun z => IsCoCartesianEdge q (cylinderEdge g z)) e).mpr ?_
      rw [← cylinderEdge_whiskerLeft, hgc]
      exact hedge k b.2 hb₂ _)
  refine ⟨H, hHq, fun ε => ?_, ?_, hHa⟩
  · rw [← endsUnion.ofEnd_ι A.ι ε, whiskerLeft_comp_assoc, hHA, hgu]
  · rw [← endsUnion.ofCylinder_ι A.ι, whiskerLeft_comp_assoc, hHA, hgc]

end InfinityCat
