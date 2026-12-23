import Canon.Lemmas.FurtherTheory.DefectTQFT.PointWeights
import Canon.Lemmas.StateSum.TwoThree

/-!
# The pentagon identity of the weights of the points

The weights of the two points of the orbifold datum of a spherical category are, up to dimensions,
the entries of the F-matrix and of its inverse.  Both satisfy the pentagon identity: on the boundary
of a simplex `01234` the two tetrahedra that share the face `024` weigh as much as the three that
share the edge `13`.

## Main results

* `FurtherNotions.PointPentagon.sum_negWeight_mul_negWeight`: the identity of closed diagrams with the
  associator.
* `FurtherNotions.PointPentagon.sum_weight_mul_weight`: the identity of the weights.
-/

open CategoryTheory MonoidalCategory TensorNetwork StateSum DefectTQFT
open FurtherTheory.AssociatorBlocks FurtherTheory.PointWeights

universe u u₁ v₁

noncomputable section

namespace FurtherNotions.PointPentagon

section Diagrams

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The pentagon identity with the naturality of the associator and the exchange of whiskerings, for
a tree that opens on the left and closes on the right. -/
@[reassoc]
theorem hom_comp_whiskerLeft_pentagon {A B D E X Y : C} (x : X ⟶ A ⊗ B) (y : D ⊗ E ⟶ Y) :
    (x ▷ D) ▷ E ≫ (α_ A B D).hom ▷ E ≫ (α_ A (B ⊗ D) E).hom ≫ A ◁ (α_ B D E).hom ≫
        A ◁ (B ◁ y) =
      (α_ X D E).hom ≫ X ◁ y ≫ x ▷ Y ≫ (α_ A B Y).hom := by
  rw [pentagon_assoc, ← associator_naturality_right, associator_naturality_left_assoc,
    whisker_exchange_assoc]

variable {k : Type u} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k)

/-- **The pentagon identity of closed diagrams with the associator.**  Morphisms are given at the
six outer triangles of the simplex `01234` and dual pairs at the four inner ones, and the object of
the edge `13` runs over members `Q j` for which the completeness relation holds. -/
theorem sum_negWeight_mul_negWeight {J : Type*} [Fintype J] {Q : J → C} {ι : Type*} [Fintype ι]
    {κ μ ν : J → Type*} [∀ j, Fintype (κ j)] [∀ j, Fintype (μ j)] [∀ j, Fintype (ν j)]
    {e01 e02 e03 e04 e12 e14 e23 e24 e34 : C} (y012 : e12 ⊗ e01 ⟶ e02) (y023 : e23 ⊗ e02 ⟶ e03)
    (y034 : e34 ⊗ e03 ⟶ e04) (x234 : e24 ⟶ e34 ⊗ e23) (x124 : e14 ⟶ e24 ⊗ e12)
    (x014 : e04 ⟶ e14 ⊗ e01) (b024 : ι → (e04 ⟶ e24 ⊗ e02)) (c024 : ι → (e24 ⊗ e02 ⟶ e04))
    (h024 : IsDualPair (tracePairing tr e04 (e24 ⊗ e02)) b024 c024)
    (b123 : ∀ j, κ j → (Q j ⟶ e23 ⊗ e12)) (c123 : ∀ j, κ j → (e23 ⊗ e12 ⟶ Q j))
    (b013 : ∀ j, μ j → (e03 ⟶ Q j ⊗ e01)) (c013 : ∀ j, μ j → (Q j ⊗ e01 ⟶ e03))
    (h013 : ∀ j, IsDualPair (tracePairing tr e03 (Q j ⊗ e01)) (b013 j) (c013 j))
    (b134 : ∀ j, ν j → (e14 ⟶ e34 ⊗ Q j)) (c134 : ∀ j, ν j → (e34 ⊗ Q j ⟶ e14))
    (h134 : ∀ j, IsDualPair (tracePairing tr e14 (e34 ⊗ Q j)) (b134 j) (c134 j))
    (hcompl : ∑ j, tr (Q j) (𝟙 (Q j)) • ∑ i, c123 j i ≫ b123 j i = 𝟙 (e23 ⊗ e12)) :
    ∑ m, negWeight tr e02 e03 e23 e34 e24 e04 x234 (b024 m) y034 y023 *
        negWeight tr e01 e02 e12 e24 e14 e04 x124 x014 (c024 m) y012 =
      ∑ j, tr (Q j) (𝟙 (Q j)) * ∑ p, ∑ q, ∑ r,
        negWeight tr e01 e02 e12 e23 (Q j) e03 (b123 j p) (b013 j q) y023 y012 *
        negWeight tr e01 e03 (Q j) e34 e14 e04 (b134 j r) x014 y034 (c013 j q) *
          negWeight tr e12 (Q j) e23 e34 e24 e14 x234 x124 (c134 j r) (c123 j p) := by
  have hL : ∑ m, negWeight tr e02 e03 e23 e34 e24 e04 x234 (b024 m) y034 y023 *
        negWeight tr e01 e02 e12 e24 e14 e04 x124 x014 (c024 m) y012 =
      tr e04 ((x014 ≫ x124 ▷ e01 ≫ (α_ e24 e12 e01).hom ≫ e24 ◁ y012) ≫
        x234 ▷ e02 ≫ (α_ e34 e23 e02).hom ≫ e34 ◁ y023 ≫ y034) := by
    rw [← sum_tr_comp_mul_tr_comp tr h024]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [negWeight, Category.assoc]
    exact mul_comm _ _
  have hR (j p) : ∑ q, ∑ r,
        negWeight tr e01 e02 e12 e23 (Q j) e03 (b123 j p) (b013 j q) y023 y012 *
        negWeight tr e01 e03 (Q j) e34 e14 e04 (b134 j r) x014 y034 (c013 j q) *
          negWeight tr e12 (Q j) e23 e34 e24 e14 x234 x124 (c134 j r) (c123 j p) =
      negWeight tr e01 e03 (Q j) e34 e14 e04
        (x124 ≫ x234 ▷ e12 ≫ (α_ e34 e23 e12).hom ≫ e34 ◁ c123 j p) x014 y034
        (b123 j p ▷ e01 ≫ (α_ e23 e12 e01).hom ≫ e23 ◁ y012 ≫ y023) := by
    have hr (q) : ∑ r,
        negWeight tr e01 e02 e12 e23 (Q j) e03 (b123 j p) (b013 j q) y023 y012 *
        negWeight tr e01 e03 (Q j) e34 e14 e04 (b134 j r) x014 y034 (c013 j q) *
          negWeight tr e12 (Q j) e23 e34 e24 e14 x234 x124 (c134 j r) (c123 j p) =
        negWeight tr e01 e03 (Q j) e34 e14 e04
          (x124 ≫ x234 ▷ e12 ≫ (α_ e34 e23 e12).hom ≫ e34 ◁ c123 j p) x014 y034 (c013 j q) *
        tr e03 (b013 j q ≫ b123 j p ▷ e01 ≫ (α_ e23 e12 e01).hom ≫ e23 ◁ y012 ≫ y023) := by
      have h := sum_tr_comp_mul_apply tr (h134 j)
        (x124 ≫ x234 ▷ e12 ≫ (α_ e34 e23 e12).hom ≫ e34 ◁ c123 j p)
        ((((negWeightₗ tr e01 e03 (Q j) e34 e14 e04).flip x014).flip y034).flip (c013 j q))
      simp only [LinearMap.flip_apply, negWeightₗ_apply] at h
      rw [← h, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [negWeight, Category.assoc]
      ring
    rw [Finset.sum_congr rfl fun q _ => hr q]
    have h := sum_apply_mul_tr_comp tr (h013 j)
      (b123 j p ▷ e01 ≫ (α_ e23 e12 e01).hom ≫ e23 ◁ y012 ≫ y023)
      (negWeightₗ tr e01 e03 (Q j) e34 e14 e04
        (x124 ≫ x234 ▷ e12 ≫ (α_ e34 e23 e12).hom ≫ e34 ◁ c123 j p) x014 y034)
    simpa only [negWeightₗ_apply] using h
  have hM (j p) : negWeight tr e01 e03 (Q j) e34 e14 e04
        (x124 ≫ x234 ▷ e12 ≫ (α_ e34 e23 e12).hom ≫ e34 ◁ c123 j p) x014 y034
        (b123 j p ▷ e01 ≫ (α_ e23 e12 e01).hom ≫ e23 ◁ y012 ≫ y023) =
      tr e04 ((x014 ≫ x124 ▷ e01 ≫ x234 ▷ e12 ▷ e01 ≫ (α_ e34 e23 e12).hom ▷ e01) ≫
        (e34 ◁ (c123 j p ≫ b123 j p)) ▷ e01 ≫ (α_ e34 (e23 ⊗ e12) e01).hom ≫
          e34 ◁ (α_ e23 e12 e01).hom ≫ e34 ◁ e23 ◁ y012 ≫ e34 ◁ y023 ≫ y034) := by
    rw [negWeight]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      associator_naturality_middle_assoc]
  rw [hL, Finset.sum_congr rfl fun j _ => by
    rw [Finset.sum_congr rfl fun p _ => (hR j p).trans (hM j p)]]
  rw [sum_mul_sum_tr_whisker tr Finset.univ (fun j => tr (Q j) (𝟙 (Q j)))
    (fun j p => c123 j p ≫ b123 j p), hcompl]
  congr 1
  simp only [Category.assoc, whiskerLeft_id, id_whiskerRight, Category.id_comp]
  rw [hom_comp_whiskerLeft_pentagon_assoc]

end Diagrams

section Weights

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {N : ℕ} {S : Fin N → C}
  {hS : ∀ i, IsSimpleObject k (S i)} {ε : ℤˣ}

attribute [local instance] IsAdditiveSpherical.finite_hom

/-- Where a weight is not zero the four faces agree on the six edges. -/
theorem edges_of_ne_zero {s₀ s₁ s₂ s₃ : TriangleColour k S}
    (h : sphericalPointWeight S hS ε ![s₀, s₁, s₂, s₃] ≠ 0) :
    (s₀.1.1 = s₁.1.1 ∧ s₀.1.2.1 = s₂.1.1 ∧ s₀.1.2.2 = s₃.1.1) ∧ s₁.1.2.1 = s₂.1.2.1 ∧
      s₁.1.2.2 = s₃.1.2.1 ∧ s₂.1.2.2 = s₃.1.2.2 := by
  by_contra hs
  refine h ?_
  rw [sphericalPointWeight]
  repeat refine Finset.sum_eq_zero fun _ _ => ?_
  refine if_neg fun hc => hs ?_
  obtain ⟨h1, h3, h0, h2⟩ := hc
  obtain rfl : s₀ = _ := h0
  obtain rfl : s₁ = _ := h1
  obtain rfl : s₂ = _ := h2
  obtain rfl : s₃ = _ := h3
  exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- A sum over coloured triangles to which only those with given colours contribute. -/
theorem sum_eq_sum_of_colours (x : Fin N × Fin N × Fin N) {F : TriangleColour k S → k}
    (h : ∀ s, F s ≠ 0 → s.1 = x) : ∑ s, F s = ∑ i, F ⟨x, i⟩ := by
  rw [Fintype.sum_sigma]
  exact Fintype.sum_eq_single x fun y hy => Finset.sum_eq_zero fun i _ =>
    of_not_not fun h0 => hy (h ⟨y, i⟩ h0)

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- A sum over the three coloured triangles at the edge `13` of the simplex `01234` to which only
those with the colours of the other edges contribute. -/
theorem sum_eq_sum_of_edges (e01 e03 e12 e14 e23 e34 : Fin N)
    {F : TriangleColour k S → TriangleColour k S → TriangleColour k S → k}
    (h : ∀ p q r, F p q r ≠ 0 → p.1 = (e23, p.1.2.1, e12) ∧ q.1 = (p.1.2.1, e03, e01) ∧
      r.1 = (e34, e14, p.1.2.1)) :
    ∑ p, ∑ q, ∑ r, F p q r =
      ∑ j, ∑ p, ∑ q, ∑ r, F ⟨(e23, j, e12), p⟩ ⟨(j, e03, e01), q⟩ ⟨(e34, e14, j), r⟩ := by
  rw [Fintype.sum_sigma]
  refine (Fintype.sum_of_injective (fun j => (e23, j, e12)) (fun i j hij => by simpa using hij) _ _
    (fun x hx => ?_) fun j => Finset.sum_congr rfl fun p _ => ?_).symm
  · refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ =>
      of_not_not fun h0 => hx ⟨x.2.1, (h _ _ _ h0).1.symm⟩
  · refine Eq.symm ((sum_eq_sum_of_colours (j, e03, e01) fun q hq => ?_).trans
      (Finset.sum_congr rfl fun q _ => sum_eq_sum_of_colours _ fun r hr => (h _ _ _ hr).2.2))
    obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    exact (h _ _ _ hr).2.1

variable (hC : IsSemisimpleSpherical k C) (hne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
  (hall : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i))

include hC hne hall

/-- The pentagon identity for given colours of the nine outer edges. -/
theorem sum_weight_mul_weight_of_edges {e01 e02 e03 e04 e12 e14 e23 e24 e34 : Fin N}
    (s012 s014 s023 s034 s124 s234) :
    ∑ m, sphericalPointWeight S hS ε ![⟨(e34, e24, e23), s234⟩, ⟨(e34, e04, e03), s034⟩,
          ⟨(e24, e04, e02), m⟩, ⟨(e23, e03, e02), s023⟩] *
        sphericalPointWeight S hS ε ![⟨(e24, e14, e12), s124⟩, ⟨(e24, e04, e02), m⟩,
          ⟨(e14, e04, e01), s014⟩, ⟨(e12, e02, e01), s012⟩] =
      ∑ j, PivotalCategoryB.scalarDim k (S j) * ∑ p, ∑ q, ∑ r,
        sphericalPointWeight S hS ε ![⟨(e23, j, e12), p⟩, ⟨(e23, e03, e02), s023⟩,
          ⟨(j, e03, e01), q⟩, ⟨(e12, e02, e01), s012⟩] *
        sphericalPointWeight S hS ε ![⟨(e34, e14, j), r⟩, ⟨(e34, e04, e03), s034⟩,
          ⟨(e14, e04, e01), s014⟩, ⟨(j, e03, e01), q⟩] *
        sphericalPointWeight S hS ε ![⟨(e34, e24, e23), s234⟩, ⟨(e34, e14, j), r⟩,
          ⟨(e24, e14, e12), s124⟩, ⟨(e23, j, e12), p⟩] := by
  choose δ hδ using fun a b c : Fin N => exists_isTraceDual hC.2.1 (basis k S a b c)
  have hd (a b c) := isDualPair (hδ a b c) hC.2.1
  have hcompl := sum_tr_id_smul_sum_comp (sphericalTrace k) (hC.isSplittingFamily hS hne hall)
    (S e23 ⊗ S e12) (fun j => basis k S e23 j e12) (fun j => δ e23 j e12) fun j => hd e23 j e12
  simp only [← sphericalTrace_id]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [weight_one hS hδ hC.2.1]
    exact sum_negWeight_mul_negWeight (sphericalTrace k) (δ e12 e02 e01 s012) (δ e23 e03 e02 s023)
      (δ e34 e04 e03 s034) (basis k S e34 e24 e23 s234) (basis k S e24 e14 e12 s124)
      (basis k S e14 e04 e01 s014) _ _ (hd e24 e04 e02) _ _ _ _ (fun j => hd j e03 e01) _ _
      (fun j => hd e34 e14 j) hcompl
  · simp only [weight_neg_one hS hδ hC.2.1]
    exact sum_posWeight_mul_posWeight (sphericalTrace k) Finset.univ (basis k S e12 e02 e01 s012)
      (basis k S e23 e03 e02 s023) (basis k S e34 e04 e03 s034) (δ e34 e24 e23 s234)
      (δ e24 e14 e12 s124) (δ e14 e04 e01 s014) _ _ (hd e24 e04 e02) _ _ _ _
      (fun j _ => hd j e03 e01) _ _ (fun j _ => hd e34 e14 j) hcompl

/-- **The pentagon identity of the weights**, for any vectors at the six outer faces of the simplex
`01234`: the points dual to the two tetrahedra at the face `024` weigh as much as those dual to the
three at the edge `13`, whose colour is weighted by its dimension. -/
theorem sum_weight_mul_weight (s012 s014 s023 s034 s124 s234 : TriangleColour k S) :
    ∑ s024, sphericalPointWeight S hS ε ![s234, s034, s024, s023] *
        sphericalPointWeight S hS ε ![s124, s024, s014, s012] =
      ∑ s123, ∑ s013, ∑ s134, PivotalCategoryB.scalarDim k (S s123.1.2.1) *
        (sphericalPointWeight S hS ε ![s123, s023, s013, s012] *
          sphericalPointWeight S hS ε ![s134, s034, s014, s013] *
          sphericalPointWeight S hS ε ![s234, s134, s124, s123]) := by
  by_cases h : (s012.1.2.2 = s014.1.2.2 ∧ s012.1.2.1 = s023.1.2.2 ∧ s023.1.2.1 = s034.1.2.2 ∧
      s014.1.2.1 = s034.1.2.1 ∧ s012.1.1 = s124.1.2.2) ∧ s014.1.1 = s124.1.2.1 ∧
      s023.1.1 = s234.1.2.2 ∧ s124.1.1 = s234.1.2.1 ∧ s034.1.1 = s234.1.1
  · obtain ⟨⟨e12, e02, e01⟩, s012⟩ := s012
    obtain ⟨⟨e14, e04, x01⟩, s014⟩ := s014
    obtain ⟨⟨e23, e03, x02⟩, s023⟩ := s023
    obtain ⟨⟨e34, x04, x03⟩, s034⟩ := s034
    obtain ⟨⟨e24, x14, x12⟩, s124⟩ := s124
    obtain ⟨⟨x34, x24, x23⟩, s234⟩ := s234
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
    refine (sum_eq_sum_of_colours (e24, e04, e02) fun m hm => ?_).trans
      ((sum_weight_mul_weight_of_edges (hS := hS) (ε := ε) hC hne hall s012 s014 s023 s034 s124
        s234).trans ?_)
    · have := edges_of_ne_zero (left_ne_zero_of_mul hm)
      grind
    refine ((sum_eq_sum_of_edges e01 e03 e12 e14 e23 e34 fun p q r h0 => ?_).trans
      (Finset.sum_congr rfl fun j _ => ?_)).symm
    · obtain ⟨⟨h1, h2⟩, h3⟩ := (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 h0).2).imp_left
        mul_ne_zero_iff.1
      have := edges_of_ne_zero h1
      have := edges_of_ne_zero h2
      have := edges_of_ne_zero h3
      grind
    · simp only [Finset.mul_sum]
  · refine (Finset.sum_eq_zero fun m _ => ?_).trans (Finset.sum_eq_zero fun p _ =>
      Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => ?_).symm
    · by_contra h0
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
      have := edges_of_ne_zero h1
      have := edges_of_ne_zero h2
      grind
    · by_contra h0
      obtain ⟨⟨h1, h2⟩, h3⟩ := (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 h0).2).imp_left
        mul_ne_zero_iff.1
      have := edges_of_ne_zero h1
      have := edges_of_ne_zero h2
      have := edges_of_ne_zero h3
      grind

end Weights

end FurtherNotions.PointPentagon

end
