/-
The terms of layers of loops on a product with the line.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.FlatFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.OppositeFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ProductCylinder
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Coordinates
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Iterate

/-!
# The terms of layers of loops on a product with the line

The product of the line and a closed three-manifold has two ends.  In the other direction of the
line the frame of the slices is the opposite one.  Layers of loops are also layers in this frame,
with the same terms.

## Main results

* `FurtherProofs.PropertyP.Perturbation.IsProductTerm.add_fun`: sums of functions of the time.
* `FurtherProofs.PropertyP.IsProductPart.exists_neg`: the product in the other direction.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### Loops in the opposite frame -/

/-! ### Products with the line -/

section Single

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {G : Type*} [Group G] [MulAction G N] {f : Fin 3 → (x : N) → TangentSpace I x}
  {hf : IsLocalFrameOn I E ∞ f univ} {q : G → ℍ[ℝ]} (L : LoopLayer hf q) (ht : IsTwist f q)

namespace LoopLayer

theorem along_iterate_one (A : Fin 3 → N → ℍ[ℝ]) (x : N) :
    (L.iterate ht 1).along A x = L.along A x := funext fun s => by
  show ((1 : ℕ) * L.speed) • A L.direction (L.flow ((1 : ℕ) * s) x) = _
  rw [Nat.cast_one, one_mul, one_mul]
  rfl

variable [CompactSpace N] [BoundarylessManifold I N] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace N] [BorelSpace N]

/-- The gradient with one coefficient. -/
theorem oddTerm_single_toFun (s : ℝ) (A : Fin 3 → N → ℍ[ℝ]) :
    (L.oddTerm ht (Finsupp.single 1 s)).toFun A = s • L.term A := by
  refine (SliceTerm.sum_toFun _ _ A).trans ((Finsupp.sum_single_index
    (h := fun k r => r • (L.iterate ht k).term A) (zero_smul ℝ _)).trans (congrArg _ ?_))
  funext i x
  exact congrArg (fun γ => if i = L.direction then L.weight x • (transport γ 1).im else 0)
    (L.along_iterate_one ht A x)

theorem oddTerm_single_deriv (s : ℝ) (A a : Fin 3 → N → ℍ[ℝ]) :
    (L.oddTerm ht (Finsupp.single 1 s)).deriv A a = s • L.termDeriv A a := by
  refine (SliceTerm.sum_deriv _ _ A a).trans ((Finsupp.sum_single_index
    (h := fun k r => r • (L.iterate ht k).termDeriv A a) (zero_smul ℝ _)).trans (congrArg _ ?_))
  funext i x
  exact congrArg₂ (fun γ δ => if i = L.direction then L.weight x • (transportDeriv γ δ).im else 0)
    (L.along_iterate_one ht A x) (L.along_iterate_one ht a x)

end LoopLayer

end Single

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {ρ σ : ℝ → ℝ}

namespace Perturbation.IsProductTerm

variable {hf : IsLocalFrameOn J E' ∞ f univ} {P Q : Perturbation (I := I) e q}
  {S : SliceTerm hf q} {j : ℝ × N → M}

/-- Sums of functions of the time. -/
theorem add_fun (hP : P.IsProductTerm S R j ρ) (hQ : Q.IsProductTerm S R j σ) :
    (P + Q).IsProductTerm S R j (ρ + σ) where
  toFun_eq t i y hA := by
    simp only [add_toFun, Pi.add_apply, smul_add, Finset.sum_add_distrib, add_smul,
      hP.toFun_eq t i y hA, hQ.toFun_eq t i y hA]
  deriv_eq t i y hA ha := by
    simp only [add_deriv, Pi.add_apply, smul_add, Finset.sum_add_distrib, add_smul,
      hP.deriv_eq t i y hA ha, hQ.deriv_eq t i y hA ha]

/-- The slices of the product in the other direction. -/
theorem of_neg {hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ} {S' : SliceTerm hf' q}
    {j' : ℝ × N → M} (hP : P.IsProductTerm S' (fun y => -R y) j' ρ)
    (hj : ∀ t y, j' (t, y) = j (-t, y)) (hS : ∀ A, S'.toFun (-A) = S.toFun A)
    (hS' : ∀ A a, S'.deriv (-A) (-a) = S.deriv A a) :
    P.IsProductTerm S R j fun t => ρ (-t) := by
  have h1 : ∀ A t, sliceForm (fun y => -R y) j' A (-t) = -sliceForm R j A t := fun A t => by
    funext i y
    simp only [sliceForm, productForm, hj, neg_neg, Matrix.neg_apply, neg_smul,
      Finset.sum_neg_distrib, Pi.neg_apply]
  have h2 : ∀ y, selfDualTurn (-R y) = selfDualTurn (R y) := fun y => by
    ext i k
    simp only [selfDualTurn, minor, Matrix.of_apply, Matrix.neg_apply, neg_mul_neg]
  refine ⟨fun {A} t i y hA => ?_, fun {A a} t i y hA ha => ?_⟩
  · have h3 := hP.toFun_eq (-t) i y hA
    rwa [h1, hS, h2, hj, neg_neg] at h3
  · have h3 := hP.deriv_eq (-t) i y hA ha
    rwa [h1, h1, hS', h2, hj, neg_neg] at h3

end Perturbation.IsProductTerm

variable {τ : M → ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] in
/-- The product with the line in the other direction. -/
theorem IsProductPart.exists_neg [Nonempty N] (h : IsProductPart G f e univ τ R j) :
    ∃ j' : OpenPartialHomeomorph (ℝ × N) M, IsProductPart G (fun i y => -f i y) e univ
      (fun x => -τ x) (fun y => -R y) j' ∧ ∀ t y, j' (t, y) = j (-t, y) := by
  have h1 := h.isCylinder.neg
  rw [Set.neg_univ] at h1
  have h2 : (fun i y => (-(sliceFrame f R i y).1, (sliceFrame f R i y).2)) =
      sliceFrame (fun i y => -f i y) fun y => -R y :=
    funext fun k => funext fun y => (sliceFrame_neg k y).symm
  rw [h2] at h1
  obtain ⟨j', h3, h4⟩ := h1.exists_isProductPart isOpen_univ (fun i k => (h.contMDiff_turn i k).neg)
    fun y => neg_mem_specialOrthogonalGroup (h.turn_mem y)
  exact ⟨j', h3, fun t y => by rw [h4]⟩

end FurtherProofs.PropertyP
