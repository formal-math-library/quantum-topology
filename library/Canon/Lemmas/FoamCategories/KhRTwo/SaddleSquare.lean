/-
There and back along a saddle, for two pigments.
-/
import Canon.Lemmas.FoamCategories.KhRTwo.SaddleCircles
import Canon.Lemmas.FoamCategories.KhRTwo.Steps

/-!
# There and back along a saddle

For two pigments the membrane in the square of a saddle, followed by the membrane back, is diagonal
on the colourings: a colouring comes back if the two segments along the square have one pigment, and
then with the difference of the two variables, up to a sign.  So the square of the round trip is
that of the sum of the dots on the two segments, less the sum of the variables.

## Main results

* `FoamCat.KhRTwo.IsSaddle.comp_sq`: the square of the round trip.
-/

open GlFoam GlFoam.PlaneWeb FloerLinks.Window

noncomputable section

namespace FoamCat.KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The sum of the two variables. -/
def varSum : SymPoly 2 ℤ := ⟨MvPolynomial.psum (Fin 2) ℤ 1, MvPolynomial.psum_isSymmetric _ _ _⟩

namespace IsSaddle

variable {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ} {k : Fin 4} {left : Bool}
  {e f : {e : Fin Γ.numEdges // Γ.thickness e = 1}} (s : IsSaddle P k e f)
include s

/-- The flow of a pigment along the sides. -/
theorem pigmentFlow_side {N : ℕ} {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ)
    (i : Fin N) (j : Fin 4) : Γ.pigmentFlow γ i (P (k + j)) (P (k + j + 1)) =
      ![if i ∈ γ e then -1 else 0, 0, if i ∈ γ f then -1 else 0, 0] j := by
  have e₁ : ∀ k : Fin 4, k + 2 + 1 = k + 3 := by decide
  have hs := s.netFlow_side j
  fin_cases j
  · show Γ.pigmentFlow γ i (P (k + 0)) (P (k + 0 + 1)) = if i ∈ γ e then -1 else 0
    rw [add_zero, ← s.tail_left, ← s.head_left, pigmentFlow_swap, pigmentFlow_eq]
    split_ifs <;> rfl
  · exact pigmentFlow_eq_zero_of_netFlow hγ hs i
  · show Γ.pigmentFlow γ i (P (k + 2)) (P (k + 2 + 1)) = if i ∈ γ f then -1 else 0
    rw [e₁, ← s.tail_right, ← s.head_right, pigmentFlow_swap, pigmentFlow_eq]
    split_ifs <;> rfl
  · exact pigmentFlow_eq_zero_of_netFlow hγ hs i

variable (h : IsCycleStep Γ Γ' 1 P left)
include h

/-- A colouring can leave by one pigment only if both segments have it. -/
theorem eq_of_isPigmentStep {N : ℕ} {γ : Fin Γ.numEdges → Finset (Fin N)}
    {τ : Fin Γ'.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ) (hτ : Γ'.IsColouring τ)
    {a : Fin N} (hs : IsPigmentStep γ τ {a} P) : γ e = {a} ∧ γ f = {a} := by
  have side : ∀ j, Γ.netFlow (P (k + j)) (P (k + j + 1)) = -1 → ∀ i,
      Γ.pigmentFlow γ i (P (k + j)) (P (k + j + 1)) ≠ 0 → i = a := fun j hj i hi =>
    Finset.mem_singleton.1 (mem_of_pigmentFlow_ne_zero hγ hτ hs (k := k + j) (by rw [hj]; decide)
      (by rw [h.netFlow_side, hj]; decide) hi)
  have one : ∀ x : {e : Fin Γ.numEdges // Γ.thickness e = 1}, (∀ i ∈ γ x, i = a) → γ x = {a} :=
    fun x hx => Finset.eq_singleton_iff_nonempty_unique_mem.2
      ⟨Finset.card_pos.1 (by rw [hγ.1, x.2]; exact one_pos), hx⟩
  exact ⟨one e fun i hi => side 0 (s.netFlow_side 0) i (by
      rw [s.pigmentFlow_side hγ]; simp [hi]), one f fun i hi => side 2 (s.netFlow_side 2) i (by
      rw [s.pigmentFlow_side hγ]; simp [hi])⟩

omit h in
/-- All four legs part a pigment along the sides from one that is not there. -/
theorem turnFlow_ne {N : ℕ} {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ)
    {a b : Fin N} (he : γ e = {a}) (hf : γ f = {a}) (hb : b ≠ a) (m : Fin 4) :
    turnFlow Γ γ P a m ≠ turnFlow Γ γ P b m := by
  obtain ⟨m, rfl⟩ : ∃ i, k + i = m := ⟨m - k, by abel⟩
  have e₂ : ∀ i, turnFlow Γ γ P i (k + m) = Γ.pigmentFlow γ i (P (k + (m - 1)))
      (P (k + (m - 1) + 1)) - Γ.pigmentFlow γ i (P (k + m)) (P (k + m + 1)) := fun i => by
    rw [turnFlow, add_assoc k (m - 1), sub_add_cancel, add_sub_assoc]
  rw [e₂, e₂]
  simp only [s.pigmentFlow_side hγ, he, hf, Finset.mem_singleton, hb, if_true, if_false]
  clear e₂
  decide +revert

open Classical in
/-- **The number of a coloured saddle** for two pigments is the difference of the variables, up to a
sign. -/
theorem squareWeight_sq (c : Colouring 2 h.foam) {a : Fin 2} (hS : c.1 h.membraneFacet = {a}) :
    c.squareWeight ^ 2 = algebraMap (MvPolynomial (Fin 2) ℤ) _
      (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 := by
  have hγ := (h.slab 1).isColouring_bottomPigments c
  obtain ⟨he, hf⟩ := s.eq_of_isPigmentStep h hγ ((h.slab 1).isColouring_topPigments c)
    (hS ▸ h.isPigmentStep 1 c)
  have key : ∀ j, j ∉ ({a} : Finset (Fin 2)) →
      eulerChar (h.slab 1).vertex (c.bichrome a j) = -1 := fun j hj => by
    have hja : j ≠ a := by simpa using hj
    have e₀ := h.two_mul_eulerChar_bichrome 1 c a j
    rw [hS, if_neg (by simpa using hja),
      Finset.filter_true_of_mem fun m _ => s.turnFlow_ne hγ he hf hja m] at e₀
    simp only [Finset.card_univ, Fintype.card_fin] at e₀
    push_cast at e₀
    linarith
  rw [h.squareWeight_sq 1 c, hS, Finset.prod_singleton,
    Finset.prod_congr rfl fun j hj => by rw [key j (Finset.mem_compl.1 hj), neg_neg, zpow_one]]
  have hc : ∀ a : Fin 2, ({a}ᶜ : Finset (Fin 2)) = {1 - a} := by decide
  rw [hc, Finset.prod_singleton]
  refine (map_pow _ _ _).symm.trans (Eq.trans (congrArg _ ?_) (map_pow _ _ _))
  fin_cases a
  · rfl
  · show (MvPolynomial.X 1 - MvPolynomial.X 0) ^ 2 = _
    ring

/-- The membrane back leads only to the colouring from which one came. -/
theorem eq_of_back {N : ℕ} {γ δ : Fin Γ.numEdges → Finset (Fin N)}
    {τ : Fin Γ'.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ) (hδ : Γ.IsColouring δ)
    {a b : Fin N} (hs : IsPigmentStep γ τ {a} P) (hs' : IsPigmentStep δ τ {b} P) : δ = γ := by
  have side : ∀ {γ : Fin Γ.numEdges → Finset (Fin N)} {a : Fin N}, Γ.IsColouring γ →
      IsPigmentStep γ τ {a} P → Γ'.pigmentFlow τ a (P (k + 1)) (P (k + 1 + 1)) = 1 ∧
        ∀ i, i ≠ a → Γ'.pigmentFlow τ i (P (k + 1)) (P (k + 1 + 1)) = 0 := fun hγ hs =>
    ⟨by rw [hs, s.pigmentFlow_side hγ, polygonTurns_side h.injective h.three_le]; simp,
      fun i hi => by rw [hs, s.pigmentFlow_side hγ]; simp [hi]⟩
  obtain rfl : a = b := by
    by_contra hab
    have := (side hδ hs').2 a hab
    rw [(side hγ hs).1] at this
    exact one_ne_zero this
  exact exchanged_colouring_unique hs'.rev hs.rev

open Classical in
/-- **There and back** along a saddle squares to the square of the sum of the two dots less the
variables. -/
theorem comp_sq (hΓ : IsDualWeb 2 Γ) (hΓ' : IsDualWeb 2 Γ') :
    (((h.symm.slab 1).map hΓ' hΓ).comp ((h.slab 1).map hΓ hΓ') : Module.End _ _) ^ 2 =
      (dotMap hΓ.separate e.1 + dotMap hΓ.separate f.1 -
        varSum • (1 : Module.End (SymPoly 2 ℤ) (StateSpace 2 ℤ Γ))) ^ 2 := by
  rw [← SlabFoam.map_stack _ hΓ']
  refine (((IsDiagonal.dot hΓ.separate e.1).add (.dot hΓ.separate f.1)).sub
    (.smul_one varSum)).map_sq hΓ fun γ hγ => ?_
  rw [SlabFoam.colourMatrix_stack _ _ hΓ'.isFillable]
  have out : ∀ τ, SlabFoam.colourMatrix 2 (h.slab 1) γ τ ≠ 0 →
      ∃ a, Γ'.IsColouring τ ∧ IsPigmentStep γ τ {a} P ∧ γ e = {a} ∧ γ f = {a} := fun τ hτ => by
    obtain ⟨a, ha⟩ := h.exists_pigment_of_ne_zero _ hτ
    have hτ' : Γ'.IsColouring τ := by
      by_contra h0
      exact hτ (SlabFoam.colourMatrix_eq_zero _ fun hh => h0 hh.2)
    exact ⟨a, hτ', ha, s.eq_of_isPigmentStep h hγ hτ' ha⟩
  refine ⟨fun δ hδ => Finset.sum_eq_zero fun τ _ => ?_, ?_⟩
  · by_contra h0
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h0
    obtain ⟨a, -, ha, -⟩ := out τ h₁
    obtain ⟨b, hb⟩ := h.symm.exists_pigment_of_ne_zero _ h₂
    refine hδ (s.eq_of_back h hγ ?_ ha (isPigmentStep_rev_iff.1 hb))
    by_contra h0
    exact h₂ (SlabFoam.colourMatrix_eq_zero _ fun hh => h0 hh.2)
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 ((hγ.1 e).trans e.2)
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 ((hγ.1 f).trans f.2)
  have hsum : (varSum : SymPoly 2 ℤ).1 = MvPolynomial.X 0 + MvPolynomial.X 1 := by
    simp [varSum, MvPolynomial.psum, Fin.sum_univ_two]
  rw [ha, hb, Finset.sum_singleton, Finset.sum_singleton, hsum]
  by_cases hab : a = b
  · subst hab
    obtain ⟨τ, hτ, hs⟩ : ∃ τ : Fin Γ'.numEdges → Finset (Fin 2), Γ'.IsColouring τ ∧
        IsPigmentStep γ τ {a} P := by
      refine exists_pigmentStep h.injective h.three_le (fun p q => h.netFlow_eq p q) hγ
        (Finset.card_singleton a) (fun j => ?_) fun j i hi => ?_ <;>
        obtain ⟨j, rfl⟩ : ∃ i, k + i = j := ⟨j - k, by abel⟩
      · rw [s.netFlow_side]
        revert j
        decide
      · by_contra hia
        rw [s.pigmentFlow_side hγ, ha, hb, if_neg hia] at hi
        revert hi
        revert j
        decide
    obtain ⟨c, cb, ct, cS, hM⟩ := h.exists_colourMatrix_eq hγ hτ (hΓ.isFillable γ hγ)
      (hΓ'.isFillable τ hτ) hs
    obtain ⟨c', cb', ct', -, hM'⟩ := h.symm.exists_colourMatrix_eq hτ hγ (hΓ'.isFillable τ hτ)
      (hΓ.isFillable γ hγ) hs.rev
    rw [Matrix.mul_apply, Finset.sum_eq_single τ (fun τ' _ hτ' => ?_)
      fun h => absurd (Finset.mem_univ _) h, hM, hM']
    · have e₀ := h.transferWeight_mul_sq 1 1 (cb'.trans ct.symm) (ct'.trans cb.symm)
        (cb ▸ hΓ.isFillable γ hγ) (ct ▸ hΓ'.isFillable τ hτ)
      rw [s.squareWeight_sq h c cS] at e₀
      simp only [OneMemClass.coe_one, map_one, one_mul]
      refine e₀.trans ?_
      simp only [← map_add, ← map_sub, ← map_pow]
      congr 1
      fin_cases a
      · show _ = (MvPolynomial.X 0 + MvPolynomial.X 0 - (MvPolynomial.X 0 + MvPolynomial.X 1)) ^ 2
        ring
      · show _ = (MvPolynomial.X 1 + MvPolynomial.X 1 - (MvPolynomial.X 0 + MvPolynomial.X 1)) ^ 2
        ring
    · by_contra h0
      obtain ⟨a', -, ha', he', -⟩ := out τ' (left_ne_zero_of_mul h0)
      obtain rfl : a = a' := Finset.singleton_injective (ha.symm.trans he')
      exact hτ' (exchanged_colouring_unique ha' hs)
  · rw [Matrix.mul_apply, Finset.sum_eq_zero fun τ _ => ?_]
    · have main : ∀ a b : Fin 2, a ≠ b → (MvPolynomial.X a + MvPolynomial.X b :
          MvPolynomial (Fin 2) ℤ) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | rfl | exact add_comm _ _
      rw [← map_add, main a b hab, sub_self]
    · by_contra h0
      obtain ⟨a', -, -, he', hf'⟩ := out τ (left_ne_zero_of_mul h0)
      exact hab (Finset.singleton_injective (ha.symm.trans (he'.trans (hf'.symm.trans hb))))

end IsSaddle

end FoamCat.KhRTwo

end
