/-
The children of a cut read from an isotopic side with its own sign.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.LocalSide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Children

/-!
# Children read from an isotopic side

Let a diffeomorphism carry a side with a sign to an admissible cut with the three signs of its
suture function on the edge.  Then the component of each point of the side is carried to a child
of the cut whose suture function, pulled back, is exactly a multiple of the given sign.  So
everything known of the sign on the side holds of the child.

## Main results

* `FloerLinks.Detection.exists_child_of_isotopic`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FloerLinks.Detection

open Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A function transversal to the zeros of another stays so through a diffeomorphism. -/
theorem surjective_prod_comp_symm {u S : N → ℝ} (E : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (hS : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ S) {y : N}
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (u z, S z)) (E.symm y))) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (u (E.symm z), S (E.symm z))) y) := by
  have hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun z => (u z, S z) := hu.prodMk_space hS
  rw [show (fun z => (u (E.symm z), S (E.symm z))) = (fun z => (u z, S z)) ∘ E.symm from rfl,
    mfderiv_comp y (hp.mdifferentiableAt (by simp))
      (E.symm.contMDiff.mdifferentiableAt (by simp))]
  exact h.comp (Canon.bijective_differential (E.symm.isLocalDiffeomorph y) (by simp)).2

/-- A side carried to an admissible cut with the signs on the edge gives the children, with its
own sign up to a positive factor. -/
theorem exists_child_of_isotopic {P : Piece N} {φ : N → ℂ} {ε : ℝ} (hf : P.filled = ∅)
    (hφ : P.IsSheet φ) (hε : P.IsAdmissibleWidth φ ε) {u S : N → ℝ} (E : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (hS : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ S)
    (hu0 : ∀ x, u x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0)
    (hut : ∀ x, u x = 0 → S x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (u z, S z)) x))
    (hside : ∀ x, (0 < P.cutHeight φ ε (E x) ↔ 0 < u x) ∧
      (P.cutHeight φ ε (E x) = 0 ↔ u x = 0))
    (hsign : ∀ x, u x = 0 → (0 < P.cutSign φ (E x) ↔ 0 < S x) ∧
      (P.cutSign φ (E x) = 0 ↔ S x = 0)) {x₀ : N} (hx₀ : 0 ≤ u x₀) :
    ∃ P' : Piece N, P.IsChildOfWidth φ ε P' ∧ P'.filled = ∅ ∧
      E '' connectedComponentIn {x | 0 ≤ u x} x₀ = P'.side ∧
      E '' (connectedComponentIn {x | 0 ≤ u x} x₀ ∩ {x | u x = 0}) = P'.edge ∧
      ∃ C > (0 : ℝ), ∀ x, P'.sign (E x) = C * S x := by
  have hpre : E '' {x | 0 ≤ u x} = {y | 0 ≤ P.cutHeight φ ε y} := by
    refine subset_antisymm (image_subset_iff.2 fun x (hx : 0 ≤ u x) => ?_) fun y hy => ?_
    · rcases hx.eq_or_lt with h | h
      · exact ((hside x).2.2 h.symm).ge
      · exact ((hside x).1.2 h).le
    · refine ⟨E.symm y, ?_, E.apply_symm_apply y⟩
      rcases (show (0 : ℝ) ≤ P.cutHeight φ ε (E (E.symm y)) by rwa [E.apply_symm_apply]).eq_or_lt
        with h | h
      · exact ((hside _).2.1 h.symm).ge
      · exact ((hside _).1.1 h).le
  have hcx : 0 ≤ P.cutHeight φ ε (E x₀) := hpre.le (mem_image_of_mem E hx₀)
  obtain ⟨P₁, hc, hP₁⟩ := hφ.exists_isChildOfWidth hε hcx
  have hfill : ∀ x, ¬∃ y ∈ closure (connectedComponentIn (P.sutureFilm φ ε) x),
      y ∈ P.filled ∨ P.IsParallelToFilled φ y := fun x ⟨y, _, hy⟩ => by
    rcases hy with hy | ⟨-, c, -, -, -, -, hfl, -⟩
    · simp [hf] at hy
    · simpa [hf] using hfl 1
  have hedge : P₁.edge = P₁.side ∩ {y | P.cutHeight φ ε y = 0} := hc.edge_eq
  have hEu : ∀ y ∈ P₁.edge, u (E.symm y) = 0 := fun y hy => by
    refine (hside (E.symm y)).2.1 ?_
    rw [E.apply_symm_apply]
    exact (hedge.le hy).2
  have hSE : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => S (E.symm y) := hS.comp E.symm.contMDiff
  -- the pair of the height and the pulled back sign is transversal near its zeros
  have hpair : ∀ y ∈ P₁.edge, S (E.symm y) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (P₁.height z, S (E.symm z))) y) := by
    intro y hy hs
    obtain ⟨U, hU, hPU, he⟩ := hc.2.2.1
    have hyU : y ∈ U := hPU (show (0 : ℝ) ≤ P₁.height y from (show P₁.height y = 0 from hy).ge)
    have huE : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => u (E.symm z) := hu.comp E.symm.contMDiff
    refine Canon.Chartwise.surjective_mfderiv_prod_of_side (huE.mdifferentiableAt (by simp))
      (P₁.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (hSE.mdifferentiableAt (by simp))
      (hEu y hy) hy (fun hd => ?_) (P₁.isCompactSide.regular y hy) ?_
      (surjective_prod_comp_symm E hu hS (hut _ (hEu y hy) hs))
    · refine hu0 _ (hEu y hy) (ContinuousLinearMap.ext fun w => ?_)
      obtain ⟨w', rfl⟩ :=
        (Canon.bijective_differential (E.symm.isLocalDiffeomorph y) (by simp)).2 w
      have h1 := mfderiv_comp y (hu.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
        (E.symm.contMDiff.mdifferentiableAt (by simp))
      exact congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D w') (h1.symm.trans hd)
    · filter_upwards [hU.mem_nhds hyU] with z hz hzu
      rw [he hz]
      simpa [E.apply_symm_apply] using hpre.le (mem_image_of_mem E hzu)
  -- so a multiple of it has a transversal band
  obtain ⟨W, hW, hzW, hWt⟩ : ∃ W : Set N, IsOpen W ∧ {y ∈ P₁.edge | S (E.symm y) = 0} ⊆ W ∧
      ∀ y ∈ W, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun z => (P₁.height z, S (E.symm z))) y) :=
    ⟨_, isOpen_interior, fun y hy => mem_interior_iff_mem_nhds.2
      (eventually_surjective_mfderiv_prod P₁.isCompactSide.contMDiff hSE
        (hpair y hy.1 hy.2)), interior_subset⟩
  obtain ⟨m, hm, hmle⟩ : ∃ m > (0 : ℝ), ∀ y ∈ P₁.edge, y ∉ W → m ≤ |S (E.symm y)| := by
    rcases (P₁.edge \ W).eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun y hy hy' => absurd (h0.le ⟨hy, hy'⟩) (notMem_empty y)⟩
    obtain ⟨z, hz, hmin⟩ := (P₁.isCompactSide.isCompact_zeros.diff hW).exists_isMinOn hne
      hSE.continuous.abs.continuousOn
    exact ⟨_, abs_pos.2 fun h0 => hz.2 (hzW ⟨hz.1, h0⟩), fun y hy hy' => hmin ⟨hy, hy'⟩⟩
  set C := 2 / m
  have hC : 0 < C := by positivity
  have hsig : ∀ y ∈ P₁.edge, (0 < C * S (E.symm y) ↔ 0 < P.cutSign φ y) ∧
      (C * S (E.symm y) = 0 ↔ P.cutSign φ y = 0) := fun y hy => by
    obtain ⟨h1, h2⟩ := hsign (E.symm y) (hEu y hy)
    rw [E.apply_symm_apply] at h1 h2
    exact ⟨(mul_pos_iff_of_pos_left hC).trans h1.symm,
      (mul_eq_zero_iff_left hC.ne').trans h2.symm⟩
  refine ⟨{
    height := P₁.height
    sign := fun y => C * S (E.symm y)
    filled := ∅
    isCompactSide := P₁.isCompactSide
    contMDiff_sign := contMDiff_const.mul hSE
    transverse := fun y hy hys => ?_
    isConnected := P₁.isConnected
    filled_subset := empty_subset _
    filled_components := fun y hy => hy.elim
  }, ⟨hc.1, hc.2.1, hc.2.2.1, hsig, fun y _ => ⟨fun h => h.elim, fun h => (hfill y h).elim⟩⟩,
    rfl, ?_, ?_, C, hC, fun x => by simp⟩
  · have hyW : y ∈ W := by
      by_contra hyW
      rw [abs_mul, abs_of_pos hC] at hys
      have h1 := mul_le_mul_of_nonneg_left (hmle y hy hyW) hC.le
      rw [div_mul_cancel₀ _ hm.ne'] at h1
      linarith
    set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (C • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hev : (fun z => (P₁.height z, C * S (E.symm z))) =
        L ∘ fun z => (P₁.height z, S (E.symm z)) := funext fun z => by simp [L]
    rw [hev, mfderiv_comp y L.differentiableAt.mdifferentiableAt
      ((P₁.isCompactSide.contMDiff.prodMk_space hSE y).mdifferentiableAt (by simp)),
      L.mfderiv_eq]
    have hL : Surjective L := fun p => ⟨(p.1, p.2 / C), by simp [L, mul_div_cancel₀ _ hC.ne']⟩
    exact hL.comp (hWt y hyW)
  · show E '' connectedComponentIn {x | 0 ≤ u x} x₀ = P₁.side
    have := E.toHomeomorph.image_connectedComponentIn (s := {x | 0 ≤ u x}) hx₀
    rw [hP₁, ← hpre]
    exact this
  · show E '' (connectedComponentIn {x | 0 ≤ u x} x₀ ∩ {x | u x = 0}) = P₁.edge
    have himg := E.toHomeomorph.image_connectedComponentIn (s := {x | 0 ≤ u x}) hx₀
    rw [hedge, image_inter (f := E) E.toEquiv.injective, hP₁, ← hpre]
    refine congrArg₂ _ himg (Set.ext fun y => ⟨?_, fun hy => ⟨E.symm y, ?_, E.apply_symm_apply y⟩⟩)
    · rintro ⟨x, hx, rfl⟩
      exact (hside x).2.2 hx
    · exact (hside _).2.1 (by rw [E.apply_symm_apply]; exact hy)

end FloerLinks.Detection
