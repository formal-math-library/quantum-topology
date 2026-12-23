/-
Holes along the fibre of a map to the circle which is moved.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LastPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SheetPaths

/-!
# Moving one hole of a stack

The hole along the fibre of a map to the circle is regular where the fibre is.  In a stack of holes
it is moved through the fibres of other maps, while the other holes stand still.

## Main results

* `FurtherProofs.PropertyP.IsCircleMap.surjective_mfderiv`: the hole is regular.
* `FurtherProofs.PropertyP.IsStack.isReplaceable_of_path`: one of the holes is moved.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Regular

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- **The hole along a regular fibre is regular.** -/
theorem IsCircleMap.surjective_mfderiv {E : N → ℂ} (hE : IsCircleMap E) {t : ℝ} {y : N}
    (hy : E y = 1) (hd : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E y ≠ 0) {F P : ℝ × N → ℂ}
    (hF : MDifferentiableAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) F (t, y))
    (hP : MDifferentiableAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) P (t, y)) (hP0 : P (t, y) ≠ 0)
    (h : ∀ p, F p = P p * fibreHole (p.1 - t : ℝ) (E p.2)) :
    Function.Surjective (mfderiv (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) F (t, y)) := by
  -- the direction of the time
  have k1 : HasDerivAt (fun u : ℝ => fibreHole u 1) (-2) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => -2 * (u : ℂ)) (-2 * 1) 0 :=
      Complex.ofRealCLM.hasDerivAt.const_mul _
    rw [mul_one] at h1
    exact h1.congr_of_eventuallyEq (.of_forall fun u => by simp only [fibreHole]; ring)
  have hid : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun u : ℝ => u) 0 (1 : ℝ) = (1 : ℝ) := by
    rw [show mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun u : ℝ => u) 0 = _ from mfderiv_id]
    rfl
  obtain ⟨u, hu⟩ := exists_mfderiv_eq (I := 𝓘(ℝ)) (F := F) (P := P)
    (G := fun u : ℝ => (t + u, y)) (α := fun u => u) (m := 0) (by rw [add_zero])
    hF hP ((differentiableAt_id.const_add _).mdifferentiableAt.prodMk mdifferentiableAt_const)
    mdifferentiableAt_id rfl k1 (by simp [fibreHole]) (.of_forall fun u => by
      rw [h, hy, add_sub_cancel_left]) hid
  -- across the fibre
  have e1 (y : N) : E y = Complex.exp ((E y).arg * Complex.I) := by
    simpa [hE.norm_eq_one] using (Complex.norm_mul_exp_arg_mul_I (E y)).symm
  have k2 : (E y).arg = 0 := by rw [hy, Complex.arg_one]
  obtain ⟨k3, k4⟩ := hE.contMDiffOn_arg le_rfl
  have k5 : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => (E y).arg) y :=
    (k4.contMDiffAt (k3.mem_nhds (by simpa [k2] using Real.pi_pos))).mdifferentiableAt (by simp)
  obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 3) 𝓘(ℝ) (fun y => (E y).arg) y v ≠ 0 := by
    by_contra! h3
    obtain ⟨D, h4⟩ : DifferentiableAt ℝ (fun a : ℝ => Complex.exp (a * Complex.I)) (E y).arg := by
      fun_prop
    have h5 := (h4.hasMFDerivAt.comp y k5.hasMFDerivAt).congr_of_eventuallyEq (.of_forall e1)
    exact hd (ContinuousLinearMap.ext fun v =>
      (DFunLike.congr_fun h5.mfderiv v).trans ((congrArg D (h3 v)).trans (map_zero D)))
  have k6 : HasDerivAt (fun a : ℝ => fibreHole 0 (Complex.exp (a * Complex.I))) (-Complex.I) 0 := by
    have h1 := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I |>.cexp.const_sub 1
    refine (h1.congr_of_eventuallyEq (.of_forall fun u => ?_)).congr_deriv ?_
    · simp [fibreHole]
    · simp
  obtain ⟨a, ha, u', hu'⟩ : ∃ a : ℝ, a ≠ 0 ∧ ∃ u, mfderiv (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) F (t, y) u =
      a • (P (t, y) * -Complex.I) := ⟨_, hv, exists_mfderiv_eq (I := 𝓡 3) (F := F) (P := P)
    (G := fun y => (t, y)) (α := fun y => (E y).arg) (m := y) rfl hF hP
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id) k5 k2 k6 (by simp [fibreHole])
    (.of_forall fun y => by rw [h, ← e1, sub_self, Complex.ofReal_zero]) rfl⟩
  refine surjective_of_im_ne_zero (mfderiv (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) F (t, y)).toLinearMap
    (u := u) (v := u') ?_
  have h3 : (P (t, y) * -2) * conj (a • (P (t, y) * -Complex.I)) =
      (-2 * a * Complex.normSq (P (t, y)) : ℝ) * Complex.I := by
    rw [Complex.real_smul, map_mul, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    rw [← Complex.mul_conj]
    ring
  have h4 : ((P (t, y) * -2) * conj (a • (P (t, y) * -Complex.I))).im ≠ 0 := by
    rw [h3, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha) (Complex.normSq_pos.2 hP0).ne'
  convert h4 using 3
  · exact hu.trans (one_smul _ _)
  · exact congrArg _ hu'

end Regular

section Stack

variable {N : Type} {K M M' : List (ℝ × (N → ℂ))}

/-- The function of a stack is a product with one factor for each hole. -/
theorem stackHole_of_perm {t : ℝ} {E : N → ℂ} (h : M.Perm ((t, E) :: K)) (p : ℝ × N) :
    stackHole M p = stackHole K p * fibreHole (p.1 - t : ℝ) (E p.2) := by
  rw [stackHole, (h.map _).prod_eq, List.map_cons, List.prod_cons, mul_comm, stackHole, fibreHole]
  push_cast
  rfl

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- There is no hole at other times. -/
theorem stackHole_ne_zero {p : ℝ × N} (hK : ∀ h ∈ K, IsCircleMap h.2) (h : ∀ h ∈ K, h.1 ≠ p.1) :
    stackHole K p ≠ 0 := fun h0 => by
  obtain ⟨i, hi, h1⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h0)
  exact h i hi (eq_of_hole_eq_zero ((hK i hi).norm_eq_one _) h1).symm

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b : N → ℂ} {n : Counting}

/-- **One of the holes is moved** through fibres of maps to the circle.  Off `Z` the fibre stands
still. -/
theorem IsStack.isReplaceable_of_path (hn : IsInvariant n) {t : ℝ} {E E' : N → ℂ}
    (H : IsStack a b M) (H' : IsStack a b M') (hM : M.Perm ((t, E) :: K))
    (hM' : M'.Perm ((t, E') :: K)) (ht : 0 < t) (hK : ∀ h ∈ K, h.1 ≠ t) {φ : N → ℝ}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ) (hE : ∀ y, E' y = E y * Complex.exp (φ y * Complex.I))
    {Z : Set N} (hZ : IsClosed Z)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Z, E y * Complex.exp ((s * φ y : ℝ) * Complex.I) = 1 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => E y * Complex.exp ((s * φ y : ℝ) * Complex.I)) y ≠ 0)
    (hoff : ∀ y ∉ Z, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      E y * Complex.exp ((s * φ y : ℝ) * Complex.I) = 1 →
      E y * Complex.exp ((s' * φ y : ℝ) * Complex.I) = 1) :
    H.IsReplaceable n H' ∧ H'.IsReplaceable n H := by
  have h0 : ∀ h ∈ (t, E) :: K, h ∈ M := fun h => hM.mem_iff.2
  have h1 : ∀ h ∈ K, IsCircleMap h.2 := fun h hh => (H.hole h (h0 h (List.mem_cons_of_mem _ hh))).2
  obtain ⟨h3, h2⟩ : t ∈ Ico (0 : ℝ) 1 ∧ IsCircleMap E := H.hole (t, E) (h0 _ List.mem_cons_self)
  let Φ : ℝ × N → ℂ := fun q => E q.2 * Complex.exp ((q.1 * φ q.2 : ℝ) * Complex.I)
  have hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ Φ := by
    refine contMDiffOn_univ.1 (contMDiffOn_complex_mul (h2.contMDiff.comp contMDiff_snd).contMDiffOn
      (ContMDiff.contMDiffOn ?_))
    have h4 : ContDiff ℝ ∞ fun q : ℝ × ℝ => Complex.exp ((q.1 * q.2 : ℝ) * Complex.I) :=
      ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_snd)).mul contDiff_const).cexp
    exact h4.contMDiff.comp (contMDiff_fst.prodMk_space (hφ.comp contMDiff_snd))
  have hΦs : ∀ s, IsCircleMap fun y => Φ (s, y) := fun s =>
    ⟨hΦ.comp (contMDiff_const.prodMk contMDiff_id), fun y => by
      rw [norm_mul, h2.norm_eq_one, Complex.norm_exp_ofReal_mul_I, one_mul]⟩
  let P := stackHole K
  have hP : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ P := contMDiff_stackHole h1
  let F : ℝ × (ℝ × N) → ℂ := fun q => P q.2 * fibreHole (q.2.1 - t : ℝ) (Φ (q.1, q.2.2))
  have hF : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ) ∞ F := by
    refine contMDiffOn_univ.1 (contMDiffOn_complex_mul (hP.comp contMDiff_snd).contMDiffOn
      (ContMDiff.contMDiffOn ?_))
    exact contDiff_fibreHole.contMDiff.comp (((Complex.ofRealCLM.contDiff.contMDiff.comp
      ((contMDiff_fst.comp contMDiff_snd).sub contMDiff_const)).prodMk_space
        (hΦ.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)))))
  have e0 : stackHole M = fun p => F (0, p) := funext fun p => by
    simp [F, P, Φ, stackHole_of_perm hM]
  have e1 : stackHole M' = fun p => F (1, p) := funext fun p => by
    simp [F, P, Φ, stackHole_of_perm hM', hE]
  have key {L : List (ℝ × (N → ℂ))} (H : IsStack a b L)
      {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
      (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) :=
    HoledCylinder.replaces_of_path_and_symm (C := H.cylinder hf) hn rfl hF (K := {t} ×ˢ Z)
      (isCompact_singleton.prod hZ.isCompact)
      (fun p hp => ⟨by rw [hp.1]; exact ⟨ht, h3.2⟩, mem_univ _⟩)
      (fun s hs p hp h0 => by
        obtain ⟨t', y⟩ := p
        obtain ⟨rfl, hy⟩ : t' = t ∧ y ∈ Z := hp
        have h4 : P (t', y) ≠ 0 := stackHole_ne_zero h1 hK
        have h5 := (fibreHole_eq_zero_iff ((hΦs s).norm_eq_one y)).1
          ((mul_eq_zero.1 h0).resolve_left h4)
        exact (hΦs s).surjective_mfderiv h5.2 (hreg s hs y hy h5.2)
          ((hF.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
          (hP.mdifferentiableAt (by simp)) h4 fun _ => rfl) fun p hp s hs s' hs' h0 => by
        rcases mul_eq_zero.1 h0 with h0 | h0
        · exact mul_eq_zero_of_left h0 _
        have h5 := (fibreHole_eq_zero_iff ((hΦs s).norm_eq_one p.2)).1 h0
        exact mul_eq_zero_of_right _ ((fibreHole_eq_zero_iff ((hΦs s').norm_eq_one p.2)).2 ⟨h5.1,
          hoff p.2 (fun h6 => hp ⟨sub_eq_zero.1 h5.1, h6⟩) s hs s' hs' h5.2⟩)
  exact ⟨H.isReplaceable_of_replaces H' fun hf => (key H hf).1.congr e0 e1,
    H'.isReplaceable_of_replaces H fun hf => (key H' hf).2.congr e1 e0⟩

end Stack

end FurtherProofs.PropertyP
