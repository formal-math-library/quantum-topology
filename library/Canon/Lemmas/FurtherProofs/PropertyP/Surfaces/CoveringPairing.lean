/-
The integral of a form and the pairing of maps to the circle on a finite covering.
-/
import Canon.Lemmas.Manifold.CechDeRham.IntegralForms
import Canon.Lemmas.Manifold.Integral.ProductStokes.Core
import Canon.Lemmas.Manifold.Integral.Shell
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.PairingTransfer

/-!
# Integrals over finite coverings

Let `q` be a covering of closed oriented manifolds with `k` sheets which preserves orientations.
The integral of the pull-back of a form is `k` times the integral of the form.  So the pairing of
two maps of a closed surface to the circle is multiplied by `k` on such a covering.

## Main results

* `FurtherProofs.PropertyP.integral_pullback_covering`
* `FurtherProofs.PropertyP.exists_sign_circlePairing_comp`
-/

open Set Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : ℕ} {R S : Type*} [TopologicalSpace R] [T2Space R] [CompactSpace R]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) R] [IsManifold (𝓡 n) ∞ R] [TopologicalSpace S]
  [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] [IsManifold (𝓡 n) ∞ S]
  {o' : Manifold.Orientation (𝓡 n) R} {o : Manifold.Orientation (𝓡 n) S} {q : R → S} {k : ℕ}

/-- The integral of a finite sum of multiples of a form by smooth functions. -/
private theorem integral_sum_smul (o : Manifold.Orientation (𝓡 n) S)
    {β : (s : S) → TangentSpace (𝓡 n) s [⋀^Fin n]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 n) β)
    {ι : Type*} (t : Finset ι) {f : ι → S → ℝ}
    (hf : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i)) :
    integral (𝓡 n) o (fun s => (∑ i ∈ t, f i s) • β s) =
      ∑ i ∈ t, integral (𝓡 n) o fun s => f i s • β s := by
  classical
  have hn : n = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp
  have hadd {γ₁ γ₂ : (s : S) → TangentSpace (𝓡 n) s [⋀^Fin n]→L[ℝ] ℝ}
      (h₁ : IsSmoothForm (𝓡 n) γ₁) (h₂ : IsSmoothForm (𝓡 n) γ₂) :
      integral (𝓡 n) o (γ₁ + γ₂) = integral (𝓡 n) o γ₁ + integral (𝓡 n) o γ₂ :=
    CechDeRham.integral_add o h₁ h₂
  have hsm (t : Finset ι) : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun s => ∑ i ∈ t, f i s := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact contMDiff_const
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (integral_smul_top o hn (0 : ℝ) β).trans (zero_smul ℝ _)
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha, add_smul]
    rw [← ih]
    exact hadd (IsSmoothForm.fun_smul (hf a) hβ) (IsSmoothForm.fun_smul (hsm t) hβ)

/-- **Integrals over a finite covering.** -/
theorem integral_pullback_covering (hq : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ q) (ho : o'.Preserves o q)
    (hk : ∀ s, (q ⁻¹' {s}).ncard = k) {α : (s : S) → TangentSpace (𝓡 n) s [⋀^Fin n]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 n) α) :
    integral (𝓡 n) o' (pullback (𝓡 n) (𝓡 n) q α) = k * integral (𝓡 n) o α := by
  classical
  have hcov := isLocalHomeomorph_iff_isCoveringMap.1 hq.isLocalHomeomorph
  have hfib (s : S) : (q ⁻¹' {s}).Finite :=
    (isClosed_singleton.preimage hcov.continuous).isCompact.finite ⟨(hcov s).discreteTopology_fiber⟩
  have hα' := hα.pullback hq.contMDiff
  choose Φ hx hΦ using hq
  have hmem (i : R) {x : R} (h : x ∈ (Φ i).source) : q x ∈ (Φ i).target := by
    rw [hΦ i h]
    exact (Φ i).map_source h
  have hsymm (i : R) {x : R} (h : x ∈ (Φ i).source) : (Φ i).symm (q x) = x := by
    rw [hΦ i h]
    exact (Φ i).left_inv h
  have hright (i : R) {s : S} (h : s ∈ (Φ i).target) : q ((Φ i).symm s) = s :=
    (hΦ i ((Φ i).map_target h)).trans ((Φ i).right_inv h)
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) (isClosed_univ (X := R))
    (fun x => (Φ x).source) (fun x => (Φ x).open_source) fun x _ => mem_iUnion.2 ⟨x, hx x⟩
  have hfin : {i | ⇑(f i) ≠ 0}.Finite :=
    f.locallyFinite.finite_nonempty_of_compact.subset fun i hi => support_nonempty_iff.2 hi
  have hone (x : R) : ∑ i ∈ hfin.toFinset, f i x = 1 := by
    rw [← f.sum_eq_one (mem_univ x)]
    refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
    simp only [Finite.coe_toFinset, mem_ofPred_eq]
    exact fun h => hi (congrFun h x)
  have hzero (i : R) {x : R} (h : x ∉ (Φ i).source) : f i x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h' => h (hf i h')
  -- the functions carried to the manifold below
  let ψ (i : R) (s : S) : ℝ := if s ∈ (Φ i).target then f i ((Φ i).symm s) else 0
  have hψ (i : R) {x : R} (h : x ∈ (Φ i).source) : ψ i (q x) = f i x :=
    (if_pos (hmem i h)).trans (congrArg (f i) (hsymm i h))
  have hψ0 (i : R) {s : S} (h : s ∉ q '' tsupport (f i)) : ψ i s = 0 := by
    by_cases hs : s ∈ (Φ i).target
    · exact (if_pos hs).trans (image_eq_zero_of_notMem_tsupport fun h' => h ⟨_, h', hright i hs⟩)
    · exact if_neg hs
  have hψs (i : R) : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (ψ i) := fun s => by
    by_cases hs : s ∈ (Φ i).target
    · have h1 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun s => f i ((Φ i).symm s)) s :=
        (f i).contMDiff.contMDiffAt.comp s
          ((Φ i).contMDiffOn_invFun.contMDiffAt ((Φ i).open_target.mem_nhds hs))
      exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem ((Φ i).open_target.mem_nhds hs)
        fun s hs => if_pos hs)
    · have h1 : IsClosed (q '' tsupport (f i)) :=
        ((isClosed_tsupport _).isCompact.image hcov.continuous).isClosed
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Filter.eventually_of_mem
        (h1.isOpen_compl.mem_nhds ?_) fun s => hψ0 i)
      rintro ⟨x, hx, rfl⟩
      exact hs (hmem i (hf i hx))
  have hsum (s : S) : ∑ i ∈ hfin.toFinset, ψ i s = k := by
    have h1 (i : R) : ψ i s = ∑ x ∈ (hfib s).toFinset, f i x := by
      by_cases hs : s ∈ (Φ i).target
      · rw [Finset.sum_eq_single ((Φ i).symm s)]
        · exact if_pos hs
        · intro x hx hxs
          refine hzero i fun h => hxs ?_
          rw [← hsymm i h, show q x = s by simpa using hx]
        · exact fun h => absurd (by simpa using hright i hs) h
      · refine (if_neg hs).trans (Finset.sum_eq_zero fun x hx => hzero i fun h => hs ?_).symm
        rw [← show q x = s by simpa using hx]
        exact hmem i h
    simp only [h1]
    rw [Finset.sum_comm]
    simp only [hone]
    rw [Finset.sum_const, ← ncard_eq_toFinset_card _ (hfib s), hk, nsmul_one]
  have hint (i : R) : integral (𝓡 n) o' (fun x => f i x • pullback (𝓡 n) (𝓡 n) q α x) =
      integral (𝓡 n) o fun s => ψ i s • α s := by
    refine integral_eq_integral_of_injOn o' o (Φ i).open_source (isClosed_tsupport (f i)).isCompact
      (hf i) (fun _ _ => BoundarylessManifold.isInteriorPoint) ?_ ?_ (fun x _ => ho x)
      (IsSmoothForm.fun_smul (hψs i) hα) ?_ ?_ ?_
    · exact (Φ i).contMDiffOn_toFun.congr (hΦ i)
    · exact fun x hx y hy h => by rw [← hsymm i hx, h, hsymm i hy]
    · exact fun x hx => by
        rw [← hψ i hx]
        rfl
    · exact fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
    · exact fun s hs => by rw [hψ0 i hs, zero_smul]
  calc integral (𝓡 n) o' (pullback (𝓡 n) (𝓡 n) q α)
      = integral (𝓡 n) o'
          (fun x => (∑ i ∈ hfin.toFinset, f i x) • pullback (𝓡 n) (𝓡 n) q α x) := by
        congr 1
        funext x
        rw [hone, one_smul]
    _ = ∑ i ∈ hfin.toFinset, integral (𝓡 n) o fun s => ψ i s • α s :=
        (integral_sum_smul o' hα' _ fun i => (f i).contMDiff).trans
          (Finset.sum_congr rfl fun i _ => hint i)
    _ = integral (𝓡 n) o ((k : ℝ) • α) := by
        rw [← integral_sum_smul o hα _ hψs]
        congr 1
        funext s
        rw [hsum]
        rfl
    _ = k * integral (𝓡 n) o α := integral_smul_top o (by simp) _ α

/-- **The pairing on a finite covering**, up to a sign that does not depend on the maps. -/
theorem exists_sign_circlePairing_comp {R S : Type} [TopologicalSpace R] [T2Space R]
    [CompactSpace R] [PreconnectedSpace R] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R]
    [IsManifold (𝓡 2) ∞ R] [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o' : Manifold.Orientation (𝓡 2) R) (o : Manifold.Orientation (𝓡 2) S) {q : R → S}
    (hq : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ q) (hk : ∀ s, (q ⁻¹' {s}).ncard = k) :
    ∃ ε : ℤˣ, ∀ {f b : S → ℂ}, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f → (∀ s, ‖f s‖ = 1) →
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b → (∀ s, ‖b s‖ = 1) →
      circlePairing o' (fun x => f (q x)) (fun x => b (q x)) =
        (ε : ℤ) * (k * circlePairing o f b) := by
  have : IsManifold (𝓡 2) 1 R := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 2) 1 S := .of_le (n := ∞) (by simp)
  let oR : Manifold.Orientation (𝓡 2) R := o.comap q (hq.contMDiff.of_le (by simp)) fun x =>
    ((hq x).mfderivToContinuousLinearEquiv (by simp)).bijective
  have ho : oR.Preserves o q := Orientation.preserves_comap o q _ _
  have h1 {f : S → ℂ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) (x : R) :
      angularForm (𝓡 2) (f ∘ q) x = pullback (𝓡 2) (𝓡 2) q (angularForm (𝓡 2) f) x := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, angularForm_apply_eq v (mfderiv_comp x (hf.mdifferentiableAt (by simp))
      (hq.contMDiff.mdifferentiableAt (by simp))), angularForm_apply_eq (s := q x) _ rfl]
    rfl
  have h2 {f b : S → ℂ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) (hf1 : ∀ s, ‖f s‖ = 1)
      (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1) :
      circlePairing oR (fun x => f (q x)) (fun x => b (q x)) = k * circlePairing o f b := by
    rw [circlePairing, circlePairing, ← integral_pullback_covering hq ho hk
      (isSmoothForm_angularWedge hf hf1 hb hb1)]
    congr 1
    funext x
    rw [angularWedge, angularWedge, pullback_wedgeOne]
    exact congrArg₂ (wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)) (h1 hf x) (h1 hb x)
  rcases Manifold.Orientation.eq_or_eq_neg o' oR with h | h
  · exact ⟨1, fun hf hf1 hb hb1 => by rw [h, h2 hf hf1 hb hb1]; simp⟩
  · refine ⟨-1, fun hf hf1 hb hb1 => ?_⟩
    rw [h, circlePairing, integral_orientation_neg, ← circlePairing, h2 hf hf1 hb hb1]
    simp

end FurtherProofs.PropertyP
