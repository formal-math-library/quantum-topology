/-
Frames of a flat bundle from a line in it.
-/
import Canon.Lemmas.FurtherProofs.TwistedModuli.AdjointSections
import Canon.Lemmas.FurtherProofs.TwistedModuli.HolomorphicLines
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-!
# Frames of a flat bundle from a line in it

Let `ρ` be a special unitary representation of an extension of the group of a closed surface, such
that the kernel of the extension acts by scalars.  Endomorphisms of the bundle map a line in it to
the columns of a matrix function, and these are a frame off finitely many orbits.  They may be
chosen so that they are a frame at finitely many given points.

## Main definitions

* `TwistedModuli.IsLineFrame`: matrix functions that depend on a line.

## Main results

* `TwistedModuli.exists_isLineFrame`: there are such frames.
* `TwistedModuli.IsLineFrame.exists_finite`: where they are not invertible.
* `TwistedModuli.IsLineFrame.exists_hasPoles`: the poles of a frame.
-/

noncomputable section

open Filter Topology UpperHalfPlane Matrix UnitaryBundles LowDimensionalTopology.TwistedHodge FlatConnection
open QuantumRep.SUn FurtherProofs.LaszloSection LaszloTheta
open scoped MatrixGroups Matrix.Norms.L2Operator

namespace TwistedModuli

section Matrices

variable {n : ℕ} {M : ℂ → Matrix (Fin n) (Fin n) ℂ} {z : ℂ}

/-- The determinant of a meromorphic matrix. -/
theorem meromorphicAt_det (hM : ∀ a b, MeromorphicAt (fun w => M w a b) z) :
    MeromorphicAt (fun w => (M w).det) z := by
  simp only [det_apply']
  exact .fun_sum fun σ _ => .fun_mul (.const _ _) (.fun_prod fun i _ => hM _ _)

/-- The inverse of a meromorphic matrix. -/
theorem meromorphicAt_inv (hM : ∀ a b, MeromorphicAt (fun w => M w a b) z) (a b : Fin n) :
    MeromorphicAt (fun w => (M w)⁻¹ a b) z := by
  simp only [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, adjugate_apply]
  refine (meromorphicAt_det hM).fun_inv.fun_mul (meromorphicAt_det fun a' b' => ?_)
  by_cases h : a' = b
  · subst h
    simp
  · simpa [h] using hM a' b'

/-- A matrix with meromorphic entries. -/
theorem meromorphicAt_of_entries (hM : ∀ a b, MeromorphicAt (fun w => M w a b) z) :
    MeromorphicAt M z := by
  have e : M = fun w => ∑ a, ∑ b, M w a b • single a b (1 : ℂ) := funext fun w => by
    conv_lhs => rw [matrix_eq_sum_single (M w)]
    simp
  rw [e]
  exact .fun_sum fun a _ => .fun_sum fun b _ => .fun_smul (hM a b) (.const _ _)

/-- Finitely many matrices have a common matrix that makes their products invertible. -/
theorem exists_forall_det_ne_zero {ι : Type*} {Z : Set ι} (hZ : Z.Finite) {N : ℕ}
    {Y : ι → Matrix (Fin n) (Fin N) ℂ}
    (h : ∀ z ∈ Z, ∃ C : Matrix (Fin N) (Fin n) ℂ, (Y z * C).det ≠ 0) :
    ∃ C : Matrix (Fin N) (Fin n) ℂ, ∀ z ∈ Z, (Y z * C).det ≠ 0 := by
  let p (z : ι) : MvPolynomial (Fin N × Fin n) ℂ :=
    ((Y z).map (MvPolynomial.C (σ := Fin N × Fin n)) * mvPolynomialX (Fin N) (Fin n) ℂ).det
  have hp (z : ι) (c : Fin N × Fin n → ℂ) :
      MvPolynomial.eval c (p z) = (Y z * of fun l i => c (l, i)).det := by
    refine (RingHom.map_det _ _).trans (congrArg det ?_)
    ext a b
    simp [mul_apply]
  have h1 : ∏ z ∈ hZ.toFinset, p z ≠ 0 := Finset.prod_ne_zero_iff.2 fun z hz h0 => by
    obtain ⟨C, hC⟩ := h z (hZ.mem_toFinset.1 hz)
    exact hC ((hp z fun i => C i.1 i.2).symm.trans (by rw [h0, map_zero]))
  obtain ⟨c, hc⟩ : ∃ c, MvPolynomial.eval c (∏ z ∈ hZ.toFinset, p z) ≠ 0 := by
    by_contra! h2
    exact h1 (MvPolynomial.funext fun c => by rw [h2, map_zero])
  rw [map_prod, Finset.prod_ne_zero_iff] at hc
  exact ⟨_, fun z hz => hp z c ▸ hc z (hZ.mem_toFinset.2 hz)⟩

end Matrices

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {n : ℕ}

/-- The matrices `e z` depend linearly on the vectors `y z` of a line, and they change like them. -/
structure IsLineFrame (j : Γ →* SL(2, ℝ)) (π : Γ' →* Γ) (ρ : Γ' →* specialUnitaryGroup (Fin n) ℂ)
    (y : ℂ → Fin n → ℂ) (D : Set ℍ) (e : ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop where
  meromorphicAt : ∀ a b (z : ℍ), MeromorphicAt (fun w => e w a b) z
  tendsto : ∀ z : ℍ, z ∉ D → ∀ s : ℂ → ℂ,
    Tendsto (fun w => s w • y w) (𝓝[≠] (z : ℂ)) (𝓝 (y z)) →
    Tendsto (fun w => s w • e w) (𝓝[≠] (z : ℂ)) (𝓝 (e z))
  apply_smul : ∀ γ (z : ℍ) (r : ℂ), y ↑(j (π γ) • z) = r • (ρ γ).1 *ᵥ y z →
    e ↑(j (π γ) • z) = r • ((ρ γ).1 * e z)

section Exists

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {D : Set ℍ} {A : Type} [CommRing A]
  [Algebra ℂ A] {v : {z // z ∉ D} → A →ₐ[ℂ] ℂ} {π : Γ' →* RelatorGroup g}
  {ρ : Γ' →* specialUnitaryGroup (Fin n) ℂ} {y : ℂ → Fin n → ℂ}

/-- **Frames from a line**, which are frames at finitely many given points. -/
theorem exists_isLineFrame [NeZero n] (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hv : IsChart (mirrorHom h) D v) (hπ : Function.Surjective π)
    (hρ : ∀ γ, π γ = 1 → ∃ t : ℂ, (ρ γ).1 = t • 1) (hy : IsFlatLine (mirrorHom h) π ρ y)
    {Z : Set ℍ} (hZ : Z.Finite) (hZD : ∀ z ∈ Z, z ∉ D) :
    ∃ e, IsLineFrame (mirrorHom h) π ρ y D e ∧ ∀ z ∈ Z, (e z).det ≠ 0 := by
  have hj := isProperCocompact_mirrorHom hg hh
  obtain ⟨σ, hσ⟩ := exists_kronecker_conj_eq hπ (ρ := ρ) (ρ₀ := ρ)
    (fun γ hγ => (hρ γ hγ).imp fun t ht => ⟨ht, ht⟩) finProdFinEquiv
  have : NeZero (n * n) := ⟨mul_ne_zero (NeZero.ne n) (NeZero.ne n)⟩
  obtain ⟨S, -, ⟨q, hq⟩, hS⟩ := hv.exists_finite
  obtain ⟨k, F, hF, -⟩ := exists_isPolarFrame hg hh ⟨q, (hS q).2 ⟨1, by simpa using hq⟩⟩
    hv.smul_mem_iff σ
  replace hF := hF σ
  set F := F σ
  choose f hf ha hm using hF.hasPoles
  have hFf (a b) (z : ℍ) : (fun w => F w a b) =ᶠ[𝓝[≠] (z : ℂ)] f a b :=
    hv.eventually hj (fun w hw => hf a b ⟨w, hw⟩) z
  have hFM (a b) (z : ℍ) : MeromorphicAt (fun w => F w a b) z := by
    refine MeromorphicAt.congr ?_ (hFf a b z).symm
    by_cases hz : z ∈ D
    exacts [(hm a b z hz).1, (ha a b z hz).meromorphicAt]
  have hFl (a b) (z : ℍ) (hz : z ∉ D) :
      Tendsto (fun w => F w a b) (𝓝[≠] (z : ℂ)) (𝓝 (F z a b)) := by
    rw [show F z a b = f a b z from hf a b ⟨z, hz⟩]
    exact ((ha a b z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hFf a b z).symm
  let m : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  let Y (w : ℂ) : Matrix (Fin n) (Fin (n * n)) ℂ :=
    of fun p l => ((of fun p q => F w (m (p, q)) l) *ᵥ y w) p
  have hY (w : ℂ) (p l) : Y w p l = ∑ q, F w (m (p, q)) l * y w q := rfl
  obtain ⟨C, hC⟩ := exists_forall_det_ne_zero hZ (Y := fun z : ℍ => Y z) fun z hz => by
    obtain ⟨q, hq⟩ := Function.ne_iff.1 (hy.ne_zero z)
    let K : Matrix (Fin (n * n)) (Fin n) ℂ :=
      of fun l i => if l = m (i, q) then (y z q)⁻¹ else 0
    have h1 : F z * ((F z)⁻¹ * K) = K := mul_nonsing_inv_cancel_left _ _ <| by
      rw [hF.det_eq_one z (hZD z hz)]
      exact isUnit_one
    have h2 : Y z * ((F z)⁻¹ * K) = 1 := by
      ext p i
      have h3 : ∑ q', (F z * ((F z)⁻¹ * K)) (m (p, q')) i * y z q' = if p = i then 1 else 0 := by
        simp only [h1, K, of_apply, m.injective.eq_iff, Prod.mk.injEq, ite_mul, zero_mul, ite_and]
        split_ifs
        · simp [inv_mul_cancel₀ hq]
        · simp
      refine Eq.trans ?_ (h3.trans one_apply.symm)
      simp only [mul_apply (M := Y z), mul_apply (M := F z), hY, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    exact ⟨_, by rw [h2, det_one]; exact one_ne_zero⟩
  refine ⟨fun w => Y w * C, ⟨fun a b z => ?_, fun z hz s hs => ?_, fun γ z r hr => ?_⟩, hC⟩
  · simp only [mul_apply, hY]
    exact .fun_sum fun l _ => .fun_mul (.fun_sum fun q _ => (hFM _ _ z).fun_mul
      (hy.meromorphicAt q z)) (.const _ _)
  · have h1 : Tendsto (fun w => s w • Y w) (𝓝[≠] (z : ℂ)) (𝓝 (Y z)) := by
      refine tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun l => ?_
      refine (tendsto_finsetSum Finset.univ fun q _ => (hFl (m (p, q)) l z hz).mul
        (tendsto_pi_nhds.1 hs q)).congr fun w => ?_
      rw [Matrix.smul_apply, hY, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    refine (((continuous_id.matrix_mul (continuous_const (y := C))).tendsto (Y z)).comp h1).congr
      fun w => ?_
    exact Matrix.smul_mul _ _ _
  · have h1 : Y ↑(mirrorHom h (π γ) • z) = r • ((ρ γ).1 * Y z) := by
      ext p l
      have h2 := of_reindex_kronecker_mul m (ρ γ).1 (ρ γ).1 (F z) l
      rw [← hσ, ← hF.apply_smul] at h2
      change ((of fun p q => F ↑(mirrorHom h (π γ) • z) (m (p, q)) l) *ᵥ _) p = _
      rw [h2, hr, mulVec_smul, mulVec_mulVec, mul_assoc, mem_unitaryGroup_iff'.1 (ρ γ).2.1, mul_one,
        ← mulVec_mulVec]
      rfl
    change Y _ * C = _
    rw [h1, Matrix.smul_mul, Matrix.mul_assoc]

end Exists

variable {j : Γ →* SL(2, ℝ)} {π : Γ' →* Γ} {ρ : Γ' →* specialUnitaryGroup (Fin n) ℂ}
  {y : ℂ → Fin n → ℂ} {D D' : Set ℍ} {e e' : ℂ → Matrix (Fin n) (Fin n) ℂ}

/-- More points may be left out. -/
theorem IsLineFrame.mono (h : IsLineFrame j π ρ y D e) (hD : D ⊆ D') : IsLineFrame j π ρ y D' e :=
  { h with tendsto := fun z hz => h.tendsto z fun hz' => hz (hD hz') }

/-- The matrices are invertible next to every point, if one of them is. -/
theorem IsLineFrame.eventually_det_ne_zero (h : IsLineFrame j π ρ y D e)
    (hy : IsFlatLine j π ρ y) {z₁ : ℍ} (hz₁ : z₁ ∉ D) (h1 : (e z₁).det ≠ 0) (z : ℍ) :
    ∀ᶠ w in 𝓝[≠] (z : ℂ), (e w).det ≠ 0 := by
  have hM (z : ℍ) : MeromorphicAt (fun w => (e w).det) z :=
    meromorphicAt_det fun a b => h.meromorphicAt a b z
  have hP : MeromorphicOn (fun w => (e w).det) upperHalfPlaneSet := fun z hz => by
    lift z to ℍ using hz
    exact hM z
  refine (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hM z)).1
    (hP.meromorphicOrderAt_ne_top_of_isPreconnected (convex_halfSpace_im_gt 0).isPreconnected
      z₁.im_pos z.im_pos ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hM z₁)).2 ?_))
  obtain ⟨s, -, hs⟩ := hy.exists_tendsto z₁
  have h2 := (continuous_id.matrix_det.tendsto (e z₁)).comp (h.tendsto z₁ hz₁ s hs)
  filter_upwards [h2.eventually_ne h1] with w hw h0
  exact hw (by simp [h0])

/-- The inverse matrices change like the dual of the line. -/
theorem IsLineFrame.inv_apply_smul (h : IsLineFrame j π ρ y D e) (hy : IsFlatLine j π ρ y) {γ : Γ'}
    {z : ℍ} {r : ℂ} (hr : y ↑(j (π γ) • z) = r • (ρ γ).1 *ᵥ y z) (hd : (e z).det ≠ 0) :
    (e ↑(j (π γ) • z))⁻¹ = r⁻¹ • ((e z)⁻¹ * star (ρ γ).1) := by
  refine inv_eq_left_inv ?_
  rw [h.apply_smul γ z r hr, smul_mul_smul_comm, inv_mul_cancel₀ (hy.factor_ne_zero hr), one_smul,
    mul_assoc, ← mul_assoc (star _), mem_unitaryGroup_iff'.1 (ρ γ).2.1, one_mul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd)]

/-- The inverse matrices depend on the point like the dual of the line. -/
theorem IsLineFrame.tendsto_inv (h : IsLineFrame j π ρ y D e) {z : ℍ} (hz : z ∉ D)
    (hd : (e z).det ≠ 0) {s : ℂ → ℂ} (hs0 : ∀ᶠ w in 𝓝[≠] (z : ℂ), s w ≠ 0)
    (hs : Tendsto (fun w => s w • y w) (𝓝[≠] (z : ℂ)) (𝓝 (y z))) :
    Tendsto (fun w => (s w)⁻¹ • (e w)⁻¹) (𝓝[≠] (z : ℂ)) (𝓝 (e z)⁻¹) := by
  obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det (e z)).2 (isUnit_iff_ne_zero.2 hd)
  have h1 := h.tendsto z hz s hs
  have h2 : Tendsto (fun w => (s w • e w)⁻¹) (𝓝[≠] (z : ℂ)) (𝓝 (e z)⁻¹) := by
    simp only [nonsing_inv_eq_ringInverse]
    rw [← hu] at h1 ⊢
    exact (NormedRing.inverse_continuousAt u).tendsto.comp h1
  refine h2.congr' ?_
  filter_upwards [hs0, ((continuous_id.matrix_det.tendsto (e z)).comp h1).eventually_ne hd]
    with w hw hw'
  have hw' : (e w).det ≠ 0 := fun h0 => hw' (by simp [h0])
  exact Matrix.inv_smul' _ (Units.mk0 _ hw) (isUnit_iff_ne_zero.2 hw')

/-- The points at which the matrices are no frames are finitely many orbits. -/
theorem IsLineFrame.exists_finite (h : IsLineFrame j π ρ y D e) (hy : IsFlatLine j π ρ y)
    (hj : IsProperCocompact j) (hπ : Function.Surjective π) {A : Type} [CommRing A] [Algebra ℂ A]
    {v : {z // z ∉ D} → A →ₐ[ℂ] ℂ} (hv : IsChart j D v) {z₁ : ℍ} (hz₁ : z₁ ∉ D)
    (h1 : (e z₁).det ≠ 0) :
    ∃ S : Set ℍ, S.Finite ∧ ∀ z : ℍ, z ∈ D ∨ (e z).det = 0 ↔ ∃ γ, j γ • z ∈ S := by
  refine exists_finite_of_eventually (D := {z : ℍ | z ∈ D ∨ (e z).det = 0}) hj (fun γ z => ?_)
    fun z => ?_
  · refine or_congr (hv.smul_mem_iff γ z) ?_
    obtain ⟨γ, rfl⟩ := hπ γ
    obtain ⟨r, hr⟩ := hy.apply_smul γ z
    rw [h.apply_smul γ z r hr, det_smul, det_mul, (mem_specialUnitaryGroup_iff.1 (ρ γ).2).2,
      one_mul, mul_eq_zero_iff_left (pow_ne_zero _ (hy.factor_ne_zero hr))]
  · filter_upwards [hv.eventually hj (p := fun w => ∀ z' ∈ D, (z' : ℂ) ≠ w)
      (fun w hw z' hz' h => hw (UpperHalfPlane.ext h ▸ hz')) z,
      h.eventually_det_ne_zero hy hz₁ h1 z] with w h2 h3 z' hz' hw
    exact hz'.elim (fun hz' => h2 z' hz' hw) fun hz' => h3 (hw ▸ hz')

/-- **The poles of a frame**: the entries of the matrix and of the inverse, together. -/
theorem IsLineFrame.exists_hasPoles (h : IsLineFrame j π ρ y D e) (hy : IsFlatLine j π ρ y)
    (hj : IsProperCocompact j) (hπ : Function.Surjective π) {S : Set ℍ} (hS : S.Finite)
    (hD : ∀ z, z ∈ D ↔ ∃ γ, j γ • z ∈ S) (hd : ∀ z : ℍ, z ∉ D → (e z).det ≠ 0) (a b c d : Fin n) :
    ∃ k, HasPoles k fun z : {z // z ∉ D} => e z a b * (e z)⁻¹ c d := by
  let F (w : ℂ) : Matrix (Fin n) (Fin n) ℂ := e w * single b c 1 * (e w)⁻¹
  have hF (w a d) : F w a d = e w a b * (e w)⁻¹ c d := by
    simp [F, mul_apply, single_apply, ite_and]
  have hFM (z : ℍ) : MeromorphicAt F z := meromorphicAt_of_entries fun a d => by
    simp only [hF]
    exact (h.meromorphicAt a b z).fun_mul (meromorphicAt_inv (fun a b => h.meromorphicAt a b z) c d)
  have hL (γ) : ∃ L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ, ∀ z : ℍ,
      ∀ᶠ w in 𝓝[≠] (z : ℂ), F w = L (F (moebius (j γ) w)) := by
    obtain ⟨γ, rfl⟩ := hπ γ
    refine ⟨(LinearMap.mulLeftRight ℂ (star (ρ γ).1, (ρ γ).1)).toContinuousLinearMap, fun z => ?_⟩
    filter_upwards [eventually_notMem hj hS hD z] with w hw
    obtain ⟨w, hw, rfl⟩ := hw
    obtain ⟨r, hr⟩ := hy.apply_smul γ w
    have h1 := mem_unitaryGroup_iff'.1 (ρ γ).2.1
    change _ = star (ρ γ).1 * (e _ * _ * (e _)⁻¹) * (ρ γ).1
    rw [moebius_coe, h.inv_apply_smul hy hr (hd w hw), h.apply_smul γ w r hr, smul_mul_assoc,
      smul_mul_smul_comm, mul_inv_cancel₀ (hy.factor_ne_zero hr), one_smul]
    simp only [mul_assoc, h1, mul_one]
    rw [← mul_assoc (star _), h1, one_mul]
    simp only [F, mul_assoc]
  have hu (z : {z // z ∉ D}) : Tendsto F (𝓝[≠] (z.1 : ℂ)) (𝓝 (F z)) := by
    obtain ⟨s, hs0, hs⟩ := hy.exists_tendsto z
    refine (((h.tendsto z z.2 s hs).mul_const (single b c 1)).mul
      (h.tendsto_inv z.2 (hd z z.2) hs0 hs)).congr' (hs0.mono fun w hw => ?_)
    simp [F, smul_smul, hw]
  obtain ⟨k, hk⟩ := exists_hasPoles_of_tendsto hS hD hFM hL hu
  exact ⟨k, (congrArg (HasPoles k) (funext fun z => hF z a d)).mp (hk (LaszloRoute.entryCLM a d))⟩

end TwistedModuli
