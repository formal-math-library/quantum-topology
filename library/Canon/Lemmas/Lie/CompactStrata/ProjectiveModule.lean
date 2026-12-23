/-
Projective unitary representations of a centraliser with given values on the lattice.
-/
import Canon.Lemmas.Lie.CompactStrata.Centralizer
import Canon.Lemmas.Lie.CompactStrata.IntegralRootModule
import Canon.Lemmas.WittenVolume.Semisimple

/-!
# Projective representations of centralisers

An irreducible module of the subalgebra of the roots integral at `w` gives a projective
representation of the component of the centraliser of the torus point of `w`: an element `g` goes
to the class of the matrices intertwining the module with its twist by `g`, which is one line by
the lemma of Schur.  The matrices of determinant one in these lines form a compact group, so the
representation is unitary after conjugation.

For a linear form `lam` with integral values at the coroots of the roots integral at `w` the
torus then lifts to a periodic homomorphism into the unitary matrices, with determinant the
character of a form that is a multiple of `lam` on these coroots.

## Main results

* `LieStrata.IsCompactFrame.exists_projective_unitary`: the representation.
-/

open NormedSpace Module LieAlgebra
open scoped Matrix.Norms.L2Operator Matrix Topology

noncomputable section

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {τ : L →ₛₗ[starRingEnd ℂ] L} {w : ι → ℝ}
  {m : Type*} [Fintype m] [DecidableEq m] {π : L →ₗ[ℂ] Matrix m m ℂ}

/-- A map on a compact set is continuous if its graph is compact. -/
theorem continuousOn_of_isCompact_graph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {f : X → Y} {K : Set X} (h : IsCompact ((fun x => (x, f x)) '' K)) :
    ContinuousOn f K := by
  rw [continuousOn_iff_isClosed]
  refine fun C hC => ⟨Prod.fst '' ((fun x => (x, f x)) '' K ∩ Set.univ ×ˢ C),
    ((h.inter_right (isClosed_univ.prod hC)).image continuous_fst).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hK⟩
    exact ⟨⟨(x, f x), ⟨⟨x, hK, rfl⟩, trivial, hx⟩, rfl⟩, hK⟩
  · rintro ⟨⟨_, ⟨⟨y, hy, rfl⟩, -, hC'⟩, rfl⟩, hK⟩
    exact ⟨hC', hK⟩

variable (b φ) in
/-- The matrix `R` intertwines the module `π` with its twist by `g`. -/
def Intertwines (π : L →ₗ[ℂ] Matrix m m ℂ) (w : ι → ℝ) (g : Matrix n n ℂ) (R : Matrix m m ℂ) :
    Prop :=
  ∀ x ∈ integralSubalgebra b w, ∀ x', φ x' = g * φ x * g.adjugate → R * π x = π x' * R

namespace IsCompactFrame

variable (hF : IsCompactFrame G φ b τ)
include hF

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The subalgebra consists of the elements commuting with the torus point. -/
theorem mem_integralSubalgebra_iff_commute {x : L} :
    x ∈ integralSubalgebra b w ↔ Commute (torusPoint b φ w) (φ x) := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [← LieSubalgebra.mem_toSubmodule] at hx
    change x ∈ ⨆ β ∈ integralWeights b w, b.weightSpace β at hx
    rw [iSup_subtype'] at hx
    induction hx using Submodule.iSup_induction' with
    | mem β x hx =>
      refine hF.commute_torusPoint_map hx ?_
      rcases β.2 with h | h
      · exact ⟨0, by simp [show (β : ι → ℤ) = 0 from h, rootForm_apply]⟩
      · exact h.2.2
    | zero => rw [map_zero]; exact Commute.zero_right _
    | add x y _ _ hx hy => rw [map_add]; exact hx.add_right hy
  · refine (iSup₂_le fun β hβ y hy => ?_ :
      (⨆ β ∈ {β : ι → ℤ | ∃ k : ℤ, rootForm b β w = k}, b.weightSpace β) ≤
        (integralSubalgebra b w).toSubmodule) (hF.mem_biSup_weightSpace_of_commute hx)
    rcases eq_or_ne β 0 with rfl | h0
    · exact mem_integralSubalgebra b (Or.inl rfl) hy
    rcases eq_or_ne (b.weightSpace β) ⊥ with hb | hb
    · rw [(Submodule.eq_bot_iff _).1 hb y hy]
      exact zero_mem _
    · exact mem_integralSubalgebra b (Or.inr ⟨h0, hb, hβ⟩) hy

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- Conjugation by the component preserves the subalgebra. -/
theorem exists_map_eq_conj {g : Matrix n n ℂ}
    (hg : g ∈ centralizerComponent φ τ (torusPoint b φ w)) {x : L}
    (hx : x ∈ integralSubalgebra b w) :
    ∃ x' ∈ integralSubalgebra b w, φ x' = g * φ x * g.adjugate := by
  have hgG := hF.centralizerComponent_le _ hg
  obtain ⟨e, he, -⟩ := hF.exists_adjoint hgG
  refine ⟨e x, hF.mem_integralSubalgebra_iff_commute.2 ?_, he x⟩
  have h := hF.commute_conj hgG (hF.mem_integralSubalgebra_iff_commute.1 hx)
  rw [hF.conj_eq_self_of_commute hgG (commute_of_mem_centralizerComponent hg)] at h
  rwa [he]

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The exponential of the module intertwines the exponential of the group. -/
theorem intertwines_exp
    (hπ : ∀ x ∈ integralSubalgebra b w, ∀ y ∈ integralSubalgebra b w,
      π ⁅x, y⁆ = π x * π y - π y * π x)
    {y : L} (hy : τ y = y) (hc : Commute (torusPoint b φ w) (φ y)) :
    Intertwines b φ π w (exp (φ y)) (exp (π y)) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (Matrix m m ℂ) := .restrictScalars ℚ ℝ _
  obtain ⟨l, hl⟩ :=
    φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hF.isCompactForm.injective)
  let Λ : Matrix n n ℂ →L[ℝ] Matrix m m ℂ :=
    LinearMap.toContinuousLinearMap ((π ∘ₗ l).restrictScalars ℝ)
  have hΛ : ∀ z, Λ (φ z) = π z := fun z => congrArg π (LinearMap.congr_fun hl z)
  intro x hx x' hx'
  set A := π y
  set B := φ y
  have hmem : ∀ s : ℝ, exp (s • B) ∈ centralizerComponent φ τ (torusPoint b φ w) := fun s => by
    rw [show s • B = φ ((s : ℂ) • y) by rw [map_smul, Complex.coe_smul]]
    refine exp_mem_centralizerComponent ?_ ?_
    · rw [LinearMap.map_smulₛₗ, hy, Complex.conj_ofReal]
    · rw [map_smul]
      exact hc.smul_right _
  have hadj : ∀ s : ℝ, (exp (s • B)).adjugate = exp ((-s) • B) := fun s => by
    rw [neg_smul]
    exact left_inv_eq_right_inv (hF.adjugate_mul (hF.centralizerComponent_le _ (hmem s)))
      (exp_mul_exp_neg _)
  set X : ℝ → Matrix n n ℂ := fun s => exp (s • B) * φ x * exp ((-s) • B) with hX
  set F : ℝ → Matrix m m ℂ := fun s => exp ((-s) • A) * Λ (X s) * exp (s • A) with hF'
  have hyS : y ∈ integralSubalgebra b w := hF.mem_integralSubalgebra_iff_commute.2 hc
  have hder : ∀ s, HasDerivAt F 0 s := fun s => by
    have dB : HasDerivAt (fun u : ℝ => exp ((-u) • B)) (-B * exp (s • -B)) s := by
      simpa [neg_smul, smul_neg] using hasDerivAt_exp_smul_const' (-B) s
    have dX : HasDerivAt X (B * X s - X s * B) s := by
      refine ((hasDerivAt_exp_smul_const' B s).mul_const (φ x) |>.mul dB).congr_deriv ?_
      simp only [hX, smul_neg, neg_smul]
      rw [mul_assoc (exp (s • B) * φ x) (exp (-(s • B))) B,
        ← ((Commute.refl B).smul_right s).neg_right.exp_right.eq]
      noncomm_ring
    have dA : HasDerivAt (fun u : ℝ => exp ((-u) • A)) (exp (s • -A) * -A) s := by
      simpa [neg_smul, smul_neg] using hasDerivAt_exp_smul_const (-A) s
    refine ((dA.mul (Λ.hasFDerivAt.comp_hasDerivAt s dX)).mul
      (hasDerivAt_exp_smul_const' A s)).congr_deriv ?_
    obtain ⟨z, hz, hzX⟩ := hF.exists_map_eq_conj (hmem s) hx
    rw [hadj] at hzX
    have hXs : X s = φ z := hzX.symm
    simp only [Pi.mul_apply, Function.comp_apply, hXs]
    rw [← hF.isCompactForm.map_lie, hΛ, hΛ, hπ y hyS z hz, smul_neg, neg_smul]
    noncomm_ring
  have hconst : F 1 = F 0 :=
    is_const_of_deriv_eq_zero (fun u => (hder u).differentiableAt) (fun u => (hder u).deriv) 1 0
  have hX1 : X 1 = φ x' := by
    have h := hadj 1
    rw [one_smul] at h
    rw [hx', h]
    simp [hX]
  simp only [hF', hX1, hΛ, one_smul] at hconst
  simp only [hX, zero_smul, neg_zero, exp_zero, one_mul, mul_one, hΛ, neg_smul, one_smul] at hconst
  rw [← hconst, ← mul_assoc, ← mul_assoc, exp_mul_exp_neg, one_mul]

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] [DecidableEq m] in
/-- An intertwiner of a product. -/
theorem intertwines_mul {g g' : Matrix n n ℂ}
    (hg' : g' ∈ centralizerComponent φ τ (torusPoint b φ w)) {R R' : Matrix m m ℂ}
    (h : Intertwines b φ π w g R) (h' : Intertwines b φ π w g' R') :
    Intertwines b φ π w (g * g') (R * R') := by
  intro x hx x' hx'
  obtain ⟨z, hz, hzx⟩ := hF.exists_map_eq_conj hg' hx
  rw [mul_assoc, h' x hx z hzx, ← mul_assoc, h z hz x' ?_, mul_assoc]
  rw [hx', hzx, Matrix.adjugate_mul_distrib]
  simp only [mul_assoc]

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- An intertwiner of an inverse. -/
theorem intertwines_adjugate {g : Matrix n n ℂ}
    (hg : g ∈ centralizerComponent φ τ (torusPoint b φ w)) {R : Matrix m m ℂ}
    (h : Intertwines b φ π w g R) (hR : R.det = 1) :
    Intertwines b φ π w g.adjugate R.adjugate := by
  intro x hx x' hx'
  have hgG := hF.centralizerComponent_le _ hg
  obtain ⟨z, hz, hzx⟩ := hF.exists_map_eq_conj (hF.adjugate_mem_centralizerComponent hg) hx
  obtain rfl : x' = z := hF.isCompactForm.injective (hx'.trans hzx.symm)
  have hRR : R * R.adjugate = 1 := by rw [Matrix.mul_adjugate, hR, one_smul]
  have hRR' : R.adjugate * R = 1 := by rw [Matrix.adjugate_mul, hR, one_smul]
  have h1 := h x' hz x (by
    rw [hzx, show g.adjugate.adjugate = g from left_inv_eq_right_inv
      (hF.adjugate_mul (hF.adjugate_mem hgG)) (hF.adjugate_mul hgG)]
    simp only [← mul_assoc, hF.mul_adjugate hgG, one_mul]
    simp only [mul_assoc, hF.mul_adjugate hgG, mul_one])
  have h2 := congrArg (fun Z => R.adjugate * Z * R.adjugate) h1
  simp only [← mul_assoc, hRR', one_mul] at h2
  rw [h2, mul_assoc (R.adjugate * π x), hRR, mul_one]

variable (hirr : ∀ W : Submodule ℂ (m → ℂ),
  (∀ x ∈ integralSubalgebra b w, ∀ u ∈ W, π x *ᵥ u ∈ W) → W = ⊥ ∨ W = ⊤)
include hirr

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- A non-zero intertwiner is invertible. -/
theorem det_ne_zero_of_intertwines {g : Matrix n n ℂ}
    (hg : g ∈ centralizerComponent φ τ (torusPoint b φ w)) {R : Matrix m m ℂ}
    (h : Intertwines b φ π w g R) (hR : R ≠ 0) : R.det ≠ 0 := by
  intro hdet
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  rcases hirr (LinearMap.ker R.mulVecLin) fun x hx u hu => by
      obtain ⟨x', -, hx'⟩ := hF.exists_map_eq_conj hg hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu ⊢
      rw [Matrix.mulVec_mulVec, h x hx x' hx', ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]
    with h' | h'
  · exact hu0 ((Submodule.mem_bot ℂ).1 (h' ▸ (LinearMap.mem_ker.2 hu : u ∈ LinearMap.ker
      R.mulVecLin)))
  · exact hR (Matrix.ext_of_mulVec_single fun i => by
      rw [Matrix.zero_mulVec]
      exact LinearMap.mem_ker.1 (h' ▸ Submodule.mem_top : Pi.single i 1 ∈ LinearMap.ker _))

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- **Intertwiners form a line.** -/
theorem exists_smul_of_intertwines [Nonempty m] {g : Matrix n n ℂ}
    (hg : g ∈ centralizerComponent φ τ (torusPoint b φ w)) {R R' : Matrix m m ℂ}
    (hR : R.det ≠ 0) (h : Intertwines b φ π w g R) (h' : Intertwines b φ π w g R') :
    ∃ c : ℂ, R' = c • R := by
  have hu : IsUnit R.det := isUnit_iff_ne_zero.2 hR
  set Z := R⁻¹ * R'
  have hcomm : ∀ x ∈ integralSubalgebra b w, Z * π x = π x * Z := fun x hx => by
    obtain ⟨x', -, hx'⟩ := hF.exists_map_eq_conj hg hx
    have h2 := congrArg (fun Y => R⁻¹ * Y * R⁻¹) (h x hx x' hx')
    simp only [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul] at h2
    rw [mul_assoc (R⁻¹ * π x') R, Matrix.mul_nonsing_inv _ hu, mul_one] at h2
    rw [mul_assoc, h' x hx x' hx', ← mul_assoc, ← h2, mul_assoc]
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.mulVecLin Z)
  rcases hirr (Module.End.eigenspace (Matrix.mulVecLin Z) c) fun x hx u hu => by
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hu ⊢
      rw [Matrix.mulVec_mulVec, hcomm x hx, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul]
    with h | h
  · exact absurd h hc
  · refine ⟨c, ?_⟩
    have hZ : Z = c • 1 := Matrix.ext_of_mulVec_single fun i => by
      have hi : Pi.single i 1 ∈ Module.End.eigenspace (Matrix.mulVecLin Z) c :=
        h ▸ Submodule.mem_top
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hi
      rw [hi, Matrix.smul_mulVec, Matrix.one_mulVec]
    calc R' = R * Z := by
          simp only [Z, ← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul]
      _ = c • R := by rw [hZ, mul_smul_comm, mul_one]

omit hirr [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] [DecidableEq m] in
/-- Intertwining is a closed condition over the component. -/
theorem isClosed_setOf_intertwines :
    IsClosed {p : Matrix n n ℂ × Matrix m m ℂ |
      p.1 ∈ centralizerComponent φ τ (torusPoint b φ w) ∧ Intertwines b φ π w p.1 p.2} := by
  obtain ⟨l, hl⟩ :=
    φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hF.isCompactForm.injective)
  have hΛ : Continuous (π ∘ₗ l) := LinearMap.continuous_of_finiteDimensional _
  have heq : {p : Matrix n n ℂ × Matrix m m ℂ |
      p.1 ∈ centralizerComponent φ τ (torusPoint b φ w) ∧ Intertwines b φ π w p.1 p.2} =
      Prod.fst ⁻¹' (centralizerComponent φ τ (torusPoint b φ w) : Set (Matrix n n ℂ)) ∩
        ⋂ x ∈ integralSubalgebra b w, {p | p.2 * π x =
          (π ∘ₗ l) (p.1 * φ x * p.1.adjugate) * p.2} := by
    ext ⟨g, R⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe,
      Set.mem_iInter]
    refine and_congr_right fun hg => ⟨fun h x hx => ?_, fun h x hx x' hx' => ?_⟩
    · obtain ⟨x', -, hx'⟩ := hF.exists_map_eq_conj hg hx
      rw [h x hx x' hx', ← hx']
      exact congrArg (fun z => π z * R) (LinearMap.congr_fun hl x').symm
    · rw [h x hx, ← hx']
      exact congrArg (fun z => π z * R) (LinearMap.congr_fun hl x')
  rw [heq]
  refine ((hF.isCompact_centralizerComponent _).isClosed.preimage continuous_fst).inter
    (isClosed_biInter fun x _ => isClosed_eq (continuous_snd.mul continuous_const) ?_)
  exact (hΛ.comp ((continuous_fst.mul continuous_const).mul
    continuous_fst.matrix_adjugate)).mul continuous_snd

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- Every element has an intertwiner of determinant one. -/
theorem exists_intertwines [Nonempty m]
    (hπ : ∀ x ∈ integralSubalgebra b w, ∀ y ∈ integralSubalgebra b w,
      π ⁅x, y⁆ = π x * π y - π y * π x)
    {g : Matrix n n ℂ} (hg : g ∈ centralizerComponent φ τ (torusPoint b φ w)) :
    ∃ R, R.det = 1 ∧ Intertwines b φ π w g R := by
  have : ProperSpace (Matrix m m ℂ) := FiniteDimensional.proper ℂ _
  set C := {p : Matrix n n ℂ × Matrix m m ℂ |
    p.1 ∈ centralizerComponent φ τ (torusPoint b φ w) ∧ Intertwines b φ π w p.1 p.2}
  suffices hex : ∀ g ∈ centralizerComponent φ τ (torusPoint b φ w),
      ∃ R, R ≠ 0 ∧ Intertwines b φ π w g R by
    obtain ⟨R, hR0, hR⟩ := hex g hg
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (R.det)⁻¹ (Fintype.card_pos (α := m))
    refine ⟨c • R, ?_, fun x hx x' hx' => by rw [smul_mul_assoc, mul_smul_comm, hR x hx x' hx']⟩
    rw [Matrix.det_smul, hc, inv_mul_cancel₀ (hF.det_ne_zero_of_intertwines hirr hg hR hR0)]
  set K := centralizerComponent φ τ (torusPoint b φ w)
  have himg : IsClosed (Prod.fst '' (C ∩ Set.univ ×ˢ Metric.sphere 0 1)) := by
    refine (IsCompact.image ?_ continuous_fst).isClosed
    refine IsCompact.of_isClosed_subset
      ((hF.isCompact_centralizerComponent _).prod (isCompact_sphere 0 1))
      (hF.isClosed_setOf_intertwines.inter (isClosed_univ.prod Metric.isClosed_sphere))
      fun p hp => ⟨hp.1.1, hp.2.2⟩
  have hiff : ∀ g, g ∈ Prod.fst '' (C ∩ Set.univ ×ˢ Metric.sphere 0 1) ↔
      g ∈ K ∧ ∃ R, R ≠ 0 ∧ Intertwines b φ π w g R := by
    intro g
    constructor
    · rintro ⟨⟨g, R⟩, ⟨⟨hgK, hR⟩, -, hn⟩, rfl⟩
      exact ⟨hgK, R, fun h => by simp [h] at hn, hR⟩
    · rintro ⟨hgK, R, hR0, hR⟩
      refine ⟨(g, (‖R‖⁻¹ : ℂ) • R), ⟨⟨hgK, fun x hx x' hx' => ?_⟩, trivial, ?_⟩, rfl⟩
      · rw [smul_mul_assoc, mul_smul_comm, hR x hx x' hx']
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hR0)]
  have hone : Intertwines b φ π w 1 1 := fun x hx x' hx' => by
    rw [Matrix.adjugate_one, one_mul, mul_one] at hx'
    rw [hF.isCompactForm.injective hx', one_mul, mul_one]
  intro g hg
  refine ((hiff g).1 (closure_minimal (fun q hq => ?_) himg hg)).2
  refine (hiff q).2 ?_
  induction hq using Submonoid.closure_induction with
  | mem q hq =>
    obtain ⟨y, hy, hc, rfl⟩ := hq
    let +nondep : NormedAlgebra ℚ (Matrix m m ℂ) := .restrictScalars ℚ ℝ _
    exact ⟨exp_mem_centralizerComponent hy hc, _, (NormedSpace.isUnit_exp _).ne_zero,
      hF.intertwines_exp hπ hy hc⟩
  | one => exact ⟨one_mem _, 1, one_ne_zero, hone⟩
  | mul p q hp hq ihp ihq =>
    obtain ⟨hpK, R, hR0, hR⟩ := ihp
    obtain ⟨hqK, R', hR'0, hR'⟩ := ihq
    refine ⟨mul_mem hpK hqK, R * R', fun h => ?_, hF.intertwines_mul hqK hR hR'⟩
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_zero] at this
    exact mul_ne_zero (hF.det_ne_zero_of_intertwines hirr hpK hR hR0)
      (hF.det_ne_zero_of_intertwines hirr hqK hR' hR'0) this

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The intertwiners of determinant one form a compact set. -/
theorem isCompact_setOf_intertwines [Nonempty m] :
    IsCompact {p : Matrix n n ℂ × Matrix m m ℂ |
      (p.1 ∈ centralizerComponent φ τ (torusPoint b φ w) ∧ Intertwines b φ π w p.1 p.2) ∧
        p.2.det = 1} := by
  have : ProperSpace (Matrix m m ℂ) := FiniteDimensional.proper ℂ _
  set K := centralizerComponent φ τ (torusPoint b φ w)
  set C := {p : Matrix n n ℂ × Matrix m m ℂ | p.1 ∈ K ∧ Intertwines b φ π w p.1 p.2}
  have hcpt : IsCompact (C ∩ Set.univ ×ˢ Metric.sphere 0 1) :=
    IsCompact.of_isClosed_subset
      ((hF.isCompact_centralizerComponent _).prod (isCompact_sphere 0 1))
      (hF.isClosed_setOf_intertwines.inter (isClosed_univ.prod Metric.isClosed_sphere))
      fun p hp => ⟨hp.1.1, hp.2.2⟩
  obtain ⟨ε, hε, hlb⟩ := hcpt.exists_forall_le' (f := fun p => ‖p.2.det‖)
    (continuous_snd.matrix_det.norm.continuousOn) (a := 0) fun p hp => norm_pos_iff.2
      (hF.det_ne_zero_of_intertwines hirr hp.1.1 hp.1.2 fun h => by simpa [h] using hp.2.2)
  refine IsCompact.of_isClosed_subset
    ((hF.isCompact_centralizerComponent _).prod
      (isCompact_closedBall (0 : Matrix m m ℂ) (max 1 ε⁻¹)))
    (hF.isClosed_setOf_intertwines.inter (isClosed_eq continuous_snd.matrix_det continuous_const))
    fun p hp => ⟨hp.1.1, ?_⟩
  obtain ⟨⟨hK, hI⟩, hdet⟩ := hp
  rw [mem_closedBall_zero_iff]
  have h0 : p.2 ≠ 0 := fun h => by
    rw [h, Matrix.det_zero] at hdet
    exact zero_ne_one hdet
  by_contra hlt
  rw [not_le, max_lt_iff] at hlt
  have h := hlb (p.1, (‖p.2‖⁻¹ : ℂ) • p.2) ⟨⟨hK, fun x hx x' hx' => by
    rw [smul_mul_assoc, mul_smul_comm, hI x hx x' hx']⟩, trivial, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]⟩
  simp only [Matrix.det_smul, hdet, mul_one, norm_pow, norm_inv, Complex.norm_real,
    norm_norm] at h
  have h1 : ‖p.2‖⁻¹ ^ Fintype.card m ≤ ‖p.2‖⁻¹ :=
    pow_le_of_le_one (inv_nonneg.2 (norm_nonneg _)) (inv_le_one_of_one_le₀ hlt.1.le)
      Fintype.card_ne_zero
  have h2 : ‖p.2‖⁻¹ < ε := inv_lt_of_inv_lt₀ hε hlt.2
  linarith

omit hirr hF [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- Determinant and trace of the torus of a module spanned by weight vectors. -/
theorem exists_det_exp_eq (ν : Dual ℝ (ι → ℝ))
    (hspan : Submodule.span ℂ {u : m → ℂ | ∃ δ : ι → ℤ, ∀ x,
      π (cartanVec b x) *ᵥ u = ((ν x + rootForm b δ x : ℝ) : ℂ) • u} = ⊤) :
    ∃ μ : Dual ℝ (ι → ℝ), (∀ x, Matrix.trace (π (cartanVec b x)) = (μ x : ℂ)) ∧
      (∀ x, (exp (π ((2 * Real.pi * Complex.I : ℂ) • cartanVec b x))).det =
        Complex.exp (2 * Real.pi * Complex.I * μ x)) ∧
      ∀ z, IsIntegral z → exp (π ((2 * Real.pi * Complex.I : ℂ) • cartanVec b z)) =
        Complex.exp (2 * Real.pi * Complex.I * ν z) • 1 := by
  obtain ⟨S, hS, hSspan, hSind⟩ := exists_linearIndependent ℂ
    {u : m → ℂ | ∃ δ : ι → ℤ, ∀ x, π (cartanVec b x) *ᵥ u = ((ν x + rootForm b δ x : ℝ) : ℂ) • u}
  have : Fintype S := hSind.setFinite.fintype
  let bas : Module.Basis S ℂ (m → ℂ) :=
    Module.Basis.mk hSind (by rw [Subtype.range_coe, hSspan, hspan])
  choose δ hδ using fun i : S => hS i.2
  classical
  let μ : Dual ℝ (ι → ℝ) := ∑ i, (ν + rootForm b (δ i))
  have hμ : ∀ x, μ x = ∑ i, (ν x + rootForm b (δ i) x) := fun x => by simp [μ]
  have hdiag : ∀ (M : Matrix m m ℂ) (c : S → ℂ), (∀ i : S, M *ᵥ (i : m → ℂ) = c i • (i : m → ℂ)) →
      M.trace = ∑ i, c i ∧ M.det = ∏ i, c i := by
    intro M c hM
    have h : LinearMap.toMatrix bas bas (Matrix.toLin' M) = Matrix.diagonal c := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, show bas j = (j : m → ℂ) from
        Module.Basis.mk_apply _ _ _, hM, map_smul, ← show bas j = (j : m → ℂ) from
        Module.Basis.mk_apply _ _ _, bas.repr_self]
      by_cases h : i = j
      · simp [h]
      · simp [h]
    constructor
    · have h1 := LinearMap.trace_eq_matrix_trace ℂ bas (Matrix.toLin' M)
      rw [Matrix.trace_toLin'_eq, h, Matrix.trace_diagonal] at h1
      exact h1
    · have h1 := LinearMap.det_toMatrix bas (Matrix.toLin' M)
      rw [LinearMap.det_toLin', h, Matrix.det_diagonal] at h1
      exact h1.symm
  have heig : ∀ x (i : S), exp (π ((2 * Real.pi * Complex.I : ℂ) • cartanVec b x)) *ᵥ (i : m → ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((ν x + rootForm b (δ i) x : ℝ) : ℂ)) • (i : m → ℂ) :=
    fun x i => Matrix.exp_mulVec_of_mulVec_eq_smul (by
      rw [map_smul, Matrix.smul_mulVec, hδ i x, smul_smul])
  refine ⟨μ, fun x => ?_, fun x => ?_, fun z hz => ?_⟩
  · rw [(hdiag _ _ fun i => hδ i x).1, hμ, Complex.ofReal_sum]
  · rw [(hdiag _ _ (heig x)).2, hμ, ← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
  · refine Matrix.toLin'.injective (bas.ext fun i => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, show bas i = (i : m → ℂ) from
      Module.Basis.mk_apply _ _ _, heig, Matrix.smul_mulVec, Matrix.one_mulVec]
    congr 1
    choose q hq using hz
    obtain ⟨l, hl⟩ : ∃ l : ℤ, rootForm b (δ i) z = l :=
      ⟨∑ j, q j * ∑ a, δ i a * b.A a j, by simp [rootForm_apply, hq]⟩
    rw [hl, Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_intCast,
      mul_comm _ (l : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]

omit hirr [DecidableEq m] in
/-- The Cartan element of a coroot of the centraliser has trace zero in the module. -/
theorem trace_coroot_eq_zero
    (hπ : ∀ x ∈ integralSubalgebra b w, ∀ y ∈ integralSubalgebra b w,
      π ⁅x, y⁆ = π x * π y - π y * π x)
    {β : ι → ℤ} (hβ : β ∈ integralRoots b w) :
    Matrix.trace (π (cartanVec b (hF.alcoveSystem.coroot (rootForm b β)))) = 0 := by
  obtain ⟨e, f, he, hf, -, ht⟩ := hF.exists_triple_coroot hβ.1 hβ.2.1
  show Matrix.trace (π (cartanVec b (corootOf b τ (rootForm b β)))) = 0
  rw [← ht.lie_e_f, hπ e (mem_integralSubalgebra b (Or.inr hβ) he) f
    (mem_integralSubalgebra b (Or.inr (hF.neg_mem_integralRoots hβ)) hf), Matrix.trace_sub,
    Matrix.trace_mul_comm, sub_self]

omit hirr in
/-- **The projective unitary representation of a centraliser.**  It has periodic lifts on the
torus, whose determinant is the character of a form that is a multiple of `lam` on the coroots. -/
theorem exists_projective_unitary (w : ι → ℝ) (lam : Dual ℝ (ι → ℝ))
    (hlam : ∀ β ∈ integralRoots b w,
      ∃ z : ℤ, lam (hF.alcoveSystem.coroot (rootForm b β)) = z) :
    ∃ (k : ℕ) (s : Matrix n n ℂ → Matrix (Fin k) (Fin k) ℂ)
      (U : (ι → ℝ) → Matrix (Fin k) (Fin k) ℂ) (μ : Dual ℝ (ι → ℝ)), 0 < k ∧
      (∀ g ∈ centralizerComponent φ τ (torusPoint b φ w), s g ∈ Matrix.unitaryGroup (Fin k) ℂ) ∧
      (∀ g ∈ centralizerComponent φ τ (torusPoint b φ w),
        ∀ h ∈ centralizerComponent φ τ (torusPoint b φ w),
          ∃ z : ℂ, s (g * h) = z • (s g * s h)) ∧
      (∀ M, ContinuousOn (fun g => s g * M * star (s g))
        (centralizerComponent φ τ (torusPoint b φ w) : Set (Matrix n n ℂ))) ∧
      Continuous U ∧ (∀ x, U x ∈ Matrix.unitaryGroup (Fin k) ℂ) ∧
      (∀ x y, U (x + y) = U x * U y) ∧ (∀ z, IsIntegral z → U z = 1) ∧
      (∀ x, ∃ z : ℂ, s (torusPoint b φ x) = z • U x) ∧
      (∀ x, (U x).det = Complex.exp (2 * Real.pi * Complex.I * μ x)) ∧
      ∀ β ∈ integralRoots b w, μ (hF.alcoveSystem.coroot (rootForm b β)) =
        k * lam (hF.alcoveSystem.coroot (rootForm b β)) := by
  classical
  obtain ⟨c, hc⟩ := hF.exists_weight_add_nat w (-lam) fun β hβ => by
    obtain ⟨z, hz⟩ := hlam β hβ
    exact ⟨-z, by rw [LinearMap.neg_apply, hz, Int.cast_neg]⟩
  set ν : Dual ℝ (ι → ℝ) := -lam + weightForm c
  obtain ⟨k, π, hk, hπ, hirr, hspan⟩ := hF.exists_integral_module w ν hc
  obtain ⟨μ, hμtr, hμdet, hint⟩ := exists_det_exp_eq (b := b) ν hspan
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set K := centralizerComponent φ τ (torusPoint b φ w)
  set C := {p : Matrix n n ℂ × Matrix (Fin k) (Fin k) ℂ |
    (p.1 ∈ K ∧ Intertwines b φ π w p.1 p.2) ∧ p.2.det = 1}
  have hC : IsCompact C := hF.isCompact_setOf_intertwines hirr
  -- the group of the intertwiners of determinant one
  let E : Submonoid (Matrix (Fin k) (Fin k) ℂ) :=
    { carrier := Prod.snd '' C
      one_mem' := ⟨(1, 1), ⟨⟨one_mem K, fun x hx x' hx' => by
        rw [Matrix.adjugate_one, one_mul, mul_one] at hx'
        rw [hF.isCompactForm.injective hx', one_mul, mul_one]⟩, Matrix.det_one⟩, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨⟨g, R⟩, ⟨⟨hg, hR⟩, hRd⟩, rfl⟩ ⟨⟨g', R'⟩, ⟨⟨hg', hR'⟩, hR'd⟩, rfl⟩
        exact ⟨(g * g', R * R'), ⟨⟨mul_mem hg hg', hF.intertwines_mul hg' hR hR'⟩,
          by rw [Matrix.det_mul, hRd, hR'd, one_mul]⟩, rfl⟩ }
  have hEdet : ∀ R ∈ E, R.det = 1 := by
    rintro _ ⟨⟨g, R⟩, ⟨-, hd⟩, rfl⟩
    exact hd
  have hEadj : ∀ R ∈ E, R.adjugate ∈ E := by
    rintro _ ⟨⟨g, R⟩, ⟨⟨hg, hR⟩, hd⟩, rfl⟩
    refine ⟨(g.adjugate, R.adjugate), ⟨⟨hF.adjugate_mem_centralizerComponent hg,
      hF.intertwines_adjugate hg hR hd⟩, ?_⟩, rfl⟩
    rw [Matrix.det_adjugate, hd, one_pow]
  let : Group E :=
    { (inferInstance : Monoid E) with
      inv := fun R => ⟨(R : Matrix (Fin k) (Fin k) ℂ).adjugate, hEadj R R.2⟩
      inv_mul_cancel := fun R => Subtype.ext (by
        show (R : Matrix (Fin k) (Fin k) ℂ).adjugate * R = 1
        rw [Matrix.adjugate_mul, hEdet R R.2, one_smul]) }
  have : IsTopologicalGroup E :=
    { continuous_mul := continuous_mul
      continuous_inv := Topology.IsInducing.subtypeVal.continuous_iff.2
        (show Continuous fun R : E => (R : Matrix (Fin k) (Fin k) ℂ).adjugate from
          continuous_subtype_val.matrix_adjugate) }
  have : CompactSpace E := isCompact_iff_compactSpace.1 (hC.image continuous_snd)
  obtain ⟨P, Q, ι', hPQ, hQP, -, hu, hι'⟩ :=
    WittenVolume.exists_conj_unitary (ι := E.subtype) continuous_subtype_val
  have hu' : ∀ R ∈ E, P * R * Q ∈ Matrix.unitaryGroup (Fin k) ℂ := fun R hR => by
    have h := hu ⟨R, hR⟩
    rwa [hι'] at h
  choose! r hrdet hr using fun g (hg : g ∈ K) => hF.exists_intertwines hirr hπ hg
  have hrE : ∀ g ∈ K, r g ∈ E := fun g hg => ⟨(g, r g), ⟨⟨hg, hr g hg⟩, hrdet g hg⟩, rfl⟩
  have hline : ∀ g ∈ K, ∀ R, Intertwines b φ π w g R → ∃ z : ℂ, R = z • r g := fun g hg R hR =>
    hF.exists_smul_of_intertwines hirr hg (by rw [hrdet g hg]; exact one_ne_zero) (hr g hg) hR
  have hPmul : ∀ R R' : Matrix (Fin k) (Fin k) ℂ, P * (R * R') * Q = P * R * Q * (P * R' * Q) := by
    intro R R'
    simp only [mul_assoc, ← mul_assoc Q P, hQP, one_mul]
  let e : ℂ := 2 * Real.pi * Complex.I
  let V : (ι → ℝ) → Matrix (Fin k) (Fin k) ℂ := fun x => exp (π (e • cartanVec b x))
  let U : (ι → ℝ) → Matrix (Fin k) (Fin k) ℂ := fun x =>
    Complex.exp (e * lam x) • (P * V x * Q)
  have hy : ∀ x, τ (e • cartanVec b x) = e • cartanVec b x := fun x => by
    have h := hF.conj_smul_cartanVec (2 * Real.pi) x
    simpa [e] using h
  have hcomm : ∀ x, Commute (torusPoint b φ w) (φ (e • cartanVec b x)) := fun x => by
    rw [show φ (e • cartanVec b x) = torusDir b φ x from rfl]
    exact (hF.commute_torusDir w x).exp_left
  have htK : ∀ x, torusPoint b φ x ∈ K := hF.torusPoint_mem_centralizerComponent w
  have hVint : ∀ x, Intertwines b φ π w (torusPoint b φ x) (V x) := fun x =>
    hF.intertwines_exp hπ (hy x) (hcomm x)
  have hnorm : ∀ t : ℝ, ‖Complex.exp (e * t)‖ = 1 := fun t => by
    rw [Complex.norm_exp]
    simp [e]
  have hVdet : ∀ x, ‖(V x).det‖ = 1 := fun x => by rw [hμdet]; exact hnorm _
  have hVU : ∀ x, P * V x * Q ∈ Matrix.unitaryGroup (Fin k) ℂ := fun x => by
    obtain ⟨z, hz⟩ := hline _ (htK x) _ (hVint x)
    have hz1 : ‖z‖ = 1 := by
      have h := congrArg (fun M => ‖M.det‖) hz
      simp only [Matrix.det_smul, hrdet _ (htK x), mul_one, norm_pow, hVdet] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).1 h.symm
    rw [hz, mul_smul_comm, smul_mul_assoc]
    have hu2 := hu' _ (hrE _ (htK x))
    rw [Matrix.mem_unitaryGroup_iff'] at hu2 ⊢
    rw [star_smul, smul_mul_smul_comm, hu2, Complex.star_def, Complex.conj_mul', hz1]
    simp
  refine ⟨k, fun g => P * r g * Q, U, μ + (k : ℝ) • lam, hk, fun g hg => hu' _ (hrE g hg),
    fun g hg h hh => ?_, fun M => ?_, ?_, fun x => ?_, fun x y => ?_, fun z hz => ?_,
    fun x => ?_, fun x => ?_, fun β hβ => ?_⟩
  · obtain ⟨z, hz⟩ := hline (g * h) (mul_mem hg hh) _
      (hF.intertwines_mul hh (hr g hg) (hr h hh))
    have hz0 : z ≠ 0 := fun h0 => by
      have h1 := congrArg Matrix.det hz
      rw [Matrix.det_mul, hrdet g hg, hrdet h hh, h0, zero_smul, Matrix.det_zero, one_mul] at h1
      exact one_ne_zero h1
    refine ⟨z⁻¹, ?_⟩
    rw [← hPmul, hz, mul_smul_comm, smul_mul_assoc, inv_smul_smul₀ hz0]
  · refine continuousOn_of_isCompact_graph ?_
    have himg : (fun g => (g, P * r g * Q * M * star (P * r g * Q))) '' (K : Set (Matrix n n ℂ)) =
        (fun p : Matrix n n ℂ × Matrix (Fin k) (Fin k) ℂ =>
          (p.1, P * p.2 * Q * M * star (P * p.2 * Q))) '' C := by
      ext q
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨(g, r g), ⟨⟨hg, hr g hg⟩, hrdet g hg⟩, rfl⟩
      · rintro ⟨⟨g, R⟩, ⟨⟨hg, hR⟩, hd⟩, rfl⟩
        obtain ⟨z, rfl⟩ := hline g hg R hR
        have hz1 : ‖z‖ = 1 := by
          rw [Matrix.det_smul, hrdet g hg, mul_one] at hd
          have h := congrArg (fun c => ‖c‖) hd
          simp only [norm_pow, norm_one] at h
          exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).1 h
        refine ⟨g, hg, ?_⟩
        simp only [mul_smul_comm, smul_mul_assoc, star_smul, smul_smul, Complex.star_def,
          Complex.conj_mul', hz1]
        simp
    rw [himg]
    refine hC.image (continuous_fst.prodMk ?_)
    exact (((continuous_const.mul continuous_snd).mul continuous_const).mul continuous_const).mul
      (continuous_star.comp ((continuous_const.mul continuous_snd).mul continuous_const))
  · let +nondep : NormedAlgebra ℚ (Matrix (Fin k) (Fin k) ℂ) := .restrictScalars ℚ ℝ _
    have hl : Continuous fun x => π (e • cartanVec b x) :=
      ((π.restrictScalars ℝ).comp
        ((e • LinearMap.id : L →ₗ[ℂ] L).restrictScalars ℝ |>.comp (cartanVec b))
        ).continuous_of_finiteDimensional.congr fun x => rfl
    exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      lam.continuous_of_finiteDimensional))).smul
        ((continuous_const.mul (exp_continuous.comp hl)).mul continuous_const)
  · show Complex.exp (e * lam x) • (P * V x * Q) ∈ Matrix.unitaryGroup (Fin k) ℂ
    have hu2 := hVU x
    rw [Matrix.mem_unitaryGroup_iff'] at hu2 ⊢
    rw [star_smul, smul_mul_smul_comm, hu2, Complex.star_def, Complex.conj_mul', hnorm]
    simp
  · let +nondep : NormedAlgebra ℚ (Matrix (Fin k) (Fin k) ℂ) := .restrictScalars ℚ ℝ _
    have hV : V (x + y) = V x * V y := by
      have hS : ∀ x, e • cartanVec b x ∈ integralSubalgebra b w := fun x =>
        hF.mem_integralSubalgebra_iff_commute.2 (hcomm x)
      have h0 : ⁅e • cartanVec b x, e • cartanVec b y⁆ = 0 := hF.isCompactForm.injective (by
        rw [hF.isCompactForm.map_lie, map_zero,
          show φ (e • cartanVec b x) = torusDir b φ x from rfl,
          show φ (e • cartanVec b y) = torusDir b φ y from rfl,
          (hF.commute_torusDir x y).eq, sub_self])
      have hcm : Commute (π (e • cartanVec b x)) (π (e • cartanVec b y)) := by
        have h := hπ _ (hS x) _ (hS y)
        rw [h0, map_zero] at h
        exact sub_eq_zero.1 h.symm
      show exp (π (e • cartanVec b (x + y))) = _
      rw [map_add, smul_add, map_add, Matrix.exp_add_of_commute _ _ hcm]
    show Complex.exp (e * lam (x + y)) • (P * V (x + y) * Q) =
      Complex.exp (e * lam x) • (P * V x * Q) * (Complex.exp (e * lam y) • (P * V y * Q))
    rw [hV, hPmul, smul_mul_smul_comm, map_add, Complex.ofReal_add, mul_add, Complex.exp_add]
  · show Complex.exp (e * lam z) • (P * V z * Q) = 1
    rw [show V z = Complex.exp (e * ν z) • 1 from hint z hz, mul_smul_comm, smul_mul_assoc,
      mul_one, hPQ, smul_smul, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    have hν : lam z + ν z = weightForm c z := by simp [ν]
    obtain ⟨l, hl⟩ : ∃ l : ℤ, weightForm c z = l := by
      choose q hq using hz
      exact ⟨∑ j, q j * c j, by simp [weightForm_apply, hq]⟩
    rw [hν, hl, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I, one_smul]
  · obtain ⟨z, hz⟩ := hline _ (htK x) _ (hVint x)
    have hz0 : z ≠ 0 := fun h0 => by
      have h1 := hVdet x
      rw [hz, h0, zero_smul, Matrix.det_zero, norm_zero] at h1
      exact zero_ne_one h1
    refine ⟨z⁻¹ * (Complex.exp (e * lam x))⁻¹, ?_⟩
    show P * r (torusPoint b φ x) * Q = _ • (Complex.exp (e * lam x) • (P * V x * Q))
    rw [smul_smul, inv_mul_cancel_right₀ (Complex.exp_ne_zero _), hz,
      mul_smul_comm, smul_mul_assoc, inv_smul_smul₀ hz0]
  · show (Complex.exp (e * lam x) • (P * V x * Q)).det = _
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, mul_right_comm P.det, ← Matrix.det_mul P,
      hPQ, Matrix.det_one, one_mul, hμdet, ← Complex.exp_nat_mul, ← Complex.exp_add,
      Fintype.card_fin]
    congr 1
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_natCast, e]
    ring
  · have h0 := hμtr (hF.alcoveSystem.coroot (rootForm b β))
    rw [hF.trace_coroot_eq_zero hπ hβ] at h0
    have h1 : μ (hF.alcoveSystem.coroot (rootForm b β)) = 0 := by exact_mod_cast h0.symm
    simp [h1]

end IsCompactFrame

end LieStrata
