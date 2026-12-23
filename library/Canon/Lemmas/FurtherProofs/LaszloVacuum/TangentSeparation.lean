/-
Values of vacua that separate tangent vectors.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Tangent
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Quantum
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Discriminant.Vacuum
import Canon.Lemmas.FurtherProofs.LaszloVacuum.WordCurves
import Canon.Lemmas.FurtherProofs.LaszloVacuum.WordFamilies

/-!
# Values of vacua that separate tangent vectors

Where the discriminant determinant of vacua does not vanish, the quotients of the sections with the
values of these vacua separate the tangent vectors of the moduli space.

## Main results

* `LaszloVacuum.dproj_eq_zero_of_det_ne_zero`
-/

noncomputable section

open CFT FurtherTheory.Faithful FlatConnection LaszloLoops LaszloRoute LieAlgebra Module
  QuantumRep.SUn Topology Filter
open scoped Manifold ContDiff MatrixGroups

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloVacuum

/-- The size of a basis of the traceless matrices. -/
theorem card_basis_sl {N : ℕ} (hN : 1 ≤ N) {B : Type*} [Fintype B]
    (b : Basis B ℂ (SpecialLinear.sl (Fin N) ℂ)) : Fintype.card B = N ^ 2 - 1 := by
  have hne : Matrix.traceLinearMap (Fin N) ℂ ℂ ≠ 0 := fun h => by
    have h1 := congrArg (fun φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ =>
      φ (Matrix.single ⟨0, hN⟩ ⟨0, hN⟩ 1)) h
    simp at h1
  have h2 := Dual.finrank_ker_add_one_of_ne_zero hne
  rw [finrank_matrix, finrank_self, mul_one, Fintype.card_fin, ← sq] at h2
  rw [← h2, ← finrank_eq_card_basis b]
  rfl

/-- A linear map on a real space is injective if its image contains that of an injective linear map
on a complex space of half the dimension. -/
theorem injective_of_forall_exists {T J ι : Type*} [AddCommGroup T] [Module ℝ T]
    [FiniteDimensional ℝ T] [Fintype J] [Finite ι] (hT : finrank ℝ T = 2 * Fintype.card J)
    (A : T →ₗ[ℝ] ι → ℂ) (E : (J → ℂ) →ₗ[ℂ] ι → ℂ) (hE : Function.Injective E)
    (h : ∀ x, ∃ τ, A τ = E x) : Function.Injective A := by
  have h1 : LinearMap.range (E.restrictScalars ℝ) ≤ LinearMap.range A := by
    rintro _ ⟨x, rfl⟩
    exact h x
  have h2 : finrank ℝ (LinearMap.range (E.restrictScalars ℝ)) = 2 * Fintype.card J := by
    rw [LinearMap.finrank_range_of_inj (f := E.restrictScalars ℝ) hE, finrank_pi_fintype]
    simp [mul_comm]
  have h3 := Submodule.finrank_mono h1
  have h4 := A.finrank_range_add_finrank_ker
  exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega))

variable {g N : ℕ} {Q : QuantumModuli g N 0} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h}

/-- Quotients of sections are functions on the moduli space. -/
theorem exists_quotient {ι : Type*} [Fintype ι] {M : ℕ+} {S : ι → Q.Total → ℂ}
    (hS : ∀ i, S i ∈ Q.globalSections M h hh) {a : ι} {p₀ : IrrTotal Q} (ha : S a p₀.1 ≠ 0) :
    letI := Q.charted
    ∃ G : irreducibleModuli g N 0 → ι → ℂ,
      MDifferentiableAt (𝓡 (moduliDim g N)) 𝓘(ℝ, ι → ℂ) G (Q.projIrr p₀) ∧
        ∀ᶠ m in 𝓝 (Q.projIrr p₀), ∀ p, Q.projIrr p = m → G m = fun i => S i p.1 / S a p.1 := by
  let := Q.charted
  have := Q.isManifold
  obtain ⟨σ, hσp, hσ, hσπ⟩ := Manifold.exists_contMDiffAt_section_of_surjective_mfderiv
    Q.contMDiff_proj (Q.surjective_mfderiv_proj p₀)
  have hσp' : σ (Q.projIrr p₀) = p₀ := hσp
  refine ⟨fun m i => S i (σ m).1 / S a (σ m).1, ?_, ?_⟩
  · have hs : ∀ i, ContMDiffAt (𝓡 (moduliDim g N)) 𝓘(ℝ, ℂ) ∞ (fun m => S i (σ m).1)
        (Q.projIrr p₀) := fun i =>
      ((hS i).2.1.1.contMDiffAt (x := σ (Q.projIrr p₀))).comp (Q.projIrr p₀) hσ.self_of_nhds
    have ha' : S a (σ (Q.projIrr p₀)).1 ≠ 0 := by rwa [hσp']
    have hdiv : ContDiffAt ℝ ∞ (fun (z : ι → ℂ) i => z i / z a)
        fun i => S i (σ (Q.projIrr p₀)).1 := contDiffAt_pi.2 fun i => by
      simp only [div_eq_mul_inv]
      exact (contDiff_apply ℝ ℂ i).contDiffAt.mul ((contDiff_apply ℝ ℂ a).contDiffAt.inv ha')
    exact (hdiv.contMDiffAt.comp (Q.projIrr p₀) (contMDiffAt_pi_space.2 hs)).mdifferentiableAt
      (by simp)
  · filter_upwards [hσπ] with m hm p hp
    obtain ⟨c, hc⟩ := (Q.proj_eq_iff (σ m).1 p.1).1 (congrArg Subtype.val (hm.trans hp.symm))
    have h1 : ∀ i, S i p.1 * (c : ℂ) ^ (M : ℕ) = S i (σ m).1 := fun i => (hS i).2.1.2 c _ _ hc
    funext i
    rw [← h1 i, ← h1 a, mul_div_mul_right _ _ (pow_ne_zero _ (Circle.coe_ne_zero c))]

/-- **The values of vacua separate tangent vectors** where their discriminant does not vanish. -/
theorem dproj_eq_zero_of_det_ne_zero {hN : 2 ≤ N} {κ : Q.Total → List (RootFactor N) → ℂ}
    (hκ : IsComparison Q hN h hh κ) {ρ : IrreducibleRep g N 0} {w : List (RootFactor N)}
    (hw : Glues h ρ.1 w) {p₀ : IrrTotal Q}
    (hp : Q.projIrr p₀ = ρ.toModuli) {m : ℕ+} {B L : Type} [Fintype B] [Fintype L] [DecidableEq B]
    [DecidableEq L] (hL : Fintype.card L = g - 1)
    (b : Module.Basis B ℂ (SpecialLinear.sl (Fin N) ℂ)) (c : L → LaurentSeries ℂ)
    {φ : Option (L × B) → Module.Dual ℂ (vacuumModule hN m)}
    (hdet : (Matrix.of fun i j =>
      φ i (pointOperator hN m b c j (loopOrbitVector hN m w))).det ≠ 0)
    {S : Option (L × B) → Q.Total → ℂ} (hS : ∀ i, S i ∈ Q.globalSections m h hh)
    (hSφ : ∀ (i) (ρ : Rep g N) (w : List (RootFactor N)) (p : Q.Total), Glues h ρ w →
      Q.proj p = ρ.toModuli → S i p = κ p w ^ (m : ℕ) * φ i (loopOrbitVector hN m w))
    {a : Option (L × B)} (ha : S a p₀.1 ≠ 0) {v : EuclideanSpace ℝ (Fin (moduliDim g N + 1))}
    (hv : ∀ i, mfderiv (𝓡 (moduliDim g N + 1)) 𝓘(ℝ, ℂ)
      (fun q : IrrTotal Q => S i q.1 / S a q.1) p₀ v = (0 : ℂ)) : Q.dproj p₀ v = 0 := by
  let := Q.charted
  have := Q.isManifold
  have : NeZero N := ⟨by omega⟩
  obtain ⟨G, hG, hGS⟩ := exists_quotient hS ha
  -- the derivative of the quotients on the moduli space
  let A : EuclideanSpace ℝ (Fin (moduliDim g N)) →ₗ[ℝ] Option (L × B) → ℂ :=
    (mfderiv (𝓡 (moduliDim g N)) 𝓘(ℝ, Option (L × B) → ℂ) G (Q.projIrr p₀)).toLinearMap
  have hAv : A (Q.dproj p₀ v) = 0 := by
    funext i
    have hπ : ContMDiff (𝓡 (moduliDim g N + 1)) (𝓡 (moduliDim g N)) ∞ Q.projIrr := Q.contMDiff_proj
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option (L × B) => ℂ) i
      ).hasMFDerivAt (x := G (Q.projIrr p₀))
    have h2 := (h1.comp _ hG.hasMFDerivAt).comp p₀
      ((hπ p₀).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := h2.congr_of_eventuallyEq (f₁ := fun q : IrrTotal Q => S i q.1 / S a q.1) (by
      filter_upwards [hπ.continuous.continuousAt.eventually hGS] with q hq
      exact (congrFun (hq q rfl) i).symm)
    have h4 := hv i
    rw [h3.mfderiv] at h4
    exact h4
  set u := loopOrbitVector hN m w
  let E : (L × B → ℂ) →ₗ[ℂ] Option (L × B) → ℂ := LinearMap.pi fun i =>
    ∑ p : L × B, (φ i (pointOperator hN m b c (some p) u) / φ a u -
      φ i u * φ a (pointOperator hN m b c (some p) u) / φ a u ^ 2) • LinearMap.proj p
  have hEi : ∀ x i, E x i = ∑ p : L × B, (φ i (pointOperator hN m b c (some p) u) / φ a u -
      φ i u * φ a (pointOperator hN m b c (some p) u) / φ a u ^ 2) * x p := fun x i => by
    simp [E, LinearMap.sum_apply]
  have ha' : φ a u ≠ 0 := fun h0 => ha (by
    rw [hSφ a ρ.1 w p₀.1 hw (congrArg Subtype.val hp), h0, mul_zero])
  have hE : Function.Injective E := by
    refine (injective_iff_map_eq_zero E).2 fun x hx => ?_
    let y : Option (L × B) → ℂ := fun j => j.elim
      (-∑ p : L × B, φ a (pointOperator hN m b c (some p) u) * x p) fun p => φ a u * x p
    have hy : y = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet <| funext fun i => by
      have h1 : φ a u ^ 2 * E x i = 0 := by rw [hx, Pi.zero_apply, mul_zero]
      rw [hEi, Finset.mul_sum] at h1
      rw [Matrix.mulVec, dotProduct, Fintype.sum_option, Pi.zero_apply, ← h1]
      change φ i u * -∑ p : L × B, φ a (pointOperator hN m b c (some p) u) * x p +
        ∑ p : L × B, φ i (pointOperator hN m b c (some p) u) * (φ a u * x p) = _
      rw [mul_neg, neg_add_eq_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      field_simp
    funext p
    exact (mul_eq_zero.1 (congrFun hy (some p))).resolve_left ha'
  have hAE : ∀ x, ∃ τ, A τ = E x := by
    intro x
    set X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ) :=
      ∑ p : L × B, x p • (b p.2).1.map fun z => z • c p.1
    have hX : X.trace = 0 := by
      rw [Matrix.trace_sum]
      refine Finset.sum_eq_zero fun p _ => ?_
      have h0 : ∑ i, (b p.2).1 i i = 0 := (b p.2).2
      rw [Matrix.trace_smul, Matrix.trace, Finset.sum_congr rfl fun i _ => by
        rw [Matrix.diag_apply, Matrix.map_apply], ← Finset.sum_smul, h0, zero_smul, smul_zero]
    have hXu : matrixAction (vacuumRep hN m) X =
        ∑ p : L × B, x p • pointOperator hN m b c (some p) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul]
      exact congrArg (fun y => x p • (vacuumRep hN m).toLieHom (AffineLaurent.loop _ _ y))
        (matrixLoop_map (c p.1) (b p.2))
    obtain ⟨l, hl⟩ := exists_isWordCurve (hN := hN) w hX
    have hl0 : Glues h ρ.1 (wordAt l 0) := by
      obtain ⟨C, D, hC, hdC, hmC, hD, hdD, hCD⟩ := hw
      refine ⟨C, D, hC, hdC, hmC, hD, hdD, ?_⟩
      filter_upwards [hCD, self_mem_nhdsWithin] with s hs hs0
      rw [hs, hl.loopMatrix_zero s hs0]
    obtain ⟨γ, -, -, -, hγ0, -, hγ, hγl⟩ :=
      exists_isWordFamilyAt_of_affine Q.two_le_genus hN hh hl.exists_affine hl0
    have hc : ContMDiffAt 𝓘(ℝ) (𝓡 (moduliDim g N)) ∞ (fun t => (γ t).toModuli) 0 :=
      IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff (two_pos.trans_le Q.two_le_genus) hγ
    have h0 : (γ 0).toModuli = Q.projIrr p₀ := by rw [hγ0, hp]
    -- the values along the curve
    have hval : ∀ᶠ t in 𝓝 (0 : ℝ), G (γ t).toModuli = fun i =>
        φ i (loopOrbitVector hN m (wordAt l t)) / φ a (loopOrbitVector hN m (wordAt l t)) := by
      filter_upwards [hγl, hc.continuousAt.eventually (h0 ▸ hGS)] with t ht htG
      obtain ⟨p, hp⟩ := surjective_projIrr Q (γ t).toModuli
      have h1 := hκ.ne_zero (γ t).1 _ p.1 ht (congrArg Subtype.val hp)
      rw [htG p hp]
      funext i
      rw [hSφ i (γ t).1 _ p.1 ht (congrArg Subtype.val hp),
        hSφ a (γ t).1 _ p.1 ht (congrArg Subtype.val hp),
        mul_div_mul_left _ _ (pow_ne_zero _ h1)]
    obtain ⟨r, hr⟩ := hl.exists_hasDerivAt m
    refine ⟨mfderiv 𝓘(ℝ) (𝓡 (moduliDim g N)) (fun t => (γ t).toModuli) 0 (1 : ℝ), ?_⟩
    have hd : HasDerivAt (fun t => G (γ t).toModuli) (E x) 0 := by
      refine (hasDerivAt_pi.2 fun i => ?_).congr_of_eventuallyEq hval
      have hu : loopOrbitVector hN m (wordAt l 0) = u := hl.loopOrbitVector_zero m
      have h1 := (hr (φ i)).div (hr (φ a)) (by rwa [hu])
      refine h1.congr_deriv ?_
      have h2 : ∀ i, φ i (matrixAction (vacuumRep hN m) X u) =
          ∑ p : L × B, φ i (pointOperator hN m b c (some p) u) * x p := fun i => by
        rw [hXu, LinearMap.sum_apply, map_sum]
        exact Finset.sum_congr rfl fun p _ => by
          rw [LinearMap.smul_apply, map_smul, smul_eq_mul, mul_comm]
      have h3 : E x i = (∑ p : L × B, φ i (pointOperator hN m b c (some p) u) * x p) / φ a u -
          φ i u / φ a u ^ 2 * ∑ p : L × B, φ a (pointOperator hN m b c (some p) u) * x p := by
        rw [hEi, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [h3, hu, h2, h2]
      field_simp
      ring
    rw [← h0] at hG
    have h1 := hG.hasMFDerivAt.comp (0 : ℝ) (hc.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := h1.mfderiv.symm.trans (hd.hasFDerivAt.hasMFDerivAt.mfderiv)
    rw [h0] at h2
    have h3 := congrArg (fun D : ℝ →L[ℝ] (Option (L × B) → ℂ) => D 1) h2
    exact h3.trans (one_smul ℝ _)
  have h1 := injective_of_forall_exists (by
    rw [finrank_euclideanSpace, Fintype.card_fin, Fintype.card_prod, hL,
      card_basis_sl (by omega) b, mul_comm (g - 1)]) A E hE hAE
  exact h1 (hAv.trans (map_zero A).symm)

end LaszloVacuum

end
