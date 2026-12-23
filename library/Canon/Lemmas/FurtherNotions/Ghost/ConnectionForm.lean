/-
The connection form of the ghost vacua in the preferred frame.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.Series
import Canon.Lemmas.FurtherNotions.Ghost.Families
import Canon.Lemmas.FurtherNotions.Ghost.Frames
import Canon.Lemmas.FurtherNotions.Ghost.Law
import Canon.Lemmas.FurtherNotions.Ghost.Line
import Canon.Lemmas.FurtherNotions.Ghost.Value
import Canon.Lemmas.FurtherNotions.Ghost.ZeroModes
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The connection form of the ghost vacua

Along a smooth path of pointed curves the preferred frames of the ghost vacua can be chosen
differentiable, and for a motion with expansions `ℓ` the connection form in them is
`-1 / 6` times the sum of the residues of `S_L ℓ`, for the projective connection `S_L` normalised on
the Lagrangian subgroup.

## Main results

* `FurtherNotions.Ghost.exists_isConnectionForm`: the connection form.
-/

noncomputable section

open Filter Topology AlgebraicTopology BordismB FarTopology.ConformalBlocks
open FarTopology.ConformalBlocks.Connection (monomialAt residueSum differential)
open CFT.InsertionData (powerTuples)
open scoped Manifold

namespace FurtherNotions.Ghost

/-- The derivative of a determinant at the unit matrix is the trace. -/
theorem hasDerivAt_det_of_eq_one {n : Type*} [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℂ}
    {A' : Matrix n n ℂ} {t : ℝ} (hA : ∀ i j, HasDerivAt (fun τ => A τ i j) (A' i j) t)
    (h1 : A t = 1) : HasDerivAt (fun τ => (A τ).det) A'.trace t := by
  simp only [Matrix.det_apply']
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun (σ : Equiv.Perm n) _ =>
    (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => hA (σ i) i).const_mul
      ((Equiv.Perm.sign σ : ℤ) : ℂ)
  refine h.congr_deriv ?_
  rw [Finset.sum_eq_single 1 (fun σ _ hσ => ?_) (by simp)]
  · simp [h1, Matrix.trace]
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
    obtain ⟨j, hji, hj⟩ : ∃ j ≠ i, σ j ≠ j := by
      obtain ⟨a, ha⟩ := not_forall.1 (Equiv.ext_iff.not.1 hσ)
      by_cases hai : a = i
      · subst hai
        exact ⟨σ a, ha, fun h => ha (σ.injective h)⟩
      · exact ⟨a, hai, ha⟩
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩) (by
      rw [h1, Matrix.one_apply_ne hj]), zero_smul]

/-- The sum of the residues against polar parts is differentiable along with the coefficients. -/
theorem hasDerivAt_residueSum {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → LaurentSeries ℂ}
    (hp : p ∈ CFT.InsertionData.monomialTuples ι) {w : ℝ → ι → LaurentSeries ℂ}
    {w' : ι → LaurentSeries ℂ} {t : ℝ}
    (hw : ∀ i k, HasDerivAt (fun τ => (w τ i).coeff k) ((w' i).coeff k) t) :
    HasDerivAt (fun τ => residueSum p (w τ)) (residueSum p w') t := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, n⟩, rfl⟩ := hx
    change HasDerivAt (fun τ => residueSum (monomialAt i _) (w τ))
      (residueSum (monomialAt i _) w') t
    simp only [FarTopology.ConformalBlocks.Connection.residueSum_monomialAt]
    exact hw i _
  | zero => simpa using hasDerivAt_const t (0 : ℂ)
  | add x y _ _ hx hy =>
    simp only [map_add, LinearMap.add_apply]
    exact hx.add hy
  | smul a x _ hx =>
    simp only [map_smul, LinearMap.smul_apply]
    exact hx.const_smul a

/-- **The connection form at the zero modes**: when the one-forms with dual polar parts vary by
Rauch's formula. -/
theorem IsCurveData.zeroModes_mem_lawSpace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Submodule ℂ (ι → LaurentSeries ℂ)} {g h : ℕ} {p : Fin g → ι → LaurentSeries ℂ}
    {w : ℝ → Fin g → ι → LaurentSeries ℂ} {χ : Fin h → ι → LaurentSeries ℂ} {q : Fin h → ι} {t : ℝ}
    (H : IsCurveData E p (w t) χ q) (hp : ∀ i, p i ∈ CFT.InsertionData.monomialTuples ι)
    (hχ : ∀ k, differential (χ k) = 0) {e : ℝ → Module.Dual ℂ (Fock ι)}
    (he : ∀ f ∈ E, ∀ v, e t (functionMode f v) = 0)
    (hdet : ∀ᶠ τ in 𝓝 t, e τ (zeroModes p q) = Matrix.det fun i j => residueSum (p i) (w τ j))
    {ℓ : ι → LaurentSeries ℂ} {M : ℕ} (hM : ∀ i, ∀ k < -(M : ℤ), (ℓ i).coeff k = 0)
    {C : ι → ℕ → ι → LaurentSeries ℂ} (hC : ∀ i r v, e t (formMode (C i r) v) = 0)
    (hpol : ∀ i r j, ∀ k : ℤ, k < 0 →
      (C i r j).coeff k = if j = i ∧ k = -((r : ℤ) + 2) then 1 else 0)
    (hw : ∀ j i k, HasDerivAt (fun τ => (w τ j i).coeff k) (((-differential (ℓ * w t j) -
      ∑ i, ∑ r ∈ Finset.range M, ((r + 1 : ℂ) * (ℓ i * w t j i).coeff (-(r + 1 : ℤ))) • C i r :
        ι → LaurentSeries ℂ) i).coeff k) t) :
    zeroModes p q ∈ lawSpace e t ℓ (-∑ i, ∑ r ∈ Finset.range M, ∑ k ∈ Finset.range M,
      ((r : ℂ) + 1) * (ℓ i).coeff (-((k : ℤ) + r + 1)) * (C i r i).coeff k) := by
  have h1 : (fun i j => residueSum (p i) (w t j)) = (1 : Matrix (Fin g) (Fin g) ℂ) := by
    funext i j
    rw [H.dual, Matrix.one_apply]
  have het : e t (zeroModes p q) = 1 := by
    rw [hdet.self_of_nhds, h1, Matrix.det_one]
  have hd := hasDerivAt_det_of_eq_one (A := fun τ i j => residueSum (p i) (w τ j))
    (A' := fun i j => residueSum (p i) (-differential (ℓ * w t j) - ∑ i, ∑ r ∈ Finset.range M,
      ((r + 1 : ℂ) * (ℓ i * w t j i).coeff (-(r + 1 : ℤ))) • C i r))
    (fun i j => hasDerivAt_residueSum (hp i) (hw j)) h1
  rw [mem_lawSpace, map_neg, H.apply_energyMomentum_zeroModes he hχ hM hC hpol, het]
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq hdet
  change ∑ a, residueSum (p a) (-differential (ℓ * w t a) - ∑ i, ∑ r ∈ Finset.range M,
      ((r + 1 : ℂ) * (ℓ i * w t a i).coeff (-(r + 1 : ℤ))) • C i r) = _
  have h2 : ∀ a i (r : ℕ), (ℓ i * w t a i).coeff (-(r + 1 : ℤ)) =
      ∑ k ∈ Finset.range M, (ℓ i).coeff (-((k : ℤ) + r + 1)) * (w t a i).coeff k := fun a i r => by
    rw [mul_comm, LaurentSeries.coeff_mul_eq_sum_range (H.form_mem a i) (hM i) (N := M) (by omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, show -((r : ℤ) + 1) - k = -((k : ℤ) + r + 1) by ring]
  have h3 : ∀ a, residueSum (p a) (-differential (ℓ * w t a)) =
      residueSum (ℓ * differential (p a)) (w t a) := fun a => by
    rw [map_neg, residueSum_differential, neg_neg]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.mul_apply, Pi.mul_apply]; ring_nf
  have h4 : ∑ a, ∑ i, ∑ r ∈ Finset.range M, ((r : ℂ) + 1) *
      (∑ k ∈ Finset.range M, (ℓ i).coeff (-((k : ℤ) + r + 1)) * (w t a i).coeff k) *
        residueSum (p a) (C i r) =
      ∑ i, ∑ r ∈ Finset.range M, ∑ k ∈ Finset.range M,
        ((r : ℂ) + 1) * (ℓ i).coeff (-((k : ℤ) + r + 1)) *
          ∑ a, residueSum (p a) (C i r) * (w t a i).coeff k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
  simp only [map_sub, h3, map_sum, map_smul, h2, smul_eq_mul, Finset.sum_sub_distrib, h4, mul_sub]
  ring

variable {S : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve S m}
  {L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1)} {t : ℝ}
  {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y} {ℓ σ : PointIndex S m → LaurentSeries ℂ}

/-- The points of a smooth path stay in their components. -/
theorem point_mem_connectedComponent (hc : PointedCurve.IsSmoothPath c) (τ τ' : ℝ)
    (i : PointIndex S m) : (c τ).point i ∈ connectedComponent ((c τ').point i) :=
  (isPreconnected_range (hc.contMDiff_point i).continuous).subset_connectedComponent ⟨τ', rfl⟩
    ⟨τ, rfl⟩

/-- The connection form, from the forms of the second kind. -/
theorem exists_isConnectionForm_of_secondKind (hc : PointedCurve.IsSmoothPath c)
    (hL : S.surface.IsCupLagrangian L) (hV : PointedCurve.IsMotion c t V ℓ)
    [DecidableEq (PointIndex S m)] {M : ℕ} (hM : ∀ i, ∀ k < -(M : ℤ), (ℓ i).coeff k = 0)
    {η : PointIndex S m → ℕ → CovectorField S.surface.carrier}
    {C : PointIndex S m → ℕ → PointIndex S m → LaurentSeries ℂ}
    (hη : ∀ i r, letI := (c t).complexStructure.chartedSpace
      IsHolomorphicFormOn (η i r) {(c t).point i}ᶜ ∧
        HasZeroPeriods S.surface (η i r) {(c t).point i}ᶜ L)
    (hC : ∀ i r j, IsFormExpansion (η i r) ((c t).insertion.coord j) (C i r j))
    (hpol : ∀ i r j, ∀ k : ℤ, k < 0 →
      (C i r j).coeff k = if j = i ∧ k = -((r : ℤ) + 2) then 1 else 0) :
    ∃ e : ℝ → Module.Dual ℂ (Fock (PointIndex S m)),
      (∀ᶠ τ in 𝓝 t, IsPreferredFrame (c τ) L (e τ)) ∧
        IsConnectionForm e t ℓ (-∑ i, ∑ r ∈ Finset.range M, ∑ k ∈ Finset.range M,
          ((r : ℂ) + 1) * (ℓ i).coeff (-((k : ℤ) + r + 1)) * (C i r i).coeff k) := by
  classical
  obtain ⟨g, θ, w, hθ, hw, hwp, hvar⟩ := exists_unitPeriodFamily hc t hL
  obtain ⟨h, q, hq⟩ := exists_componentPoints (c t)
  have hmem : ∀ τ i x, (c τ).point i ∈ connectedComponent x ↔
      (c t).point i ∈ connectedComponent x := fun τ i x => by
    rw [← connectedComponent_eq_iff_mem, ← connectedComponent_eq_iff_mem,
      connectedComponent_eq (point_mem_connectedComponent hc t τ i)]
  have hqτ : ∀ τ x, ∃! k, (c τ).point (q k) ∈ connectedComponent x := fun τ x => by
    simpa only [hmem τ] using hq x
  obtain ⟨p, hp, hpw⟩ := hθ.self_of_nhds.exists_dual_tuples hw.self_of_nhds
  set χ : Fin h → PointIndex S m → LaurentSeries ℂ := fun k j => HahnSeries.single 0
    (if (c t).point j ∈ connectedComponent ((c t).point (q k)) then 1 else 0) with hχ
  have H : IsCurveData (c t).insertion.expansions p (w t) χ q :=
    hθ.self_of_nhds.isCurveData hL hw.self_of_nhds
      (fun i => polarPart_of_mem_monomialTuples (hp i)) hpw hq
  have hχd : ∀ k, differential (χ k) = 0 := fun k => by
    funext j
    ext n
    rw [coeff_differential, hχ, Pi.zero_apply, HahnSeries.coeff_zero]
    by_cases hn : n + 1 = 0
    · rw [hn, Int.cast_zero, zero_mul]
    · rw [HahnSeries.coeff_single_of_ne hn, mul_zero]
  have hex : ∀ᶠ τ in 𝓝 t, ∃ e : Module.Dual ℂ (Fock (PointIndex S m)), IsPreferredFrame (c τ) L e ∧
      (∀ f : Fin g → PointIndex S m → LaurentSeries ℂ,
        e (zeroModes f q) = Matrix.det fun i j => residueSum (f i) (w τ j)) ∧
        ∀ v, chargePart ((h : ℤ) - g) v = 0 → e v = 0 := by
    filter_upwards [hθ, hw] with τ h1 h2
    exact h1.exists_isPreferredFrame hL h2 (hqτ τ)
  obtain ⟨e, he⟩ := hex.choice
  refine ⟨e, he.mono fun τ h => h.1, hasDerivAt_of_zeroModes
    (F := fun τ => (c τ).insertion.expansions) (he.mono fun τ h => h.1.1.1)
    (he.mono fun τ h => h.2.2) (fun k => (H.constant_mem k).2) (.of_forall fun τ k => ?_)
    H.coeff_constant hχd (fun l => ?_) (H.zeroModes_mem_lawSpace hp hχd he.self_of_nhds.1.1.1
      (he.mono fun τ h => h.2.1 p) hM (fun i r v => ?_) hpol (hvar V ℓ hV M hM η C hη hC hpol))⟩
  · let := (c τ).complexStructure.chartedSpace
    have : RiemannSurface S.surface.carrier := (c τ).complexStructure.isRiemannSurface
    let P : CFT.InsertionData S.surface.carrier (PointIndex S m) := (c τ).insertion
    have h0 := indicator_mem_expansions P ((c t).point (q k))
    rwa [show (fun j => (HahnSeries.single (0 : ℤ) (if P.point j ∈ connectedComponent
      ((c t).point (q k)) then (1 : ℂ) else 0) : LaurentSeries ℂ)) = χ k from
        funext fun j => congrArg _ (if_congr (hmem τ j _) rfl rfl)] at h0
  · obtain ⟨φ, φ', β, β', h1, -, h2, h3, h4⟩ := exists_polarFamily hc (p := p) (t := t) (fun y => by
      obtain ⟨f, hf, hr⟩ := hθ.self_of_nhds.exists_sub_add_mem hL hw.self_of_nhds hpw y
      refine ⟨f, hf, fun k => -residueSum y (w t k), ?_⟩
      rw [Finset.sum_congr rfl fun k _ => neg_smul (residueSum y (w t k)) (p k),
        Finset.sum_neg_distrib, sub_neg_eq_add]
      exact hr) l
    exact ⟨φ, φ', β, β', h1, h2, h3, h4 V ℓ hV⟩
  · refine he.self_of_nhds.1.1.2 (η i r) (C i r) (fun φ hφ => ?_) (hC i r) v
    have hsub : ∀ x ∈ (Set.range (c t).point)ᶜ, x ∈ ({(c t).point i}ᶜ : Set S.surface.carrier) :=
      fun x hx h => hx ⟨i, h.symm⟩
    obtain ⟨f, hf, hfu⟩ := (hη i r).1 φ hφ
    exact ⟨f, hf.mono (Set.image_mono (Set.inter_subset_inter_right _ hsub)),
      fun x hx => hfu x ⟨hx.1, hsub x hx.2⟩⟩

/-- **The connection form of the ghost vacua**: along a smooth path of pointed curves the preferred
frames of a Lagrangian subgroup `L` can be chosen so that for a motion with expansions `ℓ` the
connection form is `-1 / 6` times the sum of the residues of `S_L ℓ`. -/
theorem exists_isConnectionForm (hc : PointedCurve.IsSmoothPath c)
    (hL : S.surface.IsCupLagrangian L) (hV : PointedCurve.IsMotion c t V ℓ)
    (hσ : IsNormalisedConnectionAt (c t) σ L) :
    ∃ e : ℝ → Module.Dual ℂ (Fock (PointIndex S m)),
      (∀ᶠ τ in 𝓝 t, IsPreferredFrame (c τ) L (e τ)) ∧
        IsConnectionForm e t ℓ (-(1 / 6) * ∑ i, (σ i * ℓ i).coeff (-1)) := by
  classical
  obtain ⟨M, hM⟩ := (Finset.univ.image fun i => (-(ℓ i).order).toNat).exists_le
  have hℓ : ∀ i, ∀ k < -(M : ℤ), (ℓ i).coeff k = 0 := fun i k hk => by
    have := hM (-(ℓ i).order).toNat (by simp)
    exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  obtain ⟨η, C, hη, hC, hpol, -, hsum⟩ := exists_secondKind_sum_eq hσ
  rw [neg_mul, ← hsum ℓ M hℓ]
  exact exists_isConnectionForm_of_secondKind hc hL hV hℓ hη hC hpol

/-- A preferred frame is not zero. -/
theorem IsPreferredFrame.exists_apply_ne_zero {c : PointedCurve S m}
    {e : Module.Dual ℂ (Fock (PointIndex S m))} (he : IsPreferredFrame c L e) : ∃ v, e v ≠ 0 := by
  classical
  obtain ⟨-, g, h, ω, w, q, hω, hw, -, hdet⟩ := he
  obtain ⟨p, -, hpw⟩ := hω.exists_dual_tuples hw
  refine ⟨_, (hdet p).trans_ne ?_⟩
  rw [show (fun i j => ∑ k, (p i k * w j k).coeff (-1)) = (1 : Matrix (Fin g) (Fin g) ℂ) from
    funext fun i => funext fun j => (hpw i j).trans (Matrix.one_apply (i := i) (j := j)).symm,
    Matrix.det_one]
  exact one_ne_zero

/-- **The connection form does not depend on the choice of the preferred frames.** -/
theorem IsConnectionForm.eq (hc : PointedCurve.IsSmoothPath c) (hL : S.surface.IsCupLagrangian L)
    (hV : PointedCurve.IsMotion c t V ℓ) (hσ : IsNormalisedConnectionAt (c t) σ L)
    {e : ℝ → Module.Dual ℂ (Fock (PointIndex S m))}
    (he : ∀ᶠ τ in 𝓝 t, IsPreferredFrame (c τ) L (e τ)) {θ : ℂ} (hθ : IsConnectionForm e t ℓ θ) :
    θ = -(1 / 6) * ∑ i, (σ i * ℓ i).coeff (-1) := by
  obtain ⟨e', he', hθ'⟩ := exists_isConnectionForm hc hL hV hσ
  obtain ⟨v, hv⟩ := he'.self_of_nhds.exists_apply_ne_zero
  have h1 : ∀ᶠ τ in 𝓝 t, e τ v ^ 2 = e' τ v ^ 2 := by
    filter_upwards [he, he'] with τ h h'
    rcases h.eq_or_eq_neg h' hL with h0 | h0
    · rw [h0]
    · rw [h0, LinearMap.neg_apply, neg_sq]
  have h2 := ((hθ v).fun_pow 2).unique (((hθ' v).fun_pow 2).congr_of_eventuallyEq h1)
  have h3 : (θ - -(1 / 6) * ∑ i, (σ i * ℓ i).coeff (-1)) * (e' t v) ^ 2 = 0 := by
    push_cast at h2
    rcases he.self_of_nhds.eq_or_eq_neg he'.self_of_nhds hL with h0 | h0
    · rw [h0] at h2
      linear_combination h2 / 2
    · rw [h0] at h2
      simp only [LinearMap.neg_apply] at h2
      linear_combination h2 / 2
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (pow_ne_zero 2 hv))

end FurtherNotions.Ghost
