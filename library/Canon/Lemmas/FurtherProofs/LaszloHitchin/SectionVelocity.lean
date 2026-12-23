/-
The derivatives of the sections of moving vacua: existence, and their values in words.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.ConeFrame
import Canon.Lemmas.FurtherProofs.LaszloHitchin.VelocityAt
import Canon.Lemmas.FurtherProofs.LaszloHitchin.WordMap
import Canon.Lemmas.FurtherProofs.LaszloHitchin.WordValues
import Canon.Lemmas.FurtherProofs.LaszloRoute.ComparisonFamilies

/-!
# Sections of moving vacua

In the homogeneous coordinates of a chart of words the section of a vacuum is the function of its
values at the words.  So the derivative of the sections of a moving vacuum has two parts: one from
the motion of the coordinates, one from the motion of the vacuum.  Near every parameter the vacua
have a smooth frame, hence the derivative exists, depends on the section alone up to a multiple of
it, and extends continuously to the whole moduli space.

## Main results

* `LaszloHitchin.IsWordMap.hasLineDerivAt_section`: the derivative in the coordinates of words.
* `LaszloHitchin.exists_isVelocityAt`: the derivatives of the sections of moving vacua.
-/

open FarTopology.ConformalBlocks Filter FurtherTheory.Faithful FlatConnection LaszloRoute Module
open QuantumRep.SUn
open scoped ContDiff Manifold MatrixGroups Topology

noncomputable section

namespace LaszloHitchin

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {T : Type*} [NormedAddCommGroup T]
  [NormedSpace ℝ T] {h : T → SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : ∀ y, IsTeichmullerPoint (h y)} {W W' : Set T} {κ : T → Q.Total → List (RootFactor N) → ℂ}
  {k : ℕ+}

/-- **The derivative of the sections of a moving vacuum** in the homogeneous coordinates of a chart
of words. -/
theorem IsWordMap.hasLineDerivAt_section {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {B : Set E} {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))}
    {m : T → E → irreducibleModuli g N 0} (hC : IsWordMap Q h hh W B L m)
    {O : Set (IrrTotal Q)} {Z : T → IrrTotal Q → ℂ × E} (hZ : IsConeFrame h hh W' O Z)
    (hW : W' ⊆ W)
    (hZm : ∀ y ∈ W', ∀ p ∈ O, (Z y p).1 ≠ 0 ∧ (Z y p).1⁻¹ • (Z y p).2 ∈ B ∧
      m y ((Z y p).1⁻¹ • (Z y p).2) = Q.projIrr p ∧
        (Z y p).1 = κ y p.1 (wordAt L ((Z y p).1⁻¹ • (Z y p).2)))
    {y : T} (hy : y ∈ W') {p : IrrTotal Q} (hp : p ∈ O) {U : Set T}
    {φ : T → Dual ℂ (vacuumModule hN k)} {F : T → IrrTotal Q → ℂ} {e : T}
    {φ' : Dual ℂ (vacuumModule hN k)} (hU : IsOpen U) (hyU : y ∈ U)
    (hF : ∀ z ∈ U, IsSectionOf hN k (h z) (κ z) (φ z) (F z))
    (hφ : ∀ u, ContDiffOn ℝ ∞ (fun z => φ z u) U)
    (hφ' : ∀ u, HasLineDerivAt ℝ (fun z => φ z u) (φ' u) y e) :
    HasLineDerivAt ℝ (fun z => F z p)
      (dHol (fderiv ℝ (fun z => Z z p) y e) (wordFunction hN L k (φ y)) (Z y p) +
        wordFunction hN L k φ' (Z y p)) y e := by
  obtain ⟨h0, -⟩ := hZm y hy p hp
  -- the section in the coordinates
  have h1 : ∀ᶠ z in 𝓝 y, F z p = wordFunction hN L k (φ z) (Z z p) := by
    filter_upwards [hZ.isOpen_left.mem_nhds hy, hU.mem_nhds hyU] with z hz hzU
    obtain ⟨-, h2, h3, h4⟩ := hZm z hz p hp
    obtain ⟨ρ, h5, h6⟩ := hC.exists_glues z (hW hz) _ h2
    rw [hF z hzU ρ.1 _ p h5 (congrArg Subtype.val (h6.trans h3)).symm, ← h4, wordFunction]
  -- the function is smooth in the parameter and the coordinates, and holomorphic in these
  have h2 : DifferentiableAt ℝ (fun q : T × ℂ × E => wordFunction hN L k (φ q.1) q.2)
      (y, Z y p) := by
    have h3 := contDiffAt_apply_wordAt hN hC.differentiable (hU.mem_nhds hyU) hφ
      ((Z y p).1⁻¹ • (Z y p).2)
    have h4 : ContDiffAt ℝ ∞ (fun q : T × ℂ × E => (q.1, q.2.1⁻¹ • q.2.2)) (y, Z y p) := by
      have h5 : ContDiffAt ℝ ∞ (fun q : T × ℂ × E => q.2.1⁻¹) (y, Z y p) :=
        (contDiffAt_fst.comp _ contDiffAt_snd).fun_inv h0
      fun_prop
    have h5 : ContDiffAt ℝ ∞ (fun q : T × ℂ × E => q.2.1 ^ (k : ℕ)) (y, Z y p) := by fun_prop
    exact (h5.mul (h3.comp (y, Z y p) h4)).differentiableAt (by simp)
  have h3 : DifferentiableAt ℂ (wordFunction hN L k (φ y)) (Z y p) := by
    have h4 : DifferentiableAt ℂ (fun q : ℂ × E => q.1⁻¹ • q.2) (Z y p) :=
      (differentiableAt_fst.fun_inv h0).smul differentiableAt_snd
    exact (differentiableAt_fst.pow k).mul (DifferentiableAt.comp (Z y p)
      (g := fun x => φ y (loopOrbitVector hN k (wordAt L x)))
      (differentiableAt_apply_loopOrbitVector hN (fun f hf => hC.differentiable f hf _) _) h4)
  -- the derivative along the line
  have h4 : DifferentiableAt ℝ (fun z => Z z p) y :=
    (ContMDiffAt.comp y (hZ.contMDiffAt hy hp)
      (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt (by simp)
  have h5 : HasDerivAt (fun τ : ℝ => y + τ • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
  have h0y : y = y + (0 : ℝ) • e := by simp
  have h6 : HasDerivAt (fun τ : ℝ => Z (y + τ • e) p) (fderiv ℝ (fun z => Z z p) y e) 0 :=
    h4.hasFDerivAt.comp_hasDerivAt_of_eq 0 h5 h0y
  have h7 := h2.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (h5.prodMk h6)
    (Prod.ext h0y (congrArg (fun y => Z y p) h0y))
  have h8 : fderiv ℝ (fun q : T × ℂ × E => wordFunction hN L k (φ q.1) q.2) (y, Z y p) (e, 0) =
      wordFunction hN L k φ' (Z y p) :=
    (h2.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (h5.prodMk (hasDerivAt_const _ (Z y p)))
      (Prod.ext h0y rfl)).unique (HasDerivAt.const_mul ((Z y p).1 ^ (k : ℕ))
        (hφ' (loopOrbitVector hN k (wordAt L ((Z y p).1⁻¹ • (Z y p).2)))))
  have h9 := (h3.hasFDerivAt.restrictScalars ℝ).unique
    (h2.hasFDerivAt.comp (Z y p) (hasFDerivAt_prodMk_right y (Z y p)))
  have h10 : fderiv ℂ (wordFunction hN L k (φ y)) (Z y p) (fderiv ℝ (fun z => Z z p) y e) = _ :=
    congrArg (fun D : ℂ × E →L[ℝ] ℂ => D (fderiv ℝ (fun z => Z z p) y e)) h9
  rw [dHol_eq_fderiv h3, ← h8, h10, ContinuousLinearMap.comp_apply, ← map_add,
    ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero]
  have h11 : Tendsto (fun τ : ℝ => y + τ • e) (𝓝 0) (𝓝 y) := by
    simpa using h5.continuousAt.tendsto
  exact h7.congr_of_eventuallyEq (h11.eventually h1)

/-- **The sections of moving vacua have derivatives**, which depend on the section at the parameter
alone up to a multiple of it, and extend continuously to the whole moduli space. -/
theorem exists_isVelocityAt [FiniteDimensional ℝ T]
    (hs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (h y) x).1 i j)
    (hκ : IsComparisonFamily Q hN h hh W κ) {y : T} (hy : y ∈ W) {e : T} {v : ℂ → ℂ}
    {ℓ : LaurentSeries ℂ}
    (hv : IsVectorFieldLift (fun τ : ℝ => mirrorMarking (h (y + τ • e))) 0 v)
    (hℓ : ℓ.IsExpansionAtZero fun s => v (Complex.I + s)) {s : IrrTotal Q → ℂ}
    (hsk : s ∈ Q.verlindeFibre k (h y) (hh y)) :
    ∃ s', IsVelocityAt hN h κ e y ℓ k s s' ∧
      HasContinuousExtension (fun p : IrrTotal Q => p.1) s' := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨U', d, F, hyU', hF⟩ := exists_isVacuumFrame Q.two_le_genus hN k (t₀ := y) (.of_forall hh)
    (.of_forall fun t x i j => (hs x i j).contDiffAt)
  choose S hS using fun i => hκ.exists_isSectionOf (φ := F i) hF.isOpen
    (fun t ht => hF.span_eq t ht ▸ Submodule.subset_span ⟨i, rfl⟩) (hF.contDiffOn i)
  obtain ⟨φ₀, ⟨hφ₀, -⟩, hφ₀u⟩ := LaszloVacuum.hasVacua (hκ.isComparison hs hy) k s hsk
  rw [← hF.span_eq y hyU'] at hφ₀
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hφ₀
  have h0y : y = y + (0 : ℝ) • e := by simp
  obtain ⟨a₀, ha₀⟩ := hF.hasDerivAt (fun τ : ℝ => y + τ • e) (by fun_prop) 0 (h0y ▸ hyU') v ℓ hv hℓ
  refine ⟨fun p => ∑ i, c i * fderiv ℝ (fun z => S i z p) y e - a₀ * s p, ?_, ?_⟩
  · rintro U φ G a hU hyU hφ hφs rfl ha p
    have hγ : ContDiff ℝ ∞ fun τ : ℝ => y + τ • e := by fun_prop
    have hγy : Tendsto (fun τ : ℝ => y + τ • e) (𝓝 0) (𝓝 y) := by
      simpa using hγ.continuous.tendsto 0
    have hU₀ : ∀ᶠ τ : ℝ in 𝓝 0, y + τ • e ∈ U ∩ (W ∩ U') := hγy.eventually
      ((hU.inter (hκ.isOpen.inter hF.isOpen)).mem_nhds ⟨hyU, hy, hyU'⟩)
    have hd : ∀ {f : T → ℂ} {V : Set T} {τ : ℝ}, ContDiffOn ℝ ∞ f V → IsOpen V → y + τ • e ∈ V →
        DifferentiableAt ℝ (fun τ : ℝ => f (y + τ • e)) τ := fun {f V τ} hf hV hτ =>
      DifferentiableAt.comp τ (g := f) (f := fun τ : ℝ => y + τ • e)
        ((hf.contDiffAt (hV.mem_nhds hτ)).differentiableAt (by simp))
          (hγ.contDiffAt.differentiableAt (by simp))
    -- the coordinates of the vacuum in the frame
    have hli : LinearIndependent ℂ fun i => F i (y + (0 : ℝ) • e) := by
      rw [← h0y]
      exact hF.linearIndependent y hyU'
    obtain ⟨x, hx⟩ := exists_differentiable_coordinates (t₀ := 0) (φ := fun τ => φ (y + τ • e))
      (F := fun i τ => F i (y + τ • e)) hli
      (hU₀.mono fun τ hτ i u => hd (hF.contDiffOn i u) hF.isOpen hτ.2.2)
      (hU₀.mono fun τ hτ u => hd (hφs u) hU hτ.1)
      (hU₀.mono fun τ hτ => hF.span_eq _ hτ.2.2 ▸ (hφ _ hτ.1).1)
    have hx' := hasDerivAt_coordinates (t := 0) (φ := fun τ => φ (y + τ • e))
      (F := fun i τ => F i (y + τ • e)) (D := vectorFieldOperator hN k ℓ) (b := a) hli
      (hx.mono fun _ => And.left) hx.self_of_nhds.2 ha₀ fun u => by
        rw [← h0y]
        exact ha u
    have hxc : x 0 = c := (hF.linearIndependent y hyU').fintypeLinearCombination_injective <| by
      have h1 := hx.self_of_nhds.1
      rw [← h0y] at h1
      exact h1.symm.trans (hφ₀u _ (hφ y hyU))
    -- the section in the frame
    have hG : ∀ᶠ τ : ℝ in 𝓝 0, G (y + τ • e) p = ∑ i, x τ i * S i (y + τ • e) p := by
      filter_upwards [hU₀, hx] with τ hτ h1
      have h2 := (hφ _ hτ.1).2
      rw [h1.1] at h2
      rw [h2.unique (.sum_smul (fun i => (hS i _ hτ.2).2.1) (x τ)) (hh _)]
      simp
    have hS' : ∀ i, HasLineDerivAt ℝ (fun z => S i z p) (fderiv ℝ (fun z => S i z p) y e) y e :=
      fun i => ((hS i y ⟨hy, hyU'⟩).2.2.differentiableAt p).hasFDerivAt.hasLineDerivAt e
    have h1 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hx' i).mul (hS' i)
    refine (h1.congr_of_eventuallyEq hG).congr_deriv ?_
    have h2 : G y p = ∑ i, x 0 i * S i y p := by simpa only [← h0y] using hG.self_of_nhds
    simp only [h2, hxc, ← h0y, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  · obtain ⟨E, hE, hEs⟩ := hsk.2.2
    choose D hD hDS using fun i => (hS i y ⟨hy, hyU'⟩).2.2.2 e
    refine ⟨fun q => ∑ i, c i * D i q - a₀ * E q, by fun_prop, fun p => ?_⟩
    simp only [hEs, hDS]

end LaszloHitchin

end
