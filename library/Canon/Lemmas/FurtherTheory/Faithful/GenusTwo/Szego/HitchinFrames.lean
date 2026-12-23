/-
Hitchin frames of the moduli space of rank two and genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameTensor
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.PairingLimit
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Separation
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.TensorExtension

/-!
# Hitchin frames from Szegő kernels

Homogeneous coordinates of the moduli space of rank two and genus two whose ratios are the
determinants of the Szegő kernels are, after a linear change, coordinates in which Hitchin's tensor
is polynomial and the twists act by constant matrices.

## Main results

* `FurtherTheory.Faithful.IsProjectiveFamily.isMovingFrame`
* `FurtherTheory.Faithful.IsProjectiveFamily.exists_isHitchinFrame`
-/

open Complex FlatConnection Filter LowDimensionalTopology.TwistedHodge QuantumRep.SUn Topology
open scoped ComplexConjugate Manifold ContDiff Matrix MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {N : ℕ} {Q : QuantumModuli 2 2 0} [Nonempty (IrrTotal Q)] {C : TeichmullerCoordinates 2 N}
  {U : Set (EuclideanSpace ℝ (Fin N))} {F : EuclideanSpace ℝ (Fin N) → Q.Total → Fin 4 → ℂ}

/-- A smooth family of homogeneous coordinates is a moving frame. -/
theorem IsProjectiveFamily.isMovingFrame (hF : IsProjectiveFamily Q C.isTeichmullerPoint_lift U F)
    (hU : IsOpen U) : IsMovingFrame Q C U F := by
  choose P hP using hF.exists_eq
  let Ψ : ∀ χ : Fin 2 × Fin 2 → ZMod 2, Q.BundleLift (QuantumModuli.IsTwist χ) := fun χ =>
    (nonempty_bundleLift_isTwist_genusTwo χ).some
  choose A hA using fun y (hy : y ∈ U) χ => (P y hy).exists_twistMatrix rfl (Ψ χ)
  refine ⟨hU, hF.continuousOn, hF.contMDiffOn, fun y hy i a => ?_,
    fun y hy => hP y hy ▸ (P y hy).ne_zero, fun y hy => hP y hy ▸ (P y hy).mem_verlindeFibre,
    fun y hy p p' a h => (P y hy).proj_eq_of_smul (hA y hy) (by rwa [hP y hy]),
    fun y hy p v a h => (P y hy).dproj_eq_zero_of_smul (hA y hy) (a := a) ?_, fun y hy k s hs => ?_⟩
  · refine (congrArg _ (funext fun p => ?_)).mpr
      (hF.hasContinuousExtension y hy (EuclideanSpace.single i 1) a)
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, Fin 4 → ℂ) ∞ (fun y => F y p.1) y :=
      ContMDiffAt.comp (f := fun y => (y, p)) y (hF.contMDiffOn.contMDiffAt
        (prod_mem_nhds (hU.mem_nhds hy) univ_mem)) (contMDiffAt_id.prodMk contMDiffAt_const)
    have h2 : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single i (1 : ℝ))).const_add y
    have h3 := ((contDiffAt_pi.1 h1.contDiffAt a).differentiableAt (by simp)).hasFDerivAt
    exact (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h3 h2 (by simp)).deriv
  · rw [← hP y hy] at h
    exact h
  · rw [← hP y hy]
    exact (P y hy).exists_isHomogeneous rfl hs

/-- The values of the tensor on the ratios of holomorphic sections extend continuously. -/
theorem IsProjectiveFamily.hasContinuousExtension_ratioPairing
    (hF : IsProjectiveFamily Q C.isTeichmullerPoint_lift U F) {x : Fin 3 → ℂ}
    {β : irreducibleModuli 2 2 0 → EuclideanSpace ℝ (Fin (moduliDim 2 2)) → ℂ}
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ U) {m : Fin 3 → ℂ → ℂ}
    (hx : Szego.IsTriple (markingHom (C.lift y)) x m)
    (hf : ∀ m, IsSolutionAt Q 0 (spinorLocus (C.lift y)) (szegoCoordinates (C.lift y) x) β (F y) m)
    (i : Fin N) {s s' t t' : IrrTotal Q → ℂ}
    (hs : s ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y))
    (hs' : s' ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y))
    (ht : t ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y))
    (ht' : t' ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y)) :
    HasContinuousExtension (fun p : IrrTotal Q => p.1) (ratioPairing Q C y i s s' t t') := by
  let := Q.charted
  have hh := C.isTeichmullerPoint_lift y
  obtain ⟨P, hP⟩ := hF.exists_eq y hy
  have hD : ∀ p, P.toFun p 0 ≠ 0 → Q.proj p ∉ spinorLocus (C.lift y) := fun p hp h =>
    hp (by rw [hP, (hf _).base_eq_zero p rfl h])
  have hne : ∀ (k : Fin 3) γ, moebius (markingHom (C.lift y) γ) (x (k + 2)) ≠ x (k + 1) := fun k =>
    hx.moebius_ne (by fin_cases k <;> decide)
  have hd : ∀ (p : IrrTotal Q) (_ : P.toFun p.1 0 ≠ 0) (j : Fin 4),
      IsHolomorphicFunctionAt (𝓡 (moduliDim 2 2)) (Q.complexStructure (C.lift y) hh)
        (fun m : irreducibleModuli 2 2 0 => szegoCoordinates (C.lift y) x m.1 j) (Q.projIrr p) :=
    fun p hp j => Fin.cases (IsHolomorphicFunctionAt.const 1) (fun k =>
      isHolomorphicFunctionAt_szegoDet Q hh (hx.mem _) (hx.mem _) (hne k) (hD _ hp)) j
  have h0 : ∀ m mu, variationPairing Q C y i m (dComplex (𝓡 (moduliDim 2 2))
      (fun m : irreducibleModuli 2 2 0 => szegoCoordinates (C.lift y) x m.1 0) m) mu = 0 :=
    fun m mu => by
      rw [show (fun m : irreducibleModuli 2 2 0 => szegoCoordinates (C.lift y) x m.1 0) =
        fun _ => 1 from rfl, dComplex_const]
      exact neg_zero
  refine P.hasContinuousExtension_ratioPairing (b := 0) (c := szegoCoordinates (C.lift y) x)
    (fun p hp => ?_) hd (fun j k => ?_) hs hs' ht ht'
  · rw [hP]
    exact (hf _).eq_smul p rfl (hD p hp)
  · refine Fin.cases ⟨0, fun _ _ => continuousAt_const, fun p hp => h0 _ _⟩ (fun j => ?_) j
    refine Fin.cases ⟨0, fun _ _ => continuousAt_const, fun p hp => ?_⟩ (fun k => ?_) k
    · rw [variationPairing_comm (hd p hp _).2 (hd p hp _).2]
      exact h0 _ _
    · obtain ⟨G, hG, hGv⟩ := exists_continuousOn_variationPairing Q C y i (hx.mem (j + 1))
        (hx.mem (j + 2)) (hne j) (hx.mem (k + 1)) (hx.mem (k + 2)) (hne k)
      refine ⟨G ∘ Q.proj, fun p hp => ?_, fun p hp => hGv _ (hD _ hp)⟩
      exact (hG.continuousAt ((isClosed_spinorLocus le_rfl hh).isOpen_compl.mem_nhds
        (hD p hp))).comp Q.isQuotientMap_proj.continuous.continuousAt

/-- **Hitchin frames exist** near every point over which there are homogeneous coordinates with the
ratios of the Szegő kernels. -/
theorem IsProjectiveFamily.exists_isHitchinFrame
    (hF : IsProjectiveFamily Q C.isTeichmullerPoint_lift U F) (hU : IsOpen U)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ U) {x : Fin 3 → ℂ}
    {β : EuclideanSpace ℝ (Fin N) → irreducibleModuli 2 2 0 →
      EuclideanSpace ℝ (Fin (moduliDim 2 2)) → ℂ}
    (hx : ∀ y ∈ U, ∃ m, Szego.IsTriple (markingHom (C.lift y)) x m)
    (hs : ∀ y ∈ U, ∀ m, IsSolutionAt Q 0 (spinorLocus (C.lift y)) (szegoCoordinates (C.lift y) x)
      (β y) (F y) m) : ∃ W, y₀ ∈ W ∧ ∃ Z q, IsHitchinFrame (m := 4) Q C W Z q := by
  obtain ⟨W, Z, hyW, hZ, hA⟩ := (hF.isMovingFrame hU).exists_constant_twistMatrix hy₀
  have hZU : IsMovingFrame Q C (W ∩ U) Z := by
    simpa only [Matrix.one_mulVec] using hZ.mulVec (hZ.isOpen.inter hU) Set.inter_subset_left
      (B := fun _ => 1) (fun _ _ => contDiffOn_const) fun _ _ => isUnit_one
  refine ⟨W ∩ U, ⟨hyW, hy₀⟩, Z, hZU.exists_isHitchinFrame rfl
    (fun χ Ψ => (hA χ Ψ).imp fun A h y hy => h y hy.1) fun y hy i a b c e => ?_⟩
  have hv := hZ.mem_verlindeFibre y hy.1
  exact hF.hasContinuousExtension_ratioPairing hy.2 (hx y hy.2).choose_spec (hs y hy.2) i
    (hv a) (hv b) (hv c) (hv e)

end FurtherTheory.Faithful

end
