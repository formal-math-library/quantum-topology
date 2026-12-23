/-
Vectors of polar parts in frames.
-/
import Canon.Lemmas.GromovWitten.BranchMap.FormContinuity
import Canon.Lemmas.GromovWitten.Hurwitz.Bridge.Solution
import Canon.Lemmas.GromovWitten.LocalDegree.FibreDerivative
import Canon.Lemmas.GromovWitten.LocalDegree.Submersion

/-!
# Vectors of polar parts in frames

Over a model family of curves the vectors of the polar bundle have coordinates, and the coefficients
of their principal parts are functions of these.  In the coefficients the pairing with the regular
differentials is linear.  On its kernel the branch map is holomorphic near the simple covers with
different critical values, with an injective derivative.

## Main definitions

* `GromovWitten.frameVector`: the vector with given coordinates; `GromovWitten.sortByMarks`.
* `GromovWitten.framePairing`: the pairing in terms of the coefficients.

## Main results

* `GromovWitten.framePairing_eq_zero_iff`: the kernel of the pairing.
* `GromovWitten.exists_isSimpleCover_of_branchMap`: simple covers from values of the branch map.
* `GromovWitten.exists_hasFDerivWithinAt_branchMap`: the derivative of the branch map.
-/

open Set Filter Topology Function
open StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {μ k : Fin n → ℕ} {C : StableNodalCurve g n}

section Pairing

variable {w : Fin n → C.carrier → ℂ}

/-- The pairing of principal parts with the regular differentials. -/
theorem polarPairing_principalParts (hm : ∀ i, RiemannSurface.MeromorphicAt (w i) (C.mark i))
    (p : ∀ i, Fin (μ i) → ℂ) (θ : RiemannSurface.regularOneForms C.node) :
    polarPairing C (principalParts p w) θ = polarMap μ hm p θ := by
  rw [funext (principalParts_eq_polarPart p w), polarPairing_eq_polarMap
    (Q := fun i => ∑ j : Fin (μ i), Polynomial.C (p i j) * Polynomial.X ^ (j.1 + 1))
    (fun i => natDegree_sum_le (p i)) (fun _ => 1) hm]
  refine congrArg (fun p => polarMap μ hm p θ) (funext fun i => funext fun j => ?_)
  simp [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Fin.val_inj]

/-- The pairing vanishes exactly when there is a function with the principal parts. -/
theorem polarMap_eq_zero_iff (hz : ∀ i, ∀ᶠ y in 𝓝 (C.mark i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (w i) y)
    (hm : ∀ i, RiemannSurface.MeromorphicAt (w i) (C.mark i)) (p : ∀ i, Fin (μ i) → ℂ) :
    polarMap μ hm p = 0 ↔ ∃ f, IsPolarFunction C (principalParts p w) f := by
  rw [exists_isPolarFunction_iff (meromorphicAt_principalParts hz p), LinearMap.ext_iff,
    Subtype.forall]
  exact forall₂_congr fun θ hθ => by rw [← polarPairing_principalParts hm p ⟨θ, hθ⟩]; rfl

end Pairing

/-- The coordinates of the polar bundle, sorted by the marks. -/
def sortByMarks {v : ℕ} (e : Fin v ≃ Σ i : Fin n, Unit ⊕ Fin (μ i - 1)) :
    (Fin v → ℂ) ≃L[ℂ] ∀ i, ℂ × (Fin (μ i - 1) → ℂ) :=
  (LinearEquiv.funCongrLeft ℂ ℂ e.symm ≪≫ₗ LinearEquiv.piCurry ℂ (fun _ _ => ℂ) ≪≫ₗ
    LinearEquiv.piCongrRight fun _ => LinearEquiv.sumArrowLequivProdArrow Unit _ ℂ ℂ ≪≫ₗ
      (LinearEquiv.funUnique Unit ℂ ℂ).prodCongr (.refl ℂ _)).toContinuousLinearEquiv

variable {N r : ℕ} {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} {F : CoverDiscs C}
  {hN : ∃ f P r, F.Normalises f P r} {a : Fin F.paramDim → ℂ}

variable (F hN a) in
/-- The vector of the polar bundle with given coordinates. -/
def frameVector (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) :
    (polarBundle g μ k).fibre (F.curveFamily hN a) :=
  fun i => ((markFrame F hN i a).symm (x i).1, (x i).2)

/-- The polar parts of the vector in terms of the coefficients. -/
theorem polarParts_frameVector (hμ : ∀ i, 0 < μ i) (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) :
    polarParts (frameVector (k := k) F hN a x) (z (F.curveFamily hN a)) =
      principalParts (polarCoordinates x) (frameCoordinate F hN z a) :=
  (polarParts_frame F hN z a x).trans (funext fun i =>
    congrFun (polarParts_eq_principalParts hμ x (frameCoordinate F hN z a)) i)

variable (hz : IsMarkCoordinates (N + 1) z)

include hz

/-- The coordinates in the frames are meromorphic at the marks. -/
theorem IsMarkCoordinates.meromorphicAt_frameCoordinate (i : Fin n) :
    RiemannSurface.MeromorphicAt (frameCoordinate F hN z a i) ((F.curveFamily hN a).mark i) :=
  (analyticAt_chart (mem_chart_source ℂ _) (hz.mdifferentiableAt_frameCoordinate a i)).meromorphicAt

variable (F hN a μ) in
/-- The pairing of principal parts with the regular differentials, in frames. -/
def framePairing : (∀ i, Fin (μ i) → ℂ) →L[ℂ] Fin g → ℂ :=
  LinearMap.toContinuousLinearMap (((hodgeBundle g n).dual.frame F hN a).toLinearMap ∘ₗ
    polarMap μ hz.meromorphicAt_frameCoordinate)

/-- The values of the pairing. -/
theorem framePairing_apply (p : ∀ i, Fin (μ i) → ℂ) (l : Fin g) :
    framePairing μ F hN a hz p l = ∑ i, ∑ j : Fin (μ i), p i j * residueAt (fun e v =>
      (frameCoordinate F hN z a i (e.1.symm v) ^ (j.1 + 1))⁻¹ *
        ((hodgeFrame F hN a).symm (Pi.basisFun ℂ (Fin g) l) :
          atlas ℂ (F.curveFamily hN a).carrier → ℂ → ℂ) e v) ((F.curveFamily hN a).mark i) :=
  polarMap_apply hz.meromorphicAt_frameCoordinate p _

/-- The pairing is continuous. -/
theorem continuousOn_framePairing (hμN : ∀ i, μ i ≤ N) :
    ContinuousOn (fun a => framePairing μ F hN a hz) (frameDomain F hN) := by
  refine continuousOn_clm_apply.2 fun p => continuousOn_pi.2 fun l => ?_
  simp only [framePairing_apply]
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    continuousOn_const.mul (hz.continuousOn_residueAt i _ (by have := hμN i; omega))

/-- The pairing is continuous near the centre of a chart. -/
theorem CurveChart.eventually_continuousAt_framePairing {d : ℕ}
    {c : OrbifoldChart d (StableNodalCurve.Moduli g n)} (K : CurveChart c) (hμN : ∀ i, μ i ≤ N) :
    ∀ᶠ t in 𝓝 0, ContinuousAt (fun t => framePairing μ K.discs K.normalises (K.param t) hz) t := by
  have h1 : ContinuousAt K.param 0 :=
    K.continuousOn_param.continuousAt (c.isOpen_source.mem_nhds c.zero_mem)
  have h2 : ∀ᶠ t in 𝓝 0, K.param t ∈ frameDomain K.discs K.normalises :=
    h1.eventually (isOpen_frameDomain.mem_nhds (K.param_zero.symm ▸ zero_mem_frameDomain))
  filter_upwards [h2, c.isOpen_source.mem_nhds c.zero_mem] with t h3 h4
  exact ((continuousOn_framePairing hz hμN).continuousAt (isOpen_frameDomain.mem_nhds h3)).comp
    (K.continuousOn_param.continuousAt (c.isOpen_source.mem_nhds h4))

/-- **The kernel**: the principal parts of functions. -/
theorem framePairing_eq_zero_iff (p : ∀ i, Fin (μ i) → ℂ) : framePairing μ F hN a hz p = 0 ↔
    ∃ f, IsPolarFunction (F.curveFamily hN a) (principalParts p (frameCoordinate F hN z a)) f :=
  ((hodgeBundle g n).dual.frame F hN a).map_eq_zero_iff.trans (polarMap_eq_zero_iff
    (hz.mdifferentiableAt_frameCoordinate a) hz.meromorphicAt_frameCoordinate p)

/-- On a smooth curve the pairing is surjective, if the poles are many. -/
theorem surjective_framePairing (hC : (F.curveFamily hN a).nodes = 0) (hμg : 2 * g < 2 + ∑ i, μ i) :
    Surjective (framePairing μ F hN a hz) :=
  ((hodgeBundle g n).dual.frame F hN a).surjective.comp (surjective_polarMap hC hμg
    (order_coordinate (hz.mdifferentiableAt_frameCoordinate a) (hz.frameCoordinate_mark a)
      (hz.curveDeriv_frameCoordinate_ne_zero a)) hz.meromorphicAt_frameCoordinate)

variable (hμ : ∀ i, 0 < μ i) (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ))

include hμ

/-- The pairing of a vector of polar parts with the regular differentials. -/
theorem frame_polarForm : (hodgeBundle g n).dual.frame F hN a
    (polarForm hz _ (frameVector (k := k) F hN a x)) =
      framePairing μ F hN a hz (polarCoordinates x) := by
  refine congrArg ((hodgeBundle g n).dual.frame F hN a)
    (LinearMap.ext fun θ : RiemannSurface.regularOneForms _ => ?_)
  have h : polarPairing (F.curveFamily hN a) (polarParts (frameVector (k := k) F hN a x) (z _)) θ =
      polarMap μ hz.meromorphicAt_frameCoordinate (polarCoordinates x) θ := by
    rw [polarParts_frameVector hμ]
    exact polarPairing_principalParts hz.meromorphicAt_frameCoordinate _ θ
  exact h

variable {x} {f : (F.curveFamily hN a).carrier → ℂ} (hμN : ∀ i, μ i ≤ N)

include hμN

/-- The branch map at the vector of a simple cover. -/
theorem branchMap_frameVector (hC : (F.curveFamily hN a).nodes = 0) (hx : ∀ i, (x i).1 ≠ 0)
    (hf : IsPolarFunction (F.curveFamily hN a)
      (principalParts (polarCoordinates x) (frameCoordinate F hN z a)) f)
    {c : Fin r → (F.curveFamily hN a).carrier}
    (hs : IsSimpleCover (F.curveFamily hN a).mark μ f c) :
    branchMap z (r - 1) (.mk (frameVector (k := k) F hN a x)) =
      centredPowerSums fun j => f (c j) := by
  rw [← polarParts_frameVector (k := k) hμ] at hf
  funext l
  rw [branchMap_mk hz hμN hμ, hf.branchPowerSum_eq, centredPowerSums_eq]
  exact congrArg (centredPowerSum _) (hs.branchDivisor_eq hC fun i =>
    (LinearEquiv.map_ne_zero_iff (markFrame F hN i a).symm).2 (hx i))

/-- **Simple covers from the branch map**: where it takes the value given by different numbers there
is a simple cover with these critical values. -/
theorem exists_isSimpleCover_of_branchMap (hr : r + 2 = 2 * g + n + ∑ i, μ i) {β : Fin r → ℂ}
    (hβ : Injective β) (h0 : framePairing μ F hN a hz (polarCoordinates x) = 0)
    (h1 : branchMap z (r - 1) (.mk (frameVector (k := k) F hN a x)) = centredPowerSums β) :
    (F.curveFamily hN a).nodes = 0 ∧ (∀ i, (x i).1 ≠ 0) ∧ ∃ f, ∃ c : Fin r → _,
      IsPolarFunction (F.curveFamily hN a)
        (principalParts (polarCoordinates x) (frameCoordinate F hN z a)) f ∧
      IsSimpleCover (F.curveFamily hN a).mark μ f c ∧ ∀ j, f (c j) = β j := by
  rw [← frame_polarForm (k := k) hz hμ, LinearEquiv.map_eq_zero_iff] at h0
  obtain ⟨f, hf⟩ := (exists_isBranchSolution_iff hz hμN hμ hr _).2
    ⟨h0, h1.trans (funext (centredPowerSums_eq β))⟩
  obtain ⟨hC, hx, c, hc, hcβ⟩ := hf.exists_isSimpleCover hz hμ hβ
  refine ⟨hC, fun i => (LinearEquiv.map_ne_zero_iff (markFrame F hN i a).symm).1 (hx i), f, c, ?_,
    hc, hcβ⟩
  rw [← polarParts_frameVector (k := k) hμ]
  exact hf.isPolarFunction

/-- **The derivative of the branch map** on the vectors of one curve for which there are functions,
in terms of the coefficients of the principal parts. -/
theorem exists_hasFDerivWithinAt_branchMap (hr : r + 2 = 2 * g + n + ∑ i, μ i) {β : Fin r → ℂ}
    (hβ : Injective β) {ι : (∀ i, Fin (μ i) → ℂ) → ∀ i, ℂ × (Fin (μ i - 1) → ℂ)}
    {p : ∀ i, Fin (μ i) → ℂ}
    (hι : ∀ᶠ p in 𝓝 p, polarCoordinates (ι p) = p ∧ ∀ i, (ι p i).1 ≠ 0)
    (h0 : framePairing μ F hN a hz p = 0)
    (h1 : branchMap z (r - 1) (.mk (frameVector (k := k) F hN a (ι p))) = centredPowerSums β) :
    ∃ D : (∀ i, Fin (μ i) → ℂ) →L[ℂ] Fin (r - 1) → ℂ, HasFDerivWithinAt
      (fun p => branchMap z (r - 1) (.mk (frameVector (k := k) F hN a (ι p)))) D
        {p | framePairing μ F hN a hz p = 0} p ∧
      ∀ v, framePairing μ F hN a hz v = 0 → D v = 0 → v = 0 := by
  have hp := hι.self_of_nhds.1
  obtain ⟨hC, -, f, c, hf, hc, hcβ⟩ := exists_isSimpleCover_of_branchMap (k := k) hz hμ hμN hr hβ
    (hp.symm ▸ h0) h1
  rw [hp] at hf
  simp only [framePairing_eq_zero_iff]
  refine hf.exists_hasFDerivWithinAt (hz.mdifferentiableAt_frameCoordinate a)
    (hz.frameCoordinate_mark a) (hz.curveDeriv_frameCoordinate_ne_zero a) hC hc
    (fun i j hij => hβ (by simpa only [hcβ] using hij)) ?_
  filter_upwards [hι] with p' hp' f' c' hf' hc'
  exact branchMap_frameVector hz hμ hμN hC hp'.2 (hp'.1.symm ▸ hf') hc'

end GromovWitten
