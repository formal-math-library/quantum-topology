/-
The operator `∂̄` on the tautological bundle over a Riemann surface that is the sphere.
-/
import Canon.Geometry.Conifold.ResolvedConifold
import Canon.Homfly.FramedAnnulus.SkeinCount.Sign
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.DbarPair
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.SphereCurve
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldSphere

/-!
# The operator `∂̄` on the tautological bundle over the sphere

Let a conformal map identify a compact Riemann surface with the unit sphere, whose points stand for
the lines in `ℂ²`.  For each smooth antilinear form with values in these lines the Cauchy-Riemann
equation has exactly one smooth solution with values in the lines.

## Main results

* `FurtherProofs.OoguriVafa.existsUnique_dbar_line`: existence and uniqueness.
-/

open Set Function Manifold SkeinCount ConifoldTransition
open scoped Manifold ContDiff Topology Matrix ComplexConjugate

noncomputable section

namespace FurtherProofs.OoguriVafa

section Lines

/-- The last coordinate of the vector of a line is not one. -/
theorem lineVector_two_ne (z : ℂ) : lineVector z 2 ≠ 1 := by
  have hp : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  show (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) ≠ 1
  rw [Ne, div_eq_one_iff_eq hp]
  linarith

/-- The coordinate of the other pole is smooth except at the line of `(1, 0)`. -/
theorem contDiffAt_lineCoord_halfTurn {a : Fin 3 → ℝ} (ha : a 2 ≠ 1) :
    ContDiffAt ℝ ∞ (fun a => lineCoord (halfTurn a)) a :=
  (contDiffAt_lineCoord (by simpa [halfTurn_apply] using ha)).comp a halfTurn.contDiff.contDiffAt

/-- The coordinate of the line of `(z, 1)`. -/
theorem lineCoord_halfTurn_lineVector (z : ℂ) : lineCoord (halfTurn (lineVector z)) = z :=
  ((lineVector_eq_iff (lineVector_dotProduct z) (lineVector_two_ne z)).1 rfl).symm

/-- The unit vector of a line is smooth. -/
theorem contDiff_lineVector : ContDiff ℝ ∞ lineVector := by
  have hp (z : ℂ) : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  have h1 : ContDiff ℝ ∞ fun z : ℂ => ‖z‖ ^ 2 := contDiff_norm_sq ℝ
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.mul Complex.reCLM.contDiff).div (contDiff_const.add h1) hp
  · exact (contDiff_const.mul Complex.imCLM.contDiff).div (contDiff_const.add h1) hp
  · exact (h1.sub contDiff_const).div (contDiff_const.add h1) hp

/-- The vectors of a line. -/
theorem eq_smul_of_mulVec_lineProjection {z : ℂ} {w : Fin 2 → ℂ}
    (h : lineProjection (lineVector z) *ᵥ w = w) : w = w 1 • ![z, 1] := by
  have hp : (1 + (‖z‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : 1 + ‖z‖ ^ 2 ≠ 0)
  have h0 := congrFun h 0
  have h1 : w 0 = w 1 * z := by
    simp [lineProjection, Matrix.mulVec, dotProduct, Fin.sum_univ_two, lineVector] at h0
    field_simp at h0
    linear_combination -h0 / 2 + w 1 * Complex.re_add_im z
  ext i
  fin_cases i
  · simpa using h1
  · simp

end Lines

/-- A tangent vector of a surface and its turned copy span the tangent plane. -/
theorem exists_eq_add_turn {e : EuclideanSpace ℝ (Fin 2)} (he : e ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) : ∃ a b : ℝ, v = a • e + b • turn e := by
  have h : e 0 ^ 2 + e 1 ^ 2 ≠ 0 := fun h => he <| by
    ext i
    fin_cases i
    · simpa using (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)] : e 0 ^ 2 = 0))
    · simpa using (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)] : e 1 ^ 2 = 0))
  refine ⟨(v 0 * e 0 + v 1 * e 1) / (e 0 ^ 2 + e 1 ^ 2),
    (v 0 * e 1 - v 1 * e 0) / (e 0 ^ 2 + e 1 ^ 2), ?_⟩
  ext i
  fin_cases i <;> simp [turn] <;> field_simp <;> ring

/-- The exchange of the two coordinates. -/
def exchange : (Fin 2 → ℂ) →L[ℂ] Fin 2 → ℂ :=
  .pi ![.proj 1, .proj 0]

/-- The values of the exchange. -/
theorem exchange_apply (w : Fin 2 → ℂ) : exchange w = ![w 1, w 0] := by
  ext i
  fin_cases i <;> rfl

/-- The exchange is its own inverse. -/
theorem exchange_exchange (w : Fin 2 → ℂ) : exchange (exchange w) = w := by
  ext i
  fin_cases i <;> rfl

/-- The half turn keeps cross products. -/
theorem halfTurn_cross (a b : Fin 3 → ℝ) : halfTurn (a ⨯₃ b) = halfTurn a ⨯₃ halfTurn b := by
  ext i
  fin_cases i <;> simp [halfTurn_apply, cross_apply] <;> ring

/-- The half turn moves the lines by the exchange. -/
theorem lineProjection_halfTurn (a : Fin 3 → ℝ) (w : Fin 2 → ℂ) :
    lineProjection (halfTurn a) *ᵥ exchange w = exchange (lineProjection a *ᵥ w) := by
  ext i
  fin_cases i <;> simp [halfTurn_apply, exchange_apply, lineProjection, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] <;> ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {n : S → Fin 3 → ℝ}

/-- The surface has the coordinate of the plane, except at one point. -/
theorem exists_lineVector [BorderedRiemannSurface S] [CompactSpace S]
    (hn : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hi : Injective n)
    (hr : range n = {a | a ⬝ᵥ a = 1}) (hd : ∀ p, Injective (mvfderiv (𝓡∂ 2) n p)) :
    ∃ φ : ℂ → S, ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ φ ∧ ∀ z, n (φ z) = lineVector z := by
  have h (z : ℂ) : ∃ p, n p = lineVector z := by
    have : lineVector z ∈ range n := hr ▸ lineVector_dotProduct z
    exact this
  choose φ hφ using h
  exact ⟨φ, contMDiff_of_comp_eq_of_injective_mfderiv hn hi hd contDiff_lineVector.contMDiff hφ, hφ⟩

variable {φ : ℂ → S}

/-- The parametrisation is holomorphic and an immersion. -/
theorem mfderiv_turn (hn : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hd : ∀ p, Injective (mvfderiv (𝓡∂ 2) n p))
    (ht : ∀ p v, mvfderiv (𝓡∂ 2) n p (turn v) = n p ⨯₃ mvfderiv (𝓡∂ 2) n p v)
    (hφ : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ φ) (hφn : ∀ z, n (φ z) = lineVector z) (z : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) φ z (1 : ℂ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 ∧
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) φ z Complex.I =
        turn (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) φ z (1 : ℂ) : EuclideanSpace ℝ (Fin 2)) := by
  have h1 (w : ℂ) : mvfderiv (𝓡∂ 2) n (φ z) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) φ z w) =
      fderiv ℝ lineVector z w := by
    have h := mfderiv_comp z ((hn _).mdifferentiableAt (by simp)) ((hφ z).mdifferentiableAt
      (by simp))
    have h' : n ∘ φ = lineVector := funext hφn
    rw [h', mfderiv_eq_fderiv] at h
    rw [h]
    rfl
  have hD : HasFDerivAt lineVector (fderiv ℝ lineVector z) z :=
    (contDiff_lineVector.differentiable (by simp) z).hasFDerivAt
  have hc (w : ℂ) :
      HasDerivAt (fun t : ℝ => lineVector (z + t * w)) (fderiv ℝ lineVector z w) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => z + t * w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const w).const_add z
    exact hD.comp_hasDerivAt_of_eq 0 h2 (by simp)
  obtain ⟨v, hv, hv'⟩ := exists_hasDerivAt_lineVector z
  have e1 : fderiv ℝ lineVector z 1 = v := (hc 1).unique (by simpa using hv)
  have e2 : fderiv ℝ lineVector z Complex.I = lineVector z ⨯₃ v := (hc Complex.I).unique hv'
  refine ⟨fun h0 => ?_, hd (φ z) ?_⟩
  · have h2 := (((contDiffAt_lineCoord_halfTurn (lineVector_two_ne z)).differentiableAt
      (by simp)).hasFDerivAt.comp z hD).fderiv
    rw [show (fun a => lineCoord (halfTurn a)) ∘ lineVector = id from
      funext lineCoord_halfTurn_lineVector, fderiv_id] at h2
    have h3 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h2
    have h4 := h1 1
    rw [h0, map_zero] at h4
    simp [← h4] at h3
  · have h2 := (h1 1).trans e1
    exact (h1 _).trans (e2.trans ((congrArg₂ (fun a b => a ⨯₃ b) (hφn z) h2).symm.trans
      (ht _ _).symm))

/-- The Cauchy-Riemann equation in the coordinate. -/
theorem dbar_line_iff (hn : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hd : ∀ p, Injective (mvfderiv (𝓡∂ 2) n p))
    (ht : ∀ p v, mvfderiv (𝓡∂ 2) n p (turn v) = n p ⨯₃ mvfderiv (𝓡∂ 2) n p v)
    (hφ : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ φ) (hφn : ∀ z, n (φ z) = lineVector z) {m : S → Fin 2 → ℂ}
    (hm : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ m) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hmf : ∀ z, m (φ z) = f z • ![z, 1]) {z : ℂ} {g : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℂ)}
    (hgt : ∀ v, g (turn v) = -(Complex.I • g v))
    (hgn : ∀ v, lineProjection (n (φ z)) *ᵥ g v = g v) :
    (∀ v, mvfderiv (𝓡∂ 2) m (φ z) v + Complex.I • mvfderiv (𝓡∂ 2) m (φ z) (turn v) = g v) ↔
      fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I =
        g (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) φ z (1 : ℂ)) 1 := by
  obtain ⟨he, hI⟩ := mfderiv_turn hn hd ht hφ hφn z
  set e : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) φ z (1 : ℂ) with hedef
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℂ) := mvfderiv (𝓡∂ 2) m (φ z)
  have h1 (w : ℂ) : D (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) φ z w) =
      fderiv ℝ f z w • ![z, 1] + f z • ![w, 0] := by
    have h := mfderiv_comp z ((hm _).mdifferentiableAt (by simp)) ((hφ z).mdifferentiableAt
      (by simp))
    have h2 : HasFDerivAt (fun z : ℂ => (![z, 1] : Fin 2 → ℂ))
        (ContinuousLinearMap.pi ![ContinuousLinearMap.id ℝ ℂ, 0]) z := by
      refine hasFDerivAt_pi.2 fun i => ?_
      fin_cases i
      · exact hasFDerivAt_id z
      · exact hasFDerivAt_const _ _
    have h3 := ((hf.differentiable (by simp) z).hasFDerivAt.smul h2).fderiv
    rw [show m ∘ φ = f • fun z => ![z, 1] from funext hmf, mfderiv_eq_fderiv] at h
    refine (congrArg (fun L : ℂ →L[ℝ] (Fin 2 → ℂ) => L w) (h3.symm.trans h)).symm.trans ?_
    ext i
    fin_cases i <;> simp [add_comm]
  have h2 : D e + Complex.I • D (turn e) =
      (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) • ![z, 1] := by
    rw [← hI, hedef, h1, h1]
    ext i
    fin_cases i
    · simp
      linear_combination f z * Complex.I_sq
    · simp
  have h3 : g e = g e 1 • ![z, 1] := eq_smul_of_mulVec_lineProjection (hφn z ▸ hgn e)
  have htt (v : EuclideanSpace ℝ (Fin 2)) : turn (turn v) = -v := by
    ext i
    fin_cases i <;> simp [turn]
  refine ⟨fun h => ?_, fun h v => ?_⟩
  · have h4 := h2.symm.trans (h e)
    simpa using congrFun h4 1
  · obtain ⟨a, b, rfl⟩ := exists_eq_add_turn he v
    have h4 : D e + Complex.I • D (turn e) = g e := by rw [h2, h, ← h3]
    have h5 : D (turn e) + Complex.I • D (turn (turn e)) = g (turn e) := by
      rw [hgt, ← h4, htt, map_neg, smul_add, smul_smul, Complex.I_mul_I]
      module
    show D (a • e + b • turn e) + Complex.I • D (turn (a • e + b • turn e)) = _
    simp only [map_add, map_smul]
    rw [← h4, ← h5, smul_add, smul_comm Complex.I, smul_comm Complex.I]
    module

/-- The right-hand side of the equation in the coordinate. -/
theorem contDiff_coefficient [IsManifold (𝓡∂ 2) ∞ S] (hφ : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ φ)
    {g : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℂ)}
    (hg : ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, Fin 2 → ℂ) ∞
      fun v : TangentBundle (𝓡∂ 2) S => g v.1 v.2) :
    ContDiff ℝ ∞ fun z => g (φ z) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) φ z (1 : ℂ)) := by
  have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      fun z : ℂ => (⟨z, (1 : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  exact (hg.comp ((hφ.contMDiff_tangentMap (m := ∞) le_rfl).comp h1)).contDiff

/-- **The Cauchy-Riemann equation on the tautological bundle over the sphere** has exactly one
solution for each right-hand side. -/
theorem existsUnique_dbar_line [BorderedRiemannSurface S] [CompactSpace S]
    (hn : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hi : Injective n)
    (hr : range n = {a | a ⬝ᵥ a = 1}) (hd : ∀ p, Injective (mvfderiv (𝓡∂ 2) n p))
    (ht : ∀ p v, mvfderiv (𝓡∂ 2) n p (turn v) = n p ⨯₃ mvfderiv (𝓡∂ 2) n p v)
    {g : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℂ)}
    (hg : ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, Fin 2 → ℂ) ∞
      fun v : TangentBundle (𝓡∂ 2) S => g v.1 v.2)
    (hgt : ∀ p v, g p (turn v) = -(Complex.I • g p v))
    (hgn : ∀ p v, lineProjection (n p) *ᵥ g p v = g p v) :
    ∃! m : S → Fin 2 → ℂ, (ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ m ∧
        ∀ p, lineProjection (n p) *ᵥ m p = m p) ∧
      ∀ p v, mvfderiv (𝓡∂ 2) m p v + Complex.I • mvfderiv (𝓡∂ 2) m p (turn v) = g p v := by
  -- the second coordinate
  let n' (p : S) : Fin 3 → ℝ := halfTurn (n p)
  let g' (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℂ) :=
    (exchange.restrictScalars ℝ).comp (g p)
  have hdn' (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
      mvfderiv (𝓡∂ 2) n' p v = halfTurn (mvfderiv (𝓡∂ 2) n p v) := mvfderiv_halfTurn_comp hn p v
  have hn' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ n' := halfTurn.contMDiff.comp hn
  have hR : Injective halfTurn := involutive_halfTurn.injective
  have hi' : Injective n' := hR.comp hi
  have hr' : range n' = {a | a ⬝ᵥ a = 1} := by
    ext a
    refine ⟨?_, fun ha => ?_⟩
    · rintro ⟨p, rfl⟩
      exact (halfTurn_dotProduct_self _).trans (hr.le ⟨p, rfl⟩)
    · obtain ⟨p, hp⟩ := hr.ge (show halfTurn a ∈ {a | a ⬝ᵥ a = 1} from
        (halfTurn_dotProduct_self a).trans ha)
      exact ⟨p, by rw [← involutive_halfTurn a, ← hp]⟩
  have hd' (p : S) : Injective (mvfderiv (𝓡∂ 2) n' p) := fun v w h =>
    hd p (hR (((hdn' p v).symm.trans h).trans (hdn' p w)))
  have ht' (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
      mvfderiv (𝓡∂ 2) n' p (turn v) = n' p ⨯₃ mvfderiv (𝓡∂ 2) n' p v := by
    rw [hdn', hdn', ht, halfTurn_cross]
  have hgt' (p : S) (v : EuclideanSpace ℝ (Fin 2)) : g' p (turn v) = -(Complex.I • g' p v) := by
    show exchange (g p (turn v)) = -(Complex.I • exchange (g p v))
    rw [hgt, map_neg, map_smul]
  have hgn' (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
      lineProjection (n' p) *ᵥ g' p v = g' p v := by
    show lineProjection (halfTurn (n p)) *ᵥ exchange (g p v) = exchange (g p v)
    rw [lineProjection_halfTurn, hgn]
  have hg' : ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, Fin 2 → ℂ) ∞
      fun v : TangentBundle (𝓡∂ 2) S => g' v.1 v.2 :=
    (exchange.restrictScalars ℝ).contMDiff.comp hg
  obtain ⟨φ, hφ, hφn⟩ := exists_lineVector hn hi hr hd
  obtain ⟨φ', hφ', hφn'⟩ := exists_lineVector hn' hi' hr' hd'
  have hφφ (z : ℂ) (hz : z ≠ 0) : φ' z = φ z⁻¹ := hi <| hR <| by
    rw [hφn, lineVector_inv hz, ← halfTurn_apply, involutive_halfTurn]
    exact hφn' z
  -- each point is in one of the coordinates
  have hcover (p : S) (hp : n p 2 ≠ 1) : φ (lineCoord (halfTurn (n p))) = p := hi <| by
    rw [hφn]
    exact (lineVector_eq_iff (hr.le ⟨p, rfl⟩) hp).2 rfl
  have hcover' (p : S) (hp : n p 2 ≠ -1) : φ' (lineCoord (halfTurn (n' p))) = p := hi' <| by
    rw [hφn']
    exact (lineVector_eq_iff (hr'.le ⟨p, rfl⟩) (by
      simpa [n', halfTurn_apply, neg_eq_iff_eq_neg] using hp)).2 rfl
  let G (z : ℂ) : ℂ := g (φ z) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) φ z (1 : ℂ)) 1
  let G' (z : ℂ) : ℂ := g' (φ' z) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) φ' z (1 : ℂ)) 1
  have hG : ContDiff ℝ ∞ G := contDiff_pi.1 (contDiff_coefficient hφ hg) 1
  have hG' : ContDiff ℝ ∞ G' := contDiff_pi.1 (contDiff_coefficient hφ' hg') 1
  have hGG (z : ℂ) (hz : z ≠ 0) : G' z = -(z⁻¹ * (conj z)⁻¹ ^ 2 * G z⁻¹) := by
    obtain ⟨-, hI⟩ := mfderiv_turn hn hd ht hφ hφn z⁻¹
    let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) φ z⁻¹
    have hI' : L Complex.I = turn (L 1) := hI
    have h1 (w : ℂ) : g (φ z⁻¹) (L w) = conj w • g (φ z⁻¹) (L 1) := by
      have h2 : L w = w.re • L 1 + w.im • turn (L 1) := by
        conv_lhs => rw [← Complex.re_add_im w]
        rw [← hI', ← map_smul, ← map_smul, ← map_add]
        simp
      have h3 : conj w = w.re - w.im * Complex.I := Complex.ext (by simp) (by simp)
      rw [h2, map_add, map_smul, map_smul, hgt, h3]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Complex.real_smul]
      ring
    have h3 : HasFDerivAt (fun w : ℂ => w⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ) z :=
      (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
    have h4 : mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) φ' z (1 : ℂ) = L (-(z ^ 2)⁻¹) := by
      have h5 : φ' =ᶠ[𝓝 z] φ ∘ fun w => w⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw using hφφ w hw
      have h6 := mfderiv_comp z ((hφ z⁻¹).mdifferentiableAt (by simp))
        h3.differentiableAt.mdifferentiableAt
      rw [mfderiv_eq_fderiv, h3.fderiv] at h6
      have h7 := (h5.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓡∂ 2)).trans h6
      refine (congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) h7).trans ?_
      show L ((1 : ℂ) • -(z ^ 2)⁻¹) = _
      rw [one_smul]
    have h5 : g (φ z⁻¹) (L 1) = G z⁻¹ • ![z⁻¹, 1] :=
      eq_smul_of_mulVec_lineProjection (hφn z⁻¹ ▸ hgn _ _)
    have h6 : G' z = g (φ z⁻¹) (L (-(z ^ 2)⁻¹)) 0 := by
      rw [← h4, ← hφφ z hz]
      rfl
    rw [h6, h1, h5]
    simp
    ring
  obtain ⟨⟨f, f'⟩, ⟨⟨hf, hf', hff⟩, hfG, hfG'⟩, hu⟩ := existsUnique_dbar_pair hG hG' hGG
  dsimp only at hf hf' hff hfG hfG'
  -- the solution
  let m (p : S) : Fin 2 → ℂ := if n p 2 = 1 then
    exchange (f' (lineCoord (halfTurn (n' p))) • ![lineCoord (halfTurn (n' p)), 1]) else
      f (lineCoord (halfTurn (n p))) • ![lineCoord (halfTurn (n p)), 1]
  have hm (z : ℂ) : m (φ z) = f z • ![z, 1] := by
    simp [m, hφn, lineVector_two_ne, lineCoord_halfTurn_lineVector]
  have hm' (z : ℂ) : exchange (m (φ' z)) = f' z • ![z, 1] := by
    by_cases hz : n (φ' z) 2 = 1
    · have h1 : lineCoord (halfTurn (n' (φ' z))) = z := by rw [hφn', lineCoord_halfTurn_lineVector]
      rw [show m (φ' z) = exchange (f' z • ![z, 1]) by simp only [m, if_pos hz, h1],
        exchange_exchange]
    · obtain rfl | hz0 := eq_or_ne z 0
      · refine absurd ?_ hz
        rw [← involutive_halfTurn (n (φ' 0)), show halfTurn (n (φ' 0)) = _ from hφn' 0]
        simp [halfTurn_apply, lineVector]
      · rw [hφφ z hz0, hm, hff z hz0, exchange_apply]
        ext i
        fin_cases i <;> simp <;> field_simp
  have hE : Injective exchange := (show Involutive exchange from exchange_exchange).injective
  have hne {p : S} (hp : n p 2 = 1) : n p 2 ≠ -1 := by rw [hp]; norm_num
  have hP (z c : ℂ) : lineProjection (lineVector z) *ᵥ (c • ![z, 1]) = c • ![z, 1] := by
    rw [Matrix.mulVec_smul, mulVec_lineProjection_iff.2 rfl]
  have hmP (p : S) : lineProjection (n p) *ᵥ m p = m p := by
    by_cases hp : n p 2 = 1
    · rw [← hcover' p (hne hp)]
      refine hE ?_
      rw [← lineProjection_halfTurn, hm', show halfTurn (n (φ' _)) = _ from hφn' _, hP]
    · rw [← hcover p hp, hm, hφn, hP]
  have hψ {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ fun z : ℂ => (f z • ![z, 1] : Fin 2 → ℂ) := by
    refine hf.smul (contDiff_pi.2 fun i => ?_)
    fin_cases i
    · exact contDiff_id
    · exact contDiff_const
  have hn2 : Continuous fun p => n p 2 := (continuous_apply 2).comp hn.continuous
  have hms : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ m := fun p => by
    by_cases hp : n p 2 = 1
    · have h1 : n' p 2 ≠ 1 := by
        show -n p 2 ≠ 1
        rw [hp]
        norm_num
      refine ContMDiffAt.congr_of_eventuallyEq (f := fun q => exchange
        (f' (lineCoord (halfTurn (n' q))) • ![lineCoord (halfTurn (n' q)), 1])) ?_ ?_
      · exact (((exchange.restrictScalars ℝ).contDiff.comp (hψ hf')).contDiffAt.comp _
          (contDiffAt_lineCoord_halfTurn h1)).contMDiffAt.comp p (hn' p)
      · filter_upwards [hn2.continuousAt.eventually_ne (hne hp)] with q hq
        rw [← hm', exchange_exchange, hcover' q hq]
    · refine ContMDiffAt.congr_of_eventuallyEq (f := fun q =>
        f (lineCoord (halfTurn (n q))) • ![lineCoord (halfTurn (n q)), 1]) ?_ ?_
      · exact ((hψ hf).contDiffAt.comp _
          (contDiffAt_lineCoord_halfTurn hp)).contMDiffAt.comp p (hn p)
      · filter_upwards [hn2.continuousAt.eventually_ne hp] with q hq
        rw [← hm, hcover q hq]
  have hEd {m : S → Fin 2 → ℂ} (hms : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ m) (p : S)
      (v : EuclideanSpace ℝ (Fin 2)) : mvfderiv (𝓡∂ 2) (fun p => exchange (m p)) p v +
        Complex.I • mvfderiv (𝓡∂ 2) (fun p => exchange (m p)) p (turn v) =
          exchange (mvfderiv (𝓡∂ 2) m p v + Complex.I • mvfderiv (𝓡∂ 2) m p (turn v)) := by
    have h := mfderiv_comp p (exchange.restrictScalars ℝ).differentiableAt.mdifferentiableAt
      ((hms p).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, (exchange.restrictScalars ℝ).fderiv] at h
    rw [map_add, map_smul]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 2 → ℂ =>
      L v + Complex.I • L (turn v)) h
  have hms' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ fun p => exchange (m p) :=
    (exchange.restrictScalars ℝ).contMDiff.comp hms
  refine ⟨m, ⟨⟨hms, hmP⟩, fun p => ?_⟩, ?_⟩
  · by_cases hp : n p 2 = 1
    · rw [← hcover' p (hne hp)]
      intro v
      exact hE ((hEd hms _ v).symm.trans
        ((dbar_line_iff hn' hd' ht' hφ' hφn' hms' hf' hm' (hgt' _) (hgn' _)).2 (hfG' _) v))
    · rw [← hcover p hp]
      exact (dbar_line_iff hn hd ht hφ hφn hms hf hm (hgt _) (hgn _)).2 (hfG _)
  · rintro m₁ ⟨⟨h1, h2⟩, h3⟩
    have h1' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ fun p => exchange (m₁ p) :=
      (exchange.restrictScalars ℝ).contMDiff.comp h1
    have h4 (z : ℂ) : m₁ (φ z) = m₁ (φ z) 1 • ![z, 1] :=
      eq_smul_of_mulVec_lineProjection (hφn z ▸ h2 _)
    have h4' (z : ℂ) : exchange (m₁ (φ' z)) = exchange (m₁ (φ' z)) 1 • ![z, 1] :=
      eq_smul_of_mulVec_lineProjection (hφn' z ▸ (lineProjection_halfTurn _ _).trans
        (congrArg exchange (h2 _)))
    have h5 : ContDiff ℝ ∞ fun z => m₁ (φ z) 1 := contDiff_pi.1 (h1.comp hφ).contDiff 1
    have h5' : ContDiff ℝ ∞ fun z => exchange (m₁ (φ' z)) 1 :=
      contDiff_pi.1 (h1'.comp hφ').contDiff 1
    have h6 := hu (fun z => m₁ (φ z) 1, fun z => exchange (m₁ (φ' z)) 1)
      ⟨⟨h5, h5', fun z hz => ?_⟩, fun z => ?_, fun z => ?_⟩
    · have e1 : (fun z => m₁ (φ z) 1) = f := congrArg Prod.fst h6
      have e2 : (fun z => exchange (m₁ (φ' z)) 1) = f' := congrArg Prod.snd h6
      funext p
      by_cases hp : n p 2 = 1
      · rw [← hcover' p (hne hp)]
        exact hE (by rw [hm', h4', ← e2])
      · rw [← hcover p hp, hm, h4, ← e1]
    · dsimp only
      rw [hφφ z hz, exchange_apply, h4]
      simp [mul_comm]
    · exact (dbar_line_iff hn hd ht hφ hφn h1 h5 h4 (hgt _) (hgn _)).1 (h3 _)
    · refine (dbar_line_iff hn' hd' ht' hφ' hφn' h1' h5' h4' (hgt' _) (hgn' _)).1 fun v => ?_
      exact (hEd h1 _ v).trans (congrArg exchange (h3 _ v))

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
