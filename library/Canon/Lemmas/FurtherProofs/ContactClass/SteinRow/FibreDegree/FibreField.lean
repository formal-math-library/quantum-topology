/-
The pairing of a map to the circle with a map to the sphere on a fibre of the first.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.SpinorFrame
import Canon.Lemmas.Manifold.AngularFormFrame
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.FibreDegree.ProjectedField
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.FibreDegree.SurfaceField
import Canon.Lemmas.SeibergWitten.AreaPrimitive
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The Euler characteristic of a fibre counts opposite points of the sphere

Let `θ` be a map from a three-manifold with a frame to the circle and `n` a map to the sphere that
is positively transverse to the fibres of `θ`.  The projection along `n` of a fixed vector `p` to a
closed surface in a fibre is a field with zeros where `n` is `p` or `-p`, whose index is the sign of
the pairing of `θ` and `n`.

## Main results

* `FurtherProofs.ContactClass.sum_sign_pairing_eq_eulerCharacteristic`: the signed count.
-/

open scoped Manifold ContDiff Topology Matrix Real
open Set Filter Function Manifold Matrix Module PoleDegree EulerVect HeegaardFloer FloerAnalysis
  FloerAnalysis.SpinClass FloerAnalysis.SpinPairing SeibergWitten ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

/-! ### Vectors of space -/

/-- The cross product of two vectors orthogonal to `η` is a multiple of `η`. -/
theorem dotProduct_mul_cross {η n a b : Fin 3 → ℝ} (ha : η ⬝ᵥ a = 0) (hb : η ⬝ᵥ b = 0)
    (k : Fin 3) : (η ⬝ᵥ n) * (a ⨯₃ b) k = (n ⬝ᵥ (a ⨯₃ b)) * η k := by
  fin_cases k
  · linear_combination (norm := (simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring))
      (n ⨯₃ b) 0 * ha - (n ⨯₃ a) 0 * hb
  · linear_combination (norm := (simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring))
      (n ⨯₃ b) 1 * ha - (n ⨯₃ a) 1 * hb
  · linear_combination (norm := (simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring))
      (n ⨯₃ b) 2 * ha - (n ⨯₃ a) 2 * hb

/-- The determinant with `n` of the images of two vectors under a linear map, up to multiples
of `n`. -/
theorem dotProduct_cross_sum (n a b : Fin 3 → ℝ) (D : Fin 3 → Fin 3 → ℝ) (r : ℝ)
    (s : Fin 3 → ℝ) :
    n ⬝ᵥ ((∑ k, a k • (r • D k + s k • n)) ⨯₃ ∑ k, b k • (r • D k + s k • n)) =
      r ^ 2 * ∑ k, (a ⨯₃ b) k * (n ⬝ᵥ (D (k + 1) ⨯₃ D (k + 2))) := by
  simp [dotProduct, Fin.sum_univ_three, cross_apply]
  ring

/-- The sign of a product from that of a multiple. -/
theorem mul_pos_of_mul_eq {P x t J s : ℝ} (hP : 0 < P) (h : P * x = t * J) (ht : t ≠ 0)
    (hs : 0 < s * J) : 0 < s * (x * t) := by
  refine pos_of_mul_pos_right (b := s * (x * t)) (a := P) ?_ hP.le
  rw [show P * (s * (x * t)) = s * J * (t * t) by linear_combination s * t * h]
  exact mul_pos hs (mul_self_pos.2 ht)

/-- The determinant in the coordinates of space. -/
theorem triple_eq_dotProduct_cross (u v w : ℝ × ℂ) :
    triple u v w = coordVec u ⬝ᵥ (coordVec v ⨯₃ coordVec w) := by
  simp [triple, coordVec, dotProduct, Fin.sum_univ_three, cross_apply]
  ring

/-- A vector of `ℝ³` as a vector of `ℝ × ℂ`. -/
def pairVec : (Fin 3 → ℝ) →L[ℝ] ℝ × ℂ :=
  (ContinuousLinearMap.proj 0).prod (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj 1).prod (ContinuousLinearMap.proj 2)))

/-- The coordinates of the pair of a vector. -/
theorem coordVec_pairVec (v : Fin 3 → ℝ) : coordVec (pairVec v) = v := by
  ext i
  fin_cases i <;> simp [coordVec, pairVec]

/-- The pair of the coordinates of a vector. -/
theorem pairVec_coordVec (v : ℝ × ℂ) : pairVec (coordVec v) = v :=
  Prod.ext (by simp [coordVec, pairVec]) (Complex.ext (by simp [coordVec, pairVec])
    (by simp [coordVec, pairVec]))

/-- The plane orthogonal to a vector is the image of every injective map to it. -/
theorem exists_apply_eq_of_dotProduct_eq_zero {B : ℂ →ₗ[ℝ] ℝ × ℂ} (hB : Injective B)
    {η : Fin 3 → ℝ} (hη : η ≠ 0) (h0 : ∀ h, η ⬝ᵥ coordVec (B h) = 0) {v : ℝ × ℂ}
    (hv : η ⬝ᵥ coordVec v = 0) : ∃ h, B h = v := by
  let f : ℝ × ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun v => η ⬝ᵥ coordVec v
      map_add' := fun v w => by simp [coordVec, dotProduct, Fin.sum_univ_three]; ring
      map_smul' := fun r v => by simp [coordVec_smul] }
  have hf : f ≠ 0 := fun h => hη (by
    have e := fun v => DFunLike.congr_fun h (pairVec v)
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, coordVec_pairVec] at e
    exact dotProduct_self_eq_zero.1 (e η))
  have hk : finrank ℝ (LinearMap.ker f) = 2 := by
    have h := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hf), finrank_top, finrank_self,
      finrank_prod, finrank_self, Complex.finrank_real_complex] at h
    omega
  have hr : LinearMap.range B = LinearMap.ker f :=
    Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨h, rfl⟩; exact h0 h) (by
      rw [hk, LinearMap.finrank_range_of_inj hB, Complex.finrank_real_complex])
  exact hr.ge (show v ∈ LinearMap.ker f from hv)

/-- An injective map to the plane orthogonal to a vector has a determinant against any transverse
vector. -/
theorem dotProduct_cross_ne_zero {B : ℂ →ₗ[ℝ] ℝ × ℂ} (hB : Injective B) {η n : Fin 3 → ℝ}
    (hn : η ⬝ᵥ n ≠ 0) (h0 : ∀ h, η ⬝ᵥ coordVec (B h) = 0) :
    n ⬝ᵥ (coordVec (B 1) ⨯₃ coordVec (B Complex.I)) ≠ 0 := by
  intro h
  have h1 : coordVec (B 1) ⨯₃ coordVec (B Complex.I) = 0 := funext fun k => by
    have h2 := dotProduct_mul_cross (n := n) (h0 1) (h0 Complex.I) k
    rw [h, zero_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left hn
  have hli : LinearIndependent ℝ ![coordVec (B 1), coordVec (B Complex.I)] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have h3 : s • B 1 + t • B Complex.I = 0 := by
      simpa only [map_add, map_smul, pairVec_coordVec, map_zero] using congrArg pairVec hst
    have h4 : s • (1 : ℂ) + t • Complex.I = 0 :=
      hB (by rw [map_add, map_smul, map_smul, h3, map_zero])
    exact ⟨by simpa using congrArg Complex.re h4, by simpa using congrArg Complex.im h4⟩
  exact crossProduct_ne_zero_iff_linearIndependent.2 hli h1

/-! ### Derivatives in a frame -/

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The derivative of a function along a vector given by its coordinates in a frame. -/
theorem mfderiv_eq_sum_coordVec {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : M → V)
    (x : M) (v : TangentSpace (𝓡 3) x) : mfderiv (𝓡 3) 𝓘(ℝ, V) f x v =
      ∑ k, coordVec (frameMap he x v) k • frameDeriv e k f x := by
  conv_lhs => rw [← frameVector_frameCoord he x v, ← frameMap_apply]
  rw [frameVector, map_sum]
  exact Finset.sum_congr rfl fun k _ => map_smul _ _ _

/-- The form of a map to the circle on a vector given by its coordinates in a frame. -/
theorem angularForm_dotProduct_coordVec (θ : M → ℂ) (x : M) (v : TangentSpace (𝓡 3) x) :
    (fun k => angularForm (𝓡 3) θ x fun _ => e k x) ⬝ᵥ coordVec (frameMap he x v) =
      (2 * π)⁻¹ * (conj (θ x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x v)).im := by
  rw [mfderiv_eq_sum_coordVec he θ x v]
  simp only [dotProduct, angularForm_apply_frame, Finset.mul_sum, Complex.im_sum, mul_smul_comm,
    Complex.smul_im, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S] {ι : S → M}

include he in
/-- **The Euler characteristic of a closed surface in a fibre** is the number of its points where
the map to the sphere takes one of two opposite regular values, counted with the signs of the
pairing. -/
theorem sum_sign_pairing_eq_eulerCharacteristic {θ : M → ℂ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    (hpos : ∀ x, 0 < (fun k => angularForm (𝓡 3) θ x fun _ => e k x) ⬝ᵥ n x)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x))
    (hθι : ∀ q (h : ℂ), mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (ι q) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι q h) = 0)
    {p : Fin 3 → ℝ} (hp : p ⬝ᵥ p = 1) (hreg : ∀ q, n (ι q) = p ∨ n (ι q) = -p →
      ∑ k, angularForm (𝓡 3) θ (ι q) (fun _ => e k (ι q)) *
        areaComponent e n (k + 1) (k + 2) (ι q) ≠ 0)
    (hZ : {q | n (ι q) = p ∨ n (ι q) = -p}.Finite) :
    ∑ q ∈ hZ.toFinset, (SignType.sign (∑ k, angularForm (𝓡 3) θ (ι q) (fun _ => e k (ι q)) *
      areaComponent e n (k + 1) (k + 2) (ι q)) : ℤ) = AlgebraicTopology.eulerCharacteristic S := by
  set η : M → Fin 3 → ℝ := fun x k => angularForm (𝓡 3) θ x fun _ => e k x with hη
  have hηs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η :=
    contMDiff_pi_space.2 fun k => contMDiff_angularForm_frame he hθ k
  -- the projection of `p`
  set r : M → ℝ := fun x => -((η x ⬝ᵥ p) / (η x ⬝ᵥ n x)) with hr
  have hrs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ r := fun x =>
    ((contMDiff_dotProduct hηs contMDiff_const x).div₀ (contMDiff_dotProduct hηs hn x)
      (hpos x).ne').neg
  set V : M → Fin 3 → ℝ := fun x => p + r x • n x with hV
  have hVs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ V := contMDiff_const.add (hrs.smul hn)
  have hηV : ∀ x, η x ⬝ᵥ V x = 0 := fun x => by
    have h0 : η x ⬝ᵥ n x ≠ 0 := (hpos x).ne'
    simp only [hV, hr, dotProduct_add, dotProduct_smul, smul_eq_mul]
    field_simp
    ring
  have hVr : ∀ x, n x = p ∨ n x = -p → r x ^ 2 = 1 ∧ V x = 0 := fun x hx => by
    have h0 := (hpos x).ne'
    rcases hx with h | h
    · have : r x = -1 := by
        simp only [hr]
        rw [← h, div_self h0]
      simp [hV, this, h]
    · have : r x = 1 := by
        simp only [hr]
        rw [show p = -n x by rw [h, neg_neg], dotProduct_neg, neg_div, div_self h0, neg_neg]
      simp [hV, this, h]
  have hV0 : ∀ x, V x = 0 → n x = p ∨ n x = -p := fun x hx => by
    have h1 : p = -(r x) • n x := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hx
    have h2 : r x ^ 2 = 1 := by
      have h := hp
      rw [h1, smul_dotProduct, dotProduct_smul, hn1] at h
      simp only [smul_eq_mul] at h
      linarith
    rcases eq_or_eq_neg_of_sq_eq_sq (r x) 1 (by rw [h2, one_pow]) with h | h
    · exact Or.inr (by rw [h1, h, neg_smul, one_smul, neg_neg])
    · exact Or.inl (by rw [h1, h, neg_neg, one_smul])
  set W : M → ℝ × ℂ := fun x => pairVec (V x) with hW
  have hWs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ W := pairVec.contDiff.comp_contMDiff hVs
  -- the field on the surface
  have hort : ∀ q (h : ℂ), η (ι q) ⬝ᵥ coordVec (surfaceVel ι (frameMap he) q h) = 0 := fun q h =>
    (angularForm_dotProduct_coordVec he θ (ι q) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι q h)).trans (by
      rw [hθι]
      show (2 * π)⁻¹ * (conj (θ (ι q)) * (0 : ℂ)).im = 0
      simp)
  have hdV : ∀ x k, frameDeriv e k V x = r x • frameDeriv e k n x + frameDeriv e k r x • n x :=
    fun x k => by
      have h1 := frameDeriv_fun_smul e k ((hrs x).mdifferentiableAt (by simp))
        ((hn x).mdifferentiableAt (by simp))
      have h2 := frameDeriv_fun_add e k (f := fun _ : M => p) (g := fun y => r y • n y)
        (x := x) mdifferentiableAt_const (((hrs x).smul (hn x)).mdifferentiableAt (by simp))
      rw [frameDeriv_fun_const, zero_add, h1] at h2
      exact h2
  have hdW : ∀ q (h : ℂ), mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) W (ι q) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι q h) =
      pairVec (∑ k, coordVec (surfaceVel ι (frameMap he) q h) k •
        (r (ι q) • frameDeriv e k n (ι q) + frameDeriv e k r (ι q) • n (ι q))) := fun q h => by
    have h1 : ∀ k, frameDeriv e k W (ι q) = pairVec (frameDeriv e k V (ι q)) := fun k =>
      frameDeriv_clm_apply e k pairVec ((hVs _).mdifferentiableAt (by simp))
    rw [mfderiv_eq_sum_coordVec he]
    simp only [h1, hdV, ← map_smul, ← map_sum]
    rfl
  let B : S → ℂ →ₗ[ℝ] ℝ × ℂ := fun q =>
    { toFun := surfaceVel ι (frameMap he) q
      map_add' := surfaceVel_add q
      map_smul' := surfaceVel_smul q }
  have hB : ∀ q, Injective (B q) := surfaceVel_injective hdι (injective_frameMap he)
  have hex : ∀ q, ∃ y : ℂ, surfaceVel ι (frameMap he) q y = W (ι q) := fun q => by
    refine exists_apply_eq_of_dotProduct_eq_zero (B := B q) (hB q) (η := η (ι q)) (fun h => ?_)
      (hort q) ?_
    · have := hpos (ι q)
      rw [show (fun k => angularForm (𝓡 3) θ (ι q) fun _ => e k (ι q)) = 0 from h,
        zero_dotProduct] at this
      exact this.false
    · rw [coordVec_pairVec, hηV]
  choose Y hY using hex
  rw [← sum_index_eq_eulerCharacteristic (Z := hZ.toFinset) (Y := Y)]
  · exact fun φ hφ => continuousOn_component_of_surfaceVel hι hdι (continuous_frameMap he)
      (injective_frameMap he) continuousOn_id (hWs.continuous.comp hι.continuous).continuousOn
      (fun q _ => hY q) hφ fun q hq => hq.1
  · refine fun q hq h => hq (hZ.mem_toFinset.2 (hV0 _ ?_))
    rw [← coordVec_pairVec (V (ι q)), show pairVec (V (ι q)) = W (ι q) from rfl, ← hY q, h,
      show surfaceVel ι (frameMap he) q 0 = 0 from map_zero (B q)]
    simp [coordVec]
  · intro q hq
    obtain ⟨hr2, hVq⟩ := hVr _ (hZ.mem_toFinset.1 hq)
    have hJ := hreg q (hZ.mem_toFinset.1 hq)
    set J := ∑ k, angularForm (𝓡 3) θ (ι q) (fun _ => e k (ι q)) *
      areaComponent e n (k + 1) (k + 2) (ι q)
    set a := coordVec (surfaceVel ι (frameMap he) q 1)
    set b := coordVec (surfaceVel ι (frameMap he) q Complex.I)
    have h1 : (η (ι q) ⬝ᵥ n (ι q)) * ∑ k, (a ⨯₃ b) k * (n (ι q) ⬝ᵥ
        (frameDeriv e (k + 1) n (ι q) ⨯₃ frameDeriv e (k + 2) n (ι q))) =
          (n (ι q) ⬝ᵥ (a ⨯₃ b)) * J := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, dotProduct_mul_cross (hort q 1) (hort q Complex.I), mul_assoc]
      rfl
    have h2 : n (ι q) ⬝ᵥ (a ⨯₃ b) ≠ 0 :=
      dotProduct_cross_ne_zero (B := B q) (hB q) (hpos (ι q)).ne' (hort q)
    have hσ : ((SignType.sign J : ℤ) = 1 ∨ (SignType.sign J : ℤ) = -1) := by
      rcases hJ.lt_or_gt with h | h <;> simp [h]
    refine eventually_winds_component hι hdι (continuous_frameMap he) (injective_frameMap he) hWs
      (by rw [show W (ι q) = pairVec (V (ι q)) from rfl, hVq, map_zero]) hY hσ (hdW q)
      (N := pairVec (n (ι q))) ?_
    rw [triple_eq_dotProduct_cross, triple_eq_dotProduct_cross, coordVec_pairVec, coordVec_pairVec,
      coordVec_pairVec, dotProduct_cross_sum, hr2, one_mul]
    exact mul_pos_of_mul_eq (hpos (ι q)) h1 h2 (by rcases hJ.lt_or_gt with h | h <;> simp [h])

end FurtherProofs.ContactClass
