/-
The first Chern class of a fibration over the circle on its fibre.
-/
import Canon.HeegaardFloer.ContactClass.Cobordism
import Canon.HeegaardFloer.SpinAdmissible
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.Proofs.FibreType
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.FibreDegree.FibreField
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.FibreDegree.SphereCount
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FibreSurface
import Canon.Lemmas.SeibergWitten.DirectionHomotopy
import Canon.Lemmas.SeibergWitten.HalfChernIndependence
import Canon.Lemmas.Surface.EulerType

/-!
# The first Chern class of a fibration on its fibre

A map `π` from a closed three-manifold to the circle without critical points and a field `u`
positively transverse to its fibres have a degree, the value on the fibre of half the first Chern
class of the field of planes tangent to the fibres.  The degree counts the points of a fibre where
`u` has a given regular direction in the frame, and twice as many are the zeros of the projection of
that direction to the fibre.

## Main results

* `FurtherProofs.ContactClass.two_mul_degree_fibration`: twice the degree is the Euler
  characteristic of the fibre.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold HeegaardFloer Matrix MeasureTheory

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **The first Chern class of a fibration on its fibre.**  Twice the degree of a map to the circle
without critical points and a field positively transverse to its fibres is the Euler characteristic
of the fibre. -/
theorem two_mul_degree_fibration {o : Manifold.Orientation (𝓡 3) M}
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {π : M → ℂ} (hπ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ π)
    (hπ1 : ∀ x, ‖π x‖ = 1 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)))
    (hpos : BindingSurgery.IsPositive (𝓡 3) π u) {g : ℕ}
    (hg : _root_.Surface.IsOfType ↥{q | π q = 1} g 0 0) :
    2 * SeibergWitten.IsTuraevClass.degree o he π u = 2 - 2 * g := by
  classical
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hπ2 : ∀ x, ‖π x‖ = 1 := fun x => (hπ1 x).1
  have hu0 : ∀ x, u x ≠ 0 := fun x h => by
    have h1 := hpos x
    rw [h, map_zero] at h1
    have h2 : (starRingEnd ℂ (π x) * (0 : ℂ)).im = 0 := by simp
    exact (h1.trans_eq h2).false
  set n := SeibergWitten.direction he u with hn_def
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have hn1 : ∀ x, n x ⬝ᵥ n x = 1 := fun x => by
    simpa only [dotProduct, ← pow_two] using SeibergWitten.sum_sq_direction he u (hu0 x)
  have hη : ∀ x, 0 < (fun k => angularForm (𝓡 3) π x fun _ => e k x) ⬝ᵥ n x := fun x => by
    have hv : FloerAnalysis.SpinClass.frameMap he x (u x) ≠ 0 := fun h =>
      hu0 x (FloerAnalysis.SpinClass.injective_frameMap he x (by rw [h, map_zero]))
    rw [hn_def, direction_eq_coordVec, PoleDegree.unit, coordVec_smul, dotProduct_smul,
      angularForm_dotProduct_coordVec]
    have := hpos x
    have := PoleDegree.len_pos hv
    have := Real.pi_pos
    exact smul_pos (by positivity) (mul_pos (by positivity) (hpos x))
  -- a direction that is regular on a fibre together with its opposite
  obtain ⟨t, p, hp, hreg⟩ := exists_regular_antipodes he hπ hπ2 hn
  set c := Complex.exp (t * Complex.I)
  have hc : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  set J : M → ℝ := fun x => ∑ k, angularForm (𝓡 3) π x (fun _ => e k x) *
    SeibergWitten.areaComponent e n (k + 1) (k + 2) x
  obtain ⟨hZ, h1⟩ := exists_integral_pairing_eq_sum_sign he hπ hπ2 hn hn1 hc hp
    fun x hx h => hreg x hx (Or.inl h)
  obtain ⟨hZ', h2⟩ := exists_integral_pairing_eq_sum_sign he hπ hπ2 hn hn1 hc
    (p := -p) (by rw [neg_dotProduct_neg, hp]) fun x hx h => hreg x hx (Or.inr h)
  have hdeg : SeibergWitten.IsTuraevClass.degree o he π u = (4 * Real.pi)⁻¹ *
      ∫ x, J x ∂frameVolume e := by
    unfold SeibergWitten.IsTuraevClass.degree
    exact SeibergWitten.integral_wedgeOne_angularForm_halfChernForm o he ho hπ he u hu hu0
  -- the fibre through it as a Riemann surface
  set f : M → ℂ := fun x => π x * c
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f :=
    ((ContinuousLinearMap.mul ℝ ℂ).flip c).contDiff.comp_contMDiff hπ
  have hf1 : ∀ x, ‖f x‖ = 1 := fun x => by rw [norm_mul, hπ2, hc, one_mul]
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  have hfreg : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x ≠ 0 := fun x h => (hπ1 x).2 (by
    have h3 := (hasMFDerivAt_iff_hasFDerivAt.2 ((ContinuousLinearMap.mul ℝ ℂ).flip c).hasFDerivAt
      |>.comp x ((hπ x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    refine ContinuousLinearMap.ext fun v => ?_
    have h4 := DFunLike.congr_fun (h3.symm.trans h) v
    exact (mul_eq_zero.1 h4).resolve_right hc0)
  obtain ⟨S, _, _, _, _, _, ι, hι, hdι, hinj, hrange, hS⟩ := exists_riemannSurface_fibre o hf hf1
    hfreg (isOfType_fibre_of_mul_exp o hf hf1 hfreg hπ hπ2 (fun x => (hπ1 x).2)
      (v := fun _ => t) continuous_const (fun x => rfl) hg)
  have hfι : ∀ q, π (ι q) * c = 1 := fun q => hrange.le (mem_range_self q)
  have hπι : ∀ q (h : ℂ), mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (ι q) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι q h) = 0 :=
    fun q h => by
      have h3 := mfderiv_comp q ((hπ (ι q)).mdifferentiableAt (by simp))
        ((hι q).mdifferentiableAt (by simp))
      rw [show π ∘ ι = fun _ => c⁻¹ from funext fun q => eq_inv_of_mul_eq_one_left (hfι q),
        mfderiv_const] at h3
      exact (DFunLike.congr_fun h3 h).symm
  have hZS : {q | n (ι q) = p ∨ n (ι q) = -p}.Finite :=
    ((hZ.union hZ').preimage hinj.injOn).subset fun q hq =>
      hq.imp (fun h => ⟨hfι q, h⟩) fun h => ⟨hfι q, h⟩
  have h3 := sum_sign_pairing_eq_eulerCharacteristic he hπ hn hn1 hη hι hdι hπι hp
    (fun q h => hreg (ι q) (hfι q) h) hZS
  rw [hS.eulerCharacteristic_eq_of_punctured] at h3
  -- the two counts
  have himg : hZS.toFinset.image ι = hZ.toFinset ∪ hZ'.toFinset := by
    ext x
    simp only [Finset.mem_image, Finset.mem_union, Finite.mem_toFinset, mem_ofPred_eq]
    constructor
    · rintro ⟨q, h, rfl⟩
      exact h.imp (fun h => ⟨hfι q, h⟩) fun h => ⟨hfι q, h⟩
    · intro h
      obtain ⟨q, rfl⟩ := hrange.ge (show f x = 1 from h.elim And.left And.left)
      exact ⟨q, h.imp And.right And.right, rfl⟩
  have hdisj : Disjoint hZ.toFinset hZ'.toFinset := Finset.disjoint_left.2 fun x h h' => by
    have h4 : p = -p := (hZ.mem_toFinset.1 h).2.symm.trans (hZ'.mem_toFinset.1 h').2
    rw [self_eq_neg.1 h4, zero_dotProduct] at hp
    exact zero_ne_one hp
  have h5 : ∑ q ∈ hZS.toFinset, (SignType.sign (J (ι q)) : ℝ) =
      ∑ x ∈ hZ.toFinset, (SignType.sign (J x) : ℝ) +
        ∑ x ∈ hZ'.toFinset, (SignType.sign (J x) : ℝ) := by
    rw [← Finset.sum_union hdisj, ← himg, Finset.sum_image hinj.injOn]
  have h6 : ((∑ q ∈ hZS.toFinset, (SignType.sign (J (ι q)) : ℤ) : ℤ) : ℝ) = 2 - 2 * g := by
    rw [h3]
    simp
  have hpi := Real.pi_pos.ne'
  have h7 := congrArg ((4 * Real.pi)⁻¹ * ·) h1
  have h8 := congrArg ((4 * Real.pi)⁻¹ * ·) h2
  simp only [inv_mul_cancel_left₀ (mul_ne_zero four_ne_zero hpi)] at h7 h8
  rw [two_mul, ← h6]
  push_cast
  exact (congrArg₂ (· + ·) (hdeg.trans h7) (hdeg.trans h8)).trans h5.symm

end FurtherProofs.ContactClass
