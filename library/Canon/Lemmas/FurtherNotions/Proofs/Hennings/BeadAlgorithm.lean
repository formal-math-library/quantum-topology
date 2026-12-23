/-
The Hennings invariant by bottom tangles is the invariant of the bead algorithm.
-/
import Canon.Bridge.Proofs.Hennings.BottomTangleValue
import Canon.Bridge.Proofs.Hennings.ClosurePresentation
import Canon.Bridge.Proofs.Hennings.SurgeryValue
import Canon.Lemmas.Links2.Proofs.Hennings.LinkValue
import Canon.Lemmas.Links3.Proofs.QuantumInvariant.HenningsValue

/-!
# The Hennings invariant by bottom tangles and by the bead algorithm

Let `A` be a finite-dimensional ribbon Hopf algebra over a field, with universal R-matrix `R`,
`R⁻¹ = ∑ j, s j ⊗ t j`, ribbon element `v` and balancing element `G`, and let `λ` be an
ad-invariant left integral with `λ(v) ≠ 0` and `λ(v⁻¹) ≠ 0`.  On a bottom tangle word with framings
the formula `(λ ⊗ ⋯ ⊗ λ)((v^(-f₁) ⊗ ⋯ ⊗ v^(-fₙ)) J_T)`, normalised by the signature, is the value
that the bead algorithm gives to the closure of the word with these framings.  The algorithm puts
the inverse of the R-matrix on the positive crossings and takes a right integral, so here it is the
algorithm for the ribbon structure `(R₂₁⁻¹, v⁻¹)` and `λ ∘ S`.

## Main results

* `FurtherNotions.Hennings.isLinkValue_surgeryValue`: the formula on a word is the value of the
  algorithm on the closure.
* `FurtherNotions.Hennings.exists_isClosureLink_isotopicB`: every framed link of the 3-sphere is the
  closure of a bottom tangle word with framings.
* `FurtherNotions.Hennings.exists_isValue_iff_and_isBottomTangleInvariant_iff`: on a closed connected
  oriented 3-manifold both invariants have one value, the same.
* `FurtherNotions.Hennings.isValue_iff_of_isPresentation`: it is the value of the formula on any
  presentation.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open Metric HopfAlgebra Diagram.Sliced

namespace FurtherNotions.Hennings

open _root_.Hennings

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}
  {lam : A →ₗ[k] k}

/-- An ad-invariant form does not change when the antipode is applied twice. -/
theorem comp_antipode_comp_antipode (had : Hopf.IsAdInvariant k lam) :
    (lam ∘ₗ antipode k) ∘ₗ antipode k = lam := by
  refine LinearMap.ext fun x => ?_
  have h := Canon.IsAdInvariant.mul_comm (χ := lam) (fun x y => had x y) x 1
  simpa using h.symm

/-- The evaluation of the closure of a bottom tangle word with curls is the form applied in every
factor to the universal invariant, the powers of the ribbon element put in. -/
theorem piTensorForm_eq_adInvariantEvaluation (hv : Hopf.IsRibbonElement k R v)
    (had : Canon.IsAdInvariant lam) {w : List (List Diagram.Elementary)} {n : ℕ}
    (hT : IsBottomTangle w n) (f : Fin n → ℤ) :
    Hopf.piTensorForm k (fun _ : Fin n => lam)
        (PiTensorProduct.tprod k (fun i => zpowInverse v (-f i)) *
          Hopf.universalInvariant k R v w n) =
      Canon.adInvariantEvaluation hv.toOther lam had (hT.toDiagram.framedClosure f) := by
  rw [hT.toDiagram.adInvariantEvaluation_framedClosure hv.toOther had f,
    hv.universalInvariant_toDiagram hT]
  generalize Hopf.universalInvariant k R v w n = J
  induction J using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    simp [Hopf.piTensorForm, hv.zpowInverse_eq_ribbonPower, Canon.ribbonPower]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]

variable [FiniteDimensional k A] {ι : Type*} [Fintype ι] {s t : ι → A} {G : Aˣ}

/-- The value of a framed bottom tangle word is the value of the bead algorithm on the closure. -/
theorem isLinkValue_surgeryValue (hv : Hopf.IsRibbonElement k R v)
    (hR : Ring.inverse R = ∑ j, s j ⊗ₜ[k] t j) (hG : (G : A) = Hopf.balancingElement k R v)
    (had : Hopf.IsAdInvariant k lam) (hlam : Hopf.IsLeftIntegralOn k lam)
    (hv0 : lam v ≠ 0) (hu0 : lam (Ring.inverse v) ≠ 0)
    {w : List (List Diagram.Elementary)} {n : ℕ} {f : Fin n → ℤ}
    {K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hdiag : ∀ i, bottomLinkingMatrix w n i i = 0) (hK : IsClosureLink w n K) :
    IsLinkValue (lam ∘ₗ antipode k) G t s (Ring.inverse v) ⟨K.toLink, f⟩
      (surgeryValue k R v lam w f) := by
  obtain ⟨⟨Lk, fr⟩, F, e, hKL, hl, hf, hF, hmat⟩ := hK.exists_framedClosure f
  obtain rfl : Lk = Knot.Link.ofPeriodOne F.toLink e := hl
  obtain rfl : fr = fun i => F.framingNumber (e i) := funext hf
  have hfr : (fun i => K.framing i + f i) = f := funext fun i => by
    rw [hK.2.1 i, hdiag i, zero_add]
  rw [hfr] at hKL
  have hflip : ∑ j, t j ⊗ₜ[k] s j = TensorProduct.comm k A A (Ring.inverse R) := by
    rw [hR, map_sum]
    simp only [TensorProduct.comm_tmul]
  have e₁ : (lam ∘ₗ antipode k) v = lam v := congrArg lam hv.antipode_eq
  have e₂ : (lam ∘ₗ antipode k) (Ring.inverse v) = lam (Ring.inverse v) :=
    congrArg lam hv.mirror.antipode_eq
  refine (Published2.Links.Hennings.isLinkValue_iff hv hflip hG
    (L := { toLink := K.toLink, framing := f }) hKL _ _).2 ⟨?_, ?_⟩
  · rw [e₁, e₂]
    exact mul_ne_zero hv0 hu0
  have hlk := hmat.symm.trans (Knot.Link.linkingMatrix_toSphere_ofPeriodOne F e).symm
  have hp : ((bottomLinkingMatrix w n + Matrix.diagonal f).map (Int.cast : ℤ → ℝ)).posInertia =
      ((K.toLink.linkingMatrix f).map (Int.cast : ℤ → ℝ)).posInertia := by
    rw [hlk]
    exact hKL.posInertia_linkingMatrix_eq
  have hn : ((bottomLinkingMatrix w n + Matrix.diagonal f).map (Int.cast : ℤ → ℝ)).negInertia =
      ((K.toLink.linkingMatrix f).map (Int.cast : ℤ → ℝ)).negInertia := by
    rw [hlk]
    exact hKL.negInertia_linkingMatrix_eq
  have had' : Canon.IsAdInvariant lam := fun x y => had x y
  rw [comp_antipode_comp_antipode had, e₁, e₂]
  refine ⟨⟨hlam, had'.mul_comm⟩, hK.1.toDiagram.framedClosure f, hF, ?_⟩
  rw [← piTensorForm_eq_adInvariantEvaluation hv had' hK.1 f, surgeryValue, hp, hn]
  simp only [Ring.inverse_eq_inv']
  field_simp

/-- Every framed link of the 3-sphere is isotopic to the closure of a bottom tangle word of framing
zero with framings put in. -/
theorem exists_isClosureLink_isotopicB {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃ (n : ℕ) (w : List (List Diagram.Elementary)) (f : Fin n → ℤ)
      (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      (∀ i, bottomLinkingMatrix w n i i = 0) ∧ IsClosureLink w n K ∧
        L.IsotopicB { toLink := K.toLink, framing := f } := by
  obtain ⟨F, e₀, hF⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne L
  obtain ⟨n, D, e, L₀, -, hz, hD₀, hD⟩ := F.exists_bottomTangle_framings
  obtain ⟨w, hw, rfl⟩ := D.exists_toDiagram_eq
  obtain ⟨K, hK⟩ := hw.exists_isClosureLink
  have hdiag : ∀ i, bottomLinkingMatrix w n i i = 0 := fun i => by
    obtain ⟨-, F₀, σ, -, -, -, hF₀, hlk⟩ := hK.exists_framedClosure (0 : Fin n → ℤ)
    obtain ⟨τ, hτ⟩ := (hD₀.isIsotopicUnoriented_of_sliced hF₀).exists_framingNumber_eq
    have h := congrFun₂ hlk i i
    rw [Matrix.add_apply, Matrix.diagonal_apply_eq, Pi.zero_apply, add_zero,
      Matrix.submatrix_apply, ← framingNumber_eq_linkingMatrix] at h
    obtain ⟨j, hj⟩ := τ.surjective (σ i)
    rw [← h, ← hj, hτ]
    exact hz j
  obtain ⟨⟨Lk, fr⟩, F', σ, hKL, hl, hf, hF', -⟩ :=
    hK.exists_framedClosure fun i => F.framingNumber (e i)
  obtain rfl : Lk = Knot.Link.ofPeriodOne F'.toLink σ := hl
  obtain rfl : fr = fun i => F'.framingNumber (σ i) := funext hf
  have hfr : (fun i => K.framing i + F.framingNumber (e i)) = fun i => F.framingNumber (e i) :=
    funext fun i => by rw [hK.2.1 i, hdiag i, zero_add]
  rw [hfr] at hKL
  exact ⟨n, w, fun i => F.framingNumber (e i), K, hdiag, hK, (hF.trans
    ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere e₀ σ).1
      (hD.isIsotopicUnoriented_of_sliced hF'))).trans hKL.symm⟩

/-- On a closed connected oriented 3-manifold the invariant of the bead algorithm and the one by
bottom tangles have exactly one value, the same. -/
theorem exists_isValue_iff_and_isBottomTangleInvariant_iff (hv : Hopf.IsRibbonElement k R v)
    (hR : Ring.inverse R = ∑ j, s j ⊗ₜ[k] t j) (hG : (G : A) = Hopf.balancingElement k R v)
    (had : Hopf.IsAdInvariant k lam) (hlam : Hopf.IsLeftIntegralOn k lam)
    (hv0 : lam v ≠ 0) (hu0 : lam (Ring.inverse v) ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M) :
    ∃ z : k, (∀ x, IsValue (lam ∘ₗ antipode k) G t s (Ring.inverse v) M o x ↔ x = z) ∧
      ∀ x, IsBottomTangleInvariant k R v lam M o x ↔ x = z := by
  have := Module.finite_of_finrank_eq_succ hE
  -- the formula of a bottom tangle is a value of the algorithm
  have hval : ∀ x, IsBottomTangleInvariant k R v lam M o x →
      IsValue (lam ∘ₗ antipode k) G t s (Ring.inverse v) M o x := by
    rintro _ ⟨-, n, w, f, ⟨hdiag, K, hK, hs⟩, rfl⟩
    exact ⟨n, _, hs, isLinkValue_surgeryValue hv hR hG had hlam hv0 hu0 hdiag hK⟩
  -- the algorithm has one value
  have huniq : ∀ x y, IsValue (lam ∘ₗ antipode k) G t s (Ring.inverse v) M o x →
      IsValue (lam ∘ₗ antipode k) G t s (Ring.inverse v) M o y → x = y := by
    obtain ⟨T, hT⟩ := o.exists_otherCopy hE
    have hflip : ∑ j, t j ⊗ₜ[k] s j = TensorProduct.comm k A A (Ring.inverse R) := by
      rw [hR, map_sum]
      simp only [TensorProduct.comm_tmul]
    have key : ∀ x, IsValue (lam ∘ₗ antipode k) G t s (Ring.inverse v) M o x →
        Canon.IsHenningsValue hv.toOther ((lam ∘ₗ antipode k) ∘ₗ antipode k) T.orientation x := by
      rintro x ⟨n, L, hL, hx⟩
      exact (Published3.Links.HenningsValue.isHenningsValue_iff_isValue hv.toOther hflip
        (hG.trans (Hopf.balancingElement_eq_balancedElement hv)) _ T x).2
        ⟨n, L, hL.of_diffeomorphic hT, hx⟩
    exact fun x y hx hy => (key x hx).unique (key y hy)
  -- a surgery link is the closure of a bottom tangle
  obtain ⟨m, L, hL⟩ := o.exists_isSurgery hE
  obtain ⟨n, w, f, K, hdiag, hK, hLK⟩ := exists_isClosureLink_isotopicB L
  have hz : IsBottomTangleInvariant k R v lam M o (surgeryValue k R v lam w f) :=
    ⟨⟨hv, had, hlam, hv0.isUnit, hu0.isUnit⟩, n, w, f, ⟨hdiag, K, hK, hL.of_isotopicB hLK⟩, rfl⟩
  exact ⟨_, fun x => ⟨fun h => huniq _ _ h (hval _ hz), fun h => h ▸ hval _ hz⟩,
    fun x => ⟨fun h => huniq _ _ (hval _ h) (hval _ hz), fun h => h ▸ hz⟩⟩

/-- The value of a presentation by the closure of a bottom tangle is the one and only value that the
bead algorithm gives to the manifold. -/
theorem isValue_iff_of_isPresentation (hv : Hopf.IsRibbonElement k R v)
    (hR : Ring.inverse R = ∑ j, s j ⊗ₜ[k] t j) (hG : (G : A) = Hopf.balancingElement k R v)
    (had : Hopf.IsAdInvariant k lam) (hlam : Hopf.IsLeftIntegralOn k lam)
    (hv0 : lam v ≠ 0) (hu0 : lam (Ring.inverse v) ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (hE : Module.finrank ℝ E = 3) {o : Manifold.Orientation I M}
    {w : List (List Diagram.Elementary)} {n : ℕ} {f : Fin n → ℤ} (hw : IsPresentation w f M o)
    (x : k) :
    IsValue (lam ∘ₗ antipode k) G t s (Ring.inverse v) M o x ↔ x = surgeryValue k R v lam w f := by
  obtain ⟨z, h₁, h₂⟩ :=
    exists_isValue_iff_and_isBottomTangleInvariant_iff hv hR hG had hlam hv0 hu0 hE o
  rw [(h₂ _).1 ⟨⟨hv, had, hlam, hv0.isUnit, hu0.isUnit⟩, n, w, f, hw, rfl⟩]
  exact h₁ x

end FurtherNotions.Hennings

end
