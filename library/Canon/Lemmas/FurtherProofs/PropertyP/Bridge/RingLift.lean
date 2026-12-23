/-
Isotopies of the ball lift to coverings of the ring.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoleRoots
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingIsomorphism
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PathMap

/-!
# Isotopies in the ring

The ring is a circle times a ball.  An isotopy of the ball which does not move the points near the
boundary gives maps of the ring, and if such a map carries the holes to others, then it lifts to the
coverings.

## Main definitions

* `FurtherProofs.PropertyP.ringLift f`: the map `f` of the ball on the ring.
* `FurtherProofs.PropertyP.IsBallIsotopy`

## Main results

* `FurtherProofs.PropertyP.IsLabelling.exists_spinTurn_map`: the lift of a map with its change of
  the frame.
* `FurtherProofs.PropertyP.IsBallIsotopy.exists_isRingIsomorphism`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

section Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w}
  {A : Fin 2 → W → ℂ} {U : Opens W} {hA : IsLabelling I A U} {hE : finrank ℝ E = 4}
  {he : IsLocalFrameOn I E ∞ e univ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {W' : Type} [TopologicalSpace W'] [T2Space W'] [SigmaCompactSpace W']
  [ChartedSpace H' W'] [IsManifold I' ∞ W'] {e' : Fin 4 → (w : W') → TangentSpace I' w}
  {A' : Fin 2 → W' → ℂ} {U' : Opens W'} {hA' : IsLabelling I' A' U'} {hE' : finrank ℝ E' = 4}
  {he' : IsLocalFrameOn I' E' ∞ e' univ} {g : W → W'} {r : Fin 2 → W → ℂ}
  (hg : MapsTo g U U') (hr : ∀ i, ∀ w ∈ U, A' i (g w) = r i w ^ 2 * A i w)

/-- **The lift of a map with its change of the frame.** -/
theorem IsLabelling.exists_spinTurn_map (hgs : ContMDiffOn I I' ∞ g U)
    (hrc : ∀ i, ContinuousOn (r i) U) (hgi : InjOn g U) {P : ℝ × W → Matrix (Fin 4) (Fin 4) ℝ}
    (hP : ∀ i j, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p => P p i j) (univ ×ˢ U))
    (hP0 : ∀ t, ∀ w ∈ U, (P (t, w)).det ≠ 0) (hP1 : ∀ w ∈ U, P (0, w) = 1)
    (hge : ∀ i, ∀ w ∈ U, mfderiv I I' g w (e i w) = ∑ j, P (1, w) i j • e' j (g w)) :
    Piece.IsPart (map hA hE he hA' hE' he' hg hr) ∧ ∃ T : SpinTurn (hA.piece hE he),
      T.IsTurn (map hA hE he hA' hE' he' hg hr) ∧ (∀ x, T.left x = 1 ∧ T.right x = 1) ∧
        ∀ x, (∀ t, P (t, hA.base hE he x) = 1) → T.IsReflAt x := by
  have h1 := (isPart_and_carriesField_map (hA := hA) (hA' := hA') (hE := hE) (hE' := hE')
    (he := he) (he' := he') hg hr hgs hrc hgi hP hP0 hP1 hge (q := fun _ => unitI)
    contMDiffOn_const (fun _ _ _ => unitI_mul_self) (s := fun _ => unitI) (s' := fun _ => unitI)
    (fun _ _ => rfl) fun _ _ => rfl).1
  refine ⟨h1, { left := fun _ => 1
                right := fun _ => 1
                path := fun p => P (p.1, hA.base hE he p.2)
                contMDiff_left := contMDiff_const
                contMDiff_right := contMDiff_const
                contMDiff_path := fun i j => (hP i j).comp_contMDiff (contMDiff_fst.prodMk
                  (contMDiff_base.comp contMDiff_snd)) fun p => ⟨trivial, base_mem p.2⟩
                norm_left := fun _ => norm_one
                norm_right := fun _ => norm_one
                det_ne_zero := fun p => hP0 _ _ (base_mem p.2)
                left_smul := fun _ _ => rfl
                right_smul := fun _ _ => rfl
                path_smul := fun g t x => by rw [base_smul]
                path_zero := fun x => hP1 _ (base_mem x) }, fun i x => ?_, fun _ => ⟨rfl, rfl⟩,
    fun x hx => ⟨rfl, rfl, hx⟩⟩
  set m := map hA hE he hA' hE' he' hg hr
  have h2 : hA'.base hE' he' ∘ m = g ∘ hA.base hE he := funext fun x => base_map hg hr x
  have h3 (v : TangentSpace (𝓡 4) x) : (mfderiv (𝓡 4) I' (hA'.base hE' he') (m x)
      (mfderiv (𝓡 4) (𝓡 4) m x v) : E') =
        mfderiv I I' g (hA.base hE he x) (mfderiv (𝓡 4) I (hA.base hE he) x v) := by
    refine (mfderiv_comp_apply x ((contMDiff_base _).mdifferentiableAt (by simp))
      ((h1.contMDiff x).mdifferentiableAt (by simp)) v).symm.trans ?_
    refine Eq.trans ?_ (mfderiv_comp_apply x ((hgs.contMDiffAt (U.isOpen.mem_nhds
      (base_mem x))).mdifferentiableAt (by simp))
        ((contMDiff_base x).mdifferentiableAt (by simp)) v)
    rw [h2]
  refine ((isLocalDiffeomorph_base (m x)).mfderivToContinuousLinearEquiv (by simp)).injective ?_
  have h4 := h3 ((hA.piece hE he).frame i x)
  rw [mfderiv_base_frame, hge i _ (base_mem x)] at h4
  refine h4.trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (map_sum (mfderiv (𝓡 4) I'
    (hA'.base hE' he') (m x)) _ _).symm)
  rw [_root_.map_smul, mfderiv_base_frame, SpinTurn.matrix, pairTurn_one, mul_one]
  exact congrArg (P (1, hA.base hE he x) i j • ·) (congrArg (fun y => (e' j y : E'))
    (base_map hg hr x).symm)

/-- A map which is the identity near the boundary of the ring lifts to an isomorphism. -/
theorem IsLabelling.isRingIsomorphism_map (hgs : ContMDiffOn I I' ∞ g U)
    (hrc : ∀ i, ContinuousOn (r i) U) (hgi : InjOn g U) (hgU : (U' : Set W') ⊆ g '' U)
    {P : ℝ × W → Matrix (Fin 4) (Fin 4) ℝ}
    (hP : ∀ i j, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p => P p i j) (univ ×ˢ U))
    (hP0 : ∀ t, ∀ w ∈ U, (P (t, w)).det ≠ 0) (hP1 : ∀ w ∈ U, P (0, w) = 1)
    (hge : ∀ i, ∀ w ∈ U, mfderiv I I' g w (e i w) = ∑ j, P (1, w) i j • e' j (g w))
    {κ : W → ℂ × ℂ} {κ' : W' → ℂ × ℂ}
    (hκ : ∀ w ∈ U, (κ' (g w)).1 / ‖(κ' (g w)).1‖ = (κ w).1 / ‖(κ w).1‖)
    (hκ' : ∀ w ∈ U, ∀ w' ∈ U, ∀ u : Circle,
      κ' (g w') = (u * (κ' (g w)).1, (κ' (g w)).2) ↔ κ w' = (u * (κ w).1, (κ w).2))
    (hP2 : ∀ w ∈ U, 4 < ringHeight (κ w) → ∀ t, P (t, w) = 1)
    (h : ∀ w ∈ U, 4 ≤ ringHeight (κ w) → κ' (g w) = κ w)
    (h' : ∀ w ∈ U, ringHeight (κ w) < 4 → ringHeight (κ' (g w)) < 4) :
    IsRingIsomorphism (fun x => κ (hA.base hE he x)) (fun x => κ' (hA'.base hE' he' x))
      (map hA hE he hA' hE' he' hg hr) := by
  obtain ⟨h1, T, hT, hT1, hTr⟩ := exists_spinTurn_map (hA := hA) (hA' := hA') (hE := hE)
    (hE' := hE') (he := he) (he' := he') hg hr hgs hrc hgi hP hP0 hP1 hge
  refine ⟨h1, range_eq_univ.1 ((range_map hg hr).trans (eq_univ_of_forall fun y => hgU
    (base_mem y))), fun x => ?_, fun x y u => ?_, ⟨T, hT, fun x => by simp [hT1], fun x hx =>
      hTr x (hP2 _ (base_mem x) hx)⟩, fun x hx => ?_, fun x hx => ?_⟩
  · rw [base_map hg hr x]
    exact hκ _ (base_mem x)
  · rw [base_map hg hr x, base_map hg hr y]
    exact hκ' _ (base_mem x) _ (base_mem y) u
  · exact (congrArg κ' (base_map hg hr x)).trans (h _ (base_mem x) hx)
  · exact (congrArg (fun w => ringHeight (κ' w)) (base_map hg hr x)).trans_lt (h' _ (base_mem x) hx)

end Map

/-! ### The constant frame -/

/-- The values of the constant frame. -/
def ringBasis : Fin 4 → ℂ × ℂ := ![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)]

/-- The coordinates in the constant frame. -/
def ringDual : Fin 4 → ℂ × ℂ →L[ℝ] ℝ :=
  ![Complex.reCLM ∘L .fst ℝ ℂ ℂ, Complex.imCLM ∘L .fst ℝ ℂ ℂ, Complex.reCLM ∘L .snd ℝ ℂ ℂ,
    Complex.imCLM ∘L .snd ℝ ℂ ℂ]

theorem sum_ringDual_smul (v : ℂ × ℂ) : ∑ j, ringDual j v • ringBasis j = v :=
  sum_smul_ringFrame _ 0

/-- The matrix of a linear map in the constant frame. -/
def ringMatrix (A : ℂ × ℂ →L[ℝ] ℂ × ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => ringDual j (A (ringBasis i))

theorem sum_ringMatrix_smul (A : ℂ × ℂ →L[ℝ] ℂ × ℂ) (i : Fin 4) :
    ∑ j, ringMatrix A i j • ringBasis j = A (ringBasis i) := sum_ringDual_smul _

theorem ringMatrix_id : ringMatrix (.id ℝ _) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ringMatrix, ringDual, ringBasis]

theorem ringMatrix_comp (A B : ℂ × ℂ →L[ℝ] ℂ × ℂ) :
    ringMatrix (B ∘L A) = ringMatrix A * ringMatrix B := by
  ext i j
  show ringDual j (B (A (ringBasis i))) = _
  rw [← sum_ringMatrix_smul A i, map_sum, map_sum]
  simp only [map_smul]
  rfl

theorem contMDiffOn_time_prod_iff {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {f : ℝ × V → V'} {s : Set (ℝ × V)} :
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V') ∞ f s ↔ ContDiffOn ℝ ∞ f s := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffOn_iff_contDiffOn]

/-! ### Isotopies of the ball -/

/-- The point of the ball below a point of the ring. -/
def ballPoint (q : ℂ × ℂ) : ℝ × ℂ := (Real.log ‖q.1‖, q.2)

/-- The square of the distance to the centre of the ball. -/
def ballHeight (v : ℝ × ℂ) : ℝ := v.1 ^ 2 + ‖v.2‖ ^ 2

/-- A map of the ball gives a map of the ring, which does not change the angle. -/
def ringLift (f : ℝ × ℂ → ℝ × ℂ) (q : ℂ × ℂ) : ℂ × ℂ :=
  (Real.exp ((f (ballPoint q)).1 - Real.log ‖q.1‖) * q.1, (f (ballPoint q)).2)

section Lift

variable {f g : ℝ × ℂ → ℝ × ℂ} {q : ℂ × ℂ}

theorem ringLift_ne_zero (f : ℝ × ℂ → ℝ × ℂ) (hq : q.1 ≠ 0) : (ringLift f q).1 ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) hq

theorem ballPoint_ringLift (f : ℝ × ℂ → ℝ × ℂ) (hq : q.1 ≠ 0) :
    ballPoint (ringLift f q) = f (ballPoint q) := by
  refine Prod.ext ?_ rfl
  show Real.log ‖(Real.exp ((f (ballPoint q)).1 - Real.log ‖q.1‖) : ℂ) * q.1‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.2 hq), Real.log_exp, sub_add_cancel]

theorem ringLift_of_eq (h : f (ballPoint q) = ballPoint q) : ringLift f q = q := by
  rw [ringLift, h]
  simp [ballPoint]

theorem ringLift_ringLift (f g : ℝ × ℂ → ℝ × ℂ) (hq : q.1 ≠ 0) :
    ringLift g (ringLift f q) = ringLift (g ∘ f) q := by
  have h := ballPoint_ringLift f hq
  refine Prod.ext ?_ (congrArg (fun v => (g v).2) h)
  have h1 : Real.log ‖(ringLift f q).1‖ = (f (ballPoint q)).1 := congrArg Prod.fst h
  show (Real.exp ((g (ballPoint (ringLift f q))).1 - Real.log ‖(ringLift f q).1‖) : ℂ) *
    ((Real.exp ((f (ballPoint q)).1 - Real.log ‖q.1‖) : ℂ) * q.1) =
      (Real.exp ((g (f (ballPoint q))).1 - Real.log ‖q.1‖) : ℂ) * q.1
  rw [h1, h, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, sub_add_sub_cancel]

theorem angle_ringLift (f : ℝ × ℂ → ℝ × ℂ) (q : ℂ × ℂ) :
    (ringLift f q).1 / ‖(ringLift f q).1‖ = q.1 / ‖q.1‖ := by
  show (Real.exp _ : ℂ) * q.1 / ‖(Real.exp _ : ℂ) * q.1‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _))]

theorem ringLift_rotation (f : ℝ × ℂ → ℝ × ℂ) (q : ℂ × ℂ) (u : Circle) :
    ringLift f (u * q.1, q.2) = (u * (ringLift f q).1, (ringLift f q).2) := by
  have h0 : ‖u * q.1‖ = ‖q.1‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
  have h1 : ballPoint (u * q.1, q.2) = ballPoint q := by rw [ballPoint, ballPoint, h0]
  rw [ringLift, ringLift, h1, h0, mul_left_comm]

end Lift

/-- An isotopy of the ball which does not move the points near the boundary, and its inverse. -/
structure IsBallIsotopy (f g : ℝ → ℝ × ℂ → ℝ × ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) => f p.1 p.2
  contDiff_inverse : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) => g p.1 p.2
  apply_zero (v : ℝ × ℂ) : f 0 v = v
  left_inv (t : ℝ) (v : ℝ × ℂ) : g t (f t v) = v
  right_inv (t : ℝ) (v : ℝ × ℂ) : f t (g t v) = v
  apply_eq (t : ℝ) {v : ℝ × ℂ} : 4 ≤ ballHeight v → f t v = v

theorem contDiffOn_ballPoint : ContDiffOn ℝ ∞ ballPoint {q | q.1 ≠ 0} :=
  contDiffOn_log_norm.prodMk contDiff_snd.contDiffOn

theorem contDiffOn_ringLift {f : ℝ → ℝ × ℂ → ℝ × ℂ}
    (hf : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) => f p.1 p.2) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => ringLift (f p.1) p.2) (univ ×ˢ {q | q.1 ≠ 0}) := by
  have h0 : MapsTo Prod.snd ((univ : Set ℝ) ×ˢ {q : ℂ × ℂ | q.1 ≠ 0}) {q | q.1 ≠ 0} :=
    fun p hp => hp.2
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => f p.1 (ballPoint p.2))
      (univ ×ˢ {q | q.1 ≠ 0}) := hf.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk
    (contDiffOn_ballPoint.comp contDiff_snd.contDiffOn h0))
  exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn (Real.contDiff_exp.comp_contDiffOn
    (h1.fst.sub (contDiffOn_log_norm.comp contDiff_snd.contDiffOn h0)))).mul
      contDiff_snd.fst.contDiffOn).prodMk h1.snd

namespace IsBallIsotopy

variable {f g : ℝ → ℝ × ℂ → ℝ × ℂ} (h : IsBallIsotopy f g)

include h

theorem ballHeight_lt (t : ℝ) {v : ℝ × ℂ} (hv : ballHeight v < 4) : ballHeight (f t v) < 4 := by
  by_contra! h1
  have h2 : f t v = v := (h.left_inv t _).symm.trans ((congrArg (g t) (h.apply_eq t h1)).trans
    (h.left_inv t v))
  exact h1.not_gt (h2.symm ▸ hv)

theorem symm : IsBallIsotopy g f where
  contDiff := h.contDiff_inverse
  contDiff_inverse := h.contDiff
  apply_zero v := (congrArg (g 0) (h.apply_zero v)).symm.trans (h.left_inv 0 v)
  left_inv := h.right_inv
  right_inv := h.left_inv
  apply_eq t {v} hv := (congrArg (g t) (h.apply_eq t hv)).symm.trans (h.left_inv t v)

theorem mem_ring (t : ℝ) {q : ℂ × ℂ} (hq : q ∈ ring 3) : ringLift (f t) q ∈ ring 3 := by
  refine ⟨ringLift_ne_zero _ hq.1, ?_⟩
  show ballHeight (ballPoint (ringLift (f t) q)) < 3 ^ 2
  rw [ballPoint_ringLift _ hq.1]
  rcases lt_or_ge (ballHeight (ballPoint q)) 4 with h1 | h1
  · exact (h.ballHeight_lt t h1).trans (by norm_num)
  · rw [h.apply_eq t h1]
    exact hq.2

/-- **Isotopies of the ball** lift to isomorphisms of the coverings of the ring. -/
theorem exists_isRingIsomorphism (m : ℕ) {F G : RingHole}
    (hFG : IsSquareTimes F.part F fun q => G (ringLift (f 1) q))
    (h0 : ∀ q ∈ ring 3, F q = 0 → G (ringLift (f 1) q) = 0) :
    ∃ α : F.piece m → G.piece m, IsRingIsomorphism (F.base m) (G.base m) α ∧
      ∀ x, G.base m (α x) = ringLift (f 1) (F.base m x) := by
  have hU : IsOpen {q : ℂ × ℂ | q.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have hc := contDiffOn_ringLift h.contDiff
  have hat {f : ℝ → ℝ × ℂ → ℝ × ℂ} (hf : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) => f p.1 p.2) (t : ℝ)
      {q : ℂ × ℂ} (hq : q.1 ≠ 0) : ContDiffAt ℝ ∞ (ringLift (f t)) q :=
    ((contDiffOn_ringLift hf).contDiffAt (x := (t, q)) ((isOpen_univ.prod hU).mem_nhds
      ⟨trivial, hq⟩)).comp q (contDiffAt_const.prodMk contDiffAt_id)
  let P : ℝ × (ℂ × ℂ) → Matrix (Fin 4) (Fin 4) ℝ := fun p =>
    ringMatrix (fderiv ℝ (ringLift (f p.1)) p.2)
  have hP (i j : Fin 4) : ContDiffOn ℝ ∞ (fun p => P p i j) (univ ×ˢ F.part) := fun p hp => by
    have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => fderiv ℝ (ringLift (f p.1)) p.2) p :=
      ContDiffAt.fderiv (f := fun p : ℝ × (ℂ × ℂ) => ringLift (f p.1)) (n := ∞) (m := ∞)
        ((hc.contDiffAt (x := (p.1, p.2)) ((isOpen_univ.prod hU).mem_nhds
          ⟨trivial, hp.2.1.1⟩)).comp (p, p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
            contDiffAt_snd (by simp)
    exact ((ringDual j).contDiff.contDiffAt.comp p
      (h2.clm_apply contDiffAt_const)).contDiffWithinAt
  have hfg (t : ℝ) {q : ℂ × ℂ} (hq : q.1 ≠ 0) : ringLift (g t) (ringLift (f t) q) = q := by
    rw [ringLift_ringLift _ _ hq]
    exact ringLift_of_eq (h.left_inv t _)
  have hgf (t : ℝ) {q : ℂ × ℂ} (hq : q.1 ≠ 0) : ringLift (f t) (ringLift (g t) q) = q := by
    rw [ringLift_ringLift _ _ hq]
    exact ringLift_of_eq (h.right_inv t _)
  have hP0 (t : ℝ) {q : ℂ × ℂ} (hq : q.1 ≠ 0) : (P (t, q)).det ≠ 0 := by
    have h2 := ((hat h.contDiff_inverse t (ringLift_ne_zero (f t) hq)).differentiableAt
      (by simp)).hasFDerivAt.comp q ((hat h.contDiff t hq).differentiableAt (by simp)).hasFDerivAt
    have h3 := h2.unique ((hasFDerivAt_id q).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hq) fun q hq => hfg t hq))
    exact (Matrix.isUnit_det_of_right_inverse ((ringMatrix_comp _ _).symm.trans
      ((congrArg ringMatrix h3).trans ringMatrix_id))).ne_zero
  have hP1 {t : ℝ} {q : ℂ × ℂ} (h : ringLift (f t) =ᶠ[𝓝 q] id) : P (t, q) = 1 := by
    show ringMatrix (fderiv ℝ (ringLift (f t)) q) = 1
    rw [h.fderiv_eq, fderiv_id, ringMatrix_id]
  obtain ⟨r, hr, hr'⟩ := hFG
  have hg : MapsTo (ringLift (f 1)) F.part G.part := fun q hq =>
    ⟨h.mem_ring 1 hq.1, fun h2 => mul_ne_zero (pow_ne_zero 2 (hr' q hq).1) hq.2
      ((hr' q hq).2.symm.trans h2)⟩
  let a : ℂ × ℂ → ℝ := fun q => (f 1 (ballPoint q)).1 - Real.log ‖q.1‖
  have ha : ContinuousOn a F.part :=
    (((h.contDiff.comp (contDiff_prodMk_right 1)).continuous.comp_continuousOn
      contDiffOn_ballPoint.continuousOn).fst.sub contDiffOn_log_norm.continuousOn).mono
        fun q (hq : q ∈ F.part) => hq.1.1
  have ha2 (c : ℝ) : ContinuousOn (fun q => (Real.exp (c * a q) : ℂ)) F.part :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul ha))
  have hroot (c b : ℝ) : (Real.exp (c / 2 * b) : ℂ) ^ 2 = Real.exp (c * b) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  refine ⟨_, (F.isLabelling m).isRingIsomorphism_map (hA' := G.isLabelling m) (κ := id) (κ' := id)
    (r := ![fun q => Real.exp (m / 2 * a q) * r q, fun q => Real.exp (1 / 2 * a q)]) hg
    (Fin.forall_fin_two.2 ⟨fun q hq => ?_, fun q hq => ?_⟩) ?_
    (Fin.forall_fin_two.2 ⟨(ha2 _).mul hr, ha2 _⟩) (fun q hq q' hq' h2 => ?_)
    (fun q hq => ?_) (P := P) (fun i j => contMDiffOn_time_prod_iff.2 (hP i j))
    (fun t q hq => hP0 t hq.1.1) (fun q hq => hP1 ?_) (fun i q hq => ?_)
    (fun q _ => angle_ringLift _ q) (fun q hq q' hq' u => ⟨fun h2 => ?_, fun h2 =>
      (congrArg (ringLift (f 1)) h2).trans (ringLift_rotation _ q u)⟩) (fun q hq h4 t => hP1 ?_)
        (fun q hq h4 => ringLift_of_eq (h.apply_eq 1 h4)) fun q hq h4 => ?_,
          fun x => IsLabelling.base_map _ _ x⟩
  · show (ringLift (f 1) q).1 ^ m * G (ringLift (f 1) q) =
      (Real.exp (m / 2 * a q) * r q) ^ 2 * (q.1 ^ m * F q)
    have h3 : G (ringLift (f 1) q) = r q ^ 2 * F q := (hr' q hq).2
    rw [h3, mul_pow, hroot, Real.exp_nat_mul]
    show ((Real.exp (a q) : ℂ) * q.1) ^ m * _ = _
    push_cast
    ring
  · show (Real.exp (a q) : ℂ) * q.1 = Real.exp (1 / 2 * a q) ^ 2 * q.1
    rw [hroot, one_mul]
  · exact fun q hq => (hat h.contDiff 1 hq.1.1).contMDiffAt.contMDiffWithinAt
  · exact (hfg 1 hq.1.1).symm.trans ((congrArg (ringLift (g 1)) h2).trans (hfg 1 hq'.1.1))
  · have h2 := h.symm.mem_ring 1 hq.1
    exact ⟨_, ⟨h2, fun h3 => hq.2 ((congrArg G (hgf 1 hq.1.1)).symm.trans (h0 _ h2 h3))⟩,
      hgf 1 hq.1.1⟩
  · exact Filter.eventually_of_mem (hU.mem_nhds hq.1.1) fun q _ => ringLift_of_eq (h.apply_zero _)
  · rw [mfderiv_eq_fderiv]
    exact (sum_ringMatrix_smul _ i).symm
  · have h3 := (congrArg (ringLift (g 1)) h2).trans (ringLift_rotation _ _ u)
    rw [id, hfg 1 hq'.1.1, id, hfg 1 hq.1.1] at h3
    exact h3
  · have h5 : IsOpen {q : ℂ × ℂ | q.1 ≠ 0 ∧ 4 < ringHeight q} :=
      contDiffOn_ringHeight.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
    exact Filter.eventually_of_mem (h5.mem_nhds ⟨hq.1.1, h4⟩) fun q hq =>
      ringLift_of_eq (h.apply_eq t (le_of_lt hq.2))
  · show ballHeight (ballPoint (ringLift (f 1) q)) < 4
    rw [ballPoint_ringLift _ hq.1.1]
    exact h.ballHeight_lt 1 h4

end IsBallIsotopy

end FurtherProofs.PropertyP
