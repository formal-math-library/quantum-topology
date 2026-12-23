/-
The mirror image of the ring.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NormalTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RefilledRing
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingDirection

/-!
# The mirror image of the ring

The reflection of the ring carries the holes which are joined with the orientations to themselves,
so it lifts to the covering.  It changes the orientation.  So a half in the covering, with its frame
reflected, is in the covering in another way.

## Main definitions

* `FurtherProofs.PropertyP.mirrorPoint`: the reflection of the ring.
* `FurtherProofs.PropertyP.ringMirror`: the reflection of the covering.

## Main results

* `FurtherProofs.PropertyP.ringMirror_ringMirror`: the reflection is an involution.
* `FurtherProofs.PropertyP.TwistedHalf.IsRingHalf.reflect`: the reflected half is in the covering.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology Matrix NNReal
open Set Function Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### Rotations between two reflections -/

/-- The matrix of the conjugation of the quaternions. -/
def conjMatrix : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

theorem conjMatrix_mul_self : conjMatrix * conjMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjMatrix, Matrix.mul_apply, Fin.sum_univ_four]

theorem conjMatrix_mul_pairTurn (u v : ℍ[ℝ]) :
    conjMatrix * pairTurn u v = pairTurn v u * conjMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjMatrix, pairTurn, leftMatrix, rightMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;>
      ring

/-- A reflection in terms of quaternions. -/
theorem reflection_equivTuple {a : ℍ[ℝ]} (ha : ‖a‖ = 1) :
    reflection (Quaternion.equivTuple ℝ a) = -(pairTurn a (star a) * conjMatrix) := by
  have h : a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, ha, one_mul]
  ext i j
  rw [reflection_apply]
  fin_cases i <;> fin_cases j <;>
    simp [conjMatrix, pairTurn, leftMatrix, rightMatrix] <;> linarith

/-- **A rotation between two reflections** is a rotation. -/
theorem reflection_mul_pairTurn_mul_reflection {a b : ℍ[ℝ]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (u v : ℍ[ℝ]) :
    reflection (Quaternion.equivTuple ℝ a) * pairTurn u v * reflection (Quaternion.equivTuple ℝ b) =
      pairTurn (a * v * star b) (star a * u * b) := by
  have h (u v : ℍ[ℝ]) (M : Matrix (Fin 4) (Fin 4) ℝ) :
      conjMatrix * (pairTurn u v * M) = pairTurn v u * (conjMatrix * M) := by
    rw [← mul_assoc, conjMatrix_mul_pairTurn, mul_assoc]
  rw [reflection_equivTuple ha, reflection_equivTuple hb, pairTurn_mul, pairTurn_mul, neg_mul,
    neg_mul_neg]
  simp only [mul_assoc, h, conjMatrix_mul_self, mul_one]

theorem reflection_mul_self {p : Fin 4 → ℝ} (hp : ∑ k, p k ^ 2 = 1) :
    reflection p * reflection p = 1 := by
  ext i j
  have h := sum_reflection_mul p (fun k => reflection p k j) i
  have h' := sum_mul_reflection p p j
  simp only [← sq, hp] at h'
  rw [Matrix.mul_apply, h, h', reflection_apply, Matrix.one_apply]
  ring

/-! ### The reflection of the ring -/

/-- The reflection of the ring. -/
def mirrorPoint (q : ℂ × ℂ) : ℂ × ℂ := (q.1, -conj q.2)

@[simp] theorem mirrorPoint_mirrorPoint (q : ℂ × ℂ) : mirrorPoint (mirrorPoint q) = q := by
  simp [mirrorPoint]

@[simp] theorem ringHeight_mirrorPoint (q : ℂ × ℂ) : ringHeight (mirrorPoint q) = ringHeight q := by
  simp [ringHeight, mirrorPoint]

theorem smoothHole_mirrorPoint (q : ℂ × ℂ) : smoothHole (mirrorPoint q) = conj (smoothHole q) := by
  simp [smoothHole, mirrorPoint, ringBump, Complex.conj_ofNat]

theorem contDiff_mirrorPoint : ContDiff ℝ ∞ mirrorPoint :=
  contDiff_fst.prodMk (Complex.conjCLE.contDiff.comp contDiff_snd).neg

/-- The derivative of the reflection is a reflection in the constant frame. -/
theorem mfderiv_mirrorPoint (i : Fin 4) (q : ℂ × ℂ) :
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) mirrorPoint q (ringFrame i q) =
      ∑ j, reflection (Pi.single 2 1) i j • ringFrame j (mirrorPoint q) := by
  have h1 : HasFDerivAt mirrorPoint ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      (-(Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))) q :=
    hasFDerivAt_fst.prodMk (Complex.conjCLE.hasFDerivAt.comp q hasFDerivAt_snd).neg
  have h2 : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) mirrorPoint q (ringFrame i q) =
      ((ringFrame i q : ℂ × ℂ).1, -conj (ringFrame i q : ℂ × ℂ).2) := by
    rw [mfderiv_eq_fderiv, h1.fderiv]
    rfl
  let e : Fin 4 → ℂ × ℂ := ![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)]
  have h3 (i) : (((e i).1, -conj (e i).2) : ℂ × ℂ) =
      (⟨reflection (Pi.single 2 1) i 0, reflection (Pi.single 2 1) i 1⟩,
        ⟨reflection (Pi.single 2 1) i 2, reflection (Pi.single 2 1) i 3⟩) := by
    fin_cases i <;>
      (simp [e, reflection_apply, Complex.ext_iff, Prod.ext_iff]; try norm_num)
  exact h2.trans ((h3 i).trans (sum_smul_ringFrame _ _).symm)

theorem mapsTo_mirrorPoint : MapsTo mirrorPoint smoothRing.part smoothRing.part := fun q hq =>
  ⟨⟨hq.1.1, (ringHeight_mirrorPoint q).trans_lt hq.1.2⟩,
    (smoothHole_mirrorPoint q).trans_ne ((map_ne_zero _).2 hq.2)⟩

/-- Square roots of the ratios of the labels. -/
def mirrorRoot : Fin 2 → ℂ × ℂ → ℂ := ![fun q => conj (smoothHole q) / ‖smoothHole q‖, fun _ => 1]

theorem label_mirrorPoint (m : ℕ) (i : Fin 2) (q : ℂ × ℂ) (hq : q ∈ smoothRing.part) :
    smoothRing.label m i (mirrorPoint q) = mirrorRoot i q ^ 2 * smoothRing.label m i q := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have h1 : (‖smoothHole q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hq.2)
    show q.1 ^ m * smoothHole (mirrorPoint q) =
      (conj (smoothHole q) / ‖smoothHole q‖) ^ 2 * (q.1 ^ m * smoothHole q)
    rw [smoothHole_mirrorPoint, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 h1)]
    linear_combination q.1 ^ m * conj (smoothHole q) * -Complex.conj_mul' (smoothHole q)
  · show q.1 = 1 ^ 2 * q.1
    rw [one_pow, one_mul]

/-- **The reflection of the covering.** -/
def ringMirror (m : ℕ) : smoothRing.piece m → smoothRing.piece m :=
  IsLabelling.map (smoothRing.isLabelling m) RingHole.finrank_ring isLocalFrameOn_ringFrame
    (smoothRing.isLabelling m) RingHole.finrank_ring isLocalFrameOn_ringFrame mapsTo_mirrorPoint
    (label_mirrorPoint m)

variable {m : ℕ}

@[simp] theorem base_ringMirror (x : smoothRing.piece m) :
    smoothRing.base m (ringMirror m x) = mirrorPoint (smoothRing.base m x) :=
  IsLabelling.base_map _ _ x

theorem ringMirror_smul (g : Fin 2 → ℤˣ) (x : smoothRing.piece m) :
    ringMirror m (g • x) = g • ringMirror m x :=
  IsLabelling.map_smul _ _ g x

theorem continuousOn_mirrorRoot (i : Fin 2) : ContinuousOn (mirrorRoot i) smoothRing.part := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, continuousOn_const⟩
  have h := smoothRing.contDiffOn.continuousOn.mono fun q (hq : q ∈ smoothRing.part) => hq.1
  exact (Complex.continuous_conj.comp_continuousOn h).div
    (Complex.continuous_ofReal.comp_continuousOn h.norm) fun q hq =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hq.2)

theorem contMDiff_ringMirror : ContMDiff (𝓡 4) (𝓡 4) ∞ (ringMirror m) := by
  have := IsLabelling.sigmaCompactSpace_opens 𝓘(ℝ, ℂ × ℂ) smoothRing.part
  exact RootData.contMDiff_pieceMap _ (contMDiff_codRestrict mapsTo_mirrorPoint
    contDiff_mirrorPoint.contMDiff.contMDiffOn) fun i =>
      continuousOn_iff_continuous_domRestrict.1 (continuousOn_mirrorRoot i)

theorem injective_ringMirror : Injective (ringMirror m) := by
  have := IsLabelling.sigmaCompactSpace_opens 𝓘(ℝ, ℂ × ℂ) smoothRing.part
  exact RootData.injective_pieceMap _ fun q q' h => Subtype.ext
    (LeftInverse.injective mirrorPoint_mirrorPoint (congrArg Subtype.val h))

theorem mfderiv_ringMirror (i : Fin 4) (x : smoothRing.piece m) :
    mfderiv (𝓡 4) (𝓡 4) (ringMirror m) x ((smoothRing.piece m).frame i x) =
      ∑ j, reflection (Pi.single 2 1) i j • (smoothRing.piece m).frame j (ringMirror m x) :=
  IsLabelling.mfderiv_map_frame _ _ contDiff_mirrorPoint.contMDiff.contMDiffOn
    continuousOn_mirrorRoot (B := fun _ => reflection (Pi.single 2 1))
    (fun i q _ => mfderiv_mirrorPoint i q) i x

/-! ### Reflected halves -/

private theorem coverMap_coverMap {ι W : Type*} [TopologicalSpace W] {a : RootData ι W} {f : W → W}
    {r : ι → W → ℂ} (h : ∀ i w, a.toFun i (f w) = r i w ^ 2 * a.toFun i w) (hf : ∀ w, f (f w) = w)
    (hr : ∀ i w, r i (f w) * r i w = 1) (p : a.Cover) :
    RootData.coverMap h (RootData.coverMap h p) = p :=
  RootData.Cover.ext (hf _) fun i => by
    simp only [RootData.root_coverMap, RootData.proj_coverMap, ← mul_assoc, hr, one_mul]

theorem mirrorRoot_mirrorPoint_mul (i : Fin 2) {q : ℂ × ℂ} (hq : q ∈ smoothRing.part) :
    mirrorRoot i (mirrorPoint q) * mirrorRoot i q = 1 := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, one_mul 1⟩
  have h1 : (‖smoothHole q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hq.2)
  show conj (smoothHole (mirrorPoint q)) / ‖smoothHole (mirrorPoint q)‖ *
    (conj (smoothHole q) / ‖smoothHole q‖) = 1
  rw [smoothHole_mirrorPoint, Complex.conj_conj, Complex.norm_conj, div_mul_div_comm,
    Complex.mul_conj', div_eq_one_iff_eq (mul_ne_zero h1 h1), sq]

/-- **The reflection of the covering is an involution.** -/
@[simp] theorem ringMirror_ringMirror (x : smoothRing.piece m) :
    ringMirror m (ringMirror m x) = x := by
  have := IsLabelling.sigmaCompactSpace_opens 𝓘(ℝ, ℂ × ℂ) smoothRing.part
  exact (congrArg _ (congrArg _ (Diffeomorph.symm_apply_apply _ _))).trans
    ((congrArg _ (coverMap_coverMap _ (fun q => Subtype.ext (mirrorPoint_mirrorPoint q))
      (fun i q => mirrorRoot_mirrorPoint_mul i q.2) _)).trans (Diffeomorph.apply_symm_apply _ x))

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {p : Fin 4 → ℝ}

private theorem sum_single_sq : ∑ k, (Pi.single 2 1 : Fin 4 → ℝ) k ^ 2 = 1 := by
  simp [Fin.sum_univ_four]

/-- The derivative of the reflection of a map in the frames. -/
private theorem mfderiv_ringMirror_comp {X : Piece (Fin 2 → ℤˣ) pairTwist}
    {τ : X → smoothRing.piece m} (hτ : ContMDiff (𝓡 4) (𝓡 4) ∞ τ) {p : X → Fin 4 → ℝ} {x : X}
    {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : ∀ i, mfderiv (𝓡 4) (𝓡 4) τ x (X.frame i x) =
      ∑ j, B i j • (smoothRing.piece m).frame j (τ x)) (i : Fin 4) :
    mfderiv (𝓡 4) (𝓡 4) (ringMirror m ∘ τ) x (reflectedFrame X.frame p i x) =
      ∑ j, (reflection (p x) * B * reflection (Pi.single 2 1)) i j •
        (smoothRing.piece m).frame j (ringMirror m (τ x)) := by
  rw [mfderiv_comp_apply x ((contMDiff_ringMirror _).mdifferentiableAt (by simp))
    ((hτ _).mdifferentiableAt (by simp)), reflectedFrame, map_sum]
  simp only [map_smul, hB, map_sum, mfderiv_ringMirror]
  rw [← sum_smul_sum_smul, ← sum_smul_sum_smul]

variable [Nonempty N] {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c}
  {τ : R.toPiece → smoothRing.piece m} {p : R.toPiece → Fin 4 → ℝ} {r : ℝ≥0}

/-- **The reflected half** is in the covering of the ring by the reflection of the covering. -/
theorem IsRingHalf.reflect (h : R.IsRingHalf (smoothRing.base m) τ) (hp : R.IsTimeField p r) :
    (R.reflect h.card_eq hp).IsRingHalf (smoothRing.base m) (ringMirror m ∘ τ) where
  card_eq := rfl
  isPart :=
    { injective := injective_ringMirror.comp h.isPart.injective
      contMDiff := contMDiff_ringMirror.comp h.isPart.contMDiff
      map_smul := fun g x => (congrArg (ringMirror m) (h.isPart.map_smul g x)).trans
        (ringMirror_smul g (τ x))
      exists_matrix := fun x => by
        obtain ⟨B, hB, hB'⟩ := h.isPart.exists_matrix x
        refine ⟨_, ?_, mfderiv_ringMirror_comp h.isPart.contMDiff hB'⟩
        rw [Matrix.det_mul, Matrix.det_mul, det_reflection (hp.sum_sq x),
          det_reflection sum_single_sq]
        linarith }
  carriesField := by
    obtain ⟨T, hT, hs⟩ := h.carriesField
    let a (x : R.toPiece) : ℍ[ℝ] := (Quaternion.equivTuple ℝ).symm (p x)
    let b : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
    have hb : Quaternion.equivTuple ℝ b = Pi.single 2 1 := by
      ext k
      fin_cases k <;> rfl
    have hpa (x) : p x = Quaternion.equivTuple ℝ (a x) := (Equiv.apply_symm_apply _ _).symm
    have hn {z : ℍ[ℝ]} (hz : ∑ k, Quaternion.equivTuple ℝ z k ^ 2 = 1) : ‖z‖ = 1 := by
      rw [← Quaternion.norm_toLp_equivTuple, EuclideanSpace.norm_eq]
      simpa using hz
    have ha1 (x) : ‖a x‖ = 1 := hn ((hpa x).symm ▸ hp.sum_sq x)
    have hb1 : ‖b‖ = 1 := hn (hb ▸ sum_single_sq)
    have haG (g : Fin 2 → ℤˣ) (x) : a (g • x) = a x :=
      congrArg (Quaternion.equivTuple ℝ).symm (hp.smul g x)
    have has : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ a :=
      (Quaternion.linearIsometryEquivTuple.symm.contDiff.comp
        (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff).comp_contMDiff
          (contMDiff_pi_space.2 hp.contMDiff)
    have hm {u v : R.toPiece → ℍ[ℝ]} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u)
        (hv : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ v) : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => u x * v x :=
      contDiff_mul.comp_contMDiff (hu.prodMk_space hv)
    have hst {u : R.toPiece → ℍ[ℝ]} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u) :
        ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => star (u x) := conjugation.contDiff.comp_contMDiff hu
    let u (x : R.toPiece) : ℍ[ℝ] := a x * T.right x * star b
    let v (x : R.toPiece) : ℍ[ℝ] := star (a x) * T.left x * b
    obtain ⟨H, hH⟩ := h.exists_isUnitHomotopy (fun x => u x * star (T.left x))
      (hm (hm (hm has T.contMDiff_right) contMDiff_const) (hst T.contMDiff_left))
      (fun x => by simp [u, ha1, hb1, T.norm_left, T.norm_right])
      fun g x => by simp only [u, haG, T.left_smul, T.right_smul]
    have hB (i j) : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun x => reflection (p x) i j := by
      simp only [reflection_apply]
      exact contMDiff_const.sub (contMDiff_const.mul ((hp.contMDiff i).mul (hp.contMDiff j)))
    let P (q : ℝ × R.toPiece) : Matrix (Fin 4) (Fin 4) ℝ :=
      reflection (p q.2) * T.path q * reflection (p q.2) * pairTurn (H q) 1
    have hP0 (q) : (P q).det ≠ 0 := by
      simp only [P, Matrix.det_mul, det_pairTurn, det_reflection (hp.sum_sq _), hH.norm_eq]
      simpa using T.det_ne_zero q
    have hP1 (x) : P (0, x) = 1 := by
      simp [P, T.path_zero, hH.apply_zero, reflection_mul_self (hp.sum_sq x)]
    have hPG (g : Fin 2 → ℤˣ) (t x) : P (t, g • x) = P (t, x) := by
      simp only [P, hp.smul, T.path_smul, hH.smul_eq]
    have hv1 (x) : ‖v x‖ = 1 := by simp [v, ha1, hb1, T.norm_left]
    have hvG (g : Fin 2 → ℤˣ) (x) : v (g • x) = v x := by simp only [v, haG, T.left_smul]
    have hPv (x) : P (1, x) * pairTurn (T.left x) (v x) =
        reflection (p x) * T.matrix x * reflection (Pi.single 2 1) := by
      have h1 : reflection (p x) * pairTurn (T.left x) (T.right x) * reflection (Pi.single 2 1) =
          pairTurn (u x) (v x) := by
        rw [hpa, ← hb, reflection_mul_pairTurn_mul_reflection (ha1 x) hb1]
      have h2 : pairTurn (H (1, x)) 1 * pairTurn (T.left x) (v x) = pairTurn (u x) (v x) := by
        rw [← pairTurn_mul, hH.apply_one, mul_assoc, star_mul_self_of_norm_eq_one (T.norm_left x),
          mul_one, one_mul]
      simp only [P, SpinTurn.matrix]
      rw [mul_assoc _ (pairTurn _ _), h2, ← h1]
      simp only [← mul_assoc]
      rw [mul_assoc _ (reflection (p x)) (reflection (p x)), reflection_mul_self (hp.sum_sq x),
        mul_one]
    have hd (i x) : mfderiv (𝓡 4) (𝓡 4) (ringMirror m ∘ τ) x
        (reflectedFrame R.toPiece.frame p i x) = ∑ j, (P (1, x) * pairTurn (T.left x) (v x)) i j •
          (smoothRing.piece m).frame j (ringMirror m (τ x)) := by
      rw [hPv]
      exact mfderiv_ringMirror_comp h.isPart.contMDiff (hT · x) i
    exact ⟨{
      left := T.left
      right := v
      path := P
      contMDiff_left := T.contMDiff_left
      contMDiff_right := hm (hm (hst has) T.contMDiff_left) contMDiff_const
      contMDiff_path := fun i j q => contMDiffAt_mul_apply (contMDiffAt_mul_apply
        (contMDiffAt_mul_apply (fun i j => ((hB i j).comp contMDiff_snd) q)
          fun i j => T.contMDiff_path i j q) fun i j => ((hB i j).comp contMDiff_snd) q)
            (contMDiffAt_pairTurn (hH.contMDiff q) contMDiffAt_const) i j
      norm_left := T.norm_left
      norm_right := hv1
      det_ne_zero := hP0
      left_smul := T.left_smul
      right_smul := hvG
      path_smul := hPG
      path_zero := hP1 }, hd, hs⟩
  ringHeight_le x := ((congrArg ringHeight (base_ringMirror (τ x))).trans
    (ringHeight_mirrorPoint _)).trans_le (h.ringHeight_le x)
  isCompact_closure := by
    have h1 := h.isCompact_closure.image (contMDiff_ringMirror (m := m)).continuous
    exact h1.of_isClosed_subset isClosed_closure (closure_minimal (range_subset_iff.2 fun x =>
      mem_image_of_mem _ (subset_closure ⟨x, rfl⟩)) h1.isClosed)
  exists_isUnitHomotopy u hu hu1 huG := by
    obtain ⟨H, hH⟩ := h.exists_isUnitHomotopy u hu hu1 huG
    exact ⟨H, hH.contMDiff, hH.norm_eq, hH.smul_eq, hH.apply_zero, hH.apply_one⟩

/-- The half and the time on its neck do not change with the rotations along the ring and with its
reflection. -/
def IsRingSymmetric (R : TwistedHalf f A c) (τ : R.toPiece → smoothRing.piece m) : Prop :=
  ∀ x y, ‖(smoothRing.base m y).1‖ = ‖(smoothRing.base m (τ x)).1‖ →
    (smoothRing.base m y).2 = (smoothRing.base m (τ x)).2 ∨
      (smoothRing.base m y).2 = -conj (smoothRing.base m (τ x)).2 →
    ∃ z, τ z = y ∧ R.neckTime z = R.neckTime x

/-- **The mirror image of a half** in the covering of the ring is on the other side of the neck. -/
theorem IsRingHalf.exists_mirror (h : R.IsRingHalf (smoothRing.base m) τ)
    (hs : R.IsRingSymmetric τ) : ∃ (L : TwistedHalf f A c) (σ : L.toPiece → smoothRing.piece m),
      L.IsRingHalf (smoothRing.base m) σ ∧
      (∀ t y, σ (L.neck (t, y)) = ringMirror m (τ ((R.later 1).neck (t, y)))) ∧
      ∀ s, σ '' {x | L.neckTime x < s} = τ '' {x | (R.later 1).neckTime x < s} := by
  obtain ⟨p, hp⟩ := R.exists_isTimeField_of_ring h.isPart fun x y _ h1 h2 => by
    obtain ⟨z, hz, hz'⟩ := hs x (τ y) h1 (.inl h2)
    rwa [h.isPart.injective hz] at hz'
  refine ⟨R.reflect h.card_eq hp, ringMirror m ∘ τ, h.reflect hp, fun _ _ => rfl, fun s => ?_⟩
  have key (x : R.toPiece) : ∃ z, τ z = ringMirror m (τ x) ∧
      (R.later 1).neckTime z = (R.later 1).neckTime x := by
    obtain ⟨z, hz, hz'⟩ := hs x (ringMirror m (τ x)) (by rw [base_ringMirror]; rfl)
      (.inr (by rw [base_ringMirror]; rfl))
    exact ⟨z, hz, congrArg (fun t => lateTime (t - (1 : ℝ≥0))) hz'⟩
  refine Subset.antisymm (fun y ⟨x, hx, hy⟩ => ?_) fun y ⟨x, hx, hy⟩ => ?_
  · obtain ⟨z, hz, hz'⟩ := key x
    exact ⟨z, hz'.trans_lt hx, hz.trans hy⟩
  · obtain ⟨z, hz, hz'⟩ := key x
    obtain ⟨g, hg⟩ : ∃ g : Fin 2 → ℤˣ, g • ringMirror m (τ z) = τ x :=
      IsLabelling.base_eq_iff.1 (show smoothRing.base m _ = smoothRing.base m _ by simp [hz])
    refine ⟨(g • z : R.toPiece), ((R.later 1).isNeckTimeFunction.smul g z).trans_lt
      (hz'.trans_lt hx), ?_⟩
    show ringMirror m (τ (g • z)) = y
    rw [h.isPart.map_smul, ringMirror_smul, hg, hy]

end TwistedHalf

end FurtherProofs.PropertyP
