/-
The product of the line and a closed three-manifold, as a half of a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.StretchedNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineExhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Half
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateTime
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CoverPiece
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SheetsCylinder

/-!
# Tubes

The product of the line and a closed three-manifold `N` has two ends.  Together they are a half
cylinder over two copies of `N`.  So the product is a half of a twisted space.

## Main definitions

* `FurtherProofs.PropertyP.lineEndTime`: the time on both ends.
* `FurtherProofs.PropertyP.TwistedHalf.IsLine c R τ j`: the half `R` is the product of the line
  with a three-manifold.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.exists_isProductEnd_line`: the end.
* `FurtherProofs.PropertyP.TwistedHalf.exists_isLine`: the half.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The time on both ends of the line. -/
def lineEndTime (t : ℝ) : ℝ := lateTime t + lateTime (-t) + 1

theorem contDiff_lineEndTime : ContDiff ℝ ∞ lineEndTime :=
  (contDiff_lateTime.add (contDiff_lateTime.comp contDiff_neg)).add contDiff_const

theorem abs_deriv_lineEndTime_le (t : ℝ) : |deriv lineEndTime t| ≤ 1 := by
  have h1 := (hasDerivAt_lateTime (-t)).comp t (hasDerivAt_neg t)
  rw [show deriv lineEndTime t = _ from (((hasDerivAt_lateTime t).add h1).add_const 1).deriv]
  have h2 := Real.smoothTransition.nonneg (t / 2)
  have h3 := Real.smoothTransition.le_one (t / 2)
  have h4 := Real.smoothTransition.nonneg (-t / 2)
  have h5 := Real.smoothTransition.le_one (-t / 2)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem lineEndTime_abs (t : ℝ) : lineEndTime |t| = lineEndTime t := by
  rcases abs_choice t with h | h <;> rw [h]
  rw [lineEndTime, neg_neg, lineEndTime, add_comm (lateTime (-t))]

theorem lineEndTime_eq {t : ℝ} (h : 2 ≤ |t|) : lineEndTime t = |t| - 2 := by
  rw [← lineEndTime_abs, lineEndTime, lateTime_of_ge h, lateTime_of_nonpos (by linarith)]
  ring

theorem lineEndTime_pos_iff {t : ℝ} : 0 < lineEndTime t ↔ 2 < |t| := by
  rw [← lineEndTime_abs, lineEndTime, lateTime_of_nonpos (neg_nonpos.2 (abs_nonneg t)),
    neg_add_cancel_right, lateTime_pos_iff]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem IsProductPart.isCylinderMap {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] {G : Type*} [Group G] [MulAction G N] [MulAction G M]
    {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {S : Set ℝ}
    {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
    (h : IsProductPart G f e S τ R j) : IsCylinderMap I J G S j where
  contMDiffOn := h.contMDiffOn.mono fun p hp => h.mem_source hp
  bijective_mfderiv p hp := ((isLocalDiffeomorphAt_of_symm_contMDiffOn j h.contMDiffOn
    h.contMDiffOn_symm (h.mem_source hp)).mfderivToContinuousLinearEquiv (by simp)).bijective
  injOn := j.injOn.mono fun p hp => h.mem_source hp
  smul := h.smul

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {G : Type} [Group G] [MulAction G N] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {A : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M}

/-- The rotations of the frame on both ends of a tube. -/
def lineEndTurn (A : N → Matrix (Fin 4) (Fin 4) ℝ) (y : Sheets ℤˣ N) : Matrix (Fin 4) (Fin 4) ℝ :=
  (((Sheets.index y : ℤˣ) : ℤ) : ℝ) • A (Sheets.proj y)

/-- Functions on the slices of a tube have bounded derivatives. -/
theorem IsProductPart.exists_norm_frameDeriv_le_line [CompactSpace N]
    (h : IsProductPart G f e univ τ A j) (hf : IsLocalFrameOn J E' ∞ f univ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {v : N → V} (hv : ContMDiff J 𝓘(ℝ, V) ∞ v) {w : M → V}
    (hw : ContMDiff I 𝓘(ℝ, V) ∞ w) (hwv : ∀ p, w (j p) = v p.2) :
    ∃ K : ℝ, ∀ k x, ‖frameDeriv e k w x‖ ≤ K := by
  have hD : ∀ k, Continuous fun y => ∑ i : Fin 3, A y i.succ k • frameDeriv f i v y := fun k =>
    continuous_finsetSum _ fun i _ => (h.contMDiff_turn i.succ k).continuous.smul
      (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hf i).continuous hv (by simp))
  choose K hK using fun k => isCompact_univ.exists_bound_of_continuousOn (hD k).continuousOn
  refine ⟨∑ k, |K k|, fun k x => ?_⟩
  obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
  have h1 := h.frameDeriv_comp (p := (τ x, y)) (mem_univ _) (hw.mdifferentiableAt (by simp)) k
  have h2 : frameDeriv (turnedFrame f A) k (fun p => v p.2) (τ x, y) =
      ∑ i, A y i k • frameDeriv (cylinderFrame f) i (fun p => v p.2) (τ x, y) := by
    unfold frameDeriv turnedFrame
    rw [map_sum]
    simp only [map_smul]
    rfl
  simp only [hwv] at h1
  rw [hy, h2, Fin.sum_univ_succ] at h1
  simp only [frameDeriv_cylinderFrame_comp_snd hv, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply,
    smul_zero, zero_add] at h1
  rw [← h1]
  exact (hK k y (mem_univ _)).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |K k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)))

omit [IsManifold J ∞ N] in
/-- The time on both ends of a tube. -/
theorem IsProductPart.isNeckTimeFunction_line (h : IsProductPart G f e univ τ A j) :
    IsNeckTimeFunction G e fun x => lineEndTime (τ x) where
  contMDiff := contDiff_lineEndTime.comp_contMDiff h.contMDiff_time
  smul g x := by rw [h.time_smul_line]
  abs_frameDeriv_le i x := by
    obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
    rw [← hy, h.frameDeriv_comp_time contDiff_lineEndTime, abs_mul]
    exact mul_le_one₀ (abs_deriv_lineEndTime_le _) (abs_nonneg _) (entry_norm_bound_of_unitary
      (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem y)).1 0 i)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M] [J.Boundaryless]
  [Nonempty N]

/-- **Both ends of a tube** are one end. -/
theorem IsProductPart.exists_isProductEnd_line (h : IsProductPart G f e univ τ A j) :
    ∃ k : OpenPartialHomeomorph (ℝ × Sheets ℤˣ N) M,
      IsProductEnd G (fun i y => -sheetsFrame id f i y) e (fun x => lineEndTime (τ x))
        (fun y => -lineEndTurn A y) k ∧
      ∀ (a : ℤˣ) t y, k (t, Sheets.mk a y) = j (-((a : ℤ) : ℝ) * (t + 2), y) := by
  have hε : ∀ a : ℤˣ, ((a : ℤ) : ℝ) = 1 ∨ ((a : ℤ) : ℝ) = -1 := fun a => by
    rcases Int.units_eq_one_or a with rfl | rfl <;> simp
  have hε0 : ∀ a : ℤˣ, -((a : ℤ) : ℝ) ≠ 0 := fun a => by
    rcases hε a with h1 | h1 <;> rw [h1] <;> norm_num
  let θ : ℤˣ → ℝ → ℝ := fun a t => -((a : ℤ) : ℝ) * (t + 2)
  have hθ : ∀ a t, HasDerivAt (θ a) (-((a : ℤ) : ℝ)) t := fun a t =>
    (((hasDerivAt_id t).add_const 2).const_mul (-((a : ℤ) : ℝ))).congr_deriv (mul_one _)
  have hθt : ∀ a t, 0 < t → lineEndTime (θ a t) = t := fun a t ht => by
    have h1 : |θ a t| = t + 2 := by
      rw [abs_mul, abs_neg, abs_of_pos (add_pos ht two_pos)]
      rcases hε a with h1 | h1 <;> simp [h1]
    rw [lineEndTime_eq (by linarith), h1, add_sub_cancel_right]
  have h0 := h.isCylinderMap
  have h1 : ∀ a, IsCylinderMap I J G (Ioi 0) fun p : ℝ × N => j (θ a p.1, p.2) := fun a =>
    (h0.comp_time (θ := θ a) isOpen_univ (contDiff_const.mul (contDiff_id.add contDiff_const))
      (fun t => by rw [(hθ a t).deriv]; exact hε0 a)
      fun s t hst => add_right_cancel (mul_left_cancel₀ (hε0 a) hst)).mono fun t _ => mem_univ _
  have h2 := IsCylinderMap.sheets h1 isOpen_Ioi fun a b p q hp hq hpq => by
    have hp : 0 < p.1 := hp
    have hq : 0 < q.1 := hq
    have h2 : -((a : ℤ) : ℝ) * (p.1 + 2) = -((b : ℤ) : ℝ) * (q.1 + 2) := by
      have h3 := congrArg τ hpq
      rwa [h.height _ (mem_univ _), h.height _ (mem_univ _)] at h3
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
    · rfl
    · norm_num at h2
      linarith
    · norm_num at h2
      linarith
    · rfl
  obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := h2.exists_chart isOpen_Ioi
  refine ⟨k, IsProductPart.isProductEnd ⟨hk1, ?_, hk4, hk5, fun i l => ?_, fun y => ?_,
    fun p i hp => ?_, fun p hp => ?_, fun g t y ht => ?_⟩, fun a t y => hk3 _⟩
  · rw [hk2]
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      show 0 < lineEndTime (τ (j (θ (Sheets.index p.2) p.1, Sheets.proj p.2)))
      rw [h.height _ (mem_univ _), hθt _ _ hp]
      exact hp
    · have h3 : 2 < |τ x| := lineEndTime_pos_iff.1 hx
      obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
      rcases lt_abs.1 h3 with h4 | h4
      · exact ⟨(τ x - 2, Sheets.mk (-1) y), sub_pos.2 h4,
          by simpa [Sheets.index, Sheets.proj, Sheets.mk, θ] using hy⟩
      · exact ⟨(-τ x - 2, Sheets.mk 1 y), sub_pos.2 h4,
          by simpa [Sheets.index, Sheets.proj, Sheets.mk, θ] using hy⟩
  · intro y
    have h3 : ContMDiffAt J 𝓘(ℝ) ∞ (fun z : Sheets ℤˣ N =>
        -(((Sheets.index y : ℤˣ) : ℤ) : ℝ) * A (Sheets.proj z) i l) y :=
      contMDiffAt_const.mul (((h.contMDiff_turn i l).comp
        Sheets.isLocalDiffeomorph_proj.contMDiff) y)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(Sheets.isOpen_index (N := N) (Sheets.index y)).mem_nhds rfl] with z hz
    have h4 : Sheets.index z = Sheets.index y := hz
    rw [Matrix.neg_apply, lineEndTurn, h4, Matrix.smul_apply, smul_eq_mul, neg_mul]
  · have h3 := h.turn_mem (Sheets.proj y)
    rcases hε (Sheets.index y) with h4 | h4 <;> rw [lineEndTurn, h4]
    · rw [one_smul]
      exact neg_mem_specialOrthogonalGroup h3
    · rwa [neg_smul, one_smul, neg_neg]
  · have h3 : (fun (i : Fin 3) (y : Sheets ℤˣ N) => -sheetsFrame id f i y) =
        sheetsFrame (fun a => -a) f := by
      funext i y
      rw [sheetsFrame, sheetsFrame, ← neg_smul]
      simp
    have h4 := IsCylinderMap.mfderiv_sheets (f := f) (ε := fun a => -a) h1 isOpen_Ioi hp i
    rw [h3, show (k : ℝ × Sheets ℤˣ N → M) = _ from funext hk3]
    refine h4.trans ?_
    rw [(h0.hasMFDerivAt_comp_time isOpen_univ (hθ (Sheets.index p.2) p.1) (mem_univ _)).mfderiv]
    have h5 : ((ContinuousLinearMap.toSpanSingleton ℝ
        (-(((Sheets.index p.2 : ℤˣ) : ℤ) : ℝ))).prodMap
        (ContinuousLinearMap.id ℝ E')) (cylinderFrame (fun i y =>
          (((-Sheets.index p.2 : ℤˣ) : ℤ) : ℝ) • f i y) i (p.1, Sheets.proj p.2)) =
        -(((Sheets.index p.2 : ℤˣ) : ℤ) : ℝ) • (cylinderFrame f i
          (θ (Sheets.index p.2) p.1, Sheets.proj p.2) : ℝ × E') := by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Prod.ext (mul_comm _ _) (smul_zero _).symm
      · refine Prod.ext ((zero_mul _).trans (mul_zero _).symm) ?_
        exact congrArg (· • (f i (Sheets.proj p.2) : E')) (by simp :
          (((-Sheets.index p.2 : ℤˣ) : ℤ) : ℝ) = -(((Sheets.index p.2 : ℤˣ) : ℤ) : ℝ))
    refine (congrArg (mfderiv (𝓘(ℝ, ℝ).prod J) I j
      (θ (Sheets.index p.2) p.1, Sheets.proj p.2)) h5).trans ?_
    rw [map_smul, h.mfderiv_eq _ _ (mem_univ _), Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, Matrix.neg_apply, lineEndTurn, Matrix.smul_apply, smul_eq_mul, neg_mul]
  · rw [hk3]
    exact (congrArg lineEndTime (h.height _ (mem_univ _))).trans (hθt _ _ hp)
  · rw [hk3, hk3]
    exact h2.smul g t y ht

omit [Nonempty N] in
/-- **The product of the line with a three-manifold**, with a turned frame, is a piece. -/
theorem exists_isProductPart_line [T2Space N] [SigmaCompactSpace N] {q : G → ℍ[ℝ]}
    (hE : Module.finrank ℝ E' = 3) (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist f q)
    (hA : ∀ i k, ContMDiff J 𝓘(ℝ) ∞ fun y => A y i k)
    (hA' : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ (g : G) y, A (g • y) = A y) :
    ∃ (X : Piece G q) (τ : X → ℝ) (j : OpenPartialHomeomorph (ℝ × N) X),
      IsProductPart G f X.frame univ τ A j := by
  let _ : MulAction G (ℝ × N) :=
    { smul := fun g p => (p.1, g • p.2)
      one_smul := fun p => Prod.ext rfl (one_smul G p.2)
      mul_smul := fun g g' p => Prod.ext rfl (mul_smul g g' p.2) }
  have h1 : IsProductPart G f (turnedFrame f A) univ Prod.fst A
      (OpenPartialHomeomorph.refl (ℝ × N)) :=
    { source_eq := univ_prod_univ.symm
      target_eq := rfl
      contMDiffOn := contMDiff_id.contMDiffOn
      contMDiffOn_symm := contMDiff_id.contMDiffOn
      contMDiff_turn := hA
      turn_mem := hA'
      mfderiv_eq := fun p i _ => (DFunLike.congr_fun
        (mfderiv_id (I := 𝓘(ℝ, ℝ).prod J)) _).trans (cylinderFrame_eq_sum hA' i p)
      height := fun _ _ => rfl
      smul := fun _ _ _ _ => rfl }
  obtain ⟨X, d, hd, hd'⟩ := exists_piece (I := 𝓘(ℝ, ℝ).prod J) (M := ℝ × N) (by simp [hE])
    (isLocalFrameOn_turnedFrame hf hA hA') (h1.isTwist ht hAg)
  refine ⟨X, fun x => (d.symm x).1, d.toHomeomorph.toOpenPartialHomeomorph, univ_prod_univ.symm,
    rfl, d.contMDiff.contMDiffOn, d.symm.contMDiff.contMDiffOn, hA, hA', fun p i _ => ?_,
    fun p _ => ?_, fun g t y _ => hd g (t, y)⟩
  · rw [cylinderFrame_eq_sum hA' i p, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    exact congrArg (A p.2 i k • ·) (hd' k p)
  · exact congrArg Prod.fst (d.symm_apply_apply p)

variable [MulAction (Fin 2 → ℤˣ) N] {c : N → ℍ[ℝ]}

variable (c) in
/-- The half `R` is the product of the line with `N`, with the coordinates `j` and the time `τ`. -/
structure TwistedHalf.IsLine (R : TwistedHalf (fun i y => -sheetsFrame id f i y)
    (fun y => -lineEndTurn A y) fun y => c (Sheets.proj y)) (τ : R.toPiece → ℝ)
    (j : OpenPartialHomeomorph (ℝ × N) R.toPiece) : Prop where
  isProductPart : IsProductPart (Fin 2 → ℤˣ) f R.toPiece.frame univ τ A j
  card_eq : R.card = 0
  neckTime_eq (x : R.toPiece) : R.neckTime x = lineEndTime (τ x)
  neck_mk (a : ℤˣ) (t : ℝ) (y : N) : R.neck (t, Sheets.mk a y) = j (-((a : ℤ) : ℝ) * (t + 2), y)
  complexField_eq (p : ℝ × N) : R.complexField (j p) = c p.2

/-- **Tubes are halves** of twisted spaces. -/
theorem TwistedHalf.exists_isLine [CompactSpace N] [T2Space N] (hE : Module.finrank ℝ E' = 3)
    (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist f pairTwist)
    (hA : ∀ i k, ContMDiff J 𝓘(ℝ) ∞ fun y => A y i k)
    (hA' : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) (hc : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ c)
    (hc' : ∀ y, c y * c y = -1) (hcg : ∀ (g : Fin 2 → ℤˣ) y, c (g • y) = c y) :
    ∃ (R : TwistedHalf (fun i y => -sheetsFrame id f i y) (fun y => -lineEndTurn A y)
      fun y => c (Sheets.proj y)) (τ : R.toPiece → ℝ)
      (j : OpenPartialHomeomorph (ℝ × N) R.toPiece), R.IsLine c τ j := by
  obtain ⟨X, τ, j, h⟩ := exists_isProductPart_line hE hf ht hA hA' hAg
  obtain ⟨k, hk, hkj⟩ := h.exists_isProductEnd_line
  have h1 : ∀ p, j.symm (j p) = p := fun p => j.left_inv (h.mem_source (mem_univ _))
  have h2 : ∀ x, ∃ p, j p = x := fun x => ⟨_, j.right_inv (h.target_eq.superset (mem_univ _))⟩
  have hs : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => c (j.symm x).2 := by
    have h3 := h.contMDiffOn_symm
    rw [show j.target = univ from h.target_eq.trans (eq_univ_of_forall fun x => mem_univ _),
      contMDiffOn_univ] at h3
    exact hc.comp (contMDiff_snd.comp h3)
  let R : TwistedHalf (fun i y => -sheetsFrame id f i y) (fun y => -lineEndTurn A y)
      fun y => c (Sheets.proj y) :=
    { toPiece := X
      time := fun _ => -1
      card := 0
      ends := fun k => k.elim0
      neckTime := fun x => lineEndTime (τ x)
      neck := k
      complexField := fun x => c (j.symm x).2
      isProductEnd := hk
      isNeckTimeFunction := h.isNeckTimeFunction_line
      contMDiff_time := contMDiff_const
      time_smul := fun _ _ => rfl
      time_toFun := fun k => k.elim0
      exists_toFun_eq := fun x hx => by linarith
      eq_of_toFun_eq := fun k => k.elim0
      time_eq_of_neckTime := fun _ _ => rfl
      neckTime_eq_of_time := fun x hx => by linarith
      isCompact_le := fun r => by
        have h3 : IsCompact (j '' (Icc (-(|r| + 2)) (|r| + 2) ×ˢ (univ : Set N))) :=
          (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
            (j.continuousOn.mono fun p _ => h.mem_source (mem_univ _))
        refine h3.of_isClosed_subset (isClosed_const.inter (isClosed_le
          h.isNeckTimeFunction_line.contMDiff.continuous continuous_const)) fun x hx => ?_
        obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
        refine ⟨(τ x, y), ⟨abs_le.1 (le_of_not_gt fun h4 => ?_), mem_univ _⟩, hy⟩
        have h5 : lineEndTime (τ x) ≤ r := hx.2
        rw [lineEndTime_eq (by linarith [abs_nonneg r])] at h5
        linarith [le_abs_self r]
      contMDiff_complexField := hs
      complexField_mul_self := fun x => hc' _
      complexField_smul := fun g x => by
        obtain ⟨p, rfl⟩ := h2 x
        rw [← h.smul g p.1 p.2 (mem_univ _), h1, h1, hcg]
      complexField_neck := fun t y _ => by
        obtain ⟨a, y, rfl⟩ : ∃ a z, Sheets.mk a z = y := ⟨_, _, Sheets.mk_index_proj y⟩
        rw [hkj, h1]
        rfl
      exists_bound := h.exists_norm_frameDeriv_le_line hf hc hs fun p => by rw [h1]
      exists_leftCommutator_eq_zero := ⟨0, fun x hx => by linarith⟩ }
  exact ⟨R, τ, j, h, rfl, fun _ => rfl, hkj, fun p => congrArg (fun p => c p.2) (h1 p)⟩

end FurtherProofs.PropertyP
