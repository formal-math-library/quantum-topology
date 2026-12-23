/-
One turn of the middle lane of a switch against the exchange of the two outer ones.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.BraidPeel
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Exchange

/-!
# The turn of a switch

An odd triple sheet goes to its mirror under the half turn of the disc.  Extended to a supported
family of the shell, the half turn leaves next to the outer sphere a braid, which has the
permutation that exchanges the lanes `-1` and `1` and so does not change the value.  The fields
follow with exchanged turns at the outer lanes and one turn more at the middle one.

## Main results

* `Lasagna.TwistModel.cabledValue_halfTurn`: the mirrored sheet has the value of the sheet.
* `Lasagna.TwistModel.turnLaw`: **exchanging the outer lanes of the switch turns the middle one**.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {A : Theory.{v} R N}
  {T : Knot.Tube L} {k k' : (Fin m → ℕ) × (Fin m → ℕ)} {J : Type}

/-- A diagram of sheets split at the radius `ρ₀`. -/
theorem IsPieces.split {P : J → Piece m}
    {D : Diagram (fun _ : Unit => cable T k) (cable T k')} (hD : IsPieces T P D) (ρ₀ : ℝ) :
    let lo := fun j => {q ∈ window (P j).fn | 2 - ‖q.1‖ ≤ ρ₀}
    let hi := fun j => {q ∈ window (P j).fn | 2 - ‖q.1‖ ∈ Icc ρ₀ 1}
    let ψ := fun j => sheetMap T (P j).idx (P j).dir (P j).coord
    D.surface.carrier = (⋃ j, ψ j '' (lift '' lo j)) ∪ (⋃ j, ψ j '' (lift '' hi j)) ∧
      D.surface.frames =
        (⋃ j, Prod.map (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (ψ j))
            (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (ψ j)) '' levelFrames (P j).fn (lo j)) ∪
          (⋃ j, Prod.map (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (ψ j))
            (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (ψ j)) '' levelFrames (P j).fn (hi j)) ∧
      D.surface.normal =
        (⋃ j, (P j).fieldAt T '' lo j) ∪ (⋃ j, (P j).fieldAt T '' hi j) := by
  intro lo hi ψ
  have hw : ∀ j, window (P j).fn = lo j ∪ hi j := fun j => by
    ext q
    refine ⟨fun hq => ?_, fun h => h.elim And.left And.left⟩
    rcases le_total (2 - ‖q.1‖) ρ₀ with h | h
    · exact Or.inl ⟨hq, h⟩
    · exact Or.inr ⟨hq, h, by linarith [(windowFun_nonneg_iff.1 hq.2).1]⟩
  have hlf : ∀ (G : Slice → ℝ) (s t : Set Slice),
      levelFrames G (s ∪ t) = levelFrames G s ∪ levelFrames G t := fun G s t => by
    ext
    simp only [levelFrames, mem_union, mem_ofPred_eq, or_and_right, exists_or]
  refine ⟨?_, ?_, ?_⟩
  · rw [hD.2.1, ← iUnion_union_distrib]
    exact iUnion_congr fun j => by rw [Piece.points, hw, image_union, image_union]
  · rw [hD.2.2.1, ← iUnion_union_distrib]
    exact iUnion_congr fun j => by rw [Piece.frames, hw, hlf, image_union]
  · rw [hD.2.2.2, ← iUnion_union_distrib]
    exact iUnion_congr fun j => by rw [Piece.normal, hw, image_union]

/-- Next to the outer sphere the field before the half turn is explicit. -/
theorem halfField_of_le {Φ : ℂ → ℂ} {F : Slice → ℂ × ℂ}
    (hF : ∀ y : Slice, ‖y.1‖ ^ 2 ≤ 1043 / 1000 → F y = ((0 : ℂ), laneField Φ y.2)) {y : Slice}
    (h : ‖y.1‖ ^ 2 ≤ 1043 / 1000) :
    halfField Φ F y = ((0 : ℂ), halfLaneField Φ (turnShare (‖y.1‖ ^ 2)) y.2) := by
  rw [halfField]
  split_ifs with h'
  · rfl
  · exact (halfField_eq_flipField hF (by linarith) h).symm

variable {a : Strand k} {Φ : ℂ → ℂ}

/-- **The mirrored sheet has the value of the sheet.** -/
theorem cabledValue_halfTurn (hΦ : IsPairChart a Φ) {H : Slice → ℝ} (hH : IsTriple H)
    (ho : IsOdd H) {F : Slice → ℂ × ℂ} (hFs : ContDiff ℝ ∞ F)
    (hFlow : ∀ y : Slice, ‖y.1‖ ^ 2 ≤ 1043 / 1000 → F y = ((0 : ℂ), laneField Φ y.2))
    (hFt : IsTransverse (tripleFn H) F)
    (hFt' : IsTransverse (tripleFn (mirrorFn H)) (halfField Φ F))
    {D D' : Diagram (fun _ : Unit => cable T k) (cable T (addPair k a.1))}
    (hD : IsPieces T (triplePieces a Φ (mirrorFn H) (halfField Φ F) 0) D)
    (hD' : IsPieces T (triplePieces a Φ H F 0) D') (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    cabledValue A D (fun _ => d) (fun _ => v) = cabledValue A D' (fun _ => d) (fun _ => v) := by
  obtain ⟨σ, hσ⟩ := exists_exchangePerm a
  set P := triplePieces a Φ (mirrorFn H) (halfField Φ F) 0 with hPdef
  set P' := triplePieces a Φ H F 0 with hP'def
  have hP : ∀ j, (P j).IsValid := isValid_triplePieces hΦ hH.mirror
    (contDiff_halfField hΦ.contDiff hΦ.det_ne hFs hFlow) hFt' 0
  have hP' : ∀ j, (P' j).IsValid := isValid_triplePieces hΦ hH hFs hFt 0
  set O : Set (ℂ × ℂ) := {p | 1 < ‖p.1‖ ∧ ‖p.1‖ < 3 / 2}
  have hOd : O ⊆ radialDomain := fun p hp =>
    ⟨fun e => by have := hp.1; rw [show p.1 = 0 from e, norm_zero] at this; linarith,
      by linarith [hp.2]⟩
  obtain ⟨G, hG, hGψ⟩ := exists_sheetFamily (T := T) (i := a.1) a.direction_eq hΦ.contDiff
    hΦ.injective hΦ.det_ne ((isOpen_lt continuous_const continuous_fst.norm).inter
      (isOpen_lt continuous_fst.norm continuous_const)) hOd isSupportedFamily_halfTurn
  set ψ := sheetMap T a.1 a.direction Φ with hψ
  have hOim : ∀ x ∈ ψ '' O, 1 / 2 < ‖x‖ ∧ ‖x‖ < 1 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hψ, norm_sheetMap a.direction_eq (show ‖p.1‖ ≤ 2 by linarith [hp.2])]
    exact ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hG1 : Manifold.IsSupportedFamily (ball 0 1) G :=
    hG.mono fun x hx => mem_ball_zero_iff.2 (hOim x hx).2
  obtain ⟨C, hC, -⟩ := (isBallIsotopy_of_supportedFamily hG1).exists_image_diagram 1 D
  have hCb : IsHalfBall (C.ball ()) := fun p hp => by
    rw [hC.1 () p hp, hD.1 p hp]
    refine hG.eq_of_notMem 1 fun h => ?_
    have h' := (hOim _ h).1
    rw [norm_smul] at h'
    norm_num at h'
    linarith [mem_closedBall_zero_iff.1 hp]
  rw [← cabledValue_eq_of_isImageUnder hG1 hC]
  -- the family in the coordinates
  have hGd : Differentiable ℝ (G 1) := (hG.contDiff 1).differentiable (by simp)
  have hchain : ∀ p ∈ radialDomain, G 1 (ψ p) = ψ (halfTurn 1 p) ∧ ∀ X,
      fderiv ℝ (G 1) (ψ p) (fderiv ℝ ψ p X) =
        fderiv ℝ ψ (halfTurn 1 p) (fderiv ℝ (halfTurn 1) p X) := fun p hp => by
    refine ⟨(hGψ 1 p hp).self_of_nhds, fun X => ?_⟩
    have h := (hGψ 1 p hp).fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (hGd _)
        ((contDiffAt_sheetMap a.direction_eq hΦ.contDiff hp).differentiableAt (by simp)),
      fderiv_comp _ ((contDiffAt_sheetMap a.direction_eq hΦ.contDiff
        (show halfTurn 1 p ∈ radialDomain from ⟨hp.1, hp.2⟩)).differentiableAt (by simp))
        ((isSupportedFamily_halfTurn.contDiff 1).differentiable (by simp) _)] at h
    exact DFunLike.congr_fun h X
  -- it stands still about the other strands
  have hstill : ∀ (c : {c : Strand k // c ≠ a}) (p : ℂ × ℂ), p ∈ radialDomain → p.2 = 0 →
      G 1 =ᶠ[𝓝 (sheetMap T c.1.1 c.1.direction (fun z => c.1.point + z) p)] id :=
    fun c p hp h0 => by
    obtain ⟨K, hK, hKO, hid⟩ := hG.2.2.2
    have hfar : sheetMap T c.1.1 c.1.direction (fun z => c.1.point + z) p ∉ K := fun h => by
      obtain ⟨p', hp', e⟩ := hKO h
      obtain ⟨hi, hq⟩ := (radialTube_eq_iff T a.1
        (spin_mem_radialDomain a.direction_eq (hOd hp') (Φ p'.2))
        (spin_mem_radialDomain c.1.direction_eq hp (c.1.point + p.2))).1 e
      have h2 : Φ p'.2 = c.1.point + p.2 := congrArg Prod.snd hq
      rw [h0, add_zero] at h2
      exact hΦ.ne_point _ c.1 hi.symm c.2 h2
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hfar] with y hy
    exact hid 1 y hy
  -- the part up to the radius `49/50`
  let lo : (Option {c : Strand k // c ≠ a} → Piece m) → Option {c : Strand k // c ≠ a} → Set Slice :=
    fun Q j => {q ∈ window (Q j).fn | 2 - ‖q.1‖ ≤ 49 / 50}
  let ψs : Option {c : Strand k // c ≠ a} → ℂ × ℂ → EuclideanSpace ℝ (Fin 4) :=
    fun j => sheetMap T (P' j).idx (P' j).dir (P' j).coord
  have hlou : ∀ Q j, ∀ q ∈ lo Q j, 104 / 100 ≤ ‖q.1‖ ^ 2 := fun Q j q hq => by
    nlinarith [hq.2, norm_nonneg q.1]
  have hlo : ∀ j,
      G 1 '' (sheetMap T (P j).idx (P j).dir (P j).coord '' (lift '' lo P j)) =
        ψs j '' (lift '' lo P' j) ∧
      Prod.map (tangentMap (𝓡 4) (𝓡 4) (G 1)) (tangentMap (𝓡 4) (𝓡 4) (G 1)) ''
          (Prod.map (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T (P j).idx (P j).dir (P j).coord))
            (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T (P j).idx (P j).dir (P j).coord)) ''
              levelFrames (P j).fn (lo P j)) =
        Prod.map (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (ψs j))
          (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (ψs j)) '' levelFrames (P' j).fn (lo P' j) ∧
      tangentMap (𝓡 4) (𝓡 4) (G 1) '' ((P j).fieldAt T '' lo P j) =
        (P' j).fieldAt T '' lo P' j := by
    intro j
    match j with
    | some c =>
      have hfix : ∀ q ∈ window (strandPiece c.1 0).fn, ∀ X, fderiv ℝ (G 1)
          (sheetMap T c.1.1 c.1.direction (fun z => c.1.point + z) (lift q)) X = X ∧
          G 1 (sheetMap T c.1.1 c.1.direction (fun z => c.1.point + z) (lift q)) =
            sheetMap T c.1.1 c.1.direction (fun z => c.1.point + z) (lift q) := fun q hq X => by
        have h := hstill c (lift q) (lift_mem_radialDomain hq)
          (by simp [lift_apply, show q.2 = 0 from hq.1])
        exact ⟨by rw [h.fderiv_eq, fderiv_id]; rfl, h.self_of_nhds⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [image_image]
        exact image_congr (by rintro _ ⟨q, hq, rfl⟩; exact (hfix q hq.1 0).2)
      · rw [image_image]
        refine image_congr ?_
        rintro _ ⟨q, u, w, hq, -, -, -, -, rfl⟩
        simp only [Prod.map_apply, liftVec, tangentMap, mfderiv_eq_fderiv]
        exact Prod.ext (Bundle.TotalSpace.ext (hfix q hq.1 0).2 (heq_of_eq (hfix q hq.1 _).1))
          (Bundle.TotalSpace.ext (hfix q hq.1 0).2 (heq_of_eq (hfix q hq.1 _).1))
      · rw [image_image]
        refine image_congr fun q hq => ?_
        simp only [Piece.fieldAt, tangentMap, mfderiv_eq_fderiv]
        exact Bundle.TotalSpace.ext (hfix q hq.1 0).2 (heq_of_eq (hfix q hq.1 _).1)
    | none =>
      have hfw : ∀ q ∈ lo P none, flipPoint q ∈ lo P' none ∧
          G 1 (ψ (lift q)) = ψ (lift (flipPoint q)) := fun q hq => by
        obtain ⟨h1, h2, -, h4, -⟩ := hH.flip_window ho (hlou P none q hq) hq.1
        exact ⟨⟨h1, (h2.symm ▸ hq.2 :)⟩,
          ((hchain _ (lift_mem_radialDomain hq.1)).1).trans (congrArg ψ h4)⟩
      have hbw : ∀ q ∈ lo P' none, ∃ p ∈ lo P none, flipPoint p = q ∧ ∀ u w,
          fderiv ℝ (tripleFn H) q u = 0 → fderiv ℝ (tripleFn H) q w = 0 →
          (∀ n, 0 < fderiv ℝ (tripleFn H) q n → 0 < sliceDet n u w) →
          ∃ u' w', fderiv ℝ (tripleFn (mirrorFn H)) p u' = 0 ∧
            fderiv ℝ (tripleFn (mirrorFn H)) p w' = 0 ∧
            (∀ n, 0 < fderiv ℝ (tripleFn (mirrorFn H)) p n → 0 < sliceDet n u' w') ∧
            flipVec p u' = u ∧ flipVec p w' = w := fun q hq => by
        obtain ⟨h1, h2, h3, -, -, h6, h7⟩ := hH.mirror.flip_window ho.mirror
          (hlou P' none q hq) (by rw [mirrorFn_mirrorFn]; exact hq.1)
        rw [mirrorFn_mirrorFn] at h6 h7
        exact ⟨flipPoint q, ⟨h1, (h2.symm ▸ hq.2 :)⟩, h3, fun u w hu hw hpos =>
          ⟨flipVec q u, flipVec q w, (h6 u hu).1, (h6 w hw).1, h7 u w hpos hu hw,
            (h6 u hu).2.1, (h6 w hw).2.1⟩⟩
      have hvec : ∀ q ∈ lo P none, ∀ u, fderiv ℝ (tripleFn (mirrorFn H)) q u = 0 →
          tangentMap (𝓡 4) (𝓡 4) (G 1) (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ψ (liftVec q u)) =
            tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ψ (liftVec (flipPoint q) (flipVec q u)) :=
        fun q hq u hu => by
        obtain ⟨-, -, -, h4, -, h6, -⟩ := hH.flip_window ho (hlou P none q hq) hq.1
        simp only [liftVec, tangentMap, mfderiv_eq_fderiv]
        refine Bundle.TotalSpace.ext (hfw q hq).2 (heq_of_eq ?_)
        show fderiv ℝ (G 1) (ψ (lift q)) (fderiv ℝ ψ (lift q) (lift u)) = _
        rw [(hchain _ (lift_mem_radialDomain hq.1)).2, h4, (h6 u hu).2.2]
        rfl
      have hfield : ∀ q ∈ lo P none, tangentMap (𝓡 4) (𝓡 4) (G 1) ((P none).fieldAt T q) =
          (P' none).fieldAt T (flipPoint q) := fun q hq => by
        obtain ⟨-, -, -, h4, h5, -⟩ := hH.flip_window ho (hlou P none q hq) hq.1
        simp only [Piece.fieldAt, tangentMap, mfderiv_eq_fderiv]
        refine Bundle.TotalSpace.ext (hfw q hq).2 (heq_of_eq ?_)
        show fderiv ℝ (G 1) (ψ (lift q)) (fderiv ℝ ψ (lift q) (halfField Φ F q)) =
          fderiv ℝ ψ (lift (flipPoint q)) (F (flipPoint q))
        rw [(hchain _ (lift_mem_radialDomain hq.1)).2, h4, h5,
          halfField, if_neg (not_lt.2 (hlou P none q hq)), flipField]
        simp [turnUnit_ne_zero]
      refine ⟨Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩
      · rintro _ ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
        exact ⟨_, mem_image_of_mem _ (hfw q hq).1, ((hfw q hq).2).symm⟩
      · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        obtain ⟨p, hp, rfl, -⟩ := hbw q hq
        exact ⟨_, mem_image_of_mem _ (mem_image_of_mem _ hp), (hfw p hp).2⟩
      · rintro _ ⟨_, ⟨_, ⟨q, u, w, hq, -, hu, hw, hpos, rfl⟩, rfl⟩, rfl⟩
        obtain ⟨-, -, -, -, -, h6, h7⟩ := hH.flip_window ho (hlou P none q hq) hq.1
        exact ⟨_, ⟨flipPoint q, flipVec q u, flipVec q w, (hfw q hq).1, (hfw q hq).1.1.1,
          (h6 u hu).1, (h6 w hw).1, h7 u w hpos hu hw, rfl⟩,
          (Prod.ext (hvec q hq u hu) (hvec q hq w hw)).symm⟩
      · rintro _ ⟨_, ⟨q, u, w, hq, -, hu, hw, hpos, rfl⟩, rfl⟩
        obtain ⟨p, hp, rfl, hb⟩ := hbw q hq
        obtain ⟨u', w', hu', hw', hpos', rfl, rfl⟩ := hb u w hu hw hpos
        exact ⟨_, mem_image_of_mem _ ⟨p, u', w', hp, hp.1.1, hu', hw', hpos', rfl⟩,
          Prod.ext (hvec p hp u' hu') (hvec p hp w' hw')⟩
      · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨_, (hfw q hq).1, (hfield q hq).symm⟩
      · rintro _ ⟨q, hq, rfl⟩
        obtain ⟨p, hp, rfl, -⟩ := hbw q hq
        exact ⟨_, mem_image_of_mem _ hp, hfield p hp⟩
  -- the part from the radius `49/50` on
  have hshift : ∀ c : {c : Strand k // c ≠ a}, ContDiff ℝ ∞ fun z : ℂ => c.1.point + z :=
    fun _ => contDiff_const.add contDiff_id
  obtain ⟨hmem', hidx', hflat'⟩ := outer_lanes hΦ hH F
  obtain ⟨hmem, hidx, hflat⟩ := outer_lanes hΦ hH.mirror (halfField Φ F)
  have hJ : Icc (49 / 50 : ℝ) 1 ⊆ Icc (1 / 2) 1 := Icc_subset_Icc_left (by norm_num)
  have hsq : ∀ r ∈ Icc (49 / 50 : ℝ) 1, ∀ w : ℂ, ‖w‖ = 2 - r →
      ‖w‖ ^ 2 ≤ 1043 / 1000 ∧ ‖w‖ ^ 2 < 21 / 20 := fun r hr w hw => by
    rw [hw]
    constructor <;> nlinarith [hr.1, hr.2]
  have hthree : ∀ e, (outerLane a e).1 = none →
      (outerLane a e).2 = -1 ∨ (outerLane a e).2 = 0 ∨ (outerLane a e).2 = 1 := fun e he => by
    have h : (P' none).fn ((1 : ℂ), (outerLane a e).2) = 0 :=
      (hmem' none _ (by norm_num)).2 ⟨e, Prod.ext he rfl⟩
    exact ((hH.low_zero (q := ((1 : ℂ), (outerLane a e).2)) (by norm_num)).1).1 h
  obtain ⟨hc', hf', hn'⟩ := image_lanes (T := T) (lane := outerLane a) hP' hJ
    (fun r hr j q hq => hmem' j q (hsq r hr _ hq).2) hidx'
    (fun e r hr w hw => hflat' e w (hsq r hr w hw).2) (R := id) differentiable_id
    (γ := fun (e : Strand (addPair k a.1)) _ => e.point) (V := fun _ _ => Complex.I)
    (fun _ => contDiff_const)
    (fun e r _ => Eventually.of_forall fun s t => by
      rw [id, coord_triplePieces, laneCoord_outerLane hΦ])
    (fun e r hr t => by
      rw [fderiv_id, ContinuousLinearMap.id_apply]
      have hr0 : 0 < r := by linarith [hr.1]
      have hu : ‖(shellArg r (-(P' (outerLane a e).1).dir * t))‖ ^ 2 ≤ 1043 / 1000 :=
        (hsq r hr _ (norm_shellArg (by linarith [hr.2]) _)).1
      rcases outerLane_cases a e with ⟨hl, he⟩ | ⟨c, hl, he⟩
      · rw [hl, show (P' none).field (lanePoint r (P' none).dir t (outerLane a e).2) =
          ((0 : ℂ), laneField Φ (outerLane a e).2) from hFlow _ (by rw [hl] at hu; exact hu), he]
        refine (fderiv_sheetMap_shellArg (i := a.1) a.direction_eq hΦ.contDiff hr0
          (by linarith [hr.2]) t ((outerLane a e).2 : ℂ) _).trans ?_
        rw [laneField_apply Φ (hthree e hl), fderiv_laneVec hΦ.det_ne,
          ← laneCoord_outerLane hΦ e, hl]
        rfl
      · rw [hl, show (P' (some c)).field (lanePoint r (P' (some c)).dir t 0) =
          ((0 : ℂ), Complex.I) from Prod.ext rfl (by simp [hP'def, triplePieces, strandPiece,
            turnVec]), he]
        refine (fderiv_sheetMap_shellArg (i := c.1.1) c.1.direction_eq
          (hshift c) hr0 (by linarith [hr.2]) t ((0 : ℝ) : ℂ) _).trans ?_
        rw [fderiv_strand_coord, ← laneCoord_outerLane hΦ e, hl]
        simp [laneCoord])
  simp only [image_id', id_eq, tangentMap_id, Prod.map_id] at hc' hf' hn'
  have hdir : ∀ e : Strand (addPair k a.1), (σ.onStrands e).direction = e.direction := fun e => by
    obtain ⟨i, x | x⟩ := e <;> rfl
  obtain ⟨hc, hf, hn⟩ := image_lanes (T := T) (lane := fun e => outerLane a (σ.onStrands e)) hP hJ
    (fun r hr j q hq => (hmem j q (hsq r hr _ hq).2).trans
      ⟨fun ⟨e, he⟩ => ⟨σ.onStrands.symm e, by simpa using he⟩, fun ⟨e, he⟩ => ⟨_, he⟩⟩)
    (fun e => (hidx _).trans rfl)
    (fun e r hr w hw => by
      have h := hflat (σ.onStrands e) w (hsq r hr w hw).2
      rwa [hdir] at h)
    hGd (γ := exchangeBraid a Φ) (V := fun _ _ => Complex.I) (contDiff_exchangeBraid hΦ)
    (fun e r hr => by
      filter_upwards [Ioo_mem_nhds (show (9 / 10 : ℝ) < r by linarith [hr.1])
        (show r < 11 / 10 by linarith [hr.2])] with s hs t
      rw [hσ, coord_triplePieces, exchangeBraid]
      have hs2 : s < 2 := by linarith [hs.2]
      have hs0 : 0 < s := by linarith [hs.1]
      rcases outerLane_cases a e with ⟨hl, he⟩ | ⟨c, hl, he⟩
      · rw [hl, he]
        simp only [laneCoord]
        have h5 : ‖((shellArg s (-a.direction * t), ((-(outerLane a e).2 : ℝ) : ℂ)) : ℂ × ℂ).2‖ ≤
            5 := by
          rcases hthree e hl with h | h | h <;> norm_num [h]
        rw [← sheetMap_shellArg a.direction_eq hs2 (Ψ := Φ), ← hψ,
          (hchain _ (shellArg_mem_radialDomain hs0 hs2 _ _)).1,
          (halfTurn_one_eventuallyEq h5).eq_of_nhds]
        simp only [norm_shellArg hs2.le, turnShare_eq_exchangeShare hs.1.le hs.2.le, hψ]
        rw [sheetMap_shellArg a.direction_eq hs2]
        congr 4
        push_cast
        ring
      · rw [hl, he]
        simp only [laneCoord, neg_zero, Complex.ofReal_zero, mul_zero, add_zero]
        have h := (hstill c (shellArg s (-c.1.direction * t), 0)
          (shellArg_mem_radialDomain hs0 hs2 _ _) rfl).self_of_nhds
        rwa [sheetMap_shellArg c.1.direction_eq hs2, add_zero] at h)
    (fun e r hr t => by
      have hr0 : 0 < r := by linarith [hr.1]
      have hr2 : r < 2 := by linarith [hr.2]
      rw [hσ]
      rcases outerLane_cases a e with ⟨hl, he⟩ | ⟨c, hl, he⟩
      · rw [hl]
        show fderiv ℝ (G 1) (ψ (shellArg r (-a.direction * t), ((-(outerLane a e).2 : ℝ) : ℂ)))
          (fderiv ℝ ψ (shellArg r (-a.direction * t), ((-(outerLane a e).2 : ℝ) : ℂ))
            (halfField Φ F (lanePoint r a.direction t (-(outerLane a e).2)))) = _
        rw [halfField_of_le hFlow (hsq r hr _ (norm_lanePoint hr2.le _ _ _)).1,
          show turnShare (‖(lanePoint r a.direction t (-(outerLane a e).2)).1‖ ^ 2) =
              exchangeShare r by
            rw [norm_lanePoint hr2.le, turnShare_eq_exchangeShare (by linarith [hr.1])
              (by linarith [hr.2])],
          show (lanePoint r a.direction t (-(outerLane a e).2)).2 = -(outerLane a e).2 from rfl]
        have h5 : ‖((shellArg r (-a.direction * t), ((-(outerLane a e).2 : ℝ) : ℂ)) : ℂ × ℂ).2‖ ≤
            5 := by
          rcases hthree e hl with h | h | h <;> norm_num [h]
        rw [(hchain _ (shellArg_mem_radialDomain hr0 hr2 _ _)).2, fderiv_halfTurn_snd h5,
          (halfTurn_one_eventuallyEq h5).eq_of_nhds, norm_shellArg hr2.le,
          turnShare_eq_exchangeShare (by linarith [hr.1]) (by linarith [hr.2]), hψ,
          fderiv_sheetMap_shellArg a.direction_eq hΦ.contDiff hr0 hr2, halfLaneField_apply,
          fderiv_halfTurnVec hΦ.det_ne, exchangeBraid, hl, he]
        · simp only [laneCoord, Complex.ofReal_neg, neg_mul, mul_neg]
        · rcases hthree e hl with h | h | h <;> norm_num [h]
      · rw [hl]
        show fderiv ℝ (G 1) (sheetMap T c.1.1 c.1.direction (fun z => c.1.point + z)
            (shellArg r (-c.1.direction * t), ((-0 : ℝ) : ℂ)))
          (fderiv ℝ (sheetMap T c.1.1 c.1.direction fun z => c.1.point + z)
            (shellArg r (-c.1.direction * t), ((-0 : ℝ) : ℂ))
            ((0 : ℂ), turnVec ((0 : Strand k → ℤ) c.1) _)) = _
        rw [(hstill c (shellArg r (-c.1.direction * t), ((-0 : ℝ) : ℂ))
            (shellArg_mem_radialDomain hr0 hr2 _ _) (by simp)).fderiv_eq, fderiv_id,
          ContinuousLinearMap.id_apply, fderiv_sheetMap_shellArg c.1.direction_eq
            (hshift c) hr0 hr2, exchangeBraid, hl, he, fderiv_strand_coord]
        simp [laneCoord, turnVec])
  obtain ⟨hsc, hsf, hsn⟩ := hD.split (49 / 50)
  obtain ⟨hsc', hsf', hsn'⟩ := hD'.split (49 / 50)
  refine cabledValue_eq_of_peel (isBraidPath_exchange hΦ hσ) (ρ₀ := 49 / 50) (ρ₁ := 982 / 1000)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (fun e r hr => exchangeBraid_of_le hΦ e hr) hD'.1 hCb (fun x hx => ?_) (fun p hp => ?_)
    (fun q hq => ?_) (hsc'.trans (congrArg _ hc')) (hsf'.trans (congrArg _ hf'))
    (hsn'.trans (congrArg _ hn')) ?_ ?_ ?_ d v
  · obtain ⟨j, _, ⟨q, hq, rfl⟩, rfl⟩ := mem_iUnion.1 hx
    rw [(hP' j).norm_of_mem_window hq.1]
    exact hq.2
  · obtain ⟨j, _, ⟨q, u, w, hq, -, -, -, -, rfl⟩, rfl⟩ := mem_iUnion.1 hp
    simp only [Prod.map_apply, tangentMap, liftVec]
    rw [(hP' j).norm_of_mem_window hq.1]
    exact ⟨hq.2, hq.2⟩
  · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hq
    simp only [Piece.fieldAt, tangentMap]
    rw [(hP' j).norm_of_mem_window hp.1]
    exact hp.2
  · rw [← hC.2.1, hsc, image_union, hc, image_iUnion]
    exact congrArg (· ∪ _) (iUnion_congr fun j => (hlo j).1)
  · rw [← hC.2.2.1, hsf, image_union, hf, image_iUnion]
    exact congrArg (· ∪ _) (iUnion_congr fun j => (hlo j).2.1)
  · rw [← hC.2.2.2, hsn, image_union, hn, image_iUnion]
    exact congrArg (· ∪ _) (iUnion_congr fun j => (hlo j).2.2)

/-- **Exchanging the outer lanes of the switch turns the middle one once.** -/
theorem turnLaw (A : Theory.{v} R N) (T : Knot.Tube L) : TurnLaw A T := by
  intro k a Φ hΦ
  obtain ⟨δ, hδ⟩ := exists_halfAngle hΦ.contDiff hΦ.det_ne
  refine ⟨δ, -1, -δ, Or.inr (by ring), fun p q r s D D' hD hD' d v => ?_⟩
  set H := switchForm with hHdef
  have hH : IsTriple H := isTriple_switchForm
  have ho : IsOdd H := isOdd_cubicSheet
  set F := wideField Φ H p (s + δ) (r + -1) (q + -δ) with hFdef
  have hFs : ContDiff ℝ ∞ F := hH.contDiff_wideField Φ _ _ _ _
  have hFlow : ∀ y : Slice, ‖y.1‖ ^ 2 ≤ 1043 / 1000 → F y = ((0 : ℂ), laneField Φ y.2) :=
    fun y h => wideField_of_le h
  have hFe : ∀ y : Slice, windowFun y = 0 → F y = ((0 : ℂ), laneField Φ y.2) :=
    fun y h => wideField_edge h
  have hFa := hH.hasAngle_wideField hΦ.det_ne p (s + δ) (r + -1) (q + -δ)
  obtain ⟨θ, hθ, hθe⟩ := hδ H hH ho p (s + δ) (r + -1) (q + -δ)
  rw [show q + -δ + δ = q by ring, show r + -1 + 1 = r by ring,
    show s + δ - δ = s by ring] at hθe
  obtain ⟨D₂, hD₂⟩ := exists_triple (T := T) hΦ hH 0 hFs hFa.isTransverse fun y _ h => hFe y h
  obtain ⟨D₃, hD₃⟩ := exists_triple (T := T) hΦ hH.mirror 0
    (contDiff_halfField hΦ.contDiff hΦ.det_ne hFs hFlow) hθ.isTransverse
    fun y _ h => halfField_edge hFe h
  have hN : ∀ {H' : Slice → ℝ}, IsTriple H' → ∀ p q r s : ℤ,
      ∀ j, (triplePieces a Φ H' (tripleField Φ H' p q r s) 0 j).IsValid := fun hH' p q r s =>
    isValid_triplePieces hΦ hH' (hH'.contDiff_tripleField Φ p q r s)
      (hH'.hasAngle_tripleField hΦ.det_ne p q r s).isTransverse 0
  obtain ⟨D₄, hD₄⟩ := exists_triple (T := T) hΦ hH.mirror 0
    (hH.mirror.contDiff_tripleField Φ p q r s)
    (hH.mirror.hasAngle_tripleField hΦ.det_ne p q r s).isTransverse
    fun y _ h => tripleField_edge p q r s h
  -- the switch and its mirror
  have e₁ : cabledValue A D (fun _ => d) (fun _ => v) =
      cabledValue A D₄ (fun _ => d) (fun _ => v) :=
    cabledValue_eq_of_forms hΦ (G := fun y => H (turnUnit y.1 * y.2.1, y.2.2))
      (hH.contDiff.comp (((contDiff_turnUnit.comp contDiff_fst).mul
        (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)))
      (fun c => hH.rotate c) (by simp [turnUnit_zero])
      (funext fun y => by simp [turnUnit_one, mirrorFn]) p q r s hD hD₄ d v
  -- equal turns at the edges
  have e₂ : cabledValue A D₃ (fun _ => d) (fun _ => v) =
      cabledValue A D₄ (fun _ => d) (fun _ => v) := by
    refine cabledValue_eq_of_isIsotopicRel (isIsotopicRel_of_angle (hN hH.mirror p q r s)
      (isValid_triplePieces hΦ hH.mirror (contDiff_halfField hΦ.contDiff hΦ.det_ne hFs hFlow)
        hθ.isTransverse 0) (fun j => by cases j <;> exact ⟨rfl, rfl, rfl, rfl⟩)
      (disjoint_triplePieces hΦ 0) hD₄ hD₃
      (θ := fun j => j.elim (tripleAngle Φ p q r s) fun _ => strandAngle 0)
      (θ' := fun j => j.elim θ fun _ => strandAngle 0) (fun j => ?_) (fun j => ?_)
      fun j y hy hw => ?_) _ _
    · cases j
      exacts [hH.mirror.hasAngle_tripleField hΦ.det_ne p q r s, hasAngle_strandPiece _ _]
    · cases j
      exacts [hθ, hasAngle_strandPiece _ _]
    · cases j
      exacts [⟨(tripleField_edge p q r s hw).trans (halfField_edge hFe hw).symm,
        (hθe y hy hw).symm⟩, ⟨rfl, rfl⟩]
  have e₄ : cabledValue A D₂ (fun _ => d) (fun _ => v) =
      cabledValue A D' (fun _ => d) (fun _ => v) := by
    refine cabledValue_eq_of_isIsotopicRel (isIsotopicRel_of_angle
      (hN hH p (s + δ) (r + -1) (q + -δ)) (isValid_triplePieces hΦ hH hFs hFa.isTransverse 0)
      (fun j => by cases j <;> exact ⟨rfl, rfl, rfl, rfl⟩) (disjoint_triplePieces hΦ 0) hD' hD₂
      (θ := fun j => j.elim (tripleAngle Φ p (s + δ) (r + -1) (q + -δ)) fun _ => strandAngle 0)
      (θ' := fun j => j.elim (tripleAngle Φ p (s + δ) (r + -1) (q + -δ)) fun _ => strandAngle 0)
      (fun j => ?_) (fun j => ?_) fun j y hy hw => ?_) _ _
    · cases j
      exacts [hH.hasAngle_tripleField hΦ.det_ne _ _ _ _, hasAngle_strandPiece _ _]
    · cases j
      exacts [hFa, hasAngle_strandPiece _ _]
    · cases j
      exacts [⟨(tripleField_edge _ _ _ _ hw).trans (hFe y hw).symm, rfl⟩, ⟨rfl, rfl⟩]
  rw [e₁, ← e₂, cabledValue_halfTurn hΦ hH ho hFs hFlow hFa.isTransverse hθ.isTransverse hD₃ hD₂,
    e₄]

end Lasagna.TwistModel

end
