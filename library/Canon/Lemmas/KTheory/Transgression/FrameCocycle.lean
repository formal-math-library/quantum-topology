/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicTopology.CechCohomology.Exponential
import Canon.Lemmas.KTheory.Transgression.FrameAtlas
import Canon.Lemmas.KTheory.Transgression.LocalFrames

/-!
# The connecting map of a bundle of frames

The unitary operators between local frames of a bundle of frames multiply up to scalars, which form
a Čech cocycle with values in `ℂˣ`: the image of the bundle under the connecting map
`H¹(PGL(H)) → H²(GL(1))`.  On a paracompact Hausdorff base there are such frames and operators, and
the scalars have real phases on a refinement.

## Main definitions

* `Supplements.IsFrameCocycle`: the cocycle of scalars of local frames.
* `Supplements.FrameAtlas.scalars`, `Supplements.FrameAtlas.numbers`: the cocycles of an atlas.

## Main results

* `Supplements.FrameAtlas.isExpConnected`: the exponential sequence connects the two.
* `Supplements.IsFrameCocycle.exists_frameAtlas`: every cocycle of scalars is that of an atlas.
* `Supplements.exists_frameAtlas_borelProjection`: atlases of the frames of a twisting.
-/

open CechCohomology Filter KTheory Set TopGSpace TopologicalSpace Topology

noncomputable section

namespace Supplements

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Q Y : Type}
  [TopologicalSpace Q] [TopologicalSpace Y]

/-- Local frames `s i` of a bundle of frames on the members of a cover `U` of its base, the unitary
operators `u i j` between them, and the scalars `z` by which the products of these operators differ.
The cocycle `z` represents the image of the bundle under the connecting map of the sequence
`1 → GL(1) → GL(H) → PGL(H) → 1`. -/
structure IsFrameCocycle (q : C(Q, Y)) (a : C(Q × StrongUnitary H, Q)) (U : (y : Y) → OpenNhdsOf y)
    (s : Y → Y → Q) (u : Y → Y → Y → StrongUnitary H) (z : cocycles Y (Additive ℂˣ) 2) :
    Prop where
  /-- The frames are continuous. -/
  continuousOn_frame : ∀ i, ContinuousOn (s i) (U i)
  /-- They lie over their points. -/
  proj_frame : ∀ {i y}, y ∈ U i → q (s i y) = y
  /-- The operators are continuous. -/
  continuousOn_transition : ∀ i j, ContinuousOn (u i j) (U i ∩ U j)
  /-- They take one frame to the other. -/
  act_transition : ∀ {i j y}, y ∈ U i → y ∈ U j → a (s i y, u i j y) = s j y
  /-- The products of the operators differ by the scalars. -/
  transition_mul : ∀ {i j k y}, y ∈ U i → y ∈ U j → y ∈ U k →
    ((u i j y * u j k y).out : H →L[ℂ] H) =
      ((z.1 ![i, j, k] y).toMul : ℂ) • ((u i k y).out : H →L[ℂ] H)

variable {q : C(Q, Y)} {a : C(Q × StrongUnitary H, Q)} {U : (y : Y) → OpenNhdsOf y}

namespace FrameAtlas

variable [Nontrivial H] (F : FrameAtlas q a fun y => (U y : Set Y))

omit [Nontrivial H] in
/-- The phases are continuous on the overlaps. -/
theorem continuousAt_phase {s : Fin 3 → Y} {y : Y} (hy : ∀ i, y ∈ U (s i)) :
    ContinuousAt (F.phase (s 0) (s 1) (s 2)) y :=
  (F.continuousOn_phase _ _ _).continuousAt
    ((((U _).isOpen.inter (U _).isOpen).inter (U _).isOpen).mem_nhds ⟨⟨hy 0, hy 1⟩, hy 2⟩)

/-- The integers are the coboundary of the phases. -/
theorem coboundary_phase {s : Fin 4 → Y} {y : Y} (hy : ∀ i, y ∈ U (s i)) :
    coboundary (fun s => F.phase (s 0) (s 1) (s 2)) s y = F.number (s 0) (s 1) (s 2) (s 3) y := by
  rw [F.coe_number (hy 0) (hy 1) (hy 2) (hy 3), coboundary_apply_apply, coboundary_apply,
    Fin.sum_univ_four]
  change (-1 : ℤ) ^ 0 • F.phase (s 1) (s 2) (s 3) y + (-1 : ℤ) ^ 1 • F.phase (s 0) (s 2) (s 3) y +
    (-1 : ℤ) ^ 2 • F.phase (s 0) (s 1) (s 3) y + (-1 : ℤ) ^ 3 • F.phase (s 0) (s 1) (s 2) y = _
  norm_num
  ring

/-- The integers are the coboundary of the phases, as complex numbers. -/
theorem coboundary_ofReal_phase {s : Fin 4 → Y} {y : Y} (hy : ∀ i, y ∈ U (s i)) :
    coboundary (fun s y => (F.phase (s 0) (s 1) (s 2) y : ℂ)) s y =
      F.number (s 0) (s 1) (s 2) (s 3) y := by
  have h := congrArg Complex.ofRealHom (F.coboundary_phase hy)
  rw [coboundary_apply_apply] at h ⊢
  refine (map_coboundary Complex.ofRealHom.toAddMonoidHom
    (fun s : Fin 3 → Y => F.phase (s 0) (s 1) (s 2) y) s).symm.trans (h.trans ?_)
  simp

/-- The scalars of an atlas, as a Čech cocycle. -/
def scalars : cocycles Y (Additive ℂˣ) 2 :=
  ⟨fun s y => expHom (F.phase (s 0) (s 1) (s 2) y),
    eventually_overlaps.2 ⟨U, fun _ _ hy => continuous_expHom.continuousAt.comp
      (Complex.continuous_ofReal.continuousAt.comp (F.continuousAt_phase hy))⟩,
    eventually_overlaps.2 ⟨U, fun s y hy => by
      rw [coboundary_apply_apply, ← map_coboundary expHom
        (fun s : Fin 3 → Y => (F.phase (s 0) (s 1) (s 2) y : ℂ)),
        ← coboundary_apply_apply (fun s y => (F.phase (s 0) (s 1) (s 2) y : ℂ)),
        F.coboundary_ofReal_phase hy]
      exact expHom_eq_zero_iff.2 ⟨_, rfl⟩⟩⟩

/-- The integers of an atlas, as a Čech cocycle. -/
def numbers : cocycles Y ℤ 3 :=
  ⟨fun s y => F.number (s 0) (s 1) (s 2) (s 3) y,
    eventually_overlaps.2 ⟨U, fun s y hy =>
      Int.isClosedEmbedding_coe_real.isInducing.continuousAt_iff.2
        ((continuousAt_coboundary (fun _ _ => F.continuousAt_phase) s y hy).congr
          ((eventually_mem hy).mono fun _ hy' => F.coboundary_phase hy'))⟩,
    eventually_overlaps.2 ⟨U, fun s y hy => Int.cast_injective (α := ℝ) (by
      rw [coboundary_apply_apply]
      refine (map_coboundary (Int.castAddHom ℝ)
        (fun s : Fin 4 → Y => F.number (s 0) (s 1) (s 2) (s 3) y) s).trans ?_
      rw [coboundary_congr (c' := fun s => coboundary (fun s => F.phase (s 0) (s 1) (s 2)) s y)
        fun i => (F.coboundary_phase fun j => hy (i.succAbove j)).symm, ← coboundary_apply_apply,
        coboundary_coboundary]
      simp)⟩⟩

/-- **The exponential sequence connects** the scalars of an atlas to its integers. -/
theorem isExpConnected : IsExpConnected (F.scalars : CechCohomology Y (Additive ℂˣ) 2)
    (F.numbers : CechCohomology Y ℤ 3) :=
  ⟨fun s y => F.phase (s 0) (s 1) (s 2) y, F.scalars, F.numbers,
    eventually_overlaps.2 ⟨U, fun _ _ hy =>
      Complex.continuous_ofReal.continuousAt.comp (F.continuousAt_phase hy)⟩,
    .of_forall fun _ => expHom_eq_iff.1 rfl,
    eventually_overlaps.2 ⟨U, fun _ _ hy => F.coboundary_ofReal_phase hy⟩, rfl, rfl⟩

end FrameAtlas

/-- A continuous family of angles has continuous real phases near each point. -/
theorem exists_phase_near {Z : Type*} [TopologicalSpace Z] {θ : Z → UnitAddCircle} {O : Set Z}
    (hO : IsOpen O) (hθ : ContinuousOn θ O) {z : Z} (hz : z ∈ O) :
    ∃ N ∈ 𝓝 z, ∃ r : Z → ℝ, ContinuousOn r N ∧ ∀ y, (r y : UnitAddCircle) = θ y := by
  obtain ⟨r₀, hr₀⟩ := QuotientAddGroup.mk_surjective (θ z)
  have hd : ContinuousOn (fun y => θ y - θ z) O := hθ.sub continuousOn_const
  refine ⟨O ∩ {y | ‖θ y - θ z‖ < 1 / 2}, ?_, fun y => UnitAddCircle.nearLift (θ y - θ z) + r₀,
    fun y hy => ?_, fun y => ?_⟩
  · exact (hd.norm.isOpen_inter_preimage hO isOpen_Iio).mem_nhds ⟨hz, by simp⟩
  · exact (ContinuousAt.comp_continuousWithinAt (f := fun y => θ y - θ z)
      (UnitAddCircle.continuousAt_nearLift hy.2) ((hd y hy.1).mono inter_subset_left)).add
        continuousWithinAt_const
  · rw [AddCircle.coe_add, UnitAddCircle.coe_nearLift]
    exact (congrArg _ hr₀).trans (sub_add_cancel _ _)

namespace IsFrameBundle

variable [Nontrivial H] [T2Space Y] [ParacompactSpace Y]

/-- **Real phases on a refinement**: for local frames on a cover and continuous unitary operators
between them, a refinement has an atlas made of them. -/
theorem exists_frameAtlas_of_transition (h : IsFrameBundle q a) {s : Y → Y → Q}
    {u : Y → Y → Y → StrongUnitary H} (hs : ∀ i, ContinuousOn (s i) (U i))
    (hq : ∀ {i y}, y ∈ U i → q (s i y) = y) (hu : ∀ i j, ContinuousOn (u i j) (U i ∩ U j))
    (hsu : ∀ {i j y}, y ∈ U i → y ∈ U j → a (s i y, u i j y) = s j y) :
    ∃ (t : Y → Y) (V : (y : Y) → OpenNhdsOf y) (F : FrameAtlas q a fun y => (V y : Set Y)),
      (∀ y, (V y : Set Y) ⊆ U (t y)) ∧ ∀ i j, F.transition i j = u (t i) (t j) := by
  obtain ⟨t, V, hV, hQ⟩ := exists_refinement U (k := 3) (fun s N => ∃ r : Y → ℝ, ContinuousOn r N ∧
    ∀ y ∈ N, u (s 0) (s 1) y * u (s 1) (s 2) y = scalar H (r y) * u (s 0) (s 2) y)
    (fun s N N' hN ⟨r, hr, hru⟩ => ⟨r, hr.mono hN, fun y hy => hru y (hN hy)⟩) fun i y hy => by
      let O : Set Y := U (i 0) ∩ U (i 1) ∩ U (i 2)
      have hO : IsOpen O := ((U _).isOpen.inter (U _).isOpen).inter (U _).isOpen
      have hex : ∀ y ∈ O, ∃ θ : ℝ, u (i 0) (i 1) y * u (i 1) (i 2) y =
          scalar H θ * u (i 0) (i 2) y := fun y hy => h.exists_scalar_mul_eq (x := s (i 0) y) (by
        rw [← h.act_mul, hsu hy.1.1 hy.1.2, hsu hy.1.2 hy.2, hsu hy.1.1 hy.2])
      choose! θ hθ using hex
      have hst : ∀ j k (O' : Set Y), O' ⊆ U j ∩ U k → IsStrongOn (fun y => (u j k y).out) O' :=
        fun j k O' hO' => StrongUnitary.continuousOn_iff.1 ((hu j k).mono hO')
      have hθc : ContinuousOn (fun y => (θ y : UnitAddCircle)) O := continuousOn_phase
        ((hst _ _ O inter_subset_left).mul (hst _ _ O fun y hy => ⟨hy.1.2, hy.2⟩))
        (hst _ _ O fun y hy => ⟨hy.1.1, hy.2⟩) hθ
      obtain ⟨N, hN, r, hr, hrθ⟩ := exists_phase_near hO hθc (z := y) ⟨⟨hy 0, hy 1⟩, hy 2⟩
      refine ⟨N ∩ O, inter_mem hN (hO.mem_nhds ⟨⟨hy 0, hy 1⟩, hy 2⟩), r, hr.mono inter_subset_left,
        fun y hy => (hθ y hy.2).trans ?_⟩
      rw [scalar, scalar, hrθ]
  choose! r hr hru using fun (i : Fin 3 → Y) (hi : ∃ y, ∀ j, y ∈ V (i j)) =>
    hQ i _ hi.choose_spec 0
  have hV3 : ∀ {i j k y}, y ∈ V i → y ∈ V j → y ∈ V k → ∃ y, ∀ l, y ∈ V (![i, j, k] l) :=
    fun {i j k y} hi hj hk => ⟨y, fun l => by fin_cases l <;> assumption⟩
  refine ⟨t, V, ⟨fun i => s (t i), fun i j => u (t i) (t j), fun i j k => r ![i, j, k],
    fun i => (hs _).mono (hV i), fun hi => hq (hV _ hi),
    fun i j => (hu _ _).mono (inter_subset_inter (hV i) (hV j)),
    fun hi hj => hsu (hV _ hi) (hV _ hj), fun i j k y hy => ?_, fun hi hj hk => ?_⟩, hV,
    fun _ _ => rfl⟩
  · exact (hr _ (hV3 hy.1.1 hy.1.2 hy.2) y hy.1.1).mono fun y hy => hy.1.1
  · exact hru _ (hV3 hi hj hk) _ hi

/-- **Atlases exist** on a paracompact Hausdorff base when the bundle of frames has local sections
that differ locally by continuous families of unitary operators. -/
theorem exists_frameAtlas (h : IsFrameBundle q a)
    (hs : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∃ s : Y → Q, ContinuousOn s U ∧
      ∀ y' ∈ U, q (s y') = y')
    (hd : ∀ {s s' : Y → Q} {O : Set Y}, IsOpen O → ContinuousOn s O → ContinuousOn s' O →
      (∀ y ∈ O, q (s y) = q (s' y)) → ∀ y ∈ O, ∃ N : Set Y, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧
        ∃ u : Y → StrongUnitary H, ContinuousOn u N ∧ ∀ y' ∈ N, a (s y', u y') = s' y') :
    ∃ V : (y : Y) → OpenNhdsOf y, Nonempty (FrameAtlas q a fun y => (V y : Set Y)) := by
  choose U hU hyU s hsc hqs using hs
  obtain ⟨t, V, hV, hQ⟩ := exists_refinement (fun y => ⟨⟨U y, hU y⟩, hyU y⟩) (k := 2)
    (fun i N => ∃ u : Y → StrongUnitary H, ContinuousOn u N ∧
      ∀ y ∈ N, a (s (i 0) y, u y) = s (i 1) y)
    (fun i N N' hN ⟨u, hu, hsu⟩ => ⟨u, hu.mono hN, fun y hy => hsu y (hN hy)⟩) fun i y hy => by
      obtain ⟨N, hN, hyN, -, u, hu, hsu⟩ := hd ((hU (i 0)).inter (hU (i 1)))
        ((hsc _).mono inter_subset_left) ((hsc _).mono inter_subset_right)
        (fun y hy => (hqs _ _ hy.1).trans (hqs _ _ hy.2).symm) y ⟨hy 0, hy 1⟩
      exact ⟨N, hN.mem_nhds hyN, u, hu, hsu⟩
  choose! u hu hsu using fun (i : Fin 2 → Y) (hi : ∃ y, ∀ j, y ∈ V (i j)) =>
    hQ i _ hi.choose_spec 0
  have hV2 : ∀ {i j y}, y ∈ V i → y ∈ V j → ∃ y, ∀ l, y ∈ V (![i, j] l) :=
    fun {i j y} hi hj => ⟨y, fun l => by fin_cases l <;> assumption⟩
  obtain ⟨-, W, F, -⟩ := h.exists_frameAtlas_of_transition (U := V) (s := fun i => s (t i))
    (u := fun i j => u ![i, j]) (fun i => (hsc _).mono (hV i)) (fun hi => hqs _ _ (hV _ hi))
    (fun i j y hy => (hu _ (hV2 hy.1 hy.2) y hy.1).mono inter_subset_left)
    fun hi hj => hsu _ (hV2 hi hj) _ hi
  exact ⟨W, ⟨F⟩⟩

end IsFrameBundle

/-- The scalar operator with a real phase, as a multiple of an operator. -/
theorem out_scalar_mul (r : ℝ) (u : StrongUnitary H) : ((scalar H r * u).out : H →L[ℂ] H) =
    ((expHom r).toMul : ℂ) • (u.out : H →L[ℂ] H) := by
  refine (coe_phase_mul (r : UnitAddCircle) u.out).trans (congrArg (· • (u.out : H →L[ℂ] H)) ?_)
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  change _ = Complex.exp _
  congr 1
  push_cast
  ring

/-- The frames, operators and scalars of an atlas. -/
theorem FrameAtlas.isFrameCocycle [Nontrivial H] (F : FrameAtlas q a fun y => (U y : Set Y)) :
    IsFrameCocycle q a U F.frame F.transition F.scalars where
  continuousOn_frame := F.continuousOn_frame
  proj_frame := F.proj_frame
  continuousOn_transition := F.continuousOn_transition
  act_transition := F.act_transition
  transition_mul hi hj hk := by
    rw [F.transition_mul hi hj hk, out_scalar_mul]
    rfl

/-- **Every cocycle of scalars is that of an atlas**, up to a coboundary. -/
theorem IsFrameCocycle.exists_frameAtlas [Nontrivial H] [T2Space Y] [ParacompactSpace Y]
    (h : IsFrameBundle q a) {s : Y → Y → Q} {u : Y → Y → Y → StrongUnitary H}
    {z : cocycles Y (Additive ℂˣ) 2} (hz : IsFrameCocycle q a U s u z) :
    ∃ (V : (y : Y) → OpenNhdsOf y) (F : FrameAtlas q a fun y => (V y : Set Y)),
      (F.scalars : CechCohomology Y (Additive ℂˣ) 2) = z := by
  obtain ⟨U₁, hU₁⟩ := eventually_overlaps.1 z.2.1
  obtain ⟨U₂, hU₂⟩ := eventually_overlaps.1 z.2.2
  let W (y : Y) : OpenNhdsOf y := U y ⊓ (U₁ y ⊓ U₂ y)
  have hW : ∀ y, (W y : Set Y) ⊆ U y := fun y => inter_subset_left
  obtain ⟨t, V, F, hV, hF⟩ := h.exists_frameAtlas_of_transition (U := W)
    (fun i => (hz.continuousOn_frame i).mono (hW i)) (fun hi => hz.proj_frame (hW _ hi))
    (fun i j => (hz.continuousOn_transition i j).mono (inter_subset_inter (hW i) (hW j)))
    fun hi hj => hz.act_transition (hW _ hi) (hW _ hj)
  obtain ⟨h₁, h₂, e⟩ := exists_mk_comp_eq (fun y => (W y).isOpen) (c := z.1)
    (fun s y hy => hU₁ s y fun i => (hy i).2.1) (fun s y hy => hU₂ s y fun i => (hy i).2.2)
    (r := id) (fun y => (W y).mem) fun y => hV y (V y).mem
  refine ⟨V, F, Eq.trans ?_ e⟩
  refine QuotientAddGroup.eq_iff_sub_mem.2 ⟨0, fun _ => rfl, .of_forall fun _ => continuousAt_const,
    eventually_overlaps.2 ⟨V, fun i y hy => ?_⟩⟩
  have hy' : ∀ j, y ∈ U (t (i j)) := fun j => hW _ (hV _ (hy j))
  have e₁ := congrArg (fun w : StrongUnitary H => (w.out : H →L[ℂ] H))
    (F.transition_mul (hy 0) (hy 1) (hy 2))
  simp only [hF, out_scalar_mul] at e₁
  have e₂ : ![t (i 0), t (i 1), t (i 2)] = t ∘ i := by
    funext j
    fin_cases j <;> rfl
  have e₃ := e₁.symm.trans (hz.transition_mul (hy' 0) (hy' 1) (hy' 2))
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv' : ((u (t (i 0)) (t (i 2)) y).out : H →L[ℂ] H) v ≠ 0 := fun h => hv (by
    rw [← norm_eq_zero, ← Unitary.norm_map (u (t (i 0)) (t (i 2)) y).out, h, norm_zero])
  have e₄ : F.scalars.1 i y = z.1 (t ∘ i) y := by
    rw [← e₂]
    exact Additive.toMul.injective (Units.ext (smul_left_injective ℂ hv' (congrArg (· v) e₃)))
  rw [map_zero]
  exact sub_eq_zero.2 e₄

/-- **The frames of a twisting have an atlas** over a paracompact Hausdorff Borel construction. -/
theorem exists_frameAtlas_borelProjection {G X P : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [Nontrivial H]
    [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P) {EG : TopGSpace G}
    (hEG : IsUniversalFree G EG)
    [T2Space ((borelConstruction EG).obj (gSpace G X continuous_smul))]
    [ParacompactSpace ((borelConstruction EG).obj (gSpace G X continuous_smul))] :
    ∃ V : (y : (borelConstruction EG).obj (gSpace G X continuous_smul)) → OpenNhdsOf y,
      Nonempty (FrameAtlas (borelProjection τ EG) (borelAct τ EG) fun y => (V y : Set _)) :=
  (isFrameBundle_borelProjection τ hEG).exists_frameAtlas
    (exists_localSection_borelProjection τ hEG)
    fun hO hs hs' h _ hy => exists_borelAct_eq_near τ hEG hO hs hs' h hy

end Supplements
