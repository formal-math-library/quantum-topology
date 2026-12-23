/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PushforwardFromOne
import Canon.Lemmas.FurtherNotions.RepresentationClass.AtOne

/-!
# The push-forward from the identity element of a compact group

Up to homotopy there is one identification of a twisting along a tube with its fibre at the identity
element that is the identity over the origin.  So a class there has at most one push-forward, for
every compact group.  It has one if and only if the twisting has a section of frames near the
identity element.

## Main results

* `KTheory.ConjugationTwisting.tubularPushforward_eq_tubularPushforward`: independence of the tube
  and the identification.
* `KTheory.ConjugationTwisting.IsFibrePushforward.unique`: uniqueness of the push-forward.
* `KTheory.ConjugationTwisting.IsFrameSection.exists_push_eq`: the push-forward through a section of
  frames.
* `KTheory.ConjugationTwisting.IsFrameSection.existsUnique_isFibrePushforward`: existence.
* `KTheory.ConjugationTwisting.existsUnique_isFibrePushforward_trivialTwisting`: the push-forward
  in untwisted `K`-theory.
* `KTheory.ConjugationTwisting.IsFibrePushforward.exists_isFrameSection`: the section of frames
  from a push-forward.
-/

noncomputable section

open Topology Metric Set
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

open CompactOperatorBundle FurtherNotions.RepresentationClass

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
-- Products and conjugations first: the search through the ambient unitary group is slow.
attribute [local instance high] Prod.mulAction Prod.continuousSMul Conjugation.instMulAction
  Conjugation.instContinuousSMulOfIsTopologicalGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {d : ℕ} {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P}

/-- The push-forward of a class at the identity element along a tube. -/
abbrev FibreIso.pushforward
    {j : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d)}
    (κ : FibreIso τ j) (hj : IsOpenEmbedding j.1) (S : SpinorModule G (ThomSpace G d) thomForm)
    (c : (fibreTwisting τ).twistedK) : τ.TwistedKDegree d :=
  τ.tubularPushforward (EquivariantMap.fst :
    EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G)) j hj κ S c

/-- An identification that is the identity over the origin gives a map of twistings that is the
identity there and takes the product with the Thom class to the push-forward. -/
theorem exists_push_eq_tubularPushforward
    {j : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d)}
    (hj : IsOpenEmbedding j.1) (κ : FibreIso τ j)
    (hκ : ∀ p r, r.1 = 0 → ∃ w : unitary (H →L[ℂ] H), (∀ v, (w : H →L[ℂ] H) (κ.tensor v 1) = v) ∧
      (κ.frame p r).1.2 = τ.act p.1.2 w) (S : SpinorModule G (ThomSpace G d) thomForm)
    (c : (fibreTwisting τ).twistedK)
    {w : equivariantK0 ((fibreTwisting τ).prodSpace (ThomSpace G d)).action}
    (hw : ((fibreTwisting τ).prodPairing (ThomSpace G d)).IsProduct c.1 S.thomClass w) :
    ∃ (E : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G)) × ThomSpace G d →
        τ.PullbackFrames (EquivariantMap.fst :
          EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G)))
      (hE : IsBundleMap ((fibreTwisting τ).prodSpace (ThomSpace G d)) (τ.suspension d) j.1 E),
      (∀ p, (E (p, 0)).1.2 = p.1.2) ∧ hE.push hj w = (κ.pushforward hj S c).1 := by
  have hz := κ.existsUnique_isProduct IsHomeomorph.id c.2 S.augmentation_thomClass_eq_zero
  refine hz.exists.elim fun z hz => ?_
  refine (exists_push_eq_pushOpen τ _ S hj κ hw hz).elim fun E h => h.elim fun W h =>
    h.elim fun hE h => ⟨E, hE, fun p => ?_,
      h.2.2.trans (tubularPushforward_eq hj κ S c hz).symm⟩
  refine (hκ p (0, Frame.one) rfl).elim fun u hu => ?_
  have huW : u * W = 1 := Subtype.ext (ContinuousLinearMap.ext fun v => by
    exact (congrArg (u : H →L[ℂ] H) (h.1 v).symm).trans (hu.1 v))
  have h' := congrArg (fun q => τ.act q W) ((h.2.1 p (0, Frame.one)).symm.trans hu.2)
  have hW : star W * W = 1 := Subtype.ext (Unitary.star_mul_self_of_mem W.2)
  simpa only [τ.act_mul, hW, huW, τ.act_one] using h'

/-- **The push-forward of a class at the identity element does not depend on the tube and the
identification**, as long as this is the identity over the origin. -/
theorem tubularPushforward_eq_tubularPushforward
    {j j' : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d)}
    (hj : IsOpenEmbedding j.1) (hj' : IsOpenEmbedding j'.1) (κ : FibreIso τ j) (κ' : FibreIso τ j')
    (hf : ∃ f : AdjointSpace G → ℝ, Continuous f ∧ ∀ y, 0 < f y.2.1 ∧ (j.1 y).2 = y.2.2 ∧
      toMatrix G (j.1 y).1.out = NormedSpace.exp (f y.2.1 • y.2.1.out.out))
    (hf' : ∃ f : AdjointSpace G → ℝ, Continuous f ∧ ∀ y, 0 < f y.2.1 ∧ (j'.1 y).2 = y.2.2 ∧
      toMatrix G (j'.1 y).1.out = NormedSpace.exp (f y.2.1 • y.2.1.out.out))
    (hκ : ∀ p r, r.1 = 0 → ∃ w : unitary (H →L[ℂ] H), (∀ v, (w : H →L[ℂ] H) (κ.tensor v 1) = v) ∧
      (κ.frame p r).1.2 = τ.act p.1.2 w)
    (hκ' : ∀ p r, r.1 = 0 → ∃ w : unitary (H →L[ℂ] H),
      (∀ v, (w : H →L[ℂ] H) (κ'.tensor v 1) = v) ∧ (κ'.frame p r).1.2 = τ.act p.1.2 w)
    (S : SpinorModule G (ThomSpace G d) thomForm) (c : (fibreTwisting τ).twistedK) :
    κ.pushforward hj S c = κ'.pushforward hj' S c := by
  have hw := (((fibreTwisting τ).prodPairing (ThomSpace G d)).existsUnique_isProduct IsHomeomorph.id
    c.2 S.augmentation_thomClass_eq_zero).exists
  refine hw.elim fun w hw => ?_
  refine (exists_push_eq_tubularPushforward hj κ hκ S c hw).elim fun E h => h.elim fun hE h => ?_
  refine (exists_push_eq_tubularPushforward hj' κ' hκ' S c hw).elim fun E' h' =>
    h'.elim fun hE' h' => ?_
  refine Subtype.ext (h.2.symm.trans ((push_eq_push_of_expEmbeddings hw hf hf' hE hE'
    fun F hF hFE => ?_).trans h'.2))
  have hid : IsBundleMap (fibreTwisting τ) (fibreTwisting τ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  refine (hF.push_congr IsOpenEmbedding.id hid IsOpenEmbedding.id (fun p => ?_) c.1).trans
    (push_id hid c.1)
  exact Subtype.ext (Prod.ext (Subsingleton.elim _ _)
    ((h.1 (F p)).symm.trans ((congrArg (fun e => e.1.2) (hFE p)).trans (h'.1 p))))

/-- A representation that has a class at the identity element is continuous. -/
theorem IsFibreClass.continuous {μ : MultiplicationIso τ} {k : ℕ}
    {V : G →* Matrix (Fin k) (Fin k) ℂ} {c : (fibreTwisting τ).twistedK} (h : IsFibreClass μ V c) :
    Continuous V := by
  obtain ⟨q, π, w, W, hπc, hπ, -, -, hW, h⟩ := h
  exact (isClassFor_of_isRepresentationClass hπ hW h).continuous hπc

variable {S : SpinorModule G (ThomSpace G d) thomForm} {c : (fibreTwisting τ).twistedK}
  {x x' : τ.TwistedKDegree d}

/-- **A class at the identity element has at most one push-forward**, for every compact group. -/
theorem IsFibrePushforward.unique (h : IsFibrePushforward S c x)
    (h' : IsFibrePushforward S c x') : x = x' := by
  refine h.elim fun j h => h.elim fun hj h => h.elim fun κ h => ?_
  refine h'.elim fun j' h' => h'.elim fun hj' h' => h'.elim fun κ' h' => ?_
  exact h.2.2.symm.trans ((tubularPushforward_eq_tubularPushforward hj hj' κ κ' h.1 h'.1
    h.2.1 h'.2.1 S c).trans h'.2.2)

section existence

variable {r : ℝ} {p : P} {π : G →* unitary (H →L[ℂ] H)} {s : lieSubmodule G → P}

/-- A section of frames near the unit identifies the twisting along a small tube with its fibre, and
takes products with the Thom class to push-forwards. -/
theorem IsFrameSection.exists_push_eq (hs : IsFrameSection τ r p π s) (hr : 0 < r) {ε : ℝ}
    (hε : 0 < ε) (hεr : ε ≤ r)
    {j : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d)}
    (hj : IsOpenEmbedding j.1)
    (hjv : ∀ y, j.1 y = (Conjugation.mk (expGroup (squeeze ε (liePoint y.2.1))), y.2.2)) :
    ∃ (κ : FibreIso τ j)
      (F : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G × ThomSpace G d)) →
        τ.PullbackFrames (EquivariantMap.fst :
          EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G)))
      (hF : IsBundleMap (τ.pullback (Conjugation.oneMap (FixedPoint G × ThomSpace G d)))
        (τ.suspension d) j.1 F),
      (∀ p r, r.1 = 0 → ∃ w : unitary (H →L[ℂ] H), (∀ v, (w : H →L[ℂ] H) (κ.tensor v 1) = v) ∧
        (κ.frame p r).1.2 = τ.act p.1.2 w) ∧
      (∀ q u, q.1.2 = τ.act p u →
        (F q).1 = (j.1 q.1.1, τ.act (s (squeeze ε (liePoint q.1.1.2.1))) u)) ∧
      ∀ (S : SpinorModule G (ThomSpace G d) thomForm) (c : (fibreTwisting τ).twistedK) {z},
        (constScalar τ (FixedPoint G) (ThomSpace G d)).IsProduct c.1 S.thomClass z →
          (κ.pushforward hj S c).1 = hF.push hj z := by
  let b : EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G) := EquivariantMap.fst
  let a : EquivariantMap G (FixedPoint G × ThomSpace G d) (Conjugation G) :=
    ⟨b.1.comp j.1, fun g y => (congrArg b.1 (j.2 g y)).trans (b.2 g (j.1 y))⟩
  let w : FixedPoint G × ThomSpace G d → lieSubmodule G := fun y => squeeze ε (liePoint y.2.1)
  have hex := hs.exists_bundleMap (b := a) hr
    (⟨ContinuousMap.id _, fun _ _ => rfl⟩ :
      EquivariantMap G (FixedPoint G × ThomSpace G d) (FixedPoint G × ThomSpace G d))
    w (continuous_squeeze.comp (continuous_fst.comp continuous_snd))
    (fun y => (norm_squeeze_lt hε _).trans_le hεr)
    (fun g y => congrArg liePoint (adjointPoint_squeeze_smul ε g y.2.1))
    fun y => congrArg Prod.fst (hjv y)
  refine hex.elim fun F hF => hF.elim fun hF hFv => ?_
  have hb := τ.isBundleMap_frameMap a b j fun _ => rfl
  let ν := constScalar τ (FixedPoint G) (ThomSpace G d)
  let κ : FibreIso τ j := ν.mapTarget hF fun _ => rfl
  refine ⟨κ, _, hb.comp hF, fun q t ht => ⟨1, fun v => one_smul ℂ v, ?_⟩, fun q u hq => ?_,
    fun S c {z} hz => ?_⟩
  · refine (τ.exists_act_eq p q.1.2 ((hs.proj_base hr).trans q.2)).elim fun u hu => ?_
    refine (congrArg Prod.snd (hFv (ν.frame q t) u hu.symm)).trans ?_
    show τ.act (s (w (q.1.1, t.1))) u = τ.act q.1.2 1
    have h0 : w (q.1.1, t.1) = 0 := by
      rw [ht]
      exact (isRadial_squeeze hε).map_zero
    rw [h0, hs.map_zero, hu, τ.act_one]
  · show (j.1 (F q).1.1, (F q).1.2) = _
    rw [hFv q u hq]
    rfl
  · have hpush : τ.pushOpen a b j (fun _ => rfl) hj (hF.push IsOpenEmbedding.id z) =
        (hb.comp hF).push hj z :=
      (τ.pushOpen_eq_push a b j (fun _ => rfl) hj _).trans (hb.push_push hj hF IsOpenEmbedding.id z)
    exact (tubularPushforward_eq hj κ S c
      (hz.mapTarget hF (fun _ => rfl) IsOpenEmbedding.id IsHomeomorph.id)).trans hpush

/-- **Each class at the identity element has a push-forward** if the twisting has a section of
frames near the unit. -/
theorem IsFrameSection.existsUnique_isFibrePushforward (hs : IsFrameSection τ r p π s)
    (hr : 0 < r) (S : SpinorModule G (ThomSpace G d) thomForm) (c : (fibreTwisting τ).twistedK) :
    ∃! x, IsFibrePushforward S c x := by
  refine existsUnique_of_exists_of_unique ?_ fun x x' h h' => h.unique h'
  refine (exists_injOn_expGroup_ball (G := G)).elim fun r₀ h₀ => ?_
  have hε : 0 < min r r₀ := lt_min hr h₀.1
  refine (exists_expEmbedding_of_injOn (d := d) hε
    (h₀.2.mono (Metric.ball_subset_ball (min_le_right _ _)))).elim fun j h => ?_
  exact (hs.exists_push_eq hr hε (min_le_left _ _) h.1 h.2.1).elim fun κ hκ => hκ.elim fun F hκ =>
    hκ.elim fun hF hκ => ⟨_, j, h.1, κ, h.2.2, hκ.1, rfl⟩

/-- The trivial twisting has constant sections of frames. -/
theorem isFrameSection_trivialTwisting (ψ : Frame H) :
    IsFrameSection (trivialTwisting G (Conjugation G) H) r (Conjugation.mk 1, ψ) 1
      fun X => (Conjugation.mk (expGroup X), ψ) where
  continuousOn := (continuous_expGroup.prodMk continuous_const).continuousOn
  proj_eq _ _ := rfl
  map_zero := Prod.ext (congrArg Conjugation.mk (injective_toMatrix
    ((toMatrix_expGroup _).trans NormedSpace.exp_zero))) rfl
  smul_base g := Prod.ext (Conjugation.smul_one_mk g)
    (((trivialProjectiveRep G H).conj_one ψ).trans ψ.act_one.symm)
  smul_eq g X _ := Prod.ext (mk_expGroup_smul g (adjointPoint X)).symm
    (((trivialProjectiveRep G H).conj_one ψ).trans ψ.act_one.symm)

/-- **Each class at the identity element of a compact group has exactly one push-forward in
untwisted `K`-theory.** -/
theorem existsUnique_isFibrePushforward_trivialTwisting
    (S : SpinorModule G (ThomSpace G d) thomForm)
    (c : (fibreTwisting (trivialTwisting G (Conjugation G) H)).twistedK) :
    ∃! x, IsFibrePushforward S c x :=
  (isFrameSection_trivialTwisting Frame.one).existsUnique_isFibrePushforward one_pos S c

end existence

section frames

variable {j : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d)}

/-- Near the unit a tube has coordinates over the exponentials. -/
theorem exists_tubeCoordinates (hj : IsOpenEmbedding j.1)
    (h0 : j.1 (default, 0) = (Conjugation.mk 1, 0)) :
    ∃ r > 0, ∃ v : lieSubmodule G → ThomSpace G d, ContinuousOn v (ball 0 r) ∧ v 0 = 0 ∧
      (∀ X, ‖X‖ < r → j.1 (default, v X) = (Conjugation.mk (expGroup X), 0)) ∧
      ∀ (g : G) X, ‖X‖ < r → v (adjointLinear g X) = g • v X := by
  let m : lieSubmodule G → Suspended G (Conjugation G) d := fun X =>
    (Conjugation.mk (expGroup X), 0)
  have hm : Continuous m := continuous_expGroup.prodMk continuous_const
  have h1 : expGroup (0 : lieSubmodule G) = 1 := injective_toMatrix (by
    rw [toMatrix_expGroup]
    exact (by simp : NormedSpace.exp ((0 : lieSubmodule G) : Matrix n n ℂ) = 1))
  have hm0 : m 0 = j.1 (default, 0) :=
    Eq.trans (b := (Conjugation.mk 1, 0)) (Prod.ext (congrArg Conjugation.mk h1) rfl) h0.symm
  have hball := Metric.mem_nhds_iff.1 ((hj.isOpen_range.preimage hm).mem_nhds
    (show m 0 ∈ range j.1 from ⟨_, hm0.symm⟩))
  obtain ⟨r, hr, hball⟩ := hball
  let i := (hj.toOpenPartialHomeomorph j.1).symm
  have ht : MapsTo m (ball 0 r) (hj.toOpenPartialHomeomorph j.1).target := fun X hX => by
    rw [hj.toOpenPartialHomeomorph_target]
    exact hball hX
  have hi : ∀ X, ‖X‖ < r → j.1 (i (m X)) = m X := fun X hX =>
    (hj.toOpenPartialHomeomorph j.1).right_inv (ht (mem_ball_zero_iff.2 hX))
  have hiv : ∀ X, ‖X‖ < r → j.1 (default, (i (m X)).2) = m X := fun X hX =>
    (congrArg j.1 (Prod.ext (Subsingleton.elim _ _) rfl)).trans (hi X hX)
  have hic : ContinuousOn (fun X => (i (m X)).2) (ball 0 r) :=
    continuous_snd.comp_continuousOn (i.continuousOn.comp hm.continuousOn ht)
  refine ⟨r, hr, fun X => (i (m X)).2, hic, ?_, hiv, fun g X hX => ?_⟩
  · exact congrArg Prod.snd (hj.injective ((hiv 0 (by simpa using hr)).trans hm0))
  · have hg : m (adjointLinear g X) = g • m X :=
      Prod.ext (mk_expGroup_smul g (adjointPoint X)) rfl
    have hX' : ‖adjointLinear g X‖ < r := (norm_liePoint_smul g (adjointPoint X)).trans_lt hX
    refine congrArg Prod.snd (hj.injective ((hiv _ hX').trans (hg.trans ?_)) :
      ((default, (i (m (adjointLinear g X))).2) : FixedPoint G × ThomSpace G d) =
        g • (default, (i (m X)).2))
    rw [j.2, hiv X hX]

set_option synthInstance.maxHeartbeats 100000 in
-- the frames of the pull-backs carry their actions through several layers of products
/-- A map of twistings along a tube gives a section of frames near the unit. -/
theorem exists_isFrameSection_of_isBundleMap (hj : IsOpenEmbedding j.1)
    (h0 : j.1 (default, 0) = (Conjugation.mk 1, 0))
    {E : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G)) × ThomSpace G d →
      τ.PullbackFrames (EquivariantMap.fst :
        EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G))}
    (hE : IsBundleMap ((fibreTwisting τ).prodSpace (ThomSpace G d)) (τ.suspension d) j.1 E)
    (hE0 : ∀ p, (E (p, 0)).1.2 = p.1.2)
    {p : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G))} {π : G →* unitary (H →L[ℂ] H)}
    (hπ : ∀ g, g • p = (fibreTwisting τ).act p (π g)) :
    ∃ r > 0, ∃ s, IsFrameSection τ r p.1.2 π s := by
  refine (exists_tubeCoordinates hj h0).elim fun r hr => hr.2.elim fun v hv => ?_
  have hEv : ∀ X, ‖X‖ < r → (E (p, v X)).1.1 = (Conjugation.mk (expGroup X), 0) := fun X hX =>
    (hE.proj_map (p, v X)).trans (Eq.trans
      (congrArg j.1 (Prod.ext (Subsingleton.elim _ _) rfl)) (hv.2.2.1 X hX))
  refine ⟨r, hr.1, fun X => (E (p, v X)).1.2, ?_, fun X hX => ?_, ?_, fun g => ?_,
    fun g X hX => ?_⟩
  · exact (continuous_snd.comp (continuous_subtype_val.comp hE.continuous_map)).comp_continuousOn
      (continuousOn_const.prodMk hv.1)
  · exact (E (p, v X)).2.symm.trans (congrArg Prod.fst (hEv X hX))
  · show (E (p, v 0)).1.2 = p.1.2
    rw [hv.2.1]
    exact hE0 p
  · exact congrArg (fun q => q.1.2) (hπ g)
  · have h := (hE.map_smul g (p, v X)).symm.trans (Eq.trans (congrArg E
      (show g • (p, v X) = ((fibreTwisting τ).prodSpace (ThomSpace G d)).act
        (p, v (adjointLinear g X)) (π g) from Prod.ext (hπ g) (hv.2.2.2 g X hX).symm))
      (hE.map_act _ _))
    exact congrArg (fun q => q.1.2) h

set_option synthInstance.maxHeartbeats 100000 in
-- the frames of the pull-backs carry their actions through several layers of products
/-- **A push-forward from the identity element gives a section of frames near the unit.** -/
theorem IsFibrePushforward.exists_isFrameSection (h : IsFibrePushforward S c x)
    {p : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G))} {π : G →* unitary (H →L[ℂ] H)}
    (hπ : ∀ g, g • p = (fibreTwisting τ).act p (π g)) :
    ∃ r > 0, ∃ s, IsFrameSection τ r p.1.2 π s := by
  refine h.elim fun j h => h.elim fun hj h => h.elim fun κ h => ?_
  have hw := (((fibreTwisting τ).prodPairing (ThomSpace G d)).existsUnique_isProduct IsHomeomorph.id
    c.2 S.augmentation_thomClass_eq_zero).exists
  refine hw.elim fun w hw => ?_
  refine (exists_push_eq_tubularPushforward hj κ h.2.1 S c hw).elim fun E hE => hE.elim
    fun hE hE' => exists_isFrameSection_of_isBundleMap hj ?_ hE hE'.1 hπ
  refine h.1.elim fun f hf => Prod.ext (injective_toMatrix ((hf.2 _).2.2.trans ?_)) (hf.2 _).2.1
  show NormedSpace.exp (f 0 • (0 : Matrix n n ℂ)) = 1
  rw [smul_zero, NormedSpace.exp_zero]

end frames

end KTheory.ConjugationTwisting

end
