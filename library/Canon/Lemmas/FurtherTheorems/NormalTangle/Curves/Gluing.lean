/-
Gluing families of framed tangles.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Heights
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Gluing families of framed tangles

Two families of framed tangles that agree near a hypersurface may be glued along it.  Gluing in
time shows that isotopy is an equivalence relation.

## Main statements

* `FurtherTheorems.FramedCurves.IsFamily.glue`
* `FurtherTheorems.FramedCurves.isIsotopic_refl`, `FurtherTheorems.FramedCurves.IsIsotopic.symm`,
  `FurtherTheorems.FramedCurves.IsIsotopic.trans`
-/

open Set Filter Topology HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems

section Glue

variable {E ι : Type*} {A B : Set (E × ℝ)} {f f' : E × ℝ → ι → E} {g : E × ℝ → ℝ}

/-- The part of `A` where `g` is not positive and that of `B` where it is not negative. -/
def glueSet (g : E × ℝ → ℝ) (A B : Set (E × ℝ)) : Set (E × ℝ) :=
  {y | y ∈ A ∧ g y ≤ 0 ∨ y ∈ B ∧ 0 ≤ g y}

/-- The frames of the glued family. -/
def glueFrame (g : E × ℝ → ℝ) (f f' : E × ℝ → ι → E) (y : E × ℝ) : ι → E :=
  if g y ≤ 0 then f y else f' y

variable [NormedAddCommGroup E]

/-- Two sets of framed curves agree near the zeros of `g`. -/
def AgreeNear (g : E × ℝ → ℝ) (A B : Set (E × ℝ)) (f f' : E × ℝ → ι → E) : Prop :=
  ∀ y, g y = 0 → ∃ W, IsOpen W ∧ y ∈ W ∧ ∀ z ∈ W, (z ∈ A ↔ z ∈ B) ∧ (z ∈ A → f z = f' z)

theorem AgreeNear.of_nonpos (h : AgreeNear g A B f f') {y : E × ℝ} (hy : g y ≤ 0) :
    (y ∈ glueSet g A B ↔ y ∈ A) ∧ glueFrame g f f' y = f y := by
  refine ⟨⟨fun h' => h'.elim And.left fun h' => ?_, fun h' => .inl ⟨h', hy⟩⟩, if_pos hy⟩
  obtain ⟨W, -, hyW, hW⟩ := h y (hy.antisymm h'.2)
  exact (hW y hyW).1.2 h'.1

theorem AgreeNear.of_nonneg (h : AgreeNear g A B f f') {y : E × ℝ} (hy : 0 ≤ g y) :
    (y ∈ glueSet g A B ↔ y ∈ B) ∧ (y ∈ B → glueFrame g f f' y = f' y) := by
  rcases hy.eq_or_lt with h0 | h0
  · obtain ⟨W, -, hyW, hW⟩ := h y h0.symm
    refine ⟨(h.of_nonpos h0.ge).1.trans (hW y hyW).1, fun h' => (h.of_nonpos h0.ge).2.trans
      ((hW y hyW).2 ((hW y hyW).1.2 h'))⟩
  · exact ⟨⟨fun h' => h'.elim (fun h' => absurd h'.2 (not_le.2 h0)) And.left, fun h' =>
      .inr ⟨h', hy⟩⟩,
      fun _ => if_neg (not_le.2 h0)⟩

theorem isClosed_glueSet (hg : Continuous g) (hA : IsClosed A) (hB : IsClosed B) :
    IsClosed (glueSet g A B) :=
  (hA.inter (isClosed_le hg continuous_const)).union (hB.inter (isClosed_le continuous_const hg))

variable [InnerProductSpace ℝ E]

/-- **Gluing.** -/
theorem isFramedAt_glue (hg : Continuous g) (hA : ∀ y ∈ A, g y ≤ 0 → IsFramedAt A f y)
    (hB : ∀ y ∈ B, 0 ≤ g y → IsFramedAt B f' y) (hAB : AgreeNear g A B f f') {y : E × ℝ}
    (hy : y ∈ glueSet g A B) : IsFramedAt (glueSet g A B) (glueFrame g f f') y := by
  rcases lt_trichotomy (g y) 0 with h | h | h
  · refine (hA y ((hAB.of_nonpos h.le).1.1 hy) h.le).congr
      (W := {z | g z < 0}) (isOpen_lt hg continuous_const) h ?_ fun z hz =>
        (hAB.of_nonpos (le_of_lt hz.2)).2
    ext z
    exact and_congr_left fun hz => (hAB.of_nonpos (le_of_lt hz)).1.symm
  · obtain ⟨W, hW, hyW, hz⟩ := hAB y h
    refine (hA y ((hAB.of_nonpos h.le).1.1 hy) h.le).congr hW hyW ?_ fun z hz' => ?_
    · ext z
      refine and_congr_left fun hzW => ?_
      rcases le_total (g z) 0 with h0 | h0
      exacts [(hAB.of_nonpos h0).1.symm, (hz z hzW).1.trans (hAB.of_nonneg h0).1.symm]
    · rcases le_total (g z) 0 with h0 | h0
      exacts [(hAB.of_nonpos h0).2, ((hAB.of_nonneg h0).2 ((hz z hz'.2).1.1 hz'.1)).trans
        ((hz z hz'.2).2 hz'.1).symm]
  · refine (hB y ((hAB.of_nonneg h.le).1.1 hy) h.le).congr
      (W := {z | 0 < g z}) (isOpen_lt continuous_const hg) h ?_ fun z hz =>
        (hAB.of_nonneg (le_of_lt hz.2)).2 hz.1
    ext z
    exact and_congr_left fun hz => (hAB.of_nonneg (le_of_lt hz)).1.symm

end Glue

namespace FramedCurves

variable {k : ℕ} {a b c d : List Bool} {T T' : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)}
  {f f' : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

open Classical in
/-- The basis at a point of the curves. -/
def frameAt (M : FramedCurves k a b) (x : EuclideanSpace ℝ (Fin (k + 2))) :
    Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) :=
  if h : x ∈ M.carrier then M.framing.frame ⟨x, h⟩ else 0

theorem frameAt_eq (M : FramedCurves k a b) {x : EuclideanSpace ℝ (Fin (k + 2))}
    (h : x ∈ M.carrier) :
    M.frameAt x = M.framing.frame ⟨x, h⟩ := dif_pos h

/-- The points that lie on the curves at all times. -/
def still (M : FramedCurves k a b) : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ) :=
    {y | y.1 ∈ M.carrier}

theorem has_still (M : FramedCurves k a b) (u : ℝ) : Has M.still (fun y => M.frameAt y.1) u M :=
  ⟨fun _ => Iff.rfl, fun _ hx => M.frameAt_eq hx⟩

/-- A framed tangle that does not move. -/
theorem isFamily_still (M : FramedCurves k a b) : IsFamily a b M.still fun y => M.frameAt y.1 := by
  refine ⟨M.isClosed_carrier.preimage continuous_fst, fun y hy => M.mem_Ioo y.1 hy, fun y hy => ?_,
    fun u => NormalFraming.isStandard M.isUpright_bottom self_mem_Iic M.hasSigns_bottom
      fun x hx => M.frameAt_eq hx,
    fun u => NormalFraming.isStandard M.isUpright_top self_mem_Ici M.hasSigns_top
      fun x hx => M.frameAt_eq hx⟩
  obtain ⟨F, hF⟩ := M.framing.isSubmanifold y.1 hy
  have hF' : IsLocalEquation M.still y (F ∘ ContinuousLinearMap.fst ℝ _ ℝ) :=
    IsLocalEquation.comp_linear (M := M.carrier) (ContinuousLinearMap.fst ℝ _ ℝ) (x' := y) hF
      fun α => by
      obtain ⟨e, he⟩ := hF.2.1 α
      exact ⟨(e, 0), he⟩
  have hd := fderiv_comp_linear hF.1 (ContinuousLinearMap.fst ℝ _ ℝ) y
  refine ⟨⟨hy, k + 1, _, by simp, hF', fun _ _ => trivial, fun r _ => ⟨(0, r), ?_, rfl⟩⟩, ?_, ?_,
    ?_⟩
  · rw [hd]
    simp
  · have h1 := (M.framing.continuous_frame.continuousAt (x := ⟨y.1, hy⟩))
    have h2 : ContinuousWithinAt M.frameAt M.carrier y.1 := by
      refine (continuousWithinAt_iff_continuousAt_domRestrict M.frameAt (s := M.carrier) hy).2
        (h1.congr (.of_forall fun z => ?_))
      exact (M.frameAt_eq z.2).symm
    exact h2.comp continuous_fst.continuousWithinAt fun _ h => h
  · rw [M.frameAt_eq hy]
    exact M.framing.linearIndependent_frame _
  · intro j e he
    have h1 : e ∈ tangentSpace M.carrier y.1 := by
      rw [tangentSpace_eq_ker hF hy]
      have := he _ _ hF'
      rw [hd] at this
      simpa using this
    have h2 : M.frameAt y.1 j ∈ (tangentSpace M.carrier y.1)ᗮ := by
      rw [← M.framing.span_frame ⟨y.1, hy⟩, M.frameAt_eq hy]
      exact Submodule.subset_span (mem_range_self j)
    rw [real_inner_comm]
    exact h2 e h1

theorem isIsotopic_refl (M : FramedCurves k a b) : M.IsIsotopic M :=
  M.isFamily_still.isIsotopic (M.has_still 0) (M.has_still 1)

theorem IsStandard.congr {S S' : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    {g g' : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
    {s : Set ℝ}
    (h : IsStandard S g s a) (hS : ∀ x, x height ∈ s → (x ∈ S' ↔ x ∈ S) ∧ (x ∈ S → g' x = g x)) :
    IsStandard S' g' s a := by
  obtain ⟨l, hl, hp, hx⟩ := h
  refine ⟨l, hl, hp, fun x hxs => ⟨(hS x hxs).1.trans (hx x hxs).1, fun p hp e => ?_⟩⟩
  rw [(hS x hxs).2 ((hx x hxs).1.2 ⟨p, hp, e⟩), (hx x hxs).2 p hp e]

/-- Families may be replaced by equal ones. -/
theorem IsFamily.congr (h : IsFamily a b T f) (hT : ∀ y, y ∈ T' ↔ y ∈ T)
    (hf : ∀ y ∈ T, f' y = f y) :
    IsFamily a b T' f' := by
  obtain rfl : T' = T := Set.ext hT
  refine ⟨h.isClosed, h.mem_Ioo, fun y hy => (h.framed y hy).congr isOpen_univ trivial rfl
    fun z hz => hf z hz.1, fun u => (h.bottom u).congr fun x _ => ⟨Iff.rfl, fun hx => hf _ hx⟩,
    fun u => (h.top u).congr fun x _ => ⟨Iff.rfl, fun hx => hf _ hx⟩⟩

/-- Changing the time. -/
theorem IsFamily.comp_time (h : IsFamily a b T f) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) :
    IsFamily a b {y | (y.1, σ y.2) ∈ T} fun y => f (y.1, σ y.2) := by
  have hd : ∀ q : ℝ × ℝ, fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) q (1, 0) = 1 := fun q => by
    rw [fderiv_fst]
    rfl
  refine (h.raise (ψ := Prod.fst) contDiff_fst hσ (fun t ht _ => ht) (fun t ht _ => ht)
    fun y _ h0 => absurd (hd _ ▸ h0) one_ne_zero).congr (fun y => ?_) fun y _ => ?_
  · simp [FramedCurves.raise]
  · funext j
    simp [FramedCurves.raise, raiseFrame, hd]

theorem IsIsotopic.symm {M N : FramedCurves k a b} (h : M.IsIsotopic N) : N.IsIsotopic M := by
  obtain ⟨T, f, hT, hM, hN⟩ := h.exists_isFamily
  exact (hT.comp_time (σ := fun u => 1 - u) (contDiff_const.sub contDiff_id)).isIsotopic
    (by simpa [Has] using hN) (by simpa [Has] using hM)

/-- Gluing two families. -/
theorem IsFamily.glue (hA : IsFamily a b T f) (hB : IsFamily c d T' f')
    {g : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → ℝ} (hg : Continuous g) (hAB : AgreeNear g T T' f f')
    {a' b' : List Bool}
    (h0 : ∀ u, IsStandard {x | (x, u) ∈ glueSet g T T'} (fun x => glueFrame g f f' (x, u))
      (Iic 0) a')
    (h1 : ∀ u, IsStandard {x | (x, u) ∈ glueSet g T T'} (fun x => glueFrame g f f' (x, u))
      (Ici 1) b') :
    IsFamily a' b' (glueSet g T T') (glueFrame g f f') where
  isClosed := isClosed_glueSet hg hA.isClosed hB.isClosed
  mem_Ioo y hy := hy.elim (fun h => hA.mem_Ioo y h.1) fun h => hB.mem_Ioo y h.1
  framed _ hy :=
    isFramedAt_glue hg (fun y hy _ => hA.framed y hy) (fun y hy _ => hB.framed y hy) hAB hy
  bottom := h0
  top := h1

theorem IsIsotopic.trans {M N P : FramedCurves k a b} (h : M.IsIsotopic N) (h' : N.IsIsotopic P) :
    M.IsIsotopic P := by
  obtain ⟨T, f, hT, hM, hN⟩ := h.exists_isFamily
  obtain ⟨T', f', hT', hN', hP⟩ := h'.exists_isFamily
  set s := Real.smoothTransition
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  have h1 := hT.comp_time (σ := fun u => s (3 * u)) (hs.comp (contDiff_const.mul contDiff_id))
  have h2 := hT'.comp_time (σ := fun u => s (3 * u - 2))
    (hs.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  let g : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → ℝ := fun y => y.2 - 1 / 2
  have hg : Continuous g := continuous_snd.sub continuous_const
  set A := {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | (y.1, s (3 * y.2)) ∈ T} with hA
  set B := {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | (y.1, s (3 * y.2 - 2)) ∈ T'} with hB
  set p := fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ => f (y.1, s (3 * y.2)) with hp
  set q := fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ => f' (y.1, s (3 * y.2 - 2)) with hq
  have hAB : AgreeNear g A B p q := by
    refine fun y hy => ⟨{z | z.2 ∈ Ioo (1 / 3 : ℝ) (2 / 3)}, isOpen_Ioo.preimage continuous_snd, ?_,
      fun z hz => ?_⟩
    · rw [Set.mem_ofPred_eq, show y.2 = 1 / 2 from sub_eq_zero.1 hy]
      norm_num
    · have e1 : s (3 * z.2) = 1 := Real.smoothTransition.one_of_one_le (by linarith [hz.1])
      have e2 : s (3 * z.2 - 2) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [hz.2])
      simp only [hA, hB, hp, hq, Set.mem_ofPred_eq, e1, e2]
      exact ⟨(hN.1 z.1).trans (hN'.1 z.1).symm, fun hz => (hN.2 z.1 ((hN.1 _).1 hz)).trans
        (hN'.2 z.1 ((hN.1 _).1 hz)).symm⟩
  have hends : ∀ {r : Set ℝ} {w : List Bool} (u : ℝ), (∀ u, IsStandard {x | (x, u) ∈ T}
      (fun x => f (x, u)) r w) → (∀ u, IsStandard {x | (x, u) ∈ T'} (fun x => f' (x, u)) r w) →
      IsStandard {x | (x, u) ∈ glueSet g A B} (fun x => glueFrame g p q (x, u)) r w := by
    intro r w u hA hB
    rcases le_total u (1 / 2) with hu | hu
    · exact (hA (s (3 * u))).congr fun x _ => ⟨(hAB.of_nonpos (y := (x, u)) (sub_nonpos.2 hu)).1,
        fun _ => (hAB.of_nonpos (y := (x, u)) (sub_nonpos.2 hu)).2⟩
    · exact (hB (s (3 * u - 2))).congr fun x _ =>
        ⟨(hAB.of_nonneg (y := (x, u)) (sub_nonneg.2 hu)).1,
        (hAB.of_nonneg (y := (x, u)) (sub_nonneg.2 hu)).2⟩
  have e1 : s (3 * 1 - 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  refine (h1.glue h2 hg hAB (fun u => hends u hT.bottom hT'.bottom) fun u =>
    hends u hT.top hT'.top).isIsotopic ⟨fun x => ?_, fun x hx => ?_⟩ ⟨fun x => ?_, fun x hx => ?_⟩
  · rw [(hAB.of_nonpos (y := (x, 0)) (by norm_num [g])).1]
    simpa [hA, s] using hM.1 x
  · rw [(hAB.of_nonpos (y := (x, 0)) (by norm_num [g])).2]
    simpa [hp, s] using hM.2 x hx
  · rw [(hAB.of_nonneg (y := (x, 1)) (by norm_num [g])).1, hB, Set.mem_ofPred_eq, e1]
    exact hP.1 x
  · rw [(hAB.of_nonneg (y := (x, 1)) (by norm_num [g])).2 (by
      rw [hB, Set.mem_ofPred_eq, e1]
      exact (hP.1 x).2 hx), hq]
    simp only [e1]
    exact hP.2 x hx

end FramedCurves

end FurtherTheorems
