/-
The values of straight lines across the triangle.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.Lines
import Canon.Lemmas.FurtherNotions.SLnTriangleMap
import Canon.Lemmas.Skein.QuantumTorus

/-!
# The values of straight lines across the triangle

A web of straight lines across the ideal triangle is a product of corner arcs.  So it lies in the
algebra that they generate, and the quantum trace of the triangle takes on the lines around one
corner the product of its values on corner arcs: `0` if the states of some line are in the wrong
order, a unit if the two states of every line agree.

## Main results

* `FurtherTheory.CornerGeneration.induction_on_lines`: induction on the number of lines.
* `FurtherTheory.CornerGeneration.IsTriangleCut.mk_mem_adjoin_cornerArcs`: the algebra.
* `FurtherTheory.CornerGeneration.IsTriangleCut.triangleMap_lines`: the values.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherTheory.CornerGeneration

open Skein Surface

section Induction

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {X Y : S → ℝ}

/-- **Induction on the number of lines.**  A property of webs of lines at different heights holds
for all of them if it holds for the empty web and for every web in which the web of all lines but
one has it. -/
theorem induction_on_lines {R : Type*} [CommRing R] (o : Manifold.Orientation (𝓡∂ 2) S) (v : Rˣ)
    {C : Set Line → FramedWeb (𝓡∂ 2) S n → Prop} (h0 : C ∅ ∅)
    (h1 : ∀ (A : Set Line) (a : Line) (V V₁ V₂ : FramedWeb (𝓡∂ 2) S n), a ∈ A →
      (∀ b ∈ A, b ≠ a → b.height ≠ a.height) →
      V₁.frames = lineFrames X Y {a} → V₁.vertices = ∅ →
      (∀ k, V₁.states k = {p ∈ V.states k | p.2 = a.height}) →
      (∀ k, V₂.states k = {p ∈ V.states k | p.2 ≠ a.height}) →
      StatedSLnSkein.mk o R v V = StatedSLnSkein.mk o R v V₁ * StatedSLnSkein.mk o R v V₂ →
      C (A \ {a}) V₂ → C A V)
    {A : Set Line} (hA : A.Finite) (hinj : InjOn Line.height A) {V : FramedWeb (𝓡∂ 2) S n}
    (hf : V.frames = lineFrames X Y A) (hv : V.vertices = ∅) : C A V := by
  induction h : A.ncard generalizing A V with
  | zero =>
    obtain rfl := (ncard_eq_zero hA).1 h
    have hf0 : V.frames = ∅ := hf.trans <| eq_empty_of_forall_notMem fun x ⟨a, ha, _⟩ => ha
    obtain rfl : V = ∅ := FramedWeb.ext hf0 hv
      (funext fun k => V.states_eq_empty_of_frames_eq_empty hf0 k)
    exact h0
  | succ m ih =>
    have hne : A.Nonempty := nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨a, ha, hmax⟩ := exists_max_image A Line.height hA hne
    have hdiff : ∀ b ∈ A, b ≠ a → b.height ≠ a.height := fun b hb hba h => hba (hinj hb ha h)
    obtain ⟨V₁, V₂, hf₁, hv₁, hs₁, hf₂, hv₂, hs₂, hmul⟩ := exists_split_line (R := R) o v hf hv ha
      (fun b hb hba => lt_of_le_of_ne (hmax b hb) (hdiff b hb hba)) hA
    refine h1 A a V V₁ V₂ ha hdiff hf₁ hv₁ hs₁ hs₂ hmul (ih hA.sdiff (hinj.mono sdiff_subset)
      hf₂ hv₂ ?_)
    rw [ncard_sdiff_singleton_of_mem ha, h, Nat.add_sub_cancel]

variable {M : Set ℝ} {P : ℝ × ℝ → S}

/-- The ends of a line have states. -/
theorem IsStrip.exists_mem_states (h : IsStrip M X Y P) {a : Line} (ha : a.pos ∉ M)
    {V : FramedWeb (𝓡∂ 2) S n} (hf : V.frames = lineFrames X Y {a}) {r : ℝ} (hr : r = 0 ∨ r = 1) :
    ∃ k, (P (r, a.pos), a.height) ∈ V.states k := by
  have hr' : r ∈ Icc (0 : ℝ) 1 := by rcases hr with rfl | rfl <;> simp
  refine (V.existsUnique_states (p := (P (r, a.pos), a.height)) ?_ ((h.boundary_iff _).2 ?_)).exists
  · rw [FramedWeb.carrier, hf, ← h.framedPoints_linePath ha]
    exact ⟨_, ⟨a.place r, a.place_mem_Icc hr', 1, 1, 0, one_pos, one_pos, rfl⟩,
      by rw [linePath, a.place_place]⟩
  · rwa [h.fst_point _ ⟨hr', fun _ => ha⟩]

end Induction

section Triangle

variable {B T : Type} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 2) B]
  [IsManifold (𝓡∂ 2) ∞ B] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [IsManifold (𝓡∂ 2) ∞ T] {oB : Manifold.Orientation (𝓡∂ 2) B}
  {oT : Manifold.Orientation (𝓡∂ 2) T} {τ : IdealTriangulation T Unit (Fin 3)}
  {XB YB : B → ℝ} {PB : ℝ × ℝ → B} {XT YT : T → ℝ} {PT : ℝ × ℝ → T} {pr : B ⊕ T → T} {χ : B → T}

/-- The class of the empty web is the unit. -/
theorem mk_empty {n : ℕ} {R : Type*} [CommRing R] (v : Rˣ) :
    StatedSLnSkein.mk oT R v (∅ : FramedWeb (𝓡∂ 2) T n) = 1 :=
  (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)

/-- A simple arc between points of two sets is one between these sets. -/
theorem isSimpleArc_mono {n : ℕ} {V : FramedWeb (𝓡∂ 2) T n} {A A' B B' : Set T} {s t : Fin n}
    (h : V.IsSimpleArc A B s t) (hA : A ⊆ A') (hB : B ⊆ B') : V.IsSimpleArc A' B' s t := by
  obtain ⟨γ, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨γ, h1, h2, h3, h4, hA h5, hB h6, h7⟩

/-- **Straight lines across the triangle are in the algebra of the corner arcs.** -/
theorem IsTriangleCut.mk_mem_adjoin_cornerArcs
    (h : IsTriangleCut oB oT τ XB YB PB XT YT PT pr χ) {n : ℕ} {R : Type*} [CommRing R] (v : Rˣ)
    {A : Set Line} (hA : A.Finite) (hinj : InjOn Line.height A)
    (hpos : ∀ a ∈ A, a.pos ∉ ({1 / 2} : Set ℝ)) {V : FramedWeb (𝓡∂ 2) T n}
    (hf : V.frames = lineFrames XT YT A) (hv : V.vertices = ∅) :
    StatedSLnSkein.mk oT R v V ∈ Algebra.adjoin R (cornerArcs n oT v τ) := by
  refine induction_on_lines (R := R) oT v (C := fun A V => (∀ a ∈ A, a.pos ∉ ({1 / 2} : Set ℝ)) →
    StatedSLnSkein.mk oT R v V ∈ Algebra.adjoin R (cornerArcs n oT v τ)) (fun _ => ?_)
    (fun A a V V₁ V₂ ha _ hf₁ hv₁ _ _ hmul ih hpos => ?_) hA hinj hf hv hpos
  · rw [mk_empty]
    exact one_mem _
  · rw [hmul]
    refine mul_mem (Algebra.subset_adjoin ?_) (ih fun b hb => hpos b hb.1)
    obtain ⟨i, hi⟩ := h.triangle.exists_mem_states (hpos a ha) hf₁ (.inl rfl)
    obtain ⟨j, hj⟩ := h.triangle.exists_mem_states (hpos a ha) hf₁ (.inr rfl)
    obtain ⟨harc, harc'⟩ := isSimpleArc_of_frames_eq_line h.triangle (hpos a ha) hf₁ hv₁ hi hj
    have hl : {PT (0, a.pos)} ⊆ τ.edgeSet (τ.side () 2) := singleton_subset_iff.2 <|
      (h.mem_left _).2 (h.triangle.fst_point _ ⟨left_mem_Icc.2 zero_le_one, fun _ => hpos a ha⟩)
    have hr1 := h.triangle.fst_point (1, a.pos) ⟨right_mem_Icc.2 zero_le_one, fun _ => hpos a ha⟩
    have hr2 := h.triangle.snd_point (1, a.pos) ⟨right_mem_Icc.2 zero_le_one, fun _ => hpos a ha⟩
    obtain ⟨k, hk, hr⟩ : ∃ k, k ≠ 2 ∧ {PT (1, a.pos)} ⊆ τ.edgeSet (τ.side () k) := by
      rcases lt_or_gt_of_ne (hpos a ha) with hlt | hgt
      · exact ⟨0, by decide, singleton_subset_iff.2 ((h.mem_lower _).2 ⟨hr1, hr2 ▸ hlt⟩)⟩
      · exact ⟨1, by decide, singleton_subset_iff.2 ((h.mem_upper _).2 ⟨hr1, hr2 ▸ hgt⟩)⟩
    cases hdir : a.rightward
    · exact ⟨(), k, 2, j, i, V₁, hk, isSimpleArc_mono (harc' hdir) hr hl, rfl⟩
    · exact ⟨(), 2, k, i, j, V₁, hk.symm, isSimpleArc_mono (harc hdir) hl hr, rfl⟩

/-- Between equal states there is one path, which climbs through no line. -/
theorem climbingPaths_self {n : ℕ} [NeZero n] (L : ℕ) (dec : Bool) :
    climbingPaths (n := n) L L dec = {fun _ => 0} := by
  ext p
  simp only [climbingPaths, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    funext_iff]
  refine forall_congr' fun d => ?_
  rw [if_neg (by omega), Fin.ext_iff]
  rfl

omit [ChartedSpace (EuclideanHalfSpace 2) T] [IsManifold (𝓡∂ 2) ∞ T] in
/-- The values of the quantum trace on corner arcs: `0` for a state below that of the left edge,
and a unit for equal states. -/
theorem slnCornerValue_eq_zero_and_isUnit {n : ℕ} {R : Type*} [CommRing R] (w : Rˣ) (s t : Fin n) :
    (s < t → slnCornerValue (R := R) w τ () 2 s t = 0 ∧
        slnReverseCornerValue (R := R) w τ () 2 s t = 0) ∧
      IsUnit (slnCornerValue (R := R) w τ () 2 s s) ∧
      IsUnit (slnReverseCornerValue (R := R) w τ () 2 s s) := by
  have : NeZero n := ⟨by rintro rfl; exact s.elim0⟩
  refine ⟨fun h => ⟨if_neg h.not_ge, if_neg h.not_ge⟩, ?_, ?_⟩
  · rw [slnCornerValue, if_pos le_rfl, climbingPaths_self, Finset.sum_singleton]
    exact QuantumTorus.isUnit_e _
  · rw [slnReverseCornerValue, if_pos le_rfl, climbingPaths_self, Finset.sum_singleton]
    exact QuantumTorus.isUnit_e _

/-- **The values of the quantum trace on straight lines around the upper corner**: `0` if the state
of some line at the left edge is below that at the right edge, a unit if the two states of every
line agree. -/
theorem IsTriangleCut.triangleMap_lines (h : IsTriangleCut oB oT τ XB YB PB XT YT PT pr χ) {n : ℕ}
    {R : Type*} [CommRing R] {w : Rˣ}
    {φ : StatedSLnSkein n oT R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}
    (hφ : IsSLnTriangleMap w τ () φ) {A : Set Line} (hA : A.Finite) (hinj : InjOn Line.height A)
    (hpos : ∀ a ∈ A, 1 / 2 < a.pos) {V : FramedWeb (𝓡∂ 2) T n} (hf : V.frames = lineFrames XT YT A)
    (hv : V.vertices = ∅) {s t : Line → Fin n}
    (hs : ∀ a ∈ A, (PT (0, a.pos), a.height) ∈ V.states (s a))
    (ht : ∀ a ∈ A, (PT (1, a.pos), a.height) ∈ V.states (t a)) :
    ((∃ a ∈ A, s a < t a) → φ (StatedSLnSkein.mk oT R (w ^ n) V) = 0) ∧
      ((∀ a ∈ A, s a = t a) → IsUnit (φ (StatedSLnSkein.mk oT R (w ^ n) V))) := by
  replace hφ := (FurtherNotions.SLnTriangleMap.iff_hasArcValues.1 hφ).2.2
  refine induction_on_lines (R := R) oT (w ^ n) (C := fun A V => (∀ a ∈ A, 1 / 2 < a.pos) →
    (∀ a ∈ A, (PT (0, a.pos), a.height) ∈ V.states (s a)) →
    (∀ a ∈ A, (PT (1, a.pos), a.height) ∈ V.states (t a)) →
    ((∃ a ∈ A, s a < t a) → φ (StatedSLnSkein.mk oT R (w ^ n) V) = 0) ∧
      ((∀ a ∈ A, s a = t a) → IsUnit (φ (StatedSLnSkein.mk oT R (w ^ n) V))))
    (fun _ _ _ => ⟨fun ⟨a, ha, _⟩ => absurd ha (notMem_empty a), fun _ => ?_⟩)
    (fun A a V V₁ V₂ ha hdiff hf₁ hv₁ hs₁ hs₂ hmul ih hpos hs ht => ?_) hA hinj hf hv hpos hs ht
  · rw [mk_empty, map_one]
    exact isUnit_one
  · have ha' : a.pos ∉ ({1 / 2} : Set ℝ) := (hpos a ha).ne'
    have hl : {PT (0, a.pos)} ⊆ τ.edgeSet (τ.side () 2) := singleton_subset_iff.2 <|
      (h.mem_left _).2 (h.triangle.fst_point _ ⟨left_mem_Icc.2 zero_le_one, fun _ => ha'⟩)
    have hr : {PT (1, a.pos)} ⊆ τ.edgeSet (τ.side () 1) := by
      have hr1 := h.triangle.fst_point (1, a.pos) ⟨right_mem_Icc.2 zero_le_one, fun _ => ha'⟩
      have hr2 := h.triangle.snd_point (1, a.pos) ⟨right_mem_Icc.2 zero_le_one, fun _ => ha'⟩
      exact singleton_subset_iff.2 ((h.mem_upper _).2 ⟨hr1, hr2 ▸ hpos a ha⟩)
    obtain ⟨harc, harc'⟩ := isSimpleArc_of_frames_eq_line h.triangle ha' hf₁ hv₁
      (i := s a) (j := t a) (by rw [hs₁]; exact ⟨hs a ha, rfl⟩) (by rw [hs₁]; exact ⟨ht a ha, rfl⟩)
    have hval : φ (StatedSLnSkein.mk oT R (w ^ n) V₁) = slnCornerValue w τ () 2 (s a) (t a) ∨
        φ (StatedSLnSkein.mk oT R (w ^ n) V₁) = slnReverseCornerValue w τ () 2 (s a) (t a) := by
      cases hdir : a.rightward
      · exact .inr ((hφ 2 _ _ V₁).2 (isSimpleArc_mono (harc' hdir) hr hl))
      · exact .inl ((hφ 2 _ _ V₁).1 (isSimpleArc_mono (harc hdir) hl hr))
    obtain ⟨ih0, ih1⟩ := ih (fun b hb => hpos b hb.1)
      (fun b hb => by rw [hs₂]; exact ⟨hs b hb.1, hdiff b hb.1 hb.2⟩)
      (fun b hb => by rw [hs₂]; exact ⟨ht b hb.1, hdiff b hb.1 hb.2⟩)
    rw [hmul, map_mul]
    refine ⟨fun ⟨b, hb, hbt⟩ => ?_, fun heq => ?_⟩
    · by_cases hba : b = a
      · subst hba
        obtain ⟨h1, h2⟩ := (slnCornerValue_eq_zero_and_isUnit (τ := τ) w _ _).1 hbt
        rcases hval with hval | hval <;> simp [hval, h1, h2]
      · rw [ih0 ⟨b, ⟨hb, hba⟩, hbt⟩, mul_zero]
    · refine IsUnit.mul ?_ (ih1 fun b hb => heq b hb.1)
      obtain ⟨h1, h2⟩ := (slnCornerValue_eq_zero_and_isUnit (R := R) (τ := τ) w (s a) (t a)).2
      rw [← heq a ha] at hval
      rcases hval with hval | hval <;> rw [hval]
      exacts [h1, h2]

end Triangle

end FurtherTheory.CornerGeneration
