/-
The regular part of a bifold as a bifold without singular set.
-/
import Canon.Lemmas.GaugeAnalysis.WebRegularChart
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible

/-!
# Open parts of a bifold off the singular set

An open set `O` of a bifold that avoids the singular set is a bifold without singular set: its
charts are the pieces of the charts of the bifold over `O` on which these are injective.  Bundles
and lifts to `SU(2)` restrict to it, and two lifts are isomorphic over a part of `O` exactly when
their restrictions are.  So what is known of lifts on bifolds without singular set holds off the
singular set of every bifold.

## Main definitions

* `FurtherTheorems.DottedFoams.openAtlas`: the bifold structure of the open set.
* `FurtherTheorems.DottedFoams.openBundle`, `FurtherTheorems.DottedFoams.openLift`: restriction.

## Main results

* `FurtherTheorems.DottedFoams.isCompatible_openLift_iff`: isomorphisms of lifts.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace InstantonWeb GaugeAnalysis

noncomputable section

namespace FurtherTheorems.DottedFoams

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {O : Opens M}

/-- A piece of a chart over the open set `O` on which the chart is injective. -/
structure Patch (A : BifoldAtlas n I M S) (O : Opens M) where
  /-- The chart. -/
  index : A.Index
  /-- The piece. -/
  dom : Set (Coord n)
  /-- It is open. -/
  isOpen_dom : IsOpen dom
  /-- It is not empty. -/
  nonempty_dom : dom.Nonempty
  /-- It consists of regular points over `O`. -/
  mem_dom : ∀ x ∈ dom, A.IsRegularPoint index x ∧ A.chart index x ∈ O
  /-- The chart is injective on it. -/
  injOn_chart : InjOn (A.chart index) dom

open Classical in
/-- The point of `O` under a point of a patch. -/
def Patch.chart (a : Patch A O) (x : Coord n) : O :=
  if h : x ∈ a.dom then ⟨A.chart a.index x, (a.mem_dom x h).2⟩
  else ⟨A.chart a.index a.nonempty_dom.some, (a.mem_dom _ a.nonempty_dom.some_mem).2⟩

/-- On the patch this is the chart. -/
theorem Patch.coe_chart (a : Patch A O) {x : Coord n} (hx : x ∈ a.dom) :
    (a.chart x : M) = A.chart a.index x := by
  simp [Patch.chart, hx]

/-- Two patches agree where their charts do. -/
theorem Patch.chart_eq_chart_iff (a b : Patch A O) {x y : Coord n} (hx : x ∈ a.dom)
    (hy : y ∈ b.dom) : a.chart x = b.chart y ↔ A.chart a.index x = A.chart b.index y := by
  rw [← a.coe_chart hx, ← b.coe_chart hy, Subtype.coe_inj]

/-- The only even sign change of no axes is the identity. -/
theorem eq_one_of_mem_signGroup_empty {s : Fin n → ℤˣ} (hs : s ∈ signGroup (∅ : Finset (Fin n))) :
    s = 1 :=
  funext fun k => hs.1 k (Finset.notMem_empty k)

/-- The identity sign change fixes all points. -/
theorem signAct_one_apply (x : Coord n) : signAct 1 x = x := by
  ext k
  simp [signAct]

section Manifold

variable [IsManifold I ∞ M]

/-- Each regular point over `O` lies in arbitrarily small patches. -/
theorem exists_patch {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x)
    (hO : A.chart i x ∈ O) {W : Set (Coord n)} (hW : W ∈ 𝓝 x) :
    ∃ a : Patch A O, a.index = i ∧ x ∈ a.dom ∧ a.dom ⊆ W := by
  obtain ⟨V, τ, hV, hxV, hreg, -, hτ, -⟩ := exists_chartInverse A hx
  have hc : ContinuousOn (A.chart i) V := (A.continuousOn_chart i).mono fun r hr => (hreg hr).1
  refine ⟨⟨i, (V ∩ A.chart i ⁻¹' O) ∩ interior W,
    (hc.isOpen_inter_preimage hV O.isOpen).inter isOpen_interior,
    ⟨x, ⟨hxV, hO⟩, mem_interior_iff_mem_nhds.2 hW⟩, fun r hr => ⟨hreg hr.1.1, hr.1.2⟩,
    fun r hr r' hr' h => ?_⟩, rfl, ⟨⟨hxV, hO⟩, mem_interior_iff_mem_nhds.2 hW⟩,
    fun r hr => interior_subset hr.2⟩
  rw [← hτ r hr.1.1, h, hτ r' hr'.1.1]

variable (A) in
/-- The bifold structure of an open set off the singular set. -/
def openAtlas (O : Opens M) (hO : Disjoint (O : Set M) S) : BifoldAtlas n I O (∅ : Set O) where
  Index := Patch A O
  axes _ := ∅
  card_axes _ := by simp
  domain := Patch.dom
  isOpen_domain := Patch.isOpen_dom
  stable_domain a s hs x hx := by
    rw [eq_one_of_mem_signGroup_empty hs, signAct_one_apply]
    exact hx
  chart := Patch.chart
  continuousOn_chart a := Topology.IsInducing.subtypeVal.continuousOn_iff.2
    (((A.continuousOn_chart a.index).mono fun x hx => (a.mem_dom x hx).1.1).congr
      fun x hx => a.coe_chart hx)
  isOpen_image a U hU hUd := by
    have e : a.chart '' U = ((↑) : O → M) ⁻¹' (A.chart a.index '' U) := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (a.coe_chart (hUd hx)).symm⟩
      · rintro ⟨x, hx, h⟩
        exact ⟨x, hx, Subtype.ext ((a.coe_chart (hUd hx)).trans h)⟩
    rw [e]
    exact (A.isOpen_image a.index U hU fun x hx => (a.mem_dom x (hUd hx)).1.1).preimage
      continuous_subtype_val
  chart_eq_iff a x hx y hy := by
    rw [a.chart_eq_chart_iff a hx hy]
    refine ⟨fun h => ⟨1, ⟨fun _ _ => rfl, by simp⟩, ?_⟩, ?_⟩
    · rw [signAct_one_apply, a.injOn_chart hx hy h]
    · rintro ⟨s, hs, rfl⟩
      rw [eq_one_of_mem_signGroup_empty hs, signAct_one_apply]
  chart_mem_iff a x hx := by
    simp only [mem_empty_iff_false, false_iff, not_not]
    exact fun s hs _ => eq_one_of_mem_signGroup_empty hs
  exists_chart p := by
    obtain ⟨i, x, hx, h⟩ := exists_isRegularPoint A (disjoint_left.1 hO p.2)
    obtain ⟨a, rfl, hxa, -⟩ := exists_patch (O := O) hx (h ▸ p.2) univ_mem
    exact ⟨a, x, hxa, Subtype.ext ((a.coe_chart hxa).trans h)⟩
  contMDiffAt_chart a x hx _ := by
    obtain ⟨h1, -⟩ := a.mem_dom x hx
    refine (ContMDiffAt.subtypeVal_comp_iff O a.chart x).1
      ((A.contMDiffAt_chart a.index x h1.1 h1.2).congr_of_eventuallyEq ?_)
    filter_upwards [a.isOpen_dom.mem_nhds hx] with r hr
    exact a.coe_chart hr
  bijective_mfderiv a x hx _ := by
    obtain ⟨h1, -⟩ := a.mem_dom x hx
    have he : A.chart a.index =ᶠ[𝓝 x] ((↑) : O → M) ∘ a.chart := by
      filter_upwards [a.isOpen_dom.mem_nhds hx] with r hr
      exact (a.coe_chart hr).symm
    have hs : ContMDiffAt 𝓘(ℝ, Coord n) I ∞ a.chart x :=
      (ContMDiffAt.subtypeVal_comp_iff O a.chart x).1
        ((A.contMDiffAt_chart a.index x h1.1 h1.2).congr_of_eventuallyEq he.symm)
    have hb := A.bijective_mfderiv a.index x h1.1 h1.2
    have hc := mfderiv_comp x
      ((contMDiff_subtype_val (I := I) (n := ∞) (a.chart x)).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
    let L : Coord n →L[ℝ] E := mfderiv 𝓘(ℝ, Coord n) I (A.chart a.index) x
    let C : Coord n →L[ℝ] E := mfderiv 𝓘(ℝ, Coord n) I a.chart x
    let V : E →L[ℝ] E := mfderiv I I ((↑) : O → M) (a.chart x)
    have hL : L = V.comp C := he.mfderiv_eq.trans hc
    have hinj : Function.Injective C := fun v w hvw => hb.1 (show L v = L w by
      rw [hL, ContinuousLinearMap.comp_apply, hvw, ContinuousLinearMap.comp_apply])
    have hfin := (LinearEquiv.ofBijective L.toLinearMap hb)
    have : FiniteDimensional ℝ E := hfin.finiteDimensional
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := C.toLinearMap) hfin.finrank_eq).1 hinj⟩
  exists_lift a b x hx y hy h := by
    rw [a.chart_eq_chart_iff b hx hy] at h
    obtain ⟨U, ψ, hl, hxU, hψx, -⟩ :=
      exists_lift_regular (a.mem_dom x hx).1 (b.mem_dom y hy).1.1 h
    have hψ : ContinuousOn ψ U := hl.2.2.2.1.continuousOn
    refine ⟨a.dom ∩ (U ∩ ψ ⁻¹' b.dom), ψ,
      a.isOpen_dom.inter (hψ.isOpen_inter_preimage hl.1 b.isOpen_dom),
      ⟨hx, hxU, show ψ x ∈ b.dom from hψx.symm ▸ hy⟩,
      inter_subset_left, hψx, fun r hr => hr.2.2, hl.2.2.2.1.mono fun r hr => hr.2.1,
      fun r hr => ?_⟩
    rw [b.chart_eq_chart_iff a hr.2.2 hr.1]
    exact hl.2.2.2.2 r hr.2.1

variable {hO : Disjoint (O : Set M) S}

/-- The regular points of the open part. -/
theorem isRegularPoint_openAtlas_iff {a : Patch A O} {x : Coord n} :
    (openAtlas A O hO).IsRegularPoint a x ↔ x ∈ a.dom :=
  ⟨And.left, fun h => ⟨h, fun _ hs _ => eq_one_of_mem_signGroup_empty hs⟩⟩

/-- A change of charts of the open part is one of the bifold. -/
theorem isLift_of_openAtlas {a b : Patch A O} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (h : (openAtlas A O hO).IsLift a b U ψ) : A.IsLift a.index b.index U ψ :=
  ⟨h.1, fun r hr => (a.mem_dom r (h.2.1 hr)).1.1, fun _ hr => (b.mem_dom _ (h.2.2.1 hr)).1.1,
    h.2.2.2.1, fun r hr => (b.chart_eq_chart_iff a (h.2.2.1 hr) (h.2.1 hr)).1 (h.2.2.2.2 r hr)⟩

/-- A change of charts of the bifold between patches is one of the open part. -/
theorem isLift_openAtlas {a b : Patch A O} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (h : A.IsLift a.index b.index U ψ) :
    (openAtlas A O hO).IsLift a b (a.dom ∩ (U ∩ ψ ⁻¹' b.dom)) ψ :=
  ⟨a.isOpen_dom.inter (h.2.2.2.1.continuousOn.isOpen_inter_preimage h.1 b.isOpen_dom),
    inter_subset_left, fun _ hr => hr.2.2, h.2.2.2.1.mono fun _ hr => hr.2.1,
    fun r hr => (b.chart_eq_chart_iff a hr.2.2 hr.1).2 (h.2.2.2.2 r hr.2.1)⟩

variable (hO) in
/-- The restriction of a bundle to the open part. -/
def openBundle (P : BifoldBundle A) : BifoldBundle (openAtlas A O hO) where
  transition a b := P.transition a.index b.index
  isRotation a b x y hx hy h := P.isRotation _ _ _ _ (a.mem_dom x hx.1).1 (b.mem_dom y hy.1).1
    ((a.chart_eq_chart_iff b hx.1 hy.1).1 h)
  transition_self a x hx := P.transition_self _ _ (a.mem_dom x hx.1).1
  transition_comp a b c x y z hx hy hz h h' := P.transition_comp _ _ _ _ _ _
    (a.mem_dom x hx.1).1 (b.mem_dom y hy.1).1 (c.mem_dom z hz.1).1
    ((a.chart_eq_chart_iff b hx.1 hy.1).1 h) ((b.chart_eq_chart_iff c hy.1 hz.1).1 h')
  exists_extension a b U ψ h := by
    obtain ⟨g, hg, he⟩ := P.exists_extension _ _ U ψ (isLift_of_openAtlas h)
    exact ⟨g, hg, fun r hr _ => he r hr (a.mem_dom r (h.2.1 hr)).1.2⟩
  nontrivial_action _ _ _ _ hs h1 := absurd (eq_one_of_mem_signGroup_empty hs) h1

variable {P Q : BifoldBundle A} {R R' T : Set M}

open Classical in
/-- A piece of the lift around a patch. -/
def pieceAround (L : SpinLift P R) (a : Patch A O) : A.Index × Set (Coord n) :=
  if h : ∃ p ∈ L.pieces, p.1 = a.index ∧ a.dom ⊆ p.2 then h.choose else (a.index, a.dom)

omit [IsManifold I ∞ M] in
/-- It is a piece of the lift that contains the patch, if there is one. -/
theorem pieceAround_spec (L : SpinLift P R) {a : Patch A O}
    (h : ∃ p ∈ L.pieces, p.1 = a.index ∧ a.dom ⊆ p.2) :
    pieceAround L a ∈ L.pieces ∧ (pieceAround L a).1 = a.index ∧ a.dom ⊆ (pieceAround L a).2 := by
  rw [pieceAround, dif_pos h]
  exact h.choose_spec

variable (hO) in
/-- The restriction of a lift to the open part. -/
def openLift (L : SpinLift P R) : SpinLift (openBundle hO P) (((↑) : O → M) ⁻¹' R) where
  pieces := (fun a : Patch A O => (a, a.dom)) ''
    {a | ∃ p ∈ L.pieces, p.1 = a.index ∧ a.dom ⊆ p.2}
  isOpen_piece := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨a1, a2, a3⟩ := pieceAround_spec L ha
    refine ⟨a.isOpen_dom, fun x hx => ⟨isRegularPoint_openAtlas_iff.2 hx, ?_⟩⟩
    show (a.chart x : M) ∈ R
    rw [a.coe_chart hx, ← a2]
    exact ((L.isOpen_piece _ a1).2 x (a3 hx)).2
  exists_piece m hm := by
    obtain ⟨p, hp, x, hx, e⟩ := L.exists_piece m hm
    obtain ⟨a, ha, hxa, had⟩ := exists_patch (O := O) ((L.isOpen_piece p hp).2 x hx).1 (e ▸ m.2)
      ((L.isOpen_piece p hp).1.mem_nhds hx)
    exact ⟨(a, a.dom), ⟨a, ⟨p, hp, ha.symm, had⟩, rfl⟩, x, hxa,
      Subtype.ext ((a.coe_chart hxa).trans (ha ▸ e))⟩
  lift a b := L.lift (pieceAround L a.1) (pieceAround L b.1)
  liftsRotation := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ x hx y hy h
    obtain ⟨a1, a2, a3⟩ := pieceAround_spec L ha
    obtain ⟨b1, b2, b3⟩ := pieceAround_spec L hb
    have := L.liftsRotation _ a1 _ b1 x (a3 hx) y (b3 hy)
      (by rw [a2, b2]; exact (a.chart_eq_chart_iff b hx hy).1 h)
    rwa [a2, b2] at this
  lift_comp := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ x hx y hy z hz h h'
    obtain ⟨a1, a2, a3⟩ := pieceAround_spec L ha
    obtain ⟨b1, b2, b3⟩ := pieceAround_spec L hb
    obtain ⟨c1, c2, c3⟩ := pieceAround_spec L hc
    exact L.lift_comp _ a1 _ b1 _ c1 x (a3 hx) y (b3 hy) z (c3 hz)
      (by rw [a2, b2]; exact (a.chart_eq_chart_iff b hx hy).1 h)
      (by rw [b2, c2]; exact (b.chart_eq_chart_iff c hy hz).1 h')
  continuousOn_lift := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ U ψ h
    obtain ⟨a1, a2, a3⟩ := pieceAround_spec L ha
    obtain ⟨b1, b2, b3⟩ := pieceAround_spec L hb
    exact (L.continuousOn_lift _ a1 _ b1 U ψ (by rw [a2, b2]; exact isLift_of_openAtlas h)).mono
      fun _ hr => ⟨⟨hr.1.1, a3 hr.1.2⟩, b3 hr.2⟩

variable {L : SpinLift P R} {L' : SpinLift Q R'} {τ : FrameZeroForm A}

/-- An isomorphism of lifts restricts to the open part. -/
theorem isCompatible_openLift (h : L.IsCompatible L' (T ∩ O) τ) :
    (openLift hO L).IsCompatible (openLift hO L') (((↑) : O → M) ⁻¹' T) fun a => τ a.index := by
  obtain ⟨u, h1, h2, h3⟩ := h
  refine ⟨fun a b => u (pieceAround L a.1) (pieceAround L' b.1), ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ x hx y hy h hT
    obtain ⟨a1, a2, a3⟩ := pieceAround_spec L ha
    obtain ⟨b1, b2, b3⟩ := pieceAround_spec L' hb
    have hm : (a.chart x : M) ∈ T ∩ O := ⟨hT, (a.chart x).2⟩
    have := h1 _ a1 _ b1 x (a3 hx) y (b3 hy)
      (by rw [a2, b2]; exact (a.chart_eq_chart_iff b hx hy).1 h)
      (by rw [a2, ← a.coe_chart hx]; exact hm)
    rwa [a2, b2] at this
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩ x hx x' hx' y hy y' hy'
      e e' e'' hT
    obtain ⟨a1, a2, a3⟩ := pieceAround_spec L ha
    obtain ⟨a1', a2', a3'⟩ := pieceAround_spec L ha'
    obtain ⟨b1, b2, b3⟩ := pieceAround_spec L' hb
    obtain ⟨b1', b2', b3'⟩ := pieceAround_spec L' hb'
    have hm : (a.chart x : M) ∈ T ∩ O := ⟨hT, (a.chart x).2⟩
    exact h2 _ a1 _ a1' _ b1 _ b1' x (a3 hx) x' (a3' hx') y (b3 hy) y' (b3' hy')
      (by rw [a2, a2']; exact (a.chart_eq_chart_iff a' hx hx').1 e)
      (by rw [a2, b2]; exact (a.chart_eq_chart_iff b hx hy).1 e')
      (by rw [a2, b2']; exact (a.chart_eq_chart_iff b' hx hy').1 e'')
      (by rw [a2, ← a.coe_chart hx]; exact hm)
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ U ψ h
    obtain ⟨a1, a2, a3⟩ := pieceAround_spec L ha
    obtain ⟨b1, b2, b3⟩ := pieceAround_spec L' hb
    refine (h3 _ a1 _ b1 U ψ (by rw [a2, b2]; exact isLift_of_openAtlas h)).mono
      fun r hr => ⟨⟨hr.1.1, a3 hr.1.2⟩, b3 hr.2.1, ?_⟩
    rw [a2, ← a.coe_chart hr.1.2]
    exact ⟨hr.2.2, (a.chart r).2⟩

open FarTopology.Excision.ParallelFrame (lifts_mul) in
open Classical in
/-- Lifts are isomorphic over a part of the open set if their restrictions are. -/
theorem isCompatible_of_openLift
    (h : (openLift hO L).IsCompatible (openLift hO L') (((↑) : O → M) ⁻¹' T) fun a => τ a.index) :
    L.IsCompatible L' (T ∩ O) τ := by
  obtain ⟨v, h1, h2, h3⟩ := h
  let G : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n →
      Patch A O → Patch A O → Coord n → Coord n → ℍ[ℝ] := fun p q x y a b x' y' =>
    L'.lift (pieceAround L' b) q y' y * v (a, a.dom) (b, b.dom) x' y' *
      L.lift p (pieceAround L a) x x'
  have hind : ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, A.chart p.1 x = A.chart q.1 y →
      A.chart p.1 x ∈ T → ∀ a a' b b' : Patch A O, (∃ p ∈ L.pieces, p.1 = a.index ∧ a.dom ⊆ p.2) →
      (∃ p ∈ L.pieces, p.1 = a'.index ∧ a'.dom ⊆ p.2) →
      (∃ p ∈ L'.pieces, p.1 = b.index ∧ b.dom ⊆ p.2) →
      (∃ p ∈ L'.pieces, p.1 = b'.index ∧ b'.dom ⊆ p.2) → ∀ x₁ ∈ a.dom, ∀ x₂ ∈ a'.dom,
      ∀ y₁ ∈ b.dom, ∀ y₂ ∈ b'.dom, A.chart a.index x₁ = A.chart p.1 x →
      A.chart a'.index x₂ = A.chart p.1 x → A.chart b.index y₁ = A.chart p.1 x →
      A.chart b'.index y₂ = A.chart p.1 x → G p q x y a b x₁ y₁ = G p q x y a' b' x₂ y₂ := by
    intro p hp q hq x hx y hy e hT a a' b b' ha ha' hb hb' x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ e1 e2 e3 e4
    obtain ⟨a1, a2, a3⟩ := pieceAround_spec L ha
    obtain ⟨a1', a2', a3'⟩ := pieceAround_spec L ha'
    obtain ⟨b1, b2, b3⟩ := pieceAround_spec L' hb
    obtain ⟨b1', b2', b3'⟩ := pieceAround_spec L' hb'
    have k := h2 _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩ x₁ hx₁ x₂ hx₂
      y₁ hy₁ y₂ hy₂ ((a.chart_eq_chart_iff a' hx₁ hx₂).2 (e1.trans e2.symm))
      ((a.chart_eq_chart_iff b hx₁ hy₁).2 (e1.trans e3.symm))
      ((a.chart_eq_chart_iff b' hx₁ hy₂).2 (e1.trans e4.symm))
      (show (a.chart x₁ : M) ∈ T by rw [a.coe_chart hx₁, e1]; exact hT)
    have kL := L.lift_comp p hp _ a1 _ a1' x hx x₁ (a3 hx₁) x₂ (a3' hx₂) (by rw [a2, e1])
      (by rw [a2, a2', e1, e2])
    have kL' := L'.lift_comp _ b1 _ b1' q hq y₁ (b3 hy₁) y₂ (b3' hy₂) y hy (by rw [b2, b2', e3, e4])
      (by rw [b2', e4, e])
    have k' : v (a', a'.dom) (b', b'.dom) x₂ y₂ *
        L.lift (pieceAround L a) (pieceAround L a') x₁ x₂ =
      L'.lift (pieceAround L' b) (pieceAround L' b') y₁ y₂ * v (a, a.dom) (b, b.dom) x₁ y₁ := k
    simp only [G]
    rw [← kL, ← kL', mul_assoc (L'.lift _ _ _ _) (L'.lift _ _ _ _), ← k']
    simp only [mul_assoc]
  have hpatch : ∀ p ∈ L.pieces, ∀ x ∈ p.2, A.chart p.1 x ∈ O →
      ∃ a : Patch A O, a.index = p.1 ∧ x ∈ a.dom ∧ a.dom ⊆ p.2 := fun p hp x hx hm =>
    exists_patch ((L.isOpen_piece p hp).2 x hx).1 hm ((L.isOpen_piece p hp).1.mem_nhds hx)
  have hpatch' : ∀ p ∈ L'.pieces, ∀ x ∈ p.2, A.chart p.1 x ∈ O →
      ∃ a : Patch A O, a.index = p.1 ∧ x ∈ a.dom ∧ a.dom ⊆ p.2 := fun p hp x hx hm =>
    exists_patch ((L'.isOpen_piece p hp).2 x hx).1 hm ((L'.isOpen_piece p hp).1.mem_nhds hx)
  let u : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ] :=
    fun p q x y => if h : ∃ a b : Patch A O, (a.index = p.1 ∧ x ∈ a.dom ∧ a.dom ⊆ p.2) ∧
      (b.index = q.1 ∧ y ∈ b.dom ∧ b.dom ⊆ q.2) then
        G p q x y h.choose h.choose_spec.choose x y else 0
  have hu : ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, A.chart p.1 x = A.chart q.1 y →
      A.chart p.1 x ∈ T ∩ O → ∀ a b : Patch A O, (∃ p ∈ L.pieces, p.1 = a.index ∧ a.dom ⊆ p.2) →
      (∃ p ∈ L'.pieces, p.1 = b.index ∧ b.dom ⊆ p.2) → ∀ x₁ ∈ a.dom, ∀ y₁ ∈ b.dom,
      A.chart a.index x₁ = A.chart p.1 x → A.chart b.index y₁ = A.chart p.1 x →
      u p q x y = G p q x y a b x₁ y₁ := by
    intro p hp q hq x hx y hy e hm a b ha hb x₁ hx₁ y₁ hy₁ e1 e2
    obtain ⟨a₀, ha₀⟩ := hpatch p hp x hx hm.2
    obtain ⟨b₀, hb₀⟩ := hpatch' q hq y hy (e ▸ hm.2)
    have h : ∃ a b : Patch A O, (a.index = p.1 ∧ x ∈ a.dom ∧ a.dom ⊆ p.2) ∧
      (b.index = q.1 ∧ y ∈ b.dom ∧ b.dom ⊆ q.2) := ⟨a₀, b₀, ha₀, hb₀⟩
    obtain ⟨k1, k2⟩ := h.choose_spec.choose_spec
    simp only [u, dif_pos h]
    exact hind p hp q hq x hx y hy e hm.1 _ a _ b ⟨p, hp, k1.1.symm, k1.2.2⟩ ha
      ⟨q, hq, k2.1.symm, k2.2.2⟩ hb x k1.2.1 x₁ hx₁ y k2.2.1 y₁ hy₁ (by rw [k1.1]) e1
      (by rw [k2.1, e]) e2
  refine ⟨u, fun p hp q hq x hx y hy e hm => ?_,
    fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hm => ?_,
    fun p hp q hq U ψ hl r₀ hr₀ => ?_⟩
  · obtain ⟨a, ha⟩ := hpatch p hp x hx hm.2
    obtain ⟨b, hb⟩ := hpatch' q hq y hy (e ▸ hm.2)
    have ha' : ∃ p ∈ L.pieces, p.1 = a.index ∧ a.dom ⊆ p.2 := ⟨p, hp, ha.1.symm, ha.2.2⟩
    have hb' : ∃ p ∈ L'.pieces, p.1 = b.index ∧ b.dom ⊆ p.2 := ⟨q, hq, hb.1.symm, hb.2.2⟩
    obtain ⟨a1, a2, a3⟩ := pieceAround_spec L ha'
    obtain ⟨b1, b2, b3⟩ := pieceAround_spec L' hb'
    rw [hu p hp q hq x hx y hy e hm a b ha' hb' x ha.2.1 y hb.2.1 (by rw [ha.1]) (by rw [hb.1, e])]
    have k := lifts_mul (lifts_mul
      (L'.liftsRotation _ b1 q hq y (b3 hb.2.1) y hy (by rw [b2, hb.1]))
      (h1 _ ⟨a, ha', rfl⟩ _ ⟨b, hb', rfl⟩ x ha.2.1 y hb.2.1
        ((a.chart_eq_chart_iff b ha.2.1 hb.2.1).2 (by rw [ha.1, hb.1, e]))
        (show (a.chart x : M) ∈ T by rw [a.coe_chart ha.2.1, ha.1]; exact hm.1)))
      (L.liftsRotation p hp _ a1 x hx x (a3 ha.2.1) (by rw [a2, ha.1]))
    rw [a2, ha.1, b2, hb.1, Q.transition_self _ _ ((L'.isOpen_piece q hq).2 y hy).1,
      P.transition_self _ _ ((L.isOpen_piece p hp).2 x hx).1, one_mul, mul_one] at k
    have k' : LiftsRotation (G p q x y a b x y)
      (Q.transition a.index b.index x y * τ a.index x) := k
    rwa [ha.1, hb.1] at k'
  · obtain ⟨a, ha⟩ := hpatch p hp x hx hm.2
    obtain ⟨b, hb⟩ := hpatch' q hq y hy (e' ▸ hm.2)
    have ha' : ∃ p ∈ L.pieces, p.1 = a.index ∧ a.dom ⊆ p.2 := ⟨p, hp, ha.1.symm, ha.2.2⟩
    have hb' : ∃ p ∈ L'.pieces, p.1 = b.index ∧ b.dom ⊆ p.2 := ⟨q, hq, hb.1.symm, hb.2.2⟩
    obtain ⟨a1, a2, a3⟩ := pieceAround_spec L ha'
    obtain ⟨b1, b2, b3⟩ := pieceAround_spec L' hb'
    rw [hu p hp q hq x hx y hy e' hm a b ha' hb' x ha.2.1 y hb.2.1 (by rw [ha.1])
        (by rw [hb.1, e']),
      hu p' hp' q' hq' x' hx' y' hy' (e.symm.trans e'') (e ▸ hm) a b ha' hb' x ha.2.1 y hb.2.1
        (by rw [ha.1, e]) (by rw [hb.1, ← e', e])]
    simp only [G]
    rw [mul_assoc, L.lift_comp p hp p' hp' _ a1 x hx x' hx' x (a3 ha.2.1) e (by rw [a2, ha.1, e]),
      ← L'.lift_comp _ b1 q hq q' hq' y (b3 hb.2.1) y hy y' hy' (by rw [b2, hb.1])
        (e'.symm.trans e'')]
    simp only [mul_assoc]
  · obtain ⟨⟨hU, hx⟩, hy, hm⟩ := hr₀
    have e := hl.2.2.2.2 r₀ hU
    obtain ⟨a, ha⟩ := hpatch p hp r₀ hx hm.2
    obtain ⟨b, hb⟩ := hpatch' q hq (ψ r₀) hy (e ▸ hm.2)
    have ha' : ∃ p ∈ L.pieces, p.1 = a.index ∧ a.dom ⊆ p.2 := ⟨p, hp, ha.1.symm, ha.2.2⟩
    have hb' : ∃ p ∈ L'.pieces, p.1 = b.index ∧ b.dom ⊆ p.2 := ⟨q, hq, hb.1.symm, hb.2.2⟩
    obtain ⟨a1, a2, a3⟩ := pieceAround_spec L ha'
    obtain ⟨b1, b2, b3⟩ := pieceAround_spec L' hb'
    have hψ : ContinuousOn ψ U := hl.2.2.2.1.continuousOn
    have hN : a.dom ∩ (U ∩ ψ ⁻¹' b.dom) ∈ 𝓝 r₀ :=
      (a.isOpen_dom.inter (hψ.isOpen_inter_preimage hl.1 b.isOpen_dom)).mem_nhds
        ⟨ha.2.1, hU, hb.2.1⟩
    have c1 : ContinuousOn (fun r => L.lift p (pieceAround L a) r (id r)) a.dom :=
      (L.continuousOn_lift p hp _ a1 a.dom id ⟨a.isOpen_dom,
        fun r hr => ha.1 ▸ (a.mem_dom r hr).1.1, fun r hr => a2 ▸ (a.mem_dom r hr).1.1,
        contDiffOn_id, fun r _ => by rw [a2, ha.1, id]⟩).mono
        fun r hr => ⟨⟨hr, ha.2.2 hr⟩, a3 hr⟩
    have c2 : ContinuousOn (fun r => L'.lift (pieceAround L' b) q r (id r)) b.dom :=
      (L'.continuousOn_lift _ b1 q hq b.dom id ⟨b.isOpen_dom,
        fun r hr => b2 ▸ (b.mem_dom r hr).1.1, fun r hr => hb.1 ▸ (b.mem_dom r hr).1.1,
        contDiffOn_id, fun r _ => by rw [b2, hb.1, id]⟩).mono
        fun r hr => ⟨⟨hr, b3 hr⟩, hb.2.2 hr⟩
    have hl' : A.IsLift a.index b.index U ψ := by rwa [ha.1, hb.1]
    have c3 := h3 _ ⟨a, ha', rfl⟩ _ ⟨b, hb', rfl⟩ _ ψ (isLift_openAtlas (hO := hO) hl')
    refine ContinuousWithinAt.mono_of_mem_nhdsWithin (t := {r ∈ U ∩ p.2 | ψ r ∈ q.2 ∧
      A.chart p.1 r ∈ T ∩ O} ∩ (a.dom ∩ (U ∩ ψ ⁻¹' b.dom))) ?_
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hN))
    have c : ContinuousOn (fun r => G p q r (ψ r) a b r (ψ r)) ({r ∈ U ∩ p.2 | ψ r ∈ q.2 ∧
      A.chart p.1 r ∈ T ∩ O} ∩ (a.dom ∩ (U ∩ ψ ⁻¹' b.dom))) :=
      ((c2.comp (hψ.mono fun r hr => hr.1.1.1) fun r hr => hr.2.2.2).mul
        (c3.mono fun r hr => ⟨⟨hr.2, hr.2.1⟩, hr.2.2.2,
          show (a.chart r : M) ∈ T by rw [a.coe_chart hr.2.1, ha.1]; exact hr.1.2.2.1⟩)).mul
        (c1.mono fun r hr => hr.2.1)
    refine (c.congr fun r hr => ?_) r₀ ⟨⟨⟨hU, hx⟩, hy, hm⟩, ha.2.1, hU, hb.2.1⟩
    exact hu p hp q hq r hr.1.1.2 _ hr.1.2.1 (hl.2.2.2.2 r hr.1.1.1).symm hr.1.2.2 a b ha' hb' r
      hr.2.1 _ hr.2.2.2 (by rw [ha.1]) (by rw [hb.1, hl.2.2.2.2 r hr.1.1.1])

/-- Two lifts are isomorphic over a part of the open set exactly if their restrictions are. -/
theorem isCompatible_openLift_iff :
    (openLift hO L).IsCompatible (openLift hO L') (((↑) : O → M) ⁻¹' T) (fun a => τ a.index) ↔
      L.IsCompatible L' (T ∩ O) τ :=
  ⟨isCompatible_of_openLift, isCompatible_openLift⟩

end Manifold

end FurtherTheorems.DottedFoams

end
