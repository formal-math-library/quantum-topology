/-
Orbifolds from charts which are quotients by finite groups.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Presentation
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Space
import Canon.Lemmas.FieldTheoryResults.RTDefect.SheetUnion

/-!
# Orbifolds from charts

Let a space be covered by open sets which are quotients of manifolds by finite groups, and let the
identity lift to a local diffeomorphism of these manifolds near each common point.  Then the space
is an orbifold, with the disjoint union of the manifolds over it.

## Main definitions

* `FurtherProofs.Orbifold.IsOrbifoldAtlas`: such charts.
* `FurtherProofs.Orbifold.IsOrbifoldAtlas.orbifoldSpace`: the orbifold.

## Main result

* `FurtherProofs.Orbifold.IsOrbifoldAtlas.isPresentation`: the disjoint union presents the space.
-/

open scoped Manifold ContDiff Topology
open Set Function Module MeasureTheory Topology FieldTheoryResults.RTDefect

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {ι : Type} {N : ι → Type} [∀ i, TopologicalSpace (N i)]

section Sigma

variable {i j : ι} [Nonempty (N i)] [Nonempty (N j)]

/-- The inclusion of a member of a family in the disjoint union. -/
private def member (i : ι) [Nonempty (N i)] : OpenPartialHomeomorph (N i) (Σ i, N i) :=
  (IsOpenEmbedding.sigmaMk (i := i)).toOpenPartialHomeomorph (Sigma.mk i)

private theorem member_symm_mk (y : N i) : (member i).symm ⟨i, y⟩ = y :=
  (member i).left_inv (mem_univ y)

/-- A partial homeomorphism between members of a family as one of the disjoint union. -/
def sigmaMove (φ : OpenPartialHomeomorph (N i) (N j)) :
    OpenPartialHomeomorph (Σ i, N i) (Σ i, N i) := (member i).symm.trans (φ.trans (member j))

variable {φ : OpenPartialHomeomorph (N i) (N j)}

theorem sigmaMove_mk (y : N i) : sigmaMove φ ⟨i, y⟩ = ⟨j, φ y⟩ :=
  congrArg (fun z => (⟨j, φ z⟩ : Σ i, N i)) (member_symm_mk y)

theorem mem_source_sigmaMove {q : Σ i, N i} :
    q ∈ (sigmaMove φ).source ↔ ∃ y ∈ φ.source, ⟨i, y⟩ = q := by
  constructor
  · rintro ⟨⟨y, -, rfl⟩, h, -⟩
    exact ⟨y, (congrArg (· ∈ φ.source) (member_symm_mk y)).mp h, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, mem_univ y, rfl⟩, (congrArg (· ∈ φ.source) (member_symm_mk y)).mpr hy, mem_univ _⟩

variable [∀ i, ChartedSpace H (N i)] [∀ i, IsManifold I ∞ (N i)]

private theorem contMDiffOn_member_symm : letI := sigmaChartedSpace (H := H) N
    ContMDiffOn I I ∞ (member (N := N) i).symm (member (N := N) i).target := by
  let _ := sigmaChartedSpace (H := H) N
  rintro q ⟨y, -, rfl⟩
  obtain ⟨Φ, hy, hΦ⟩ := isLocalDiffeomorph_sigmaMk N I (n := ∞) i y
  have h1 : ContMDiffAt I I ∞ Φ.symm (Φ y) :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hy))
  rw [← hΦ hy] at h1
  refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [Φ.open_target.mem_nhds (hΦ hy ▸ Φ.map_source hy)] with z hz
  have h2 := (hΦ (Φ.map_target hz)).trans (Φ.right_inv hz)
  conv_lhs => rw [← h2]
  exact member_symm_mk _

theorem contMDiffOn_sigmaMove (hφ : ContMDiffOn I I ∞ φ φ.source) :
    letI := sigmaChartedSpace (H := H) N
    ContMDiffOn I I ∞ (sigmaMove φ) (sigmaMove φ).source := by
  let _ := sigmaChartedSpace (H := H) N
  exact (isLocalDiffeomorph_sigmaMk N I (n := ∞) j).contMDiff.comp_contMDiffOn
    (hφ.comp (contMDiffOn_member_symm.mono inter_subset_left) fun q hq => hq.2.1)

theorem symm_sigmaMove : (sigmaMove φ).symm = sigmaMove φ.symm := by
  rw [sigmaMove, sigmaMove]
  simp [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]

end Sigma

variable [FiniteDimensional ℝ E] [∀ i, ChartedSpace H (N i)] {G : ι → Type} [∀ i, Group (G i)]
  [∀ i, MulAction (G i) (N i)] {X : Type*} [TopologicalSpace X]

/-- An element of the group which fixes the points of an open set is the identity. -/
theorem IsFiniteQuotient.eq_one_of_eventually [I.Boundaryless] {G N : Type*} [Group G]
    [TopologicalSpace N] [ChartedSpace H N] [MulAction G N] {p : N → X}
    (h : IsFiniteQuotient I G p) {g : G} {u : N} (hg : ∀ᶠ v in 𝓝 u, g • v = v) : g = 1 := by
  borelize E
  by_contra hn
  have h1 : IsOpen ((extChartAt I u).target ∩
      (extChartAt I u).symm ⁻¹' interior {v | g • v = v}) :=
    (continuousOn_extChartAt_symm u).isOpen_inter_preimage (isOpen_extChartAt_target u)
      isOpen_interior
  refine (h1.measure_pos (finBasis ℝ E).addHaar ⟨_, mem_extChartAt_target u, ?_⟩).ne'
    (measure_mono_null ?_ (h.null_fixed u hn))
  · rw [mem_preimage, extChartAt_to_inv]
    exact mem_interior_iff_mem_nhds.2 hg
  · exact fun z hz => ⟨hz.1, interior_subset (s := {v | g • v = v}) hz.2⟩

/-- The maps `p i` are charts of an orbifold: they are the projections of manifolds to their
quotients by finite groups, which are open sets, and the identity lifts near each common point. -/
structure IsOrbifoldAtlas (I : ModelWithCorners ℝ E H) (G : ι → Type) [∀ i, Group (G i)]
    [∀ i, MulAction (G i) (N i)] (p : ∀ i, N i → X) : Prop where
  isFiniteQuotient (i : ι) : IsFiniteQuotient I (G i) (rangeFactorization (p i))
  isOpen_range (i : ι) : IsOpen (range (p i))
  exists_eq (x : X) : ∃ i y, p i y = x
  exists_lift {i j : ι} {y : N i} {z : N j} : i ≠ j → p i y = p j z →
    ∃ φ : OpenPartialHomeomorph (N i) (N j), ContMDiffOn I I ∞ φ φ.source ∧
      ContMDiffOn I I ∞ φ.symm φ.target ∧ (∀ u ∈ φ.source, p j (φ u) = p i u) ∧
      ∃ u ∈ φ.source, p i u = p i y

namespace IsOrbifoldAtlas

variable {p : ∀ i, N i → X} (h : IsOrbifoldAtlas I G p)
include h

theorem continuous (i : ι) : Continuous (p i) :=
  continuous_subtype_val.comp (h.isFiniteQuotient i).continuous

theorem isOpenMap (i : ι) : IsOpenMap (p i) :=
  (h.isOpen_range i).isOpenMap_subtype_val.comp (h.isFiniteQuotient i).isOpenMap

theorem eq_iff {i : ι} {y z : N i} : p i y = p i z ↔ ∃ g : G i, g • y = z :=
  Subtype.ext_iff.symm.trans (h.isFiniteQuotient i).eq_iff

variable [∀ i, IsManifold I ∞ (N i)]

omit h [FiniteDimensional ℝ E] [TopologicalSpace X] in
private theorem isMove_sigmaMove {i j : ι} [Nonempty (N i)] [Nonempty (N j)]
    {φ : OpenPartialHomeomorph (N i) (N j)} (h1 : ContMDiffOn I I ∞ φ φ.source)
    (h2 : ContMDiffOn I I ∞ φ.symm φ.target) (h3 : ∀ u ∈ φ.source, p j (φ u) = p i u) :
    letI := sigmaChartedSpace (H := H) N
    IsMove I (fun q : Σ i, N i => p q.1 q.2) (sigmaMove φ) := by
  let _ := sigmaChartedSpace (H := H) N
  refine ⟨contMDiffOn_sigmaMove h1, ?_, fun {q} hq => ?_⟩
  · rw [← (sigmaMove φ).symm_source, symm_sigmaMove]
    exact contMDiffOn_sigmaMove h2
  · obtain ⟨y, hy, rfl⟩ := mem_source_sigmaMove.1 hq
    rw [sigmaMove_mk]
    exact h3 y hy

private theorem isMove_smul {i : ι} [Nonempty (N i)] (g : G i) :
    letI := sigmaChartedSpace (H := H) N
    IsMove I (fun q : Σ i, N i => p q.1 q.2) (sigmaMove ((h.isFiniteQuotient i).move g)) :=
  isMove_sigmaMove ((h.isFiniteQuotient i).contMDiff_smul g).contMDiffOn
    ((h.isFiniteQuotient i).contMDiff_smul g⁻¹).contMDiffOn fun _ _ => (h.eq_iff.2 ⟨g, rfl⟩).symm

private theorem exists_isMove {q r : Σ i, N i} (e : p q.1 q.2 = p r.1 r.2) :
    letI := sigmaChartedSpace (H := H) N
    ∃ φ, IsMove I (fun q : Σ i, N i => p q.1 q.2) φ ∧ q ∈ φ.source ∧ φ q = r := by
  let _ := sigmaChartedSpace (H := H) N
  obtain ⟨i, y⟩ := q
  obtain ⟨j, z⟩ := r
  have : Nonempty (N i) := ⟨y⟩
  have : Nonempty (N j) := ⟨z⟩
  have hg {i : ι} [Nonempty (N i)] {y z : N i} (e : p i y = p i z) :
      ∃ φ, IsMove I (fun q : Σ i, N i => p q.1 q.2) φ ∧ ⟨i, y⟩ ∈ φ.source ∧ φ ⟨i, y⟩ = ⟨i, z⟩ := by
    obtain ⟨g, rfl⟩ := h.eq_iff.1 e
    exact ⟨_, h.isMove_smul g, mem_source_sigmaMove.2 ⟨y, mem_univ y, rfl⟩, sigmaMove_mk y⟩
  obtain rfl | hij := eq_or_ne i j
  · exact hg e
  · obtain ⟨φ, h1, h2, h3, u, hu, hup⟩ := h.exists_lift hij e
    exact ((hg hup.symm).isMove_trans ⟨_, isMove_sigmaMove h1 h2 h3,
      mem_source_sigmaMove.2 ⟨u, hu, rfl⟩, sigmaMove_mk u⟩).isMove_trans
        (hg ((h3 _ hu).trans (hup.trans e)))

variable [∀ i, T2Space (N i)] [∀ i, Finite (G i)]

omit [∀ i, IsManifold I ∞ (N i)] in
theorem isRegularPoint {i : ι} {y : N i} (hy : ∀ g : G i, g • y = y → g = 1) :
    IsRegularPoint (fun q : Σ i, N i => p q.1 q.2) ⟨i, y⟩ := by
  have := (h.isFiniteQuotient i).continuousConstSMul
  obtain ⟨W, hW, hyW, -, h1⟩ := exists_isOpen_stabilizer (G := G i) y
  refine ⟨Sigma.mk i '' W, (isOpenMap_sigmaMk W hW).mem_nhds ⟨y, hyW, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ e
  obtain ⟨g, rfl⟩ := h.eq_iff.1 e
  rw [hy g (h1 g u hu hv), one_smul]

/-- **The disjoint union of the manifolds presents the space** as an orbifold. -/
theorem isPresentation [I.Boundaryless] : letI := sigmaChartedSpace (H := H) N
    IsPresentation I fun q : Σ i, N i => p q.1 q.2 := by
  let _ := sigmaChartedSpace (H := H) N
  refine ⟨continuous_sigma h.continuous, isOpenMap_sigma.2 h.isOpenMap, fun x => ?_,
    h.exists_isMove, ?_, ?_⟩
  · obtain ⟨i, y, e⟩ := h.exists_eq x
    exact ⟨⟨i, y⟩, e⟩
  · rintro ⟨i, y⟩
    classical
    have : Nonempty (N i) := ⟨y⟩
    have := (h.isFiniteQuotient i).continuousConstSMul
    obtain ⟨W, hW, hyW, h1, h2⟩ := exists_isOpen_stabilizer (G := G i) y
    let m (g : G i) := sigmaMove ((h.isFiniteQuotient i).move g)
    have hm (g : G i) (u : N i) : m g ⟨i, u⟩ = ⟨i, g • u⟩ := sigmaMove_mk u
    obtain ⟨s, hs⟩ : ∃ s : Finset (OpenPartialHomeomorph (Σ i, N i) (Σ i, N i)),
        ∀ {φ}, φ ∈ s ↔ ∃ g : G i, g • y = y ∧ m g = φ :=
      ⟨(toFinite {g : G i | g • y = y}).toFinset.image m, by simp⟩
    refine ⟨Sigma.mk i '' W, s, ⟨y, hyW, rfl⟩, ⟨isOpenMap_sigmaMk W hW, fun hφ => ?_, fun hφ => ?_,
      fun hφ => ?_, ?_, ?_⟩⟩
    · obtain ⟨g, -, rfl⟩ := hs.1 hφ
      exact h.isMove_smul g
    · obtain ⟨g, -, rfl⟩ := hs.1 hφ
      rintro _ ⟨u, -, rfl⟩
      exact mem_source_sigmaMove.2 ⟨u, mem_univ u, rfl⟩
    · obtain ⟨g, hgy, rfl⟩ := hs.1 hφ
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨g • u, h1 g hgy hu, (hm g u).symm⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨⟨v, hv, rfl⟩, e⟩
      obtain ⟨g, rfl⟩ := h.eq_iff.1 (mem_singleton_iff.1 e).symm
      exact ⟨m g, hs.2 ⟨g, h2 g u hu hv, rfl⟩, hm g u⟩
    · rintro _ ⟨u, hu, rfl⟩ ⟨V, hV, hi⟩ φ hφ ψ hψ e
      obtain ⟨g, -, rfl⟩ := hs.1 hφ
      obtain ⟨k, -, rfl⟩ := hs.1 hψ
      have e1 : g • u = k • u := by simpa [hm] using e
      have h3 : (k⁻¹ * g) • u = u := by rw [mul_smul, e1, inv_smul_smul]
      have h4 : k⁻¹ * g = 1 := by
        refine (h.isFiniteQuotient i).eq_one_of_eventually (u := u) ?_
        have h5 : Sigma.mk i ⁻¹' V ∈ 𝓝 u := continuous_sigmaMk.continuousAt.preimage_mem_nhds hV
        filter_upwards [h5, (continuous_const_smul (k⁻¹ * g)).continuousAt.preimage_mem_nhds
          (h3.symm ▸ h5)] with v hv hv'
        have h6 := hi hv' hv (h.eq_iff.2 ⟨(k⁻¹ * g)⁻¹, inv_smul_smul _ _⟩)
        simpa using h6
      rw [inv_mul_eq_one] at h4
      rw [h4]
  · intro _ _ ⟨i, c⟩
    refine measure_mono_null (t := ⋃ g : {g : G i // g ≠ 1}, {z ∈ (extChartAt I c).target |
      (g : G i) • (extChartAt I c).symm z = (extChartAt I c).symm z}) ?_
      (measure_iUnion_null fun g => (h.isFiniteQuotient i).null_fixed c g.2)
    rintro z ⟨hz, hz'⟩
    obtain ⟨g, hg⟩ := not_forall.1 fun h1 =>
      hz' (h.isRegularPoint (y := (extChartAt I c).symm z) h1)
    exact mem_iUnion.2 ⟨⟨g, fun h1 => hg fun _ => h1⟩, hz, (Classical.not_imp.1 hg).1⟩

variable [Countable ι] [∀ i, SigmaCompactSpace (N i)] [T2Space X] [I.Boundaryless]

/-- **The orbifold** with the given charts. -/
@[implicit_reducible]
def orbifoldSpace : OrbifoldSpace I X :=
  letI := sigmaChartedSpace (H := H) N
  haveI := isManifold_sigmaChartedSpace N I (n := ∞)
  letI : MeasurableSpace (Σ i, N i) := borel _
  haveI : BorelSpace (Σ i, N i) := ⟨rfl⟩
  h.isPresentation.orbifoldSpace

end IsOrbifoldAtlas

end FurtherProofs.Orbifold
