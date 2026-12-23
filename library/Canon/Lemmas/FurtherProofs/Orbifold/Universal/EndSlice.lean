/-
Smooth families of sections over orbifolds carried along identifications.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification

/-!
# Smooth families and identifications

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.contMDiffOn_read`: identifications carry
  smooth families to smooth families.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F' : MetricBundle T' V} {F : MetricBundle T V}
  {j : OpenPartialHomeomorph X' X}

/-- Near each point a smooth section which is carried along an identification is read through one
smooth map. -/
private theorem IsIdentification.exists_read_comp (h : F'.IsIdentification F j) {y : Cover I' X'}
    (hy : proj y ∈ j.source) {l : T'.cover.Index} (hl : y ∈ T'.cover.source l) :
    ∃ (φ : Cover I' X' → Cover I X) (A : Cover I' X' → V →L[ℝ] V) (i : T.cover.Index),
      ContMDiffAt I' I ∞ φ y ∧ ContMDiffAt I' 𝓘(ℝ, V →L[ℝ] V) ∞ A y ∧ φ y ∈ T.cover.source i ∧
        ∀ᶠ z in 𝓝 y, ∀ f, F.IsSmooth f → F'.cover.read l ((f ∘ j) ∘ proj) z =
          A z (F.cover.read i (f ∘ proj) (φ z)) := by
  obtain ⟨e, he⟩ := h _ hy
  set k := T'.cover.index (lift (proj y))
  set i := T.cover.index (lift (j (proj y)))
  have hk : lift (proj y) ∈ T'.cover.source k := T'.cover.mem_source_index _
  have hi : lift (j (proj y)) ∈ T.cover.source i := T.cover.mem_source_index _
  obtain ⟨D, hD, hD'⟩ := he.exists_inverse hi hk
  set m := base y
  have hm : lift (proj y) ∈ (move m).source := lift_mem_source y
  have hmy : move m (lift (proj y)) = y := move_base y
  have hmt : y ∈ (move m).target := hmy ▸ (move m).map_source hm
  have hms : (move m).symm y = lift (proj y) := by
    rw [← hmy, (move m).left_inv hm, hmy]
  have hs {z : Cover I' X'} (hz : z ∈ (move m).target) : ContMDiffAt I' I' ∞ (move m).symm z :=
    (contMDiffOn_move_symm m).contMDiffAt ((move m).open_target.mem_nhds hz)
  have ht : Tendsto (move m).symm (𝓝 y) (𝓝 (lift (proj y))) := by
    have h1 := (hs hmt).continuousAt.tendsto
    rwa [hms] at h1
  have hky : y ∈ T'.cover.source (T'.carry m k) := by
    have h1 := T'.mem_source_carry hm hk
    rwa [hmy] at h1
  refine ⟨e ∘ (move m).symm, fun z => (F'.cover.change l (T'.carry m k) z).comp
    (D ((move m).symm z)), i, ?_, ?_, ?_, ?_⟩
  · exact (hms ▸ he.contMDiffAt he.lift_mem_source).comp y (hs hmt)
  · exact (F'.cover.contMDiffAt_change hl hky).clm_comp ((hms ▸ hD.self_of_nhds).comp y (hs hmt))
  · rwa [Function.comp_apply, hms, he.apply_lift]
  have h1 : ∀ᶠ z in 𝓝 y, (z ∈ T'.cover.source l ∧ z ∈ T'.cover.source (T'.carry m k)) ∧
      (proj z ∈ j.source ∧ z ∈ (move m).target) ∧ ((move m).symm z ∈ e.source ∧
        (move m).symm z ∈ T'.cover.source k) ∧ e ((move m).symm z) ∈ T.cover.source i ∧
          ContMDiffAt I' 𝓘(ℝ, V →L[ℝ] V) ∞ D ((move m).symm z) ∧
            ((move m).symm z ∈ regular → (F'.cover.transition F.cover e i k
              ((move m).symm z)).inverse = D ((move m).symm z)) := by
    filter_upwards [(T'.cover.isOpen_source l).mem_nhds hl,
      (T'.cover.isOpen_source _).mem_nhds hky,
      continuous_proj.continuousAt.eventually (j.open_source.mem_nhds hy),
      (move m).open_target.mem_nhds hmt,
      ht.eventually (e.open_source.mem_nhds he.lift_mem_source),
      ht.eventually ((T'.cover.isOpen_source k).mem_nhds hk),
      (he.tendsto_lift.comp ht).eventually ((T.cover.isOpen_source i).mem_nhds hi),
      ht.eventually hD, ht.eventually (eventually_nhdsWithin_iff.1 hD')]
      with z a1 a2 a3 a4 a5 a6 a7 a8 a9
      using ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, a7, a8, fun h => a9 (.inr h)⟩
  obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 h1
  filter_upwards [hOo.mem_nhds hyO] with z hz f hf
  obtain ⟨⟨hzl, hzk⟩, ⟨hzj, hzt⟩, ⟨hze, -⟩, hzi, hzD, -⟩ := hO z hz
  refine (eventuallyEq_of_contMDiffAt (I := I') (a := ∞) (b := ∞)
    (g := F'.cover.read l ((f ∘ j) ∘ proj)) (h := fun w => ((F'.cover.change l (T'.carry m k)
      w).comp (D ((move m).symm w))) (F.cover.read i (f ∘ proj) (e ((move m).symm w))))
        ?_ ?_ ?_).eq_of_nhds
  · exact (InstantonKnot.MetricBundle.isSmoothAt_iff (F := F'.cover) hzl).1
      (isSmoothAt_proj.1 ((h.isSmoothAt_comp_iff hzj).2 (hf.isSmoothAt _)))
  · exact ((F'.cover.contMDiffAt_change hzl hzk).clm_comp (hzD.comp z (hs hzt))).clm_apply
      ((hf.contMDiffAt hzi).comp z ((he.contMDiffAt hze).comp z (hs hzt)))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hOo.mem_nhds hz), self_mem_nhdsWithin] with w hw hwr
  obtain ⟨⟨hwl, hwk⟩, ⟨hwj, hwt⟩, ⟨hwe, hwk'⟩, -, -, hwD⟩ := hO w hw
  have h2 : (move m).symm w ∈ regular := by
    rw [← move_mem_regular_iff m ((move m).map_target hwt), (move m).right_inv hwt]
    exact hwr
  have h3 := read_carry (F := F') ⟨(move m).map_target hwt, .inl h2⟩ hwk' (f ∘ j)
  rw [(move m).right_inv hwt] at h3
  rw [ContinuousLinearMap.comp_apply, ← hwD h2, ← he.read_comp hwe, ← h3,
    InstantonKnot.MetricBundle.change_read]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}

/-- **Smooth families are carried to smooth families** by an identification. -/
theorem IsIdentification.contMDiffOn_read (h : F'.IsIdentification F j) {B : P → X → V}
    (hB : F.IsSmoothFamily U B) (l : T'.cover.Index) : ContMDiffOn (𝓘(ℝ, P).prod I') 𝓘(ℝ, V) ∞
      (fun z : P × Cover I' X' => F'.cover.read l ((B z.1 ∘ j) ∘ proj) z.2)
        (U ×ˢ (proj ⁻¹' j.source ∩ T'.cover.source l)) := by
  rintro ⟨p, y⟩ ⟨hp, hy, hl⟩
  obtain ⟨φ, A, i, hφ, hA, hi, h1⟩ := h.exists_read_comp hy hl
  have h2 : ContMDiffWithinAt (𝓘(ℝ, P).prod I') 𝓘(ℝ, V) ∞ (fun z : P × Cover I' X' =>
      F.cover.read i (B z.1 ∘ proj) (φ z.2)) (U ×ˢ (proj ⁻¹' j.source ∩ T'.cover.source l))
      (p, y) := by
    have h3 : ContMDiffWithinAt (𝓘(ℝ, P).prod I') (𝓘(ℝ, P).prod I) ∞
        (fun z : P × Cover I' X' => (z.1, φ z.2))
        ((fun z => (z.1, φ z.2)) ⁻¹' (U ×ˢ T.cover.source i)) (p, y) :=
      (contMDiffAt_fst.prodMk (hφ.comp (p, y) contMDiffAt_snd)).contMDiffWithinAt
    refine (ContMDiffWithinAt.comp (p, y) (hB i (p, φ y) ⟨hp, hi⟩) h3
      fun z hz => hz).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hφ.continuousAt.comp
      continuousAt_snd).preimage_mem_nhds ((T.cover.isOpen_source i).mem_nhds hi))] with z hz hz'
    exact ⟨hz.1, hz'⟩
  refine (((hA.comp (p, y) contMDiffAt_snd).contMDiffWithinAt).clm_apply
    h2).congr_of_eventuallyEq_of_mem ?_ ⟨hp, hy, hl⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (continuousAt_snd.eventually h1)]
    with z hz hz' using hz' _ (hB.isSmooth hz.1)

end FurtherProofs.Orbifold.MetricBundle
