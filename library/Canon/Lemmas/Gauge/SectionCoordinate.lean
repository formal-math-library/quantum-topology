/-
The coordinate in the group along a smooth section of a principal bundle.
-/
import Canon.Lemmas.Gauge.TrivializationForm

/-!
# The coordinate along a section

Every point over the domain of a section `s` of a principal bundle is `s x · g` for one element `g`
of the group.  If the section is smooth, then `g` depends smoothly on the point.
-/

open Bundle MulOpposite Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

omit [ChartedSpace HM M] [IsManifold IM ∞ M] [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  [ChartedSpace H G] [LieGroup I ∞ G] in
/-- The group acts freely. -/
theorem op_smul_eq_op_smul_iff {g h : G} {p : P.E} : op g • p = op h • p ↔ g = h := by
  refine ⟨fun e => mul_inv_eq_one.1 (P.eq_one_of_smul_eq (p := p) ?_), fun e => e ▸ rfl⟩
  rw [op_mul, mul_smul, e, smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]

/-- The coordinate in the group along a smooth section is smooth. -/
theorem exists_contMDiffOn_coord (hP : P.IsSmooth IM I I') {U : Set M} {s : M → P.E}
    (hU : IsOpen U) (hs : ContMDiffOn IM I' ∞ s U) (hsp : ∀ x ∈ U, P.proj (s x) = x) :
    ∃ τ : P.E → G, ContMDiffOn I' I ∞ τ (P.proj ⁻¹' U) ∧
      ∀ p, P.proj p ∈ U → ∀ g, op g • s (P.proj p) = p ↔ g = τ p := by
  have h (p : P.E) : ∃ g : G, P.proj p ∈ U → op g • s (P.proj p) = p := by
    by_cases hp : P.proj p ∈ U
    · obtain ⟨g, hg⟩ := P.exists_smul_eq (hsp _ hp)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => (hp h).elim⟩
  choose τ hτ using h
  refine ⟨τ, fun p hp => ?_, fun p hp g => by
    conv_lhs => rhs; rw [← hτ p hp]
    exact op_smul_eq_op_smul_iff⟩
  obtain ⟨e, hpe, heg, he, -⟩ := hP.exists_trivialization (P.proj p)
  have ho : IsOpen (P.proj ⁻¹' (U ∩ e.baseSet)) :=
    (hU.inter e.open_baseSet).preimage P.continuous_proj
  have h1 : ContMDiffAt I' I ∞ (fun q => (e (s (P.proj q))).2⁻¹ * (e q).2) p := by
    have h2 : ContMDiffAt I' (IM.prod I) ∞ (fun q => e (s (P.proj q))) p := by
      refine (he.contMDiffAt (e.open_source.mem_nhds ?_)).comp p
        ((hs.contMDiffAt (hU.mem_nhds hp)).comp p hP.contMDiff_proj.contMDiffAt)
      rw [e.mem_source, hsp _ hp]
      exact hpe
    have h3 : ContMDiffAt I' (IM.prod I) ∞ e p :=
      he.contMDiffAt (e.open_source.mem_nhds (e.mem_source.2 hpe))
    exact h2.snd.inv.mul h3.snd
  refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [ho.mem_nhds ⟨hp, hpe⟩] with q hq
  have h4 := heg (s (P.proj q)) (e.mem_source.2 (by rw [hsp _ hq.1]; exact hq.2)) (τ q)
  rw [hτ q hq.1] at h4
  rw [h4, inv_mul_cancel_left]

end PrincipalBundle
