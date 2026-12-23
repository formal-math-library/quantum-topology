/-
Principal bundles with smooth changes of trivialisation.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Lemmas.Manifold.ComposedCharts

/-!
# Smooth structures on principal bundles

A principal bundle over a manifold, with equivariant local trivialisations whose changes are smooth,
is a smooth principal bundle in which these trivialisations are diffeomorphisms.

## Main result

* `PrincipalBundle.exists_isSmooth_of_trivialization`
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

universe u

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] {P : PrincipalBundle.{u} G M} {ι : Type*}

/-- **Smooth changes of trivialisation make a principal bundle smooth.** -/
theorem exists_isSmooth_of_trivialization (t : ι → Trivialization G P.proj)
    (hb : ∀ x, ∃ i, x ∈ (t i).baseSet)
    (hg : ∀ i, ∀ p ∈ (t i).source, ∀ g : G, (t i (op g • p)).2 = (t i p).2 * g)
    (hs : ∀ i j, ContMDiffOn (IM.prod I) I ∞
      (fun z => (t j ((t i).toOpenPartialHomeomorph.symm z)).2)
      (((t i).baseSet ∩ (t j).baseSet) ×ˢ univ)) :
    ∃ (_ : ChartedSpace (ModelProd HM H) P.E) (_ : IsManifold (IM.prod I) ∞ P.E),
      P.IsSmooth IM I (IM.prod I) ∧ ∀ i, ContMDiffOn (IM.prod I) (IM.prod I) ∞ (t i) (t i).source ∧
        ContMDiffOn (IM.prod I) (IM.prod I) ∞ (t i).toOpenPartialHomeomorph.symm (t i).target := by
  choose k hk using hb
  let _ : ChartedSpace (M × G) P.E :=
    { atlas := range fun i => (t i).toOpenPartialHomeomorph
      chartAt := fun p => (t (k (P.proj p))).toOpenPartialHomeomorph
      mem_chart_source := fun p => (t _).mem_source.2 (hk _)
      chart_mem_atlas := fun p => mem_range_self _ }
  have hc : ∀ e ∈ atlas (M × G) P.E, ∀ e' ∈ atlas (M × G) P.E,
      ContMDiffOn (IM.prod I) (IM.prod I) ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have hsrc : ∀ z ∈ ((t i).toOpenPartialHomeomorph.symm ≫ₕ (t j).toOpenPartialHomeomorph).source,
        z.1 ∈ (t i).baseSet ∧ (t i).toOpenPartialHomeomorph.symm z ∈ (t j).source := fun z hz =>
      ⟨(t i).mem_target.1 hz.1, hz.2⟩
    have hpr : ∀ z : M × G, z.1 ∈ (t i).baseSet →
        P.proj ((t i).toOpenPartialHomeomorph.symm z) = z.1 := fun z hz =>
      (t i).proj_symm_apply' hz
    refine (contMDiffOn_fst.prodMk ((hs i j).mono fun z hz =>
      ⟨⟨(hsrc z hz).1, ?_⟩, mem_univ _⟩)).congr fun z hz => Prod.ext ?_ rfl
    · rw [← hpr z (hsrc z hz).1]
      exact (t j).mem_source.1 (hsrc z hz).2
    · exact ((t j).coe_fst (hsrc z hz).2).trans (hpr z (hsrc z hz).1)
  let _ : ChartedSpace (ModelProd HM H) P.E := ChartedSpace.comp (ModelProd HM H) (M × G) P.E
  have hM : IsManifold (IM.prod I) ∞ P.E := Manifold.isManifold_comp hc
  have ht : ∀ i, ContMDiffOn (IM.prod I) (IM.prod I) ∞ (t i) (t i).source := fun i =>
    Manifold.contMDiffOn_of_mem_atlas_comp hc (mem_range_self i)
  have hts : ∀ i, ContMDiffOn (IM.prod I) (IM.prod I) ∞
      (t i).toOpenPartialHomeomorph.symm (t i).target := fun i =>
    Manifold.contMDiffOn_symm_of_mem_atlas_comp hc (mem_range_self i)
  have hπ : ContMDiff (IM.prod I) IM ∞ P.proj := fun p => by
    have hp := (t (k (P.proj p))).mem_source.2 (hk (P.proj p))
    refine (contMDiffAt_fst.comp p ((ht _).contMDiffAt
      ((t _).open_source.mem_nhds hp))).congr_of_eventuallyEq ?_
    filter_upwards [(t _).open_source.mem_nhds hp] with q hq
    exact ((t _).coe_fst hq).symm
  refine ⟨_, hM, ⟨hπ, fun b => ⟨t (k b), hk b, hg _, ht _, hts _⟩, fun z => ?_⟩, fun i =>
    ⟨ht i, hts i⟩⟩
  set e := t (k (P.proj z.1))
  have hz : z.1 ∈ e.source := e.mem_source.2 (hk _)
  have h1 : ContMDiffAt ((IM.prod I).prod I) (IM.prod I) ∞
      (fun w : P.E × G => (P.proj w.1, (e w.1).2 * w.2)) z :=
    (hπ.comp contMDiff_fst).contMDiffAt.prodMk ((contMDiffAt_snd.comp z
      (((ht _).contMDiffAt (e.open_source.mem_nhds hz)).comp z contMDiffAt_fst)).mul
        contMDiffAt_snd)
  have h2 : (P.proj z.1, (e z.1).2 * z.2) ∈ e.target := e.mem_target.2 (hk _)
  refine (((hts _).contMDiffAt (e.open_target.mem_nhds h2)).comp z h1).congr_of_eventuallyEq ?_
  filter_upwards [(e.open_source.preimage continuous_fst).mem_nhds hz] with w hw
  have hw' : op w.2 • w.1 ∈ e.source := by
    rw [e.mem_source, P.proj_smul]
    exact e.mem_source.1 hw
  rw [Function.comp_apply, ← hg _ _ hw, ← P.proj_smul (op w.2) w.1]
  exact (e.symm_apply_mk_proj hw').symm

end PrincipalBundle
