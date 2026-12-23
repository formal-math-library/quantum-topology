/-
Smooth pull-backs of principal bundles.
-/
import Canon.Lemmas.Gauge.SmoothAtlas
import Canon.Lemmas.Topology.FiberBundle.PrincipalPullback

/-!
# Smooth pull-backs of principal bundles

The pull-back of a smooth principal bundle along a smooth map is a smooth principal bundle, and the
map of the total spaces is smooth.

## Main result

* `PrincipalBundle.IsSmooth.exists_isSmooth_pullback`
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

universe u

namespace PrincipalBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] {P : PrincipalBundle.{u} G B}
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P.E] [IsManifold IP ∞ P.E]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type u} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]

/-- **The pull-back of a smooth principal bundle along a smooth map is smooth.** -/
theorem IsSmooth.exists_isSmooth_pullback (hP : P.IsSmooth IB I IP) {f : C(X, B)}
    (hf : ContMDiff IX IB ∞ f) :
    ∃ (_ : ChartedSpace (ModelProd HX H) (P.pullback f).E)
      (_ : IsManifold (IX.prod I) ∞ (P.pullback f).E),
      (P.pullback f).IsSmooth IX I (IX.prod I) ∧
        ContMDiff (IX.prod I) IP ∞ fun q : (P.pullback f).E => q.1.2 := by
  choose e hbe heg hes hei using fun x => hP.exists_trivialization (f x)
  have hex : ∀ x, ∃ t : Trivialization G (P.pullback f).proj, t.baseSet = f ⁻¹' (e x).baseSet ∧
      ∀ q : (P.pullback f).E, t q = (q.1.1, (e x q.1.2).2) := fun x =>
    P.exists_trivialization_pullback f (e x)
  choose t ht hte using hex
  have hsymm : ∀ i, ∀ z : X × G, z.1 ∈ (t i).baseSet →
      ((t i).toOpenPartialHomeomorph.symm z).1.2 =
        (e i).toOpenPartialHomeomorph.symm (f z.1, z.2) := fun i z hz => by
    have h1 := hte i ((t i).toOpenPartialHomeomorph.symm z)
    rw [(t i).apply_symm_apply ((t i).mem_target.2 hz), Prod.ext_iff] at h1
    have h2 : P.proj ((t i).toOpenPartialHomeomorph.symm z).1.2 = f z.1 :=
      ((t i).toOpenPartialHomeomorph.symm z).2.trans (congrArg f h1.1.symm)
    rw [← h2, h1.2]
    refine ((e i).symm_apply_mk_proj ((e i).mem_source.2 ?_)).symm
    rw [h2, ← mem_preimage, ← ht i]
    exact hz
  have hcomp : ∀ i, ContMDiffOn (IX.prod I) IP ∞
      (fun z : X × G => ((t i).toOpenPartialHomeomorph.symm z).1.2) (t i).target := fun i =>
    ((hei i).comp ((hf.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun z hz =>
      (e i).mem_target.2 (show z.1 ∈ f ⁻¹' (e i).baseSet from
        ht i ▸ (t i).mem_target.1 hz)).congr fun z hz => hsymm i z ((t i).mem_target.1 hz)
  have htg : ∀ i, ∀ q : (P.pullback f).E, q ∈ (t i).source → ∀ g : G,
      (t i (op g • q)).2 = (t i q).2 * g := fun i q hq g => by
    rw [hte, hte]
    refine heg i q.1.2 ((e i).mem_source.2 ?_) g
    rw [q.2, ← mem_preimage, ← ht i]
    exact (t i).mem_source.1 hq
  have hch : ∀ i j, ContMDiffOn (IX.prod I) I ∞
      (fun z => (t j ((t i).toOpenPartialHomeomorph.symm z)).2)
      (((t i).baseSet ∩ (t j).baseSet) ×ˢ univ) := fun i j => by
    refine ((contMDiff_snd.comp_contMDiffOn (hes j)).comp
      ((hcomp i).mono fun z hz => (t i).mem_target.2 hz.1.1) fun z hz => ?_).congr fun z _ =>
        congrArg Prod.snd (hte j _)
    rw [mem_preimage, (e j).mem_source, ((t i).toOpenPartialHomeomorph.symm z).2, ← mem_preimage,
      ← ht j]
    exact mem_of_eq_of_mem ((t i).proj_symm_apply' hz.1.1) hz.1.2
  obtain ⟨cs, im, hs, hts⟩ := exists_isSmooth_of_trivialization (IM := IX) (I := I)
    (P := P.pullback f) t (fun x => ⟨x, ht x ▸ hbe x⟩) htg hch
  refine ⟨cs, im, hs, fun q => ?_⟩
  have hq : q ∈ (t ((P.pullback f).proj q)).source := (t _).mem_source.2 (ht _ ▸ hbe _)
  set i := (P.pullback f).proj q
  refine (((hcomp i).contMDiffAt ((t i).open_target.mem_nhds ((t i).map_source hq))).comp q
    ((hts i).1.contMDiffAt ((t i).open_source.mem_nhds hq))).congr_of_eventuallyEq ?_
  filter_upwards [(t i).open_source.mem_nhds hq] with r hr
  exact congrArg (fun r : (P.pullback f).E => r.1.2)
    ((t i).toOpenPartialHomeomorph.left_inv hr).symm

end PrincipalBundle
