/-
Completions of the smooth sections over a cylinder and the charts of a bifold atlas.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.CompactCovers
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.ConvexJoint
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.FlowLines
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Index
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SobolevIndex

/-!
# Completions and the charts of an atlas

The smooth sections with compact support over the cylinder on a closed bifold are determined by
their restrictions to some charts which cover, and have the same completions as these.  So the
linearised flow equation along a trajectory is a Fredholm operator on completions over all charts if
it is one over charts with convex domains.

## Main definition

* `InstantonWeb.partSections`: smooth sections with compact support and their restrictions.

## Main result

* `InstantonWeb.exists_isFredholm_completion`: the linearised flow equation on completions.
-/

open scoped Manifold ContDiff
open Set Manifold GaugeAnalysis
open ContinuousLinearMap (IsFredholm)
open InstantonFloer.Admissible
open FurtherProofs.InstantonKnot.Official (testSubmodule testSections_subset_cylinderSections)
open FurtherProofs.Orbifold.Official (IsTestCompletion exists_isFredholm_of_convex)

noncomputable section

namespace InstantonWeb

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}

section Sections

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {ι : Type} {κ : ι → A.Index} {hκ : A.Covers κ} (hi : κ.Injective) {Q : BifoldBundle A}
  {B : FrameOneForm A} (hB : Q.IsConnection B)

include hi hB in
/-- **Restriction is a bijection of the smooth sections with compact support.** -/
theorem bijOn_testSubmodule :
    BijOn (partPath hκ) (testSubmodule Q) (testSubmodule (Q.part hκ)) := by
  have h := bijOn_partPath (hκ := hκ) hi hB
  refine ⟨fun u hu => ⟨(h.mapsTo (testSections_subset_cylinderSections hu)).1,
    fun j => hu.2.1 (κ j), hu.2.2.imp fun R hR t ht => congrArg (a₁ := u t) (a₂ := 0)
      (fun v : FramePair A => (v.1 ∘ κ, v.2 ∘ κ)) (hR t ht)⟩,
    h.injOn.mono testSections_subset_cylinderSections, fun v hv => ?_⟩
  obtain ⟨u, hu, rfl⟩ := h.surjOn (testSections_subset_cylinderSections hv)
  refine ⟨u, ⟨hu.1, fun i => (hu.2.1 i).1.prodMk (contDiffOn_pi.2 (hu.2.1 i).2),
    hv.2.2.imp fun R hR t ht => Prod.ext ?_ ?_⟩, rfl⟩
  · exact funext fun i => funext fun x => (hu.1 t).1.eq_zero_of_part hκ fun j y _ _ =>
      congrFun (congrFun (congrArg Prod.fst (hR t ht)) j) y
  · exact funext fun i => funext fun x => (hu.1 t).2.eq_zero_of_part hκ fun j y _ _ =>
      congrFun (congrFun (congrArg Prod.snd (hR t ht)) j) y

/-- **The smooth sections with compact support and their restrictions** to some charts. -/
def partSections : testSubmodule Q ≃ₗ[ℝ] testSubmodule (Q.part hκ) :=
  have h := bijOn_testSubmodule (hκ := hκ) hi hB
  LinearEquiv.ofBijective ((partPath hκ).restrict h.mapsTo)
    ⟨fun u v e => Subtype.ext (h.injOn u.2 v.2 (congrArg Subtype.val e)), fun v =>
      (h.surjOn v.2).elim fun u hu => ⟨⟨u, hu.1⟩, Subtype.ext hu.2⟩⟩

/-- The norms of restricted sections. -/
theorem exists_totalNormSq_part [CompactSpace M] (k : ℕ) :
    ∃ C ∈ compactCovers A, ∃ C' ∈ compactCovers (A.part hκ), ∀ u : testSubmodule Q,
      totalNormSq C' 0 k (partSections hi hB u) = totalNormSq C 0 k u := by
  obtain ⟨C, hC, D, hD, h⟩ := exists_compactCovers_part hκ hi
  refine ⟨_, hD, C, hC, fun u => Eq.trans ?_ (Finset.sum_map _ _ _).symm⟩
  exact Finset.sum_congr rfl fun j _ => congrArg (normSq 0 k (κ j) · u) (h j).symm

end Sections

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M}
  {A : BifoldAtlas 3 I M S} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Part

variable {ι : Type} {κ : ι → A.Index} {hκ : A.Covers κ} (hi : κ.Injective) {Q : BifoldBundle A}
  {B : FrameOneForm A} (hB : Q.IsConnection B) [CompactSpace M] [T2Space M] {k : ℕ}

/-- Completions of the restricted sections are completions of the sections. -/
theorem isTestCompletion_part {J : testSubmodule (Q.part hκ) →ₗ[ℝ] E}
    (h : IsTestCompletion k J) :
    IsTestCompletion k (J ∘ₗ (partSections (hκ := hκ) hi hB).toLinearMap) := by
  obtain ⟨C, hC, C', hC', h1⟩ := exists_totalNormSq_part (hκ := hκ) hi hB k
  exact h.comp_equiv _ ⟨C', hC', C, hC, h1⟩

/-- Completions of the sections are completions of the restricted sections. -/
theorem isTestCompletion_part_symm {J : testSubmodule Q →ₗ[ℝ] E}
    (h : IsTestCompletion k J) :
    IsTestCompletion k (J ∘ₗ (partSections (hκ := hκ) hi hB).symm.toLinearMap) := by
  obtain ⟨C, hC, C', hC', h1⟩ := exists_totalNormSq_part (hκ := hκ) hi hB k
  exact h.comp_equiv _ ⟨C, hC, C', hC', fun u => by rw [← h1, LinearEquiv.apply_symm_apply]⟩

omit [CompactSpace M] in
/-- The linearised operator on completions of the restricted sections. -/
theorem exists_isFredholm_part_iff [IsManifold I ∞ M] {C : ℝ → FrameOneForm A}
    (hC : ∀ t, Q.IsConnection (C t)) {L : SpinLift Q (U \ (S ∪ w))}
    {L' : SpinLift (Q.part hκ) (U \ (S ∪ w))}
    (hL : (L'.ofPart hi).IsCompatible L (U \ (S ∪ w)) fun _ _ => 1) (π : Perturbation A U w)
    (g : BifoldMetric A) (ho : A.IsOriented) {J : testSubmodule (Q.part hκ) →ₗ[ℝ] E}
    {J' : testSubmodule (Q.part hκ) →ₗ[ℝ] F} :
    (∃ T : E →L[ℝ] F, IsFredholm T ∧ HasIndex (g.part hκ) (π.onAtlas (A.part hκ)) L'
      (fun t => C t ∘ κ) T.toLinearMap.index ∧ (IsRegular (g.part hκ) (π.onAtlas (A.part hκ)) L'
        (fun t => C t ∘ κ) ↔ Function.Surjective T) ∧ ∀ u : testSubmodule (Q.part hκ),
          ∃ v : testSubmodule (Q.part hκ), AgreeOnCharts (linearizedOperator (g.part hκ)
            (π.onAtlas (A.part hκ)) L' (fun t => C t ∘ κ) u) v ∧ T (J u) = J' v) ↔
      ∃ T : E →L[ℝ] F, IsFredholm T ∧ HasIndex g π L C T.toLinearMap.index ∧
        (IsRegular g π L C ↔ Function.Surjective T) ∧ ∀ u : testSubmodule Q,
          ∃ v : testSubmodule Q, AgreeOnCharts (linearizedOperator g π L C u) v ∧
            T (J (partSections hi (hC 0) u)) = J' (partSections hi (hC 0) v) := by
  have h := (partSections (hκ := hκ) hi (hC 0)).surjective
  exact exists_congr fun T => and_congr_right fun _ => and_congr (hasIndex_part_iff hC hL π g ho)
    (and_congr (iff_congr (isRegular_part_iff hC hL π g ho) Iff.rfl)
      (h.forall.trans (forall_congr' fun u => h.exists.trans (exists_congr fun v => and_congr_left'
        (agreeOnCharts_part_iff hC hL π g ho (testSections_subset_cylinderSections u.2)
          (testSections_subset_cylinderSections v.2)).symm))))

end Part

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
  [CompleteSpace E] [CompleteSpace F]

/-- The linearised flow equation on completions over the charts `b` of an atlas, if the other charts
have convex domains and the charts `a` too. -/
private theorem exists_isFredholm_of_part {ι κ : Type} {a : ι → A.Index} {b : κ → A.Index}
    (ha : A.Covers a) {hb : A.Covers b} (hia : a.Injective) (hib : b.Injective)
    (hA : ∀ i, Convex ℝ (A.domain (a i))) (hA' : ∀ i ∉ range b, Convex ℝ (A.domain i))
    (ho : A.IsOriented) (g : BifoldMetric A) (π : Perturbation A U w) {P : BifoldBundle (A.part hb)}
    {L : SpinLift P (U \ (S ∪ w))} {α β : FrameOneForm (A.part hb)}
    {C : ℝ → FrameOneForm (A.part hb)} (hα : P.IsConnection α) (hβ : P.IsConnection β)
    (hnα : IsNondegenerate (g.part hb) (π.onAtlas (A.part hb)) L α)
    (hnβ : IsNondegenerate (g.part hb) (π.onAtlas (A.part hb)) L β)
    (h : IsFlowLine (g.part hb) (π.onAtlas (A.part hb)) L α β C) {J : testSubmodule P →ₗ[ℝ] E}
    {J' : testSubmodule P →ₗ[ℝ] F} (hJ : IsTestCompletion 1 J) (hJ' : IsTestCompletion 0 J') :
    ∃ T : E →L[ℝ] F, IsFredholm T ∧
      HasIndex (g.part hb) (π.onAtlas (A.part hb)) L C T.toLinearMap.index ∧
        (IsRegular (g.part hb) (π.onAtlas (A.part hb)) L C ↔ Function.Surjective T) ∧
          ∀ u : testSubmodule P, ∃ v : testSubmodule P, AgreeOnCharts
            (linearizedOperator (g.part hb) (π.onAtlas (A.part hb)) L C u) v ∧ T (J u) = J' v := by
  obtain ⟨Q, rfl⟩ := exists_part_eq hb hib hA' P
  obtain ⟨α, h1, rfl⟩ := exists_isConnection_part hα
  obtain ⟨β, h2, rfl⟩ := exists_isConnection_part hβ
  have hL : (L.ofPart hib).IsCompatible (L.ofPart hib) (U \ (S ∪ w)) fun _ _ => 1 :=
    BifoldConnection.isCompatible_refl _
  obtain ⟨C, h3, rfl⟩ := exists_isFlowLine_part hL π g ho h1 h2 h
  have hL' := (L.ofPart hib).part_isCompatible ha hia
  have h4 := (exists_isFredholm_part_iff hia h3.1 hL' π g ho).1 <| exists_isFredholm_of_convex
    (g.part ha) (fun i j => ho (a i) (a j)) hA (h1.part ha) (h2.part ha)
    ((isNondegenerate_part_iff h1 hL' π g ho).2 ((isNondegenerate_part_iff h1 hL π g ho).1 hnα))
    ((isNondegenerate_part_iff h2 hL' π g ho).2 ((isNondegenerate_part_iff h2 hL π g ho).1 hnβ))
    ((isFlowLine_part_iff hL' π g ho h3.1 h1 h2).2 h3)
    (isTestCompletion_part_symm hia (h3.1 0) (isTestCompletion_part hib (h3.1 0) hJ))
    (isTestCompletion_part_symm hia (h3.1 0) (isTestCompletion_part hib (h3.1 0) hJ'))
  refine (exists_isFredholm_part_iff hib h3.1 hL π g ho).2 ?_
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using h4

/-- **The linearised flow equation on completions**: along a trajectory between non-degenerate
connections over an oriented bifold it is a Fredholm operator which has the index of the trajectory
and is onto exactly if the trajectory is regular. -/
theorem exists_isFredholm_completion (ho : A.IsOriented) (g : BifoldMetric A)
    (π : Perturbation A U w) {P : BifoldBundle A} {L : SpinLift P (U \ (S ∪ w))}
    {α β : FrameOneForm A} {C : ℝ → FrameOneForm A} (hα : P.IsConnection α)
    (hβ : P.IsConnection β) (hnα : IsNondegenerate g π L α) (hnβ : IsNondegenerate g π L β)
    (h : IsFlowLine g π L α β C) {J : testSubmodule P →ₗ[ℝ] E} {J' : testSubmodule P →ₗ[ℝ] F}
    (hJ : IsTestCompletion 1 J) (hJ' : IsTestCompletion 0 J') :
    ∃ T : E →L[ℝ] F, IsFredholm T ∧ HasIndex g π L C T.toLinearMap.index ∧
      (IsRegular g π L C ↔ Function.Surjective T) ∧ ∀ u : testSubmodule P, ∃ v : testSubmodule P,
        AgreeOnCharts (linearizedOperator g π L C u) v ∧ T (J u) = J' v := by
  obtain ⟨A', h', h'', g', hA', ho', hg⟩ := ho.exists_joint_convex g
  have hC : ∀ i ∉ range (Sum.inr : A.Index → A'.Index ⊕ A.Index),
      Convex ℝ ((Sum.elim A'.domain A.domain : _ → Set (Coord 3)) i) := by
    rintro (i | j) hj
    exacts [hA' i, absurd (mem_range_self j) hj]
  have h1 := exists_isFredholm_of_part (A := A'.joint A h' h'') (a := Sum.inl) (b := Sum.inr)
    A'.exists_chart (hb := A.exists_chart) Sum.inl_injective Sum.inr_injective hA' hC ho' hg.joint
      (π.onAtlas _) (P := P) (L := L) (α := α) (β := β) (C := C) (J := J) (J' := J') hα hβ
  rw [π.onAtlas_onAtlas] at h1
  rw [← π.onAtlas_self] at hnα hnβ h ⊢
  exact h1 hnα hnβ h hJ hJ'

end InstantonWeb
