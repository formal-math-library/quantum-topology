/-
Exactness of the spine over the group ring.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.SpineSubdivision
import Canon.Lemmas.Torsion.AugmentedExact

/-!
# The spine is exact

If the glued space is a retract of a space covered by a convex set, a cycle of the spine over the
group ring gives at a fine stage a cycle of fine tuples, which bounds a cone; a fine subdivision of
the cone has a chain in the spine with boundary the cycle.

* `TuraevViro.GluedTetrahedra.isAugmentedExact_spineMatrix`: the spine is exact.
-/

noncomputable section

open Set Finsupp TupleComplex SingularSubdivision
open scoped Classical

attribute [-simp] CategoryTheory.End.mul_def CategoryTheory.End.one_def

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M}
  (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (h : T.IsOrientedIdeal)

/-- The chains of the spine are sums of multiples of lifted cells. -/
theorem eq_sum_single {n : ℕ} (x : T.SpineCell n → LoopRing x₀) :
    x = ∑ c, ∑ g ∈ (x c).coeff.support,
      (x c).coeff g • (Pi.single c (MonoidAlgebra.single g 1) : T.SpineCell n → LoopRing x₀) := by
  funext q
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single q (fun c _ hc => Finset.sum_eq_zero fun g _ => by
      rw [Pi.single_eq_of_ne (Ne.symm hc), smul_zero])
    (fun h => absurd (Finset.mem_univ q) h)]
  simp only [Pi.single_eq_same, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  exact (MonoidAlgebra.sum_coeff_single (x q)).symm

/-- The columns of the first boundary of the spine have augmentation zero. -/
theorem augmentation_spineMatrix (f : T.SpineCell 1) :
    ∑ p, TriangulationB.augmentation x₀ (spineMatrix γ h 0 p f) = 0 := by
  simp [spineMatrix, spinePoint, Pi.single_apply, apply_ite (TriangulationB.augmentation x₀),
    Finset.sum_sub_distrib]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {f : C(C, M)}
  {pick : M → Fin 3} (hC : Convex ℝ C) (c₀ : C) (hf : f c₀ = x₀)
  (L : ∀ t, FundamentalGroup M x₀ → C(truncatedTetrahedron (T.ideal t), C))

omit [NormedSpace ℝ E] in
/-- The augmentation of the chain of a chain of vertices. -/
theorem bdry_spineSubdiv_zero (j : ℕ) (x : T.SpineCell 0 → LoopRing x₀) :
    bdry C 0 (spineSubdiv γ L h j 0 x) =
      single Fin.elim0 (∑ t, TriangulationB.augmentation x₀ (x t)) := by
  conv_lhs => rw [eq_sum_single x]
  simp only [map_sum, map_smul]
  rw [Finsupp.single_finsetSum]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single (x t), Finsupp.sum, map_sum,
    Finsupp.single_finsetSum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [(spineSubdiv_single γ L h j 0 t g 1).trans (one_smul _ _),
    show cellSubdiv γ L h j 0 t g = T.flagSubdiv L j 0 (t, 1, g) ![2] from rfl, flagSubdiv,
    TriangulationB.vertexSubdiv_zero_right, map_single, bdry_single]
  simp [Subsingleton.elim _ (Fin.elim0 : Fin 0 → C)]

variable (hloc : T.HasLocalCharts γ) (hL : ∀ t g x, T.tetMap t x = f (L t g x))
  (hlabel : ∀ t g x, T.chartLabel γ
    (TriangulationB.segmentClass f hC c₀ hf (L t g x)) t x (hL t g x) = g)

include hloc hlabel in
/-- **A chain of the spine with cycles as images is a boundary.** -/
theorem exists_mulVec_eq_of_cycle {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hpick : ∀ y, δ₀ ≤ T.cellWeight y (pick y)) {k : ℕ} (z : T.SpineCell k → LoopRing x₀)
    (hz : ∀ j, bdry C k (spineSubdiv γ L h j k z) = 0) :
    ∃ y, (spineMatrix γ h k).mulVec y = z := by
  choose j₀ hj₀ using fun (c : T.SpineCell k) (g : FundamentalGroup M x₀) =>
    exists_forall_flagChain_spineSubdiv γ L h hC c₀ hf hL hlabel hδ₀ hpick k c g
  let j := Finset.univ.sup fun c => (z c).coeff.support.sup fun g => j₀ c g
  have hj : ∀ c, ∀ g ∈ (z c).coeff.support, j₀ c g ≤ j := fun c g hg =>
    (Finset.le_sup (f := fun g => j₀ c g) hg).trans
      (Finset.le_sup (f := fun c => (z c).coeff.support.sup fun g => j₀ c g) (Finset.mem_univ c))
  set d : Chain C (k + 1) := spineSubdiv γ L h j k z with hd
  have hchain : flagChain T γ f pick hC c₀ hf h k d = z := by
    rw [hd]
    conv_rhs => rw [eq_sum_single z]
    conv_lhs => rw [eq_sum_single z]
    simp only [map_sum, map_smul, spineSubdiv_single, one_smul]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun g hg => by
      rw [(hj₀ c g j (hj c g hg)).2]
  have hfine : ∀ w ∈ d.support, T.IsFlagFine f pick w := by
    intro w hw
    rw [hd, eq_sum_single z, map_sum] at hw
    obtain ⟨c, -, hwc⟩ := Finset.mem_biUnion.1 (support_finsetSum hw)
    rw [map_sum] at hwc
    obtain ⟨g, hg, hwg⟩ := Finset.mem_biUnion.1 (support_finsetSum hwc)
    rw [map_smul, spineSubdiv_single, one_smul] at hwg
    exact (hj₀ c g j (hj c g hg)).1 w (support_smul hwg)
  obtain ⟨m, hm⟩ := T.exists_forall_isFlagFine_sd_iterate f pick hC hδ₀ hpick (cone c₀ (k + 1) d)
  obtain ⟨H, hH, hHfine⟩ := exists_bdry_eq_sub_sd_iterate (ctr := hC.tupleCentre) d (hz j)
    (fun v => T.IsFlagFine f pick v) (fun w hw => ⟨{v : C | (v : E) ∈ convexHull ℝ
      (Set.range fun i => (w i : E))}, fun i => subset_convexHull ℝ _ ⟨i, rfl⟩,
      fun l v hv => hC.tupleCentre_mem (convex_convexHull ℝ _) l v hv,
      fun v hv => (hfine w hw).of_mem_convexHull hv⟩) m
  set b := (sd hC.tupleCentre (k + 2))^[m] (cone c₀ (k + 1) d)
  refine ⟨flagChain T γ f pick hC c₀ hf h (k + 1) (H + b), ?_⟩
  rw [spineMatrix_mulVec_flagChain T γ f pick hC c₀ hf h hloc (H + b) fun w hw =>
      (Finset.mem_union.1 (support_add hw)).elim (hHfine w) (hm m le_rfl w),
    map_add, hH, bdry_sd_iterate, bdry_cone, hz j, map_zero, sub_zero, sub_add_cancel, hchain]

include h in
/-- **The spine over the group ring is exact.** -/
theorem isAugmentedExact_spineMatrix (hC : Convex ℝ C) {Y : Type*} [TopologicalSpace Y]
    {p : C(C, Y)} (hp : IsCoveringMap p) (i : C(M, Y)) (r : C(Y, M)) (hri : ∀ x, r (i x) = x)
    (c₀ : C) (hc₀ : p c₀ = i x₀) (hloc : T.HasLocalCharts γ) (hI : ∀ t a, T.ideal t a) :
    Torsion.IsAugmentedExact (TriangulationB.augmentation x₀) (spineMatrix γ h) := by
  have hf : (r.comp p) c₀ = x₀ := by rw [ContinuousMap.comp_apply, hc₀, hri]
  obtain ⟨L, hL, hlabel, hglue⟩ := T.exists_tetLifts γ hC hp i r hri c₀ hc₀ hf
  obtain ⟨pick, hpick⟩ := T.exists_pick hI
  refine ⟨spineMatrix_mul γ h, augmentation_spineMatrix γ h, ?_, fun z hz => ?_, fun n z hz => ?_⟩
  · obtain ⟨t, -, -⟩ := T.exists_tetMap x₀
    exact ⟨t⟩
  · refine exists_mulVec_eq_of_cycle γ h hC c₀ hf L hloc hL hlabel (by norm_num) hpick z
      fun j => ?_
    rw [bdry_spineSubdiv_zero, hz, single_zero]
  · refine exists_mulVec_eq_of_cycle γ h hC c₀ hf L hloc hL hlabel (by norm_num) hpick z
      fun j => ?_
    rw [bdry_spineSubdiv γ L hglue h, hz, map_zero]

end TuraevViro.GluedTetrahedra

end
