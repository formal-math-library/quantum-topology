/-
The chains of the spine of fine tuples of points of a convex covering set.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.FlagCharts
import Canon.Lemmas.Triangulation.UniversalChains.ConvexTuples

/-!
# Fine tuples and the spine

Let a convex set map onto the glued space.  A point of it has a lifted flag and, by a choice of a
dimension of substantial weight, a cell.  A tuple is fine if over its convex hull the chosen
dimension of each point has positive weight at every other; then all points of the hull share the
cells in question and the tuple has a chain in the spine, and this commutes with the boundaries.

The charts are assumed to be local: near a point every chart continues one at the point.

* `TuraevViro.GluedTetrahedra.flagChain`: the chain of a chain of tuples.
* `TuraevViro.GluedTetrahedra.spineMatrix_mulVec_flagChain`: it commutes with the boundaries.
-/

noncomputable section

open Set Finsupp TupleComplex SingularSubdivision
open scoped Classical

attribute [-simp] CategoryTheory.End.mul_def CategoryTheory.End.one_def

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) {x₀ : M}
  (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {C : Set E} (f : C(C, M)) (pick : M → Fin 3)

/-- Near every point the charts continue the charts at the point. -/
def HasLocalCharts : Prop :=
  ∀ y₀ : M, ∃ W ∈ nhds y₀, ∀ (y : M) (q : Path y₀ y), (∀ s, q s ∈ W) →
    ∀ (t : T.Tet) (p : truncatedTetrahedron (T.ideal t)) (π : Equiv.Perm (Fin 4)),
      IsSorted π p.1 → ∀ hp : T.tetMap t p = y, ∃ (p₀ : truncatedTetrahedron (T.ideal t))
        (hp₀ : T.tetMap t p₀ = y₀), IsSorted π p₀.1 ∧ ∀ c : Path.Homotopic.Quotient x₀ y₀,
          T.chartLabel γ (c.trans (Path.Homotopic.Quotient.mk q)) t p hp =
            T.chartLabel γ c t p₀ hp₀

/-- A tuple of points of a convex set is fine for the flags: over its convex hull the chosen
dimension at one point has positive weight at every other. -/
def IsFlagFine {k : ℕ} (w : Fin k → C) : Prop :=
  ∀ a b : C, (a : E) ∈ convexHull ℝ (range fun i => (w i : E)) →
    (b : E) ∈ convexHull ℝ (range fun i => (w i : E)) →
      0 < T.cellWeight (f b) (pick (f a))

variable {T f pick}

/-- A tuple with entries in the convex hull of a fine tuple is fine. -/
theorem IsFlagFine.of_mem_convexHull {k l : ℕ} {w : Fin k → C} (hw : T.IsFlagFine f pick w)
    {v : Fin l → C} (hv : ∀ i, (v i : E) ∈ convexHull ℝ (range fun i => (w i : E))) :
    T.IsFlagFine f pick v := by
  have h := convexHull_min (range_subset_iff.2 hv) (convex_convexHull ℝ _)
  exact fun a b ha hb => hw a b (h ha) (h hb)

/-- Reindexing keeps fineness. -/
theorem IsFlagFine.comp {k l : ℕ} {w : Fin k → C} (hw : T.IsFlagFine f pick w)
    (g : Fin l → Fin k) : T.IsFlagFine f pick (w ∘ g) :=
  hw.of_mem_convexHull fun i => subset_convexHull ℝ _ ⟨g i, rfl⟩

variable (T f pick)

/-- Near a compact set the tuples in small balls are fine, if the chosen weights are bounded
below. -/
theorem exists_forall_isFlagFine_ball {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hpick : ∀ y, δ₀ ≤ T.cellWeight y (pick y)) {K : Set C} (hK : IsCompact K) :
    ∃ δ > 0, ∀ a ∈ K, ∀ {k : ℕ} (w : Fin k → C), (∀ i, dist (w i) a < δ) →
      T.IsFlagFine f pick w := by
  let U : C → Set C := fun c =>
    ⋂ l : Fin 3, {c' | |T.cellWeight (f c') l - T.cellWeight (f c) l| < δ₀ / 2}
  have hUo : ∀ c, IsOpen (U c) := fun c => isOpen_iInter_of_finite fun l => isOpen_lt
    ((((continuous_apply l).comp continuous_cellWeight).comp f.continuous).sub continuous_const).abs
    continuous_const
  have hcover : K ⊆ ⋃ c, U c := fun c _ => mem_iUnion.2 ⟨c, mem_iInter.2 fun l => by
    simpa using half_pos hδ₀⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hK hUo hcover
  refine ⟨δ, hδ, fun a ha k w hw b c hb hc => ?_⟩
  obtain ⟨c₁, hU⟩ := hball a ha
  have hsub : convexHull ℝ (range fun i => (w i : E)) ⊆ Metric.ball (a : E) δ :=
    convexHull_min (range_subset_iff.2 fun i => hw i) (convex_ball _ _)
  have hb' := mem_iInter.1 (hU (show b ∈ Metric.ball a δ from hsub hb)) (pick (f b))
  have hc' := mem_iInter.1 (hU (show c ∈ Metric.ball a δ from hsub hc)) (pick (f b))
  simp only [mem_ofPred_eq, abs_lt] at hb' hc'
  have := hpick (f b)
  linarith

/-- Images of the tuples of a fine enough subdivision of the standard simplex are fine. -/
theorem exists_forall_isFlagFine_vertexSubdiv {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hpick : ∀ y, δ₀ ≤ T.cellWeight y (pick y)) {n : ℕ} (φ : C(Splx n, C)) :
    ∃ m₀, ∀ m ≥ m₀, ∀ v ∈ ((sd bary (n + 1))^[m]
      (single (fun i => (stdSimplex.vertex i : Splx n)) 1)).support,
        T.IsFlagFine f pick (φ ∘ v) := by
  obtain ⟨ε, hε, hball⟩ :=
    T.exists_forall_isFlagFine_ball f pick hδ₀ hpick (isCompact_range φ.continuous)
  obtain ⟨δ, hδ, hφ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous φ.continuous) ε hε
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one hδ (shrink_lt_one n)
  refine ⟨m₀, fun m hm v hv => ?_⟩
  refine hball (φ (v 0)) ⟨_, rfl⟩ _ fun i => hφ ?_
  exact lt_of_le_of_lt ((chainMeshLE_sd_iterate_vertices n m v hv) i 0)
    (lt_of_le_of_lt (pow_le_pow_of_le_one (shrink_nonneg n) (shrink_lt_one n).le hm) hm₀)

variable (hC : Convex ℝ C) (c₀ : C) (hf : f c₀ = x₀)

/-- Subdivisions of a chain in a convex set are fine from some stage on. -/
theorem exists_forall_isFlagFine_sd_iterate {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hpick : ∀ y, δ₀ ≤ T.cellWeight y (pick y)) {k : ℕ} (c : Chain C (k + 1)) :
    ∃ m₀, ∀ m ≥ m₀, ∀ w ∈ ((sd hC.tupleCentre (k + 1))^[m] c).support,
      T.IsFlagFine f pick w := by
  choose m₀ hm₀ using fun v : Fin (k + 1) → C =>
    T.exists_forall_isFlagFine_vertexSubdiv f pick hδ₀ hpick (hC.affineTuple v)
  refine ⟨c.support.sup m₀, fun m hm w hw => ?_⟩
  rw [← Module.End.pow_apply] at hw
  obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.1 (support_apply_subset _ c hw)
  rw [Module.End.pow_apply, ← hC.map_affineTuple_sd_iterate v m] at hwv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hwv)
  exact hm₀ v m ((Finset.le_sup hv).trans hm) u hu

/-- The lifted flag at a point of the convex set. -/
def pointFlag (c : C) : T.LiftedFlag x₀ :=
  flagAt γ (TriangulationB.segmentClass f hC c₀ hf c)

/-- **The points of a connected set share the cells that have weight all over it.** -/
theorem sameCells_pointFlag (hloc : T.HasLocalCharts γ) (J : Finset (Fin 3)) {S : Set E}
    (hS : Convex ℝ S) (hSC : S ⊆ C) (hJ : ∀ c : C, (c : E) ∈ S → ∀ j ∈ J, T.cellWeight (f c) j ≠ 0)
    {a b : C} (ha : (a : E) ∈ S) (hb : (b : E) ∈ S) :
    SameCells γ J (pointFlag T γ f hC c₀ hf a) (pointFlag T γ f hC c₀ hf b) := by
  let Φ : S → Quot (SameCells γ J) := fun c =>
    Quot.mk _ (pointFlag T γ f hC c₀ hf ⟨c, hSC c.2⟩)
  have := Subtype.preconnectedSpace hS.isPreconnected
  have hconst : IsLocallyConstant Φ := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun c => ?_
    obtain ⟨W, hW, hWp⟩ := hloc (f ⟨c, hSC c.2⟩)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (f.continuous.continuousAt.preimage_mem_nhds hW)
    refine ⟨Metric.ball c r, Metric.isOpen_ball, Metric.mem_ball_self hr, fun d hd => ?_⟩
    set c' : C := ⟨c, hSC c.2⟩
    set d' : C := ⟨d, hSC d.2⟩
    let σ := TriangulationB.segmentPath hC c' d'
    have hσW : ∀ s, (σ.map f.continuous) s ∈ W := by
      intro s
      refine hball (?_ : σ s ∈ Metric.ball c' r)
      show AffineMap.lineMap (c : E) (d : E) (s : ℝ) ∈ Metric.ball (c : E) r
      exact (convex_ball _ _).lineMap_mem (Metric.mem_ball_self hr) hd s.2
    obtain ⟨t, p, hp⟩ := T.exists_tetMap (f d')
    obtain ⟨π, hπ⟩ := exists_isSorted p.1
    obtain ⟨p₀, hp₀, hπ₀, hlabel⟩ := hWp (f d') (σ.map f.continuous) hσW t p π hπ hp
    have h1 := sameCells_flagAt γ (TriangulationB.segmentClass f hC c₀ hf c') J
      (hJ c' c.2) t p₀ hπ₀ hp₀
    have h2 := sameCells_flagAt γ (TriangulationB.segmentClass f hC c₀ hf d') J
      (hJ d' d.2) t p hπ hp
    have hclass : TriangulationB.segmentClass f hC c₀ hf d' =
        (TriangulationB.segmentClass f hC c₀ hf c').trans
          (Path.Homotopic.Quotient.mk (σ.map f.continuous)) := by
      rw [TriangulationB.segmentClass_eq f hC c₀ hf
        ((TriangulationB.segmentPath hC c₀ c').trans σ)]
      subst hf
      simp [TriangulationB.segmentClass, Path.map_trans]
    rw [hclass, hlabel] at h2
    refine (Quot.sound ?_ :)
    rw [pointFlag, pointFlag, hclass]
    exact h2.trans _ _ _ h1.symm
  have := hconst.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩
  exact (Equivalence.eqvGen_iff (Relation.EqvGen.is_equivalence _)).1 (Quot.eqvGen_exact this)

variable (h : T.IsOrientedIdeal)

/-- **The chain in the spine of a chain of tuples.** -/
def flagChain (n : ℕ) : Chain C (n + 1) →ₗ[ℤ] (T.SpineCell n → LoopRing x₀) :=
  Finsupp.linearCombination ℤ fun w =>
    cellChain γ h n (pointFlag T γ f hC c₀ hf (w 0)) fun i => pick (f (w i))

theorem flagChain_single (n : ℕ) (w : Fin (n + 1) → C) :
    flagChain T γ f pick hC c₀ hf h n (single w 1) =
      cellChain γ h n (pointFlag T γ f hC c₀ hf (w 0)) fun i => pick (f (w i)) := by
  simp [flagChain]

/-- The chain of a fine tuple can be taken in the flag of any point of its hull. -/
theorem flagChain_single_eq (hloc : T.HasLocalCharts γ) {n k : ℕ} {w : Fin (k + 1) → C}
    (hw : T.IsFlagFine f pick w) {a : C}
    (ha : (a : E) ∈ convexHull ℝ (range fun i => (w i : E))) (g : Fin (n + 1) → Fin (k + 1)) :
    flagChain T γ f pick hC c₀ hf h n (single (w ∘ g) 1) =
      cellChain γ h n (pointFlag T γ f hC c₀ hf a) fun i => pick (f (w (g i))) := by
  rw [flagChain_single]
  refine cellChain_eq_of_sameCells γ h (J := Finset.univ.image fun i => pick (f (w i))) ?_ n _
    fun i => Finset.mem_image.2 ⟨g i, Finset.mem_univ _, rfl⟩
  refine sameCells_pointFlag T γ f hC c₀ hf hloc _ (convex_convexHull ℝ _)
    (convexHull_min (range_subset_iff.2 fun i => (w i).2) hC) (fun c hc j hj => ?_) ha
    (subset_convexHull ℝ _ ⟨g 0, rfl⟩)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
  exact (hw (w i) c (subset_convexHull ℝ _ ⟨i, rfl⟩) hc).ne'

/-- **The chains of fine tuples commute with the boundaries.** -/
theorem spineMatrix_mulVec_flagChain (hloc : T.HasLocalCharts γ) {n : ℕ} (c : Chain C (n + 2))
    (hc : ∀ w ∈ c.support, T.IsFlagFine f pick w) :
    (spineMatrix γ h n).mulVec (flagChain T γ f pick hC c₀ hf h (n + 1) c) =
      flagChain T γ f pick hC c₀ hf h n (bdry C (n + 1) c) := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add w a c hwc ha ih =>
    have hsupp : (single w a + c).support = insert w c.support := by
      rw [support_add_eq (by simp [Finsupp.support_single, ha, hwc]),
        Finsupp.support_single _ ha, Finset.singleton_union]
    rw [map_add, map_add, Matrix.mulVec_add, ih fun v hv => hc v (by simp [hsupp, hv]), map_add]
    congr 1
    have hw := hc w (by simp [hsupp])
    rw [show (single w a : Chain C (n + 2)) = a • single w 1 by simp, map_smul, map_smul,
      Matrix.mulVec_smul, map_smul, flagChain_single, spineMatrix_mulVec_cellChain, bdry_single,
      map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul, flagChain_single_eq T γ f pick hC c₀ hf h hloc hw
      (subset_convexHull ℝ _ ⟨0, rfl⟩) i.succAbove]
    rfl

/-- The chain of vertices keeps the augmentation. -/
theorem sum_augmentation_flagChain (c : Chain C 1) :
    ∑ p, TriangulationB.augmentation x₀ (flagChain T γ f pick hC c₀ hf h 0 c p) =
      bdry C 0 c Fin.elim0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, Pi.add_apply, Finset.sum_add_distrib, ha, hb, Finsupp.add_apply]
  | single w a =>
    rw [show (single w a : Chain C 1) = a • single w 1 by simp, map_smul, map_smul,
      flagChain_single]
    have h1 : ∀ (t : T.Tet) (g : FundamentalGroup M x₀),
        ∑ p, TriangulationB.augmentation x₀ (spinePoint t g p) = 1 := fun t g => by
      simp [spinePoint, Pi.single_apply, apply_ite (TriangulationB.augmentation x₀)]
    have h2 : ∀ (z : T.LiftedFlag x₀) (k : Fin 3),
        ∑ p, TriangulationB.augmentation x₀ (flagPoint γ h z k p) = 1 := fun z k => by
      fin_cases k <;> exact h1 _ _
    rw [bdry_single]
    simp [cellChain, h2, ← Finset.mul_sum, Fin.eq_zero,
      Subsingleton.elim (w ∘ Fin.succ) Fin.elim0]

end TuraevViro.GluedTetrahedra

end
