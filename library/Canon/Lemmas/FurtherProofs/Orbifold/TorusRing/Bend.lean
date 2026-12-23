/-
The cylinder over the product of an odd torus and the circle with two incoming ends.
-/
import Canon.Lemmas.Manifold.FlatTorusDiffeo
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RotatedFrames
import Canon.Lemmas.FurtherProofs.Orbifold.TorusRing.Basic

/-!
# The bent cylinder

A reflection of the circle reverses the orientation of the three-torus.  So the cylinder over the
three-torus has two incoming ends.  For this the frames are turned on one half of the cylinder.

## Main definitions

* `FurtherProofs.Orbifold.TorusRing.mirror`: the reflection.
* `FurtherProofs.Orbifold.TorusRing.bentBundle`: the bundle with the turned frames.
* `FurtherProofs.Orbifold.TorusRing.bentEnds`: the ends.

## Main result

* `FurtherProofs.Orbifold.TorusRing.hasPlaneFactor_bentFrame`: two directions are parallel.
-/

open scoped Manifold ContDiff Matrix MeasureTheory Quaternion Topology
open Set Manifold
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)

noncomputable section

namespace FurtherProofs.Orbifold.TorusRing

open InstantonKnot

/-- The reflection of the first direction about a quarter of the circle. -/
def mirror : FlatTorus 3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ FlatTorus 3 :=
  (FlatTorus.involutionDiffeo (Matrix.diagonal ![-1, 1, 1]) (by decide)).trans
    (FlatTorus.addDiffeo (proj (EuclideanSpace.single 0 2⁻¹)))

/-- The reflection of Euclidean space. -/
private def reflect (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 2⁻¹ + FlatTorus.latticeMap (Matrix.diagonal ![-1, 1, 1]) y

private theorem mirror_proj_eq (y : EuclideanSpace ℝ (Fin 3)) :
    mirror (proj y) = proj (reflect y) := by
  rw [reflect, FlatTorus.proj_add, ← FlatTorus.involutionDiffeo_proj _ (by decide)]
  rfl

private theorem reflect_eq (y : EuclideanSpace ℝ (Fin 3)) :
    reflect y = !₂[2⁻¹ - y 0, y 1, y 2] := by
  ext i
  fin_cases i <;>
    simp [reflect, FlatTorus.latticeMap_apply, Matrix.diagonal_apply, sub_eq_add_neg]

private theorem hasFDerivAt_reflect (y : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt reflect (FlatTorus.latticeMap (Matrix.diagonal ![-1, 1, 1])) y :=
  (FlatTorus.latticeMap (Matrix.diagonal ![-1, 1, 1])).hasFDerivAt.const_add _

private theorem latticeMap_single (i : Fin 3) :
    FlatTorus.latticeMap (Matrix.diagonal ![-1, 1, 1]) (EuclideanSpace.single i 1) =
      (if i = 0 then -1 else 1 : ℝ) • EuclideanSpace.single i 1 := by
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [FlatTorus.latticeMap_apply, Matrix.diagonal_apply]

theorem mirror_proj (y : EuclideanSpace ℝ (Fin 3)) :
    mirror (proj y) = proj !₂[2⁻¹ - y 0, y 1, y 2] :=
  (mirror_proj_eq y).trans (congrArg proj (reflect_eq y))

theorem mirror_mirror (x : FlatTorus 3) : mirror (mirror x) = x := by
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective x
  rw [mirror_proj, mirror_proj]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The derivative of the reflection. -/
private theorem mfderiv_mirror (x : FlatTorus 3) (i : Fin 3) :
    mfderiv (𝓡 3) (𝓡 3) mirror x (EuclideanSpace.single i 1) =
      (if i = 0 then -1 else 1 : ℝ) • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective x
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
    L (EuclideanSpace.single i 1)) (FlatTorus.mfderiv_eq_of_forall_proj mirror_proj_eq
      (hasFDerivAt_reflect y) (mirror.mdifferentiable (by simp) _))).trans (latticeMap_single i)

private theorem holonomy_reflect (y : EuclideanSpace ℝ (Fin 3)) :
    holonomy (reflect y) = holonomy y := by
  rw [reflect_eq]
  rfl

/-- **The reflection keeps the bundle.** -/
theorem isSmoothAt_comp_mirror {φ : FlatTorus 3 → ℍ[ℝ]} {x : FlatTorus 3}
    (hφ : isHolonomy_holonomy.bundle.IsSmoothAt φ (mirror x)) :
    isHolonomy_holonomy.bundle.IsSmoothAt (φ ∘ mirror) x ∧ ∀ i : Fin 3,
      isHolonomy_holonomy.bundle.deriv i (φ ∘ mirror) x =
        (if i = 0 then -1 else 1 : ℝ) • isHolonomy_holonomy.bundle.deriv i φ (mirror x) := by
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective x
  rw [mirror_proj_eq] at hφ
  have h1 := isHolonomy_holonomy.isSmoothAt_iff.1 hφ
  have h2 : (fun z => holonomy z ((φ ∘ mirror) (proj z))) =
      (fun z => holonomy z (φ (proj z))) ∘ reflect := by
    funext z
    simp [holonomy_reflect, mirror_proj_eq]
  have h3 : isHolonomy_holonomy.bundle.IsSmoothAt (φ ∘ mirror) (proj y) := by
    refine isHolonomy_holonomy.isSmoothAt_iff.2 ?_
    rw [h2]
    exact h1.comp y (contDiff_const.add (FlatTorus.latticeMap _).contDiff).contDiffAt
  refine ⟨h3, fun i => (holonomy y).injective ?_⟩
  have h4 := (h1.differentiableAt (by simp)).hasFDerivAt.comp y (hasFDerivAt_reflect y)
  refine (isHolonomy_holonomy.apply_deriv h3 i).trans ?_
  rw [h2, h4.fderiv, ContinuousLinearMap.comp_apply, latticeMap_single, map_smul, map_smul,
    mirror_proj_eq, ← isHolonomy_holonomy.apply_deriv hφ i, holonomy_reflect]

/-- The rotations of the frames. -/
def bend (p : ℝ × FlatTorus 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  if 0 < p.1 then Matrix.diagonal ![-1, -1, 1, 1] else 1

/-- The rotations only change two signs. -/
theorem exists_bend_eq (p : ℝ × FlatTorus 3) :
    ∃ ε : ℝ, ε * ε = 1 ∧ bend p = Matrix.diagonal ![ε, ε, 1, 1] := by
  unfold bend
  split_ifs
  · exact ⟨-1, by norm_num, rfl⟩
  · refine ⟨1, one_mul 1, ?_⟩
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> rfl

theorem bend_mem (p : ℝ × FlatTorus 3) : bend p ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  unfold bend
  split_ifs
  · refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
    · refine (congrArg (_ * ·) (Matrix.diagonal_transpose _)).trans ?_
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      fin_cases i <;> simp
    · simp [Fin.prod_univ_four]
  · exact one_mem _

theorem measurable_bend (i j : Fin 4) :
    Measurable[borel (ℝ × FlatTorus 3)] fun p => bend p i j := by
  borelize (ℝ × FlatTorus 3)
  have h : Measurable fun p : ℝ × FlatTorus 3 => if 0 < p.1 then
      Matrix.diagonal ![-1, -1, 1, 1] i j else (1 : Matrix (Fin 4) (Fin 4) ℝ) i j :=
    Measurable.ite (isOpen_lt continuous_const continuous_fst).measurableSet measurable_const
      measurable_const
  convert h using 2 with p
  unfold bend
  split_ifs <;> rfl

/-- The metric of the cylinder with the turned frames. -/
def bentFrame : InstantonKnot.MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × FlatTorus 3) 4 :=
  (cubeTorus 3).cylinder.regauge bend bend_mem measurable_bend

/-- The bundle over the cylinder with the turned frames. -/
def bentBundle : InstantonKnot.QuaternionBundle bentFrame :=
  isHolonomy_holonomy.bundle.cylinder.regauge bend_mem measurable_bend (fun _ => .refl ℝ ℍ[ℝ])
    isHolonomy_holonomy.bundle.cylinder.measurable_turn fun _ _ _ => rfl

/-- **Two directions are parallel.** -/
theorem hasPlaneFactor_bentFrame : bentFrame.HasPlaneFactor 0 :=
  (isParallel_cubeTorus 3).cylinder.hasPlaneFactor_regauge _ _ fun p i j hj => by
    unfold bend
    split_ifs <;> fin_cases i <;> fin_cases j <;> simp_all

/-- The derivatives of sections in the turned frames. -/
theorem deriv_bentBundle (i : Fin 4) (φ : ℝ × FlatTorus 3 → ℍ[ℝ]) (p : ℝ × FlatTorus 3) :
    bentBundle.deriv i φ p = ∑ j, bend p i j • isHolonomy_holonomy.bundle.cylinder.deriv j φ p :=
  isHolonomy_holonomy.bundle.cylinder.deriv_regauge _ _ (fun _ => .refl ℝ ℍ[ℝ]) _ i φ p

/-- The half where the frames are as before. -/
private theorem isIdentification_refl : isHolonomy_holonomy.bundle.cylinder.IsIdentification
    bentBundle.toMetricBundle ((OpenPartialHomeomorph.refl (ℝ × FlatTorus 3)).restrOpen
      {p | p.1 < 0} (isOpen_lt continuous_fst continuous_const)) := by
  have h1 {p : ℝ × FlatTorus 3} (hp : p.1 < 0) : bend p = 1 := if_neg hp.not_gt
  refine MetricBundle.isIdentification_of_forall ⟨contMDiff_id.contMDiffOn,
    contMDiff_id.contMDiffOn, fun i x hx => ?_⟩ fun φ x hx hφ => ⟨hφ, fun i => ?_⟩
  · show mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) id x _ =
      ∑ j, bend x i j • (cubeTorus 3).cylinder.frame j x
    rw [h1 hx.2, mfderiv_id]
    simp [Matrix.one_apply]
  · refine Eq.trans ?_ (deriv_bentBundle i φ x).symm
    rw [h1 hx.2]
    simp [Matrix.one_apply]

/-- The half which is turned round. -/
private theorem isIdentification_mirror : isHolonomy_holonomy.bundle.cylinder.IsIdentification
    bentBundle.toMetricBundle (((Homeomorph.neg ℝ).toOpenPartialHomeomorph.prod
      mirror.toHomeomorph.toOpenPartialHomeomorph).restrOpen {p | p.1 < 0}
        (isOpen_lt continuous_fst continuous_const)) := by
  set j := (Homeomorph.neg ℝ).toOpenPartialHomeomorph.prod
    mirror.toHomeomorph.toOpenPartialHomeomorph
  have h1 {p : ℝ × FlatTorus 3} (hp : p.1 < 0) :
      bend (-p.1, mirror p.2) = Matrix.diagonal ![-1, -1, 1, 1] := if_pos (neg_pos.2 hp)
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ j :=
    contDiff_neg.contMDiff.prodMap mirror.contMDiff
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ j.symm :=
    contDiff_neg.contMDiff.prodMap mirror.symm.contMDiff
  refine MetricBundle.isIdentification_of_forall ⟨h2.contMDiffOn, h3.contMDiffOn,
    fun i x hx => ?_⟩ fun φ x hx hφ => ?_
  · have h4 := ((contDiff_neg (𝕜 := ℝ) (F := ℝ) (n := 1)).contMDiff.mdifferentiableAt
      (x := x.1) (by simp)).hasMFDerivAt.prodMap
        (mirror.contMDiff.mdifferentiableAt (x := x.2) (by simp)).hasMFDerivAt
    refine (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) =>
      L (cylinderFrame (cubeTorus 3).frame i x)) h4.mfderiv).trans ?_
    refine Eq.trans ?_ (sum_smul_cylinderFrame (e := (cubeTorus 3).frame) (bend (j x) i) _).symm
    have h5 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) x.1 (1 : ℝ) = -1 := by
      rw [mfderiv_eq_fderiv]
      exact (hasDerivAt_neg x.1).deriv
    rw [show bend (j x) = _ from h1 hx.2]
    refine Fin.cases (Prod.ext h5 ?_) (fun i => Prod.ext ?_ ?_) i
    · refine (map_zero (mfderiv (𝓡 3) (𝓡 3) mirror x.2)).trans ?_
      show (0 : EuclideanSpace ℝ (Fin 3)) = ∑ l : Fin 3,
        (Matrix.diagonal ![-1, -1, 1, 1] 0 l.succ : ℝ) • EuclideanSpace.single l 1
      simp [(Fin.succ_ne_zero _).symm]
    · exact map_zero (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) x.1)
    · refine (mfderiv_mirror x.2 i).trans ?_
      show _ = ∑ l : Fin 3, (Matrix.diagonal ![-1, -1, 1, 1] i.succ l.succ : ℝ) •
        (EuclideanSpace.single l 1 : EuclideanSpace ℝ (Fin 3))
      fin_cases i <;> simp [Fin.sum_univ_three]
  · have h4 := (MetricBundle.isCovered_of_forall (j := mirror.toHomeomorph.toOpenPartialHomeomorph)
      (U := fun _ => .refl ℝ ℍ[ℝ]) fun φ x _ hφ => (isSmoothAt_comp_mirror hφ).1).prod
        (Homeomorph.neg ℝ).toOpenPartialHomeomorph
    have h5 : isHolonomy_holonomy.bundle.cylinder.IsSmoothAt (φ ∘ j) x :=
      (h4.symm h3.contMDiffOn).isSmoothAt h2.contMDiffOn ⟨trivial, trivial⟩ hφ
    refine ⟨h5, fun i => ?_⟩
    have h6 : isHolonomy_holonomy.bundle.IsSmoothAt (fun y => φ (-x.1, y)) (mirror x.2) := by
      have hk := (cubeTorus 3).mem_source_index (mirror x.2)
      exact (MetricBundle.isSmoothAt_iff hk).2 (((MetricBundle.isSmoothAt_iff
        (F := isHolonomy_holonomy.bundle.cylinder.toMetricBundle) (x := j x)
          (k := (cubeTorus 3).index (mirror x.2)) hk).1 hφ).comp (mirror x.2)
            (contMDiffAt_const.prodMk contMDiffAt_id))
    have h7 (i : Fin 4) : isHolonomy_holonomy.bundle.cylinder.deriv i (φ ∘ j) x =
        (![-1, -1, 1, 1] i : ℝ) • isHolonomy_holonomy.bundle.cylinder.deriv i φ (j x) := by
      refine Fin.cases ?_ (fun i => ?_) i
      · refine (MetricBundle.cylinder_deriv_zero h5.isDiffAt).trans (Eq.trans ?_
          (congrArg ((-1 : ℝ) • ·) (MetricBundle.cylinder_deriv_zero hφ.isDiffAt).symm))
        rw [neg_one_smul]
        exact deriv_comp_neg (fun t => φ (t, mirror x.2)) x.1
      · refine (MetricBundle.cylinder_deriv_succ h5.isDiffAt i).trans (Eq.trans ?_
          (congrArg _ (MetricBundle.cylinder_deriv_succ hφ.isDiffAt i).symm))
        refine ((isSmoothAt_comp_mirror h6).2 i).trans (congrArg (· • _) ?_)
        fin_cases i <;> rfl
    refine (h7 i).trans (Eq.trans ?_ (deriv_bentBundle i φ (j x)).symm)
    rw [show bend (j x) = _ from h1 hx.2]
    simp [Matrix.diagonal_apply]

/-- The cylinder itself for `true`, turned round for `false`. -/
private def turned : Bool → OpenPartialHomeomorph (ℝ × FlatTorus 3) (ℝ × FlatTorus 3)
  | true => .refl _
  | false => (Homeomorph.neg ℝ).toOpenPartialHomeomorph.prod
      mirror.toHomeomorph.toOpenPartialHomeomorph

/-- One end of the bent cylinder. -/
private def bentEnd (o : Bool) : bentBundle.EndAt datum (-1) where
  map := (datum.cylinderEnd (-1) (by norm_num)).map.trans ((turned o).restrOpen {p | p.1 < 0}
    (isOpen_lt continuous_fst continuous_const))
  mem_source_map p := by
    have h1 := (datum.cylinderEnd (-1) (by norm_num)).mem_source_map p
    refine ⟨fun h => h1.1 h.1, fun h => ⟨h1.2 h, ?_, ?_⟩⟩
    · cases o
      exacts [⟨trivial, trivial⟩, trivial]
    · show p.1 + -1 < 0
      linarith
  isIdentification := (datum.cylinderEnd (-1) (by norm_num)).isIdentification.trans (by
    cases o
    exacts [isIdentification_mirror, isIdentification_refl])

private theorem mem_target_bentEnd (o : Bool) (p : ℝ × FlatTorus 3) :
    p ∈ (bentEnd o).map.target ↔ 1 < (bif o then -1 else 1) * p.1 := by
  have h1 (q : ℝ × FlatTorus 3) : q ∈ (datum.cylinderEnd (-1) (by norm_num)).map.target ↔
      1 < -1 * q.1 := datum.frame.mem_target_cylinderEnd (by norm_num) q
  cases o
  · refine ⟨fun h => ?_, fun h => ⟨⟨⟨trivial, trivial⟩, ?_⟩, (h1 _).2 ?_⟩⟩
    · have h2 : 1 < -1 * -p.1 := (h1 _).1 h.2
      simpa using h2
    · show -p.1 < 0
      have h2 : 1 < 1 * p.1 := h
      linarith
    · show 1 < -1 * -p.1
      rwa [neg_one_mul, neg_neg, ← one_mul p.1]
  · refine ⟨fun h => (h1 p).1 h.2, fun h => ⟨⟨trivial, ?_⟩, (h1 p).2 h⟩⟩
    show p.1 < 0
    have h2 : 1 < -1 * p.1 := h
    linarith

/-- **The ends** of the bent cylinder, in any numbering. -/
def bentEnds {ι κ : Type*} [IsEmpty κ] (s : ι ≃ Bool) :
    bentBundle.Ends (fun _ : ι ⊕ κ => datum) (Sum.elim (fun _ => -1) fun _ => 1) where
  endAt := Sum.rec (fun i => bentEnd (s i)) isEmptyElim
  sign_mul_self k := by rcases k with k | k <;> norm_num
  time := datum.frame.exists_isEndSystem_cylinder.choose
  isEndSystem := by
    have h := datum.frame.exists_isEndSystem_cylinder.choose_spec
    refine ⟨h.contMDiff, h.isCompact_le, ?_, ?_, ?_⟩
    · rintro (i | k) p hp
      swap
      · exact isEmptyElim k
      have h1 := ((bentEnd (s i)).mem_source_map p).1 hp
      show datum.frame.exists_isEndSystem_cylinder.choose ((bentEnd (s i)).map p) = -1 * p.1
      rcases s i with _ | _
      · have h2 : (bentEnd false).map p =
            (datum.frame.cylinderEnd 1 (by norm_num)).map (-p.1, mirror p.2) :=
          Prod.ext (by
            show -(p.1 + -1) = -p.1 + 1
            ring) rfl
        refine (congrArg datum.frame.exists_isEndSystem_cylinder.choose h2).trans
          ((h.apply_map true (-p.1, mirror p.2) ?_).trans ?_)
        · refine ((datum.frame.cylinderEnd 1 (by norm_num)).mem_source_map _).2 ?_
          show 0 < 1 * -p.1
          linarith
        · show 1 * -p.1 = -1 * p.1
          ring
      · exact h.apply_map false p
          (((datum.frame.cylinderEnd (-1) (by norm_num)).mem_source_map _).2 h1)
    · refine Eq.trans (Set.ext fun p => mem_iUnion.trans (Iff.trans ?_ mem_iUnion.symm))
        h.iUnion_target
      have h1 (b : Bool) := datum.frame.mem_target_cylinderEnd (ε := bif b then 1 else -1)
        (by cases b <;> norm_num) p
      constructor
      · rintro ⟨i | k, hp⟩
        · have h2 := (mem_target_bentEnd (s i) p).1 hp
          refine ⟨!s i, (h1 _).2 ?_⟩
          generalize s i = o at h2 ⊢
          cases o <;> exact h2
        · exact isEmptyElim k
      · rintro ⟨b, hp⟩
        have h2 := (h1 b).1 hp
        refine ⟨.inl (s.symm !b), (mem_target_bentEnd _ p).2 ?_⟩
        rw [s.apply_symm_apply]
        cases b <;> exact h2
    · rintro (i | k) (i' | k') hne
      · refine disjoint_left.2 fun p hp hp' => hne (congrArg Sum.inl (s.injective ?_))
        have h1 := (mem_target_bentEnd (s i) p).1 hp
        have h2 := (mem_target_bentEnd (s i') p).1 hp'
        generalize s i = o at h1 ⊢
        generalize s i' = o' at h2 ⊢
        cases o <;> cases o' <;> simp at h1 h2 ⊢ <;> linarith
      all_goals exact isEmptyElim (by assumption : κ)

end FurtherProofs.Orbifold.TorusRing
