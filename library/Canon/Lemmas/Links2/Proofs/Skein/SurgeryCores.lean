import Canon.Bridge.Proofs.SpinModular.FrameClasses.Meridian
import Canon.Lemmas.Knot.TubeSqueeze
import Canon.Lemmas.Links2.Proofs.Knot.CircleTubes
import Canon.Lemmas.Links2.Proofs.Manifold.StandardOrientation
import Canon.Lemmas.Links2.Proofs.ManifoldOrientation.PreservesAt
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Links2.SurgeryTori.Exchange
import Canon.Lemmas.Links2.SurgeryTori.Tube
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SurgeryCores
import Canon.Published2.SurgeryTori.Presentation

/-!
# Surgery cores and presentations by surgery on solid tori

`Canon.Skein.SurgeryCores o`, used in the proofs about skein modules at roots of unity, consists of
disjoint solid tori in an oriented 3-manifold and in space and of a positive diffeomorphism between
the complements of their cores and of finitely many points.  These data are an official presentation
of the 3-manifold by surgery on solid tori, `Published2.SurgeryTori.Presentation`.  Conversely,
every official presentation is one by surgery cores, once its solid tori are made thinner and some
of them are reflected.

## Main results

* `Published2.Links.Skein.exists_presentation`
* `Published2.Links.Skein.exists_surgeryCores`
-/

noncomputable section

open Set Function Published2.SurgeryTori
open scoped Manifold ContDiff Topology

namespace Published2.Links.Skein

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The inverse of a partial diffeomorphism that preserves orientation at a point preserves
orientation at the image of this point. -/
theorem preservesAt_symm {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) M N ∞) {x : M} (hx : x ∈ Φ.source)
    (h : o.PreservesAt o' Φ x) : o'.PreservesAt o Φ.symm (Φ x) := by
  refine h.of_comp_right (Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
    (Manifold.Orientation.preservesAt_id _ x) ?_)
    ((Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds
      (Φ.map_source' hx))).mdifferentiableAt (by simp))
    ((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
  filter_upwards [Φ.open_source.mem_nhds hx] with z hz using (Φ.left_inv' hz).symm

section FromCores

variable {o : Canon.ManifoldOrientation (𝓡 3) M} (S : Canon.Skein.SurgeryCores o)

/-- The complement of the cores and of the removed points is open. -/
theorem isOpen_compl_spaceExcluded : IsOpen S.spaceExcludedᶜ := by
  refine (IsClosed.union (isClosed_iUnion_of_finite fun i => ?_)
    S.Q.finite_toSet.isClosed).isOpen_compl
  exact (isCompact_range ((S.isLocalDiffeomorph_T i).contMDiff.continuous.comp
    (by fun_prop))).isClosed

/-- The solid tori in the manifold, with the coordinate of the disc conjugated. -/
theorem isSmoothTubeFamily_torus : CircleTubes.IsSmoothTubeFamily fun i (p : Circle × ℂ) =>
    S.τ i (p.1, starRingEnd ℂ p.2) where
  isLocalDiffeomorph i := by
    have h : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
        fun p : Circle × ℂ => (p.1, starRingEnd ℂ p.2) :=
      ((Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr
        Complex.conjCLE.toDiffeomorph).isLocalDiffeomorph
    exact fun p => (h p).comp _ _ (S.isLocalDiffeomorph_τ i _)
  injective i p q h :=
    have h' := Prod.ext_iff.1 (S.injective_τ i h)
    Prod.ext h'.1 (star_injective h'.2)
  disjoint {i j} hij := (S.disjoint_τ hij).mono
    (range_comp_subset_range (fun p : Circle × ℂ => (p.1, starRingEnd ℂ p.2)) (S.τ i))
    (range_comp_subset_range (fun p : Circle × ℂ => (p.1, starRingEnd ℂ p.2)) (S.τ j))

/-- The solid tori in space. -/
theorem isSmoothTubeFamily_spaceTorus : CircleTubes.IsSmoothTubeFamily S.T where
  isLocalDiffeomorph := S.isLocalDiffeomorph_T
  injective := S.injective_T
  disjoint hij := S.disjoint_T hij

/-- **Surgery cores are a presentation.**  In a Hausdorff 3-manifold, surgery cores in the sense of
the proofs are an official presentation by surgery on the same solid tori, with the same removed
points and the inverse diffeomorphism.  Only the disc coordinate of the solid tori in the manifold
is conjugated, since both families of solid tori are positive in the proofs. -/
theorem exists_presentation [T2Space M] :
    ∃ P : Presentation (Manifold.Orientation.otherEquiv.symm o) S.n,
      (∀ i t w, P.torus i (t, w) = S.τ i (Circle.exp t, starRingEnd ℂ w)) ∧
      (∀ i t w, P.spaceTorus i (t, w) = S.T i (Circle.exp t, w)) ∧
      P.points = S.P ∧ P.spacePoints = S.Q ∧ ∀ x ∉ S.spaceExcluded, P.toSpace (S.e x) = x := by
  obtain ⟨Φ, hs, ht, hΦ⟩ := Manifold.exists_partialDiffeomorph_of_injOn S.isLocalDiffeomorphAt_e
    S.injOn_e (isOpen_compl_spaceExcluded S)
  have hinv : ∀ x ∈ S.spaceExcludedᶜ, Φ.symm (S.e x) = x := fun x hx => by
    rw [← hΦ]
    exact Φ.left_inv' (hs ▸ hx)
  have hτ := isSmoothTubeFamily_torus S
  have hT := isSmoothTubeFamily_spaceTorus S
  refine ⟨{
    torus := hτ.tube.toFun
    isSolidTori_torus := ⟨_, hτ.tube, rfl⟩
    spaceTorus := hT.tube.toFun
    isSolidTori_spaceTorus := ⟨_, hT.tube, rfl⟩
    points := S.P
    torus_notMem_points := fun i t w _ => S.notMem_P i _
    spacePoints := S.Q
    toSpace := Φ.symm
    source_toSpace := ?_
    target_toSpace := ?_
    preservesAt_toSpace := ?_
    toSpace_torus := ?_ }, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, hinv⟩
  · refine ht.trans (S.image_e.trans (congrArg (fun A => (A ∪ (S.P : Set M))ᶜ)
      (iUnion_congr fun i => ?_)))
    have h : (fun t : ℝ => S.τ i (Circle.exp t, starRingEnd ℂ 0)) =
        (fun z : Circle => S.τ i (z, 0)) ∘ Circle.exp := funext fun t => by simp
    exact ((congrArg range h).trans (Circle.exp_surjective.range_comp _)).symm
  · refine hs.trans (congrArg (fun A => (A ∪ (S.Q : Set (EuclideanSpace ℝ (Fin 3))))ᶜ)
      (iUnion_congr fun i => ?_))
    exact (Circle.exp_surjective.range_comp fun z : Circle => S.T i (z, 0)).symm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ : y ∈ S.e '' S.spaceExcludedᶜ := ht ▸ hy
    have hp : (Manifold.Orientation.euclidean 3).PreservesAt
        (Manifold.Orientation.otherEquiv.symm o) S.e x := by
      rw [← Manifold.Orientation.otherEquiv.symm_apply_apply (Manifold.Orientation.euclidean 3),
        Manifold.otherEquiv_euclidean]
      exact (ManifoldOrientation.preservesAt_otherEquiv_symm_iff _ _ _ _).2
        (S.preservesOrientationAt_e x hx)
    rw [← hΦ] at hp ⊢
    exact preservesAt_symm Φ (hs ▸ hx) hp
  · intro i t θ r hr
    have h := S.exchange i (Circle.exp θ) (Circle.exp t) r hr.1
    have hm : S.T i (Circle.exp θ, r * (Circle.exp t : ℂ)) ∉ S.spaceExcluded := by
      rintro (h0 | h0)
      · obtain ⟨j, z, hz⟩ := mem_iUnion.1 h0
        obtain rfl : j = i := by_contra fun hij =>
          disjoint_left.1 (S.disjoint_T hij) ⟨_, rfl⟩ ⟨_, hz.symm⟩
        exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Circle.coe_ne_zero _)
          (Prod.ext_iff.1 (S.injective_T j hz)).2.symm
      · exact S.notMem_Q i _ h0
    have h' := (congrArg Φ.symm h.symm).trans (hinv _ hm)
    simpa [CircleTubes.IsSmoothTubeFamily.tube, ← Circle.coe_exp] using h'

end FromCores

section FromPresentation

variable {n : ℕ}

/-- A tube that preserves the official orientation, read on the solid torus `S¹ × ℂ`, preserves
orientation in the sense of the proofs. -/
theorem isOrientationPreserving_circleTube {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L)
    {o : Manifold.Orientation (𝓡 3) M} {i : Fin n}
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      o (T i)) :
    Canon.IsOrientationPreserving Canon.SolidTorus.orientation
      (Manifold.Orientation.otherEquiv o) (T.circleTube i) := fun y => by
  obtain ⟨x, rfl⟩ := Canon.SolidTorus.surjective_cover y
  refine Canon.PreservesOrientationAt.of_comp_right (f := Canon.SolidTorus.cover)
    (o := Canon.SolidTorus.coverManifoldOrientation)
    (Canon.SolidTorus.preserves_orientation_cover x) ?_
    ((T.isLocalDiffeomorph_circleTube i _).mdifferentiableAt (by simp))
    (Canon.SolidTorus.contMDiff_cover.mdifferentiableAt (by simp))
  have e : T.circleTube i ∘ Canon.SolidTorus.cover = T i := T.circleTube_comp_exp i
  rw [e, Canon.SolidTorus.coverManifoldOrientation, SpinModular.coverOrientation_eq_std]
  exact (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1 (h x)

/-- Thinning a tube radially keeps the orientation of its solid tori. -/
theorem preserves_squeeze {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {i : Fin n}
    {o : Manifold.Orientation (𝓡 3) M} (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i)
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      o (T i)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      o (T.squeeze s hs i) := by
  have hg : DifferentiableAt ℝ (fun w : ℂ => (√(1 + s i * Complex.normSq w))⁻¹) 0 := by
    refine DifferentiableAt.inv (DifferentiableAt.sqrt ?_ ?_) ?_
    · exact (differentiableAt_const _).add ((differentiableAt_const _).mul
        ((Knot.contDiff_normSq.differentiable (by simp)) 0))
    · simp
    · simp
  have h0 : HasFDerivAt (Knot.radialShrink (s i)) (ContinuousLinearMap.id ℝ ℂ) (0 : ℝ × ℂ).2 :=
    (hg.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv (by ext; simp)
  have hd : HasFDerivAt (fun q : ℝ × ℂ => (q.1, Knot.radialShrink (s i) q.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) 0 :=
    (hasFDerivAt_fst.prodMk (h0.comp (0 : ℝ × ℂ) hasFDerivAt_snd)).congr_fderiv (by ext <;> simp)
  refine Knot.Tube.preserves_of_preservesAt (x₀ := 0) _ i (Manifold.Orientation.PreservesAt.comp
    (f := fun q : ℝ × ℂ => (q.1, Knot.radialShrink (s i) q.2)) (h _)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
    ((T.contMDiff_self i).mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt)
  rw [hd.fderiv]
  exact one_pos.trans_eq (LinearMap.det_id (M := ℝ × ℂ) (A := ℝ)).symm

/-- Shrinking a point of the plane to the unit disc multiplies it by a positive number. -/
theorem exists_radialShrink_mul {r : ℝ} (hr : 0 < r) : ∃ r' ∈ Ioc (0 : ℝ) 1, ∀ z : Circle,
    Knot.radialShrink 1 (r * (z : ℂ)) = r' * (z : ℂ) := by
  have h1 : 0 < √(1 + r ^ 2) := by positivity
  refine ⟨(√(1 + r ^ 2))⁻¹ * r, ⟨by positivity, ?_⟩, fun z => ?_⟩
  · rw [inv_mul_le_iff₀ h1, mul_one]
    exact Real.le_sqrt_of_sq_le (by linarith)
  · rw [Knot.radialShrink, Complex.normSq_mul, Complex.normSq_ofReal, Circle.normSq_coe, mul_one,
      one_mul, ← sq, Complex.real_smul, ← mul_assoc, Complex.ofReal_mul]

/-- The linear automorphism of `ℝ × ℂ` that reverses the angle along the core if `ε` is true and
conjugates the coordinate of the disc if `δ` is true. -/
private def turn (ε δ : Bool) : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
  (bif ε then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (bif δ then Complex.conjCLE else ContinuousLinearEquiv.refl ℝ ℂ)

/-- Solid tori stay solid tori when some of their coordinates are reflected. -/
private theorem isSolidTori_turn {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {ν : Fin n → ℝ × ℂ → N} (hν : IsSolidTori ν)
    (ε δ : Fin n → Bool) : IsSolidTori fun i p => ν i (turn (ε i) (δ i) p) := by
  obtain ⟨L, T, rfl⟩ := hν
  refine ⟨L.reorient ε, {
    toFun := fun i p => T i (turn (ε i) (δ i) p)
    contMDiff' := fun i => Knot.Tube.contMDiff_comp_cle (T.contMDiff i) _
    periodic' := fun i t w => ?_
    mfderiv_injective' := fun i p =>
      Knot.Tube.mfderiv_comp_cle_injective (T.contMDiff i) _ p (T.mfderiv_injective i _)
    injective' := fun i j s t w w' h => ?_
    core' := fun i t => ?_ }, rfl⟩
  · cases h : ε i
    · exact T.periodic i t _
    · change T i (-(t + 2 * Real.pi), _) = T i (-t, _)
      rw [← T.periodic i (-(t + 2 * Real.pi))]
      congr 2
      ring
  · obtain ⟨rfl, hw, k, hk⟩ := T.injective h
    refine ⟨rfl, (bif δ i then Complex.conjCLE else ContinuousLinearEquiv.refl ℝ ℂ).injective hw,
      ?_⟩
    cases hε : ε i
    · exact ⟨k, by simpa [hε] using hk⟩
    · refine ⟨-k, ?_⟩
      have hk' : -s - -t = k * (2 * Real.pi) := by simpa [hε] using hk
      push_cast
      linarith
  · have h0 : turn (ε i) (δ i) (t, 0) = (bif ε i then -t else t, 0) := by
      cases hε : ε i <;> simp [turn]
    rw [h0, T.core]
    cases hε : ε i <;> simp [Knot.Link.reorient, Knot.Link.flip, hε]

/-- The cores stay where they are when some coordinates of the solid tori are reflected. -/
private theorem carrier_turn {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {ν : Fin n → ℝ × ℂ → N} (hν : IsSolidTori ν)
    (ε δ : Fin n → Bool) :
    (coreLink (isSolidTori_turn hν ε δ)).carrier = (coreLink hν).carrier := by
  refine iUnion_congr fun i => ?_
  have h : (coreLink (isSolidTori_turn hν ε δ)) i =
      (coreLink hν) i ∘ fun t : ℝ => bif ε i then -t else t := by
    funext t
    show ν i (turn (ε i) (δ i) (t, 0)) = ν i (bif ε i then -t else t, 0)
    cases ε i <;> simp [turn]
  rw [h]
  refine Function.Surjective.range_comp ?_ _
  cases ε i
  exacts [surjective_id, neg_surjective]

/-- **Positive solid tori in space.**  In every official presentation some solid tori can be
reflected, by the disc coordinate in space and by the angle along the core in the manifold, so that
all solid tori in space are parametrized with the orientation.  Nothing else changes. -/
theorem exists_positive {o : Manifold.Orientation (𝓡 3) M} (P : Presentation o n) :
    ∃ (P' : Presentation o n) (σ : Fin n → Bool),
      (tube P'.isSolidTori_spaceTorus).PreservesOrientation
        (_root_.Manifold.Orientation.euclidean 3) ∧
      (∀ i t w, P'.torus i (t, w) = P.torus i (bif σ i then -t else t, w)) ∧
      (∀ i t w, P'.spaceTorus i (t, w) =
        P.spaceTorus i (t, bif σ i then starRingEnd ℂ w else w)) ∧
      P'.points = P.points ∧ P'.spacePoints = P.spacePoints ∧ P'.toSpace = P.toSpace := by
  have h : ∀ i, ∃ b : Bool, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves (_root_.Manifold.Orientation.euclidean 3)
        fun p => P.spaceTorus i (turn false b p) := fun i => by
    rcases (tube P.isSolidTori_spaceTorus).preserves_or_preserves_neg i
      (_root_.Manifold.Orientation.euclidean 3) Manifold3.stdOrientationRealComplex with h | h
    · exact ⟨false, h⟩
    · refine ⟨true, ?_⟩
      have h' := Knot.Tube.conj_preserves_neg h
      rwa [_root_.Manifold.Orientation.neg_neg] at h'
  choose σ hσ using h
  refine ⟨{
    torus := fun i p => P.torus i (turn (σ i) false p)
    isSolidTori_torus := isSolidTori_turn P.isSolidTori_torus σ fun _ => false
    spaceTorus := fun i p => P.spaceTorus i (turn false (σ i) p)
    isSolidTori_spaceTorus := isSolidTori_turn P.isSolidTori_spaceTorus (fun _ => false) σ
    points := P.points
    torus_notMem_points := fun i t w hw => P.torus_notMem_points i _ w hw
    spacePoints := P.spacePoints
    toSpace := P.toSpace
    source_toSpace := ?_
    target_toSpace := ?_
    preservesAt_toSpace := P.preservesAt_toSpace
    toSpace_torus := ?_ }, σ, hσ, fun i t w => ?_, fun i t w => ?_, rfl, rfl, rfl⟩
  · rw [carrier_turn]
    exact P.source_toSpace
  · rw [carrier_turn]
    exact P.target_toSpace
  · intro i t θ r hr
    cases hi : σ i
    · simpa [turn, hi] using P.toSpace_torus i t θ r hr
    · have h := P.toSpace_torus i (-t) θ r hr
      have e : starRingEnd ℂ (r * Complex.exp (t * Complex.I)) =
          r * Complex.exp ((-t : ℝ) * Complex.I) := by
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        simp
      simpa [turn, hi, e] using h
  · cases hi : σ i <;> simp [turn, hi]
  · cases hi : σ i <;> simp [turn, hi]

/-- A presentation whose solid tori in space are parametrized with the orientation, as surgery
cores. -/
private theorem exists_surgeryCores_of_preserves {o : Manifold.Orientation (𝓡 3) M}
    (P : Presentation o n) (hP : (tube P.isSolidTori_spaceTorus).PreservesOrientation
      (_root_.Manifold.Orientation.euclidean 3)) :
    ∃ (S : Canon.Skein.SurgeryCores (Manifold.Orientation.otherEquiv o)) (h : S.n = n),
      (∀ i t w, S.τ i (Circle.exp t, w) =
        P.torus (Fin.cast h i) (t, Knot.radialShrink 1 (starRingEnd ℂ w))) ∧
      (∀ i t w, S.T i (Circle.exp t, w) =
        P.spaceTorus (Fin.cast h i) (t, Knot.radialShrink 1 w)) ∧
      S.P = P.points ∧ S.spaceExcluded = P.toSpace.targetᶜ ∧ S.excluded = P.toSpace.sourceᶜ ∧
      ∀ x ∈ P.toSpace.target, S.e x = P.toSpace.symm x := by
  classical
  have := (coreLink P.isSolidTori_torus).t2Space
  let A := (tube P.isSolidTori_spaceTorus).squeeze (fun _ => 1) fun _ => zero_le_one
  let B := ((tube P.isSolidTori_torus).squeeze (fun _ => 1) fun _ => zero_le_one).conj
  have hA : (⋃ i, range fun z : Circle => A.circleTube i (z, 0)) =
      (coreLink P.isSolidTori_spaceTorus).carrier := iUnion_congr A.range_circleTube_core
  have hB : (⋃ i, range fun z : Circle => B.circleTube i (z, 0)) =
      (coreLink P.isSolidTori_torus).carrier := iUnion_congr B.range_circleTube_core
  let Q := P.spacePoints.filter (· ∉ (coreLink P.isSolidTori_spaceTorus).carrier)
  have hQ : ((⋃ i, range fun z : Circle => A.circleTube i (z, 0)) ∪ (Q : Set _))ᶜ =
      P.toSpace.target := by
    rw [P.target_toSpace, hA]
    congr 1
    ext x
    simp only [Q, mem_union, Finset.coe_filter, mem_ofPred_eq, Finset.mem_coe]
    tauto
  have hP' : ((⋃ i, range fun z : Circle => B.circleTube i (z, 0)) ∪ (P.points : Set M))ᶜ =
      P.toSpace.source := by
    rw [P.source_toSpace, hB]
  have hs : ∀ i t (w : ℂ), w ≠ 0 → ‖w‖ ≤ 1 → P.torus i (t, w) ∈ P.toSpace.source :=
    fun i t w hw hw1 => by
      rw [P.source_toSpace]
      exact not_or.2 ⟨(tube P.isSolidTori_torus).mem_complement i t hw,
        P.torus_notMem_points i t w hw1⟩
  have hsq : ∀ w, ‖Knot.radialShrink 1 w‖ ≤ 1 := fun w => by
    have h := Knot.mul_normSq_radialShrink_lt zero_le_one w
    rw [one_mul, Complex.normSq_eq_norm_sq] at h
    exact (abs_norm _).ge.trans (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
  have hex : ∀ (i : Fin n) (z w : Circle) (r : ℝ), 0 < r →
      B.circleTube i (w, r * starRingEnd ℂ (z : ℂ)) ∈ P.toSpace.source ∧
        P.toSpace (B.circleTube i (w, r * starRingEnd ℂ (z : ℂ))) =
          A.circleTube i (z, r * (w : ℂ)) := fun i z w r hr => by
    obtain ⟨r', hr', h⟩ := exists_radialShrink_mul hr
    have e : B.circleTube i (w, r * starRingEnd ℂ (z : ℂ)) =
        P.torus i (Complex.arg (w : ℂ), r' * (z : ℂ)) := by
      rw [← h z]
      show P.torus i (_, Knot.radialShrink 1 (starRingEnd ℂ (r * starRingEnd ℂ (z : ℂ)))) = _
      simp
    have e' : A.circleTube i (z, r * (w : ℂ)) =
        P.spaceTorus i (Complex.arg (z : ℂ), r' * (w : ℂ)) := by
      rw [← h w]
      rfl
    rw [e, e']
    refine ⟨hs _ _ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr'.1.ne') z.coe_ne_zero) ?_, ?_⟩
    · simpa [abs_of_pos hr'.1, Circle.norm_coe] using hr'.2
    · have h' := P.toSpace_torus i (Complex.arg (w : ℂ)) (Complex.arg (z : ℂ)) r' hr'
      rwa [← Circle.coe_exp, ← Circle.coe_exp, Circle.exp_arg, Circle.exp_arg] at h'
  refine ⟨{
    n := n
    P := P.points
    Q := Q
    τ := B.circleTube
    T := A.circleTube
    e := P.toSpace.symm
    isLocalDiffeomorph_τ := B.isLocalDiffeomorph_circleTube
    injective_τ := B.injective_circleTube
    isOrientationPreserving_τ := ?_
    disjoint_τ := fun i j hij => B.disjoint_range_circleTube hij
    notMem_P := ?_
    isLocalDiffeomorph_T := A.isLocalDiffeomorph_circleTube
    injective_T := A.injective_circleTube
    isOrientationPreserving_T := ?_
    disjoint_T := fun i j hij => A.disjoint_range_circleTube hij
    notMem_Q := ?_
    isLocalDiffeomorphAt_e := ?_
    preservesOrientationAt_e := ?_
    injOn_e := ?_
    image_e := ?_
    exchange := ?_ }, rfl, fun i t w => ?_, fun i t w => ?_, rfl, ?_, ?_, fun _ _ => rfl⟩
  · intro i
    refine isOrientationPreserving_circleTube B ?_
    have h := preserves_neg_of_exchange (o := o) (o' := _root_.Manifold.Orientation.euclidean 3)
      (f := P.toSpace) (tube P.isSolidTori_torus) (tube P.isSolidTori_spaceTorus) (i := i) (j := i)
      (fun t w hw hw1 => ?_) (P.toSpace_torus i) (hP i)
    · have h' := Knot.Tube.conj_preserves_neg (preserves_squeeze (fun _ => 1)
        (fun _ => zero_le_one) h)
      rwa [_root_.Manifold.Orientation.neg_neg] at h'
    · exact ⟨(P.toSpace.contMDiffOn.contMDiffAt (P.toSpace.open_source.mem_nhds
        (hs i t w hw hw1))).mdifferentiableAt (by simp), P.preservesAt_toSpace _ (hs i t w hw hw1)⟩
  · exact fun i p => P.torus_notMem_points i _ _ (hsq _)
  · intro i
    exact Manifold.otherEquiv_euclidean 3 ▸ isOrientationPreserving_circleTube A
      (preserves_squeeze _ _ (hP i))
  · rintro i ⟨z, w⟩ hp
    obtain ⟨hp, hc⟩ := Finset.mem_filter.1 hp
    by_cases hw : w = 0
    · exact hc (hA ▸ mem_iUnion.2 ⟨i, z, by rw [hw]⟩)
    · have h := hex i z (Circle.exp w.arg) ‖w‖ (norm_pos_iff.2 hw)
      rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I] at h
      have h' := h.2 ▸ P.toSpace.map_source' h.1
      exact (P.target_toSpace ▸ h') (Or.inr hp)
  · exact fun x hx => ⟨P.toSpace.symm, hQ.subset hx, fun _ _ => rfl⟩
  · intro x hx
    have hx' : x ∈ P.toSpace.target := hQ.subset hx
    have hy : P.toSpace.symm x ∈ P.toSpace.source := P.toSpace.map_target' hx'
    have h := preservesAt_symm P.toSpace hy (P.preservesAt_toSpace _ hy)
    rw [show P.toSpace (P.toSpace.symm x) = x from P.toSpace.right_inv' hx'] at h
    rw [← Manifold.otherEquiv_euclidean]
    exact (ManifoldOrientation.preservesOrientationAt_otherEquiv_iff _ _ _ _).2 h
  · exact hQ ▸ P.toSpace.symm.injOn
  · rw [hQ, hP']
    exact P.toSpace.symm.image_source_eq_target
  · intro i z w r hr
    rw [← (hex i z w r hr).2]
    exact P.toSpace.left_inv' (hex i z w r hr).1
  · exact congrFun (B.circleTube_comp_exp i) (t, w)
  · exact congrFun (A.circleTube_comp_exp i) (t, w)
  · exact (compl_eq_comm.1 hQ).symm
  · exact (compl_eq_comm.1 hP').symm

/-- **Presentations are surgery cores.**  Every official presentation is given by surgery cores in
the sense of the proofs with the same number of solid tori, the same removed points of the manifold,
the same complements and the same diffeomorphism.  The solid tori are the official ones, shrunk to
the open unit disc in every meridian plane; those of a set `σ` are reflected, so that all are
parametrized with the orientation. -/
theorem exists_surgeryCores {o : Manifold.Orientation (𝓡 3) M} (P : Presentation o n) :
    ∃ (S : Canon.Skein.SurgeryCores (Manifold.Orientation.otherEquiv o)) (h : S.n = n)
      (σ : Fin n → Bool),
      (∀ i t w, S.τ i (Circle.exp t, w) = P.torus (Fin.cast h i)
        (bif σ (Fin.cast h i) then -t else t, Knot.radialShrink 1 (starRingEnd ℂ w))) ∧
      (∀ i t w, S.T i (Circle.exp t, w) = P.spaceTorus (Fin.cast h i)
        (t, bif σ (Fin.cast h i) then starRingEnd ℂ (Knot.radialShrink 1 w)
          else Knot.radialShrink 1 w)) ∧
      S.P = P.points ∧ S.spaceExcluded = P.toSpace.targetᶜ ∧ S.excluded = P.toSpace.sourceᶜ ∧
      ∀ x ∈ P.toSpace.target, S.e x = P.toSpace.symm x := by
  obtain ⟨P', σ, hP', hτ, hT, hp, -, he⟩ := exists_positive P
  obtain ⟨S, h, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_surgeryCores_of_preserves P' hP'
  exact ⟨S, h, σ, fun i t w => (h₁ i t w).trans (hτ _ _ _), fun i t w => (h₂ i t w).trans (hT _ _ _),
    h₃.trans hp, he ▸ h₄, he ▸ h₅, he ▸ h₆⟩

end FromPresentation

end Published2.Links.Skein
