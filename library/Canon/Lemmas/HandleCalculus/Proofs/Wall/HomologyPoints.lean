/-
First homology off two spheres that meet in finitely many points.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyTubes

/-!
# The complement of two spheres

Two spheres in a closed four-manifold meet in finitely many points, their complements have no
first homology and carry the same second classes.  Then the complement of both has first
homology `ℤ`, and each meridian generates it.

## Main results

* `HandleCalculus.Wall.IsSphereTube.bijective_push₂_compl_finite`: finitely many points of a
  sphere may be removed without changing second homology.
* `HandleCalculus.Wall.IsSphereTube.bijective_map_meridian`: a meridian generates.
-/

open Set Function Topology Metric CategoryTheory AlgebraicTopology SingularHomology Manifold
open Manifold.CircleSurgery (circleVector norm_circleVector contMDiff_circleVector)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Four-dimensional Euclidean space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The coefficient module. -/
private abbrev Zc : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

variable {M : ClosedFour} {F F' : SphereModel → M.carrier}

/-- A point of the core of a sphere tube is the centre of a ball in each of its neighbourhoods. -/
theorem IsSphereTube.exists_ball (hF : IsSphereTube M F) {p : M.carrier} (hp : p ∈ sphereCore F)
    {U : Set M.carrier} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ i : R4 → M.carrier, IsOpenEmbedding i ∧ i 0 = p ∧ range i ⊆ U := by
  obtain ⟨q, -, rfl⟩ := hp
  let φ := chartAt R2 q.1
  let e : R4 ≃L[ℝ] R2 × R2 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let G : OpenPartialHomeomorph R4 SphereModel :=
    e.toHomeomorph.toOpenPartialHomeomorph.trans (φ.symm.prod (OpenPartialHomeomorph.refl R2))
  have hsrc : e.symm (φ q.1, q.2) ∈ G.source ∩ G ⁻¹' (F ⁻¹' U) := by
    refine ⟨?_, ?_⟩
    · simp [G, φ, mem_chart_source]
    · show F (G (e.symm (φ q.1, q.2))) ∈ U
      simpa [G, φ, mem_chart_source] using hpU
  have hO : IsOpen (G.source ∩ G ⁻¹' (F ⁻¹' U)) :=
    G.isOpen_inter_preimage (hU.preimage hF.isOpenEmbedding.continuous)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO _ hsrc
  let b := OpenPartialHomeomorph.univBall (e.symm (φ q.1, q.2)) ε
  have hb : IsOpenEmbedding (b.trans G) := by
    refine (b.trans G).isOpenEmbedding (eq_univ_of_forall fun v => ?_)
    have := b.map_source (x := v) (by simp [b])
    rw [OpenPartialHomeomorph.univBall_target _ hε] at this
    exact ⟨by simp [b], (hball this).1⟩
  refine ⟨fun v => F (G (b v)), hF.isOpenEmbedding.comp hb, ?_, ?_⟩
  · simp [b, G, φ, OpenPartialHomeomorph.univBall_apply_zero, mem_chart_source]
  · rintro _ ⟨v, rfl⟩
    have := b.map_source (x := v) (by simp [b])
    rw [OpenPartialHomeomorph.univBall_target _ hε] at this
    exact (hball this).2

/-- Finitely many points of a sphere may be removed without changing second homology. -/
theorem IsSphereTube.bijective_push₂_compl_finite (hF : IsSphereTube M F) {P : Set M.carrier}
    (hP : P.Finite) (hPS : P ⊆ sphereCore F) : Bijective (push₂ (inclOf Pᶜ)) := by
  induction P, hP using Set.Finite.induction_on with
  | empty =>
    exact (singularHomologyLinearEquivOfHomeomorph Zc 2
      ((Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ M.carrier))).bijective
  | @insert a P ha hP ih =>
    rw [insert_subset_iff] at hPS
    obtain ⟨i, hi, hi0, hiU⟩ := hF.exists_ball hPS.1 hP.isClosed.isOpen_compl ha
    let i' : R4 → ↥Pᶜ := fun v => ⟨i v, hiU (mem_range_self v)⟩
    have hi' : IsOpenEmbedding i' :=
      IsOpenEmbedding.of_comp _ hP.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal hi
    let e : ↥(insert a P)ᶜ ≃ₜ ↥({i' 0}ᶜ : Set ↥Pᶜ) :=
      { toFun := fun x => ⟨⟨x, fun h => x.2 (mem_insert_of_mem _ h)⟩,
          fun h => x.2 (Or.inl ((congrArg Subtype.val h).trans hi0))⟩
        invFun := fun y => ⟨y.1.1, fun h => h.elim
          (fun h => y.2 (Subtype.ext (h.trans hi0.symm))) y.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have h := ((ih hPS.2).comp (bijective_push₂_compl hi')).comp
      (singularHomologyLinearEquivOfHomeomorph Zc 2 e).bijective
    convert h using 1
    funext x
    show _ = push₂ (inclOf Pᶜ) (push₂ (inclCompl (i' 0))
      (push₂ (e : C(↥(insert a P)ᶜ, ↥({i' 0}ᶜ : Set ↥Pᶜ))) x))
    rw [push₂_comp, push₂_comp]
    rfl

/-- The inclusion of subspaces on first homology. -/
private theorem incl_eq_map {A B : Set M.carrier} (h : A ⊆ B) :
    subspaceHomologyIncl Zc h 1 = integralH1.map (restrictPair (ContinuousMap.id M.carrier) h) :=
  rfl

/-- The meridian about a point of a sphere tube at radius `r`. -/
def IsSphereTube.meridian (hF : IsSphereTube M F) (s : S2) {r : ℝ} (hr : 0 < r) {A : Set M.carrier}
    (hA : ∀ v : R2, ‖v‖ ≤ r → F (s, v) ∉ A) :
    C(Circle, ↥(sphereCore F ∪ A)ᶜ) :=
  ⟨fun θ => ⟨F (s, r • circleVector θ), fun h => h.elim
      (fun h => smul_ne_zero hr.ne' (fun h0 => by simpa [h0] using norm_circleVector θ)
        (hF.mem_core_iff.1 h))
      (hA _ (by rw [norm_smul, norm_circleVector, mul_one, Real.norm_of_nonneg hr.le]))⟩,
    (hF.isOpenEmbedding.continuous.comp (continuous_const.prodMk
      (contMDiff_circleVector.continuous.const_smul r))).subtype_mk _⟩

/-- **A meridian generates the first homology off two spheres** which meet in finitely many
points, when neither complement has first homology and both carry the same second classes. -/
theorem IsSphereTube.bijective_map_meridian (hF : IsSphereTube M F) (hF' : IsSphereTube M F')
    (hfin : (sphereCore F ∩ sphereCore F').Finite)
    (h1 : Subsingleton (integralH1 ↥(sphereCore F)ᶜ))
    (h1' : Subsingleton (integralH1 ↥(sphereCore F')ᶜ))
    (hcl : classesOff (sphereCore F) = classesOff (sphereCore F')) (s : S2) {r : ℝ} (hr : 0 < r)
    (hd : ∀ v : R2, ‖v‖ ≤ r → F (s, v) ∉ sphereCore F') :
    Bijective (integralH1.map (hF.meridian s hr hd)) := by
  let P : Set M.carrier := sphereCore F ∩ sphereCore F'
  have hU := hF.isClosed_core.isOpen_compl
  have hV := hF'.isClosed_core.isOpen_compl
  have sq2 : IsCoverSquare (sphereCore F ∪ sphereCore F')ᶜ (sphereCore F)ᶜ (sphereCore F')ᶜ Pᶜ :=
    ⟨hU, hV, (compl_union _ _).symm, (compl_inter _ _).symm⟩
  have sq3 : IsCoverSquare ((sphereCore F)ᶜ ∩ ((sphereCore F')ᶜ ∩ range F)) (sphereCore F)ᶜ
      ((sphereCore F')ᶜ ∩ range F) Pᶜ := by
    refine ⟨hU, hV.inter hF.isOpenEmbedding.isOpen_range, rfl, ?_⟩
    ext y
    have := @image_subset_range _ _ F {q | q.2 = 0} y
    simp only [P, mem_union, mem_inter_iff, mem_compl_iff]
    tauto
  have m2A : MapsTo (ContinuousMap.id M.carrier) (sphereCore F)ᶜ (sphereCore F)ᶜ := fun _ h => h
  have m2B : MapsTo (ContinuousMap.id M.carrier) ((sphereCore F')ᶜ ∩ range F) (sphereCore F')ᶜ :=
    fun _ h => h.1
  have m1B : MapsTo (ContinuousMap.id M.carrier) ((sphereCore F')ᶜ ∩ range F) (range F) :=
    fun _ h => h.2
  have n2 := sq3.bd_map Zc sq2 (ContinuousMap.id M.carrier) m2A m2B 1
  have n1 := sq3.bd_map Zc hF.isCoverSquare (ContinuousMap.id M.carrier) m2A m1B 1
  -- the meridian in the meet of the complement and the tube
  obtain ⟨eQ, heQ⟩ := hF.exists_meetHomeomorph
  let c : C(Circle, ↥({0}ᶜ : Set R2)) :=
    ⟨fun θ => ⟨r • circleVector θ, smul_ne_zero hr.ne' fun h0 => by
      simpa [h0] using norm_circleVector θ⟩,
      (contMDiff_circleVector.continuous.const_smul r).subtype_mk _⟩
  have hc : Bijective (integralH1.map c) := by
    obtain ⟨g, hg⟩ := exists_homotopyEquiv_punctured R2
    let σ : ↥({0}ᶜ : Set R2) ≃ₜ ↥({0}ᶜ : Set R2) :=
      (Homeomorph.smulOfNeZero r hr.ne').subtype fun v => by simp [hr.ne']
    let G := (Circle.homeomorphSphere.toHomotopyEquiv.trans g).trans σ.toHomotopyEquiv
    have e : G.toFun = c :=
      ContinuousMap.ext fun θ => Subtype.ext (congrArg (r • ·) (hg _))
    have := (singularHomologyLinearEquivOfHomotopyEquiv Zc 1 G).bijective
    rw [← e]
    exact this
  let c' : C(Circle, S2 × ↥({0}ᶜ : Set R2)) := ⟨fun θ => (s, c θ), by fun_prop⟩
  have : PathConnectedSpace ↥({0}ᶜ : Set R2) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0)
  have hc' : Bijective (integralH1.map c') := by
    refine (bijective_map_snd (P := ↥({0}ᶜ : Set R2))).of_comp_iff' _ |>.1 ?_
    convert hc using 1
    funext x
    exact (integralH1.map_comp_apply _ _ x).symm
  let μ₁ : C(Circle, ↥((sphereCore F)ᶜ ∩ range F)) :=
    (eQ : C(S2 × ↥({0}ᶜ : Set R2), ↥((sphereCore F)ᶜ ∩ range F))).comp c'
  have hμ₁ : Bijective (integralH1.map μ₁) := by
    have := ((singularHomologyLinearEquivOfHomeomorph Zc 1 eQ).bijective).comp hc'
    convert this using 1
    funext x
    exact integralH1.map_comp_apply _ _ x
  let μ₃ : C(Circle, ↥((sphereCore F)ᶜ ∩ ((sphereCore F')ᶜ ∩ range F))) :=
    ⟨fun θ => ⟨F (s, r • circleVector θ), fun h => (hF.meridian s hr hd θ).2 (Or.inl h),
      fun h => (hF.meridian s hr hd θ).2 (Or.inr h), mem_range_self _⟩,
      (hF.isOpenEmbedding.continuous.comp (continuous_const.prodMk
        (contMDiff_circleVector.continuous.const_smul r))).subtype_mk _⟩
  -- it bounds a disc in the tube off the second sphere
  have hx : ∀ a : integralH1 Circle, ∃ x, sq3.bd Zc 1 x = integralH1.map μ₃ a := by
    intro a
    refine (sq3.exists_bd_eq_iff Zc 1 _).2 ⟨h1.elim _ _, ?_⟩
    rw [incl_eq_map, ← integralH1.map_comp_apply, integralH1.map_eq_zero_of_homotopic_const
      (y := (⟨F (s, 0), hd 0 (by simp [hr.le]), mem_range_self _⟩ :
        ↥((sphereCore F')ᶜ ∩ range F))) ?_, LinearMap.zero_apply]
    refine ⟨⟨⟨fun q : unitInterval × Circle =>
      ⟨F (s, ((1 - (q.1 : ℝ)) * r) • circleVector q.2), hd _ ?_, mem_range_self _⟩,
      (hF.isOpenEmbedding.continuous.comp (continuous_const.prodMk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          continuous_const).smul
          (contMDiff_circleVector.continuous.comp continuous_snd)))).subtype_mk _⟩,
      fun θ => Subtype.ext ?_, fun θ => Subtype.ext ?_⟩⟩
    · rw [norm_smul, norm_circleVector, mul_one, Real.norm_of_nonneg
        (mul_nonneg (by linarith [q.1.2.2]) hr.le)]
      exact mul_le_of_le_one_left hr.le (by linarith [q.1.2.1])
    · simp [μ₃, restrictPair]
      rfl
    · simp
  choose x hx using hx
  have key₁ : ∀ a, hF.isCoverSquare.bd Zc 1 (subspaceHomologyIncl Zc (subset_univ Pᶜ) 2 (x a)) =
      integralH1.map μ₁ a := fun a => by
    refine (n1 (x a)).trans ?_
    rw [hx a]
    refine (integralH1.map_comp_apply _ μ₃ a).symm.trans ?_
    refine LinearMap.congr_fun (congrArg integralH1.map (ContinuousMap.ext fun θ => ?_)) a
    exact Subtype.ext (heQ (s, c θ)).symm
  have key₂ : ∀ a, sq2.bd Zc 1 (x a) = integralH1.map (hF.meridian s hr hd) a := fun a => by
    have h := n2 (x a)
    rw [hx a, LinearMap.congr_fun (subspaceHomologyMap_id Zc Pᶜ 2) (x a)] at h
    exact h.trans (integralH1.map_comp_apply _ μ₃ a).symm
  have hj := hF.bijective_push₂_compl_finite hfin inter_subset_left
  have hoff : ∀ (u : subspaceHomology Zc (sphereCore F)ᶜ 2),
      univHomologyEquiv Zc 2 (subspaceHomologyIncl Zc (subset_univ Pᶜ) 2
        (subspaceHomologyIncl Zc sq2.left_subset 2 u)) = push₂ (inclOf (sphereCore F)ᶜ) u := by
    intro u
    rw [subspaceHomologyIncl_incl, univHomologyEquiv_incl]
    rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    apply hμ₁.1
    rw [map_zero, ← key₁ a, hF.bd_eq_zero_iff]
    obtain ⟨u, v, huv⟩ := (sq2.bd_eq_zero_iff Zc 1 (x a)).1 ((key₂ a).trans ha)
    rw [← huv, map_sub, map_sub, hoff u, subspaceHomologyIncl_incl, univHomologyEquiv_incl]
    refine Submodule.sub_mem _ ⟨u, rfl⟩ ?_
    rw [hcl]
    exact ⟨v, rfl⟩
  · intro y
    obtain ⟨z, rfl⟩ := (sq2.exists_bd_eq_iff Zc 1 y).2 ⟨h1.elim _ _, h1'.elim _ _⟩
    obtain ⟨a, ha⟩ := hμ₁.2
      (hF.isCoverSquare.bd Zc 1 (subspaceHomologyIncl Zc (subset_univ Pᶜ) 2 z))
    have h0 : hF.isCoverSquare.bd Zc 1
        (subspaceHomologyIncl Zc (subset_univ Pᶜ) 2 (z - x a)) = 0 := by
      rw [map_sub, map_sub, key₁ a, ha, sub_self]
    obtain ⟨u, hu⟩ := (hF.bd_eq_zero_iff _).1 h0
    have hzx : subspaceHomologyIncl Zc sq2.left_subset 2 u = z - x a := by
      apply hj.1
      rw [← hoff u, univHomologyEquiv_incl] at hu
      rw [univHomologyEquiv_incl] at hu
      exact hu
    refine ⟨a, ?_⟩
    rw [← key₂ a, eq_comm, ← sub_eq_zero, ← map_sub, sq2.bd_eq_zero_iff]
    exact ⟨u, 0, by rw [map_zero, sub_zero, hzx]⟩

end HandleCalculus.Wall
