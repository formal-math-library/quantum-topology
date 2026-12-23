/-
A spin class of the manifold with both circles.
-/
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.LevelMap
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Good
import Canon.Other.Proofs.Lemmas.Topology.CircleHom

/-!
# The spin class of the doubled manifold

Off both circles the doubled manifold is the complement of two spheres, whose first homology is
carried to that of the circle by the angle map.  So the classes pulled from the two surgeries
differ there by a class that extends over `W`, and after this change they glue.  A curve of frames
over feet of degree zero keeps both values.

## Main results

* `HandleCalculus.Wall.IsDoubling.exists_spinClass`: the glued class.
-/

open Set Function Filter Topology Metric Module Canon
open SingularHomology (integralH1)
open Manifold.CircleSurgery (circleVector norm_circleVector)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- Space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- A map bijective on first homology with coefficients `ULift ℤ` is so on integral homology. -/
theorem bijective_singularHomologyMap_of_integralH1 {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} (h : Bijective (integralH1.map f)) :
    Bijective (singularHomologyMap 1 f) := by
  let e := AlgebraicTopology.otherHomologyEquiv 1 X
  let e' := AlgebraicTopology.otherHomologyEquiv 1 Y
  have hn : ∀ a, singularHomologyMap 1 f (e a) = e' (integralH1.map f a) := fun a =>
    (AlgebraicTopology.otherHomologyEquiv_naturality f 1 a).symm
  have : (singularHomologyMap 1 f : _ → _) = e' ∘ integralH1.map f ∘ e.symm := funext fun x => by
    obtain ⟨a, rfl⟩ := e.surjective x
    show _ = e' (integralH1.map f (e.symm (e a)))
    rw [e.symm_apply_apply]
    exact hn a
  rw [this]
  exact e'.bijective.comp (h.comp e.symm.bijective)

/-- A left inverse of a map bijective on first homology is its inverse there. -/
theorem singularHomologyMap_leftInverse {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {μ : C(X, Y)} {f : C(Y, X)} (hμ : Bijective (singularHomologyMap 1 μ))
    (hf : f.comp μ = ContinuousMap.id X) (y : singularHomology 1 Y) :
    singularHomologyMap 1 μ (singularHomologyMap 1 f y) = y := by
  obtain ⟨x, rfl⟩ := hμ.surjective y
  rw [← singularHomologyMap_comp f μ, hf, singularHomologyMap_id]

/-- A curve in the circle of degree zero has class zero. -/
theorem closedCurveClass_eq_zero_of_degree {γ : C(Circle, Circle)} (h : Circle.degree γ = 0) :
    closedCurveClass γ = 0 := by
  obtain ⟨l, hl⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero h
  rw [closedCurveClass_eq_of_homotopic (δ := ContinuousMap.const Circle 1) ?_,
    closedCurveClass_const]
  exact ⟨{
    toFun := fun q => Circle.exp ((1 - (q.1 : ℝ)) * l q.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun q => by simpa using (hl q).symm
    map_one_left := fun q => by simp }⟩

/-- **Gluing after a twist.**  When a loop in the overlap carries its first homology and a map to
the circle is the identity on it, the second of two classes odd on turns can be twisted so that
they glue, without a change on the curves over feet of degree zero. -/
theorem exists_isTurnOdd_union_twist {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
    {o : Manifold.Orientation I X} (hE : finrank ℝ E = 4) {A B : Set X} (hA : IsOpen A)
    (hB : IsOpen B) [PathConnectedSpace ↥(A ∩ B : Set X)] (p₀ : ↥(framesOn o (A ∩ B)))
    {u : singularHomology 1 ↥(framesOn o A) →+ ZMod 2}
    {v : singularHomology 1 ↥(framesOn o B) →+ ZMod 2} (hu : IsTurnOdd u) (hv : IsTurnOdd v)
    (f : C(↥B, Circle)) (μ : C(Circle, ↥(A ∩ B))) (hμ : Bijective (singularHomologyMap 1 μ))
    (hfμ : (f.comp (ContinuousMap.inclusion inter_subset_right)).comp μ = ContinuousMap.id Circle) :
    ∃ w : singularHomology 1 ↥(framesOn o (A ∪ B)) →+ ZMod 2, IsTurnOdd w ∧
      Canon.restrictHom (preimage_mono subset_union_left) w = u ∧
      ∀ γ, Circle.degree ((f.comp (footOn o B)).comp γ) = 0 →
        w (closedCurveClass ((ContinuousMap.inclusion (preimage_mono subset_union_right)).comp γ)) =
          v (closedCurveClass γ) := by
  obtain ⟨δ, hδ⟩ := (hu.restrictHom inter_subset_left).exists_sub hE p₀
    (hv.restrictHom inter_subset_right)
  let δB : singularHomology 1 ↥B →+ ZMod 2 :=
    δ.comp ((singularHomologyMap 1 μ).comp (singularHomologyMap 1 f))
  let v' := v + δB.comp (singularHomologyMap 1 (footOn o B))
  have hval : ∀ γ, v' (closedCurveClass γ) = v (closedCurveClass γ) +
      δ (singularHomologyMap 1 μ (closedCurveClass ((f.comp (footOn o B)).comp γ))) := fun γ => by
    show v _ + δ (singularHomologyMap 1 μ (singularHomologyMap 1 f
      (singularHomologyMap 1 (footOn o B) _))) = _
    rw [singularHomologyMap_closedCurveClass, singularHomologyMap_closedCurveClass]
    rfl
  obtain ⟨w, hw, hwu, hwv⟩ := exists_isTurnOdd_union hE hA hB p₀ hu (hv.twist δB) fun γ => by
    have h1 := hδ γ
    rw [restrictHom_closedCurveClass, restrictHom_closedCurveClass] at h1
    have h2 := singularHomologyMap_leftInverse hμ hfμ
      (closedCurveClass ((footOn o (A ∩ B)).comp γ))
    rw [singularHomologyMap_closedCurveClass] at h2
    refine Eq.trans ?_ (hval _).symm
    rw [h1]
    refine Eq.trans ?_ (congrArg (_ + ·) (congrArg δ h2).symm)
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  refine ⟨w, hw, hwu, fun γ hγ => ?_⟩
  rw [← restrictHom_closedCurveClass, hwv]
  refine (hval γ).trans ?_
  rw [closedCurveClass_eq_zero_of_degree hγ, map_zero, map_zero, add_zero]

variable {Z Z' M W : ClosedFour} {T : CircleModel → Z.carrier} {T' : CircleModel → Z'.carrier}
  {F F' : SphereModel → M.carrier} {k : Z.carrier → M.carrier} {k' : Z'.carrier → M.carrier}
  {V V' : CircleModel → W.carrier} {g : W.carrier → Z.carrier} {g' : W.carrier → Z'.carrier}

/-- The complement of the cores of two sphere tubes with disjoint ranges is path connected when
the first has simply connected surgery. -/
theorem IsExchange.isPathConnected_compl_cores [SimplyConnectedSpace Z.carrier]
    (e : IsExchange Z M T F k) (hF' : IsSphereTube M F') (hd : Disjoint (range F) (range F')) :
    IsPathConnected (sphereCore F ∪ sphereCore F')ᶜ := by
  have h1 : IsPathConnected (sphereCore F)ᶜ := by
    rw [← e.image_eq]
    exact e.circleTube.isPathConnected_compl_core.image' fun z hz =>
      (e.isLocalDiffeomorphAt z hz).contMDiffAt.continuousAt.continuousWithinAt
  have : PathConnectedSpace ↥(sphereCore F)ᶜ := isPathConnected_iff_pathConnectedSpace.1 h1
  have hsub : range F' ⊆ (sphereCore F)ᶜ := fun y hy hy' =>
    disjoint_left.1 hd (image_subset_range _ _ hy') hy
  have := EuclideanSpace.pathConnectedSpace_sphere 1
  have hpc : IsPathConnected (F' '' (univ ×ˢ ({0}ᶜ : Set R2))) :=
    (isPathConnected_univ.prod (isPathConnected_compl_singleton_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0)).image
        hF'.isOpenEmbedding.continuous
  have hU := isPathConnected_of_isOpen_union_of_inter (X := ↥(sphereCore F)ᶜ)
    (hF'.isClosed_core.isOpen_compl.preimage continuous_subtype_val)
    (hF'.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val)
    (eq_univ_of_forall fun y => ?_) (?_ : IsPathConnected
      ((Subtype.val ⁻¹' (sphereCore F')ᶜ) ∩ (Subtype.val ⁻¹' range F') :
        Set ↥(sphereCore F)ᶜ))
  · convert hU.image continuous_subtype_val using 1
    rw [Subtype.image_preimage_coe, compl_union]
  · by_cases hy : (y : M.carrier) ∈ sphereCore F'
    · exact Or.inr (image_subset_range _ _ hy)
    · exact Or.inl hy
  · rw [← preimage_inter]
    have hset : (sphereCore F')ᶜ ∩ range F' = F' '' (univ ×ˢ ({0}ᶜ : Set R2)) := by
      ext y
      constructor
      · rintro ⟨hy, q, rfl⟩
        exact ⟨q, ⟨trivial, mt hF'.mem_core_iff.2 hy⟩, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨mt hF'.mem_core_iff.1 hq.2, q, rfl⟩
    rw [hset]
    exact hpc.preimage_coe ((image_subset_range _ _).trans hsub)

namespace IsDoubling

/-- Off both circles the doubled manifold is the complement of the two cores. -/
theorem exists_homeomorph (D : IsDoubling T T' F F' k k' V V' g g') :
    ∃ Φ : ↥(circleCore V ∪ circleCore V')ᶜ ≃ₜ ↥(sphereCore F ∪ sphereCore F')ᶜ,
      ∀ w, (Φ w : M.carrier) = k (g w) := by
  let U : TopologicalSpace.Opens W.carrier := ⟨(circleCore V ∪ circleCore V')ᶜ,
    (D.circleTube.isClosed_core.union D.symm.circleTube.isClosed_core).isOpen_compl⟩
  have hU : ∀ w : U, w.1 ∉ circleCore V ∧ w.1 ∉ circleCore V' := fun w =>
    ⟨fun h => w.2 (Or.inl h), fun h => w.2 (Or.inr h)⟩
  let φ : U → M.carrier := fun w => k (g w)
  have hloc : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ φ := fun w =>
    IsLocalDiffeomorphAt.comp (f := (Subtype.val : U → W.carrier)) (g := k ∘ g) _ _
      (Manifold.isLocalDiffeomorph_subtype_val U w) (D.isLocalDiffeomorphAt (hU w).1 (hU w).2)
  have hemb : IsOpenEmbedding φ := IsOpenEmbedding.of_continuous_injective_isOpenMap
    hloc.contMDiff.continuous (fun v w h => Subtype.ext (D.injOn v.2 w.2 h))
    hloc.isLocalHomeomorph.isOpenMap
  have hr : range φ = (sphereCore F ∪ sphereCore F')ᶜ := by
    refine Subset.antisymm (range_subset_iff.2 fun w => D.comp_notMem (hU w).1 (hU w).2)
      fun y hy => ?_
    obtain ⟨w, hw, hw', rfl⟩ := D.exists_comp_eq hy
    exact ⟨⟨w, fun h => h.elim hw hw'⟩, rfl⟩
  exact ⟨hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr), fun w => rfl⟩

/-- A parallel of the first tube generates the first homology off both circles. -/
theorem bijective_map_parallel (D : IsDoubling T T' F F' k k' V V' g g')
    (h : IsSpherePair Z Z' M F F') {a : R3} (ha : a ≠ 0)
    (μ : C(Circle, ↥((circleCore V')ᶜ ∩ (circleCore V)ᶜ)))
    (hμ : ∀ θ, (μ θ : W.carrier) = V (a, θ)) : Bijective (singularHomologyMap 1 μ) := by
  have := h.left.1
  have := h.right.1
  have hUeq : (circleCore V')ᶜ ∩ (circleCore V)ᶜ = (circleCore V ∪ circleCore V')ᶜ := by
    rw [compl_union, inter_comm]
  refine bijective_singularHomologyMap_of_integralH1 ?_
  obtain ⟨Φ, hΦ⟩ := D.exists_homeomorph
  let Ψ := (Homeomorph.setCongr hUeq).trans Φ
  have hd : ∀ q : R2, ‖q‖ ≤ ‖a‖ → F (Schoenflies.sphereRetraction 2 a, q) ∉ sphereCore F' :=
    fun q _ hq => disjoint_left.1 D.disjoint_spheres (mem_range_self _)
      (image_subset_range _ _ hq)
  have hm : (Ψ : C(_, _)).comp μ =
      D.exchange.sphereTube.meridian (Schoenflies.sphereRetraction 2 a) (norm_pos_iff.2 ha) hd :=
    ContinuousMap.ext fun θ => Subtype.ext ((hΦ _).trans (by
      show k (g (μ θ : W.carrier)) = _
      rw [hμ θ, D.comp_tube ha θ]
      rfl))
  have hb := D.exchange.sphereTube.bijective_map_meridian D.exchange'.sphereTube (by
      rw [(show Disjoint (sphereCore F) (sphereCore F') from D.disjoint_spheres.mono
        (image_subset_range _ _) (image_subset_range _ _)).inter_eq]
      exact finite_empty)
    D.exchange.subsingleton_homologyOne_compl D.exchange'.subsingleton_homologyOne_compl
    h.classesOff_eq (Schoenflies.sphereRetraction 2 a) (norm_pos_iff.2 ha) hd
  rw [← hm, integralH1.map_comp, LinearMap.coe_comp] at hb
  exact (Bijective.of_comp_iff'
    (AlgebraicTopology.singularHomologyLinearEquivOfHomeomorph
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 Ψ).bijective _).1 hb

/-- **The spin class of the doubled manifold.**  Classes odd on turns off the second and off the
first circle give one on `W` which restricts to the first, and to the second on the curves over
feet of degree zero. -/
theorem exists_spinClass (D : IsDoubling T T' F F' k k' V V' g g')
    (h : IsSpherePair Z Z' M F F') {f : W.carrier → Circle} (hf : Continuous f)
    (hfV : ∀ p, ‖p.1‖ ≤ 1 / 2 → f (V p) = p.2)
    {u : singularHomology 1 ↥(framesOn W.orientation (circleCore V')ᶜ) →+ ZMod 2}
    {v : singularHomology 1 ↥(framesOn W.orientation (circleCore V)ᶜ) →+ ZMod 2}
    (hu : IsTurnOdd u) (hv : IsTurnOdd v) :
    ∃ w : singularHomology 1 ↥(framesOn W.orientation univ) →+ ZMod 2, IsTurnOdd w ∧
      (∀ γ, w (closedCurveClass
        ((ContinuousMap.inclusion (preimage_mono (subset_univ _))).comp γ)) =
          u (closedCurveClass γ)) ∧
      ∀ γ, Circle.degree (((⟨f ∘ Subtype.val, hf.comp continuous_subtype_val⟩ :
          C(↥(circleCore V)ᶜ, Circle)).comp (footOn W.orientation _)).comp γ) = 0 →
        w (closedCurveClass ((ContinuousMap.inclusion (preimage_mono (subset_univ _))).comp γ)) =
          v (closedCurveClass γ) := by
  have := h.left.1
  have := h.right.1
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hUeq : (circleCore V')ᶜ ∩ (circleCore V)ᶜ = (circleCore V ∪ circleCore V')ᶜ := by
    rw [compl_union, inter_comm]
  -- the overlap
  have hpc : IsPathConnected ((circleCore V')ᶜ ∩ (circleCore V)ᶜ) := by
    obtain ⟨Φ, -⟩ := D.exists_homeomorph
    rw [hUeq, isPathConnected_iff_pathConnectedSpace]
    have := isPathConnected_iff_pathConnectedSpace.1
      (D.exchange.isPathConnected_compl_cores D.exchange'.sphereTube D.disjoint_spheres)
    exact Φ.symm.surjective.pathConnectedSpace Φ.symm.continuous
  have : PathConnectedSpace ↥((circleCore V')ᶜ ∩ (circleCore V)ᶜ) :=
    isPathConnected_iff_pathConnectedSpace.1 hpc
  obtain ⟨x, hx⟩ := hpc.nonempty
  obtain ⟨p, hp⟩ := Manifold.OrientedFrameBundle.exists_proj_eq W.orientation
    (by rw [hE]; norm_num) x
  let p₀ : ↥(framesOn W.orientation ((circleCore V')ᶜ ∩ (circleCore V)ᶜ)) :=
    ⟨Manifold.OrientedFrameBundle.otherHomeomorph hE p, by
      show Canon.PositiveFrames.foot W.orientation.toOther 4 _ ∈ (circleCore V')ᶜ ∩ (circleCore V)ᶜ
      rw [← proj_otherHomeomorph_symm hE, Homeomorph.symm_apply_apply]
      exact mem_of_eq_of_mem hp hx⟩
  -- the parallel of the first tube
  let a : R3 := EuclideanSpace.single 0 (1 / 4)
  have han : ‖a‖ = 1 / 4 := by simp [a]
  have ha : a ≠ 0 := fun h0 => by simp [h0] at han
  have hmem : ∀ θ, V (a, θ) ∈ (circleCore V')ᶜ ∩ (circleCore V)ᶜ := fun θ =>
    ⟨D.notMem_core _, mt D.circleTube.mem_core_iff.1 ha⟩
  let μ : C(Circle, ↥((circleCore V')ᶜ ∩ (circleCore V)ᶜ)) := ⟨fun θ => ⟨V (a, θ), hmem θ⟩,
    (D.circleTube.isLocalDiffeomorph.contMDiff.continuous.comp
      (Continuous.prodMk_right a)).subtype_mk _⟩
  obtain ⟨w, hw, hwu, hwv⟩ := exists_isTurnOdd_union_twist hE
    D.symm.circleTube.isClosed_core.isOpen_compl D.circleTube.isClosed_core.isOpen_compl p₀ hu hv
    ⟨f ∘ Subtype.val, hf.comp continuous_subtype_val⟩ μ
    (D.bijective_map_parallel h ha μ fun _ => rfl)
    (ContinuousMap.ext fun θ => hfV (a, θ) (by rw [han]; norm_num))
  have hcover : univ ⊆ (circleCore V')ᶜ ∪ (circleCore V)ᶜ := fun y _ => by
    by_cases hy : y ∈ circleCore V'
    · exact Or.inr fun h' => disjoint_left.1 D.disjoint_circles (image_subset_range _ _ h')
        (image_subset_range _ _ hy)
    · exact Or.inl hy
  refine ⟨Canon.restrictHom (preimage_mono hcover) w, hw.restrictHom hcover, fun γ => ?_,
    fun γ hγ => ?_⟩
  · rw [← hwu, restrictHom_closedCurveClass, restrictHom_closedCurveClass]
    rfl
  · rw [← hwv γ hγ, restrictHom_closedCurveClass]
    rfl

end IsDoubling

end HandleCalculus.Wall

end
