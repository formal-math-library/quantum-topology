import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Prism
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.Acyclic
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.DualityMap
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Twisted cochains near a flat set of codimension two

Let a space have a circle of self-maps from the identity to the identity, and let a twist have the
same unit `u` along the tracks of all points. The prisms over the singular simplices show that `u`
acts on twisted homology as the identity. So there is no homology if `u - 1` is a unit. This applies
to the rotations about a flat set of codimension two, and about its preimage under a map that is
flat near it.

## Main results

* `HandleCalculus.Gompf.isRelAcyclic_range_of_circle`
* `HandleCalculus.Gompf.hasAcyclicNhds_of_flat`
* `HandleCalculus.Gompf.hasAcyclicNhds_comap_of_flat`
-/

noncomputable section

open Canon Finsupp Set Topology SingularSubdivision SpineCalculus.Singular

namespace HandleCalculus.Gompf

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R] {k : ℕ}

/-- A twist as a system of automorphisms of the ring on the singular edges. -/
def automorphisms (θ : EdgeTwist Y R) : LocalSystem R R Y where
  val σ := LinearEquiv.smulOfUnit (θ.val σ)
  val_triangle σ := LinearEquiv.ext fun r ↦ by
    have h : θ.val (σ.comp (face 1 1)) = θ.val (σ.comp (face 1 2)) * θ.val (σ.comp (face 1 0)) :=
      θ.val_face_one σ
    show (θ.val (σ.comp (face 1 1)) : R) * r =
      (θ.val (σ.comp (face 1 0)) : R) * ((θ.val (σ.comp (face 1 2)) : R) * r)
    rw [h, Units.val_mul, mul_comm (θ.val (σ.comp (face 1 2)) : R), mul_assoc]

/-- The boundary of the chains twisted by the system of automorphisms. -/
theorem bdry_automorphisms (θ : EdgeTwist Y R) (c : TwistedChains Y R (k + 1)) :
    (automorphisms θ).bdry k c = θ.boundary k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [LocalSystem.bdry_single, EdgeTwist.boundary, linearCombination_single, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_single, smul_single, smul_eq_mul, mul_one, zsmul_eq_mul]
    refine congrArg (single (σ.comp (face k i))) ?_
    show _ * ((θ.height σ (simplexVertex (i.succAbove 0)) : R) * a) = _
    push_cast
    ring

/-- The track of a point of a simplex under a homotopy of the simplex is a straight edge of the
prism. -/
theorem comp_affineIn_level (H : C(prismSet k, Y)) (p : Splx k) (t : Splx 1) :
    H.comp (affineIn (convex_prismSet k) ![level k 0 p, level k 1 p]) t =
      H (level k (stdSimplexHomeomorphUnitInterval t) p) := by
  refine congrArg H (Subtype.ext ?_)
  have ht := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_two] at ht
  rw [coe_affineIn, Fin.sum_univ_two]
  refine Prod.ext ?_ ?_
  · show t 0 • p.1 + t 1 • p.1 = p.1
    rw [← add_smul, ht, one_smul]
  · show t 0 • (0 : ℝ) + t 1 • (1 : ℝ) = t 1
    simp

/-- **A circle of maps.** If the unit of a twist along the tracks of a homotopy from the identity to
the identity is always `u`, then `u - 1` is zero on homology. -/
theorem exists_boundary_add_eq (θ : EdgeTwist Y R) {F : C(unitInterval × Y, Y)}
    (h₀ : ∀ y, F (0, y) = y) (h₁ : ∀ y, F (1, y) = y) {u : Rˣ}
    (hu : ∀ y, θ.val ⟨fun t ↦ F (stdSimplexHomeomorphUnitInterval t, y), by fun_prop⟩ = u) :
    ∃ P : ∀ k, TwistedChains Y R k →ₗ[R] TwistedChains Y R (k + 1),
      (∀ c, θ.boundary 0 (P 0 c) = (u - 1 : R) • c) ∧
        ∀ k c, θ.boundary (k + 1) (P (k + 1) c) + P k (θ.boundary k c) = (u - 1 : R) • c := by
  let H (k : ℕ) (σ : C(Splx k, Y)) : C(prismSet k, Y) :=
    ⟨fun q ↦ F ((prismCoords k q).2, σ (prismCoords k q).1), by fun_prop⟩
  have hend {k : ℕ} (σ : C(Splx k, Y)) (a : R) :
      (automorphisms θ).prismEnd H k (single σ a) - single σ a = (u - 1 : R) • single σ a := by
    have h : (H k σ).comp (level k 1) = σ := ContinuousMap.ext fun p ↦ h₁ (σ p)
    have hv : θ.val ((H k σ).comp (affineIn (convex_prismSet k)
        ![level k 0 (vertices k 0), level k 1 (vertices k 0)])) = u :=
      (congrArg θ.val (ContinuousMap.ext fun t ↦ comp_affineIn_level (H k σ) _ t)).trans
        (hu (σ (vertices k 0)))
    rw [LocalSystem.prismEnd_single, h, sub_smul, one_smul, smul_single, ← hv]
    rfl
  refine ⟨(automorphisms θ).prism H, fun c ↦ ?_, fun k c ↦ ?_⟩
  · induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | single σ a =>
      rw [← bdry_automorphisms, LocalSystem.bdry_prism_zero _ H σ
        (ContinuousMap.ext fun p ↦ h₀ (σ p)), hend]
  · induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, smul_add, ← hx, ← hy]
      abel
    | single σ a =>
      rw [← bdry_automorphisms, ← bdry_automorphisms, LocalSystem.bdry_prism _ H σ
        (ContinuousMap.ext fun p ↦ h₀ (σ p)) (fun i ↦ rfl), hend]

/-- A circle of maps of a subspace with unit `u` along the tracks kills its twisted chains if
`u - 1` is a unit. -/
theorem isRelAcyclic_range_of_circle (θ : EdgeTwist X R) {g : C(Y, X)} (hg : IsEmbedding g)
    {F : C(unitInterval × Y, Y)} (h₀ : ∀ y, F (0, y) = y) (h₁ : ∀ y, F (1, y) = y) {u : Rˣ}
    (hu : ∀ y, θ.val ⟨fun t ↦ g (F (stdSimplexHomeomorphUnitInterval t, y)), by fun_prop⟩ = u)
    (h : IsUnit (u - 1 : R)) : θ.IsRelAcyclic (range g) ∅ := by
  obtain ⟨P, hP₀, hP⟩ := exists_boundary_add_eq (θ.comap g) h₀ h₁ hu
  obtain ⟨v, hv⟩ := h.exists_left_inv
  have hmem {k : ℕ} (c : TwistedChains Y R k) :
      pushTwisted R g k c ∈ twistedWithin R (range g) k :=
    pushTwisted_mem_within g (A := univ) (fun y _ ↦ mem_range_self y)
      (by rw [twistedWithin_univ]; trivial)
  refine ⟨fun c hc ↦ ?_, fun k c hc hd ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := exists_pushTwisted_eq_of_range hg hc
    refine ⟨_, hmem (v • P 0 c), ?_⟩
    rw [← EdgeTwist.boundary_pushTwisted, map_smul, hP₀, smul_smul, hv, one_smul, sub_self]
    exact zero_mem _
  · obtain ⟨c, rfl⟩ := exists_pushTwisted_eq_of_range hg hc
    have hd := support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ ↦
      hd hσ (mem_range_self (simplexVertex 0)))
    rw [← EdgeTwist.boundary_pushTwisted,
      map_eq_zero_iff _ (pushTwisted_injective hg.injective)] at hd
    have hc' := hP k c
    rw [hd, map_zero, add_zero] at hc'
    refine ⟨_, hmem (v • P (k + 1) c), ?_⟩
    rw [← EdgeTwist.boundary_pushTwisted, map_smul, hc', smul_smul, hv, one_smul, sub_self]
    exact zero_mem _

/-- The unit along the tracks of a circle of maps is the same for points that a path joins. -/
theorem val_track_eq (θ : EdgeTwist Y R) {F : C(unitInterval × Y, Y)} (h₀ : ∀ y, F (0, y) = y)
    (h₁ : ∀ y, F (1, y) = y) {y y' : Y} (h : Joined y y') :
    θ.val ⟨fun t ↦ F (stdSimplexHomeomorphUnitInterval t, y), by fun_prop⟩ =
      θ.val ⟨fun t ↦ F (stdSimplexHomeomorphUnitInterval t, y'), by fun_prop⟩ := by
  obtain ⟨p⟩ := h
  let σ : C(Splx 1, Y) := ⟨fun t ↦ p (stdSimplexHomeomorphUnitInterval t), by fun_prop⟩
  let H : C(prismSet 1, Y) := ⟨fun q ↦ F ((prismCoords 1 q).2, σ (prismCoords 1 q).1), by fun_prop⟩
  let S := (automorphisms θ).segment (convex_prismSet 1) H
  have hl (t : unitInterval) (ht : H.comp (level 1 t) = σ) :
      S (level 1 t (vertices 1 0)) (level 1 t (vertices 1 1)) =
        (automorphisms θ).segment (convex_splx 1) σ (vertices 1 0) (vertices 1 1) := by
    rw [← ht, (automorphisms θ).segment_comp (convex_splx 1) (isAffineBetween_level t) H]
  have hv (i : Fin 2) (r : R) : S (level 1 0 (vertices 1 i)) (level 1 1 (vertices 1 i)) r =
      θ.val ⟨fun t ↦ F (stdSimplexHomeomorphUnitInterval t, σ (vertices 1 i)), by fun_prop⟩ * r :=
    congrArg (fun γ ↦ (θ.val γ : R) * r)
      (ContinuousMap.ext fun t ↦ comp_affineIn_level H (vertices 1 i) t)
  have key : S (level 1 1 (vertices 1 0)) (level 1 1 (vertices 1 1))
        (S (level 1 0 (vertices 1 0)) (level 1 1 (vertices 1 0)) 1) =
      S (level 1 0 (vertices 1 1)) (level 1 1 (vertices 1 1))
        (S (level 1 0 (vertices 1 0)) (level 1 0 (vertices 1 1)) 1) := by
    rw [LocalSystem.segment_segment, LocalSystem.segment_segment]
  rw [hl 1 (ContinuousMap.ext fun t ↦ h₁ (σ t)), hl 0 (ContinuousMap.ext fun t ↦ h₀ (σ t)), hv, hv,
    show σ (vertices 1 0) = y from
      (congrArg p stdSimplexHomeomorphUnitInterval_zero).trans p.source,
    show σ (vertices 1 1) = y' from
      (congrArg p stdSimplexHomeomorphUnitInterval_one).trans p.target, mul_one] at key
  exact Units.ext ((θ.val (σ.comp (affineIn (convex_splx 1) _))).isUnit.mul_left_cancel
    (key.trans ((mul_comm _ _).trans (congrArg (· * _) (mul_one _)))))

section Circles

variable {E : Type} [TopologicalSpace E]

/-- The rotations about the axis, on a subset which they preserve. -/
def rotation {S : Set (E × ℂ)} (hS : ∀ p ∈ S, ∀ z : Circle, (p.1, p.2 * z) ∈ S) :
    C(unitInterval × S, S) where
  toFun q := ⟨(q.2.1.1, q.2.1.2 * Circle.exp (2 * Real.pi * q.1)), hS _ q.2.2 _⟩
  continuous_toFun := by fun_prop

/-- No turn and a full turn are the identity. -/
theorem rotation_ends {S : Set (E × ℂ)} (hS : ∀ p ∈ S, ∀ z : Circle, (p.1, p.2 * z) ∈ S) (p : S) :
    rotation hS (0, p) = p ∧ rotation hS (1, p) = p := by
  refine ⟨Subtype.ext (Prod.ext rfl ?_), Subtype.ext (Prod.ext rfl ?_)⟩ <;> simp [rotation]

/-- A point has arbitrarily small neighbourhoods whose parts in `W` have acyclic twisted chains. -/
def HasAcyclicNhds {W : Set X} (θ : EdgeTwist W R) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ θ.IsRelAcyclic (Subtype.val ⁻¹' V) ∅

/-- Let the complement of `W` be, in an open part that is a product with the plane, the set where
the second coordinate is zero, and let a twist on `W` have the same unit along all circles about it.
If this unit differs from `1` by a unit, then the points of this set have small acyclic
neighbourhoods. -/
theorem hasAcyclicNhds_of_forall_circle {W : Set X} {c : E × ℂ → X} (θ : EdgeTwist W R)
    (hc : IsOpenEmbedding c) (hW : ∀ p, c p ∈ W ↔ p.2 ≠ 0) {u : Rˣ}
    (hu : ∀ (γ : SingularSimplex W 1) (p : E × ℂ),
      (∀ t, (γ t : X) = c (p.1, p.2 * Circle.exp (2 * Real.pi * t 1))) → θ.val γ = u)
    (h : IsUnit (u - 1 : R)) (e : E) : HasAcyclicNhds θ (c (e, 0)) := by
  intro U hU
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hc.continuous.continuousAt hU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hB
  let T : Set (E × ℂ) := {q | q.2 ≠ 0} ∩ A ×ˢ Metric.ball 0 ε
  have hT : ∀ q ∈ T, ∀ z : Circle, (q.1, q.2 * z) ∈ T := fun q hq z ↦
    ⟨mul_ne_zero hq.1 z.coe_ne_zero, hq.2.1, by simpa [Circle.norm_coe] using hq.2.2⟩
  let g : C(T, W) := ⟨fun q ↦ ⟨c q, (hW q).2 q.2.1⟩,
    (hc.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hg : IsEmbedding g := .of_comp g.continuous continuous_subtype_val
    (hc.isEmbedding.comp .subtypeVal)
  have hr : range g = Subtype.val ⁻¹' (c '' A ×ˢ Metric.ball 0 ε) := by
    ext w
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q, q.2.2, rfl⟩
    · rintro ⟨q, hq, hqw⟩
      exact ⟨⟨q, (hW q).1 (hqw ▸ w.2), hq⟩, Subtype.ext hqw⟩
  refine ⟨c '' A ×ˢ Metric.ball 0 ε,
    hc.isOpenMap.image_mem_nhds (prod_mem_nhds hA (Metric.ball_mem_nhds _ hε)),
    image_subset_iff.2 ((prod_mono_right hball).trans hAB), ?_⟩
  exact hr ▸ isRelAcyclic_range_of_circle θ hg (fun q ↦ (rotation_ends hT q).1)
    (fun q ↦ (rotation_ends hT q).2) (fun q ↦ hu _ q.1 fun t ↦ rfl) h

end Circles

section Flat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set X} {c : E × ℂ → X}
  {γ : SingularSimplex W 1} {p : E × ℂ}

/-- The unit of a twist is the same along all circles about a flat set of codimension two. -/
theorem val_circle_eq (θ : EdgeTwist W R) (hc : Continuous c) (hW : ∀ p, c p ∈ W ↔ p.2 ≠ 0)
    (hγ : ∀ t, (γ t : X) = c (p.1, p.2 * Circle.exp (2 * Real.pi * t 1)))
    {γ' : SingularSimplex W 1} {p' : E × ℂ}
    (hγ' : ∀ t, (γ' t : X) = c (p'.1, p'.2 * Circle.exp (2 * Real.pi * t 1))) :
    θ.val γ = θ.val γ' := by
  let S : Set (E × ℂ) := {q | q.2 ≠ 0}
  have hS : ∀ q ∈ S, ∀ z : Circle, (q.1, q.2 * z) ∈ S := fun q hq z ↦ mul_ne_zero hq z.coe_ne_zero
  have hp : p ∈ S := left_ne_zero_of_mul ((hW _).1 (hγ (vertices 1 0) ▸ (γ (vertices 1 0)).2))
  have hp' : p' ∈ S := left_ne_zero_of_mul ((hW _).1 (hγ' (vertices 1 0) ▸ (γ' (vertices 1 0)).2))
  let g : C(S, W) := ⟨fun q ↦ ⟨c q, (hW q).2 q.2⟩, (hc.comp continuous_subtype_val).subtype_mk _⟩
  have hpath : IsPathConnected S := by
    rw [show S = univ ×ˢ {0}ᶜ by ext; simp [S]]
    exact isPathConnected_univ.prod (isPathConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0)
  have h := val_track_eq (θ.comap g) (fun q ↦ (rotation_ends hS q).1)
    (fun q ↦ (rotation_ends hS q).2) ((hpath.joinedIn _ hp _ hp').joined_subtype)
  exact (congrArg θ.val (ContinuousMap.ext fun t ↦ Subtype.ext (hγ t))).trans
    (h.trans (congrArg θ.val (ContinuousMap.ext fun t ↦ Subtype.ext (hγ' t).symm)))

/-- **Flat sets of codimension two.** Let the complement of `W` be, in a chart with values in a
product with the plane, the set where the second coordinate is zero, and let the unit of a twist on
`W` along one circle about it differ from `1` by a unit. Then the points of this set have small
acyclic neighbourhoods. -/
theorem hasAcyclicNhds_of_flat (θ : EdgeTwist W R) (hc : IsOpenEmbedding c)
    (hW : ∀ p, c p ∈ W ↔ p.2 ≠ 0)
    (hγ : ∀ t, (γ t : X) = c (p.1, p.2 * Circle.exp (2 * Real.pi * t 1)))
    (h : IsUnit (θ.val γ - 1 : R)) (e : E) : HasAcyclicNhds θ (c (e, 0)) :=
  hasAcyclicNhds_of_forall_circle θ hc hW
    (fun _ _ hγ' ↦ val_circle_eq θ hc.continuous hW hγ' hγ) h e

/-- Let a map send a set of codimension two, which has a tube, to a flat one, and preserve the
directions normal to it. Then its points have small acyclic neighbourhoods for the twist that is
pulled back. -/
theorem hasAcyclicNhds_comap_of_flat {S : Type} [TopologicalSpace S] {d : S × ℂ → Y} {f : C(Y, X)}
    (θ : EdgeTwist W R) (hc : IsOpenEmbedding c) (hW : ∀ p, c p ∈ W ↔ p.2 ≠ 0)
    (hγ : ∀ t, (γ t : X) = c (p.1, p.2 * Circle.exp (2 * Real.pi * t 1)))
    (h : IsUnit (θ.val γ - 1 : R)) (hd : IsOpenEmbedding d)
    (hfd : ∀ q, ∃ e, ∃ r : ℝ, 0 < r ∧ f (d q) = c (e, r * q.2)) (s : S) :
    HasAcyclicNhds (θ.comap (f.restrictPreimage W)) (d (s, 0)) := by
  choose e r hr hfd using hfd
  have hcont : Continuous fun q ↦ (e q, (r q : ℂ) * q.2) := hc.isInducing.continuous_iff.2
    ((f.continuous.comp hd.continuous).congr hfd)
  have hdW : ∀ q, d q ∈ f ⁻¹' W ↔ q.2 ≠ 0 := fun q ↦ by
    rw [mem_preimage, hfd, hW, mul_ne_zero_iff_left (Complex.ofReal_ne_zero.2 (hr q).ne')]
  refine hasAcyclicNhds_of_forall_circle _ hd hdW (fun δ q hδ ↦ ?_) h s
  have hq : q.2 ≠ 0 := left_ne_zero_of_mul ((hdW _).1 (hδ (vertices 1 0) ▸ (δ (vertices 1 0)).2))
  -- the image of the circle is moved to a round one
  let a (z : unitInterval × Circle) : E × ℂ := (1 - z.1 : ℝ) •
    (e (q.1, q.2 * z.2), (r (q.1, q.2 * z.2) : ℂ) * (q.2 * z.2)) + (z.1 : ℝ) • (0, q.2 * z.2)
  have ha : Continuous a := by
    have := hcont.comp (f := fun z : unitInterval × Circle ↦ (q.1, q.2 * (z.2 : ℂ))) (by fun_prop)
    exact (Continuous.smul (f := fun z : unitInterval × Circle ↦ (1 - z.1 : ℝ)) (by fun_prop)
      this).add (by fun_prop)
  have ha' (z : unitInterval × Circle) : c (a z) ∈ W := (hW _).2 <| by
    have h0 : 0 < (1 - z.1 : ℝ) * r (q.1, q.2 * z.2) + z.1 := by
      have h := hr (q.1, q.2 * z.2)
      obtain h1 | h1 := z.1.2.1.eq_or_lt
      · rwa [← h1, sub_zero, one_mul, add_zero]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 z.1.2.2) h.le) h1
    have h2 : (a z).2 = ((1 - z.1 : ℝ) * r (q.1, q.2 * z.2) + z.1 : ℝ) * (q.2 * z.2) := by
      simp [a]
      ring
    exact h2 ▸ mul_ne_zero (Complex.ofReal_ne_zero.2 h0.ne') (mul_ne_zero hq z.2.coe_ne_zero)
  let Φ : C(unitInterval × Circle, W) := ⟨fun z ↦ ⟨c (a z), ha' z⟩,
    (hc.continuous.comp ha).subtype_mk _⟩
  let F : C(unitInterval × (unitInterval × Circle), unitInterval × Circle) :=
    ⟨fun z ↦ (z.2.1, z.2.2 * Circle.exp (2 * Real.pi * z.1)), by fun_prop⟩
  have hF := val_track_eq (θ.comap Φ) (F := F) (fun y ↦ by simp [F]) (fun y ↦ by simp [F])
    (y := (0, 1)) (y' := (1, 1)) ⟨⟨⟨fun s ↦ (s, 1), by fun_prop⟩, rfl, rfl⟩⟩
  have ht (t : Splx 1) : (stdSimplexHomeomorphUnitInterval t : ℝ) = t 1 := rfl
  have h₀ : (θ.comap (f.restrictPreimage W)).val δ = (θ.comap Φ).val
      ⟨fun t ↦ F (stdSimplexHomeomorphUnitInterval t, (0, 1)), by fun_prop⟩ :=
    congrArg θ.val (ContinuousMap.ext fun t ↦ Subtype.ext <| by
      refine (congrArg f (hδ t)).trans ?_
      simp [Φ, F, a, hfd, ht])
  have h₁ : (θ.comap Φ).val ⟨fun t ↦ F (stdSimplexHomeomorphUnitInterval t, (1, 1)), by fun_prop⟩ =
      θ.val γ :=
    val_circle_eq θ hc.continuous hW (p := (0, q.2)) (fun t ↦ by simp [Φ, F, a, ht]) hγ
  rw [h₀, hF, h₁]

end Flat

end HandleCalculus.Gompf
