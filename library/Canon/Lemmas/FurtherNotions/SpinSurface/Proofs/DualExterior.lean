/-
The complement of the dual link in the result of surgery on a link.
-/
import Canon.Lemmas.Checks.Proofs.SurgeryBoundary
import Canon.Lemmas.Kirby.SurgeryFilling
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.FurtherNotions.SpinSurface.ConeMap
import Canon.Lemmas.FurtherNotions.SpinSurface.LoopCharacter
import Canon.Lemmas.FurtherNotions.SpinSurface.Setting

/-!
# The complement of the dual link

Let `M` be the boundary of the 2-handlebody of a link in the 3-sphere.  The part of `M` off the
cocores of the handles retracts onto the exterior of the link.  So it is connected, and a character
of its fundamental group which is trivial on the meridians of the link is trivial.

## Main results

* `FurtherNotions.SpinSurface.boundary_eq`: the boundary of the 2-handlebody.
* `FurtherNotions.SpinSurface.pathConnectedSpace_dualExterior`
* `FurtherNotions.SpinSurface.eq_one_of_forall_positiveMeridian`
-/

open scoped Manifold ContDiff unitInterval
open Metric Set Topology TopologicalSpace FundamentalGroup

noncomputable section

namespace FurtherNotions.SpinSurface

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L}

/-- The image of the boundary of the 2-handlebody under the map to `ℝ⁴`: the exterior of the link in
the 3-sphere and the parts of the rays from the boundary of the tube to infinity. -/
def shell (T : Knot.Tube L) : Set (EuclideanSpace ℝ (Fin 4)) :=
  Subtype.val '' T.exterior ∪ {x | ∃ i t, ∃ w : ℂ, ∃ r : ℝ, ‖w‖ = 1 ∧ 1 ≤ r ∧
    r • (T i (t, w) : EuclideanSpace ℝ (Fin 4)) = x}

/-- The points of the shell are the multiples of points of the exterior, and points off the sphere
lie on the rays from the boundary of the tube. -/
theorem exists_of_mem_shell {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ shell T) :
    1 ≤ ‖x‖ ∧ ∃ y ∈ T.exterior, ‖x‖ • (y : EuclideanSpace ℝ (Fin 4)) = x ∧
      ∀ r : ℝ, 1 ≤ r → r ≤ ‖x‖ → r • (y : EuclideanSpace ℝ (Fin 4)) ∈ shell T := by
  rcases hx with ⟨y, hy, rfl⟩ | ⟨i, t, w, r, hw, hr, rfl⟩
  · have h1 := mem_sphere_zero_iff_norm.1 y.2
    refine ⟨h1.ge, y, hy, by rw [h1, one_smul], fun r hr hr' => ?_⟩
    rw [le_antisymm (hr'.trans h1.le) hr, one_smul]
    exact Or.inl ⟨y, hy, rfl⟩
  · have h1 : ‖r • (T i (t, w) : EuclideanSpace ℝ (Fin 4))‖ = r := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 (T i _).2, mul_one,
        Real.norm_of_nonneg (by linarith)]
    rw [h1]
    exact ⟨hr, T i (t, w), T.apply_mem_exterior_iff.2 hw.ge, rfl, fun r' hr' _ =>
      Or.inr ⟨i, t, w, r', hw, hr', rfl⟩⟩

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W}
  {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} {b : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W}

/-- **The boundary of the 2-handlebody** consists of the exterior of the link in the 3-sphere and
the parts `D² × S¹` of the handles. -/
theorem boundary_eq (hW : Kirby.IsTwoHandlebodyData oW T φ b η) :
    (𝓡∂ 4).boundary W = (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => b x) '' T.exterior ∪
      ⋃ i, η i '' (closedBall 0 1 ×ˢ sphere 0 1) := by
  have hbd : φ '' Kirby.Trace.surgeredSphere (Kirby.attachingMap T) = (𝓡∂ 4).boundary W := by
    rw [← Checks.SurgeryBoundary.boundary_trace T, TopManifold.image_boundary,
      TopManifold.boundary_eq_modelBoundary]
  rw [← hbd, Kirby.Trace.surgeredSphere, image_union, image_iUnion, image_image,
    Kirby.exterior_attachingMap]
  congr 1
  · exact image_congr fun x _ => (hW.1 ⟨x, sphere_subset_closedBall x.2⟩).symm
  · refine iUnion_congr fun i => Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨(p.1, p.2), ⟨p.1.2, mem_sphere_zero_iff_norm.2 hp⟩, hW.2.1 i p⟩
    · rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
      exact ⟨_, ⟨(⟨p.1, h1⟩, ⟨p.2, sphere_subset_closedBall h2⟩), mem_sphere_zero_iff_norm.1 h2,
        rfl⟩, (hW.2.1 i (⟨p.1, h1⟩, ⟨p.2, sphere_subset_closedBall h2⟩)).symm⟩

/-- The boundary of the 2-handlebody off the cocores is the shell. -/
theorem image_coneMap_boundary (hW : Kirby.IsTwoHandlebodyData oW T φ b η) :
    coneMap φ '' ((𝓡∂ 4).boundary W \ cocores η) = shell T := by
  rw [boundary_eq hW]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨⟨y, hy, rfl⟩ | hp, hc⟩, rfl⟩
    · exact Or.inl ⟨y, hy, (coneMap_ball hW (sphere_subset_closedBall y.2)).symm⟩
    · obtain ⟨i, q, ⟨h1, h2⟩, rfl⟩ := mem_iUnion.1 hp
      have hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
        ⟨h1, sphere_subset_closedBall h2⟩
      have h0 : 0 < ‖q.1‖ := norm_pos_iff.2 fun h0 => hc ((handle_mem_cocores_iff hW hq).2 h0)
      exact Or.inr ⟨i, Complex.arg q.1, q.2, ‖q.1‖⁻¹, mem_sphere_zero_iff_norm.1 h2,
        (one_le_inv₀ h0).2 (mem_closedBall_zero_iff.1 h1), (coneMap_handle hW i hq).symm⟩
  · rintro _ (⟨y, hy, rfl⟩ | ⟨i, t, w, r, hw, hr, rfl⟩)
    · exact ⟨b y, ⟨Or.inl ⟨y, hy, rfl⟩, ball_notMem_cocores hW (sphere_subset_closedBall y.2)⟩,
        coneMap_ball hW (sphere_subset_closedBall y.2)⟩
    · have hr0 : 0 < r⁻¹ := inv_pos.2 (one_pos.trans_le hr)
      let z : ℂ := (r⁻¹ : ℝ) * Circle.exp t
      have hz : ‖z‖ = r⁻¹ := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have hz1 : z ∈ closedBall (0 : ℂ) 1 :=
        mem_closedBall_zero_iff.2 (hz.le.trans (inv_le_one_of_one_le₀ hr))
      have hq : (z, w) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
        ⟨hz1, mem_closedBall_zero_iff.2 hw.le⟩
      refine ⟨η i (z, w), ⟨Or.inr (mem_iUnion.2 ⟨i, _, ⟨hz1, mem_sphere_zero_iff_norm.2 hw⟩,
        rfl⟩), fun h => ?_⟩, ?_⟩
      · have h1 : z = 0 := (handle_mem_cocores_iff hW hq).1 h
        rw [← norm_eq_zero, hz] at h1
        exact hr0.ne' h1
      · rw [coneMap_handle hW i hq, hz, inv_inv, Complex.arg_real_mul _ hr0, T.apply_arg_exp]

section Retraction

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {j : M → W} {V : Opens M}

/-- The boundary off the cocores is embedded in `ℝ⁴` as the shell. -/
theorem isEmbedding_coneMap_boundary (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hj : o.IsBoundary j oW) (hV : (V : Set M) = j ⁻¹' (cocores η)ᶜ) :
    IsEmbedding (fun y : V => coneMap φ (j y)) ∧
      range (fun y : V => coneMap φ (j y)) = shell T := by
  have hmem : ∀ y : V, j y ∈ (cocores η)ᶜ := fun y => hV.subset y.2
  refine ⟨(isClosedEmbedding_coneMap hW).isEmbedding.comp
    ((hj.2.1.comp IsEmbedding.subtypeVal).codRestrict _ hmem), ?_⟩
  rw [← image_coneMap_boundary hW, ← hj.2.2.1]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨j y, ⟨mem_range_self _, hmem y⟩, rfl⟩
  · rintro ⟨_, ⟨⟨y, rfl⟩, hy⟩, rfl⟩
    exact ⟨⟨y, hV.symm.subset hy⟩, rfl⟩

/-- Continuous maps to the shell are continuous maps to the boundary off the cocores. -/
theorem exists_lift_shell (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hj : o.IsBoundary j oW) (hV : (V : Set M) = j ⁻¹' (cocores η)ᶜ) {Y : Type*}
    [TopologicalSpace Y] {f : Y → EuclideanSpace ℝ (Fin 4)} (hf : Continuous f)
    (hfs : ∀ y, f y ∈ shell T) : ∃ F : C(Y, V), ∀ y, coneMap φ (j (F y)) = f y := by
  obtain ⟨he, hr⟩ := isEmbedding_coneMap_boundary hW hj hV
  choose F hF using fun y => (hr ▸ hfs y : f y ∈ range fun y : V => coneMap φ (j y))
  exact ⟨⟨F, he.isInducing.continuous_iff.2 (hf.congr fun y => (hF y).symm)⟩, hF⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- The wide tube has radius `2`. -/
theorem apply_mem_exterior_scale_iff {i : Fin m} {t : ℝ} {w : ℂ} :
    T i (t, w) ∈ (T.scale 2 two_ne_zero).exterior ↔ 2 ≤ ‖w‖ := by
  have h : T i (t, w) = T.scale 2 two_ne_zero i (t, (2 : ℝ)⁻¹ * w) := by
    rw [Knot.Tube.scale_apply, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ two_ne_zero,
      Complex.ofReal_one, one_mul]
  rw [h, Knot.Tube.apply_mem_exterior_iff, norm_mul, Complex.norm_real, norm_inv,
    Real.norm_of_nonneg zero_le_two, le_inv_mul_iff₀ two_pos, mul_one]

/-- The exterior of the wide tube does not meet the open tubes of radius `2`. -/
theorem notMem_of_mem_exterior_scale {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∈ (T.scale 2 two_ne_zero).exterior) (i : Fin m) : y ∉ T i '' univ ×ˢ ball 0 2 := by
  rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
  exact (apply_mem_exterior_scale_iff.1 hy).not_gt (mem_ball_zero_iff.1 hw)

/-- The shrinking maps of the wide tube preserve the exterior of the tube. -/
theorem shrink_scale_mem_exterior {s : ℝ} (hs : 0 ≤ s)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∈ T.exterior) :
    (T.scale 2 two_ne_zero).shrink s y ∈ T.exterior := by
  by_cases h : ∃ i, ∃ p : ℝ × ℂ, T.scale 2 two_ne_zero i p = y
  · obtain ⟨i, ⟨t, w⟩, rfl⟩ := h
    rw [Knot.Tube.scale_apply, T.apply_mem_exterior_iff] at hy
    have hw : w ≠ 0 := by
      rintro rfl
      rw [mul_zero, norm_zero] at hy
      linarith
    rw [Knot.Tube.shrink_apply, Knot.Tube.scale_apply, T.apply_mem_exterior_iff, norm_mul,
      Knot.Tube.norm_radial_max hs hw]
    refine hy.trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
  · rwa [Knot.Tube.shrink_of_forall_ne _ _ fun i p hp => h ⟨i, p, hp⟩]

/-- **The boundary off the cocores retracts onto the exterior of the link.**  The composite of the
map `p` to the complement of the link with the map `ψ` back, which is the inclusion of the exterior
off the tubes of radius `2`, is homotopic to the identity. -/
theorem exists_homotopic_id (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hj : IsBoundaryMap o oW T g b j) (hV : (V : Set M) = j ⁻¹' (cocores η)ᶜ) :
    ∃ (p : C(V, L.complementOf Finset.univ)) (ψ : C(L.complementOf Finset.univ, V)),
      (∀ y : L.complementOf Finset.univ, (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
        (T.scale 2 two_ne_zero).exterior → (ψ y : M) = g y) ∧
      (ψ.comp p).Homotopic (ContinuousMap.id V) := by
  rw [L.complementOf_univ]
  have hjb := hj.isBoundary
  obtain ⟨he, hr⟩ := isEmbedding_coneMap_boundary hW hjb hV
  let e : V → EuclideanSpace ℝ (Fin 4) := fun y => coneMap φ (j y)
  have hes : ∀ y : V, e y ∈ shell T := fun y => hr ▸ mem_range_self y
  let T₂ := T.scale 2 two_ne_zero
  -- the map to the exterior
  choose hn q hq hqe hqs using fun y : V => exists_of_mem_shell (hes y)
  have hn0 : ∀ y, ‖e y‖ ≠ 0 := fun y => (one_pos.trans_le (hn y)).ne'
  have hqc : Continuous q := by
    refine continuous_induced_rng.2 (((he.continuous.norm.inv₀ hn0).smul he.continuous).congr
      fun y => ?_)
    exact (inv_smul_eq_iff₀ (hn0 y)).2 (hqe y).symm
  let p : C(V, L.complement) :=
    ⟨fun y => ⟨q y, T.exterior_subset_coe_complement (hq y)⟩, hqc.subtype_mk _⟩
  -- the map back
  have hsh : Continuous fun z : I × L.complement =>
      (T₂.shrink z.1 z.2 : EuclideanSpace ℝ (Fin 4)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp T₂.shrinkHomotopy.continuous)
  have hsub : ∀ y, y ∈ T₂.exterior → y ∈ T.exterior := fun y hy hy' => by
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy'
    linarith [apply_mem_exterior_scale_iff.1 hy, mem_ball_zero_iff.1 hw]
  obtain ⟨ψ, hψ⟩ := exists_lift_shell hW hjb hV (hsh.comp (Continuous.prodMk_right (1 : I)))
    fun y => Or.inl ⟨_, hsub _ (T₂.shrink_one_mem_exterior y.2), rfl⟩
  -- the homotopies
  obtain ⟨H₁, hH₁⟩ := exists_lift_shell (Y := I × V) hW hjb hV
    (f := fun z => ((1 - (z.1 : ℝ)) * ‖e z.2‖ + z.1) • (q z.2 : EuclideanSpace ℝ (Fin 4)))
    (by
      have := he.continuous
      fun_prop) fun z => hqs z.2 _ (by nlinarith [hn z.2, z.1.2.1, z.1.2.2])
        (by nlinarith [hn z.2, z.1.2.1, z.1.2.2])
  obtain ⟨H₂, hH₂⟩ := exists_lift_shell (Y := I × V) hW hjb hV
    (hsh.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd)))
    fun z => Or.inl ⟨_, shrink_scale_mem_exterior z.1.2.1 (hq z.2), rfl⟩
  obtain ⟨ρ, hρ⟩ := exists_lift_shell (Y := V) hW hjb hV (continuous_subtype_val.comp hqc)
    fun y => Or.inl ⟨_, hq y, rfl⟩
  have hjy : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, y ∈ T₂.exterior → j (g y) = b y :=
    fun y hy => hj.apply_eq _ (notMem_of_mem_exterior_scale hy)
  refine ⟨p, ψ, fun y hy => hjb.2.1.injective (injOn_coneMap hW (hV.subset (ψ y).2) ?_ ?_), ?_⟩
  · rw [hjy y hy]
    exact ball_notMem_cocores hW (sphere_subset_closedBall y.1.2)
  · rw [hjy y hy, coneMap_ball hW (sphere_subset_closedBall y.1.2)]
    refine (hψ y).trans (congrArg Subtype.val (?_ : T₂.shrink 1 y = y))
    exact T₂.shrink_of_mem_exterior le_rfl hy
  · refine (ContinuousMap.Homotopic.trans (g := ρ) ⟨⟨H₁, fun y => he.injective ?_,
      fun y => he.injective ?_⟩⟩ ⟨⟨H₂, fun y => he.injective ?_, fun y => he.injective ?_⟩⟩).symm
    · refine (hH₁ _).trans (Eq.trans ?_ (hqe y))
      simp
    · refine (hH₁ _).trans (Eq.trans ?_ (hρ y).symm)
      simp
    · refine (hH₂ _).trans (Eq.trans ?_ (hρ y).symm)
      exact congrArg Subtype.val (T₂.shrink_zero (q y))
    · exact (hH₂ _).trans (hψ (p y)).symm

/-- The points of the positive meridian have distance `2` from the core of the tube. -/
theorem positiveMeridian_mem_exterior (T : Knot.Tube L) (k : Fin m) (z : Circle) :
    T.positiveMeridian k z ∈ (T.scale 2 two_ne_zero).exterior := by
  simp only [Knot.Tube.positiveMeridian, ContinuousMap.coe_mk]
  split_ifs
  · simp [apply_mem_exterior_scale_iff, Circle.norm_coe]
  · simp [apply_mem_exterior_scale_iff, Circle.norm_coe]

/-- **The boundary off the cocores is connected.** -/
theorem pathConnectedSpace_dualExterior (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hj : IsBoundaryMap o oW T g b j) (hV : (V : Set M) = j ⁻¹' (cocores η)ᶜ) :
    PathConnectedSpace V := by
  obtain ⟨p, ψ, -, ⟨H⟩⟩ := exists_homotopic_id hW hj hV
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (by norm_num)
  have hc := isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf Finset.univ)
  obtain ⟨x⟩ := hc.nonempty
  have h : ∀ y, Joined (ψ (p y)) y := fun y => ⟨H.evalAt y⟩
  exact ⟨⟨ψ x⟩, fun y y' => ((h y).symm.trans
    ((PathConnectedSpace.joined (p y) (p y')).map ψ.continuous)).trans (h y')⟩

/-- **A character of the boundary off the cocores which is trivial on the meridians of the link is
trivial.** -/
theorem eq_one_of_forall_positiveMeridian (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hj : IsBoundaryMap o oW T g b j) (hV : (V : Set M) = j ⁻¹' (cocores η)ᶜ) {x₀ : V}
    {G : Type*} [CommGroup G] {f : FundamentalGroup V x₀ →* G}
    (hf : ∀ k (δ : C(Circle, V)), (∀ z, (δ z : M) = g (T.positiveMeridian k z)) →
      KillsLoop f δ) : f = 1 := by
  obtain ⟨p, ψ, hψ, H⟩ := exists_homotopic_id hW hj hV
  have := pathConnectedSpace_dualExterior hW hj hV
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (by norm_num)
  have hc := isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf Finset.univ)
  obtain ⟨f', hf'⟩ := exists_isLoopPullback ψ f (p x₀)
  let T₂ := T.scale 2 two_ne_zero
  -- the character of the complement of the link is trivial
  have h1 : ∀ u, f' u = 1 := T₂.eq_one_of_forall_meridianOf Finset.univ f' fun k _ => by
    have hμ : ∀ z, T.positiveMeridian k z ∈ L.complementOf Finset.univ := fun z => by
      rw [L.complementOf_univ]
      exact T₂.exterior_subset_coe_complement (positiveMeridian_mem_exterior T k z)
    let μ : C(Circle, L.complementOf Finset.univ) :=
      ⟨fun z => ⟨T.positiveMeridian k z, hμ z⟩, (T.positiveMeridian k).continuous.subtype_mk _⟩
    have h2 : KillsLoop f' μ := fun u hu => by
      obtain ⟨a, ha⟩ := exists_representsLoop x₀ (ψ.comp μ)
      rw [hf' μ u a hu ha]
      exact hf k _ (fun z => hψ _ (positiveMeridian_mem_exterior T k z)) a ha
    by_cases ho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).Preserves (Manifold.sphereOrientation 3) (T k)
    · convert h2
      refine ContinuousMap.ext fun z => Subtype.ext ?_
      show T k (0, (2 : ℝ) * (z : ℂ)) = T.positiveMeridian k z
      simp [Knot.Tube.positiveMeridian, ho]
    · refine h2.inv fun z => Subtype.ext ?_
      show T k (0, (2 : ℝ) * (z : ℂ)) = T.positiveMeridian k z⁻¹
      rw [Knot.Tube.positiveMeridian, ContinuousMap.coe_mk, if_neg ho, Circle.coe_inv_eq_conj,
        Complex.conj_conj, Complex.ofReal_ofNat]
  refine MonoidHom.ext fun a => ?_
  obtain ⟨γ, hγ⟩ := exists_representsLoop_self a
  obtain ⟨u, hu⟩ := exists_representsLoop (p x₀) (p.comp γ)
  have h2 := hf' (p.comp γ) u a hu (hγ.of_homotopic
    (ContinuousMap.Homotopic.comp H.symm (ContinuousMap.Homotopic.refl γ)))
  rw [← h2, h1, MonoidHom.one_apply]

end Retraction

end FurtherNotions.SpinSurface

end
