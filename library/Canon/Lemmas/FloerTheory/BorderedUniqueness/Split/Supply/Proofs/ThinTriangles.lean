/-
The regions of small translates are thin triangles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleBlock
import Canon.Lemmas.FloerAnalysis.HS.CrossedTriangles
import Canon.Lemmas.FloerAnalysis.HS.Proofs.RotatedRegion
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegion
import Canon.Lemmas.FloerAnalysis.HS.SmallTriangles
import Canon.Lemmas.FloerAnalysis.Stab.SplitTriangles

/-!
# Thin triangles from translate regions

Disjoint regions of small translates in an open set are thin triangles there, also when other
strands of the first family cross them, once every region of the three families outside them
holds a test point or leaves the open set: a triangle that avoids the test points and stays in the
set then avoids everything outside the regions, so it has one component in each, and its free
vertex is the third one.

## Main results

* `FloerTheory.BorderedUniqueness.exists_translateVertex`: the third vertex of such a triangle.
* `FloerTheory.BorderedUniqueness.isThinTriangles_of_translateRegions`: the thin triangles.
-/

noncomputable section

open Set Metric Complex HeegaardFloer HeegaardFloer.CurveFamily SymmetricProductSpace FloerAnalysis
  Manifold3
  FloerAnalysis.HS
open scoped Manifold ContDiff Topology Real

namespace FloerTheory.BorderedUniqueness

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {m : ℕ}
  {α β γ : Fin m → Circle → S} {K E : Fin m → Set S} {Φ : Fin m → S → ℂ} {Ψ : Fin m → ℂ → S}
  {φ : Fin m → OpenPartialHomeomorph S ℂ}
  (hreg : ∀ k, IsTranslateRegion (circleSet α) (α k) (β k) (γ k) (K k) (E k) (Φ k) (Ψ k) (φ k))
  (hdisj : Pairwise (Function.onFun Disjoint K))
  (hother : ∀ k, ∀ p ∈ K k, p ∈ circleSet β ∪ circleSet γ → p ∈ range (β k) ∪ range (γ k))

include hreg hdisj hother in
omit [RiemannSurface S] [Nonempty S] in
/-- The regions are triangular regions for the union of the short sides and all long sides. -/
theorem isTriangleRegion_union (k : Fin m) :
    IsTriangleRegion (K k) (⋃ j, E j) (circleSet β ∪ circleSet γ) (Φ k) (Ψ k) :=
  { (hreg k).region with
    side_right := fun p hp hpE => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hpE
      obtain rfl : j = k := by
        by_contra hne
        exact disjoint_left.1 (hdisj hne) ((hreg j).side_subset hj).2 hp
      exact (hreg j).region.side_right p hp hj
    side_left := fun p hp hpB => (hreg k).region.side_left p hp (hother k p hp hpB) }

include hreg hdisj in
omit [RiemannSurface S] [Nonempty S] in
/-- The short sides and the other strands in the regions are closed. -/
theorem isClosed_sides [T2Space S] :
    IsClosed (⋃ j, E j) ∧ IsClosed ((circleSet α ∩ ⋃ k, K k) \ ⋃ j, E j) := by
  refine ⟨isClosed_iUnion_of_finite fun k => (hreg k).isCompact_side.isClosed, ?_⟩
  have heq : (circleSet α ∩ ⋃ k, K k) \ ⋃ j, E j = ⋃ k, (circleSet α ∩ K k) \ E k := by
    ext p
    simp only [Set.mem_sdiff, mem_inter_iff, mem_iUnion, not_exists]
    refine ⟨fun ⟨⟨h1, k, hk⟩, h2⟩ => ⟨k, ⟨h1, hk⟩, h2 k⟩, fun ⟨k, ⟨h1, hk⟩, h2⟩ =>
      ⟨⟨h1, k, hk⟩, fun j hj => ?_⟩⟩
    obtain rfl : j = k := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) ((hreg j).side_subset hj).2 hk
    exact h2 hj
  rw [heq]
  exact isClosed_iUnion_of_finite fun k => (hreg k).isClosed_rest

include hreg hdisj hother in
/-- **The third vertex.**  A holomorphic triangle with the first two vertices of the regions that
avoids a dense set outside them ends at their third vertices. -/
theorem exists_translateVertex
    (h3 : circleSet α ∩ circleSet β ∩ circleSet γ = ∅) {v : SymmetricProductSpace S m}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S m)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin m → ℂ) StandardDisk.smulI u)
    (hW : IsWhitneyTriangle (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
      (SymmetricProductSpace.mk fun k => Ψ k (-I)) (SymmetricProductSpace.mk fun k => Ψ k (-1))
      v u)
    {D : Set S} (hD : (⋃ k, K k)ᶜ ⊆ closure D)
    (havoid : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → ∀ p ∈ D, p ∉ points (u z)) :
    v = SymmetricProductSpace.mk fun k => Ψ k I := by
  have hR := isTriangleRegion_union hreg hdisj hother
  obtain ⟨hE, hrest⟩ := isClosed_sides hreg hdisj
  have hKc : ∀ k, IsCompact (K k) := fun k => (hR k).image_eq ▸
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hR k).inv_continuousOn
  have hcm : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  obtain ⟨f, -, hfK, -, hfu, -⟩ := exists_components_of_avoids hKc hdisj hu
    (p₀ := fun k => Ψ k (-I)) (fun k => (hR k).inv_mapsTo hcm) hcm (fun z hz => hW.1 z hz) hD havoid
  -- the points on the first side stay on the short sides
  have hstart : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -I → ∀ p ∈ points (u z), p ∈ ⋃ j, E j :=
    fun z hz p hp => by
      rw [hW.1 z hz] at hp
      obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
      exact mem_iUnion.2 ⟨k, (hreg k).vertex_mem⟩
  have hmem : ∀ t : ℝ, exp (t * I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le
  have hkey := forall_points_mem_of_isPreconnected
    (Z := (fun t : ℝ => exp (t * I)) '' Icc (-(π / 2)) (π / 2))
    (isPreconnected_Icc.image _ (by fun_prop))
    ((MultiplicityUnique.continuousOn_diskExtension u).mono
      (by rintro _ ⟨t, -, rfl⟩; exact hmem t)) hE hrest disjoint_sdiff_right (fun w hw p hp => by
      obtain ⟨t, ht, rfl⟩ := hw
      rw [diskExtension, dif_pos (hmem t)] at hp
      by_cases hpE : p ∈ ⋃ j, E j
      · exact Or.inl hpE
      refine Or.inr ⟨⟨mem_iUnion_of_mem_points (hW.2.2.2.1 ⟨_, hmem t⟩
        (norm_exp_ofReal_mul_I t) ?_) hp, ?_⟩, hpE⟩
      · rw [exp_ofReal_mul_I_re]
        exact Real.cos_nonneg_of_mem_Icc ht
      · obtain ⟨k, rfl⟩ := mem_points_mk.1 (hfu ⟨_, hmem t⟩ ▸ hp)
        exact mem_iUnion.2 ⟨k, hfK k (hmem t)⟩)
    (z₀ := -I) ⟨-(π / 2), left_mem_Icc.2 (by linarith [Real.pi_pos]),
      ModelDisk.exp_neg_pi_div_two_mul_I⟩ (fun p hp => by
      rw [diskExtension, dif_pos hcm] at hp
      exact hstart _ rfl p hp)
  have hIm : (I : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  rw [← hW.2.2.1 ⟨I, hIm⟩ rfl, hfu]
  refine congrArg _ (funext fun k => ?_)
  have hp : f k I ∈ points (u ⟨I, hIm⟩) := hfu ⟨I, hIm⟩ ▸ mem_points_mk.2 ⟨k, rfl⟩
  have hγ : f k I ∈ circleSet γ :=
    mem_iUnion_of_mem_points (hW.2.2.2.2.2 ⟨I, hIm⟩ (by simp) (by simp) (by simp)) hp
  have hα : f k I ∈ circleSet α :=
    mem_iUnion_of_mem_points (hW.2.2.2.1 ⟨I, hIm⟩ (by simp) (by simp)) hp
  have hpE : f k I ∈ ⋃ j, E j := hkey I ⟨π / 2, right_mem_Icc.2 (by linarith [Real.pi_pos]), by
    apply Complex.ext <;> simp⟩ _ (by
      rwa [diskExtension, dif_pos hIm])
  have hK := hfK k hIm
  obtain ⟨h1, hre⟩ := (hR k).side_right _ hK hpE
  obtain ⟨-, hre'⟩ := (hR k).side_left _ hK (Or.inr hγ)
  have h0 : (Φ k (f k I)).re = 0 := le_antisymm hre' hre
  have him : |(Φ k (f k I)).im| = 1 := by
    rw [← h1, Complex.norm_eq_sqrt_sq_add_sq, h0]
    simp [Real.sqrt_sq_eq_abs]
  rw [← (hR k).left_inv _ hK]
  rcases (abs_eq zero_le_one).1 him with hi | hi
  · exact congrArg (Ψ k) (Complex.ext (by simpa using h0) (by simpa using hi))
  exfalso
  have hv : f k I = Ψ k (-I) := by
    rw [← (hR k).left_inv _ hK]
    exact congrArg (Ψ k) (Complex.ext (by simpa using h0) (by simpa using hi))
  have hx : Ψ k (-I) ∈ points (u ⟨-I, hcm⟩) := by
    rw [hW.1 ⟨-I, hcm⟩ rfl]
    exact mem_points_mk.2 ⟨k, rfl⟩
  exact h3.le ⟨⟨hα, hv ▸ mem_iUnion_of_mem_points
    (hW.2.2.2.2.1 ⟨-I, hcm⟩ (by simp) (by simp) (by simp)) hx⟩, hγ⟩

include hreg hdisj hother in
/-- **Thin triangles from translate regions.** -/
theorem isThinTriangles_of_translateRegions (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hγ : IsCurveFamily γ)
    (hsmooth : ∀ k, ∀ c ∈ ({α k, β k, γ k} : Set (Circle → S)),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ))
    (hab : Crosses α β) (hbc : Crosses β γ) (hac : Crosses α γ)
    (h3 : circleSet α ∩ circleSet β ∩ circleSet γ = ∅) {U P : Set S} (hKU : ∀ k, K k ⊆ U)
    (hKP : ∀ k, Disjoint (K k) P) {D : Set S} (hD : (⋃ k, K k)ᶜ ⊆ closure D)
    (hDoff : ∀ p ∈ D, p ∉ circleSet α ∪ circleSet β ∪ circleSet γ)
    (hmeet : ∀ p ∈ D, ∃ q ∈ P ∪ Uᶜ,
      q ∈ connectedComponentIn (circleSet α ∪ circleSet β ∪ circleSet γ)ᶜ p) :
    IsThinTriangles U P α β γ (fun k => Ψ k (-I)) (fun k => Ψ k (-1)) (fun k => Ψ k I)
      fun k => ⟨fun z => Ψ k z,
        (hreg k).region.inv_continuousOn.comp_continuous continuous_subtype_val fun z => z.2⟩ := by
  have hR := isTriangleRegion_union hreg hdisj hother
  have hmap : ∀ k (z : closedBall (0 : ℂ) 1), Ψ k z ∈ K k := fun k z =>
    (hreg k).region.inv_mapsTo z.2
  refine ⟨⟨hα, hβ, hγ⟩, hsmooth, ⟨hab, hbc, hac⟩, fun k z => hKU k (hmap k z),
    fun k z => disjoint_left.1 (hKP k) (hmap k z), fun i j hij => ?_, fun k z hz => ?_,
    fun k => ?_, fun k => ?_, fun f v hf hW hpts => ?_⟩
  · exact (hdisj hij).mono (range_subset_iff.2 (hmap i)) (range_subset_iff.2 (hmap j))
  · refine ((hreg k).region.inv_mdifferentiable z hz).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simp [diskExtension, ball_subset_closedBall hw]
  · obtain ⟨σa, σb, σc, -, -, -, ha, hc, hb, -⟩ := (hreg k).directions
    refine ⟨fun z hz => by simp [hz], fun z hz => by simp [hz], fun z hz => by simp [hz],
      fun z h1 h2 => ?_, fun z h1 h2 h3 => ?_, fun z h1 h2 h3 => ?_⟩
    · have harg := abs_le.1 (abs_arg_le_pi_div_two_iff.2 h2)
      refine ⟨σa (arg (z : ℂ)), (ha _ ⟨harg.1, harg.2⟩).trans (congrArg (Ψ k) ?_)⟩
      simpa [h1] using norm_mul_exp_arg_mul_I (z : ℂ)
    · exact ⟨σb (2 * π - Real.arccos (z : ℂ).re), (hb _ ⟨by linarith [Real.arccos_le_pi (z : ℂ).re],
        by linarith [pi_div_two_le_arccos h2]⟩).trans
          (congrArg (Ψ k) (exp_two_pi_sub_arccos_of_im_nonpos h1 h3))⟩
    · exact ⟨σc (Real.arccos (z : ℂ).re),
        (hc _ ⟨pi_div_two_le_arccos h2, Real.arccos_le_pi _⟩).trans
          (congrArg (Ψ k) (exp_arccos_of_im_nonneg h1 h3))⟩
  · obtain ⟨σa, σb, σc, La, Lb, Lc, ha, hc, hb, hLa, hLc, hLb, hta, htc, htb, kx, ky, kv⟩ :=
      (hreg k).directions
    have hext : ∀ t : ℝ, ∀ hk : C(closedBall (0 : ℂ) 1, S), (∀ z, hk z = Ψ k z) →
        diskExtension hk (exp (t * I)) = Ψ k (exp (t * I)) := fun t hk h => by
      rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le), h]
    refine ⟨φ k, (hreg k).mem_maximalAtlas, fun z => (hreg k).subset_source (hmap k z),
      σa, σb, σc, La, Lb, Lc, 1, 0, 1, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
      hLa, hLc, hLb, hta, htc, htb, by simpa using kx, by simpa using ky, by simpa using kv,
      rfl⟩
    · rw [hext t _ fun z => rfl]; exact ha t ht
    · rw [hext t _ fun z => rfl]; exact hc t ht
    · rw [hext t _ fun z => rfl]; exact hb t ht
  · -- a triangle in the set that avoids the test points
    have havoid : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → ∀ p ∈ D, p ∉ points (f z) :=
      fun z _ p hp => by
        obtain ⟨q, hq, hqp⟩ := hmeet p hp
        have hset : (⋃ j, range (α j) ∪ range (β j) ∪ range (γ j)) =
            circleSet α ∪ circleSet β ∪ circleSet γ := by
          simp only [circleSet, iUnion_union_distrib]
        refine Stab.notMem_points_of_triangle (J := fun _ => StandardDisk.smulI 0) (w := q)
          (a := range ∘ α) (b := range ∘ β) (c := range ∘ γ) ?_
          ⟨univ, isOpen_univ, fun _ _ => mem_univ _, fun _ _ _ _ _ => rfl⟩ hW hf.1
          (fun z hz => hf.2 z hz) (Stab.isTriangleMultiplicity_zero_of_notMem hW fun z' h => ?_) z
        · simp only [Function.comp_apply, hset]
          rw [← connectedComponentIn_eq hqp]
          exact mem_connectedComponentIn fun h => hDoff p hp h
        · exact hq.elim (hpts z' q h).2 fun hqU => hqU (hpts z' q h).1
    have hv := exists_translateVertex hreg hdisj hother h3 hf hW hD havoid
    obtain ⟨hE, hrest⟩ := isClosed_sides hreg hdisj
    refine ContinuousMap.ext fun z => ?_
    rw [thinPart_apply]
    refine eq_productTriangle_of_crossed hR hdisj hE hrest
      (fun k => mem_iUnion.2 ⟨k, (hreg k).vertex_mem⟩) hf
      (fun z h1 h2 p hp => mem_iUnion_of_mem_points (hW.2.2.2.1 z h1 h2) hp)
      (fun z h1 h2 p hp => ?_)
      (fun z hz => ?_) hD havoid z
    · rcases le_total (z : ℂ).im 0 with h | h
      · exact Or.inl (mem_iUnion_of_mem_points (hW.2.2.2.2.1 z h1 h2 h) hp)
      · exact Or.inr (mem_iUnion_of_mem_points (hW.2.2.2.2.2 z h1 h2 h) hp)
    · rcases hz with hz | hz | hz
      · rw [hW.1 z hz, hz]
      · rw [hW.2.1 z hz, hz]
      · rw [hW.2.2.1 z hz, hv, hz]

end FloerTheory.BorderedUniqueness

end
