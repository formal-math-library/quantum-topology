/-
Lemmas only: the regions of small translates, read with the vertices rotated, are thin triangles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Proofs.ThinTriangles
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.UnitsRotated

/-!
# Thin triangles from rotated regions

In a slide of lower circles the regions of small translates start on the upper circles, which are
the last family of a triple.  Turned twice they are thin triangles from the zero of the wave and
the crossing with the second family to the crossing with the first: a triangle with the second
and third vertices of the regions that avoids the outside has also their first vertices.

## Main results

* `FloerTheory.BorderedUniqueness.exists_translateFirstVertex`: the first vertex.
* `FloerTheory.BorderedUniqueness.isThinTriangles_of_rotatedRegions`: the thin triangles.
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

omit [RiemannSurface S] [Nonempty S] in
/-- The whole right side of a region is its short side. -/
theorem mem_side_of_re_nonneg [T2Space S] {A : Set S} {a b c : Circle → S} {R F : Set S}
    {Φ₀ : S → ℂ} {Ψ₀ : ℂ → S} {φ₀ : OpenPartialHomeomorph S ℂ}
    (h : IsTranslateRegion A a b c R F Φ₀ Ψ₀ φ₀) (ha : range a ⊆ A) {z : ℂ} (hz : ‖z‖ = 1)
    (hre : 0 ≤ z.re) : Ψ₀ z ∈ F := by
  obtain ⟨σa, σb, σc, La, Lb, Lc, e1, -⟩ := h.directions
  set s := (fun t : ℝ => Ψ₀ (exp (t * I))) '' Icc (-(π / 2)) (π / 2)
  have hmem : ∀ t : ℝ, exp (t * I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le
  have hs : IsPreconnected s := isPreconnected_Icc.image _
    (h.region.inv_continuousOn.comp (by fun_prop) fun t _ => hmem t)
  have hsub : s ⊆ F ∪ (A ∩ R) \ F := by
    rintro _ ⟨t, ht, rfl⟩
    exact or_iff_not_imp_left.2 fun hF =>
      ⟨⟨ha ⟨σa t, e1 t ht⟩, h.region.inv_mapsTo (hmem t)⟩, hF⟩
  have hstart : Ψ₀ (-I) ∈ s := ⟨-(π / 2), left_mem_Icc.2 (by linarith [Real.pi_pos]),
    congrArg Ψ₀ ModelDisk.exp_neg_pi_div_two_mul_I⟩
  have hF : s ⊆ F := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hs F _ h.isCompact_side.isClosed
      h.isClosed_rest hsub (by rw [disjoint_sdiff_right.inter_eq, inter_empty]) with hF | hF
    exacts [hF, absurd h.vertex_mem (hF hstart).2]
  exact hF ⟨arg z, abs_le.1 (abs_arg_le_pi_div_two_iff.2 hre), congrArg Ψ₀ (by
    simpa [hz] using norm_mul_exp_arg_mul_I z)⟩

include hreg hdisj hother in
/-- **The first vertex.**  A holomorphic triangle with the last two vertices of the regions that
avoids a dense set outside them starts at their first vertices. -/
theorem exists_translateFirstVertex
    (h3 : circleSet α ∩ circleSet β ∩ circleSet γ = ∅) {x : SymmetricProductSpace S m}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S m)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin m → ℂ) StandardDisk.smulI u)
    (hW : IsWhitneyTriangle (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
      x (SymmetricProductSpace.mk fun k => Ψ k (-1)) (SymmetricProductSpace.mk fun k => Ψ k I) u)
    {D : Set S} (hD : (⋃ k, K k)ᶜ ⊆ closure D)
    (havoid : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → ∀ p ∈ D, p ∉ points (u z)) :
    x = SymmetricProductSpace.mk fun k => Ψ k (-I) := by
  have hR := isTriangleRegion_union hreg hdisj hother
  obtain ⟨hE, hrest⟩ := isClosed_sides hreg hdisj
  have hKc : ∀ k, IsCompact (K k) := fun k => (hR k).image_eq ▸
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hR k).inv_continuousOn
  have hIm : (I : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  have hcm : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  obtain ⟨f, -, hfK, -, hfu, -⟩ := exists_components_of_avoids hKc hdisj hu
    (p₀ := fun k => Ψ k I) (fun k => (hR k).inv_mapsTo hIm) hIm (fun z hz => hW.2.2.1 z hz) hD
    havoid
  -- the points at the end of the first side are on the short sides
  have hend : ∀ p ∈ points (u ⟨I, hIm⟩), p ∈ ⋃ j, E j := fun p hp => by
    rw [hW.2.2.1 ⟨I, hIm⟩ rfl] at hp
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
    exact mem_iUnion.2 ⟨k, mem_side_of_re_nonneg (hreg k)
      (subset_iUnion (fun j => range (α j)) k) (by simp) (by simp)⟩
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
    (z₀ := I) ⟨π / 2, right_mem_Icc.2 (by linarith [Real.pi_pos]), by
      apply Complex.ext <;> simp⟩ (fun p hp => by
      rw [diskExtension, dif_pos hIm] at hp
      exact hend p hp)
  rw [← hW.1 ⟨-I, hcm⟩ rfl, hfu]
  refine congrArg _ (funext fun k => ?_)
  have hp : f k (-I) ∈ points (u ⟨-I, hcm⟩) := hfu ⟨-I, hcm⟩ ▸ mem_points_mk.2 ⟨k, rfl⟩
  have hα : f k (-I) ∈ circleSet α :=
    mem_iUnion_of_mem_points (hW.2.2.2.1 ⟨-I, hcm⟩ (by simp) (by simp)) hp
  have hβ : f k (-I) ∈ circleSet β :=
    mem_iUnion_of_mem_points (hW.2.2.2.2.1 ⟨-I, hcm⟩ (by simp) (by simp) (by simp)) hp
  have hpE : f k (-I) ∈ ⋃ j, E j := hkey (-I) ⟨-(π / 2),
    left_mem_Icc.2 (by linarith [Real.pi_pos]), ModelDisk.exp_neg_pi_div_two_mul_I⟩ _ (by
      rwa [diskExtension, dif_pos hcm])
  have hK := hfK k hcm
  obtain ⟨h1, hre⟩ := (hR k).side_right _ hK hpE
  obtain ⟨-, hre'⟩ := (hR k).side_left _ hK (Or.inl hβ)
  have h0 : (Φ k (f k (-I))).re = 0 := le_antisymm hre' hre
  have him : |(Φ k (f k (-I))).im| = 1 := by
    rw [← h1, Complex.norm_eq_sqrt_sq_add_sq, h0]
    simp [Real.sqrt_sq_eq_abs]
  rw [← (hR k).left_inv _ hK]
  rcases (abs_eq zero_le_one).1 him with hi | hi
  swap
  · exact congrArg (Ψ k) (Complex.ext (by simpa using h0) (by simpa using hi))
  exfalso
  have hv : f k (-I) = Ψ k I := by
    rw [← (hR k).left_inv _ hK]
    exact congrArg (Ψ k) (Complex.ext (by simpa using h0) (by simpa using hi))
  have hx : Ψ k I ∈ points (u ⟨I, hIm⟩) := by
    rw [hW.2.2.1 ⟨I, hIm⟩ rfl]
    exact mem_points_mk.2 ⟨k, rfl⟩
  exact h3.le ⟨⟨hα, hβ⟩, hv ▸ mem_iUnion_of_mem_points
    (hW.2.2.2.2.2 ⟨I, hIm⟩ (by simp) (by simp) (by simp)) hx⟩

/-- **Thin triangles from rotated regions**: the regions start on the third family. -/
theorem isThinTriangles_of_rotatedRegions {a b c : Fin m → Circle → S}
    (hreg : ∀ k, IsTranslateRegion (circleSet c) (c k) (a k) (b k) (K k) (E k) (Φ k) (Ψ k) (φ k))
    (hdisj : Pairwise (Function.onFun Disjoint K))
    (hother : ∀ k, ∀ p ∈ K k, p ∈ circleSet a ∪ circleSet b → p ∈ range (a k) ∪ range (b k))
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hsmooth : ∀ k, ∀ e ∈ ({a k, b k, c k} : Set (Circle → S)),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => e (Circle.exp θ))
    (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (h3 : circleSet a ∩ circleSet b ∩ circleSet c = ∅) {U P : Set S} (hKU : ∀ k, K k ⊆ U)
    (hKP : ∀ k, Disjoint (K k) P) {D : Set S} (hD : (⋃ k, K k)ᶜ ⊆ closure D)
    (hDoff : ∀ p ∈ D, p ∉ circleSet a ∪ circleSet b ∪ circleSet c)
    (hmeet : ∀ p ∈ D, ∃ q ∈ P ∪ Uᶜ,
      q ∈ connectedComponentIn (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ p) :
    IsThinTriangles U P a b c (fun k => Ψ k (-1)) (fun k => Ψ k I) (fun k => Ψ k (-I))
      fun k => rotateTriangle (rotateTriangle ⟨fun z => Ψ k z,
        (hreg k).region.inv_continuousOn.comp_continuous continuous_subtype_val fun z => z.2⟩) := by
  set Ψ₀ : Fin m → C(closedBall (0 : ℂ) 1, S) := fun k => ⟨fun z => Ψ k z,
    (hreg k).region.inv_continuousOn.comp_continuous continuous_subtype_val fun z => z.2⟩ with hΨ₀
  have hmap : ∀ k (z : closedBall (0 : ℂ) 1), Ψ k z ∈ K k := fun k z =>
    (hreg k).region.inv_mapsTo z.2
  have hval : ∀ k (z : closedBall (0 : ℂ) 1), rotateTriangle (rotateTriangle (Ψ₀ k)) z =
      Ψ k (vertexShiftFun (vertexShiftFun z)) := fun k z => rfl
  have hrange : ∀ k, range (rotateTriangle (rotateTriangle (Ψ₀ k))) ⊆ K k := fun k =>
    range_subset_iff.2 fun z => hmap k (vertexShift (vertexShift z))
  have hW₀ : ∀ k, IsWhitneyTriangle (range (c k)) (range (a k)) (range (b k))
      (Ψ k (-I)) (Ψ k (-1)) (Ψ k I) (Ψ₀ k) := fun k => by
    obtain ⟨σa, σb, σc, -, -, -, e1, e2, e3, -⟩ := (hreg k).directions
    refine ⟨fun z hz => by simp [hΨ₀, hz], fun z hz => by simp [hΨ₀, hz],
      fun z hz => by simp [hΨ₀, hz],
      fun z h1 h2 => ?_, fun z h1 h2 h3 => ?_, fun z h1 h2 h3 => ?_⟩
    · have harg := abs_le.1 (abs_arg_le_pi_div_two_iff.2 h2)
      refine ⟨σa (arg (z : ℂ)), (e1 _ ⟨harg.1, harg.2⟩).trans (congrArg (Ψ k) ?_)⟩
      simpa [h1] using norm_mul_exp_arg_mul_I (z : ℂ)
    · exact ⟨σb (2 * π - Real.arccos (z : ℂ).re), (e3 _ ⟨by linarith [Real.arccos_le_pi (z : ℂ).re],
        by linarith [pi_div_two_le_arccos h2]⟩).trans
          (congrArg (Ψ k) (exp_two_pi_sub_arccos_of_im_nonpos h1 h3))⟩
    · exact ⟨σc (Real.arccos (z : ℂ).re),
        (e2 _ ⟨pi_div_two_le_arccos h2, Real.arccos_le_pi _⟩).trans
          (congrArg (Ψ k) (exp_arccos_of_im_nonneg h1 h3))⟩
  have hR := isTriangleRegion_union hreg hdisj hother
  obtain ⟨hE, hrest⟩ := isClosed_sides hreg hdisj
  refine ⟨⟨ha, hb, hc⟩, hsmooth, ⟨hab, hbc, hac⟩, fun k z => hKU k (hrange k ⟨z, rfl⟩),
    fun k z => disjoint_left.1 (hKP k) (hrange k ⟨z, rfl⟩), fun i j hij => ?_, fun k z hz => ?_,
    fun k => (hW₀ k).rotate.rotate, fun k => ?_, fun f v hf hW hpts => ?_⟩
  · exact (hdisj hij).mono (hrange i) (hrange j)
  · have hz' := norm_vertexShiftFun_lt (norm_vertexShiftFun_lt (mem_ball_zero_iff.1 hz))
    have hd : ∀ w : ℂ, ‖w‖ < 1 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) vertexShiftFun w := fun w hw =>
      (hasDerivAt_vertexShiftFun hw.le).differentiableAt.mdifferentiableAt
    refine MDifferentiableAt.congr_of_eventuallyEq
      (((hreg k).region.inv_mdifferentiable _ (mem_ball_zero_iff.2 hz')).comp z
        ((hd _ (norm_vertexShiftFun_lt (mem_ball_zero_iff.1 hz))).comp z
          (hd _ (mem_ball_zero_iff.1 hz)))) ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [diskExtension, dif_pos (ball_subset_closedBall hw)]
    rfl
  · obtain ⟨σa, σb, σc, La, Lb, Lc, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ :=
      Lower.exists_rotated_directions (hreg k)
    have hext : ∀ t : ℝ, diskExtension (rotateTriangle (rotateTriangle (Ψ₀ k))) (exp (t * I)) =
        Ψ k (vertexShiftFun (vertexShiftFun (exp (t * I)))) := fun t => by
      rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le), hval]
    exact ⟨φ k, (hreg k).mem_maximalAtlas, fun z => (hreg k).subset_source (hrange k ⟨z, rfl⟩),
      σa, σb, σc, La, Lb, Lc, 0, 0, 0, fun t ht => (e1 t ht).trans (hext t).symm,
      fun t ht => (e2 t ht).trans (hext t).symm, fun t ht => (e3 t ht).trans (hext t).symm,
      e4, e5, e6, e7, e8, e9, by simpa using e10, by simpa using e11, by simpa using e12, rfl⟩
  · -- a triangle in the set that avoids the test points
    have havoid : ∀ z : closedBall (0 : ℂ) 1, ∀ p ∈ D, p ∉ points (f z) := fun z p hp => by
      obtain ⟨q, hq, hqp⟩ := hmeet p hp
      have hset : (⋃ j, range (a j) ∪ range (b j) ∪ range (c j)) =
          circleSet a ∪ circleSet b ∪ circleSet c := by
        simp only [circleSet, iUnion_union_distrib]
      refine Stab.notMem_points_of_triangle (J := fun _ => StandardDisk.smulI 0) (w := q)
        (a := range ∘ a) (b := range ∘ b) (c := range ∘ c) ?_
        ⟨univ, isOpen_univ, fun _ _ => mem_univ _, fun _ _ _ _ _ => rfl⟩ hW hf.1
        (fun z hz => hf.2 z hz) (Stab.isTriangleMultiplicity_zero_of_notMem hW fun z' h => ?_) z
      · simp only [Function.comp_apply, hset]
        rw [← connectedComponentIn_eq hqp]
        exact mem_connectedComponentIn fun h => hDoff p hp h
      · exact hq.elim (hpts z' q h).2 fun hqU => hqU (hpts z' q h).1
    have hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace S m)
        (w : TangentSpace 𝓘(ℝ, Fin m → ℂ) q),
        (fun _ => StandardDisk.smulI 0) z q ((fun _ => StandardDisk.smulI 0) z q w) = -w :=
      fun z _ q w => (fun u : Fin m → ℂ => show Complex.I • Complex.I • u = -u by
        rw [smul_smul, Complex.I_mul_I, neg_one_smul]) w
    obtain ⟨hWg, -, hgs, hge⟩ := rotateTriangle_mem_triangleModuli
      (J := fun _ => StandardDisk.smulI 0) hJ (ψ := Quot.mk _ ⟨f, hW⟩)
      (u := f) ⟨hW, rfl, hf.1, fun z hz => hf.2 z hz⟩
    set g := rotateTriangle f
    have hg : IsHolomorphicDisk 𝓘(ℝ, Fin m → ℂ) StandardDisk.smulI g := ⟨hgs, fun z hz => hge z hz⟩
    have hgD : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → ∀ p ∈ D, p ∉ points (g z) :=
      fun z _ => havoid (vertexShift z)
    have hv := exists_translateFirstVertex hreg hdisj hother
      (by rw [← h3, inter_assoc, inter_comm]) hg hWg hD hgD
    have hprod : ∀ z, g z = SymmetricProductSpace.mk fun k => Ψ k z := by
      refine eq_productTriangle_of_crossed hR hdisj hE hrest
        (fun k => mem_iUnion.2 ⟨k, (hreg k).vertex_mem⟩) hg
        (fun z h1 h2 p hp => mem_iUnion_of_mem_points (hWg.2.2.2.1 z h1 h2) hp)
        (fun z h1 h2 p hp => ?_) (fun z hz => ?_) hD hgD
      · rcases le_total (z : ℂ).im 0 with h | h
        · exact Or.inl (mem_iUnion_of_mem_points (hWg.2.2.2.2.1 z h1 h2 h) hp)
        · exact Or.inr (mem_iUnion_of_mem_points (hWg.2.2.2.2.2 z h1 h2 h) hp)
      · rcases hz with hz | hz | hz
        · rw [hWg.1 z hz, hv, hz]
        · rw [hWg.2.1 z hz, hz]
        · rw [hWg.2.2.1 z hz, hz]
    refine ContinuousMap.ext fun z => ?_
    have hz := hprod (vertexShift (vertexShift z))
    rw [show g = rotateTriangle f from rfl, rotateTriangle_apply, vertexShift_iterate_three] at hz
    rw [thinPart_apply, hz]
    rfl

end FloerTheory.BorderedUniqueness

end
