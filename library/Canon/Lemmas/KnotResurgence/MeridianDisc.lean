/-
Meridian loops are the simple closed curves that bound a disc in the tube.
-/
import Canon.KnotResurgence.TriangulationDatum
import Canon.Lemmas.Checks.TorusSlopeCurve
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Links3.Topology.CirclePath
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Topology.Isotopy
import Canon.Lemmas.Topology.SolidTorusIsotopy

/-!
# The meridian of a knot bounds a disc in the tube

The meridian of a knot is the simple closed curve on the boundary torus `∂N(K)` that bounds a disc
in the solid torus `N(K)` and none on `∂N(K)`.  The library counts how often a curve winds around
the knot and along it.  Here it is shown that this is the same.

An essential simple closed curve of the torus has coprime winding numbers, and a disc in the solid
torus makes the one along the core zero.  Conversely, an isotopy of the torus moves a curve with
winding numbers `(±1, 0)` to the boundary of a flat disc, and it extends over the solid torus.

## Main result

* `Knot.Tube.isMeridianLoop_iff_boundsDisk`
-/

open Set Metric Topology Surface SolidTorusExtension
open scoped unitInterval Manifold

noncomputable section

namespace Knot.Tube

/-- The boundary torus of the solid torus. -/
private def rim (x : Circle × Circle) : closedBall (0 : ℂ) 1 × Circle := (circleToDisc x.1, x.2)

private theorem isEmbedding_rim : IsEmbedding rim := by
  have hc : Continuous rim := by
    unfold rim circleToDisc
    fun_prop
  refine (hc.isClosedEmbedding fun x y h => ?_).isEmbedding
  exact Prod.ext (Circle.ext (congrArg (fun z => (z.1 : ℂ)) h)) (Prod.mk.inj h).2

/-- A simple closed curve of the boundary of the solid torus bounds a disc in the solid torus and
none on the boundary exactly if it winds once around the core, in either sense, and zero times along
it. -/
private theorem boundsDisk_rim_iff {g : C(Circle, Circle × Circle)} (hg : Function.Injective g) :
    BoundsDisk (range (rim ∘ g)) ∧ ¬ BoundsDisk (range g) ↔
      (Circle.degree (ContinuousMap.fst.comp g) = 1 ∨
        Circle.degree (ContinuousMap.fst.comp g) = -1) ∧
      Circle.degree (ContinuousMap.snd.comp g) = 0 := by
  have hge : IsEmbedding g := (g.continuous.isClosedEmbedding hg).isEmbedding
  constructor
  · rintro ⟨h₁, h₂⟩
    have hq : Circle.degree (ContinuousMap.snd.comp g) = 0 := by
      have h := ((isContractibleCurve_iff_forall_parametrisation _).1 h₁.isContractibleCurve).2
        ⟨rim ∘ g, isEmbedding_rim.continuous.comp g.continuous⟩ (isEmbedding_rim.comp hge) rfl
      exact Circle.degree_eq_zero_iff_nullhomotopic.2 (h.comp_right ContinuousMap.snd)
    obtain ⟨⟨⟨p, q⟩, hpq⟩, h, -⟩ := Checks.TorusSlopeCurve.existsUnique_orientedAmbientIsotopic hg
      fun h => h₂ (IsContractibleCurve.boundsDisk_torus ⟨g, hge, rfl, h⟩)
    obtain ⟨hp, hq'⟩ := Checks.TorusSlopeCurve.degree_eq h
    refine ⟨?_, hq⟩
    rw [hp]
    have h0 : q = 0 := hq'.symm.trans hq
    subst h0
    exact Int.isUnit_iff.1 (isCoprime_zero_right.1 hpq)
  · rintro ⟨hp, hq⟩
    have hn : ¬ g.Nullhomotopic := fun h => by
      have h := Circle.degree_eq_zero_iff_nullhomotopic.2 (h.comp_right ContinuousMap.fst)
      rcases hp with hp | hp <;> simp [h] at hp
    refine ⟨?_, fun h => hn (((isContractibleCurve_iff_forall_parametrisation _).1
      h.isContractibleCurve).2 g hge rfl)⟩
    obtain ⟨⟨⟨p, q⟩, hpq⟩, h, -⟩ :=
      Checks.TorusSlopeCurve.existsUnique_orientedAmbientIsotopic hg hn
    obtain ⟨hp', hq'⟩ := Checks.TorusSlopeCurve.degree_eq h
    obtain ⟨G, θ, hG, -, hGθ⟩ := h
    obtain rfl : q = 0 := hq'.symm.trans hq
    obtain ⟨F, hF0, hF1, hF⟩ := Homeomorph.isotopic_iff.1 hG
    obtain ⟨S, -, hS⟩ := exists_homeomorph_of_isotopy F F.continuous (fun t => (hF t).bijective) hF0
    have hSg (z : Circle) : S (rim (g z)) = (circleToDisc (θ z ^ p), 1) := by
      refine (hS _ _).trans ?_
      rw [hF1, Prod.mk.eta, hGθ]
      exact Prod.ext rfl (zpow_zero _)
    rw [← boundsDisk_image_homeomorph S]
    refine ⟨fun w => (w, 1), (Continuous.isClosedEmbedding (by fun_prop) fun _ _ h =>
      congrArg Prod.fst h).isEmbedding, ?_⟩
    ext ⟨w, v⟩
    constructor
    · rintro ⟨w, hw, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      let c : Circle := ⟨(w : ℂ), mem_sphere_zero_iff_norm.2 hw⟩
      obtain ⟨u, hu⟩ : ∃ u : Circle, u ^ p = c := by
        rw [show _ = p from hp'] at hp
        obtain rfl | rfl := hp
        · exact ⟨c, zpow_one c⟩
        · exact ⟨c⁻¹, by rw [zpow_neg_one, inv_inv]⟩
      refine ⟨_, ⟨θ.symm u, rfl⟩, (hSg _).trans (Prod.ext (Subtype.ext ?_) rfl)⟩
      rw [θ.apply_symm_apply, hu]
      rfl
    · rintro ⟨_, ⟨z, rfl⟩, h⟩
      exact ⟨circleToDisc (θ z ^ p), (θ z ^ p).norm_coe, (hSg z).symm.trans h⟩

/-- A real path that lifts a map of the circle grows by `2π` times its degree. -/
private theorem sub_eq_degree_mul {f : C(Circle, Circle)} {b : C(I, ℝ)}
    (h : ∀ s : I, f (Circle.exp (2 * Real.pi * s)) = Circle.exp (b s)) :
    b 1 - b 0 = Circle.degree f * (2 * Real.pi) := by
  obtain ⟨F, hF⟩ := Circle.exists_lift f
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := b) (G := fun s : I => F (2 * Real.pi * s))
    b.continuous (by fun_prop) fun s => by rw [hF, h]
  have hd := Circle.lift_add_two_pi F.continuous hF 0
  rw [zero_add] at hd
  rw [hm, hm]
  simp [hd]

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (N : Tube K)

/-- The boundary torus of the tube in its coordinates. -/
private def torusHomeomorph : Circle × Circle ≃ₜ N.boundaryTorus 0 :=
  ((N.isClosedEmbedding_solidTorusMap 0).isEmbedding.comp isEmbedding_rim).toHomeomorph.trans
    (.setCongr (by
      rw [← N.solidTorusMap_image_sphere, range_comp]
      congr 1
      ext ⟨w, v⟩
      exact ⟨fun ⟨y, h⟩ => h ▸ y.1.norm_coe,
        fun h => ⟨(⟨(w : ℂ), mem_sphere_zero_iff_norm.2 h⟩, v), rfl⟩⟩))

/-- The winding numbers of a closed path on the boundary torus are the degrees of its
coordinates. -/
private theorem hasWinding_iff {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {γ : Path x x}
    {g : C(Circle, Circle × Circle)}
    (hg : ∀ s : I, torusHomeomorph N (g (Circle.exp (2 * Real.pi * s))) = γ s) (p q : ℤ) :
    N.HasWinding γ p q ↔ Circle.degree (ContinuousMap.fst.comp g) = p ∧
      Circle.degree (ContinuousMap.snd.comp g) = q := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hN (a b : ℝ) : N 0 (a, Complex.exp (b * Complex.I)) =
      N.solidTorusMap 0 (rim (Circle.exp b, Circle.exp a)) :=
    (N.solidTorusMap_exp 0 (circleToDisc (Circle.exp b)) a).symm
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    have h' (s : I) : g (Circle.exp (2 * Real.pi * s)) = (Circle.exp (b s), Circle.exp (a s)) :=
      isEmbedding_rim.injective (N.injective_solidTorusMap 0 ((hg s).trans ((h s).trans (hN _ _))))
    have h₁ := sub_eq_degree_mul (f := ContinuousMap.fst.comp g) fun s => congrArg Prod.fst (h' s)
    have h₂ := sub_eq_degree_mul (f := ContinuousMap.snd.comp g) fun s => congrArg Prod.snd (h' s)
    exact ⟨by exact_mod_cast mul_right_cancel₀ hpi (h₁.symm.trans hb),
      by exact_mod_cast mul_right_cancel₀ hpi (h₂.symm.trans ha)⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨B, hB⟩ := Circle.exists_lift (ContinuousMap.fst.comp g)
    obtain ⟨A, hA⟩ := Circle.exists_lift (ContinuousMap.snd.comp g)
    let a : C(I, ℝ) := ⟨fun s => A (2 * Real.pi * s), by fun_prop⟩
    let b : C(I, ℝ) := ⟨fun s => B (2 * Real.pi * s), by fun_prop⟩
    refine ⟨a, b, sub_eq_degree_mul fun s => (hA _).symm, sub_eq_degree_mul fun s => (hB _).symm,
      fun s => (hg s).symm.trans ((congrArg (fun y => N.solidTorusMap 0 (rim y)) ?_).trans
        (hN _ _).symm)⟩
    exact Prod.ext (hB _).symm (hA _).symm

/-- **Winding numbers are homotopy invariants.** Closed paths that are freely homotopic on the
boundary torus of the tube have equal winding numbers. -/
theorem hasWinding_congr {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {γ : Path x x}
    {δ : Path y y} (H : C(I × Circle, N.boundaryTorus 0))
    (h₀ : ∀ s : I, H (0, Circle.exp (2 * Real.pi * s)) = γ s)
    (h₁ : ∀ s : I, H (1, Circle.exp (2 * Real.pi * s)) = δ s) (p q : ℤ) :
    N.HasWinding γ p q ↔ N.HasWinding δ p q := by
  let G : C(I × Circle, Circle × Circle) :=
    ⟨fun z => (torusHomeomorph N).symm (H z), by fun_prop⟩
  have hG (u : I) (s : I) : torusHomeomorph N (G (u, Circle.exp (2 * Real.pi * s))) =
      H (u, Circle.exp (2 * Real.pi * s)) := (torusHomeomorph N).apply_symm_apply _
  rw [hasWinding_iff N (g := ⟨fun z => G (0, z), by fun_prop⟩) fun s =>
      (congrArg Subtype.val (hG 0 s)).trans (h₀ s),
    hasWinding_iff N (g := ⟨fun z => G (1, z), by fun_prop⟩) fun s =>
      (congrArg Subtype.val (hG 1 s)).trans (h₁ s)]
  refine and_congr (Eq.congr_left ?_) (Eq.congr_left ?_)
  · exact Circle.degree_eq_of_homotopic ⟨⟨ContinuousMap.fst.comp G, fun _ => rfl, fun _ => rfl⟩⟩
  · exact Circle.degree_eq_of_homotopic ⟨⟨ContinuousMap.snd.comp G, fun _ => rfl, fun _ => rfl⟩⟩

/-- **Simple closed curves that represent the meridian.** A simple closed curve in the exterior of
the tube winds once around the knot and zero times along it exactly if it lies on the boundary torus
`∂N(K)` and bounds a disc in the solid torus `N(K)` but none on `∂N(K)`. -/
theorem isMeridianPath_iff_boundsDisk {x : ↥N.exterior} {γ : Path x x}
    (hγ : InjOn γ {s | (s : ℝ) < 1}) :
    N.IsMeridianPath (γ.map continuous_subtype_val) ↔
      (∀ s, (γ s).1 ∈ N.boundaryTorus 0) ∧ BoundsDisk {y : ↥N.closedTube | ∃ s, (γ s).1 = y.1} ∧
        ¬ BoundsDisk {y : ↥(N.boundaryTorus 0) | ∃ s, (γ s).1 = y.1} := by
  have ht : range (N.solidTorusMap 0) = N.closedTube := by
    rw [← N.iUnion_range_solidTorusMap]
    ext y
    rw [mem_iUnion, Fin.exists_fin_one]
  suffices h : (∀ s, (γ s).1 ∈ N.boundaryTorus 0) →
      (N.IsMeridianPath (γ.map continuous_subtype_val) ↔
        BoundsDisk {y : ↥N.closedTube | ∃ s, (γ s).1 = y.1} ∧
          ¬ BoundsDisk {y : ↥(N.boundaryTorus 0) | ∃ s, (γ s).1 = y.1}) by
    refine ⟨fun hm => ?_, fun hm => (h hm.1).2 hm.2⟩
    have hs : ∀ s, (γ s).1 ∈ N.boundaryTorus 0 := fun s => by
      obtain ⟨a, b, -, -, h⟩ | ⟨a, b, -, -, h⟩ := hm <;>
        exact (congrArg (· ∈ N.boundaryTorus 0) (h s)).mpr
          (N.apply_mem_boundaryTorus_iff.2 ⟨rfl, Complex.norm_exp_ofReal_mul_I _⟩)
    exact ⟨hs, (h hs).1 hm⟩
  intro hs
  let e := torusHomeomorph N
  let d := (N.isClosedEmbedding_solidTorusMap 0).isEmbedding.toHomeomorph.trans (.setCongr ht)
  -- the curve in the coordinates of the torus
  obtain ⟨g, hg⟩ := Published3.exists_circlePath_eq
    (γ := ⟨fun s => e.symm ⟨(γ s).1, hs s⟩, by fun_prop⟩) (by simp)
  have hg' (s : I) : e (g (Circle.exp (2 * Real.pi * s))) = ⟨(γ s).1, hs s⟩ := by
    rw [← Published3.circlePath_apply, hg]
    exact e.apply_symm_apply _
  have hinj : Function.Injective g := fun z w h => by
    obtain ⟨s, hs1, rfl⟩ := Published3.exists_exp_eq z
    obtain ⟨t, ht1, rfl⟩ := Published3.exists_exp_eq w
    have h1 : (γ s).1 = (γ t).1 :=
      Subtype.mk.inj ((hg' s).symm.trans ((congrArg e h).trans (hg' t)))
    rw [hγ hs1 ht1 (Subtype.ext h1)]
  have hw := hasWinding_iff N (γ := γ.map continuous_subtype_val) (g := g)
    fun s => congrArg Subtype.val (hg' s)
  have he : e '' range g = {y : ↥(N.boundaryTorus 0) | ∃ s, (γ s).1 = y.1} := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      obtain ⟨s, -, rfl⟩ := Published3.exists_exp_eq z
      exact ⟨s, (congrArg Subtype.val (hg' s)).symm⟩
    · exact fun ⟨s, h⟩ => ⟨_, ⟨_, rfl⟩, (hg' s).trans (Subtype.ext h)⟩
  have hd : d '' range (rim ∘ g) = {y : ↥N.closedTube | ∃ s, (γ s).1 = y.1} := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      obtain ⟨s, -, rfl⟩ := Published3.exists_exp_eq z
      exact ⟨s, (congrArg Subtype.val (hg' s)).symm⟩
    · exact fun ⟨s, h⟩ => ⟨_, ⟨_, rfl⟩, Subtype.ext ((congrArg Subtype.val (hg' s)).trans h)⟩
  rw [← he, ← hd, boundsDisk_image_homeomorph, boundsDisk_image_homeomorph,
    boundsDisk_rim_iff hinj, IsMeridianPath, hw, hw, ← or_and_right]

/-- **The meridian bounds a disc in the tube.**  A cusp loop of a triangulated knot exterior is a
meridian loop exactly if it is that of a simple closed curve on the boundary torus `∂N(K)` that
bounds a disc in the solid torus `N(K)` and none on `∂N(K)`. -/
theorem isMeridianLoop_iff_boundsDisk (T : TuraevViro.GluedTetrahedra ↥N.exterior)
    (L : T.CuspLoop) :
    N.IsMeridianLoop T L ↔ ∃ (x : ↥N.exterior) (γ : Path x x), L.IsSimpleRealization γ ∧
      (∀ s, (γ s).1 ∈ N.boundaryTorus 0) ∧ BoundsDisk {y : ↥N.closedTube | ∃ s, (γ s).1 = y.1} ∧
        ¬ BoundsDisk {y : ↥(N.boundaryTorus 0) | ∃ s, (γ s).1 = y.1} :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun hγ =>
    N.isMeridianPath_iff_boundsDisk hγ.1

end Knot.Tube
