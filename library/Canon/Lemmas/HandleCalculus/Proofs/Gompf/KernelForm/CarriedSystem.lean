/-
A twist carried over the surgery along a curve of a surface.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Extension
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Turn
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.CoreHomotopy

/-!
# A twist carried over a surgery

Let a map `f` of a closed four-manifold be given, with a twist over an open set `W` of the target,
and a circle tube which lies over a tube of a surface, the complement of `W` there.  The surgered
manifold has a map which is homotopic to `f` off the circle, and the twist of the part over `W`
extends to the surgered manifold.  In the part over `W` the parallel of the curve bounds a disc, and
the tube of the disc can be turned about the surface.

## Main definitions

* `HandleCalculus.Gompf.IsCurveTube`: circle tubes over a tube of a surface.
* `HandleCalculus.Gompf.CarriedSystem`: the map of the surgered manifold and the twist.

## Main results

* `Canon.EdgeTwist.val_trackSimplex_eq`: closed tracks have the same unit.
* `HandleCalculus.Gompf.exists_carriedSystem`: existence.
-/

open Set Function Topology Metric Canon Canon.EdgeTwist
open HandleCalculus.Wall
open FurtherTheorems.StableTheory (AgreeOff)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Canon.EdgeTwist

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R]

/-- **Closed tracks** of the points of a path-connected space have the same unit. -/
theorem val_trackSimplex_eq [PathConnectedSpace X] (θ : EdgeTwist Y R) {K : C(I × X, Y)}
    (hK : ∀ x, K (0, x) = K (1, x)) (x x' : X) :
    θ.val (trackSimplex K x) = θ.val (trackSimplex K x') := by
  obtain ⟨p⟩ := PathConnectedSpace.joined x x'
  let e : SingularSimplex X 1 :=
    p.toContinuousMap.comp ⟨_, stdSimplexHomeomorphUnitInterval.continuous⟩
  have h := θ.val_mul_track K e
  rw [show K.curry 1 = K.curry 0 from ContinuousMap.ext fun x => (hK x).symm, mul_comm] at h
  have h0 : e (simplexVertex 0) = x := by
    refine (congrArg p ?_).trans p.source
    exact stdSimplexHomeomorphUnitInterval_zero
  have h1 : e (simplexVertex 1) = x' := by
    refine (congrArg p ?_).trans p.target
    exact stdSimplexHomeomorphUnitInterval_one
  rw [h0, h1] at h
  exact (mul_right_cancel h).symm

end Canon.EdgeTwist

namespace HandleCalculus.Gompf

/-- The unit vectors of the normal plane of a surface in the normal space of a curve in it. -/
def turnVector (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(z : ℂ).re, (z : ℂ).im, 0]

/-- The part in the normal plane of a surface of a normal vector of a curve in it. -/
def turnPart (a : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨a 0, a 1⟩

/-- The part in the normal plane of a unit vector of it. -/
theorem turnPart_turnVector (z : Circle) : turnPart (turnVector z) = z := rfl

/-- The part in the normal plane of a multiple. -/
theorem turnPart_smul (r : ℝ) (a : EuclideanSpace ℝ (Fin 3)) :
    turnPart (r • a) = r • turnPart a := by
  apply Complex.ext <;> simp [turnPart]

/-- The part in the normal plane depends continuously on the vector. -/
theorem continuous_turnPart : Continuous turnPart := by
  have : turnPart = fun a => (a 0 : ℂ) + a 1 * Complex.I := funext fun a => by
    apply Complex.ext <;> simp [turnPart]
  rw [this]
  fun_prop

/-- The unit vectors depend continuously on the point of the circle. -/
theorem continuous_turnVector : Continuous turnVector := by
  unfold turnVector
  fun_prop

/-- The vectors have norm one. -/
theorem norm_turnVector (z : Circle) : ‖turnVector z‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  simp [turnVector, sq, h]

/-- The equator of the sphere. -/
def equator (z : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨turnVector z, mem_sphere_zero_iff_norm.2 (norm_turnVector z)⟩

/-- The equator is continuous. -/
theorem continuous_equator : Continuous equator :=
  continuous_turnVector.subtype_mk _

/-- The full turn of a product of the circle with another space. -/
def productTurn (X : Type) [TopologicalSpace X] : C(I × (Circle × X), Circle × X) where
  toFun q := (Circle.exp (2 * Real.pi * q.1) * q.2.1, q.2.2)
  continuous_toFun := by
    have := Circle.exp.continuous
    fun_prop

variable {M M' : ClosedFour} {Y P : Type} [TopologicalSpace Y] [NormedAddCommGroup P]
  [NormedSpace ℝ P] {R : Type} [CommRing R]

/-- The circle tube `T` lies over a tube of a surface, given by `φ`, and the normal coordinate of
the surface is a positive multiple of the part in the normal plane. -/
structure IsCurveTube (f : M.carrier → Y) (φ : P × ℂ → Y) (T : CircleModel → M.carrier) :
    Prop where
  isCircleTube : IsCircleTube M T
  exists_eq : ∃ (x : C(CircleModel, P)) (c : C(EuclideanSpace ℝ (Fin 3), ℝ)), (∀ a, 0 < c a) ∧
    ∀ p, f (T p) = φ (x p, c p.1 • turnPart p.1)

omit [TopologicalSpace Y] [NormedSpace ℝ P] in
/-- The points of the tube that do not lie over the surface. -/
theorem IsCurveTube.map_mem_iff {T : CircleModel → M.carrier} {f : M.carrier → Y} {φ : P × ℂ → Y}
    (hT : IsCurveTube f φ T) {W : Set Y} (hφ : ∀ p, φ p ∈ W ↔ p.2 ≠ 0) (p : CircleModel) :
    f (T p) ∈ W ↔ turnPart p.1 ≠ 0 := by
  obtain ⟨x, c, hc, hfT⟩ := hT.exists_eq
  rw [hfT, hφ]
  exact smul_ne_zero_iff_right (hc p.1).ne'

omit [TopologicalSpace Y] [NormedSpace ℝ P] in
/-- The core lies over the surface. -/
theorem IsCurveTube.notMem_core {T : CircleModel → M.carrier} {f : M.carrier → Y} {φ : P × ℂ → Y}
    (hT : IsCurveTube f φ T) {W : Set Y} (hφ : ∀ p, φ p ∈ W ↔ p.2 ≠ 0) {z : M.carrier}
    (hz : f z ∈ W) : z ∉ circleCore T := by
  rintro ⟨p, hp, rfl⟩
  refine (hT.map_mem_iff hφ p).1 hz ?_
  rw [show p.1 = 0 from hp]
  rfl

/-- A map of the surgered manifold that carries a twist: the twist of the part of `M` over `W`
extends to one of the part of the surgered manifold over `W`, which is mapped to the given one. -/
structure CarriedSystem (f : C(M.carrier, Y)) {W : Set Y} (θ : EdgeTwist W R)
    (F : SphereModel → M'.carrier) (h : M.carrier → M'.carrier) where
  /-- The map of the surgered manifold. -/
  map : C(M'.carrier, Y)
  /-- The part of the given manifold over `W` in that of the surgered one. -/
  incl : C(f ⁻¹' W, map ⁻¹' W)
  coe_incl : ∀ z, (incl z : M'.carrier) = h z
  mem_range_incl : ∀ u : map ⁻¹' W, (u : M'.carrier) ∉ sphereCore F → u ∈ range incl
  /-- The tubes of the discs over the equator. -/
  disc : C(Circle × EuclideanSpace ℝ (Fin 2), map ⁻¹' W)
  coe_disc : ∀ q, (disc q : M'.carrier) = F (equator q.1, q.2)
  /-- The extended twist. -/
  twist : EdgeTwist (map ⁻¹' W) R
  comap_incl : twist.comap incl = θ.comap (f.restrictPreimage W)
  isTurn : (twist.comap disc).IsTurn (ContinuousMap.id _) (productTurn _)
  /-- The map of the extended twist to the given one. -/
  system : SystemMap twist θ (RingHom.id R)
  system_map : system.map = map.restrictPreimage W
  exists_boundary_eq : ∀ (k : ℕ) (c : TwistedChains (f ⁻¹' W) R (k + 1)),
    (θ.comap (f.restrictPreimage W)).boundary k c = 0 → ∃ r, θ.boundary (k + 1) r =
      system.chainMap (k + 1) (pushTwisted R incl (k + 1) c) -
        pushTwisted R (f.restrictPreimage W) (k + 1) c

/-- **The twist is carried over the surgery** along the core of a tube over the surface, if its unit
on the small circles about the surface is `-1`. -/
theorem exists_carriedSystem {T : CircleModel → M.carrier} {F : SphereModel → M'.carrier}
    {h : M.carrier → M'.carrier} (e : IsExchange M M' T F h) {f : C(M.carrier, Y)} {φ : C(P × ℂ, Y)}
    (hT : IsCurveTube f φ T) {W : Set Y} (hφ : ∀ p, φ p ∈ W ↔ p.2 ≠ 0) {θ : EdgeTwist W R}
    (hθ : ∀ γ : SingularSimplex W 1,
      (∀ t, (γ t : Y) = φ (0, Circle.exp (2 * Real.pi * t 1))) → θ.val γ = -1) :
    ∃ S : CarriedSystem f θ F h, AgreeOff ⟨M, f⟩ ⟨M', S.map⟩ h (circleCore T) ∧
      ∀ z ∉ range T, S.map (h z) = f z := by
  obtain ⟨x, c, hc, hfT⟩ := hT.exists_eq
  let y : C(EuclideanSpace ℝ (Fin 3), ℂ) :=
    ⟨fun a => c a • turnPart a, c.continuous.smul continuous_turnPart⟩
  have hH := isCoreHomotopy_cell φ x y
  rw [show (fun p => φ (x p, y p.1)) = f ∘ T from funext fun p => (hfT p).symm] at hH
  obtain ⟨K, hKc, hK0, hKT, hKf, g, hgK, hgF⟩ := exists_carriedHomotopy e f hH
  have hyW : ∀ (u : P) a, φ (u, y a) ∈ W ↔ turnPart a ≠ 0 := fun u a =>
    (hφ _).trans (smul_ne_zero_iff_right (hc a).ne')
  have hTW := hT.map_mem_iff hφ
  have hcore : ∀ z, f z ∈ W → z ∉ circleCore T := fun z => hT.notMem_core hφ
  -- the deformation stays over the open set
  have hKW : ∀ t, ∀ z ∉ circleCore T, K (t, z) ∈ W ↔ f z ∈ W := fun t z hz => by
    by_cases hp : z ∈ range T
    · obtain ⟨p, rfl⟩ := hp
      have h2 : 0 < ‖p.1‖ := norm_pos_iff.2 (mt e.circleTube.mem_core_iff.2 hz)
      have h3 : 0 < 1 - (t : ℝ) * (1 - capRadius ‖p.1‖ / ‖p.1‖) := by
        have h4 := div_pos (capRadius_pos ‖p.1‖) h2
        have h5 : (t : ℝ) ≤ 1 := t.2.2
        rcases t.2.1.eq_or_lt with h6 | h6
        · rw [← h6]
          simp
        · nlinarith [mul_pos h6 h4]
      rw [hKT, hTW]
      refine (hyW _ _).trans ?_
      rw [turnPart_smul]
      exact smul_ne_zero_iff_right h3.ne'
    · rw [hKf t z fun h => hp (image_subset_range _ _ h)]
  let Kw : C(I × ↥(f ⁻¹' W), W) := ⟨fun q => ⟨K (q.1, q.2), (hKW q.1 q.2 (hcore _ q.2.2)).2 q.2.2⟩,
    Continuous.subtype_mk (continuous_iff_continuousAt.2 fun q =>
      (hKc (q.1, q.2) (hcore q.2 q.2.2)).comp
        (f := fun q : I × ↥(f ⁻¹' W) => (q.1, (q.2 : M.carrier))) (by fun_prop)) _⟩
  let i : C(f ⁻¹' W, g ⁻¹' W) := ⟨fun z => ⟨h z, show g (h z) ∈ W from
    (hgK z (hcore z z.2)).symm ▸ (hKW 1 z (hcore z z.2)).2 z.2⟩, Continuous.subtype_mk
      (continuous_iff_continuousAt.2 fun z : ↥(f ⁻¹' W) =>
        ContinuousAt.comp (g := h) (f := Subtype.val)
          (e.isLocalDiffeomorphAt z (hcore z z.2)).contMDiffAt.continuousAt
          continuous_subtype_val.continuousAt) _⟩
  have hi : Injective i := fun z z' hz => Subtype.ext
    (e.injOn (hcore z z.2) (hcore z' z'.2) (congrArg Subtype.val hz))
  obtain ⟨η, G, hη, hG, hGK⟩ := exists_extension (θ := θ) (f := f.restrictPreimage W)
    (g := g.restrictPreimage W) hi Kw (ContinuousMap.ext fun z => Subtype.ext (hK0 z))
    (ContinuousMap.ext fun z => Subtype.ext (hgK z (hcore z z.2)).symm)
  have hgW : ∀ q : Circle × EuclideanSpace ℝ (Fin 2), g (F (equator q.1, q.2)) ∈ W := by
    rintro ⟨z, w⟩
    by_cases hw : ‖w‖ ≤ 1 / 2
    · rw [hgF _ _ hw]
      exact (hyW 0 _).2 (Circle.coe_ne_zero z)
    · have hw0 : w ≠ 0 := fun h0 => hw (by rw [h0, norm_zero]; norm_num)
      obtain ⟨a, ha, s, has⟩ := exists_meridian_coords (q := (equator z, w)) hw0
      have h1 : a = ‖a‖ • turnVector z := by
        rw [← show (Schoenflies.sphereRetraction 2 a : EuclideanSpace ℝ (Fin 3)) = turnVector z from
          congrArg (fun q : SphereModel => (q.1 : EuclideanSpace ℝ (Fin 3))) has,
          Schoenflies.coe_sphereRetraction ha, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 ha),
          one_smul]
      have h2 : f (T (a, s)) ∈ W := (hTW _).2 (by
        show turnPart a ≠ 0
        rw [h1, turnPart_smul]
        exact smul_ne_zero (norm_ne_zero_iff.2 ha) (Circle.coe_ne_zero z))
      rw [← has, ← e.map_tube a ha s, hgK _ (hcore _ h2)]
      exact (hKW 1 _ (hcore _ h2)).2 h2
  have hF := e.sphereTube.isOpenEmbedding.continuous
  let b : C(Circle × EuclideanSpace ℝ (Fin 2), g ⁻¹' W) := ⟨fun q => ⟨F (equator q.1, q.2), hgW q⟩,
    (hF.comp ((continuous_equator.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩
  have hb : (η.comap b).IsTurn (ContinuousMap.id _) (productTurn _) := by
    refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
    · simp [productTurn]
    · simp [productTurn, Circle.exp_two_pi]
    · have hK : ∀ q : Circle × EuclideanSpace ℝ (Fin 2),
          productTurn _ (0, q) = productTurn _ (1, q) := fun q => by
        simp [productTurn, Circle.exp_two_pi]
      rw [val_trackSimplex_eq _ hK q (1, 0)]
      let γ : SingularSimplex (g ⁻¹' W) 1 := b.comp (trackSimplex (productTurn _) (1, 0))
      have hγ : γ (simplexVertex 1) = γ (simplexVertex 0) := congrArg b (by
        simp [trackSimplex, productTurn, simplexVertex, Circle.exp_two_pi])
      have h1 : η.val γ = θ.val (G.map.comp γ) := by
        have h := G.unit_mul γ
        rw [hγ, mul_comm] at h
        exact (congrArg (fun u : Rˣ => u) (Units.ext rfl)).trans (mul_left_cancel h)
      let r : I × I → ℝ := fun q =>
        (1 - q.2) * c (turnVector (Circle.exp (2 * Real.pi * q.1))) + q.2
      have hr : ∀ q, 0 < r q := fun q => by
        have h2 := hc (turnVector (Circle.exp (2 * Real.pi * q.1)))
        have h3 : (q.2 : ℝ) ≤ 1 := q.2.2.2
        rcases q.2.2.1.eq_or_lt with h4 | h4
        · simp only [r, ← h4]
          linarith
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h3) h2.le) h4
      let L : C(I × I, W) := ⟨fun q => ⟨φ (0, r q • (Circle.exp (2 * Real.pi * q.1) : ℂ)),
        (hφ _).2 (smul_ne_zero (hr q).ne' (Circle.coe_ne_zero _))⟩, Continuous.subtype_mk (by
          have h2 := Circle.exp.continuous
          have h3 := continuous_turnVector
          fun_prop) _⟩
      have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
        ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
      have hL : θ.val (trackSimplex L 0) = θ.val (trackSimplex L 1) :=
        val_trackSimplex_eq θ (fun s => Subtype.ext (by simp [L, r, Circle.exp_two_pi])) 0 1
      show η.val γ = -1
      rw [h1, show G.map.comp γ = trackSimplex L 0 from ContinuousMap.ext fun t => ?_, hL]
      · exact hθ _ fun t => by simp [trackSimplex, L, r]
      · rw [hG]
        refine Subtype.ext ?_
        show g (F (equator _, 0)) = φ (0, _)
        rw [hgF _ _ (by simp)]
        simp [y, trackSimplex, r, productTurn, equator, turnPart_turnVector]
  have hir : ∀ u : g ⁻¹' W, (u : M'.carrier) ∉ sphereCore F → u ∈ range i := fun ⟨u, hu⟩ hu' => by
    obtain ⟨z, hz, rfl⟩ := e.exists_apply_eq hu'
    exact ⟨⟨z, (hKW 1 z hz).1 (hgK z hz ▸ hu)⟩, rfl⟩
  refine ⟨⟨g, i, fun _ => rfl, hir, b, fun _ => rfl, η, hη, hb, G, hG, fun k c hc => ?_⟩, ⟨K,
    fun q hq => (hKc q hq).continuousWithinAt, fun z _ => hK0 z, fun z hz => (hgK z hz).symm⟩,
    fun z hz => (hgK z fun h => hz (image_subset_range _ _ h)).trans
      (hKf 1 z fun h => hz (image_subset_range _ _ h))⟩
  refine ⟨θ.prism Kw (k + 1) c, ?_⟩
  have h0 : Kw.curry 0 = f.restrictPreimage W := ContinuousMap.ext fun z => Subtype.ext (hK0 z)
  rw [hGK, ← h0]
  exact θ.boundary_prism_of_boundary_eq_zero Kw (by rwa [h0])

end HandleCalculus.Gompf

end
