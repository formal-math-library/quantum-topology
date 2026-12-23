/-
The exteriors of knots that are made of the pieces of a tree, and surgery on these knots.
-/
import Canon.Lemmas.Knot.GreatCircleLinking
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.TubeAmbientSphere
import Canon.Lemmas.Manifold3.DehnSurgeryTube
import Canon.Lemmas.FurtherProofs.GraphManifold.Uniqueness
import Canon.Lemmas.Surgery.UnknotSolidTorus

/-!
# Knots whose exterior is a graph manifold

The boundary torus of the exterior of a tube of a knot has coordinates in `S¹ × S¹`, the directions
along the knot and around it.

## Main definitions

* `GraphManifold.exteriorTorus`: the boundary torus of the exterior of a tube.
* `GraphManifold.Code.IsKnotExterior`: the exterior of a knot of the 3-sphere is made of the pieces
  of a tree.

## Main results

* `GraphManifold.Code.IsKnotExterior.realises_exterior`: the tube does not matter.
* `GraphManifold.Code.IsKnotExterior.congr`: the exteriors of isotopic knots.
* `GraphManifold.isKnotExterior_solid`: the exterior of the unknot is a solid torus.
* `GraphManifold.Code.IsKnotExterior.realises`: surgery on the knot glues a solid torus to the tree.
-/

open Topology Manifold3 Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.GraphManifold

/-! ### The boundary torus -/

section Torus

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {K : Knot.Link (𝓡 3) M 1}
  {K' : Knot.Link (𝓡 3) M' 1}

/-- The point of the boundary torus of the exterior of a tube with the given directions along the
knot and around it. -/
def exteriorTorus (T : Knot.Tube K) (x : Circle × Circle) : T.exterior :=
  ⟨T 0 (Complex.arg x.1, x.2), T.apply_mem_exterior_iff.2 x.2.norm_coe.ge⟩

/-- A homeomorphism that carries a tube to another one, as parametrized, carries over how the
exterior is made of the pieces of a tree. -/
theorem Code.Realises.exterior_congr {c : Code} {D : Matrix (Fin 2) (Fin 2) ℤ} {T : Knot.Tube K}
    {T' : Knot.Tube K'} (h : c.Realises T.exterior (exteriorTorus T ∘ Torus.monomialMap D))
    (e : M ≃ₜ M') (he : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → e (T 0 (t, w)) = T' 0 (t, w)) :
    c.Realises T'.exterior (exteriorTorus T' ∘ Torus.monomialMap D) := by
  have h1 (x : M) : x ∈ T.exterior ↔ e x ∈ T'.exterior := by
    refine not_congr ?_
    simp only [Knot.Tube.openTube, mem_iUnion]
    refine exists_congr fun i => ?_
    rw [Subsingleton.elim i 0]
    constructor
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      exact ⟨(t, w), ⟨mem_univ _, hw⟩, (he t w (mem_ball_zero_iff.1 hw).le).symm⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, hx⟩
      exact ⟨(t, w), ⟨mem_univ _, hw⟩,
        e.injective ((he t w (mem_ball_zero_iff.1 hw).le).trans hx)⟩
  have h2 := h.congr (e.subtype h1)
  have h3 : e.subtype h1 ∘ exteriorTorus T ∘ Torus.monomialMap D =
      exteriorTorus T' ∘ Torus.monomialMap D :=
    funext fun x => Subtype.ext (he _ _ (Circle.norm_coe _).le)
  rwa [h3] at h2

end Torus

/-! ### Knots of the 3-sphere -/

variable {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {c : Code}
  {D : Matrix (Fin 2) (Fin 2) ℤ}

/-- The exterior of the knot `K` of the 3-sphere is made of the pieces of the tree `c`, and the
matrix `D` carries the coordinates of its boundary torus to the directions along the knot, in a
zero-framed tube, and around it. -/
def Code.IsKnotExterior (c : Code) (D : Matrix (Fin 2) (Fin 2) ℤ)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  D.det = 1 ∧ ∃ T : Knot.Tube K, T.IsZeroFramed ∧
    T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      c.Realises T.exterior (exteriorTorus T ∘ Torus.monomialMap D)

/-- Zero-framed tubes of a knot have the same framing. -/
theorem sphereLinkingNumber_eq_zero {T : Knot.Tube K} (hT : T.IsZeroFramed) (i : Fin 1) :
    (T.corePair i).sphereLinkingNumber 0 1 = 0 :=
  (T.abelianization_parallel_eq_one_iff i (T.parallelLoop i) fun _ => rfl).1 (hT i)

/-- The exteriors of all zero-framed tubes of the knot that preserve orientation are made of the
pieces of the tree. -/
theorem Code.IsKnotExterior.realises_exterior (h : c.IsKnotExterior D K) {T : Knot.Tube K}
    (hT : T.IsZeroFramed) (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    c.Realises T.exterior (exteriorTorus T ∘ Torus.monomialMap D) := by
  obtain ⟨-, T₀, h0, h0', h⟩ := h
  obtain ⟨Ξ, -, hΞ⟩ := T₀.exists_diffeomorph_of_sphereLinkingNumber_eq T h0' hT' fun i => by
    rw [sphereLinkingNumber_eq_zero h0, sphereLinkingNumber_eq_zero hT]
  exact h.exterior_congr Ξ.toHomeomorph (hΞ 0)

/-- The exteriors of isotopic knots are made of the same pieces. -/
theorem Code.IsKnotExterior.congr (h : c.IsKnotExterior D K) (hK : K.IsotopicB K') :
    c.IsKnotExterior D K' := by
  obtain ⟨hD, T, hT, hT', h⟩ := h
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hK.exists_diffeomorph_family_sphere
  have h1 : K.mapDiffeo (ψ 1) = K' := Knot.Link.ext hψ1
  subst h1
  exact ⟨hD, T.mapDiffeo (ψ 1), (T.isZeroFramed_mapDiffeo_iff (ψ 1)).2 hT,
    hT'.mapDiffeo ((Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ hψ0 1),
    h.exterior_congr (ψ 1).toHomeomorph fun t w _ => rfl⟩

/-- **The exterior of the unknot is a solid torus**, whose meridian runs along the unknot. -/
theorem isKnotExterior_solid (hK : K.IsotopicB Knot.unknot.toSphere) :
    Code.solid.IsKnotExterior 1 K := by
  have h : Code.solid.IsKnotExterior 1 Knot.SphereTube.greatCircle := by
    refine ⟨Matrix.det_one, Knot.SphereTube.tube 0,
      (Knot.SphereTube.isZeroFramed_iff_sphereLinkingNumber_eq_zero _).2
        (Knot.SphereTube.sphereLinkingNumber_corePair_tube 0),
      Knot.SphereTube.preservesOrientation_tube 0, Surgery.Unknot.exteriorHomeo, fun z w => ?_⟩
    refine Subtype.ext ?_
    rw [Surgery.Unknot.coe_exteriorHomeo_circle, Torus.monomialMap_one]
    refine (Surgery.Unknot.tubeMap_zero_eq _ _).trans ?_
    rw [Circle.exp_arg]
    rfl
  exact (Knot.SphereTube.greatCircle_eq_unknot_toSphere ▸ h).congr hK.symm

/-! ### Surgery -/

/-- Two closed pieces that cover a space and meet at most in a seam are glued along this seam. -/
theorem IsGluedAlong.of_subset {A B N Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Y] {f : A → Y} {g : B → Y} {a : N → A} {b : N → B} (hf : IsClosedEmbedding f)
    (hg : IsClosedEmbedding g) (hcov : range f ∪ range g = univ) (hab : ∀ y, f (a y) = g (b y))
    (h : ∀ x z, f x = g z → x ∈ range a) : IsGluedAlong f g a b where
  left := hf
  right := hg
  cover := hcov
  eq_iff x z := by
    constructor
    · intro hxz
      obtain ⟨y, rfl⟩ := h x z hxz
      exact ⟨y, rfl, hg.injective (hxz.symm.trans (hab y))⟩
    · rintro ⟨y, rfl, rfl⟩
      exact hab y

/-- The coordinates of a solid torus can be chosen so that they are given ones on the boundary
torus, if these are right on the meridian. -/
theorem exists_solidTorus_coordinates {Y : Type*} [TopologicalSpace Y]
    {g : closedBall (0 : ℂ) 1 × Circle → Y} (hg : IsClosedEmbedding g) {f : Circle × Circle → Y}
    (hf : IsEmbedding f) (hr : range f = g '' {x | ‖(x.1 : ℂ)‖ = 1})
    (hm : ∀ u, f (u, 1) = g (solidTorusMeridian u)) :
    ∃ g' : closedBall (0 : ℂ) 1 × Circle → Y, IsClosedEmbedding g' ∧ range g' = range g ∧
      ∀ x, g' (torusToSolidTorus x) = f x := by
  obtain ⟨a, ha⟩ := exists_homeomorph_of_range_eq_image hf
    (hg.isEmbedding.comp isEmbedding_torusToSolidTorus) (T := univ) (by
      rw [hr, image_univ, range_comp, range_torusToSolidTorus])
  obtain ⟨Ψ, hΨ, -⟩ := SolidTorusExtension.exists_homeomorph_extension
    (a.trans (Homeomorph.Set.univ _)) fun u => by
      refine isEmbedding_torusToSolidTorus.injective (hg.injective ((ha (u, 1)).trans ?_))
      exact hm u
  refine ⟨g ∘ Ψ, hg.comp Ψ.isClosedEmbedding, Ψ.surjective.range_comp g, fun x => ?_⟩
  rw [← ha x]
  exact congrArg g (hΨ x.1 x.2)

/-- The boundary torus of a tube is the torus of its coordinates. -/
theorem range_exteriorTorus {T : Knot.Tube K} :
    range (exteriorTorus T) = Subtype.val ⁻¹' T.boundaryTorus 0 := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, y.2.norm_coe⟩
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, hx⟩
    exact ⟨(Circle.exp t, ⟨w, hw⟩), Subtype.ext ((T.apply_arg_exp 0 t w).trans hx)⟩

/-- The coordinates of the boundary torus, changed by a matrix, on the first circle. -/
theorem exteriorTorus_monomialMap_one (T : Knot.Tube K) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (u : Circle) : (exteriorTorus T (Torus.monomialMap A (u, 1)) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = tubeCurve T 0 (A 1 0) (A 0 0) u := by
  have h1 : u ^ A 0 0 = Circle.exp (A 0 0 * Complex.arg u) := by
    conv_lhs => rw [← Circle.exp_arg u]
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
  rw [Torus.monomialMap_apply, one_zpow, one_zpow, mul_one, mul_one, h1]
  exact T.apply_arg_exp 0 _ _

/-- **Surgery on a knot whose exterior is made of the pieces of a tree** glues a solid torus to the
tree, so that the meridian runs `b` times along the knot and `a` times around it. -/
theorem Code.IsKnotExterior.realises (h : c.IsKnotExterior D K) {T : Knot.Tube K}
    (hT : T.IsZeroFramed) (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3)) {a b : ℤ}
    {W : Type*} [TopologicalSpace W] (hW : IsDehnSurgery T (fun _ => a) (fun _ => b) W)
    {B : Gluing} (hB : D.mulVec (B.1.col 0) = ![b, a]) :
    (⟨c, B, .solid⟩ : ClosedCode).Realises W := by
  obtain ⟨c', hc', -, -, j, g, hj, hg, -, hcov, hint, hbd, hmer⟩ := hW
  have hc := h.realises_exterior hT hT'
  set φ := exteriorTorus T ∘ Torus.monomialMap D
  have hφ : range (φ ∘ B.homeo) = Subtype.val ⁻¹' T.boundaryTorus 0 := by
    have hD : IsUnit D.det := by rw [h.1]; exact isUnit_one
    rw [B.homeo.surjective.range_comp, ← range_exteriorTorus]
    exact (Torus.monomialHomeo (D.nonsingInvUnit hD)).surjective.range_comp _
  obtain ⟨g', hg', hr, hgf⟩ := exists_solidTorus_coordinates (hg 0)
    (f := j ∘ φ ∘ B.homeo) ((hj.comp hc.compact.2.2).comp B.homeo.isClosedEmbedding).isEmbedding
    ((range_comp _ _).trans ((congrArg (image j) hφ).trans (hbd 0).symm)) fun u => by
      rw [hmer]
      refine congrArg j (Subtype.ext ?_)
      have h1 := exteriorTorus_monomialMap_one T (D * B.1) u
      have h2 : (D * B.1) 0 0 = b := congrFun hB 0
      have h3 : (D * B.1) 1 0 = a := congrFun hB 1
      rw [Torus.monomialMap_mul, h2, h3] at h1
      exact h1.trans (hc' 0 u).symm
  refine IsGluedAlong.realises_closedCode hc (t := .solid) (g := torusToSolidTorus)
    ⟨Homeomorph.refl _, fun z w => rfl⟩ (i := j) (j := g') (.of_subset hj hg' ?_
      (fun y => (hgf y).symm) fun x z hxz => ?_)
  · rw [hr, ← hcov]
    exact congrArg (range j ∪ ·) (iSup_unique (f := fun i => range (g i))).symm
  · have h1 : j x ∈ range j ∩ range (g 0) := ⟨mem_range_self x, hr ▸ ⟨z, hxz.symm⟩⟩
    rw [hint 0] at h1
    obtain ⟨y, hy, hyx⟩ := h1
    rw [hφ]
    exact hj.injective hyx ▸ hy

end FurtherProofs.GraphManifold
