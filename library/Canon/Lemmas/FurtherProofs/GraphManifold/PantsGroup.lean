/-
The fundamental group of the pair of pants times the circle with its boundary tori.
-/
import Canon.Lemmas.FundamentalGroup.TorusMonomial
import Canon.Lemmas.GoldmanTuraev.Completion.Connected
import Canon.Lemmas.GoldmanTuraev.Geometry.StandardSystem
import Canon.Lemmas.FurtherProofs.GraphManifold.Collar
import Canon.Lemmas.FurtherProofs.GraphManifold.CollaredUnion

/-!
# The fundamental group of the pair of pants times the circle

The pair of pants has a free fundamental group.  Two of its boundary circles, joined to the base
point on the third, are free generators, and the third is the inverse of their product.  Hence the
group of the pair of pants times the circle is `GraphManifold.PantsGroup`, with the maps
`GraphManifold.peripheral` of its boundary tori.

## Main definitions

* `GraphManifold.latticeEquiv`: the fundamental group of the torus.

## Main results

* `GraphManifold.exists_pants_mulEquiv`: the group of the pair of pants.
* `GraphManifold.exists_pantsGroup_mulEquiv`: the group of the pair of pants times the circle.
-/

open Set Topology Manifold3 FundamentalGroup GoldmanTuraev

noncomputable section

namespace FurtherProofs.GraphManifold

/-! ### The pair of pants as a planar surface -/

/-- The plane in real coordinates. -/
private abbrev toPlane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

/-- The centre of the second hole of the pair of pants. -/
private theorem holeCentre_pants : holeCentre 1 0 = 3 / 4 := by
  have h : √(1 / 2 + (1 / (4 * ((1 : ℕ) : ℝ))) ^ 2) = 3 / 4 := by
    rw [show (1 : ℝ) / 2 + (1 / (4 * ((1 : ℕ) : ℝ))) ^ 2 = (3 / 4) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [holeCentre, h]
  simp

/-- The pair of pants as a disc with two holes. -/
private def pantsSurface : PlanarSurface 2 where
  centre := 0
  radius := 2
  holeCentre := ![toPlane (3 / 4), toPlane 0]
  holeRadius _ := 1 / 4
  baseAngle := 0
  radius_pos := two_pos
  holeRadius_pos _ := by norm_num
  subset_ball i := by
    refine Metric.closedBall_subset_ball' ?_
    fin_cases i
    · show 1 / 4 + dist (toPlane (3 / 4)) 0 < 2
      rw [dist_zero_right, LinearIsometryEquiv.norm_map]
      norm_num
    · show 1 / 4 + dist (toPlane 0) 0 < 2
      rw [map_zero, dist_self]
      norm_num
  disjoint i j h := by
    refine Metric.closedBall_disjoint_closedBall ?_
    fin_cases i <;> fin_cases j
    · exact absurd rfl h
    · show (1 / 4 + 1 / 4 : ℝ) < dist (toPlane (3 / 4)) (toPlane 0)
      rw [LinearIsometryEquiv.dist_map, dist_zero_right]
      norm_num
    · show (1 / 4 + 1 / 4 : ℝ) < dist (toPlane 0) (toPlane (3 / 4))
      rw [LinearIsometryEquiv.dist_map, dist_zero_left]
      norm_num
    · exact absurd rfl h

private theorem toPlane_mem_iff (z : ℂ) :
    z ∈ holedAnnulus 1 ↔ toPlane z ∈ pantsSurface.carrier := by
  have h1 : toPlane z ∈ pantsSurface.carrier ↔ ‖toPlane z‖ ≤ 2 ∧
      ∀ i, 1 / 4 ≤ dist (toPlane z) (pantsSurface.holeCentre i) := by
    simp only [PlanarSurface.carrier, mem_sdiff, mem_iUnion, not_exists, Metric.mem_ball, not_lt]
    exact and_congr_left fun _ => mem_closedBall_zero_iff
  have h2 : dist (toPlane z) (pantsSurface.holeCentre 0) = ‖z - 3 / 4‖ :=
    (toPlane.dist_map z (3 / 4)).trans (dist_eq_norm _ _)
  have h3 : dist (toPlane z) (pantsSurface.holeCentre 1) = ‖z‖ :=
    (toPlane.dist_map z 0).trans (dist_zero_right z)
  rw [h1, mem_pants, Fin.forall_fin_two, h2, h3, toPlane.norm_map]
  exact ⟨fun ⟨a, b, c⟩ => ⟨b, c, a⟩, fun ⟨b, c, a⟩ => ⟨a, b, c⟩⟩

/-- The pair of pants is the planar surface. -/
private def toSurface : holedAnnulus 1 ≃ₜ pantsSurface.carrier :=
  toPlane.toHomeomorph.subtype toPlane_mem_iff

/-- The pair of pants is path connected. -/
instance pathConnectedSpace_pants : PathConnectedSpace (holedAnnulus 1) :=
  have := isPathConnected_iff_pathConnectedSpace.1 pantsSurface.isPathConnected_carrier
  toSurface.symm.surjective.pathConnectedSpace toSurface.symm.continuous

/-- Two free generators of the opposite group, exchanged, are free generators. -/
theorem bijective_lift_unop {G : Type*} [Group G] {γ : Fin 2 → Gᵐᵒᵖ}
    (h : Function.Bijective (FreeGroup.lift γ)) :
    Function.Bijective (FreeGroup.lift ![(γ 1).unop, (γ 0).unop]) := by
  let τ : FreeGroup (Fin 2) →* FreeGroup (Fin 2) := FreeGroup.lift ![(.of 1)⁻¹, (.of 0)⁻¹]
  have hτ : Function.Involutive τ := fun w =>
    DFunLike.congr_fun (f := τ.comp τ) (g := MonoidHom.id _) (FreeGroup.ext_hom _ _ fun i => by
      fin_cases i <;> simp [τ]) w
  have he : FreeGroup.lift ![(γ 1).unop, (γ 0).unop] =
      ((MulEquiv.inv' G).symm.toMonoidHom.comp (FreeGroup.lift γ)).comp τ :=
    FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [τ, MulEquiv.inv']
  rw [he]
  exact ((MulEquiv.inv' G).symm.bijective.comp h).comp hτ.bijective

/-- The boundary circles of the pair of pants as continuous maps. -/
def pantsCircle (i : Fin 3) : C(Circle, holedAnnulus 1) :=
  ⟨boundaryCircle 1 i, continuous_pantsCircle i⟩

/-- A based loop represents the closed curves in its free homotopy class. -/
theorem representsLoop_of_classOf {n : ℕ} {P : PlanarSurface n} {g : P.Pi}
    {c : C(Circle, P.carrier)} (h : P.classOf g = Goldman.FreeLoopClass.mk c) :
    RepresentsLoop g.unop c := by
  obtain ⟨L, hL⟩ := Path.Homotopic.Quotient.mk_surjective (toPath g.unop)
  rw [PlanarSurface.classOf, ← hL] at h
  have hh : (Goldman.circleMapOfLoop L).Homotopic c := Quotient.exact h
  have h1 := (representsLoop_fromPath L _ (Goldman.circleMapOfLoop_exp L)).of_homotopic hh
  rw [hL] at h1
  exact h1

/-- A homeomorphism that preserves base points carries the representatives of a closed curve to
those of its image. -/
theorem representsLoop_mapOfEq_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y) {g : FundamentalGroup X x} {c : C(Circle, X)} :
    RepresentsLoop (mapOfEq (e : C(X, Y)) h g) ((e : C(X, Y)).comp c) ↔ RepresentsLoop g c := by
  subst h
  rw [mapOfEq_rfl_apply]
  exact representsLoop_map_homeomorph_iff e

/-- A homeomorphism that preserves base points is bijective on fundamental groups. -/
theorem bijective_mapOfEq_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y) :
    Function.Bijective (mapOfEq (e : C(X, Y)) h) := by
  subst h
  exact (funext fun p => mapOfEq_rfl_apply (e : C(X, Y)) p) ▸ map_homeomorph_bijective e x

/-- **The fundamental group of the pair of pants** is free, and its boundary circles are the words
`boundaryWord`, up to conjugation for the circles `1` and `2`. -/
theorem exists_pants_mulEquiv :
    ∃ e : FreeGroup (Fin 2) ≃* FundamentalGroup (holedAnnulus 1) (pantsCircle 0 1),
      e (boundaryWord 0) = circleClass (pantsCircle 0) ∧
        ∀ i, RepresentsLoop (e (boundaryWord i)) (pantsCircle i) := by
  obtain ⟨γ, hγ, hhole, hprod⟩ := pantsSurface.exists_isStandardSystem
  have hbase : toSurface (pantsCircle 0 1) = pantsSurface.basePoint := by
    refine Subtype.ext ?_
    show toPlane (((2 : ℝ) : ℂ) * ((1 : Circle) : ℂ)) = PlanarSurface.circlePoint 0 2 0
    ext i
    fin_cases i <;> simp [PlanarSurface.circlePoint]
  let E := MulEquiv.ofBijective _ (bijective_mapOfEq_homeomorph toSurface hbase)
  let e := (MulEquiv.ofBijective _ (bijective_lift_unop hγ)).trans E.symm
  have hE0 : E (e (.of 0)) = (γ 1).unop := (E.apply_symm_apply _).trans (by simp)
  have hE1 : E (e (.of 1)) = (γ 0).unop := (E.apply_symm_apply _).trans (by simp)
  have h0 : e (boundaryWord 0) = circleClass (pantsCircle 0) := by
    refine E.injective ?_
    have h2 : E (e (boundaryWord 0)) = pantsSurface.outerLoop.unop⁻¹ := by
      have h3 : boundaryWord 0 = (.of 0 * .of 1)⁻¹ := rfl
      rw [h3, map_inv, map_mul, map_inv, map_mul, hE0, hE1, ← hprod]
      simp
    rw [h2]
    show fromPath (Path.Homotopic.Quotient.mk (Path.symm _)) = mapOfEq _ hbase
      (fromPath (Path.Homotopic.Quotient.mk (circleLoop (pantsCircle 0))))
    rw [mapOfEq_apply]
    refine (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))).trans
      (Path.Homotopic.Quotient.mk_cast _ _ _)
    refine Subtype.ext ?_
    show PlanarSurface.circlePoint 0 2 (0 - 2 * Real.pi * (1 - t)) =
      toPlane (((2 : ℝ) : ℂ) * ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ))
    rw [show 0 - 2 * Real.pi * (1 - (t : ℝ)) = 2 * Real.pi * t - 2 * Real.pi by ring]
    ext i
    fin_cases i <;> simp [PlanarSurface.circlePoint, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    · simpa using (Complex.exp_ofReal_mul_I_re (2 * Real.pi * t)).symm
    · simpa using (Complex.exp_ofReal_mul_I_im (2 * Real.pi * t)).symm
  refine ⟨e, h0, fun i => ?_⟩
  fin_cases i
  · show RepresentsLoop (e (boundaryWord 0)) (pantsCircle 0)
    rw [h0]
    exact representsLoop_circleClass _
  · refine (representsLoop_mapOfEq_iff toSurface hbase).1 ?_
    show RepresentsLoop (E (e (.of 0))) _
    rw [hE0]
    refine representsLoop_of_classOf ((hhole 1).trans (congrArg Goldman.FreeLoopClass.mk
      (ContinuousMap.ext fun u => Subtype.ext ?_)))
    show toPlane 0 + (1 / 4 : ℝ) • !₂[(u : ℂ).re, -(u : ℂ).im] =
      toPlane (((1 / 4 : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ))
    ext i
    fin_cases i <;> simp
  · refine (representsLoop_mapOfEq_iff toSurface hbase).1 ?_
    show RepresentsLoop (E (e (.of 1))) _
    rw [hE1]
    refine representsLoop_of_classOf ((hhole 0).trans (congrArg Goldman.FreeLoopClass.mk
      (ContinuousMap.ext fun u => Subtype.ext ?_)))
    show toPlane (3 / 4) + (1 / 4 : ℝ) • !₂[(u : ℂ).re, -(u : ℂ).im] =
      toPlane (holeCentre 1 0 + ((1 / (4 * (1 : ℕ)) : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ))
    rw [holeCentre_pants]
    ext i
    fin_cases i <;> simp

/-! ### The torus -/

/-- The fundamental group of the torus, by winding numbers. -/
def latticeEquiv : Lattice ≃* FundamentalGroup (Circle × Circle) (1, 1) :=
  MulEquiv.trans
    { toFun := fun v => (.ofAdd (v.toAdd 0), .ofAdd (v.toAdd 1))
      invFun := fun w => .ofAdd ![w.1.toAdd, w.2.toAdd]
      left_inv := fun v => Multiplicative.toAdd.injective (funext fun i => by fin_cases i <;> rfl)
      right_inv := fun w => rfl
      map_mul' := fun v w => rfl }
    (torusEquiv 1 1).symm

/-- The winding numbers of an element of the fundamental group of the torus. -/
theorem torusEquiv_latticeEquiv (v : Lattice) :
    torusEquiv 1 1 (latticeEquiv v) = (.ofAdd (v.toAdd 0), .ofAdd (v.toAdd 1)) :=
  (torusEquiv 1 1).apply_symm_apply _

/-- The homeomorphism of a gluing fixes the base point. -/
theorem Gluing.homeo_one (A : Gluing) : A.homeo (1, 1) = (1, 1) := by
  simp [Gluing.homeo_apply, Torus.monomialMap_apply]

/-- The homeomorphism of a gluing induces its matrix on the fundamental group. -/
theorem Gluing.mapOfEq_homeo (A : Gluing) (v : Lattice) :
    mapOfEq (A.homeo : C(Circle × Circle, Circle × Circle)) A.homeo_one (latticeEquiv v) =
      latticeEquiv (A.hom v) := by
  have key : ∀ (φ : C(Circle × Circle, Circle × Circle)) (y : Circle × Circle) (h : φ (1, 1) = y),
      (∀ a b, φ (a, b) = (a ^ A.1 0 0 * b ^ A.1 0 1, a ^ A.1 1 0 * b ^ A.1 1 1)) →
      torusEquiv y.1 y.2 (mapOfEq φ h (latticeEquiv v)) =
        (.ofAdd ((A.hom v).toAdd 0), .ofAdd ((A.hom v).toAdd 1)) := by
    rintro φ _ rfl hφ
    rw [mapOfEq_rfl_apply]
    have h1 := torusEquiv_map_monomial φ _ _ _ _ hφ 1 1 (latticeEquiv v)
    rw [torusEquiv_latticeEquiv] at h1
    refine h1.trans ?_
    refine Prod.ext (Multiplicative.toAdd.injective ?_) (Multiplicative.toAdd.injective ?_) <;>
      simp [Gluing.hom, Matrix.mulVec, dotProduct]
  refine (torusEquiv 1 1).injective ?_
  rw [torusEquiv_latticeEquiv]
  exact key (A.homeo : C(Circle × Circle, Circle × Circle)) (1, 1) A.homeo_one fun a b =>
    A.homeo_apply (a, b)

/-- The class of the loop that runs once around the circle. -/
def circleGenerator : FundamentalGroup Circle 1 :=
  (Circle.fundamentalGroupEquiv 1).symm (.ofAdd 1)

/-- A closed curve carries the generator to its class. -/
theorem map_circleGenerator {X : Type*} [TopologicalSpace X] (γ : C(Circle, X)) :
    map γ 1 circleGenerator = circleClass γ := by
  have h : circleGenerator = fromPath (.mk (circleLoop (.id Circle))) :=
    (MulEquiv.symm_apply_eq _).2 ((Circle.fundamentalGroupEquiv_apply_eq_iff
      (circleLoop (.id Circle)) ⟨fun t => 2 * Real.pi * t, by fun_prop⟩ (fun t => rfl) 1).2
        (by simp)).symm
  rw [h]
  rfl

/-- The coordinates of an element of the fundamental group of the torus. -/
theorem prodMulEquiv_latticeEquiv (v : Lattice) : prodMulEquiv 1 1 (latticeEquiv v) =
    (circleGenerator ^ v.toAdd 0, circleGenerator ^ v.toAdd 1) := by
  have h : ∀ k : ℤ, (Circle.fundamentalGroupEquiv 1).symm (.ofAdd k) = circleGenerator ^ k :=
    fun k => by
      rw [circleGenerator, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  exact ((prodMulEquiv 1 1).apply_symm_apply _).trans (Prod.ext (h _) (h _))

/-! ### The pair of pants times the circle -/

section Product

variable {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y']

/-- The change of the base point in a product. -/
theorem prodMulEquiv_mulEquivOfPath {x x' : X} {y y' : Y} (p : Path x x') (q : Path y y')
    (c : FundamentalGroup (X × Y) (x, y)) :
    prodMulEquiv x' y' (fundamentalGroupMulEquivOfPath (p.prod q) c) =
      (fundamentalGroupMulEquivOfPath p (prodMulEquiv x y c).1,
        fundamentalGroupMulEquivOfPath q (prodMulEquiv x y c).2) :=
  Prod.ext (map_fundamentalGroupMulEquivOfPath ContinuousMap.fst (p.prod q) c)
    (map_fundamentalGroupMulEquivOfPath ContinuousMap.snd (p.prod q) c)

/-- The map that a product of maps induces. -/
theorem prodMulEquiv_map_prodMap (f : C(X, X')) (g : C(Y, Y')) {x : X} {y : Y}
    (c : FundamentalGroup (X × Y) (x, y)) :
    prodMulEquiv (f x) (g y) (map (f.prodMap g) (x, y) c) =
      (map f x (prodMulEquiv x y c).1, map g y (prodMulEquiv x y c).2) := by
  induction c using Quotient.inductionOn with
  | _ l => rfl

end Product

/-- The boundary tori of the pair of pants times the circle as continuous maps. -/
def pantsTorusMap (i : Fin 3) : C(Circle × Circle, holedAnnulus 1 × Circle) :=
  (pantsCircle i).prodMap (.id Circle)

/-- The coordinates of the image of an element of the fundamental group of a boundary torus. -/
theorem prodMulEquiv_pantsTorusMap (i : Fin 3) (v : Lattice) :
    prodMulEquiv (pantsCircle i 1) 1 (map (pantsTorusMap i) (1, 1) (latticeEquiv v)) =
      (circleClass (pantsCircle i) ^ v.toAdd 0, circleGenerator ^ v.toAdd 1) := by
  refine (prodMulEquiv_map_prodMap _ _ _).trans ?_
  rw [prodMulEquiv_latticeEquiv, map_zpow, map_circleGenerator]
  exact Prod.ext rfl (map_id_apply _ _)

/-- **The fundamental group of the pair of pants times the circle** with its boundary tori. -/
theorem exists_pantsGroup_mulEquiv :
    ∃ e : PantsGroup ≃* FundamentalGroup (holedAnnulus 1 × Circle) (pantsTorusMap 0 (1, 1)),
      (∀ v, e (peripheral 0 v) = map (pantsTorusMap 0) (1, 1) (latticeEquiv v)) ∧
        ∀ i, ∃ γ : Path (pantsTorusMap 0 (1, 1)) (pantsTorusMap i (1, 1)), ∀ v,
          fundamentalGroupMulEquivOfPath γ (e (peripheral i v)) =
            map (pantsTorusMap i) (1, 1) (latticeEquiv v) := by
  obtain ⟨e₀, h0, he⟩ := exists_pants_mulEquiv
  let e : PantsGroup ≃* FundamentalGroup (holedAnnulus 1 × Circle) (pantsCircle 0 1, 1) :=
    (e₀.prodCongr (Circle.fundamentalGroupEquiv 1).symm).trans (prodMulEquiv _ _).symm
  have hgen : ∀ k : ℤ, (Circle.fundamentalGroupEquiv 1).symm (.ofAdd k) = circleGenerator ^ k :=
    fun k => by
      rw [circleGenerator, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  have he' : ∀ i v, prodMulEquiv _ _ (e (peripheral i v)) =
      (e₀ (boundaryWord i) ^ v.toAdd 0, circleGenerator ^ v.toAdd 1) := fun i v =>
    ((prodMulEquiv _ _).apply_symm_apply _).trans (Prod.ext (map_zpow e₀ _ _) (hgen _))
  refine ⟨e, fun v => (prodMulEquiv (pantsCircle 0 1) 1).injective ?_, fun i => ?_⟩
  · refine (he' 0 v).trans (Eq.trans ?_ (prodMulEquiv_pantsTorusMap 0 v).symm)
    rw [h0]
  · obtain ⟨q, hq⟩ := he i
    refine ⟨q.prod (.refl 1), fun v => (prodMulEquiv (pantsCircle i 1) 1).injective
      (Eq.trans ?_ (prodMulEquiv_pantsTorusMap i v).symm)⟩
    refine (prodMulEquiv_mulEquivOfPath q (.refl 1) (e (peripheral i v))).trans ?_
    exact Prod.ext ((congrArg (fun c => fundamentalGroupMulEquivOfPath q c.1) (he' i v)).trans
      ((map_zpow _ _ _).trans (congrArg (· ^ v.toAdd 0) hq)))
      ((fundamentalGroupMulEquivOfPath_refl _).trans (congrArg Prod.snd (he' i v)))

end FurtherProofs.GraphManifold
