/-
The classes of a solid torus off an annulus that contains its core.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.AxisTurn
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.MapDouble
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Potential

/-!
# The classes of the tube of a curve in a surface

The tube of a curve in a surface, without the surface, is a product of a circle, a line and a plane
without its origin.  Every class of degree two of a system without holonomy is swept out by a
multiple of the circle on a full turn about the origin.

## Main results

* `HandleCalculus.Gompf.exists_eq_prism_circleEdge`: the classes of degree two.
-/

open Canon Canon.EdgeTwist Set Function Topology Finsupp HandleCalculus.Wall
open Published2.Links.LocalCoefficients (mem_twistedWithin_univ)

noncomputable section

namespace HandleCalculus.Gompf

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R] {k : ℕ}

private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

private abbrev P2 : Type := {v : R2 // v ≠ 0}

/-- The image of a boundary. -/
private theorem push_boundary (f : C(X, Y)) (c : TwistedChains X R (k + 1)) :
    pushTwisted R f k ((EdgeTwist.trivial X R).boundary k c) =
      (EdgeTwist.trivial Y R).boundary k (pushTwisted R f (k + 1) c) :=
  (EdgeTwist.trivial Y R).boundary_pushTwisted f c

/-- The image of a cycle. -/
private theorem push_mem (f : C(X, Y)) {c : TwistedChains X R k} (hc : c ∈ trivialCycles X R k) :
    pushTwisted R f k c ∈ trivialCycles Y R k := by
  obtain _ | k := k
  · exact mem_twistedWithin_univ _ _
  · exact ⟨mem_twistedWithin_univ _ _, (Submodule.mem_bot R).2
      ((push_boundary f c).symm.trans (by rw [(Submodule.mem_bot R).1 hc.2, map_zero]))⟩

/-- A cycle that is moved along a homotopy equivalence and back. -/
private theorem exists_eq_push_add_boundary {f : C(X, Y)} {g : C(Y, X)}
    (h : (g.comp f).Homotopic (ContinuousMap.id X)) {c : TwistedChains X R k}
    (hc : c ∈ trivialCycles X R k) : ∃ w,
      c = pushTwisted R g k (pushTwisted R f k c) + (EdgeTwist.trivial X R).boundary k w := by
  obtain ⟨F⟩ := h
  have h1 := boundary_prism_trivial F.toContinuousMap hc
  rw [show F.toContinuousMap.curry 0 = g.comp f from ContinuousMap.ext F.apply_zero,
    show F.toContinuousMap.curry 1 = ContinuousMap.id X from ContinuousMap.ext F.apply_one,
    pushTwisted_id, pushTwisted_comp] at h1
  exact ⟨_, by rw [h1, add_sub_cancel]⟩

/-- On a closed way a boundary sweeps out a boundary. -/
private theorem prism_boundary_trivial {K : C(unitInterval × X, Y)} (hK : K.curry 1 = K.curry 0)
    (u : TwistedChains X R (k + 1)) :
    (EdgeTwist.trivial Y R).prism K k ((EdgeTwist.trivial X R).boundary k u) =
      (EdgeTwist.trivial Y R).boundary (k + 1) (-(EdgeTwist.trivial Y R).prism K (k + 1) u) := by
  have h := boundary_prism K (EdgeTwist.trivial Y R) u
  rw [pushEnd_eq_smul K _ (u := 1) fun _ => rfl, Units.val_one, one_smul, hK, sub_self] at h
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_right h

/-- The chain that a point sweeps out is its track, up to a boundary. -/
private theorem prism_single_zero (θ : EdgeTwist Y R) (K : C(unitInterval × X, Y))
    (σ : SingularSimplex X 0) : ∃ w, θ.prism K 0 (single σ 1) =
      single (trackSimplex K (σ (simplexVertex 0))) 1 + θ.boundary 1 w := by
  have h0 : ∀ p : Fin 1 → ClosedSimplex 1, θ.realize (homotopyPrism K σ) 1
      (affineCone (simplexVertex 0) 0 (single p 1)) =
        single ((homotopyPrism K σ).comp (affineSimplex ![simplexVertex 0, p 0])) 1 := fun p => by
    rw [affineCone, linearCombination_single, one_smul, realize_single, one_smul, Fin.cons_zero,
      height_zero, Units.val_one, one_smul]
    congr 3
    funext i
    fin_cases i <;> rfl
  refine ⟨-single (ContinuousMap.const _ (homotopyPrism K σ (simplexVertex 0))) 1, ?_⟩
  rw [map_neg, boundary_const, if_neg (by decide), prism, linearCombination_single, one_smul,
    affinePrism, idAffine, linearCombination_single, one_smul]
  have h1 : ∀ (w : Fin 1 → ClosedSimplex 1) i, affineSimplex w (simplexVertex i) = w i := fun w i =>
    affineSimplex_vertex w i
  refine (congrArg (fun p => θ.realize (homotopyPrism K σ) 1 (affineCone p 0 _)) (h1 _ 0)).trans ?_
  rw [map_sub, map_sub]
  refine (congrArg₂ (· - ·) (h0 _) (h0 _)).trans ((sub_eq_add_neg _ _).trans ?_)
  rw [Function.comp_apply, Function.comp_apply, h1, h1]
  refine congrArg₂ (fun a b => single a 1 + -single b 1) (homotopyPrism_comp_track K σ 0)
    (ContinuousMap.ext fun t => congrArg (homotopyPrism K σ)
      (Eq.trans ?_ (affineSimplex_const (simplexVertex 0) t)))
  congr 2
  funext i
  fin_cases i <;> rfl

section Axis

variable {S : Type} [TopologicalSpace S]

/-- The full turn is closed. -/
private theorem axisTurn_curry : (axisTurn S).curry 1 = (axisTurn S).curry 0 := by
  ext s
  · rfl
  · simp [axisTurn]

/-- Cycles off the origin of the plane turn about it, if the product with the plane has no
classes. -/
private theorem exists_eq_prism_axisTurn_add_boundary
    (hS : ∀ c ∈ trivialCycles (S × R2) R (k + 1), ∃ w,
      (EdgeTwist.trivial (S × R2) R).boundary (k + 1) w = c)
    {c : TwistedChains (S × P2) R (k + 1)} (hc : c ∈ trivialCycles (S × P2) R (k + 1)) :
    ∃ z ∈ trivialCycles S R k, ∃ w, c = (EdgeTwist.trivial (S × P2) R).prism (axisTurn S) k z +
      (EdgeTwist.trivial (S × P2) R).boundary (k + 1) w := by
  obtain ⟨w₀, hw₀⟩ := hS _ (push_mem
    ((ContinuousMap.id S).prodMap ⟨Subtype.val, continuous_subtype_val⟩ : C(S × P2, S × R2)) hc)
  obtain ⟨z, hz, h⟩ := exists_prism_axisTurn_eq (S := S) (R := R) (k := k)
    (x := relClass _ _ _ (k + 1) ⟨c, hc⟩) (relClass_eq_zero.2 ⟨w₀, mem_twistedWithin_univ _ _,
      (Submodule.mem_bot R).2 (sub_eq_zero.2 hw₀.symm)⟩)
  obtain ⟨w, -, hw⟩ := relClass_eq_zero.1 (sub_eq_zero.2 h.symm)
  exact ⟨z, hz, w, (sub_eq_iff_eq_add'.1 (sub_eq_zero.1 ((Submodule.mem_bot R).1 hw)))⟩

end Axis

/-- Cycles of positive degree of a contractible space bound. -/
private theorem exists_boundary_eq_of_contractible [ContractibleSpace X]
    {c : TwistedChains X R (k + 1)} (hc : c ∈ trivialCycles X R (k + 1)) :
    ∃ w, (EdgeTwist.trivial X R).boundary (k + 1) w = c := by
  obtain ⟨w, hw⟩ := (EdgeTwist.trivial X R).exists_boundary_eq_of_nullhomotopic
    ((contractible_iff_id_nullhomotopic X).1 inferInstance) (c := c) ((Submodule.mem_bot R).1 hc.2)
  exact ⟨w, hw.trans (pushTwisted_id ..)⟩

/-- The circle in the plane. -/
private def toPlane : C(Circle, Unit × P2) where
  toFun s := ((), ⟨Complex.orthonormalBasisOneI.repr s, by simp⟩)
  continuous_toFun := by fun_prop

/-- The direction of a vector of the plane. -/
private def ofPlane : C(Unit × P2, Circle) where
  toFun p := ⟨‖p.2.1‖⁻¹ • Complex.orthonormalBasisOneI.repr.symm p.2.1,
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, LinearIsometryEquiv.norm_map,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 p.2.2)])⟩
  continuous_toFun := Continuous.subtype_mk (((continuous_norm.comp
    (continuous_subtype_val.comp continuous_snd)).inv₀ fun p => norm_ne_zero_iff.2 p.2.2).smul
      (by fun_prop)) _

/-- The circle is a retract. -/
private theorem ofPlane_comp_toPlane : ofPlane.comp toPlane = ContinuousMap.id Circle :=
  ContinuousMap.ext fun s => Circle.ext (by
    show ‖Complex.orthonormalBasisOneI.repr s‖⁻¹ • Complex.orthonormalBasisOneI.repr.symm
      (Complex.orthonormalBasisOneI.repr s) = s
    rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.norm_map, Circle.norm_coe,
      inv_one, one_smul])

/-- The track of the full turn is the edge round the circle. -/
private theorem trackSimplex_axisTurn (u : Unit) :
    trackSimplex (axisTurn Unit) u = toPlane.comp circleEdge := by
  refine ContinuousMap.ext fun t => Prod.ext rfl (Subtype.ext ?_)
  have h : WithLp.ofLp (toPlane (circleEdge t)).2.1 = _ :=
    Complex.orthonormalBasisOneI_repr_apply (circleEdge t)
  ext i
  rw [ContinuousMap.comp_apply, h]
  fin_cases i
  exacts [(Complex.exp_ofReal_mul_I_re _).symm, (Complex.exp_ofReal_mul_I_im _).symm]

section Circle

variable {p : C(X, Circle)} {i : C(Circle, X)} (h : (i.comp p).Homotopic (ContinuousMap.id X))
include h

/-- The plane off the origin in place of the circle. -/
private theorem homotopic_ofPlane :
    ((i.comp ofPlane).comp (toPlane.comp p)).Homotopic (ContinuousMap.id X) := by
  rwa [ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc ofPlane, ofPlane_comp_toPlane,
    ContinuousMap.id_comp]

/-- A space that is homotopy equivalent to the circle has no classes of degree two or more. -/
private theorem exists_boundary_eq_of_circle {c : TwistedChains X R (k + 2)}
    (hc : c ∈ trivialCycles X R (k + 2)) :
    ∃ w, (EdgeTwist.trivial X R).boundary (k + 2) w = c := by
  obtain ⟨w, hw⟩ := exists_eq_push_add_boundary (homotopic_ofPlane h) hc
  obtain ⟨z, hz, v, hv⟩ := exists_eq_prism_axisTurn_add_boundary
    (fun c hc => exists_boundary_eq_of_contractible hc) (push_mem (toPlane.comp p) hc)
  obtain ⟨u, rfl⟩ := exists_boundary_eq_of_contractible hz
  rw [prism_boundary_trivial axisTurn_curry, ← map_add] at hv
  rw [hv, push_boundary, ← map_add] at hw
  exact ⟨_, hw.symm⟩

/-- The classes of degree one of a space that is homotopy equivalent to the circle. -/
private theorem exists_eq_circleEdge {c : TwistedChains X R 1} (hc : c ∈ trivialCycles X R 1) :
    ∃ (r : R) (w : _), c = r • single (i.comp circleEdge) 1 +
      (EdgeTwist.trivial X R).boundary 1 w := by
  obtain ⟨w, hw⟩ := exists_eq_push_add_boundary (homotopic_ofPlane h) hc
  obtain ⟨z, hz, v, hv⟩ := exists_eq_prism_axisTurn_add_boundary
    (fun c hc => exists_boundary_eq_of_contractible hc) (push_mem (toPlane.comp p) hc)
  let o : SingularSimplex Unit 0 := ContinuousMap.const _ ()
  obtain ⟨u, hu⟩ := prism_single_zero (EdgeTwist.trivial _ R) (axisTurn Unit) o
  have hz : z = z o • single o 1 := by
    ext a
    rw [show a = o from ContinuousMap.ext fun _ => rfl]
    simp
  have ht : (i.comp ofPlane).comp (trackSimplex (axisTurn Unit) (o (simplexVertex 0))) =
      i.comp circleEdge := by
    rw [trackSimplex_axisTurn, ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc ofPlane,
      ofPlane_comp_toPlane, ContinuousMap.id_comp]
  rw [hz, map_smul, hu, smul_add, add_assoc, ← map_smul, ← map_add] at hv
  rw [hv, map_add, map_smul, pushTwisted_single, ht, push_boundary, add_assoc, ← map_add] at hw
  exact ⟨_, _, hw⟩

end Circle

/-- The tube of a circle in a surface, off the surface. -/
private abbrev OffSurface : Type := {p : CircleModel // turnPart p.1 ≠ 0}

/-- The tube in coordinates of the surface and of its normal plane. -/
private def ofProduct : C((ℝ × Circle) × P2, OffSurface) where
  toFun q := ⟨(!₂[q.2.1 0, q.2.1 1, q.1.1], q.1.2), fun h => q.2.2 (by
    ext i
    fin_cases i
    exacts [congrArg Complex.re h, congrArg Complex.im h])⟩
  continuous_toFun := by fun_prop

/-- The coordinates of the surface and of its normal plane. -/
private def toProduct : C(OffSurface, (ℝ × Circle) × P2) where
  toFun p := ((p.1.1 2, p.1.2), ⟨!₂[p.1.1 0, p.1.1 1], fun h => p.2 (Complex.ext
    (congrFun (congrArg WithLp.ofLp h) 0) (congrFun (congrArg WithLp.ofLp h) 1))⟩)
  continuous_toFun := by fun_prop

/-- The coordinates determine the point. -/
private theorem ofProduct_comp_toProduct :
    ofProduct.comp toProduct = ContinuousMap.id OffSurface := by
  refine ContinuousMap.ext fun p => Subtype.ext (Prod.ext ?_ rfl)
  ext i
  fin_cases i <;> rfl

/-- The surface in the tube has the homotopy type of the circle. -/
private theorem homotopic_surface : ((⟨fun s => (0, s), by fun_prop⟩ : C(Circle, ℝ × Circle)).comp
    ⟨Prod.snd, continuous_snd⟩).Homotopic (ContinuousMap.id (ℝ × Circle)) :=
  ⟨{ toFun := fun q => ((q.1 : ℝ) * q.2.1, q.2.2)
     continuous_toFun := by fun_prop
     map_zero_left := fun q => by simp
     map_one_left := fun q => by simp }⟩

/-- The tube has the homotopy type of the circle. -/
private theorem homotopic_tube :
    ((⟨fun s => ((0, s), 0), by fun_prop⟩ : C(Circle, (ℝ × Circle) × R2)).comp
      ⟨fun q => q.1.2, by fun_prop⟩).Homotopic (ContinuousMap.id ((ℝ × Circle) × R2)) :=
  ⟨{ toFun := fun q => (((q.1 : ℝ) * q.2.1.1, q.2.1.2), (q.1 : ℝ) • q.2.2)
     continuous_toFun := by fun_prop
     map_zero_left := fun q => by simp
     map_one_left := fun q => by simp }⟩

/-- The cycles of degree two with constant coefficients. -/
private theorem exists_eq_prism_trivial {K : C(unitInterval × Circle, OffSurface)}
    (hK : ∀ q, (K q : CircleModel) = (turnVector (Circle.exp (2 * Real.pi * q.1)), q.2))
    {c : TwistedChains OffSurface R 2} (hc : c ∈ trivialCycles OffSurface R 2) :
    ∃ (r : R) (w : _), c = (EdgeTwist.trivial OffSurface R).prism K 1 (r • single circleEdge 1) +
      (EdgeTwist.trivial OffSurface R).boundary 2 w := by
  obtain ⟨z, hz, w, h⟩ := exists_eq_prism_axisTurn_add_boundary (k := 1)
    (fun c hc => exists_boundary_eq_of_circle homotopic_tube hc) (push_mem toProduct hc)
  obtain ⟨r, u, rfl⟩ := exists_eq_circleEdge homotopic_surface hz
  have h1 : ofProduct.comp ((axisTurn (ℝ × Circle)).comp ((ContinuousMap.id _).prodMap
      ⟨fun s => (0, s), by fun_prop⟩)) = K := ContinuousMap.ext fun q => Subtype.ext (by
    rw [hK]
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i
    exacts [(Complex.exp_ofReal_mul_I_re _).symm, (Complex.exp_ofReal_mul_I_im _).symm, rfl])
  rw [map_add, prism_boundary_trivial axisTurn_curry, add_assoc, ← map_add, ← pushTwisted_single,
    ← map_smul, prism_pushTwisted] at h
  have h2 := congrArg (pushTwisted R ofProduct 2) h
  rw [← pushTwisted_comp, ofProduct_comp_toProduct, pushTwisted_id, map_add, push_boundary] at h2
  refine ⟨r, _, h2.trans (congrArg (· + _) ?_)⟩
  rw [← h1]
  exact pushTwisted_prism (EdgeTwist.trivial OffSurface R) ofProduct _ _

/-- **The classes of degree two of the tube of a circle in a surface, off the surface**, are swept
out by multiples of the circle on a full turn about the surface, for coefficients without
holonomy. -/
theorem exists_eq_prism_circleEdge (θ : EdgeTwist {p : CircleModel // turnPart p.1 ≠ 0} R)
    {K : C(unitInterval × Circle, {p : CircleModel // turnPart p.1 ≠ 0})}
    (hK : ∀ q, (K q : CircleModel) = (turnVector (Circle.exp (2 * Real.pi * q.1)), q.2))
    (h₁ : θ.val (trackSimplex K 1) = 1) (h₂ : θ.val ((K.curry 0).comp circleEdge) = 1)
    (x : θ.Homology univ 2) : ∃ (r : R) (hx : _),
      x = relClass _ _ _ 2 ⟨θ.prism K 1 (r • single circleEdge 1), hx⟩ := by
  obtain ⟨w, rfl⟩ := exists_eq_gauge_turnPart θ hK h₁ h₂
  obtain ⟨⟨c, hc⟩, rfl⟩ := relClass_surjective x
  let F : SystemMap ((EdgeTwist.trivial OffSurface R).gauge w) (EdgeTwist.trivial OffSurface R)
      (RingHom.id R) := (EdgeTwist.trivial OffSurface R).gaugeMap (ContinuousMap.id _) w
  let G : SystemMap (EdgeTwist.trivial OffSurface R) ((EdgeTwist.trivial OffSurface R).gauge w)
      (RingHom.id R) :=
    { map := ContinuousMap.id _
      unit := fun p => (w p)⁻¹
      unit_mul := fun e => by
        show Units.map _ 1 * (w _)⁻¹ = (w (e _))⁻¹ * (w (e _) * 1 * (w (e _))⁻¹)
        rw [map_one, one_mul, mul_one, inv_mul_cancel_left] }
  have h0 : ∀ c, G.chainMap 2 (F.chainMap 2 c) = c := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single σ a =>
      rw [F.chainMap_single, G.chainMap_single]
      exact congrArg (single σ) (Units.mul_inv_cancel_right a (w (σ (simplexVertex 0))))
  obtain ⟨r, v, h⟩ := exists_eq_prism_trivial hK (c := F.chainMap 2 c)
    ⟨mem_twistedWithin_univ _ _, (Submodule.mem_bot R).2 (by
      rw [← F.boundary_chainMap, (Submodule.mem_bot R).1 hc.2, map_zero])⟩
  have h1 := h0 c
  rw [h, map_add, smul_single, smul_eq_mul, mul_one, G.chainMap_prism, G.boundary_chainMap] at h1
  have h2 : c - ((EdgeTwist.trivial OffSurface R).gauge w).prism K 1
      ((r * (G.unit (K (0, circleEdge (simplexVertex 0))) : R)) • single circleEdge 1) =
        ((EdgeTwist.trivial OffSurface R).gauge w).boundary 2 (G.chainMap 3 v) := by
    rw [smul_single_one]
    exact sub_eq_iff_eq_add'.2 h1.symm
  refine ⟨_, ⟨mem_twistedWithin_univ _ _, (Submodule.mem_bot R).2 ?_⟩, relClass_eq_relClass h2 _ _⟩
  rw [← sub_sub_cancel c (prism _ _ _ _), h2, map_sub, boundary_boundary, sub_zero]
  exact (Submodule.mem_bot R).1 hc.2

end HandleCalculus.Gompf
