/-
The cycles of the curves of a surface, and their halves after a surgery.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.CarriedSystem
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.CircleEdge
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.ClosedForm

/-!
# The cycles of the curves of a surface

Let a closed curve be turned once about a surface, so that its torus bounds minus two times the
curve.  If a multiple of the curve bounds, then two times a chain with this boundary and the torus
form a cycle.  After the surgery along the core of the tube it is twice another one, so that its
intersection numbers are even.

## Main definitions

* `Canon.EdgeTwist.IsDouble`: the cycles.

## Main results

* `Canon.EdgeTwist.IsDouble.exists_half`: they are twice another cycle.
* `HandleCalculus.Gompf.CarriedSystem.exists_isDouble`: the chain can be chosen so that the half is
  in the kernel.
-/

open Set Function Topology Metric Canon Canon.EdgeTwist Finsupp
open HandleCalculus.Wall
open Manifold.CircleSurgery (circleVector contMDiff_circleVector norm_circleVector)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Canon.EdgeTwist

variable {X Y U : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U]
  {R : Type} [CommRing R] {k : ℕ} {θ : EdgeTwist Y R} {η : EdgeTwist X R} {f : C(X, Y)}

/-- The map on homology induced by a continuous map along which a twist is pulled back to the given
one. -/
def pushAlong (h : θ.comap f = η) (k : ℕ) : η.Homology univ k →ₗ[R] θ.Homology univ k :=
  h ▸ pushHomology θ f k

/-- The map on the class of a cycle. -/
theorem pushAlong_relClass (h : θ.comap f = η)
    (z : relCycles η.boundary (twistedWithin R univ) (fun _ => ⊥) k) :
    ∃ hz, pushAlong h k (relClass _ _ _ k z) =
      relClass θ.boundary (twistedWithin R univ) (fun _ => ⊥) k ⟨pushTwisted R f k z, hz⟩ := by
  subst h
  exact ⟨_, rfl⟩

/-- A closed curve, turned once about a surface, gives a cycle if a multiple of it bounds: the
double of a chain with this boundary and the torus of the turn. -/
structure IsDouble (η : EdgeTwist X R) (K : C(I × Circle, X)) (r : R) (y : TwistedChains X R 2)
    (x : η.Homology univ 2) : Prop where
  boundary_eq : η.boundary 1 y = r • pushTwisted R (K.curry 0) 1 (single circleEdge 1)
  exists_relClass_eq : ∃ hx, x = relClass _ _ _ 2
    ⟨(2 : R) • y + η.prism K 1 (r • single circleEdge 1), hx⟩

/-- A multiple of the edge round the circle is a cycle if its image bounds. -/
theorem boundary_smul_circleEdge {g : C(Circle, X)} {r : R} {y : TwistedChains X R 2}
    (h : η.boundary 1 y = r • pushTwisted R g 1 (single circleEdge 1)) :
    (η.comap g).boundary 0 (r • single circleEdge 1) = 0 := by
  have h' := congrArg (η.boundary 0) h
  have hs : (η.comap g).boundary 0 (r • single circleEdge 1) =
      single (ContinuousMap.const _ 1) (r * ((η.comap g).val circleEdge - 1)) := by
    rw [map_smul, boundary_single_ends, circleEdge_vertex, circleEdge_vertex, smul_single,
      ← single_sub, smul_single, smul_eq_mul, smul_eq_mul, mul_one]
  rw [boundary_boundary, ← map_smul, ← boundary_pushTwisted, hs] at h'
  rw [hs, single_eq_zero.1 ((h'.trans (Finsupp.mapDomain_single ..)).symm), single_zero]

variable {L : C(I × U, U)} {K : C(I × Circle, X)} {b : C(U, Y)} {l : C(Circle, U)} {r : R}
  {y : TwistedChains X R 2} {x : η.Homology univ 2} {z : TwistedChains U R 2}

/-- Cycles that differ by a boundary have the same class. -/
theorem relClass_eq_relClass {a b : TwistedChains X R (k + 1)} {w : TwistedChains X R (k + 2)}
    (h : a - b = η.boundary (k + 1) w)
    (ha : a ∈ relCycles η.boundary (twistedWithin R univ) (fun _ => ⊥) (k + 1))
    (hb : b ∈ relCycles η.boundary (twistedWithin R univ) (fun _ => ⊥) (k + 1)) :
    relClass η.boundary (twistedWithin R univ) (fun _ => ⊥) (k + 1) ⟨a, ha⟩ =
      relClass _ _ _ (k + 1) ⟨b, hb⟩ := by
  rw [← sub_eq_zero, ← map_sub, relClass_eq_zero]
  exact ⟨w, twistedWithin_univ (R := R).ge trivial, sub_eq_zero.2 h⟩

/-- **The cycle is twice another one** in a larger space in which the turned curve bounds in a part
that is turned as well. -/
theorem IsDouble.exists_half (hx : IsDouble η K r y x) (h : θ.comap f = η)
    (hL : (θ.comap b).IsTurn (ContinuousMap.id U) L)
    (hK : f.comp K = b.comp (L.comp ((ContinuousMap.id _).prodMap l)))
    (hz : (θ.comap b).boundary 1 z = r • pushTwisted R l 1 (single circleEdge 1)) :
    ∃ hv, pushAlong h 2 x = (2 : R) • relClass θ.boundary (twistedWithin R univ) (fun _ => ⊥) 2
      ⟨pushTwisted R f 2 y - pushTwisted R b 2 z, hv⟩ := by
  subst h
  obtain ⟨hy, hx', rfl⟩ := hx
  have hl : f.comp (K.curry 0) = b.comp l := by
    rw [show f.comp (K.curry 0) = (f.comp K).curry 0 from rfl, hK]
    refine ContinuousMap.ext fun s => ?_
    exact congrArg b (hL.apply_zero (l s))
  rw [← map_smul] at hy hz
  have hv := boundary_half hl hy hz
  refine ⟨⟨twistedWithin_univ (R := R).ge trivial, hv⟩, ?_⟩
  rw [← map_smul]
  exact relClass_eq_relClass (hL.double_sub_half hK hz) _ _

end Canon.EdgeTwist

namespace HandleCalculus.Gompf

variable {M M' : ClosedFour} {R : Type} [CommRing R]

/-- The unit disc of the plane. -/
abbrev UnitDisc : Type := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

instance : ContractibleSpace UnitDisc :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace ⟨0, by simp⟩

/-- The boundary of the unit disc. -/
def rim : C(Circle, UnitDisc) where
  toFun s := ⟨circleVector s, mem_closedBall_zero_iff.2 (norm_circleVector s).le⟩
  continuous_toFun := contMDiff_circleVector.continuous.subtype_mk _

/-- One of the discs over the equator. -/
def circleSlice : C(UnitDisc, Circle × EuclideanSpace ℝ (Fin 2)) where
  toFun w := (1, w)

/-- The boundary of the unit disc is contractible in it. -/
theorem nullhomotopic_rim : rim.Nullhomotopic :=
  ((contractible_iff_id_nullhomotopic _).1 inferInstance).comp_left rim

section Carried

variable {Y P : Type} [TopologicalSpace Y] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {f : C(M.carrier, Y)} {W : Set Y} {θ : EdgeTwist W R} {T : CircleModel → M.carrier}
  {F : SphereModel → M'.carrier} {h : M.carrier → M'.carrier} {K : C(I × Circle, f ⁻¹' W)}

/-- The turned parallel of the core of a tube, after the surgery. -/
theorem CarriedSystem.incl_comp (S : CarriedSystem f θ F h) (e : IsExchange M M' T F h)
    (hK : ∀ q, (K q : M.carrier) = T (turnVector (Circle.exp (2 * Real.pi * q.1)), q.2)) :
    S.incl.comp K =
      S.disc.comp ((productTurn _).comp ((ContinuousMap.id _).prodMap (circleSlice.comp rim))) := by
  refine ContinuousMap.ext fun q => Subtype.ext ?_
  show (S.incl (K q) : M'.carrier) = S.disc (productTurn _ (q.1, circleSlice (rim q.2)))
  have hn := norm_turnVector (Circle.exp (2 * Real.pi * q.1))
  have h0 : turnVector (Circle.exp (2 * Real.pi * q.1)) ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  rw [S.coe_incl, S.coe_disc, hK, e.map_tube _ h0, hn, one_smul]
  refine congrArg (fun a => F (a, circleVector q.2)) (Subtype.ext ?_)
  rw [Schoenflies.coe_sphereRetraction h0, hn, inv_one, one_smul]
  show _ = turnVector (_ * 1)
  rw [mul_one]

/-- The parallel of the core is turned about the surface. -/
theorem CarriedSystem.isTurn_curve (S : CarriedSystem f θ F h) (e : IsExchange M M' T F h)
    (hK : ∀ q, (K q : M.carrier) = T (turnVector (Circle.exp (2 * Real.pi * q.1)), q.2)) :
    (θ.comap (f.restrictPreimage W)).IsTurn (K.curry 0) K :=
  S.comap_incl ▸ S.isTurn.of_comp (S.incl_comp e hK) (fun _ => rfl) fun s => Subtype.ext (by
    rw [hK]
    exact (hK (0, s)).symm ▸ by simp [Circle.exp_two_pi])

/-- The half of a cycle after the surgery: the given chain, closed by a chain in a disc. -/
def IsHalf (S : CarriedSystem f θ F h) {κ : EdgeTwist (S.map ⁻¹' W) R} (r : R)
    (y : TwistedChains (f ⁻¹' W) R 2) (v : κ.Homology univ 2) : Prop :=
  ∃ z, ((κ.comap S.disc).comap circleSlice).boundary 1 z =
      r • pushTwisted R rim 1 (single circleEdge 1) ∧ ∃ hv, v = relClass _ _ _ 2
    ⟨pushTwisted R S.incl 2 y - pushTwisted R S.disc 2 (pushTwisted R circleSlice 2 z), hv⟩

/-- If a multiple of the turned curve bounds, then it bounds in a disc. -/
theorem CarriedSystem.exists_boundary_eq_rim (S : CarriedSystem f θ F h)
    (e : IsExchange M M' T F h)
    (hK : ∀ q, (K q : M.carrier) = T (turnVector (Circle.exp (2 * Real.pi * q.1)), q.2))
    (κ : EdgeTwist (S.map ⁻¹' W) R) {r : R} {y : TwistedChains (f ⁻¹' W) R 2}
    (hy : (κ.comap S.incl).boundary 1 y =
      r • pushTwisted R (K.curry 0) 1 (single circleEdge 1)) :
    ∃ z, ((κ.comap S.disc).comap circleSlice).boundary 1 z =
        r • pushTwisted R rim 1 (single circleEdge 1) ∧
      (κ.comap S.disc).boundary 1 (pushTwisted R circleSlice 2 z) =
        r • pushTwisted R (circleSlice.comp rim) 1 (single circleEdge 1) := by
  have hl : S.incl.comp (K.curry 0) = S.disc.comp (circleSlice.comp rim) := by
    rw [show S.incl.comp (K.curry 0) = (S.incl.comp K).curry 0 from rfl, S.incl_comp e hK]
    exact ContinuousMap.ext fun s => congrArg S.disc (by simp [productTurn])
  have hc := boundary_smul_circleEdge hy
  rw [show (κ.comap S.incl).comap (K.curry 0) = ((κ.comap S.disc).comap circleSlice).comap rim from
    congrArg κ.comap hl] at hc
  obtain ⟨z, hz⟩ := ((κ.comap S.disc).comap circleSlice).exists_boundary_eq_of_nullhomotopic
    nullhomotopic_rim hc
  rw [map_smul] at hz
  exact ⟨z, hz, by rw [← boundary_pushTwisted, hz, map_smul, ← pushTwisted_comp]⟩

/-- **The cycle of a curve is twice another one** after the surgery. -/
theorem CarriedSystem.exists_isHalf (S : CarriedSystem f θ F h) (e : IsExchange M M' T F h)
    (hK : ∀ q, (K q : M.carrier) = T (turnVector (Circle.exp (2 * Real.pi * q.1)), q.2))
    {κ : EdgeTwist (S.map ⁻¹' W) R} {η : EdgeTwist (f ⁻¹' W) R} (hη : κ.comap S.incl = η)
    (hκ : (κ.comap S.disc).IsTurn (ContinuousMap.id _) (productTurn _)) {r : R}
    {y : TwistedChains (f ⁻¹' W) R 2} {x : η.Homology univ 2} (hx : IsDouble η K r y x) :
    ∃ v, IsHalf S r y v ∧ pushAlong hη 2 x = (2 : R) • v := by
  subst hη
  obtain ⟨z, hz, hz'⟩ := S.exists_boundary_eq_rim e hK κ hx.boundary_eq
  obtain ⟨hv, h2⟩ := hx.exists_half rfl hκ (S.incl_comp e hK) hz'
  exact ⟨_, ⟨z, hz, hv, rfl⟩, h2⟩

/-- The map of the surgered manifold on classes of the given one. -/
theorem CarriedSystem.homology_pushAlong (S : CarriedSystem f θ F h)
    (x : (θ.comap (f.restrictPreimage W)).Homology univ 2) :
    S.system.homology 2 (pushAlong S.comap_incl 2 x) =
      pushHomology θ (f.restrictPreimage W) 2 x := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := relClass_surjective x
  obtain ⟨hz, h1⟩ := pushAlong_relClass S.comap_incl ⟨c, hc⟩
  obtain ⟨w, hw⟩ := S.exists_boundary_eq 1 c hc.2
  rw [h1]
  exact relClass_eq_relClass hw.symm _ _

/-- **Cycles of curves in the kernel.**  If a multiple of the turned curve bounds, and the classes
over the open set are those of the target, then the chain can be chosen so that the half of the
cycle is in the kernel. -/
theorem CarriedSystem.exists_isDouble (S : CarriedSystem f θ F h) (e : IsExchange M M' T F h)
    (hK : ∀ q, (K q : M.carrier) = T (turnVector (Circle.exp (2 * Real.pi * q.1)), q.2)) {r : R}
    {y₀ : TwistedChains (f ⁻¹' W) R 2} (hy₀ : (θ.comap (f.restrictPreimage W)).boundary 1 y₀ =
      r • pushTwisted R (K.curry 0) 1 (single circleEdge 1))
    (hf : Surjective (pushHomology θ (f.restrictPreimage W) 2)) :
    ∃ y x v, IsDouble (θ.comap (f.restrictPreimage W)) K r y x ∧
      pushHomology θ (f.restrictPreimage W) 2 x = 0 ∧ IsHalf S r y v ∧
        pushAlong S.comap_incl 2 x = (2 : R) • v ∧ S.system.homology 2 v = 0 := by
  have hturn := S.isTurn_curve e hK
  have hd := hturn.boundary_double (boundary_smul_circleEdge hy₀) (hy₀.trans (map_smul _ _ _).symm)
  obtain ⟨z, hz, hz'⟩ := S.exists_boundary_eq_rim e hK S.twist (by rwa [S.comap_incl])
  obtain ⟨hv₀, -⟩ := IsDouble.exists_half
    ⟨hy₀, ⟨twistedWithin_univ (R := R).ge trivial, hd⟩, rfl⟩ S.comap_incl S.isTurn
    (S.incl_comp e hK) hz'
  obtain ⟨u, hu⟩ := hf (S.system.homology 2 (relClass _ _ _ 2 ⟨_, hv₀⟩))
  obtain ⟨⟨c, hc⟩, rfl⟩ := relClass_surjective u
  obtain ⟨hc', h3⟩ := pushAlong_relClass S.comap_incl ⟨c, hc⟩
  have hc0 : (θ.comap (f.restrictPreimage W)).boundary 1 c = 0 := hc.2
  have hy : (θ.comap (f.restrictPreimage W)).boundary 1 (y₀ - c) =
      r • pushTwisted R (K.curry 0) 1 (single circleEdge 1) := by
    rw [map_sub, hc0, sub_zero, hy₀]
  have hd' := hturn.boundary_double (boundary_smul_circleEdge hy) (hy.trans (map_smul _ _ _).symm)
  have hx : IsDouble (θ.comap (f.restrictPreimage W)) K r (y₀ - c) _ :=
    ⟨hy, ⟨twistedWithin_univ (R := R).ge trivial, hd'⟩, rfl⟩
  obtain ⟨hv, h2⟩ := hx.exists_half S.comap_incl S.isTurn (S.incl_comp e hK) hz'
  have hG : S.system.homology 2 (relClass _ _ _ 2 ⟨_, hv⟩) = 0 := by
    have h4 : relClass _ _ _ 2 ⟨_, hv⟩ = relClass _ _ _ 2 ⟨_, hv₀⟩ -
        pushAlong S.comap_incl 2 (relClass _ _ _ 2 ⟨c, hc⟩) := by
      rw [h3, ← map_sub]
      refine congrArg _ (Subtype.ext ?_)
      show pushTwisted R S.incl 2 (y₀ - c) - _ = pushTwisted R S.incl 2 y₀ - _ - _
      rw [map_sub]
      abel
    rw [h4, map_sub, S.homology_pushAlong, hu, sub_self]
  refine ⟨_, _, _, hx, ?_, ⟨z, hz, hv, rfl⟩, h2, hG⟩
  rw [← S.homology_pushAlong, h2, map_smulₛₗ, hG, smul_zero]

/-- **Intersection numbers after the surgery.** -/
theorem CarriedSystem.twistedForm_pushAlong (S : CarriedSystem f θ F h)
    (e : IsExchange M M' T F h) (hW : IsOpen W) (hc : ∀ z, f z ∈ W → z ∉ circleCore T)
    {κ κ' : EdgeTwist (S.map ⁻¹' W) R} {η η' : EdgeTwist (f ⁻¹' W) R} (hη : κ.comap S.incl = η)
    (hη' : κ'.comap S.incl = η') (hκ : κ' = κ.inv) (hi : η' = η.inv) (x : η.Homology univ 2)
    (x' : η'.Homology univ 2) :
    twistedForm (hW.preimage S.map.continuous) hκ (pushAlong hη 2 x) (pushAlong hη' 2 x') =
      twistedForm (hW.preimage f.continuous) hi x x' := by
  subst hη hη'
  exact twistedForm_push _ _ (fun z z' hz => Subtype.ext (e.injOn (hc z z.2) (hc z' z'.2) (by
    rw [← S.coe_incl, hz, S.coe_incl]))) S.coe_incl
    (fun z hz => e.isLocalDiffeomorphAt z (hc z hz)) (fun z hz => e.preservesAt z (hc z hz)) hκ hi
    x x'

end Carried

end HandleCalculus.Gompf
