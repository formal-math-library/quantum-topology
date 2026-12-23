/-
Equivariant classes on the stable maps with a curve attached at a fixed point.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Examples.AttachedAssembly
import Canon.Lemmas.GromovWitten.VirtualClass.FixedForm
import Canon.Lemmas.FurtherNotions.FixedLocus.Point

/-!
# Curves attached at the fixed points

A stable map of degree one to the sphere is fixed by the torus if its contracted curves are attached
at `0` and at `∞`.  An equivariant class of the space of stable maps has a value at the maps with
one curve, at `0` or at `∞`: a polynomial over the cohomology of the moduli space of the curve.  In
genus one these are all fixed maps.

## Main definitions

* `GromovWitten.FixedMaps.tailValue`: the value of a class.

## Main results

* `GromovWitten.FixedMaps.graphPullback_lineGraph`: in genus one this is the value for a graph.
* `GromovWitten.FixedMaps.graphIntegral_lineGraph`: the integral over the maps with a graph.
-/

open AlgebraicTopology FurtherTheory GromovWitten.TorusKnotBrane Polynomial
open StableMappingClass.Moduli StableMappingClass.Recon
open StableNodalCurve (Moduli)

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

variable {g : ℕ}

/-- The maps with a curve attached to the sphere at `0` or at `∞`. -/
def tailMap (g : ℕ) (s : Bool) : C(SmallModuli g 1, StableMap.SmallModuli g 0 1) where
  toFun x := StableMap.toSmallModuli g 0 1
    (StableMap.attach ((toSmallModuli g 1).symm x, endPoint s))
  continuous_toFun := by fun_prop

/-- They are fixed. -/
theorem smul_tailMap (s : Bool) (t : Unit → ℂˣ) (x : SmallModuli g 1) :
    t • tailMap g s x = tailMap g s x := by
  refine (StableMap.toSmallModuli_smul t _).symm.trans (congrArg (StableMap.toSmallModuli g 0 1) ?_)
  refine (StableMap.attach_gl_smul (dilation (t ())) _ _).symm.trans ?_
  rw [dilation_smul_endPoint]

/-- The values of equivariant classes on the maps with a curve attached at `0` or at `∞`. -/
def tailValue (s : Bool) : MapCohomology g 1 →ₐ[ℂ] (ComplexCohomology (Moduli g 1))[X] :=
  (mapAlgHom (StableMappingClass.cohomologyRingTransport ℂ (toSmallModuli g 1 : C(_, _)))).comp
    (fixedPullback (tailMap g s) (smul_tailMap s))

/-- The curve that is attached, for the two graphs of genus one and degree one. -/
def attachedCurve : ∀ p : Fin 2, C(VertexModuli (lineGraph (g := 1) p), Moduli 1 1)
  | 0 => ⟨fun x => x (.inr 0), continuous_apply _⟩
  | 1 => ⟨fun x => x (.inl 0), continuous_apply _⟩

/-- **The maps with one of the two graphs** are those with a curve attached at `0` or at `∞`. -/
theorem glueMap_lineGraph (p : Fin 2) (x : VertexModuli (lineGraph (g := 1) p)) :
    (glueMap (fun v _ => exists_slotVertex_eq_of_pos one_pos (lineGraph p) v) x :
      StableMap.Moduli 1 0 1) = StableMap.attach (attachedCurve p x, endPoint (p = 0)) := by
  obtain ⟨C, rfl⟩ : ∃ C : ∀ v, StableNodalCurve ((lineGraph (g := 1) p).genus v)
      (numPoints (lineGraph p) ![] v), (fun v => Moduli.mk (C v)) = x :=
    ⟨fun v => (x v).out, funext fun v => Quot.out_eq _⟩
  obtain ⟨f, i, j, hA⟩ := exists_isAssembly (N := numPoints (lineGraph (g := 1) p) ![])
    (fun _ hv => (if_neg hv).symm)
    (fun v _ => exists_slotVertex_eq_of_pos one_pos (lineGraph (g := 1) p) v) C
  refine (glueMap_mk _ hA).trans (Eq.symm ?_)
  match p with
  | 0 =>
    exact StableMap.attach_eq (hA.isAttached (v := .inr 0) (by decide) (by decide)
      (E := C (.inr 0)) (φ := biholRefl _) (isNodalIso_refl _).1 fun x =>
        congrArg (C (.inr 0)).mark (Subsingleton.elim (α := Fin 1) x 0))
  | 1 =>
    exact StableMap.attach_eq (hA.isAttached (v := .inl 0) (by decide) (by decide)
      (E := C (.inl 0)) (φ := biholRefl _) (isNodalIso_refl _).1 fun x =>
        congrArg (C (.inl 0)).mark (Subsingleton.elim (α := Fin 1) x 0))

/-- The value of an equivariant class on the maps with one of the two graphs. -/
theorem graphPullback_lineGraph (p : Fin 2) (x : MapCohomology 1 1) :
    graphPullback one_pos (lineGraph p) x =
      (tailValue (p = 0) x).map (ComplexCohomology.pullback (attachedCurve p)).toRingHom := by
  let q : C(∀ v, SmallModuli ((lineGraph (g := 1) p).genus v) (numPoints (lineGraph p) ![] v),
      SmallModuli 1 1) :=
    ⟨fun x => toSmallModuli 1 1 (attachedCurve p fun v => (toSmallModuli _ _).symm (x v)),
      by fun_prop⟩
  have hq : graphMap one_pos (lineGraph p) = (tailMap 1 (p = 0)).comp q :=
    ContinuousMap.ext fun x => congrArg (StableMap.toSmallModuli 1 0 1)
      ((glueMap_lineGraph p _).trans (congrArg (fun y => StableMap.attach (y, endPoint (p = 0)))
        ((toSmallModuli 1 1).symm_apply_apply _).symm))
  have h (x) : fixedPullback (graphMap one_pos (lineGraph p)) (smul_graphMap one_pos _) x =
      (fixedPullback (tailMap 1 (p = 0)) (smul_tailMap _) x).map
        (ComplexCohomology.pullback q).toRingHom := by
    rw [← fixedPullback_comp]
    simp only [hq]
  rw [graphPullback, tailValue, AlgHom.comp_apply, AlgHom.comp_apply, h]
  ext1 n
  simp only [coe_mapAlgHom, coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ComplexCohomology.pullback, ← StableMappingClass.cohomologyRingTransport_eq_map,
    StableMappingClass.cohomologyRingTransport_cohomologyRingTransport]
  congr 2
  exact ContinuousMap.ext fun x => congrArg (fun y => toSmallModuli 1 1 (attachedCurve p y))
    (funext fun v => (toSmallModuli _ _).symm_apply_apply (x v))

/-- The integral of a class of the curve at one vertex, the other vertex being a point. -/
theorem graphIntegral_pullback_apply {g n : Fin 1 ⊕ Fin 1 → ℕ} {v w : Fin 1 ⊕ Fin 1} (hvw : v ≠ w)
    (hgw : g w = 0) (hnw : n w = 3) (x : ComplexCohomology (Moduli (g v) (n v))) :
    graphIntegral g n (ComplexCohomology.pullback ⟨fun y => y v, continuous_apply v⟩ x) =
      DeligneMumford.integral (g v) (n v) x := by
  have hw : DeligneMumford.integral (g w) (n w) 1 = 1 := by
    have h {p q : ℕ} (hp : p = 0) (hq : q = 3) : DeligneMumford.integral p q 1 = 1 := by
      subst hp
      simpa using FurtherNotions.FixedLocus.integral_algebraMap hq 1
    exact h hgw hnw
  have key (i : Fin 2) (y : ComplexCohomology (Moduli (g (finSumFinEquiv.symm i))
      (n (finSumFinEquiv.symm i)))) :
      graphIntegral g n (ComplexCohomology.pullback ⟨fun y => y (finSumFinEquiv.symm i),
        continuous_apply _⟩ y) = DeligneMumford.productIntegral
          (fun i : Fin 2 => g (finSumFinEquiv.symm i)) (fun i => n (finSumFinEquiv.symm i))
          (ComplexCohomology.pullback ⟨fun y => y i, continuous_apply i⟩ y) := by
    rw [graphIntegral, CurveGraph.integral, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      ComplexCohomology.pullback, ComplexCohomology.pullback, singularCohomologyRingMap_map,
      ComplexCohomology.pullback]
    refine congrArg (fun f => DeligneMumford.productIntegral (fun i : Fin 2 =>
      g (finSumFinEquiv.symm i)) (fun i => n (finSumFinEquiv.symm i))
        (singularCohomologyRingMap ℂ f y)) (ContinuousMap.ext fun z => ?_)
    exact Equiv.piCongrLeft_apply_apply (fun v => Moduli (g v) (n v)) finSumFinEquiv.symm z i
  have h := (DeligneMumford.existsUnique_productIntegral (fun i => g (finSumFinEquiv.symm i))
      (fun i : Fin 2 => n (finSumFinEquiv.symm i))).choose_spec.1
  rcases v with v | v <;> rcases w with w | w <;> obtain rfl := Subsingleton.elim v 0 <;>
    obtain rfl := Subsingleton.elim w 0
  · exact absurd rfl hvw
  · refine (key 0 x).trans ?_
    have h' := h (Fin.cons x (Fin.cons 1 finZeroElim))
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one, Fin.prod_univ_two] at h'
    refine Eq.trans (congrArg (DeligneMumford.productIntegral _ _) ?_)
      (h'.trans ((congrArg (_ * ·) hw).trans (mul_one _)))
    exact (mul_one _).symm.trans (congrArg (_ * ·) (map_one _).symm)
  · refine (key 1 x).trans ?_
    have h' := h (Fin.cons 1 (Fin.cons x finZeroElim))
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one, Fin.prod_univ_two] at h'
    refine Eq.trans (congrArg (DeligneMumford.productIntegral _ _) ?_)
      (h'.trans ((congrArg (· * _) hw).trans (one_mul _)))
    exact (one_mul _).symm.trans (congrArg (· * _) (map_one _).symm)
  · exact absurd rfl hvw

/-- The integral over the maps with one of the two graphs. -/
theorem graphIntegral_lineGraph (p : Fin 2) (x : ComplexCohomology (Moduli 1 1)) :
    graphIntegral (fun v => (lineGraph (g := 1) p).genus v) (numPoints (lineGraph p) ![])
      (ComplexCohomology.pullback (attachedCurve p) x) = DeligneMumford.integral 1 1 x := by
  match p with
  | 0 =>
    exact graphIntegral_pullback_apply (g := fun v => (lineGraph (g := 1) 0).genus v)
      (n := numPoints (lineGraph (g := 1) 0) ![]) (v := .inr 0) (w := .inl 0) Sum.inr_ne_inl rfl
        rfl x
  | 1 =>
    exact graphIntegral_pullback_apply (g := fun v => (lineGraph (g := 1) 1).genus v)
      (n := numPoints (lineGraph (g := 1) 1) ![]) (v := .inl 0) (w := .inr 0) Sum.inl_ne_inr rfl
        rfl x

end GromovWitten.FixedMaps
