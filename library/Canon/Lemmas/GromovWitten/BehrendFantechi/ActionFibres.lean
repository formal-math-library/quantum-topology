/-
The fibres of an orbibundle over the fixed maps, as a bundle of representations of the torus.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.ExactBundles
import Canon.Lemmas.GromovWitten.FixedMaps.RealFixed
import Canon.Lemmas.GromovWitten.Orbibundle.ActionSum
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.GraphEulerClasses
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.SideBundle

/-!
# The fibres of an action over the fixed maps

Over the fixed maps with a graph the scalars act on an orbibundle by linear maps of the fibres.  The
fibres are representations of the torus, and they form a torus bundle.  Its Euler class is that of
the action.

## Main definitions

* `GromovWitten.FixedMaps.NaturalRepresentation.Hom`: homomorphisms of natural representations.
* `GromovWitten.FixedMaps.GraphFibres`: the fibres of an orbibundle with an action.

## Main results

* `GromovWitten.FixedMaps.GraphFibres.fromSmall_eval_euler`: the Euler class.
-/

open AlgebraicTopology Polynomial Set StableMappingClass StableMappingClass.Moduli
open StableMappingClass.Recon GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

section

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

/-- A **homomorphism** of natural representations. -/
structure NaturalRepresentation.Hom (E E' : NaturalRepresentation Γ m) where
  /-- The linear maps. -/
  toFun : ∀ A, E.space A →ₗ[ℂ] E'.space A
  isHom : E.IsHom E' toFun

instance (E E' : NaturalRepresentation Γ m) :
    CoeFun (E.Hom E') fun _ => ∀ A, E.space A →ₗ[ℂ] E'.space A :=
  ⟨NaturalRepresentation.Hom.toFun⟩

/-- The **fibres of a torus bundle** as representations of the torus. -/
def TorusBundle.representation (B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)) :
    NaturalRepresentation Γ m where
  space A := B.fibre A.part
  action A := B.torusAction A.part
  map I := B.map I.part I.isNodalIso
  map_action _ x := funext fun i => map_smul ((B.bundle i).map _ _) _ (x i)
  TendsTo h x x₀ := B.TendsToVector h x x₀

/-- It is the bundle of these representations. -/
theorem TorusBundle.hasFibres_representation
    (B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)) : B.HasFibres B.representation :=
  ⟨fun _ => .refl ℂ _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩

end

namespace TorusBundle

variable {V : Type} {g n : V → ℕ} (B : TorusBundle g n)

/-- The part of a vector in one summand. -/
def summand (i : B.index) : C(B.Total, (B.bundle i).Total) where
  toFun x := CurveBundle.Total.eval (⟨i, rfl⟩ : {j // B.vertex j = B.vertex i})
    (B.parts x (B.vertex i))
  continuous_toFun := (CurveBundle.Total.continuous_eval _).comp
    ((continuous_apply _).comp B.partsHomeomorph.continuous)

@[simp]
theorem summand_mk {C : ∀ v, StableNodalCurve (g v) (n v)} (x : B.fibre C) (i : B.index) :
    B.summand i (.mk x) = .mk (x i) :=
  rfl

/-- The same vectors, on which the torus acts through the multiplication by `s`. -/
def rescale (s : ℂ) : TorusBundle g n where
  __ := B
  weight i := s * B.weight i

end TorusBundle

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {r : ℕ} {w : Fin r → ℕ}
  {E : Orbibundle (graphAtlas Γ) w}

/-- The **fibres of an orbibundle** over the fixed maps with the graph `Γ`, with an action `ρ` of
the scalars: a torus bundle with the same total space.  Where the torus acts with the weight `k`, a
scalar acts by its power `k`. -/
structure GraphFibres (ρ : E.LinearAction) where
  /-- The torus bundle. -/
  bundle : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ ![])
  /-- Its vectors as vectors of the orbibundle. -/
  toTotal : bundle.Total ≃ₜ E.Total
  exists_linear : ∀ C, ∃ L : bundle.fibre C ≃ₗ[ℂ] (Fin r → ℂ), ∀ x : bundle.fibre C,
    toTotal (.mk x) = (E.chartAt (VertexChart.toSmallSides (fun v => Γ.genus v) (numPoints Γ ![])
      fun v => .mk (C v))).toFun (0, L x)
  exists_act : ∃ k : bundle.index → ℤ, (∀ i, bundle.weight i = k i) ∧
    ∀ (u : ℂˣ) {C} (x : bundle.fibre C),
      ρ.act u (toTotal (.mk x)) = toTotal (.mk fun i => ((u ^ k i : ℂˣ) : ℂ) • x i)

/-- The curve at one vertex. -/
def sidePart (Γ : FixedGraph g d 0 a b e) : ∀ v : Fin a ⊕ Fin b,
    C(SideModuli Γ .inl × SideModuli Γ .inr, SmallModuli (Γ.genus v) (numPoints Γ ![] v))
  | .inl i => ⟨fun y => y.1 i, by fun_prop⟩
  | .inr i => ⟨fun y => y.2 i, by fun_prop⟩

@[simp]
theorem sidePart_toSmallSides (v : Fin a ⊕ Fin b)
    (x : ∀ v, StableNodalCurve.Moduli (Γ.genus v) (numPoints Γ ![] v)) :
    sidePart Γ v (VertexChart.toSmallSides _ _ x) = toSmallModuli _ _ (x v) :=
  match v with
  | .inl _ => rfl
  | .inr _ => rfl

/-- Every point of the base is given by curves. -/
theorem exists_curves (y : SideModuli Γ .inl × SideModuli Γ .inr) :
    ∃ C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ ![] v),
      VertexChart.toSmallSides _ _ (fun v => .mk (C v)) = y := by
  obtain ⟨c, rfl⟩ :=
    VertexChart.surjective_toSmallSides (fun v => (Γ.genus v : ℕ)) (numPoints Γ ![]) y
  exact ⟨fun v => (c v).out, congrArg _ (funext fun v => Quot.out_eq (c v))⟩

/-- The Euler class of a curve bundle at one vertex, from the small copies. -/
theorem map_evenEuler_small (v : Fin a ⊕ Fin b) {ι : Type} [Fintype ι]
    (V : CurveBundle (Γ.genus v) (numPoints Γ ![] v) fun _ : ι => 1) :
    ((V.evenEuler (fun _ => one_pos) (two_lt_numPoints Γ ![] v)).map (evenPullback
        ⟨fun x : VertexModuli Γ => x v, continuous_apply v⟩).toRingHom).map
          (evenRing _).val.toRingHom =
      (V.small (fun _ => one_pos) (two_lt_numPoints Γ ![] v)).eulerOfRank.map
        ((fromSmall Γ).comp (ComplexCohomology.pullback (sidePart Γ v))).toRingHom := by
  refine (Polynomial.map_map ..).trans ((Polynomial.map_map (evenRing _).val.toRingHom
    (ComplexCohomology.pullback ⟨fun x : VertexModuli Γ => x v, continuous_apply v⟩).toRingHom
      _).symm.trans ?_)
  rw [CurveBundle.map_evenEuler, eulerPolynomial_eq_eulerOfRank V (fun _ => one_pos)
    (two_lt_numPoints Γ ![] v) (Fintype.equivFin ι).symm]
  refine (Polynomial.map_map ..).trans (congrArg (Polynomial.map · _) (RingHom.ext fun x => ?_))
  exact (transport_pullback _ _ _ _ (ContinuousMap.ext (sidePart_toSmallSides v)) x).symm

namespace GraphFibres

variable {ρ : E.LinearAction} (F : GraphFibres ρ)

/-- A scalar multiplies the part of a vector in a summand by its power. -/
theorem exists_summand_act : ∃ k : F.bundle.index → ℤ, (∀ i, F.bundle.weight i = k i) ∧
    ∀ (u : ℂˣ) (x : E.Total) i, F.bundle.summand i (F.toTotal.symm (ρ.act u x)) =
      ((u ^ k i : ℂˣ) : ℂ) • F.bundle.summand i (F.toTotal.symm x) := by
  obtain ⟨k, hk, h⟩ := F.exists_act
  refine ⟨k, hk, fun u x i => ?_⟩
  obtain ⟨x, rfl⟩ := F.toTotal.surjective x
  obtain ⟨⟨C, x⟩, rfl⟩ := Quotient.exists_rep x
  have h1 : F.toTotal.symm (ρ.act u (F.toTotal (.mk x))) =
    .mk fun i => ((u ^ k i : ℂˣ) : ℂ) • x i := F.toTotal.symm_apply_eq.2 (h u x)
  refine (congrArg (F.bundle.summand i) h1).trans (Eq.trans ?_
    (congrArg (fun x => _ • F.bundle.summand i x) (F.toTotal.symm_apply_apply (.mk x))).symm)
  exact congrArg CurveBundle.Total.mk (CurveBundle.dilate_eq_smul ..).symm

/-- The parts of a vector in the summands are linear coordinates of the fibres. -/
theorem exists_summand_linear : ∃ q : ∀ i, (F.bundle.bundle i).Total ≃ₜ
      ((F.bundle.bundle i).small (fun _ => one_pos) (two_lt_numPoints Γ ![] _)).Total,
    (∀ i t x, ((F.bundle.bundle i).small (fun _ => one_pos) (two_lt_numPoints Γ ![] _)).scale t
      (q i x) = q i (t • x)) ∧
    ∀ b, ∃ L : (Fin r → ℂ) ≃ₗ[ℂ] ∀ i, Fin (Fintype.card (F.bundle.coord i)) → ℂ, ∀ y i,
      q i (F.bundle.summand i (F.toTotal.symm ((E.chartAt b).toFun (0, y)))) =
        (((F.bundle.bundle i).small (fun _ => one_pos) (two_lt_numPoints Γ ![] _)).chartAt
          (sidePart Γ (F.bundle.vertex i) b)).toFun (0, L y i) := by
  choose q hq hqs M hM using fun i => (F.bundle.bundle i).exists_homeomorph_small_chartAt
    (Fintype.equivFin (F.bundle.coord i)).symm (fun _ => one_pos)
      (two_lt_numPoints Γ ![] (F.bundle.vertex i))
  refine ⟨q, hqs, fun b => ?_⟩
  obtain ⟨C, rfl⟩ := exists_curves b
  obtain ⟨L, hL⟩ := F.exists_linear C
  refine ⟨L.symm ≪≫ₗ .piCongrRight fun i => (M i (C (F.bundle.vertex i))).symm, fun y i => ?_⟩
  obtain ⟨x, rfl⟩ := L.surjective y
  rw [← hL, F.toTotal.symm_apply_apply, sidePart_toSmallSides]
  exact (congrArg (fun x => q i (.mk x)) ((congrFun (L.symm_apply_apply x) i).symm.trans
    ((M i (C (F.bundle.vertex i))).apply_symm_apply _).symm)).trans
      (hM i (C (F.bundle.vertex i)) _).symm

/-- **The Euler class of an action** is that of the torus bundle of its fibres. -/
theorem fromSmall_eval_euler (s : ℂ) :
    fromSmall Γ (ρ.euler.eval (algebraMap ℂ _ s)) =
      ((F.bundle.rescale s).eulerClass (two_lt_numPoints Γ ![])).1 := by
  obtain ⟨k, hk, hact⟩ := F.exists_summand_act
  obtain ⟨q, hq, hL⟩ := F.exists_summand_linear
  let e : Fin (Fintype.card F.bundle.index) ≃ F.bundle.index := (Fintype.equivFin _).symm
  let S i := (F.bundle.bundle i).small (fun _ => one_pos) (two_lt_numPoints Γ ![] _)
  let σ i := (S i).scaleAction.pow (k i)
  let f : C(SideModuli Γ .inl × SideModuli Γ .inr, ∀ j, SmallModuli
    (Γ.genus (F.bundle.vertex (e j))) (numPoints Γ ![] (F.bundle.vertex (e j)))) :=
      ⟨fun y j => sidePart Γ (F.bundle.vertex (e j)) y, by fun_prop⟩
  have h1 : ρ.euler = (Orbibundle.LinearAction.pi fun j => σ (e j)).euler.map
      (ComplexCohomology.pullback f).toRingHom := by
    refine (Orbibundle.IsFibrewise.map_euler (φ := ⟨fun x j => q (e j)
      (F.bundle.summand (e j) (F.toTotal.symm x)), by fun_prop⟩)
        (Orbibundle.isFibrewise_of_centre fun b => ?_) fun t x => _root_.funext fun j => ?_).symm
    · refine (hL b).elim fun L hL => ?_
      let L' : (∀ i, Fin (Fintype.card (F.bundle.coord i)) → ℂ) ≃ₗ[ℂ]
        ∀ j, Fin (Fintype.card (F.bundle.coord (e j))) → ℂ := (LinearEquiv.piCongrLeft ℂ _ e).symm
      let L'' : (∀ j, Fin (Fintype.card (F.bundle.coord (e j))) → ℂ) ≃ₗ[ℂ]
        (Fin (∑ j, Fintype.card (F.bundle.coord (e j))) → ℂ) := (piCoord _).symm.toLinearEquiv
      refine ⟨L ≪≫ₗ L' ≪≫ₗ L'', fun y => funext fun j => (hL y (e j)).trans
        (congrArg (fun z => ((S (e j)).chartAt (sidePart Γ (F.bundle.vertex (e j)) b)).toFun (0, z))
          (congrFun ((piCoord _).apply_symm_apply (L' (L y))) j).symm)⟩
    · exact (congrArg (q (e j)) (hact t x (e j))).trans (hq (e j) _ _).symm
  let P i : (evenRing (VertexModuli Γ))[X] := (((F.bundle.bundle i).evenEuler (fun _ => one_pos)
    (two_lt_numPoints Γ ![] _)).map (evenPullback ⟨fun x => x (F.bundle.vertex i),
      continuous_apply _⟩).toRingHom).comp (C (algebraMap ℂ _ (k i)) * X)
  have h2 (i) : (P i).map (evenRing (VertexModuli Γ)).val.toRingHom =
      ((σ i).euler.map (ComplexCohomology.pullback (sidePart Γ (F.bundle.vertex i))).toRingHom).map
        (fromSmall Γ).toRingHom := by
    refine (VertexChart.map_comp_eq_map_stretch ((fromSmall Γ).comp (ComplexCohomology.pullback
      (sidePart Γ (F.bundle.vertex i)))) (map_evenEuler_small _ _) (k i)).trans ?_
    rw [Orbibundle.LinearAction.euler_pow, Orbibundle.euler_scaleAction]
    exact (Polynomial.map_map ..).symm
  have h3 : ρ.euler.map (fromSmall Γ).toRingHom =
      (∏ i, P i).map (evenRing (VertexModuli Γ)).val.toRingHom := by
    rw [h1, Orbibundle.LinearAction.euler_pi, ← e.prod_comp, ← List.prod_ofFn]
    refine (congrArg (Polynomial.map _) (map_list_prod (mapRingHom _) _)).trans
      ((map_list_prod (mapRingHom _) _).trans (Eq.trans ?_ (map_list_prod (mapRingHom _) _).symm))
    rw [List.map_ofFn, List.map_ofFn, List.map_ofFn]
    refine congrArg (fun l => List.prod (List.ofFn l)) (funext fun j => Eq.trans ?_ (h2 (e j)).symm)
    exact congrArg (Polynomial.map _) (map_pullback_map ..)
  refine (eval_map_algHom (fromSmall Γ) _ s).symm.trans ?_
  rw [h3]
  refine (eval_map_algHom (evenRing (VertexModuli Γ)).val _ s).trans (congrArg Subtype.val ?_)
  rw [eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval_comp, eval_mul, eval_C, eval_X, ← map_mul, eval_map_evenPullback,
    CurveBundle.eval_evenEuler, mul_comm, ← hk]
  rfl

end GraphFibres

end GromovWitten.FixedMaps
