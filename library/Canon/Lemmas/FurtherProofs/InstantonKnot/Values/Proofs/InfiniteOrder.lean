/-
Surgery on a knot of infinite order.
-/
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.EndClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.FillingBetti
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleDegree
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.DegreeHomotopy
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.EndPush
import Canon.Lemmas.SingularHomology.TubeCoreLoops
import Canon.Surface.Torus

/-!
# Surgery on a knot of infinite order

If a map to the circle has a degree on a knot that is not zero, then the meridian has finite order
in the homology of the complement.  So surgery on the knot, along any framing, lowers the first
Betti number by one.

## Main results

* `InstantonKnot.hom_torus_mul_hom_torus`: homomorphisms of the first homology of a manifold with
  one torus end are proportional on the torus.
* `InstantonKnot.finrank_integralH1_add_one_of_isFramedSurgery`: the first Betti number.
-/

open scoped Manifold ContDiff
open AlgebraicTopology Knot Module Set SeibergWitten.TorsionSide SingularHomology Topology
open FurtherProofs.PropertyP (HasDegree IsCircleMap hasDegree_circle)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **At most half of the classes live**: two homomorphisms of the first homology of a connected
manifold with one torus end are proportional on the torus. -/
theorem hom_torus_mul_hom_torus (E : TorusManifold) [ConnectedSpace E.carrier]
    [Subsingleton (Fin E.numEnds)] (i : Fin E.numEnds) (F G : integralH1 E.carrier →+ ℚ)
    (c c' : integralH1 Torus) :
    F (integralH1.map (E.torus i) c) * G (integralH1.map (E.torus i) c') =
      F (integralH1.map (E.torus i) c') * G (integralH1.map (E.torus i) c) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) E.carrier
  have : PathConnectedSpace E.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : IsManifold (𝓡 3) 1 E.carrier := .of_le (n := ∞) (by simp)
  -- the end, with the opposite coordinate
  let e : ℝ × Torus ≃ₜ Torus × ℝ :=
    (Homeomorph.prodComm ℝ Torus).trans ((Homeomorph.refl Torus).prodCongr (Homeomorph.neg ℝ))
  let β : C(ℝ × Torus, E.carrier) := (E.torusEnd i).comp e
  have hβ : IsOpenEmbedding β := (E.isOpenEmbedding_torusEnd i).comp e.isOpenEmbedding
  have himage (S : Set ℝ) : β '' (S ×ˢ univ) = E.torusEnd i '' {p | -p.2 ∈ S} := by
    refine (image_comp _ e _).trans (congrArg _ ?_)
    rw [e.image_eq_preimage_symm]
    ext p
    exact and_iff_left trivial
  have hhalf := FloerTheory.BorderedUniqueness.two_mul_finrank_restrictionClasses_le_finrank (k := 1)
    hβ (Manifold.isOrientation_isLocalCycleAt Surface.torusOrientation (n := 2) (by simp)
      two_ne_zero fun _ => BoundarylessManifold.isInteriorPoint)
    (Manifold.isOrientation_isLocalCycleAt E.orientation (n := 2 + 1) finrank_euclideanSpace_fin
      (Nat.succ_ne_zero 2) fun _ => BoundarylessManifold.isInteriorPoint) two_ne_zero rfl
    (fun a => by
      rw [himage]
      exact E.isClosed_image_torusEnd_of_le i (isClosed_Iic.preimage continuous_snd.neg) (c := -a)
        fun p (hp : -p.2 ≤ a) => by linarith)
    (E.isCompact_compl.of_isClosed_subset (End.isOpen_band hβ).isClosed_compl
      (compl_subset_compl.2 (iUnion_subset fun j => by
        rw [Subsingleton.elim j i, End.band, himage]
        exact image_mono fun p (hp : 0 < p.2) => neg_lt_zero.2 hp)))
  rw [(singularCohomologyOneTorusEquiv ℚ ℚ).finrank_eq, finrank_prod, finrank_self] at hhalf
  -- the restrictions are multiples of one class
  have : FiniteDimensional ℚ (singularCohomologyB ℚ Torus ℚ 1) :=
    .equiv (singularCohomologyOneTorusEquiv ℚ ℚ).symm
  obtain ⟨v, hv⟩ := (finrank_le_one_iff (K := ℚ) (V := End.restrictionClasses β 1)).1 (by omega)
  let T : C(Torus, E.carrier) := End.slice β (-1)
  have hT : T.Homotopic (E.torus i) :=
    (ContinuousMap.Homotopic.refl (E.torusEnd i)).comp
      (homotopic_zeroSection ⟨fun q => e (-1, q), by fun_prop⟩)
  have key (F : integralH1 E.carrier →+ ℚ) : ∃ a : ℚ, ∀ γ, F (integralH1.map (E.torus i)
      (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv (1, 1)
        (Additive.ofMul γ))) =
          a * singularCohomologyOneEquivHom ℚ Torus ℚ (1, 1) v.1 (Additive.ofMul γ) := by
    let x := (singularCohomologyOneEquivHom ℚ E.carrier ℚ (T (1, 1))).symm (F.comp
      (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv (T (1, 1))))
    obtain ⟨a, ha⟩ := hv ⟨singularCohomologyB.map ℚ ℚ 1 T x, x, rfl⟩
    refine ⟨a, fun γ => ?_⟩
    have h1 := congrArg (fun y : End.restrictionClasses β 1 =>
      singularCohomologyOneEquivHom ℚ Torus ℚ (1, 1) y.1 (Additive.ofMul γ)) ha
    simp only [Submodule.coe_smul, map_smul, singularCohomologyOneEquivHom_map, x,
      LinearEquiv.apply_symm_apply] at h1
    rw [← integralH1.map_eq_of_homotopic hT, TubeCores.map_loopClass]
    exact h1.symm
  obtain ⟨γ, rfl⟩ := TubeCores.exists_loopClass_eq (1, 1) c
  obtain ⟨γ', rfl⟩ := TubeCores.exists_loopClass_eq (1, 1) c'
  obtain ⟨a, ha⟩ := key F
  obtain ⟨b, hb⟩ := key G
  rw [ha, ha, hb, hb]
  ring

variable {Y Z : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y]
  [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {oY : Manifold.Orientation (𝓡 3) Y} {oZ : Manifold.Orientation (𝓡 3) Z} {K : Link (𝓡 3) Y 1}
  (T : Tube K) {τ : Y → ℂ} (hτ : IsCircleMap τ) {m : ℤ} (hm : m ≠ 0)
  (hd : HasDegree τ (fun t => K 0 (2 * Real.pi * t)) m)
include hτ hm hd

/-- If a map to the circle has a degree on a knot that is not zero, then the meridian has finite
order in the complement, and the parallel has not. -/
theorem linkMeridian_eq_zero_and_linkParallel_ne_zero :
    linkMeridian T oY 0 = 0 ∧ linkParallel T oY 0 ≠ 0 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := pathConnectedSpace_linkPiece T oY
  have := (linkPiece T oY).finite_integralH1
  have hc := hτ.contMDiff.continuous
  let θ : C(Y, Circle) :=
    ⟨fun y => ⟨τ y, mem_sphere_zero_iff_norm.2 (hτ.norm_eq_one y)⟩, hc.subtype_mk _⟩
  let θ' : C(K.complement, Circle) := θ.comp ⟨Subtype.val, continuous_subtype_val⟩
  let Φ : integralH1 K.complement →+ ℤ :=
    ((Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).toLinearMap.comp
      (integralH1.map θ')).toAddMonoidHom
  -- the degree on a curve of the torus that is homotopic to a curve in the solid torus
  have hΦ {γ : C(Circle, Torus)} {C : ℝ → ℝ → ℝ × ℂ} (hC : Continuous fun p : ℝ × ℝ => C p.1 p.2)
      (hp : ∀ u, Function.Periodic (fun t => T 0 (C u t)) 1)
      (h1 : ∀ t, punctMap T 0 (γ (Circle.exp (2 * Real.pi * t)), 0) = T 0 (C 1 t)) {k : ℤ}
      (h : HasDegree τ (fun t => T 0 (C 0 t)) k) :
      Φ (integralH1.map ((linkPiece T oY).torus (0 : Fin 1))
        (integralH1.map γ integralH1.circleGenerator)) = k := by
    let δ : C(Circle, K.complement) := ((linkPiece T oY).torus (0 : Fin 1)).comp γ
    obtain ⟨φ, hφ, hφ1, hφ2⟩ := HasDegree.of_homotopy (f := τ) (C := fun u t => T 0 (C u t))
      (hc.comp ((T.continuous 0).comp hC)) (fun _ _ => hτ.norm_eq_one _) hp h 1
    refine Eq.trans ?_ ((hasDegree_circle θ' δ).unique
      ⟨φ, hφ, hφ1, fun t => (congrArg τ (h1 t)).trans (hφ2 t)⟩)
    rw [← integralH1.map_comp_apply]
    refine (congrArg (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ))
      ((integralH1.map_comp_apply θ' δ _).symm.trans (integralH1.map_circleGenerator _))).trans
        ((Hurewicz.circleHomologyOneEquiv_loopClass (coeffEquiv.{0} ℤ) _ _).trans ?_)
    rw [Circle.fundamentalGroupEquiv_circleClass]
    rfl
  have h0 : HasDegree τ (fun _ => T 0 (0, 0)) 0 :=
    Circle.degree_const (θ (T 0 (0, 0))) ▸ hasDegree_circle θ (.const Circle (T 0 (0, 0)))
  have hμ := hΦ (γ := meridianCurve)
    (C := fun u t => (0, u * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))) (by fun_prop)
    (fun u t => by
      simp only [mul_add, mul_one, Complex.ofReal_add, add_mul, Complex.exp_add]
      simp [Complex.exp_two_pi_mul_I]) (fun t => by
      refine (congrArg (fun z => punctMap T 0 ((z, _), 0)) Circle.exp_zero.symm).trans
        ((punctMap_exp T 0 0 _ 0).trans ?_)
      simp [mul_comm]) (by simpa only [Complex.ofReal_zero, zero_mul] using h0)
  have hp := hΦ (γ := parallelCurve) (k := m) (C := fun u t => (2 * Real.pi * t, u)) (by fun_prop)
    (fun u t => T.apply_eq_iff.2 ⟨rfl, rfl, 1, by push_cast; ring⟩) (fun t => by
      refine (congrArg (fun z => punctMap T 0 ((_, z), 0)) Circle.exp_zero.symm).trans
        ((punctMap_exp T 0 _ 0 0).trans ?_)
      simp) (by simpa only [Complex.ofReal_zero, T.core] using hd)
  refine ⟨?_, fun h => hm (hp.symm.trans ((isOfFinAddOrder_iff_eq_zero _).1
    (Φ.isOfFinAddOrder ((QuotientAddGroup.eq_zero_iff _).1 h))))⟩
  by_contra h2
  obtain ⟨G, hG⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℤ _).1 h2)
  have : Subsingleton (Fin (linkPiece T oY).numEnds) := inferInstanceAs (Subsingleton (Fin 1))
  have h1 := hom_torus_mul_hom_torus (linkPiece T oY) (0 : Fin 1) ((Int.castAddHom ℚ).comp Φ)
    ((Int.castAddHom ℚ).comp (G.toAddMonoidHom.comp (linkPiece T oY).classMap))
    (integralH1.map meridianCurve integralH1.circleGenerator)
    (integralH1.map parallelCurve integralH1.circleGenerator)
  refine mul_ne_zero (Int.cast_ne_zero (α := ℚ).2 hm) (Int.cast_ne_zero.2 hG)
    ((congrArg (fun k : ℤ => (k : ℚ) * _) hp).symm.trans (h1.symm.trans
      ((congrArg (fun k : ℤ => (k : ℚ) * _) hμ).trans ?_)))
  rw [Int.cast_zero, zero_mul]

/-- **Surgery on a knot of infinite order** lowers the first Betti number. -/
theorem finrank_integralH1_add_one_of_isFramedSurgery (k : ℤ) {f : Y → Z} {ν : ℝ × ℂ → Z}
    (h : Clasper.IsFramedSurgery oY (fun _ : Unit => turnedTube (T 0) k) oZ f fun _ => ν) :
    finrank ℤ (integralH1 Z) + 1 = finrank ℤ (integralH1 Y) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := pathConnectedSpace_linkPiece T oY
  obtain ⟨h2, h3⟩ := linkMeridian_eq_zero_and_linkParallel_ne_zero T (oY := oY) hτ hm hd
  rw [(finrank_integralH1_linkPiece T oY).1 h2]
  exact (finrank_integralH1_surgery T h).2 (by rwa [h2, smul_zero, add_zero])

end FurtherProofs.InstantonKnot
