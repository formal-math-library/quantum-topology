/-
The maps of the cup and the cap of a diamond, and their maps on homology.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FoamCategories.CrossinglessChains
import Canon.Lemmas.FoamCategories.Lasagna.BirthMap
import Canon.Lemmas.FoamCategories.Lasagna.DiamondSteps
import Canon.Lemmas.FoamCategories.Lasagna.LocalPieces
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc
import Canon.Lemmas.FoamCategories.Lasagna.ScalarHomology

/-!
# The maps of a cup and a cap

The polygon step round the diamond gives the flat map of a cup from the empty diagram to the
diamond, and the step back that of a cap, both of degree `1 - N`.  The map of the cap with
`N - 1` dots after that of the cup is minus the identity on homology, with any coefficients, and
so is that of the cap after the cup with these dots.  So the cup is injective on homology and the
cap surjective.

* `FoamCat.exists_flatMap_birth_injective`: the birth, injective.
* `FoamCat.exists_flatMap_cup`: the cup, injective, with a left inverse up to sign.
* `FoamCat.exists_flatMap_cap`: the cap, surjective, with a right inverse up to sign.
-/

open GlFoam TensorProduct
open scoped DirectSum

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {d d' : ℤ}

set_option maxHeartbeats 1000000 in
/-- Chain maps of opposite degrees whose composite is minus the identity are so on homology. -/
theorem homologyMap_comp_eq_neg_id (k : Type) [CommRing k] (f : GradedChainMap N D D' d)
    (g : GradedChainMap N D' D d') (hd : d + d' = 0)
    (h : ∀ i, (g.toFun i).comp (f.toFun i) = -LinearMap.id) :
    (g.homologyMap k).comp (f.homologyMap k) = -LinearMap.id := KhR.ext_mk fun i j y => by
  rw [LinearMap.comp_apply, GradedChainMap.homologyMap_class, GradedChainMap.homologyMap_class,
    LinearMap.neg_apply, LinearMap.id_apply]
  refine (KhR.of_mk_eq (by omega) _ ((-1 : ℤ) • y) ?_).trans
    ((KhR.of_mk_zsmul (-1) y).trans (neg_one_zsmul _))
  show g.specialMap k i (f.specialMap k i y.1) = (-1 : ℤ) • y.1
  rw [neg_one_zsmul]
  generalize y.1 = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, neg_add]
  | tmul b x =>
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      rw [GradedChainMap.specialMap_tmul_mk, GradedChainMap.specialMap_tmul_mk,
        ← TensorProduct.tmul_neg, ← LinearMap.comp_apply, h]
      rfl

namespace Crossingless

/-- Without crossings maps of state spaces of one degree are the components of a chain map. -/
theorem exists_chainMap_of_maps (hD : D.numCrossings = 0) (hD' : D'.numCrossings = 0)
    (φ : ∀ r s, StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D'.resolution s))
    (hφ : ∀ r s j, ∀ x ∈ StateSpace.part N ℤ (D.resolution r) j,
      φ r s x ∈ StateSpace.part N ℤ (D'.resolution s) (j + d)) :
    ∃ F : GradedChainMap N D D' d, ∀ r s, F.component r s = φ r s := by
  classical
  have : IsEmpty (Fin D.numCrossings) := by rw [hD]; infer_instance
  have : IsEmpty (Fin D'.numCrossings) := by rw [hD']; infer_instance
  let r₀ : D.State := fun c => isEmptyElim c
  have hone : ∀ r : D.State, r = r₀ := fun r => funext fun c => isEmptyElim c
  have hdeg : ∀ s : D'.State, D'.stateDegree s = D.stateDegree r₀ := fun s => by
    simp [DrawnDiagram.stateDegree]
  let G : ∀ i, D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i := fun i =>
    LinearMap.pi fun s => (φ r₀ s.1).comp
      (LinearMap.proj
        (φ := fun r : {r : D.State // D.stateDegree r = i} => StateSpace N ℤ (D.resolution r.1))
        ⟨r₀, (hdeg s.1).symm.trans s.2⟩)
  let F : GradedChainMap N D D' d :=
    { toFun := G
      comm := fun i i' => by
        rw [differential_of_crossingless N ℤ D' hD', differential_of_crossingless N ℤ D hD,
          LinearMap.zero_comp, LinearMap.comp_zero]
      shifts := fun i j x hx s _ => by
        rw [DrawnDiagram.chainPart, Submodule.mem_pi] at hx
        obtain ⟨s, hs⟩ := s
        have h := hφ r₀ s _ _ (hx ⟨r₀, (hdeg s).symm.trans hs⟩ trivial)
        have e : D.stateShift N r₀ = 0 ∧ D'.stateShift N s = 0 := by
          simp [DrawnDiagram.stateShift]
        simp only [e.1, sub_zero] at h
        simp only [e.2, sub_zero]
        exact h }
  refine ⟨F, fun r s => LinearMap.ext fun y => ?_⟩
  obtain rfl := hone r
  rw [GradedChainMap.component, dif_pos (hdeg s)]
  simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, F, G, LinearMap.pi_apply]
  exact congrArg (φ r₀ s) (Pi.single_eq_same _ _)

/-- Without crossings a chain map is its components. -/
theorem toFun_apply (hD : D.numCrossings = 0) (F : GradedChainMap N D D' d) (r : D.State)
    (x : D.Chain N ℤ (D.stateDegree r)) (s : D'.State)
    (h : D'.stateDegree s = D.stateDegree r) :
    F.toFun (D.stateDegree r) x ⟨s, h⟩ = F.component r s (x ⟨r, rfl⟩) := by
  classical
  have : IsEmpty (Fin D.numCrossings) := by rw [hD]; infer_instance
  have hx : x = Pi.single ⟨r, rfl⟩ (x ⟨r, rfl⟩) := funext fun u => by
    obtain rfl : u = ⟨r, rfl⟩ := Subtype.ext (funext fun c => isEmptyElim c)
    simp
  rw [GradedChainMap.component, dif_pos h]
  simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_single]
  rw [← hx]

/-- Components that compose to minus the identity give a composite that is minus the identity. -/
theorem toFun_comp_eq_neg_id (hD : D.numCrossings = 0) (hD' : D'.numCrossings = 0)
    (F : GradedChainMap N D D' d) (G : GradedChainMap N D' D d')
    (h : ∀ r s, (G.component s r).comp (F.component r s) = -LinearMap.id) (i : ℤ) :
    (G.toFun i).comp (F.toFun i) = -LinearMap.id := by
  have : IsEmpty (Fin D.numCrossings) := by rw [hD]; infer_instance
  have : IsEmpty (Fin D'.numCrossings) := by rw [hD']; infer_instance
  refine LinearMap.ext fun x => funext fun ⟨r, hr⟩ => ?_
  subst hr
  let s : D'.State := fun c => isEmptyElim c
  have hs : D'.stateDegree s = D.stateDegree r := by simp [DrawnDiagram.stateDegree]
  rw [LinearMap.comp_apply]
  have key : ∀ (i : ℤ) (e : D'.stateDegree s = i) (y : D'.Chain N ℤ i)
      (e' : D.stateDegree r = i), G.toFun i y ⟨r, e'⟩ = G.component s r (y ⟨s, e⟩) := by
    rintro i rfl y e'
    exact toFun_apply hD' G s y r e'
  rw [key _ hs _ rfl, toFun_apply hD F r x s hs, ← LinearMap.comp_apply, h]
  rfl

end Crossingless

/-- The diamond lies inside the disc of radius two. -/
theorem diamondCorner_mem_interior (j : Fin 4) :
    diamondCorner j ∈ interior (roundDisc 0 2) :=
  lt_mem_interior (by fin_cases j <;> simp [diamondCorner])

/-- The piece of a step round the diamond, realised by it. -/
theorem exists_piece_of_diamondStep {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}
    (h : IsPolygonStep Γ Γ' 1 P 0) (hP : ∀ j, P j ∈ roundDisc 0 2)
    (hΓ : ∀ e, Γ.tail e ∈ roundDisc 0 2 ∧ Γ.head e ∈ roundDisc 0 2 ∧ Γ.thickness e = 1)
    (hΓ' : ∀ e, Γ'.tail e ∈ roundDisc 0 2 ∧ Γ'.head e ∈ roundDisc 0 2 ∧ Γ'.thickness e = 1)
    (N : ℕ) :
    ∃ T : LocalTerm N, T.coeff = 1 ∧ T.dots = [] ∧ (∀ p ∈ T.pieces, p.2 = 1) ∧
      T.IsRealizedBy (roundDisc 0 2) (FoamBetween.polygonStep h (dotPower 0)) := by
  have hone : dotPower 0 = 1 := Subtype.ext (pow_zero _)
  rw [hone]
  set W := FoamBetween.polygonStep h 1
  have hs := isPolygonShaped_polygonStep h 1
  have hout : ∀ Δ : PlaneWeb, (∀ e, Δ.tail e ∈ roundDisc 0 2 ∧ Δ.head e ∈ roundDisc 0 2 ∧
      Δ.thickness e = 1) → outerSegments (roundDisc 0 2) Δ = ∅ := fun Δ hΔ =>
    Set.eq_empty_iff_forall_notMem.2 fun x ⟨e, he, _⟩ =>
      he.elim (fun a => a (hΔ e).1) fun a => a (hΔ e).2.1
  refine ⟨(1, localPieces (roundDisc 0 2) W, []), rfl, rfl, ?_,
    isRealizedBy_of_localPieces _ rfl rfl (hs.isWallsOutside (strictConvex_roundDisc 0 2).convex
      hP (show (0 : ℝ × ℝ) ∈ roundDisc 0 2 by simp [roundDisc])
      (fun e => .inl ⟨(hΓ e).1, (hΓ e).2.1⟩) (fun e => .inl ⟨(hΓ' e).1, (hΓ' e).2.1⟩)
      ((hout Γ hΓ).trans (hout Γ' hΓ').symm)) (isUndecorated_polygonStep h)⟩
  rintro p ⟨t, r, -, -, hp⟩
  obtain ⟨φ, hφ⟩ := hs.exists_numbering
  obtain ⟨t, rfl⟩ := φ.surjective t
  rw [hp, (hφ t).2]
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
  · rw [polygonLabel_lower]; exact (hΓ e).2.2
  · rw [polygonLabel_upper]; exact (hΓ' e).2.2
  · rw [polygonLabel_membrane]

/-- The empty diagram and the diamond are the same outside the disc, in either order. -/
theorem agreeOutside_diamond :
    AgreeOutside Witness.emptyDiagram (DrawnCurves.diamond true 1 one_pos) (roundDisc 0 2) 0 ∧
      AgreeOutside (DrawnCurves.diamond true 1 one_pos) Witness.emptyDiagram (roundDisc 0 2) 0 := by
  have hin : ∀ e : Fin (DrawnCurves.diamond true 1 one_pos).numEdges,
      InDisc (DrawnCurves.diamond true 1 one_pos) (roundDisc 0 2) e := fun e => by
    constructor <;>
      · show _ ^ 2 + _ ^ 2 ≤ (2 : ℝ) ^ 2
        fin_cases e <;> simp [DrawnCurves.corner]
  have hE : FitsDisc Witness.emptyDiagram (roundDisc 0 2) 0 :=
    ⟨le_rfl, fun e => e.elim0, fun c => c.elim0, fun c => c.elim0⟩
  have hD : FitsDisc (DrawnCurves.diamond true 1 one_pos) (roundDisc 0 2) 0 :=
    ⟨le_rfl, fun e => .inl (hin e), fun c => c.elim0, fun c => c.elim0⟩
  have hne : (interior (roundDisc 0 2)).Nonempty := ⟨0, lt_mem_interior (by norm_num)⟩
  exact ⟨⟨strictConvex_roundDisc 0 2, isCompact_roundDisc 0 2, hne, fun e => e.elim0,
      fun _ => rfl, hE, hD, Set.ext fun x =>
        ⟨fun ⟨e, _⟩ => e.elim0, fun ⟨e, he, _⟩ => absurd (hin e) he⟩, fun c => c.elim0⟩,
    ⟨strictConvex_roundDisc 0 2, isCompact_roundDisc 0 2, hne, fun _ => rfl,
      fun e => e.elim0, hD, hE, Set.ext fun x =>
        ⟨fun ⟨e, he, _⟩ => absurd (hin e) he, fun ⟨e, _⟩ => e.elim0⟩, fun c => c.elim0⟩⟩

/-- The empty resolution has no segments, the resolution of the diamond lies in the disc. -/
theorem diamond_resolution_facts (r : Witness.emptyDiagram.State)
    (s : (DrawnCurves.diamond true 1 one_pos).State) :
    IsEmpty (Fin (Witness.emptyDiagram.resolution r).numEdges) ∧
      ∀ e, ((DrawnCurves.diamond true 1 one_pos).resolution s).tail e ∈ roundDisc 0 2 ∧
        ((DrawnCurves.diamond true 1 one_pos).resolution s).head e ∈ roundDisc 0 2 ∧
        ((DrawnCurves.diamond true 1 one_pos).resolution s).thickness e = 1 := by
  refine ⟨by rw [Crossingless.emptyDiagram_resolution r]; exact Fin.isEmpty, fun e => ?_⟩
  obtain ⟨h1, j, ht, hh⟩ := (isDiamondWeb_resolution s).1 e
  exact ⟨ht ▸ interior_subset (diamondCorner_mem_interior j),
    hh ▸ interior_subset (diamondCorner_mem_interior (j + 1)), h1⟩

/-- The chain maps of the cup and the cap with dots. -/
theorem exists_cup_cap_chainMaps (N i : ℕ) :
    (∃ F : GradedChainMap N Witness.emptyDiagram (DrawnCurves.diamond true 1 one_pos)
        (2 * (i : ℤ) - ((N : ℤ) - 1)),
      ∀ r s, F.component r s = StateSpace.foamMap N ℤ (FoamBetween.polygonStep
        ((isDiamondWeb_resolution s).isPolygonStep (diamond_resolution_facts r s).1)
        (dotPower i))) ∧
    ∃ G : GradedChainMap N (DrawnCurves.diamond true 1 one_pos) Witness.emptyDiagram
        (2 * (i : ℤ) - ((N : ℤ) - 1)),
      ∀ s r, G.component s r = StateSpace.foamMap N ℤ (FoamBetween.polygonStep
        ((isDiamondWeb_resolution s).isPolygonStep (diamond_resolution_facts r s).1).symm
        (dotPower i)) :=
  have hdeg := fun r s => (isDiamondWeb_resolution s).foamMap_mem_part
    (diamond_resolution_facts r s).1 (Witness.emptyDiagram.hasIntegralSplitting_resolution N r)
    ((DrawnCurves.diamond true 1 one_pos).hasIntegralSplitting_resolution N s) i
  ⟨Crossingless.exists_chainMap_of_maps rfl rfl _ fun r s => (hdeg r s).1,
    Crossingless.exists_chainMap_of_maps rfl rfl _ fun s r => (hdeg r s).2⟩

/-- The chain map with the components of the cup is injective on homology: the cap with `N - 1`
dots undoes it up to sign. -/
theorem homologyMap_comp_of_cup (hN : 0 < N)
    (F : GradedChainMap N Witness.emptyDiagram (DrawnCurves.diamond true 1 one_pos) (1 - (N : ℤ)))
    (G : GradedChainMap N (DrawnCurves.diamond true 1 one_pos) Witness.emptyDiagram ((N : ℤ) - 1))
    (hF : ∀ r s, F.component r s = StateSpace.foamMap N ℤ (FoamBetween.polygonStep
      ((isDiamondWeb_resolution s).isPolygonStep (diamond_resolution_facts r s).1) (dotPower 0)))
    (hG : ∀ s r, G.component s r = StateSpace.foamMap N ℤ (FoamBetween.polygonStep
      ((isDiamondWeb_resolution s).isPolygonStep (diamond_resolution_facts r s).1).symm
      (dotPower (N - 1))))
    (k : Type) [CommRing k] :
    (G.homologyMap k).comp (F.homologyMap k) = -LinearMap.id ∧
      Function.Injective (F.homologyMap k) := by
  have h := homologyMap_comp_eq_neg_id k F G (sub_add_sub_cancel' _ _ _ |>.trans (sub_self _))
    (Crossingless.toFun_comp_eq_neg_id rfl rfl F G fun r s => by
      rw [hF, hG]
      exact (isDiamondWeb_resolution s).capMap_comp_cupMap (diamond_resolution_facts r s).1
        (by omega) (Witness.emptyDiagram.hasIntegralSplitting_resolution N r)
        ((DrawnCurves.diamond true 1 one_pos).hasIntegralSplitting_resolution N s))
  exact ⟨h, fun x y e => neg_injective ((LinearMap.congr_fun h x).symm.trans
    ((congrArg (G.homologyMap k) e).trans (LinearMap.congr_fun h y)))⟩

/-- **The birth is injective on homology**, with any coefficients. -/
theorem exists_flatMap_birth_injective (hN : 0 < N) {R : ℝ} (hR : 2 ≤ R) :
    ∃ (T : LocalTerm N)
      (F : GradedChainMap N Witness.emptyDiagram (DrawnCurves.diamond true 1 one_pos) (1 - (N : ℤ))),
      IsFlatMap (roundDisc 0 R) T F ∧
      T.support = {p | 1 / 2 ≤ p.2 ∧ p.2 ≤ 1 ∧
        RoundCircle.taxi p.1 = RoundCircle.coneLevel p.2} ∧
      ∀ (k : Type) [CommRing k], Function.Injective (F.homologyMap k) := by
  obtain ⟨T, F, hflat, hT, hF⟩ := exists_flatMap_birth_cup N hR
  obtain ⟨G, hG⟩ := (exists_cup_cap_chainMaps N (N - 1)).2
  revert G
  rw [show 2 * ((N - 1 : ℕ) : ℤ) - ((N : ℤ) - 1) = (N : ℤ) - 1 by
    rw [Nat.cast_sub hN]; push_cast; ring]
  intro G hG
  exact ⟨T, F, hflat, hT, fun k _ => (homologyMap_comp_of_cup hN F G
    (fun r s => hF r s (diamond_resolution_facts r s).1) hG k).2⟩

/-- **The cup.**  It is a flat map of degree `1 - N`, and a chain map back, the cap with `N - 1`
dots, undoes it up to sign on homology with any coefficients. -/
theorem exists_flatMap_cup (hN : 0 < N) :
    ∃ (T : LocalTerm N) (F : GradedChainMap N Witness.emptyDiagram
        (DrawnCurves.diamond true 1 one_pos) (1 - (N : ℤ)))
      (G : GradedChainMap N (DrawnCurves.diamond true 1 one_pos) Witness.emptyDiagram
        ((N : ℤ) - 1)),
      IsFlatMap (roundDisc 0 2) T F ∧ ∀ (k : Type) [CommRing k],
        (G.homologyMap k).comp (F.homologyMap k) = -LinearMap.id ∧
          Function.Injective (F.homologyMap k) := by
  classical
  obtain ⟨F, hF⟩ := (exists_cup_cap_chainMaps N 0).1
  obtain ⟨G, hG⟩ := (exists_cup_cap_chainMaps N (N - 1)).2
  revert F G
  rw [show 2 * ((0 : ℕ) : ℤ) - ((N : ℤ) - 1) = 1 - (N : ℤ) by simp,
    show 2 * ((N - 1 : ℕ) : ℤ) - ((N : ℤ) - 1) = (N : ℤ) - 1 by
      rw [Nat.cast_sub hN]; push_cast; ring]
  intro F hF G hG
  let r₀ : Witness.emptyDiagram.State := fun c => c.elim0
  let s₀ : (DrawnCurves.diamond true 1 one_pos).State := fun c => c.elim0
  obtain ⟨hE, hin⟩ := diamond_resolution_facts r₀ s₀
  obtain ⟨T, hc, hd, hp, hT⟩ := exists_piece_of_diamondStep
    ((isDiamondWeb_resolution s₀).isPolygonStep hE)
    (fun j => interior_subset (diamondCorner_mem_interior j)) (fun e => hE.elim e) hin N
  refine ⟨T, F, G, ⟨0, agreeOutside_diamond.1, rfl, rfl, hc, hd, hp, fun r s => ?_⟩,
    fun k _ => ?_⟩
  · obtain rfl : r = r₀ := funext fun c => c.elim0
    obtain rfl : s = s₀ := funext fun c => c.elim0
    exact ⟨fun h => absurd (fun c => c.elim0) h, fun _ => ⟨_, hT, hF r₀ s₀⟩⟩
  · exact homologyMap_comp_of_cup hN F G hF hG k

/-- **The cap.**  It is a flat map of degree `1 - N`, and it undoes up to sign on homology, with
any coefficients, a chain map the other way, the cup with `N - 1` dots. -/
theorem exists_flatMap_cap (hN : 0 < N) :
    ∃ (T : LocalTerm N) (F : GradedChainMap N (DrawnCurves.diamond true 1 one_pos)
        Witness.emptyDiagram (1 - (N : ℤ)))
      (G : GradedChainMap N Witness.emptyDiagram (DrawnCurves.diamond true 1 one_pos)
        ((N : ℤ) - 1)),
      IsFlatMap (roundDisc 0 2) T F ∧ ∀ (k : Type) [CommRing k],
        (F.homologyMap k).comp (G.homologyMap k) = -LinearMap.id ∧
          Function.Surjective (F.homologyMap k) := by
  classical
  obtain ⟨F, hF⟩ := (exists_cup_cap_chainMaps N 0).2
  obtain ⟨G, hG⟩ := (exists_cup_cap_chainMaps N (N - 1)).1
  revert F G
  rw [show 2 * ((0 : ℕ) : ℤ) - ((N : ℤ) - 1) = 1 - (N : ℤ) by simp,
    show 2 * ((N - 1 : ℕ) : ℤ) - ((N : ℤ) - 1) = (N : ℤ) - 1 by
      rw [Nat.cast_sub hN]; push_cast; ring]
  intro F hF G hG
  let r₀ : Witness.emptyDiagram.State := fun c => c.elim0
  let s₀ : (DrawnCurves.diamond true 1 one_pos).State := fun c => c.elim0
  obtain ⟨hE, hin⟩ := diamond_resolution_facts r₀ s₀
  obtain ⟨T, hc, hd, hp, hT⟩ := exists_piece_of_diamondStep
    ((isDiamondWeb_resolution s₀).isPolygonStep hE).symm
    (fun j => interior_subset (diamondCorner_mem_interior _)) hin (fun e => hE.elim e) N
  refine ⟨T, F, G, ⟨0, agreeOutside_diamond.2, rfl, rfl, hc, hd, hp, fun s r => ?_⟩,
    fun k _ => ?_⟩
  · obtain rfl : r = r₀ := funext fun c => c.elim0
    obtain rfl : s = s₀ := funext fun c => c.elim0
    exact ⟨fun h => absurd (fun c => c.elim0) h, fun _ => ⟨_, hT, hF s₀ r₀⟩⟩
  · have h := homologyMap_comp_eq_neg_id k G F (sub_add_sub_cancel' _ _ _ |>.trans (sub_self _))
      (Crossingless.toFun_comp_eq_neg_id rfl rfl G F fun r s => by
        rw [hG, hF]
        exact (isDiamondWeb_resolution s).capMap_comp_cupMap (diamond_resolution_facts r s).1
          (by omega) (Witness.emptyDiagram.hasIntegralSplitting_resolution N r)
          ((DrawnCurves.diamond true 1 one_pos).hasIntegralSplitting_resolution N s))
    refine ⟨h, fun x => ⟨G.homologyMap k (-x), ?_⟩⟩
    exact (LinearMap.congr_fun h (-x)).trans (neg_neg x)

end FoamCat
