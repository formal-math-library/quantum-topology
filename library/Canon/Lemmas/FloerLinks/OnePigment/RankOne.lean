/-
With one pigment a chain map is told by its monochrome value.
-/
import Canon.Lemmas.FloerLinks.Monochrome.Cycle
import Canon.Lemmas.FloerLinks.MovieDegree.FlatShift
import Canon.Lemmas.FoamCategories.CrossinglessChains
import Canon.Lemmas.LinkPoly.FoamEvaluation.ChainPartInternal

/-!
# Chains with one pigment

A segment of thickness two carries no colouring by one pigment, so only the oriented resolution
of a diagram of strands of colour one has states, and these only one colouring.  The chains lie
in homological degree zero and a chain map is determined by its monochrome value, also its map on
homology.

## Main results

* `FloerLinks.OnePigment.eq_of_monochromeValue_eq`: the value determines a map of chains.
* `FloerLinks.OnePigment.homologyMap_eq_of_monochromeValue_eq`: and the map on homology.
-/

noncomputable section

open GlFoam FoamCat TensorProduct
open FloerLinks.RootValue FloerLinks.Monochrome

namespace FloerLinks.OnePigment

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {D D' : DrawnDiagram}

/-- Off the oriented resolution some segment has thickness two. -/
theorem exists_one_lt_thickness (hD : D.IsUncoloured) {r : D.State} (h : r ≠ orientedState D) :
    ∃ e, 1 < (D.resolution r).thickness e := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 h
  have hlt : (r c : ℕ) < 2 := by
    have := (r c).2
    simpa [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD _] using this
  have hone : (r c : ℕ) = 1 := by
    have : (r c : ℕ) ≠ 0 := fun e => hc (Fin.ext (by simpa [orientedState] using e))
    omega
  have hx : D.pieceThickness r (.inr (c, 2)) = 2 := by
    rw [pieceThickness_ladder hD, hone]
    rfl
  obtain ⟨e, he⟩ := D.exists_pieceAt (r := r) (x := .inr (c, 2)) (by rw [hx]; decide)
  exact ⟨e, by show 1 < D.pieceThickness r (D.pieceAt r e); rw [he, hx]; decide⟩

/-- Off the oriented resolution no colouring by one pigment exists. -/
theorem colourings_eq_empty (hD : D.IsUncoloured) {r : D.State} (h : r ≠ orientedState D) :
    (D.resolution r).colourings 1 = ∅ := by
  classical
  obtain ⟨e, he⟩ := exists_one_lt_thickness hD h
  refine Finset.eq_empty_of_forall_notMem fun γ hγ => ?_
  have hc := (PlaneWeb.isColouring_iff_sum.1 (Finset.mem_filter.1 hγ).2).1 e
  have := Finset.card_le_univ (γ e)
  rw [Fintype.card_fin] at this
  omega

/-- The oriented resolution has one colouring by one pigment. -/
theorem eq_monochrome (hD : D.IsUncoloured)
    {γ : Fin (D.resolution (orientedState D)).numEdges → Finset (Fin 1)}
    (h : (D.resolution (orientedState D)).IsColouring γ) : γ = monochrome 0 := by
  classical
  funext e
  have hc := (PlaneWeb.isColouring_iff_sum.1 h).1 e
  rw [thickness_orientedState hD] at hc
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hc
  rw [hb, Subsingleton.elim b 0]
  rfl

/-- Only the oriented resolution has states, and it is in degree zero. -/
theorem subsingleton_chain_of_ne_zero (hD : D.IsUncoloured) {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (D.Chain 1 ℤ i) := by
  have : ∀ r : {r : D.State // D.stateDegree r = i},
      Subsingleton (StateSpace 1 ℤ (D.resolution r.1)) := fun r => by
    have hne : r.1 ≠ orientedState D := fun e =>
      hi (r.2.symm.trans (by rw [e, stateDegree_orientedState]))
    obtain ⟨e, he⟩ := exists_one_lt_thickness hD hne
    exact Crossingless.subsingleton_stateSpace 1 ℤ e he
  exact ⟨fun x y => funext fun r => (this r).elim _ _⟩

/-- The root value determines a chain of degree zero. -/
theorem rootValue_injective (hD : D.IsUncoloured) :
    Function.Injective (rootValue D (0 : Fin 1)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  funext r
  by_cases hr : r.1 = orientedState D
  · obtain rfl : r = orientedIndex D := Subtype.ext hr
    refine stateVector_injective (?_ : stateVector 1 D _ (x (orientedIndex D)) = _)
    rw [Pi.zero_apply, map_zero]
    funext γ
    by_cases hγ : (D.resolution (orientedState D)).IsColouring γ
    · rw [eq_monochrome hD hγ]
      exact hx
    · exact eq_zero_of_mem_colourLattice (stateVector_mem _) hγ
  · obtain ⟨e, he⟩ := exists_one_lt_thickness hD hr
    exact (Crossingless.subsingleton_stateSpace 1 ℤ e he).elim _ _

set_option maxHeartbeats 1000000 in
/-- The functional determines an extended chain of degree zero. -/
theorem monochromeFunctional_injective (hD : D.IsUncoloured) :
    Function.Injective (monochromeFunctional D (0 : Fin 1)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro v hv
  refine eq_zero_of_extendedPart fun r => funext fun γ => ?_
  by_cases hr : r.1 = orientedState D
  · obtain rfl : r = orientedIndex D := Subtype.ext hr
    by_cases hγ : (D.resolution (orientedState D)).IsColouring γ
    · rw [eq_monochrome hD hγ, ← monochromeFunctional_eq, hv]
      rfl
    · rw [eq_sum_colourPoint (extendedPart (orientedIndex D) v), map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun g _ => ?_
      rw [map_smul, Pi.smul_apply, resolutionCoordinates_colourPoint, if_neg, smul_zero]
      intro e
      subst e
      exact hγ (Finset.mem_filter.1 g.2).2
  · rw [eq_sum_colourPoint (extendedPart r v)]
    have : IsEmpty {γ // γ ∈ (D.resolution r.1).colourings 1} :=
      ⟨fun g => by simpa [colourings_eq_empty hD hr] using g.2⟩
    simp

/-- **The monochrome value determines a map of chains of degree zero.** -/
theorem eq_of_monochromeValue_eq (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    {f g : D.Chain 1 ℤ 0 →ₗ[SymPoly 1 ℤ] D'.Chain 1 ℤ 0}
    (h : monochromeValue hD (0 : Fin 1) f = monochromeValue hD 0 g) : f = g := by
  refine LinearMap.ext fun x => rootValue_injective hD' ?_
  have hx : (1 : RatFunInt 1) ⊗ₜ[SymPoly 1 ℤ] x =
      rootValue D (0 : Fin 1) x • monochromeCycle hD 0 :=
    monochromeFunctional_injective hD (by
      rw [map_smul, monochromeFunctional_monochromeCycle, monochromeFunctional_tmul, one_mul,
        smul_eq_mul, mul_one])
  have key : ∀ q : D.Chain 1 ℤ 0 →ₗ[SymPoly 1 ℤ] D'.Chain 1 ℤ 0,
      rootValue D' 0 (q x) = rootValue D 0 x * monochromeValue hD 0 q := fun q => by
    have e : extendedMap (RatFunInt 1) q ((1 : RatFunInt 1) ⊗ₜ[SymPoly 1 ℤ] x) =
        (1 : RatFunInt 1) ⊗ₜ[SymPoly 1 ℤ] q x := LinearMap.baseChange_tmul ..
    rw [hx, map_smul] at e
    rw [monochromeValue, ← smul_eq_mul, ← map_smul, e, monochromeFunctional_tmul, one_mul]
  rw [key, key, h]

/-- Chain maps of one family of maps have one map on homology, whatever their degrees. -/
theorem homologyMap_eq_of_toFun_eq {N : ℕ} (k : Type) [CommRing k] {d d' : ℤ}
    {F : GradedChainMap N D D' d} {G : GradedChainMap N D D' d'}
    (h : ∀ i, F.toFun i = G.toFun i) : F.homologyMap k = G.homologyMap k := by
  by_cases h0 : ∀ i, F.toFun i = 0
  · rw [F.homologyMap_eq_zero h0, G.homologyMap_eq_zero fun i => (h i).symm.trans (h0 i)]
  obtain rfl : d = d' := by
    obtain ⟨i, hi⟩ := not_forall.1 h0
    by_contra hne
    refine hi (LinearMap.ext fun x => ?_)
    have hx : x ∈ ⨆ j, D.chainPart N ℤ i j := by
      rw [DrawnDiagram.iSup_chainPart]
      exact Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem j x hx =>
      exact Submodule.disjoint_def.1
        ((D'.iSupIndep_chainPart N ℤ i).pairwiseDisjoint (i := j + d) (j := j + d')
          (fun e => hne (add_left_cancel e))) _ (F.shifts i j x hx)
          (by rw [h]; exact G.shifts i j x hx)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy]; simp
  obtain ⟨f, _, _⟩ := F
  obtain ⟨g, _, _⟩ := G
  obtain rfl : f = g := funext h
  rfl

/-- **The monochrome value determines the map on homology.** -/
theorem homologyMap_eq_of_monochromeValue_eq (k : Type) [CommRing k] {d d' : ℤ}
    (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    {F : GradedChainMap 1 D D' d} {G : GradedChainMap 1 D D' d'}
    (h : monochromeValue hD (0 : Fin 1) (F.toFun 0) = monochromeValue hD 0 (G.toFun 0)) :
    F.homologyMap k = G.homologyMap k := by
  refine homologyMap_eq_of_toFun_eq k fun i => ?_
  by_cases hi : i = 0
  · subst hi
    exact eq_of_monochromeValue_eq hD hD' h
  · have := subsingleton_chain_of_ne_zero hD hi
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]

end FloerLinks.OnePigment

end
