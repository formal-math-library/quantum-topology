/-
A map of odd degree from the complex of a curl to that of two circles.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CancellationDiagram
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComponentHomotopy
import Canon.Lemmas.LinkPoly.FoamEvaluation.CurlReduced
import Canon.Lemmas.LinkPoly.FoamEvaluation.OverlapZip

/-!
# A map of odd degree between two complexes

For `gl_2` the classes of a web have degrees of one parity, that of the number of circles.  So a
map from the chains of a curl to those of two circles that cross twice has odd degree.  There is
one that lowers the homological degree by one and is not zero between the two differentials.

* `GlFoam.StateSpace.exists_even_sub`: the parity of the degree of a class that is not zero.
* `GlFoam.OddHomotopy.capCup`: a resolution capped off and another one filled.
* `GlFoam.OddHomotopy.exists_odd_homotopy`: the map.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

/-- A class of degree `j` that is not zero: `j` differs by an even number from a degree in the
MOY evaluation. -/
theorem StateSpace.exists_even_sub {N : ℕ} {Γ : PlaneWeb} (hΓ : HasDualFamilies N Γ) {L : List ℤ}
    (hL : Γ.moyEvaluation N = (L.map LaurentPolynomial.T).sum) {j : ℤ} {x : StateSpace N ℚ Γ}
    (hx : x ∈ part N ℚ Γ j) (h0 : x ≠ 0) : ∃ m ∈ L, Even (j - m) := by
  classical
  obtain ⟨n, d, u, v, -, hv, hdet, hn⟩ := hΓ
  obtain ⟨b, hb⟩ : ∃ b, pairWith (v b) x ≠ 0 := by
    by_contra! hz
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine h0 ((Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_ker.2 ?_))
    have hrow : colourRow N z = 0 := (separates_of_det_ne_zero hdet hn).2 _ fun b => by
      rw [← foamPairing_colour, show foamPairing N ℚ Γ z (v b) = 0 from hz b, map_zero]
    refine LinearMap.ext fun g => symPolyMap_injective N ?_
    rw [foamPairing_colour, hrow, zero_dotProduct, LinearMap.zero_apply, map_zero]
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.2 fun h => hb (Subtype.ext h)
  have h2 := isSymDegree_pairWith (hv b) hx s hs
  refine ⟨d b, ?_, (s.degree : ℤ), by omega⟩
  by_contra hm
  have h1 : ∀ l : List ℤ, d b ∉ l →
      ((l.map LaurentPolynomial.T).sum : LaurentPolynomial ℤ).coeff (d b) = 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro h
      rw [List.mem_cons, not_or] at h
      simp only [List.map_cons, List.sum_cons, LaurentPolynomial.T, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finsupp.single_apply, ih h.2,
        if_neg (Ne.symm h.1), add_zero]
  have h3 := congrArg (fun p : LaurentPolynomial ℤ => p.coeff (d b)) (hL.symm.trans hn)
  simp only [h1 L hm, LaurentPolynomial.T, AddMonoidAlgebra.coeff_sum,
    AddMonoidAlgebra.coeff_single, Finset.sum_apply', Finsupp.single_apply, Finset.sum_boole] at h3
  have h4 : 0 < (Finset.univ.filter fun a => d a = d b).card := Finset.card_pos.2 ⟨b, by simp⟩
  omega

namespace OddHomotopy

open DrawnDiagram Witness ResolutionValues StateSpace

section CapCup

set_option synthInstance.maxHeartbeats 200000

variable (N : ℕ) {D E : DrawnDiagram} (r₀ : D.State) (t₀ : E.State)
  (G : FoamBetween (D.resolution r₀) PlaneWeb.empty)
  (F : FoamBetween PlaneWeb.empty (E.resolution t₀))

open Classical in
/-- The resolution `r₀` capped off by the foam `G`, and `t₀` filled by the foam `F`. -/
noncomputable def capCup (r : D.State) (t : E.State) :
    StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (E.resolution t) :=
  (Pi.single (M := fun r => StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] SymPoly N ℤ) r₀
      (pairingWith N ℤ G) r).smulRight
    (Pi.single (M := fun t => StateSpace N ℤ (E.resolution t)) t₀ (foamClass N ℤ F) t)

/-- Between these two resolutions it is the pairing with `G` times the class of `F`. -/
theorem capCup_self (x : StateSpace N ℤ (D.resolution r₀)) :
    capCup N r₀ t₀ G F r₀ t₀ x = pairingWith N ℤ G x • foamClass N ℤ F := by
  simp [capCup]

/-- Between others it is zero. -/
theorem capCup_eq_zero {r : D.State} {t : E.State} (h : r ≠ r₀ ∨ t ≠ t₀) :
    capCup N r₀ t₀ G F r t = 0 := by
  classical
  refine LinearMap.ext fun x => ?_
  rcases h with h | h
  · simp [capCup, Pi.single_eq_of_ne h]
  · simp [capCup, Pi.single_eq_of_ne h]

/-- Its degree on the chains. -/
theorem componentMap_capCup_mem (hG : G.toDecoratedFoam.IsHomogeneous)
    (hF : F.toDecoratedFoam.IsHomogeneous) (i i' j : ℤ) {x : D.Chain N ℤ i}
    (hx : x ∈ D.chainPart N ℤ i j) :
    componentMap (capCup N r₀ t₀ G F) i i' x ∈ E.chainPart N ℤ i' (j +
      (G.toDecoratedFoam.degree N + F.toDecoratedFoam.degree N +
        (E.stateShift N t₀ - D.stateShift N r₀))) := by
  rintro ⟨t, ht⟩ -
  rw [componentMap_apply]
  refine Submodule.sum_mem _ ?_
  rintro ⟨r, hr⟩ -
  by_cases h : r = r₀ ∧ t = t₀
  · obtain ⟨rfl, rfl⟩ := h
    rw [capCup_self]
    have hp : IsSymDegree (pairingWith N ℤ G (x ⟨r, hr⟩))
        (j - D.stateShift N r + G.toDecoratedFoam.degree N) := fun s hs =>
      two_mul_degree_eq_of_mem_part N ℤ (hx ⟨r, hr⟩ trivial) G hG
        (MvPolynomial.mem_support_iff.1 hs)
    rcases hp.eq_zero_or_isHomogeneous with h0 | ⟨m, hm, h0⟩
    · rw [h0, zero_smul]
      exact zero_mem _
    · have hc : foamClass N ℤ F ∈ part N ℤ (E.resolution t) (F.toDecoratedFoam.degree N) :=
        Submodule.subset_span ⟨1, 0, F, MvPolynomial.isHomogeneous_one _ _, hF, by simp, by simp⟩
      have h := smul_mem_part N ℤ h0 hc
      rwa [hm, show F.toDecoratedFoam.degree N +
          (j - D.stateShift N r + G.toDecoratedFoam.degree N) =
        j + (G.toDecoratedFoam.degree N + F.toDecoratedFoam.degree N +
          (E.stateShift N t - D.stateShift N r)) - E.stateShift N t by ring] at h
  · rw [capCup_eq_zero N r₀ t₀ G F (by tauto), LinearMap.zero_apply]
    exact zero_mem _

/-- Between the differentials: the values at the two steps. -/
theorem differential_capCup_differential {a b a' b' : ℤ}
    (r₁ : {r : D.State // D.stateDegree r = a}) (h₀ : D.stateDegree r₀ = b)
    (k₀ : E.stateDegree t₀ = a') (t₁ : {t : E.State // E.stateDegree t = b'})
    (x : StateSpace N ℤ (D.resolution r₁.1)) [DecidableEq {r : D.State // D.stateDegree r = a}] :
    E.differential N ℤ a' b' (componentMap (capCup N r₀ t₀ G F) b a'
        (D.differential N ℤ a b (Pi.single r₁ x))) t₁ =
      pairingWith N ℤ G (D.transition N ℤ r₁.1 r₀ x) •
        E.transition N ℤ t₀ t₁.1 (foamClass N ℤ F) := by
  rw [← componentMap_transition, ← componentMap_transition, componentMap_apply,
    Finset.sum_eq_single (⟨t₀, k₀⟩ : {t : E.State // E.stateDegree t = a'}), componentMap_apply,
    Finset.sum_eq_single (⟨r₀, h₀⟩ : {r : D.State // D.stateDegree r = b}), componentMap_apply,
    Finset.sum_eq_single r₁, Pi.single_eq_same, capCup_self, map_smul]
  · intro r _ hr
    rw [Pi.single_eq_of_ne hr, map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro r _ hr
    rw [capCup_eq_zero N r₀ t₀ G F (.inl fun h => hr (Subtype.ext h)), LinearMap.zero_apply]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro t _ ht
    rw [componentMap_apply, Finset.sum_eq_zero, map_zero]
    intro r _
    rw [capCup_eq_zero N r₀ t₀ G F (.inr fun h => ht (Subtype.ext h)), LinearMap.zero_apply]
  · exact fun h => absurd (Finset.mem_univ _) h

end CapCup

/-- A foam that acts by a map that is not zero over `ℚ` has a closure by homogeneous foams `F`
below and `G` above whose value is not zero over `ℤ`.  Their degrees differ by even numbers from
degrees in the MOY evaluations. -/
theorem exists_closure {N : ℕ} {Γ Γ' : PlaneWeb} (hΓ : HasDualFamilies N Γ)
    (hΓ' : HasDualFamilies N Γ') {L L' : List ℤ}
    (hL : Γ.moyEvaluation N = (L.map LaurentPolynomial.T).sum)
    (hL' : Γ'.moyEvaluation N = (L'.map LaurentPolynomial.T).sum) {W : FoamBetween Γ Γ'}
    (hW : W.toDecoratedFoam.IsHomogeneous) (h : foamMap N ℚ W ≠ 0) :
    ∃ (F : FoamBetween PlaneWeb.empty Γ) (G : FoamBetween Γ' PlaneWeb.empty),
      F.toDecoratedFoam.IsHomogeneous ∧ G.toDecoratedFoam.IsHomogeneous ∧
      pairingWith N ℤ G (foamMap N ℤ W (foamClass N ℤ F)) ≠ 0 ∧
      (∃ m ∈ L, Even (F.toDecoratedFoam.degree N - m)) ∧
      ∃ m ∈ L', Even (G.toDecoratedFoam.degree N - m) := by
  obtain ⟨F, hF, h0⟩ := exists_homogeneous_ne_zero ℚ h
  obtain ⟨G, hG, h1⟩ : ∃ G : FoamBetween Γ' PlaneWeb.empty, G.toDecoratedFoam.IsHomogeneous ∧
      pairingWith N ℚ G (foamMap N ℚ W (foamClass N ℚ F)) ≠ 0 := by
    by_contra! hG
    exact h0 (eq_zero_of_pairingWith_homogeneous N ℚ hG)
  have hc : foamClass N ℚ F ∈ part N ℚ Γ (F.toDecoratedFoam.degree N) :=
    Submodule.subset_span ⟨1, 0, F, MvPolynomial.isHomogeneous_one _ _, hF, by simp, by simp⟩
  have hc' := foamMap_mem_part N ℚ W hW hc
  refine ⟨F, G, hF, hG, fun h2 => h1 ?_, exists_even_sub hΓ hL hc fun e => h0 (by rw [e, map_zero]),
    ?_⟩
  · rw [foamMap_foamClass, pairingWith_foamClass] at h2 ⊢
    have h3 : (((F.stack W).stack G).toDecoratedFoam.integralValue N).1 = 0 :=
      MvPolynomial.map_injective (Int.castRingHom ℤ) Int.cast_injective
        ((congrArg Subtype.val h2).trans (map_zero _).symm)
    exact Subtype.ext ((congrArg (MvPolynomial.map (Int.castRingHom ℚ)) h3).trans (map_zero _))
  · obtain ⟨m, hm, e⟩ := exists_even_sub hΓ' hL' hc' h0
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.2 fun h => h1 (Subtype.ext h)
    have h2 := two_mul_degree_eq_of_mem_part N ℚ hc' G hG (MvPolynomial.mem_support_iff.1 hs)
    refine ⟨m, hm, ?_⟩
    obtain ⟨a, ha⟩ := e
    exact ⟨s.degree - a - m, by omega⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
/-- **A homotopy of odd degree.**  For `gl_2` some map from the chains of a curl to those of two
circles that cross twice has odd degree, and twice its composite with the two differentials is not
zero. -/
theorem exists_odd_homotopy : ∃ (d : ℤ)
    (h : ∀ i i', (curl true 1 one_pos).Chain 2 ℤ i →ₗ[SymPoly 2 ℤ]
      (twoCircles false 1 1 one_pos one_pos).Chain 2 ℤ i')
    (x : (curl true 1 one_pos).Chain 2 ℤ (-1)),
    Odd d ∧
    (∀ i i' j, ∀ x ∈ (curl true 1 one_pos).chainPart 2 ℤ i j,
      h i i' x ∈ (twoCircles false 1 1 one_pos one_pos).chainPart 2 ℤ i' (j + d)) ∧
    (2 : ℤ) • (twoCircles false 1 1 one_pos one_pos).differential 2 ℤ (-1) 0
      (h 0 (-1) ((curl true 1 one_pos).differential 2 ℤ (-1) 0 x)) ≠ 0 := by
  classical
  let D := curl true 1 one_pos
  let E := twoCircles false 1 1 one_pos one_pos
  have fam : ∀ (D : DrawnDiagram) (s : D.State), HasDualFamilies 2 (D.resolution s) := fun D =>
    D.hasDualFamilies_resolution_of_moves 2 (isTraceInvariant_hasDualFamilies 2)
      (Brick.brickMoves_hasDualFamilies 2)
  -- the step at the curl
  let r₁ : D.State := fun c => ⟨1, by simp [D, leftColour, rightColour]⟩
  let r₀ : D.State := fun c => ⟨0, by simp [D, leftColour, rightColour]⟩
  have hpD : D.IsPositive (0 : Fin 1) := by simp [D, DrawnDiagram.IsPositive, det2]
  have hD : D.IsStepAt (0 : Fin 1) r₁ r₀ :=
    ⟨fun c hc => absurd (Subsingleton.elim (α := Fin 1) c 0) hc, by rw [if_pos hpD]⟩
  -- the step at the second crossing of the circles
  have hc : ∀ c : Fin 2, min (E.leftColour c) (E.rightColour c) + 1 = 2 := fun c => by
    fin_cases c <;> simp [E, pair_colours]
  let t₀ : E.State := fun c => ⟨![1, 0] (c : Fin 2), by fin_cases c <;> simp [E, pair_colours]⟩
  let t₁ : E.State := fun c => ⟨1, by have := hc c; omega⟩
  have hpE : ¬ E.IsPositive (1 : Fin 2) := by simp [E, pair_positive]
  have hE : E.IsStepAt (1 : Fin 2) t₀ t₁ := by
    refine ⟨fun d hd => ?_, ?_⟩
    · fin_cases d
      · rfl
      · exact absurd rfl hd
    · rw [if_neg hpE]
      rfl
  obtain ⟨F, G, -, hG, hne, -, m, hm, em⟩ := exists_closure (fam D r₁) (fam D r₀)
    (curl_thick r₁ rfl) (curl_smoothing r₀ rfl) (W := D.stepFoam hD)
    (by rw [stepFoam, dif_pos hpD]; exact isHomogeneous_membrane _)
    (by rw [stepFoam, dif_pos hpD]; exact CurlZip.foamMap_membrane_ne_zero rfl rfl _)
  obtain ⟨F', G', hF', -, hne', ⟨n, hn, en⟩, -⟩ := exists_closure (fam E t₀) (fam E t₁)
    (pair_thick_first t₀ (funext fun c => by fin_cases c <;> rfl))
    (pair_thick_both t₁ (funext fun c => by fin_cases c <;> rfl)) (W := E.stepFoam hE)
    (by rw [stepFoam, dif_neg hpE]; exact isHomogeneous_membrane _)
    (by
      rw [stepFoam, dif_neg hpE]
      exact OverlapZip.foamMap_membrane_ne_zero (funext fun c => by fin_cases c <;> rfl)
        (funext fun c => by fin_cases c <;> rfl) _)
  have sum1 : ∀ f : Fin D.numCrossings → ℤ, ∑ c, f c = f (0 : Fin 1) := fun f =>
    Fintype.sum_subsingleton (ι := Fin 1) f 0
  have sgn : D.crossingSign (0 : Fin 1) = 1 := if_pos hpD
  have sD : D.stateShift 2 r₀ = 1 := by
    rw [stateShift, sum1, sgn]
    simp [baseShift, D, r₀, leftColour, rightColour]
  have sE : E.stateShift 2 t₀ = 1 := by
    simp [stateShift, baseShift, crossingSign, E, t₀, Fin.sum_univ_two, pair_positive, pair_colours]
  have dr₁ : D.stateDegree r₁ = -1 := by
    rw [stateDegree, sum1, sgn]
    rfl
  have dr₀ : D.stateDegree r₀ = 0 := by
    rw [stateDegree, sum1, sgn]
    rfl
  have dt₀ : E.stateDegree t₀ = -1 := by
    simp [stateDegree, crossingSign, E, t₀, Fin.sum_univ_two, pair_positive]
  have dt₁ : E.stateDegree t₁ = 0 := by
    simp [stateDegree, crossingSign, E, t₁, Fin.sum_univ_two, pair_positive]
  refine ⟨_, fun i i' => componentMap (capCup 2 r₀ t₀ G F') i i',
    Pi.single ⟨r₁, dr₁⟩ (foamClass 2 ℤ F), ?_,
    fun i i' j x hx => componentMap_capCup_mem 2 r₀ t₀ G F' hG hF' i i' j hx, fun h => ?_⟩
  · rw [sD, sE, sub_self, add_zero]
    refine Even.add_odd ?_ ?_
    · have : Even m := by fin_cases hm <;> decide
      simpa using em.add this
    · have : Odd n := by fin_cases hn <;> decide
      simpa using en.add_odd this
  · have e := congrFun h ⟨t₁, dt₁⟩
    rw [Pi.smul_apply, differential_capCup_differential 2 r₀ t₀ G F' ⟨r₁, dr₁⟩ dr₀ dt₀ ⟨t₁, dt₁⟩,
      transition_of_step 2 ℤ hD, transition_of_step 2 ℤ hE] at e
    have e' := congrArg (pairingWith 2 ℤ G') e
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, map_smul, map_zsmul, map_zsmul,
      Pi.zero_apply, map_zero] at e'
    exact smul_ne_zero two_ne_zero (smul_ne_zero (smul_ne_zero (Units.ne_zero _) hne)
      (smul_ne_zero (Units.ne_zero _) hne')) e'

end OddHomotopy

end GlFoam
