/-
Twisted tilde grid complexes under commutations and the symmetries of the torus.
-/
import Canon.Lemmas.Dowlin.CommuteEquiv
import Canon.Lemmas.FloerLinks.Detection.Twist.Gauge
import Canon.Lemmas.Grid.CommutationSignedMaps
import Canon.Lemmas.Grid.RectSymmetry
import Canon.Lemmas.Grid.Swap
import Canon.Lemmas.Grid.Transpose

/-!
# Twisted tilde complexes: commutations and symmetries

Whether a twisted tilde complex with given pairings is exact is unchanged by a commutation of two
adjacent columns and by a translation of the torus; the reflection in the diagonal inverts the
pairings.

## Main results

* `FloerLinks.Detection.twistedTildeVanishes_swap`,
  `FloerLinks.Detection.twistedTildeVanishes_finCycle`,
  `FloerLinks.Detection.twistedTildeVanishes_transpose`.
-/

open Finset Equiv Grid Grid.Diagram

namespace FloerLinks.Detection

variable {n n' l : ℕ} {k : Type*} [Field k] {G : Grid.Diagram n}

/-- Vanishing transfers along a transformation of twists that keeps exactness. -/
theorem twistedTildeVanishes_congr {G' : Grid.Diagram n'} {e : G.Component ≃ Fin l}
    {e' : G'.Component ≃ Fin l} {τ τ' : Fin l → k}
    (hτ : (∀ i, τ' i ≠ 0) → ∏ i, τ' i = 1 → (∀ i, τ i ≠ 0) ∧ ∏ i, τ i = 1)
    (h : ∀ w, IsTwist G w → (∀ i, twistPairing G (fun c => e (G.comp c)) w i = τ i) →
      ∃ (S : SignAssignment n) (S' : SignAssignment n') (w' : Fin n' × Fin n' → k), IsTwist G' w' ∧
        (∀ i, twistPairing G' (fun c => e' (G'.comp c)) w' i = τ' i) ∧
        (IsExactMap (weightedBoundary S w) ↔ IsExactMap (weightedBoundary S' w'))) :
    TwistedTildeVanishes G e τ ↔ TwistedTildeVanishes G' e' τ' := by
  constructor
  · rintro ⟨S₀, w, hw, hp, hx⟩
    obtain ⟨S, S', w', hw', hp', hiff⟩ := h w hw hp
    exact ⟨S', w', hw', hp', hiff.1 ((twistedTildeVanishes_iff hw hp S).1 ⟨S₀, w, hw, hp, hx⟩)⟩
  · intro hv
    obtain ⟨h0, h1⟩ := hτ hv.prod_eq_one.1 hv.prod_eq_one.2
    obtain ⟨w, hw, hp⟩ := exists_isTwist_pairing e h0 h1
    obtain ⟨S, S', w', hw', hp', hiff⟩ := h w hw hp
    exact ⟨S, w, hw, hp, hiff.2 (hv.isExactMap hw' hp' S')⟩

/-- Pairings along a bijection of the columns. -/
theorem twistPairing_map {G' : Grid.Diagram n} (σ : Fin n ≃ Fin n) {lab lab' : Fin n → Fin l}
    {w' : Fin n × Fin n → k} (hlab : ∀ c, lab' (σ c) = lab c) (i : Fin l) :
    twistPairing G' lab' w' i = ∏ c ∈ univ.filter (fun c => lab c = i), twistRatio G' w' (σ c) :=
  (prod_equiv σ (fun c => by simp [hlab]) fun c _ => rfl).symm

/-- A bijection of states and rectangles carries one count of rectangles to another, composed
with signs of the states. -/
theorem rectCount_domLCongr {A : Type*} [CommRing A] (ρ : EmptyRectB n ≃ EmptyRectB n)
    (ε : Perm (Fin n) ≃ Perm (Fin n)) (hsrc : ∀ r, (ρ r).src = ε r.src)
    (htgt : ∀ r, (ρ r).tgt = ε r.tgt) (S T : SignAssignment n) (f : Perm (Fin n) → ℤˣ)
    (c c' : EmptyRectB n → A)
    (h : ∀ r, (S.sign (ρ r) : ℤ) • c' (ρ r) = ((f r.src * T.sign r : ℤˣ) : ℤ) • c r)
    (v : Perm (Fin n) →₀ A) :
    rectCount S c' ((Finsupp.domLCongr ε : (Perm (Fin n) →₀ A) ≃ₗ[A] _) v) =
      (Finsupp.domLCongr ε : (Perm (Fin n) →₀ A) ≃ₗ[A] _) (rectCount T c (gaugeStates f v)) := by
  refine LinearMap.congr_fun
    (f := rectCount S c' ∘ₗ (Finsupp.domLCongr ε : (Perm (Fin n) →₀ A) ≃ₗ[A] _).toLinearMap)
    (g := (Finsupp.domLCongr ε : (Perm (Fin n) →₀ A) ≃ₗ[A] _).toLinearMap ∘ₗ
      (rectCount T c ∘ₗ gaugeStates f)) ?_ v
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
    Finsupp.domLCongr_single, gaugeStates_single, map_zsmul, rectCount_single, map_sum, smul_sum,
    smul_smul]
  refine (sum_equiv ρ (fun r => by simp [hsrc]) fun r hr => ?_).symm
  rw [← Units.val_mul, ← (mem_filter.1 hr).2, htgt, Finsupp.smul_single, Finsupp.smul_single, h]

/-- The weights of a rectangle after a renaming of the cells. -/
theorem cellWeight_map {A : Type*} [CommRing A] (π : Fin n × Fin n ≃ Fin n × Fin n)
    {w w' : Fin n × Fin n → A} (hw : ∀ p, w' (π p) = w p) {C C' : Fin n × Fin n → ℤ}
    (hC : ∀ p, C' (π p) = C p) : cellWeight w' C' = cellWeight w C := by
  rw [cellWeight, cellWeight, ← Equiv.prod_comp π]
  simp only [hw, hC]

/-- **Commutation of two adjacent columns.** -/
theorem twistedTildeVanishes_swap {G' : Grid.Diagram n} {i j : Fin n} (hij : (i : ℕ) + 1 = j)
    (harc : OnOneArc (G.O i) (G.X i) (G.O j) (G.X j)) (hO : G'.O = G.O * swap i j)
    (hX : G'.X = G.X * swap i j) (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ c, e' (G'.comp (swap i j c)) = e (G.comp c)) (τ : Fin l → k) :
    TwistedTildeVanishes G e τ ↔ TwistedTildeVanishes G' e' τ := by
  refine twistedTildeVanishes_congr (fun h0 h1 => ⟨h0, h1⟩) fun w hw hp => ?_
  obtain ⟨ra, rb, hab, hOj, hXj, hOi, hXi⟩ := harc.exists_cut
  obtain ⟨T⟩ := nonempty_signAssignment n
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have hu : IsUnit (hexWeight w i j ra rb) := by
    rw [isUnit_iff_ne_zero, hexWeight, cellWeight, prod_ne_zero_iff]
    rintro ⟨c, h⟩ -
    have hcomp := arcInd_compl hab h
    have hv : vAnnulus i j (c, h) = if c = i then 1 else 0 := by
      simp only [vAnnulus, InArc, Fin.lt_def, Fin.le_def]
      by_cases hci : c = i
      · rw [if_pos hci, if_pos (by rw [hci]; omega)]
      · have : (c : ℕ) ≠ i := fun e => hci (Fin.ext e)
        rw [if_neg hci, if_neg (by omega)]
    have hC : (vAnnulus i j + colShift i j rb ra) (c, h) =
        if c = i then arcInd ra rb h else if c = j then arcInd rb ra h else 0 := by
      rw [Pi.add_apply, hv]
      simp only [colShift]
      split_ifs with h1 h2 <;> first | exact absurd (h1.symm.trans h2) hne | linarith
    intro hz
    rcases eq_or_ne ((vAnnulus i j + colShift i j rb ra) (c, h)).toNat 0 with h0 | h0
    · rw [h0, pow_zero] at hz
      exact one_ne_zero hz
    refine h0 ?_
    have hm : h = G.O c ∨ h = G.X c := (hw (c, h)).1 (eq_zero_of_pow_eq_zero hz)
    rw [hC]
    rcases eq_or_ne c i with rfl | hci
    · rw [if_pos rfl]
      rcases hm with rfl | rfl
      · simp [arcInd, (inArc_compl hab).1 hOi]
      · simp [arcInd, (inArc_compl hab).1 hXi]
    rcases eq_or_ne c j with rfl | hcj
    · rw [if_neg hci, if_pos rfl]
      rcases hm with rfl | rfl
      · simp [arcInd, (inArc_compl hab.symm).1 hOj]
      · simp [arcInd, (inArc_compl hab.symm).1 hXj]
    · simp [hci, hcj]
  have hfill : ∀ p, fillWeight (swapWeight i j w) p = fillWeight w (swap i j p.1, p.2) :=
    fun p => rfl
  refine ⟨T, T, swapWeight i j w, fun p => ?_, fun a => ?_,
    isExactMap_of_homotopyEquivalence (weightedBoundarySwapEquiv hij hab hu)⟩
  · rw [hO, hX]
    exact hw (swap i j p.1, p.2)
  · rw [twistPairing_map (lab := fun c => e (G.comp c)) (swap i j) hee', ← hp a]
    refine prod_congr rfl fun c _ => ?_
    simp only [twistRatio, hfill, hO, Perm.mul_apply, swap_apply_self]
    rw [Equiv.prod_comp (swap i j) fun x => fillWeight w (x, G.O c)]

/-- **Cyclic permutations.** -/
theorem twistedTildeVanishes_finCycle {G' : Grid.Diagram n} (a b : Fin n)
    (hO : G'.O = finCycle a * G.O * finCycle b) (hX : G'.X = finCycle a * G.X * finCycle b)
    (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ c, e' (G'.comp c) = e (G.comp (finCycle b c))) (τ : Fin l → k) :
    TwistedTildeVanishes G e τ ↔ TwistedTildeVanishes G' e' τ := by
  refine twistedTildeVanishes_congr (fun h0 h1 => ⟨h0, h1⟩) fun w hw hp => ?_
  set α := finCycle a
  set γ := (finCycle b)⁻¹
  have hα : IsArcPreserving α := isArcPreserving_finCycle a
  have hγ : IsArcPreserving γ := (isArcPreserving_finCycle b).inv
  obtain ⟨S⟩ := nonempty_signAssignment n
  have hbγ : ∀ c, finCycle b (γ c) = c := fun c => (finCycle b).apply_symm_apply c
  let w' : Fin n × Fin n → k := fun p => w (γ⁻¹ p.1, α⁻¹ p.2)
  have hfill : ∀ p, fillWeight w' p = fillWeight w (γ⁻¹ p.1, α⁻¹ p.2) := fun p => rfl
  refine ⟨S.relabel hα hγ, S, w', fun p => ?_, fun i => ?_, ?_⟩
  · rw [show w' p = w (γ⁻¹ p.1, α⁻¹ p.2) from rfl, hw, hO, hX]
    simp [γ, Perm.inv_def, Equiv.symm_apply_eq, -finCycle_apply]
  · rw [twistPairing_map (lab := fun c => e (G.comp c)) γ
      (fun c => by rw [hee', hbγ]), ← hp i]
    refine prod_congr rfl fun c _ => ?_
    simp only [twistRatio, hfill, hO]
    rw [Equiv.prod_comp γ⁻¹ fun x => fillWeight w (x, α⁻¹ ((α * G.O * finCycle b) (γ c))),
      Equiv.prod_comp α⁻¹ fun y => fillWeight w (γ⁻¹ (γ c), y)]
    simp only [Perm.mul_apply, hbγ, Perm.inv_def, Equiv.symm_apply_apply]
  · refine (isExactMap_congr (Finsupp.domLCongr (R := k) (M := k)
      ((Equiv.mulLeft α).trans (Equiv.mulRight γ⁻¹))) fun v => ?_).symm
    refine (rectCount_domLCongr (EmptyRectB.relabelEquiv hα hγ) _ (fun r => ?_) (fun r => ?_) S
      (S.relabel hα hγ) (fun _ => 1) (fun r => cellWeight w r.rect.chain)
      (fun r => cellWeight w' r.rect.chain) (fun r => ?_) v).trans ?_
    · exact EmptyRectB.relabel_src hα hγ r
    · exact EmptyRectB.relabel_tgt hα hγ r
    · rw [one_mul]
      exact congrArg _ (cellWeight_map (γ.prodCongr α) (fun p => by simp [w', Perm.inv_def])
        fun p => EmptyRectB.relabel_chain hα hγ r p.1 p.2)
    · have h1 : gaugeStates (fun _ => 1) v = v := by
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add u v hu hv => rw [map_add, hu, hv]
        | single x c => simp [gaugeStates_single]
      rw [h1]
      rfl

/-- **Reflection in the diagonal**: the pairings are inverted. -/
theorem twistedTildeVanishes_transpose (e : G.Component ≃ Fin l)
    (eT : G.transpose.Component ≃ Fin l)
    (hee' : ∀ c, eT (G.transpose.comp (G.O c)) = e (G.comp c)) (τ : Fin l → k) :
    TwistedTildeVanishes G e τ ↔ TwistedTildeVanishes G.transpose eT fun i => (τ i)⁻¹ := by
  refine twistedTildeVanishes_congr
    (fun h0 h1 => ⟨fun i => by simpa using h0 i, by simpa [prod_inv_distrib] using h1⟩)
    fun w hw hp => ?_
  obtain ⟨S⟩ := nonempty_signAssignment n
  refine ⟨S.transpose, S, fun p => w (p.2, p.1), fun p => ?_, fun i => ?_, ?_⟩
  · rw [hw]
    exact or_congr (eq_comm.trans (Equiv.eq_symm_apply G.O).symm)
      (eq_comm.trans (Equiv.eq_symm_apply G.X).symm)
  · rw [twistPairing_map (lab := fun c => e (G.comp c)) G.O hee', ← hp i,
      twistPairing, ← prod_inv_distrib]
    refine prod_congr rfl fun c _ => ?_
    simp only [twistRatio, inv_div]
    rw [show G.transpose.O (G.O c) = c from G.O.symm_apply_apply c]
    rfl
  · have hD := isExactMap_comp_iff
      (D := weightedBoundary S.transpose w) signStates signStates_signStates
      (fun v => weightedBoundary_signStates S.transpose w v)
    refine hD.symm.trans (isExactMap_congr (Finsupp.domLCongr (R := k) (M := k)
      (Equiv.inv (Perm (Fin n)))) fun v => ?_).symm
    exact rectCount_domLCongr (Function.Involutive.toPerm EmptyRectB.transpose
        EmptyRectB.transpose_transpose) _ (fun r => rfl) (fun r => rfl) S S.transpose Perm.sign
      (fun r => cellWeight w r.rect.chain) _
      (fun r => by
        rw [show Perm.sign r.src * S.transpose.sign r = S.sign r.transpose from by
          rw [show S.transpose.sign r = Perm.sign r.src * S.sign r.transpose from rfl, ← mul_assoc,
            Int.units_mul_self, one_mul]]
        exact congrArg _ (cellWeight_map (Equiv.prodComm _ _) (fun p => rfl)
          fun p => EmptyRectB.transpose_chain r p.1 p.2)) v

end FloerLinks.Detection
