/-
The side vectors of a decoration with given shapes.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.DecorationOfShape
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.LoopFlux

/-!
# The Euclidean structure of the cusps

The shapes of a decoration are the ratios of its side vectors.  So they fix the side vectors up
to a factor on every cusp, and for shapes in the upper half plane the triangles are positively
oriented.  The signed area is the pairing with the conjugate, which is zero on exact fluxes; so
on every cusp some loop has a non-zero translation.

## Main results

* `TuraevViro.GluedTetrahedra.Decoration.exists_sideVec_eq_smul`: proportional side vectors.
* `TuraevViro.GluedTetrahedra.Decoration.exists_offsets`: the cusps modulo their translations.
* `TuraevViro.GluedTetrahedra.Decoration.exists_translation_ne_zero`: such a loop.
-/

noncomputable section

open Finset Equiv Hyperbolic Hyperbolic.Spinor
open UpperHalfSpace (edgeParameters)

namespace TuraevViro.GluedTetrahedra.Decoration

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (D : T.Decoration)
  {z : T.Tet → ℂ}

theorem edgeParameters_eq (hz : ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2)) (t : T.Tet)
    (j : Fin 3) :
    edgeParameters (z t) j = -(D.pairProd t (j + 1) / D.pairProd t (j + 2)) := by
  have hs : D.pairProd t 0 + D.pairProd t 1 + D.pairProd t 2 = 0 := by
    simp only [pairProd, w, omega, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hne : ∀ j, D.pairProd t j ≠ 0 := fun j => by
    fin_cases j <;> exact mul_ne_zero (D.w_ne t (by decide)) (D.w_ne t (by decide))
  have h0 := hne 0; have h1 := hne 1; have h2 := hne 2
  fin_cases j
  · exact hz t
  · show 1 / (1 - z t) = -(D.pairProd t 2 / D.pairProd t 0)
    rw [show 1 - z t = -(D.pairProd t 0 / D.pairProd t 2) by
      rw [hz t]; field_simp; linear_combination hs]
    field_simp
  · show 1 - 1 / z t = -(D.pairProd t 0 / D.pairProd t 1)
    rw [hz t]
    field_simp
    linear_combination hs

theorem shift_cases : ∀ π : Perm (Fin 4),
    let j := (leadingEdge π).parameterIndex
    let j₂ := (leadingEdge (π * (swap 1 2 * swap 2 3))).parameterIndex
    let j₃ := (leadingEdge (π * (swap 2 3 * swap 1 2))).parameterIndex
    (Perm.sign π = 1 → j₂ = j + 1 ∧ j₃ = j + 2) ∧ (Perm.sign π = -1 → j₂ = j + 2 ∧ j₃ = j + 1) := by
  decide +kernel

/-- **The shapes are the ratios of the sides.** -/
theorem sideLen_shape (hz : ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2)) (t : T.Tet)
    (π : Perm (Fin 4)) :
    D.sideLen t (π 0) (π 1) (π 2) =
      edgeParameters (z t) (leadingEdge π).parameterIndex ^ (-(Perm.sign π : ℤ)) *
        D.sideLen t (π 0) (π 1) (π 3) := by
  have hne : ∀ j, D.pairProd t j ≠ 0 := fun j => by
    fin_cases j <;> exact mul_ne_zero (D.w_ne t (by decide)) (D.w_ne t (by decide))
  have e2 := D.sign_mul_pairProd t (π * (swap 1 2 * swap 2 3))
  have e3 := D.sign_mul_pairProd t (π * (swap 2 3 * swap 1 2))
  simp only [Perm.mul_apply, Perm.sign_mul,
    show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 0 by decide,
    show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2 by decide,
    show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3 by decide,
    show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 1 by decide,
    show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 0 = 0 by decide,
    show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 1 = 3 by decide,
    show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 2 = 1 by decide,
    show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 3 = 2 by decide,
    Perm.sign_swap (show (1 : Fin 4) ≠ 2 by decide),
    Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide), mul_neg, mul_one, neg_neg] at e2 e3
  have hi : ∀ {i j : Fin 4}, i ≠ j → π i ≠ π j := fun h => π.injective.ne h
  have n01 := D.w_ne t (hi (show (0 : Fin 4) ≠ 1 by decide))
  have n02 := D.w_ne t (hi (show (0 : Fin 4) ≠ 2 by decide))
  have n03 := D.w_ne t (hi (show (0 : Fin 4) ≠ 3 by decide))
  have n12 := D.w_ne t (hi (show (1 : Fin 4) ≠ 2 by decide))
  have n13 := D.w_ne t (hi (show (1 : Fin 4) ≠ 3 by decide))
  rw [D.w_swap t (π 1) (π 3)] at e2
  rw [edgeParameters_eq D hz]
  obtain ⟨he, ho⟩ := shift_cases π
  simp only [sideLen]
  rcases Int.units_eq_one_or (Perm.sign π) with h | h
  · obtain ⟨a, b⟩ := he h
    rw [a, h] at e2
    rw [b, h] at e3
    simp only [Units.val_one, Int.cast_one, one_mul] at e2 e3
    rw [h, e2, e3, Units.val_one, zpow_neg, zpow_one]
    field_simp
  · obtain ⟨a, b⟩ := ho h
    rw [a, h] at e2
    rw [b, h] at e3
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at e2 e3
    rw [h, show D.pairProd t ((leadingEdge π).parameterIndex + 1) =
        -(D.w t (π 0) (π 3) * D.w t (π 1) (π 2)) by linear_combination -e3,
      show D.pairProd t ((leadingEdge π).parameterIndex + 2) =
        -(D.w t (π 0) (π 2) * -D.w t (π 1) (π 3)) by linear_combination -e2]
    simp only [Units.val_neg, Units.val_one, neg_neg, zpow_one]
    field_simp

theorem edgeParameters_ne_zero {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) (j : Fin 3) :
    edgeParameters w j ≠ 0 := by
  fin_cases j <;> simp [edgeParameters, h0, sub_ne_zero, h1, Ne.symm h1]

/-- Two neighbouring side vectors of an even ordering. -/
theorem sideVec_ratio (hz : ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2)) (t : T.Tet)
    {π : Perm (Fin 4)} (hπ : Perm.sign π = 1) :
    D.sideVec t (π 0) (π 2) * (1 - edgeParameters (z t) (leadingEdge π).parameterIndex) =
      edgeParameters (z t) (leadingEdge π).parameterIndex * D.sideVec t (π 0) (π 1) := by
  have h2 := D.sideVec_of_even t (even_cycle π hπ).1
  simp only [Perm.mul_apply, show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 0 by decide,
    show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2 by decide,
    show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3 by decide,
    show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 1 by decide] at h2
  have hne : ∀ {i : Fin 4}, (0 : Fin 4) ≠ i → π 0 ≠ π i := fun h => π.injective.ne h
  have e := D.sideLen_shape hz t π
  have hp : edgeParameters (z t) (leadingEdge π).parameterIndex ≠ 0 := by
    rw [edgeParameters_eq D hz]
    have hne' : ∀ j, D.pairProd t j ≠ 0 := fun j => by
      fin_cases j <;> exact mul_ne_zero (D.w_ne t (by decide)) (D.w_ne t (by decide))
    exact neg_ne_zero.2 (div_ne_zero (hne' _) (hne' _))
  rw [hπ, Units.val_one, zpow_neg, zpow_one] at e
  have hs := D.sideLen_add t (hne (i := 3) (by decide)) (hne (i := 1) (by decide))
    (hne (i := 2) (by decide))
  rw [h2, D.sideVec_of_even t hπ, ← hs, e, D.sideLen_swap t _ (π 1) (π 3)]
  field_simp
  ring

/-- Fluxes with the same shapes that agree on one side of a triangle agree on the others. -/
theorem sideVec_eq_on_triangle (D' : T.Decoration)
    (hz : ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2))
    (hz' : ∀ t, z t = -(D'.pairProd t 1 / D'.pairProd t 2)) (h1 : ∀ t j, edgeParameters (z t) j ≠ 1)
    {κ : ℂ} (t : T.Tet) {a b : Fin 4} (hab : a ≠ b)
    (h : D'.sideVec t a b = κ * D.sideVec t a b) (c : Fin 4) :
    D'.sideVec t a c = κ * D.sideVec t a c := by
  obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
  have e2 : D'.sideVec t (π 0) (π 2) = κ * D.sideVec t (π 0) (π 2) := by
    have r := D.sideVec_ratio hz t hπ
    have r' := D'.sideVec_ratio hz' t hπ
    rw [h] at r'
    exact mul_right_cancel₀ (sub_ne_zero.2 (h1 _ _).symm) (by linear_combination r' - κ * r)
  obtain ⟨i, rfl⟩ := π.surjective c
  fin_cases i
  · simp [sideVec_self]
  · exact h
  · exact e2
  · have s := sum_eq_cyclic π (fun c => D.sideVec t (π 0) c) (D.sideVec_self t _)
    have s' := sum_eq_cyclic π (fun c => D'.sideVec t (π 0) c) (D'.sideVec_self t _)
    rw [D.sum_sideVec] at s
    rw [D'.sum_sideVec] at s'
    show D'.sideVec t (π 0) (π 3) = κ * D.sideVec t (π 0) (π 3)
    linear_combination -s' + κ * s - h - e2

theorem sideVec_ne_zero (t : T.Tet) {a b : Fin 4} (hab : a ≠ b) : D.sideVec t a b ≠ 0 := by
  obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
  rw [D.sideVec_of_even t hπ]
  exact div_ne_zero (D.w_ne t (π.injective.ne (by decide)))
    (mul_ne_zero (D.w_ne t (π.injective.ne (by decide))) (D.w_ne t (π.injective.ne (by decide))))

/-- **Decorations with the same shapes have proportional side vectors on each cusp.** -/
theorem exists_sideVec_eq_smul (D' : T.Decoration) (hO : T.IsOrientedIdeal)
    (hz : ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2))
    (hz' : ∀ t, z t = -(D'.pairProd t 1 / D'.pairProd t 2)) (h1 : ∀ t j, edgeParameters (z t) j ≠ 1)
    (h : T.Cusp) :
    ∃ κ : ℂ, κ ≠ 0 ∧
      ∀ t a, T.cuspAt t a = h → ∀ b, D'.sideVec t a b = κ * D.sideVec t a b := by
  obtain ⟨x₀⟩ := nonempty_cuspTriangle h
  have hex : ∀ a : Fin 4, a ≠ a + 1 := by decide
  have n := D.sideVec_ne_zero x₀.1.1 (hex x₀.1.2)
  refine ⟨D'.sideVec x₀.1.1 x₀.1.2 (x₀.1.2 + 1) / D.sideVec x₀.1.1 x₀.1.2 (x₀.1.2 + 1),
    div_ne_zero (D'.sideVec_ne_zero _ (hex _)) n, fun t a hta b => ?_⟩
  refine forall_cuspTriangle_of_step (P := fun x => ∀ b, D'.sideVec x.1 x.2 b =
    D'.sideVec x₀.1.1 x₀.1.2 (x₀.1.2 + 1) / D.sideVec x₀.1.1 x₀.1.2 (x₀.1.2 + 1) *
      D.sideVec x.1 x.2 b) (fun f a ha _ => ?_) x₀
    (fun b => D.sideVec_eq_on_triangle D' hz hz' h1 _ (hex _) (by field_simp) b) ⟨(t, a), hta⟩ b
  have hb : T.perm f a ≠ (T.side (f, true)).2 := T.perm_apex f ▸ (T.perm f).injective.ne ha
  have g := D.sideVec_glue hO (T.side (f, false)).1 ha
  have g' := D'.sideVec_glue hO (T.side (f, false)).1 ha
  rw [neighbourSide_side_false, gluingPerm_side_false] at g g'
  constructor
  · intro H b
    exact D.sideVec_eq_on_triangle D' hz hz' h1 _ hb (by rw [g, g', H]; ring) b
  · intro H b
    refine D.sideVec_eq_on_triangle D' hz hz' h1 _ ha ?_ b
    have := H (T.side (f, true)).2
    rw [g, g'] at this
    linear_combination -this

theorem im_edgeParameters_pos {w : ℂ} (hw : 0 < w.im) (j : Fin 3) :
    0 < (edgeParameters w j).im := by
  have hn : 0 < Complex.normSq w := Complex.normSq_pos.2 fun h => by simp [h] at hw
  have hn' : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.2 fun h => by
    have := congrArg Complex.im h
    simp at this
    exact hw.ne' this
  fin_cases j
  · exact hw
  · simp [edgeParameters, Complex.inv_im]
    positivity
  · simp [edgeParameters, Complex.inv_im, neg_div]
    positivity

/-- The half-sum of the potentials of the corners at the side opposite to `b`. -/
def sideMid (t : T.Tet) (a b : Fin 4) : ℂ :=
  (∑ c ∈ (univ.erase a).erase b, D.sideLen t a c (a + 1)) / 2

open Classical in
/-- **Offsets of the triangles of a cusp**: modulo a group with the translations of all its
loops the potentials of the sides, moved by offsets, agree at glued corners. -/
theorem exists_offsets (hI : ∀ t a, T.ideal t a) (h : T.Cusp) (Λ : AddSubgroup ℂ)
    (hΛ : ∀ L : T.CuspLoop, T.cuspAt (L.step 0).1 ((L.step 0).2 0) = h →
      T.cuspPairing D.sideVec (T.complexFlux (loopFlux L)) ∈ Λ) :
    ∃ o : T.Tet → Fin 4 → ℂ, ∀ t a b c, a ≠ b → c ≠ b → a ≠ c → T.cuspAt t a = h →
      o (T.neighbourSide t b).1 (T.gluingPerm t b a) +
          D.sideLen (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.gluingPerm t b c)
            (T.gluingPerm t b a + 1) -
        (o t a + D.sideLen t a c (a + 1)) ∈ Λ := by
  have hex : ∀ a : Fin 4, a ≠ a + 1 := by decide
  have herase : ∀ π : Perm (Fin 4), (univ.erase (π 0)).erase (π 3) = {π 1, π 2} ∧
      (univ.erase (π 0)).erase (π 2) = {π 1, π 3} := by decide +kernel
  let src : T.CuspDart → T.Tet × Fin 4 := fun d => (d.1.1, d.1.2.1)
  let step : T.CuspDart → ℂ := fun d =>
    D.sideMid d.1.1 d.1.2.1 d.1.2.2 -
      D.sideMid (CuspDart.rev d).1.1 (CuspDart.rev d).1.2.1 (CuspDart.rev d).1.2.2
  let μ : T.CuspDart → Multiplicative (ℂ ⧸ Λ) := fun d => Multiplicative.ofAdd
    (if T.cuspAt d.1.1 d.1.2.1 = h then (step d : ℂ ⧸ Λ) else 0)
  have hcusp : ∀ d : T.CuspDart,
      T.cuspAt (CuspDart.rev d).1.1 (CuspDart.rev d).1.2.1 = T.cuspAt d.1.1 d.1.2.1 :=
    fun d => T.cuspAt_neighbourSide d.2
  obtain ⟨p, hp⟩ := Combinatorics.exists_dartPotential (src := src) CuspDart.rev_rev CuspDart.rev_ne
    (μ := μ) (fun d => by
      simp only [μ, hcusp, step, CuspDart.rev_rev d, ← ofAdd_neg]
      split_ifs
      · rw [← QuotientAddGroup.mk_neg, neg_sub]
      · rw [neg_zero]) (fun n d hsrc hred => by
      let L : T.CuspLoop := cuspDartLoop hI d hsrc hred
      let π : Fin (n + 1) → Perm (Fin 4) := fun i => (exists_perm_cuspDart hsrc hred i).choose
      have hπ := fun i => (exists_perm_cuspDart hsrc hred i).choose_spec
      have h0 : ∀ i, π i 0 = (d i).1.2.1 := fun i => (hπ i).1
      have h2 : ∀ i, π i 2 = (CuspDart.rev (d (i - 1))).1.2.2 := fun i => (hπ i).2.1
      have h3 : ∀ i, π i 3 = (d i).1.2.2 := fun i => (hπ i).2.2
      have hk : ∀ i, T.cuspAt (d i).1.1 (d i).1.2.1 =
          T.cuspAt (L.step 0).1 ((L.step 0).2 0) := fun i => by
        rw [← h0]; exact cuspAt_step L i
      simp only [μ, ← ofAdd_sum, ofAdd_eq_one, hk]
      split_ifs with hh
      · rw [← QuotientAddGroup.mk_sum, QuotientAddGroup.eq_zero_iff]
        have hL := hΛ L hh
        rw [cuspPairing_sideVec_loopFlux] at hL
        replace hL : (∑ i, D.sideLen (d i).1.1 (π i 0) (π i 2) (π i 3)) / 2 ∈ Λ := hL
        have hmid : ∀ i, D.sideMid (CuspDart.rev (d i)).1.1 (CuspDart.rev (d i)).1.2.1
            (CuspDart.rev (d i)).1.2.2 = D.sideMid (d (i + 1)).1.1 (π (i + 1) 0) (π (i + 1) 2) := by
          intro i
          have hs := hsrc i
          rw [h0 (i + 1), (h2 (i + 1)).trans
            (congrArg (fun j => (CuspDart.rev (d j)).1.2.2) (add_sub_cancel_right i 1))]
          obtain ⟨e1, e2⟩ := Prod.mk.inj hs
          rw [e1, e2]
        have hsum := Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1)))
          (fun i => D.sideMid (d i).1.1 (π i 0) (π i 2))
        simp only [Equiv.coe_addRight] at hsum
        simp only [step]
        rw [sum_sub_distrib, sum_congr rfl fun i _ => hmid i, hsum, ← sum_sub_distrib]
        have hstep : ∀ i, D.sideMid (d i).1.1 (d i).1.2.1 (d i).1.2.2 -
            D.sideMid (d i).1.1 (π i 0) (π i 2) =
              D.sideLen (d i).1.1 (π i 0) (π i 2) (π i 3) / 2 := by
          intro i
          rw [← h3, ← h0]
          have hi : ∀ {k : Fin 4}, (0 : Fin 4) ≠ k → π i 0 ≠ π i k := fun h => (π i).injective.ne h
          simp only [sideMid, (herase (π i)).1, (herase (π i)).2]
          rw [sum_pair ((π i).injective.ne (by decide)), sum_pair ((π i).injective.ne (by decide))]
          have := D.sideLen_add (d i).1.1 (hi (k := 2) (by decide)) (hi (k := 3) (by decide))
            (hex _)
          linear_combination -this / 2
        rwa [sum_congr rfl fun i _ => hstep i, ← sum_div]
      · simp)
  refine ⟨fun t a => (Multiplicative.toAdd (p (t, a))).out, fun t a b c hab hcb hac hh => ?_⟩
  have e := congrArg Multiplicative.toAdd (hp ⟨(t, a, b), hab⟩)
  simp only [μ, src, CuspDart.rev, hh, if_true, toAdd_mul, toAdd_ofAdd] at e
  refine (QuotientAddGroup.eq_zero_iff _).1 ?_
  simp only [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, QuotientAddGroup.out_eq', e]
  have key : step ⟨(t, a, b), hab⟩ + D.sideLen (T.neighbourSide t b).1 (T.gluingPerm t b a)
      (T.gluingPerm t b c) (T.gluingPerm t b a + 1) = D.sideLen t a c (a + 1) := by
    obtain ⟨π, hπ0, hπ1, hπ3⟩ := exists_perm_dart a c b hac hab hcb
    simp only [step, CuspDart.rev]
    set σ := T.gluingPerm t b with hσ
    have hset : ((univ.erase (σ a)).erase (T.neighbourSide t b).2) =
        ((univ.erase a).erase b).map σ.toEmbedding := by
      simp [hσ, Finset.map_erase, gluingPerm_apply_self]
    simp only [sideMid, hset, Finset.sum_map, Equiv.coe_toEmbedding]
    obtain ⟨x, hx, hxa, hxb⟩ : ∃ x, (univ.erase a).erase b = {c, x} ∧ x ≠ a ∧ x ≠ b :=
      ⟨π 1, by rw [← hπ0, ← hπ3, (herase π).1, hπ1, pair_comm], hπ0 ▸ π.injective.ne (by decide),
        hπ3 ▸ π.injective.ne (by decide)⟩
    have hcx : c ≠ x := by
      have h2 : ((univ.erase a).erase b).card = 2 := by
        simp [card_erase_of_mem, hab.symm]
      rintro rfl
      simp [hx] at h2
    rw [hx, sum_pair hcx, sum_pair hcx]
    have n1 := σ.injective.ne hac
    have n2 := σ.injective.ne hxa.symm
    have g := D.sideLen_glue t hab hcb hxb
    have a1 := D.sideLen_add t hac hxa.symm (hex a)
    have a2 := D.sideLen_add (T.neighbourSide t b).1 n1 n2 (hex (σ a))
    linear_combination a1 / 2 - a2 / 2 + g / 2
  rw [← key, QuotientAddGroup.mk_add]
  abel

open Classical in
/-- **Some loop on every cusp has a non-zero translation**, for shapes with positive imaginary
parts. -/
theorem exists_translation_ne_zero (hO : T.IsOrientedIdeal)
    (hz : ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2)) (him : ∀ t, 0 < (z t).im) (h : T.Cusp) :
    ∃ L : T.CuspLoop, T.cuspAt (L.step 0).1 ((L.step 0).2 0) = h ∧
      T.cuspPairing D.sideVec (T.complexFlux (loopFlux L)) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hex : ∀ a : Fin 4, a ≠ a + 1 := by decide
  obtain ⟨o, ho⟩ := D.exists_offsets hO.1 h ⊥ fun L hL => AddSubgroup.mem_bot.2 (hall L hL)
  obtain ⟨u, hu⟩ := exists_lift_cuspVertex (T := T) (fun x : T.Corner =>
      if T.cuspAt x.1.1 x.1.2.1 = h then
        o x.1.1 x.1.2.1 + D.sideLen x.1.1 x.1.2.1 x.1.2.2 (x.1.2.1 + 1) else 0)
    fun t b a c hac hab hcb => by
      simp only [T.cuspAt_neighbourSide (t := t) hab]
      split_ifs with hh
      · exact (sub_eq_zero.1 (AddSubgroup.mem_bot.1 (ho t a b c hab hcb hac hh))).symm
      · rfl
  -- the pairing of the side vectors with their conjugates vanishes
  let φ : T.Tet → Fin 4 → Fin 4 → ℂ := fun t a b =>
    if T.cuspAt t a = h then D.sideVec t a b else 0
  let ψ : T.Tet → Fin 4 → Fin 4 → ℂ := fun t a b => starRingEnd ℂ (φ t a b)
  have hψ : T.IsCuspCycle ψ := by
    refine ⟨fun t a => by simp [ψ, φ, sideVec_self], fun t a b hab => ?_, fun t a => ?_⟩
    · simp only [ψ, φ, T.cuspAt_neighbourSide (t := t) hab, D.sideVec_glue hO t hab]
      split_ifs <;> simp
    · simp only [ψ, φ, ← map_sum]
      split_ifs <;> simp [D.sum_sideVec]
  have hzero := cuspPairing_boundary hψ (fun v => -u v) (φ := φ) fun t π hπ => by
    have hi : ∀ {k : Fin 4}, (0 : Fin 4) ≠ k → π 0 ≠ π k := fun h => π.injective.ne h
    rw [cornerWeight, cornerWeight, dif_pos (hi (by decide)), dif_pos (hi (by decide)), hu, hu]
    simp only [φ]
    split_ifs
    · rw [D.sideVec_of_even t hπ]
      linear_combination D.sideLen_add t (hi (k := 3) (by decide)) (hi (k := 2) (by decide)) (hex _)
    · ring
  -- but it is a sum of positive multiples of `-2 i`
  let P (t : T.Tet) (π : Perm (Fin 4)) : ℝ := if T.cuspAt t (π 0) = h then
    Complex.normSq (D.sideVec t (π 0) (π 1)) *
      (edgeParameters (z t) (leadingEdge π).parameterIndex).im /
        Complex.normSq (1 - edgeParameters (z t) (leadingEdge π).parameterIndex) else 0
  have hterm : ∀ t, ∀ π : Perm (Fin 4), Perm.sign π = 1 →
      φ t (π 0) (π 1) * ψ t (π 0) (π 2) - φ t (π 0) (π 2) * ψ t (π 0) (π 1) =
        -(2 * Complex.I) * (P t π : ℂ) := by
    intro t π hπ
    simp only [φ, ψ, P]
    split_ifs with hh
    · set q := edgeParameters (z t) (leadingEdge π).parameterIndex
      have h1 : (1 : ℂ) - q ≠ 0 := fun e => by
        have := congrArg Complex.im e
        simp at this
        exact (im_edgeParameters_pos (him t) _).ne' this
      have er : D.sideVec t (π 0) (π 2) = q / (1 - q) * D.sideVec t (π 0) (π 1) := by
        rw [div_mul_eq_mul_div, eq_div_iff h1]
        exact D.sideVec_ratio hz t hπ
      have hr : (q / (1 - q)).im = q.im / Complex.normSq (1 - q) := by
        simp [Complex.div_im]
        ring
      have hc : q / (1 - q) - starRingEnd ℂ (q / (1 - q)) =
          2 * Complex.I * ((q / (1 - q)).im : ℂ) := by
        rw [Complex.sub_conj]; push_cast; ring
      rw [er, map_mul, mul_div_assoc, ← hr]
      push_cast
      linear_combination (-(q / (1 - q) - starRingEnd ℂ (q / (1 - q)))) *
          Complex.mul_conj (D.sideVec t (π 0) (π 1)) -
        (Complex.normSq (D.sideVec t (π 0) (π 1)) : ℂ) * hc
    · simp
  have hP0 : ∀ t π, 0 ≤ P t π := fun t π => by
    simp only [P]
    split_ifs
    · exact div_nonneg (mul_nonneg (Complex.normSq_nonneg _) (im_edgeParameters_pos (him t) _).le)
        (Complex.normSq_nonneg _)
    · exact le_rfl
  obtain ⟨x₀⟩ := nonempty_cuspTriangle h
  obtain ⟨π₀, hπ₀, hπ00, -⟩ := exists_even_ordering x₀.1.2 (x₀.1.2 + 1) (hex _)
  have hpos : 0 < P x₀.1.1 π₀ := by
    simp only [P, hπ00]
    rw [if_pos (show T.cuspAt x₀.1.1 x₀.1.2 = h from x₀.2)]
    refine div_pos (mul_pos (Complex.normSq_pos.2 (hπ00 ▸ D.sideVec_ne_zero _
      (π₀.injective.ne (by decide)))) (im_edgeParameters_pos (him _) _)) (Complex.normSq_pos.2 ?_)
    intro e
    have := congrArg Complex.im e
    simp at this
    exact (im_edgeParameters_pos (him _) _).ne' this
  have hS : 0 < ∑ t, ∑ π : Perm (Fin 4) with Perm.sign π = 1, P t π :=
    sum_pos' (fun t _ => sum_nonneg fun π _ => hP0 t π) ⟨x₀.1.1, mem_univ _,
      sum_pos' (fun π _ => hP0 _ π) ⟨π₀, mem_filter.2 ⟨mem_univ _, hπ₀⟩, hpos⟩⟩
  rw [cuspPairing, div_eq_zero_iff, sum_congr rfl fun t _ => sum_congr rfl fun π hπ =>
    hterm t π (mem_filter.1 hπ).2] at hzero
  simp [← mul_sum] at hzero
  have hre := congrArg Complex.re hzero
  simp only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
  exact hS.ne' hre

end TuraevViro.GluedTetrahedra.Decoration

end
