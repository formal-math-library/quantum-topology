/-
Each piece of the surface cut along the curves of a cellulation is a sphere once the discs are in.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.CutRegions
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.CutFaces
import Canon.Lemmas.CombinatorialMap.PieceEuler

/-!
# The Euler characteristic of the pieces

For the curves of a cellulation Euler's inequality of the cut surface is an equality. So the
inner regions of the chords and the regions of the chosen gaps are all the regions, the faces are
the darts and the two sides of each curve, and every piece has Euler characteristic two.

The last result is the form in which this enters a state sum: a product over regions and faces of
weights that depend on the piece alone.

## Main results

* `LatticeConjectures.two_mul_card_innerEnd`: half the points are inner ends.
* `LatticeConjectures.bijective_regionGap`, `LatticeConjectures.bijective_faceGap`: all regions
  and all faces.
* `LatticeConjectures.isGenusZero_cutTurn`: the cut surface has genus zero.
* `LatticeConjectures.card_piece_euler`: each piece has Euler characteristic two.
* `LatticeConjectures.prod_regions_faces_sq`: the product formula.
-/

namespace LatticeConjectures

open CombinatorialMapB Equiv

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {P : Type*} [Fintype P] (L : PlaquetteCurves Γ P)

omit [DecidableEq D] [Fintype V] [Fintype E] [Fintype P] in
/-- A trivalent map has three darts at every vertex. -/
theorem card_darts_eq_three_mul (hΓ : Γ.IsTrivalent) : Nat.card D = 3 * Nat.card V := by
  let r := Function.surjInv Γ.vert_surjective
  have hr : ∀ v, Γ.vert (r v) = v := Function.surjInv_eq Γ.vert_surjective
  let f : V × Fin 3 → D := fun k => (Γ.rot ^ (k.2 : ℕ)) (r k.1)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨v, i⟩ ⟨w, j⟩ h
      have hv : v = w := by
        rw [← hr v, ← hr w, ← Γ.vert_rot_pow_apply (r v) i, ← Γ.vert_rot_pow_apply (r w) j]
        exact congrArg Γ.vert h
      subst hv
      have h1 := hΓ.rot_ne (r v)
      have h2 := hΓ.rot_rot_ne (r v)
      have h3 := hΓ.rot_rot_ne_rot (r v)
      fin_cases i <;> fin_cases j <;>
        simp_all [f, pow_succ, Equiv.Perm.mul_apply, h1.symm, h2.symm, h3.symm]
    · intro d
      rcases hΓ.eq_or_eq_or_eq_of_vert_eq (hr (Γ.vert d)).symm with e | e | e
      · exact ⟨(Γ.vert d, 0), by simp [f, ← e]⟩
      · exact ⟨(Γ.vert d, 1), by simpa [f] using e.symm⟩
      · exact ⟨(Γ.vert d, 2), by simpa [f, pow_succ] using e.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_fin, mul_comm]

omit [DecidableEq D] [Fintype V] [Fintype P] in
/-- A map has two darts at every edge. -/
theorem card_darts_eq_two_mul_edges (Γ : CombinatorialMapB D V E F) :
    Nat.card D = 2 * Nat.card E := by
  rw [card_darts_eq_sum Γ.edge, Finset.sum_congr rfl fun e _ => card_darts_of_edge Γ e,
    Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]

omit [Fintype D] [DecidableEq D] [Fintype V] [Fintype E] [Fintype P] in
/-- The cycles of a permutation in a closed set, counted by a list of one point on each cycle. -/
theorem card_cycles_closed {G K : Type*} (f : Perm G) {Q : G → Prop} (hfQ : ∀ g, Q (f g) ↔ Q g)
    (kg : K → G) (hb : Function.Bijective fun k => Quotient.mk (Perm.SameCycle.setoid f) (kg k)) :
    Nat.card (Quotient (Perm.SameCycle.setoid (f.subtypePerm hfQ))) =
      Nat.card {k // Q (kg k)} := by
  refine (Nat.card_congr (Equiv.ofBijective (fun k : {k // Q (kg k)} =>
    Quotient.mk (Perm.SameCycle.setoid (f.subtypePerm hfQ)) (⟨kg k.1, k.2⟩ : {g // Q g}))
    ⟨?_, ?_⟩)).symm
  · intro a b h
    exact Subtype.ext (hb.1 (Quotient.sound (Perm.sameCycle_subtypePerm.1 (Quotient.exact h) :
      f.SameCycle (kg a.1) (kg b.1))))
  · intro q
    induction q using Quotient.inductionOn with
    | h g =>
      obtain ⟨k, hk⟩ := hb.2 (Quotient.mk _ g.1)
      have hk' : f.SameCycle (kg k) g.1 := Quotient.exact hk
      exact ⟨⟨k, (iff_of_sameCycle hfQ hk').2 g.2⟩,
        Quotient.sound (Perm.sameCycle_subtypePerm.2 hk')⟩

omit [Fintype D] [DecidableEq D] [Fintype V] [Fintype E] [Fintype P] in
/-- A product of values at the classes of some points is a product over the classes. -/
theorem prod_comp_eq_prod_pow {G K C R : Type*} [Fintype K] [Fintype C] [CommMonoid R]
    (kg : K → G) (piece : G → C) (f : C → R) :
    ∏ k, f (piece (kg k)) = ∏ c, f c ^ Nat.card {k // piece (kg k) = c} := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun k => piece (kg k)) (fun k => f (piece (kg k)))]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [Finset.prod_congr rfl fun k hk => congrArg f (Finset.mem_filter.1 hk).2, Finset.prod_const,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

variable (base : V → Bool → L.Gap) (hbase : ∀ v t, Γ.vert (base v t).1 = v ∧ (base v t).2.2.1 = t)
include hbase

omit [Fintype V] [Fintype E] [Fintype P] in
/-- Half of the points are inner ends of chords. -/
theorem two_mul_card_innerEnd :
    2 * Nat.card {x // IsInnerEnd L base x} = Nat.card (Γ.SidePoint L.mid L.corner) := by
  classical
  rw [two_mul, ← Nat.card_sum]
  refine Nat.card_congr (((Equiv.refl _).sumCongr (L.chord.subtypeEquiv fun x => ?_)).trans
    (Equiv.sumCompl (IsInnerEnd L base)))
  rw [isInnerEnd_chord_iff L base hbase, not_not]

omit [Fintype V] [Fintype E] [Fintype P] hbase in
/-- The gaps are the points and four ends of sides at each dart. -/
theorem card_gap_eq : Nat.card L.Gap = Nat.card (Γ.SidePoint L.mid L.corner) + 4 * Nat.card D := by
  rw [← Nat.card_congr (gapEquiv L), Nat.card_sum, Nat.card_prod, Nat.card_prod]
  simp only [Nat.card_eq_fintype_card, Fintype.card_bool]
  omega

/-- For the curves of a cellulation Euler's inequality is an equality: the chosen gaps and the
inner ends give all regions, the darts and the sides of curves all faces, and the genus is zero. -/
theorem bijective_regions_faces (hL : L.IsCellulation) :
    Function.Bijective (fun k =>
        Quotient.mk (Perm.SameCycle.setoid (cutTurn L)) (regionGap L base k)) ∧
      Function.Bijective (fun k =>
        Quotient.mk (Perm.SameCycle.setoid (cutTurn L * joinGapPerm L)) (faceGap L k)) ∧
      IsGenusZero (cutTurn L) (joinGapPerm L) := by
  classical
  let rg := fun k => Quotient.mk (Perm.SameCycle.setoid (cutTurn L)) (regionGap L base k)
  let fc := fun k => Quotient.mk (Perm.SameCycle.setoid (cutTurn L * joinGapPerm L)) (faceGap L k)
  have hr : Function.Injective rg := regionGap_injective L base hbase
  have hf : Function.Injective fc := fun a b h => by
    rw [← cutFace_faceGap L a, ← cutFace_faceGap L b]
    exact apply_eq_of_sameCycle (fun g => cutFace_cutTurn_join L g) (Quotient.exact h)
  have h1 := Nat.card_le_card_of_injective rg hr
  have h2 := Nat.card_le_card_of_injective fc hf
  have hα : ∀ g, joinGapPerm L (joinGapPerm L g) = g := joinGap_joinGap L
  have hα' : ∀ g, joinGapPerm L g ≠ g := joinGap_ne L
  have h3 := euler_le (cutTurn L) (joinGapPerm L) hα hα'
  have h4 := two_mul_numOrbits_involution (joinGapPerm L) hα hα'
  have h5 : numOrbits ({cutTurn L, joinGapPerm L} : Set (Perm L.Gap)) =
      Nat.card (Quot L.AreAdjacent) := by
    rw [numOrbits_pair]
    refine Nat.card_congr (Equiv.ofBijective
      (Quotient.lift (Quot.mk L.AreAdjacent) fun a b h => (sup_sameCycle_iff L a b).1 h) ⟨?_, ?_⟩)
    · intro p q
      induction p using Quotient.inductionOn
      induction q using Quotient.inductionOn
      exact fun h => Quotient.sound ((sup_sameCycle_iff L _ _).2 h)
    · intro c
      induction c using Quot.ind
      exact ⟨Quotient.mk _ _, rfl⟩
  have h6 := two_mul_card_innerEnd L base hbase
  have h7 := card_gap_eq L
  have h8 := card_darts_eq_three_mul (Γ := Γ) L.trivalent
  have h9 := card_darts_eq_two_mul_edges Γ
  have h10 := hL.2
  rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h1
  rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h2
  rw [numOrbits_singleton, numOrbits_singleton, numOrbits_singleton, h5] at h3
  rw [← Nat.card_eq_fintype_card, numOrbits_singleton] at h4
  refine ⟨(Nat.bijective_iff_injective_and_card _).2 ⟨hr, ?_⟩,
    (Nat.bijective_iff_injective_and_card _).2 ⟨hf, ?_⟩, ?_⟩
  · rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    omega
  · rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    omega
  · unfold IsGenusZero
    rw [numOrbits_singleton, numOrbits_singleton, numOrbits_singleton, h5]
    omega

/-- All regions are found. -/
theorem bijective_regionGap (hL : L.IsCellulation) :
    Function.Bijective fun k =>
      Quotient.mk (Perm.SameCycle.setoid (cutTurn L)) (regionGap L base k) :=
  (bijective_regions_faces L base hbase hL).1

/-- All faces are found. -/
theorem bijective_faceGap (hL : L.IsCellulation) :
    Function.Bijective fun k =>
      Quotient.mk (Perm.SameCycle.setoid (cutTurn L * joinGapPerm L)) (faceGap L k) :=
  (bijective_regions_faces L base hbase hL).2.1

/-- The cut surface of a cellulation has genus zero. -/
theorem isGenusZero_cutTurn (hL : L.IsCellulation) : IsGenusZero (cutTurn L) (joinGapPerm L) :=
  (bijective_regions_faces L base hbase hL).2.2

/-- Each piece of a cellulation has Euler characteristic two: twice its regions and faces make
four more than its gaps. -/
theorem card_piece_euler (hL : L.IsCellulation) (c : Quot L.AreAdjacent) :
    2 * (Nat.card {k // Quot.mk L.AreAdjacent (regionGap L base k) = c} +
        Nat.card {k // Quot.mk L.AreAdjacent (faceGap L k) = c}) =
      Nat.card {g // Quot.mk L.AreAdjacent g = c} + 4 := by
  classical
  let Q : L.Gap → Prop := fun g => Quot.mk L.AreAdjacent g = c
  have hσ : ∀ g, Q (cutTurn L g) ↔ Q g := fun g => by
    simp only [Q]
    rw [(sup_sameCycle_iff L (cutTurn L g) g).1
      ((le_sup_left : Perm.SameCycle.setoid (cutTurn L) ≤ _)
        (Perm.SameCycle.symm ⟨1, by rw [zpow_one]⟩))]
  have hα : ∀ g, Q (joinGapPerm L g) ↔ Q g := fun g => by
    simp only [Q]
    rw [(sup_sameCycle_iff L (joinGapPerm L g) g).1
      ((le_sup_right : Perm.SameCycle.setoid (joinGapPerm L) ≤ _)
        (Perm.SameCycle.symm ⟨1, by rw [zpow_one]⟩))]
  have hσα : ∀ g, Q ((cutTurn L * joinGapPerm L) g) ↔ Q g := fun g => (hσ _).trans (hα g)
  have h0 := (isGenusZero_cutTurn L base hbase hL).subtypePerm_of_closed hσ hα
  rw [isGenusZero_iff,
    show (cutTurn L).subtypePerm hσ * (joinGapPerm L).subtypePerm hα =
      (cutTurn L * joinGapPerm L).subtypePerm hσα from Equiv.ext fun _ => rfl] at h0
  have hC : Nat.card (Quotient (Perm.SameCycle.setoid ((cutTurn L).subtypePerm hσ) ⊔
      Perm.SameCycle.setoid ((joinGapPerm L).subtypePerm hα))) = 1 := by
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun p q => ?_⟩, ?_⟩
    · induction p using Quotient.inductionOn with
      | h a =>
        induction q using Quotient.inductionOn with
        | h b =>
          exact Quotient.sound ((sup_subtypePerm_iff hσ hα a b).2
            ((sup_sameCycle_iff L a.1 b.1).2 (a.2.trans b.2.symm)))
    · obtain ⟨g, hg⟩ := Quot.exists_rep c
      exact ⟨Quotient.mk _ ⟨g, hg⟩⟩
  have hW : 2 * Nat.card (Quotient (Perm.SameCycle.setoid ((joinGapPerm L).subtypePerm hα))) =
      Nat.card {g // Q g} := by
    rw [← numOrbits_singleton, Nat.card_eq_fintype_card]
    exact two_mul_numOrbits_involution _ (fun g => Subtype.ext (joinGap_joinGap L g.1))
      fun g h => joinGap_ne L g.1 (congrArg Subtype.val h)
  rw [hC, card_cycles_closed _ hσ _ (bijective_regionGap L base hbase hL),
    card_cycles_closed _ hσα _ (bijective_faceGap L base hbase hL)] at h0
  change 2 * (Nat.card {k // Q (regionGap L base k)} + Nat.card {k // Q (faceGap L k)}) =
    Nat.card {g // Q g} + 4
  omega

open Classical in
/-- The product over all regions and faces of weights that depend on the piece alone, squared, is
their product over all gaps times the fourth power of their product over the pieces. -/
theorem prod_regions_faces_sq [Fintype {x // IsInnerEnd L base x}] [Fintype L.Gap]
    [Fintype (Quot L.AreAdjacent)] (hL : L.IsCellulation) {R : Type*} [CommMonoid R]
    (f : Quot L.AreAdjacent → R) :
    ((∏ k, f (Quot.mk _ (regionGap L base k))) * ∏ k, f (Quot.mk _ (faceGap L k))) ^ 2 =
      (∏ g, f (Quot.mk _ g)) * (∏ c, f c) ^ 4 := by
  rw [prod_comp_eq_prod_pow (regionGap L base) _ f, prod_comp_eq_prod_pow (faceGap L) _ f,
    prod_comp_eq_prod_pow (fun g : L.Gap => g) _ f, ← Finset.prod_mul_distrib,
    ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add, mul_comm (_ + _) 2, card_piece_euler L base hbase hL c]

end LatticeConjectures
