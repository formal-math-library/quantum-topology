/-
Lemmas only: a round disc less finitely many embedded open discs.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerCover
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerProdFinite
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerRimDisc
import Mathlib.Analysis.Convex.Contractible

/-!
# Discs with holes

A round disc less the open unit discs of `n` disjointly embedded discs of radius two is connected
of Euler characteristic `1 - n`.

## Main definitions

* `FloerLinks.GrigsbyNi.IsHoleFamily`
* `FloerLinks.GrigsbyNi.holedDisc`

## Main results

* `FloerLinks.GrigsbyNi.IsHoleFamily.hasEulerChar_holedDisc`
* `FloerLinks.GrigsbyNi.IsHoleFamily.isPreconnected_holedDisc`
-/

noncomputable section

open Set Metric Function Filter Topology Canon
open scoped unitInterval ContinuousMap

namespace FloerLinks.GrigsbyNi

variable {n : ℕ}

/-- Disjointly embedded discs of radius two inside the disc of radius `R`. -/
structure IsHoleFamily (R : ℝ) (f : Fin n → ℂ → ℂ) : Prop where
  /-- They are continuous. -/
  continuousOn : ∀ i, ContinuousOn (f i) (closedBall 0 2)
  /-- They are injective and disjoint. -/
  injective : ∀ i j, ∀ v ∈ closedBall (0 : ℂ) 2, ∀ w ∈ closedBall (0 : ℂ) 2,
    f i v = f j w → i = j ∧ v = w
  /-- They lie inside the disc. -/
  norm_lt : ∀ i, ∀ v ∈ closedBall (0 : ℂ) 2, ‖f i v‖ < R

/-- The disc of radius `R` less the open unit discs of the family. -/
def holedDisc (R : ℝ) (f : Fin n → ℂ → ℂ) : Set ℂ := closedBall 0 R \ ⋃ i, f i '' ball 0 1

namespace IsHoleFamily

variable {R : ℝ} {f : Fin n → ℂ → ℂ}

/-- A disc of the family is open on open discs. -/
theorem isOpen_image (h : IsHoleFamily R f) (i : Fin n) {S : Set ℂ} (hS : IsOpen S)
    (hS2 : S ⊆ closedBall 0 2) : IsOpen (f i '' S) :=
  Brouwer.isOpen_image_of_injOn hS ((h.continuousOn i).mono hS2)
    fun v hv w hw e => (h.injective i i v (hS2 hv) w (hS2 hw) e).2

/-- A point of a disc is in a part of the discs only if its parameter is in that part. -/
theorem mem_iUnion_image_iff (h : IsHoleFamily R f) {S : Set ℂ} (hS : S ⊆ closedBall 0 2)
    (i : Fin n) {v : ℂ} (hv : v ∈ closedBall (0 : ℂ) 2) :
    f i v ∈ ⋃ j, f j '' S ↔ v ∈ S := by
  refine ⟨fun hx => ?_, fun hx => mem_iUnion.2 ⟨i, v, hx, rfl⟩⟩
  obtain ⟨j, w, hw, e⟩ := mem_iUnion.1 hx
  rwa [← (h.injective j i w (hS hw) v hv e).2]

/-- The holed disc is compact. -/
theorem isCompact_holedDisc (h : IsHoleFamily R f) : IsCompact (holedDisc R f) :=
  (isCompact_closedBall _ _).diff
    (isOpen_iUnion fun i => h.isOpen_image i isOpen_ball
      (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)))

/-- The closed unit discs fill the holed disc up to the disc. -/
theorem union_discs (h : IsHoleFamily R f) :
    holedDisc R f ∪ ⋃ i, f i '' closedBall 0 1 = closedBall 0 R := by
  refine Subset.antisymm (union_subset sdiff_subset (iUnion_subset fun i => ?_)) fun x hx => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact mem_closedBall_zero_iff.2 (h.norm_lt i v (closedBall_subset_closedBall one_le_two hv)).le
  · by_cases hh : x ∈ ⋃ i, f i '' ball 0 1
    · exact Or.inr (iUnion_mono (fun i => image_mono ball_subset_closedBall) hh)
    · exact Or.inl ⟨hx, hh⟩

/-- The circle of each disc is on the holed disc. -/
theorem mem_holedDisc_iff (h : IsHoleFamily R f) (i : Fin n) {v : ℂ}
    (hv : v ∈ closedBall (0 : ℂ) 2) : f i v ∈ holedDisc R f ↔ 1 ≤ ‖v‖ := by
  rw [holedDisc, Set.mem_sdiff, h.mem_iUnion_image_iff
    (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)) i hv,
    mem_ball_zero_iff, not_lt, and_iff_right]
  exact mem_closedBall_zero_iff.2 (h.norm_lt i v hv).le

/-- The open annulus of the plane between the radii a half and one has Euler characteristic
zero. -/
theorem hasEulerChar_halfAnnulus :
    HasEulerChar ↥{v : ℂ | 1 / 2 < ‖v‖ ∧ ‖v‖ < 1} 0 := by
  have : ContractibleSpace (Ioo (1 / 2 : ℝ) 1) :=
    (convex_Ioo _ _).contractibleSpace (nonempty_Ioo.2 (by norm_num))
  refine (hasEulerChar_circle.prod_contractible (Y := Ioo (1 / 2 : ℝ) 1)).of_homeomorph ?_
  have hn : ∀ p : Circle × Ioo (1 / 2 : ℝ) 1,
      ‖((p.2 : ℝ) : ℂ) * (p.1 : ℂ)‖ = (p.2 : ℝ) := fun p => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (le_trans (by norm_num) p.2.2.1.le)]
  have h0 : ∀ v : {v : ℂ | 1 / 2 < ‖v‖ ∧ ‖v‖ < 1}, (‖(v : ℂ)‖ : ℂ) ≠ 0 := fun v =>
    Complex.ofReal_ne_zero.2 (lt_trans (by norm_num) v.2.1).ne'
  refine
    { toFun := fun p => ⟨((p.2 : ℝ) : ℂ) * (p.1 : ℂ), by rw [mem_ofPred_eq, hn]; exact p.2.2⟩
      invFun := fun v => (⟨(v : ℂ) / (‖(v : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (lt_trans (by norm_num) v.2.1).ne'])⟩,
        ⟨‖(v : ℂ)‖, v.2⟩)
      left_inv := fun p => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext (hn p))
        show ((p.2 : ℝ) : ℂ) * (p.1 : ℂ) / _ = _
        rw [hn, mul_div_cancel_left₀]
        exact Complex.ofReal_ne_zero.2 (lt_trans (by norm_num) p.2.2.1).ne'
      right_inv := fun v => Subtype.ext (mul_div_cancel₀ _ (h0 v))
      continuous_toFun := by fun_prop
      continuous_invFun := ?_ }
  exact ((continuous_subtype_val.div (by fun_prop) h0).subtype_mk _).prodMk
    ((continuous_subtype_val.norm).subtype_mk _)

/-- **The holed disc has an Euler characteristic.** -/
theorem exists_hasEulerChar_holedDisc (h : IsHoleFamily R f) (hR : 0 ≤ R) :
    ∃ a, HasEulerChar (holedDisc R f) a := by
  classical
  have h2 : closedBall (0 : ℂ) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall one_le_two
  have hh : closedBall (0 : ℂ) (1 / 2) ⊆ closedBall 0 1 :=
    closedBall_subset_closedBall (by norm_num)
  set D := ↥(closedBall (0 : ℂ) R)
  set C : Set ℂ := ⋃ i, f i '' closedBall 0 (1 / 2)
  have hC : IsClosed C := isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall _ _).image_of_continuousOn 
      ((h.continuousOn i).mono (hh.trans h2))).isClosed
  set U : Set D := Subtype.val ⁻¹' Cᶜ
  set V : Set D := Subtype.val ⁻¹' ⋃ i, f i '' ball 0 1
  have hV : IsOpen V := (isOpen_iUnion fun i =>
    h.isOpen_image i isOpen_ball (ball_subset_closedBall.trans h2)).preimage continuous_subtype_val
  have hcover : U ∪ V = univ := eq_univ_of_forall fun x => by
    by_cases hx : (x : ℂ) ∈ C
    · exact Or.inr (iUnion_mono (fun i => image_mono (closedBall_subset_ball (by norm_num))) hx)
    · exact Or.inl hx
  have hA : IsOpen {v : ℂ | 1 / 2 < ‖v‖ ∧ ‖v‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  -- the overlap is made of annuli
  set A := {v : ℂ | 1 / 2 < ‖v‖ ∧ ‖v‖ < 1}
  have hA2 : A ⊆ closedBall 0 2 := fun v hv => mem_closedBall_zero_iff.2 (by linarith [hv.2])
  let e : ↥A × Fin n → ↥(U ∩ V : Set D) := fun p =>
    ⟨⟨f p.2 p.1, mem_closedBall_zero_iff.2 (h.norm_lt p.2 _ (hA2 p.1.2)).le⟩,
      fun hx => (p.1.2.1.not_ge (mem_closedBall_zero_iff.1
        ((h.mem_iUnion_image_iff (hh.trans h2) p.2 (hA2 p.1.2)).1 hx))),
      mem_iUnion.2 ⟨p.2, p.1, mem_ball_zero_iff.2 p.1.2.2, rfl⟩⟩
  have he : Bijective e := by
    refine ⟨fun p q hpq => ?_, fun x => ?_⟩
    · obtain ⟨h1, h2⟩ := h.injective p.2 q.2 _ (hA2 p.1.2) _ (hA2 q.1.2)
        (congrArg (fun y : ↥(U ∩ V : Set D) => ((y : D) : ℂ)) hpq)
      exact Prod.ext (Subtype.ext h2) h1
    · obtain ⟨i, v, hv, hx⟩ := mem_iUnion.1 x.2.2
      refine ⟨(⟨v, not_le.1 fun hle => x.2.1 (mem_iUnion.2
        ⟨i, v, mem_closedBall_zero_iff.2 hle, hx⟩), mem_ball_zero_iff.1 hv⟩, i),
        Subtype.ext (Subtype.ext hx)⟩
  have hec : Continuous e := (continuous_prod_of_discrete_right.2 fun i =>
    (((h.continuousOn i).comp_continuous continuous_subtype_val fun v => hA2 v.2).subtype_mk
      _).subtype_mk _)
  have heo : IsOpenMap e := fun W hW => by
    have : e '' W = (fun x : ↥(U ∩ V : Set D) => ((x : D) : ℂ)) ⁻¹'
        ⋃ i, f i '' (Subtype.val '' {v : ↥A | (v, i) ∈ W}) := by
      ext x
      constructor
      · rintro ⟨⟨v, i⟩, hp, rfl⟩
        exact mem_iUnion.2 ⟨i, v, ⟨v, hp, rfl⟩, rfl⟩
      · intro hx
        obtain ⟨i, _, ⟨v, hv, rfl⟩, hx⟩ := mem_iUnion.1 hx
        exact ⟨(v, i), hv, Subtype.ext (Subtype.ext hx)⟩
    rw [this]
    refine (isOpen_iUnion fun i => h.isOpen_image i
      (hA.isOpenMap_subtype_val _ (hW.preimage (by fun_prop))) ?_).preimage
        (continuous_subtype_val.comp continuous_subtype_val)
    rintro _ ⟨v, -, rfl⟩
    exact hA2 v.2
  have : ContractibleSpace D :=
    (convex_closedBall (0 : ℂ) R).contractibleSpace ⟨0, mem_closedBall_self hR⟩
  obtain ⟨b, hb⟩ := HasEulerChar.exists_of_cover (hC.isOpen_compl.preimage continuous_subtype_val)
    hV hcover hasEulerChar_of_contractible
    ((hasEulerChar_halfAnnulus.prod_finite (Fin n)).of_homeomorph
      ((Equiv.ofBijective e he).toHomeomorphOfContinuousOpen hec heo))
  -- the rest shrinks radially to the holed disc
  set Y := ↥U
  set H : Set Y := {x | ((x : D) : ℂ) ∈ holedDisc R f}
  set P : Set Y := {x | ((x : D) : ℂ) ∈ ⋃ i, f i '' closedBall 0 1}
  have hcY : Continuous fun x : Y => ((x : D) : ℂ) :=
    continuous_subtype_val.comp continuous_subtype_val
  let q : closedBall (0 : ℂ) 1 × Fin n → ℂ := fun p => f p.2 p.1
  have hq : IsEmbedding q := ((continuous_prod_of_discrete_right.2 fun i =>
    (h.continuousOn i).comp_continuous continuous_subtype_val fun v => h2 v.2).isClosedEmbedding
    fun p p' e => by
      obtain ⟨e1, e2⟩ := h.injective p.2 p'.2 _ (h2 p.1.2) _ (h2 p'.1.2) e
      exact Prod.ext (Subtype.ext e2) e1).isEmbedding
  have hPq : ∀ x : P, (((x : Y) : D) : ℂ) ∈ range q := fun x => by
    obtain ⟨i, v, hv, hx⟩ := mem_iUnion.1 x.2
    exact ⟨(⟨v, hv⟩, i), hx⟩
  let k : P → closedBall (0 : ℂ) 1 × Fin n := fun x => hq.toHomeomorph.symm ⟨_, hPq x⟩
  have hk : Continuous k :=
    hq.toHomeomorph.symm.continuous.comp ((hcY.comp continuous_subtype_val).subtype_mk _)
  have hkq : ∀ x : P, q (k x) = (((x : Y) : D) : ℂ) := fun x =>
    congrArg Subtype.val (hq.toHomeomorph.apply_symm_apply ⟨_, hPq x⟩)
  have hkn : ∀ x : P, 1 / 2 < ‖((k x).1 : ℂ)‖ ∧ ‖((k x).1 : ℂ)‖ ≤ 1 := fun x =>
    ⟨not_le.1 fun hle => (x : Y).2 (mem_iUnion.2
      ⟨(k x).2, _, mem_closedBall_zero_iff.2 hle, hkq x⟩),
      mem_closedBall_zero_iff.1 (k x).1.2⟩
  set r : I × P → ℂ := fun y =>
    ((1 - (y.1 : ℝ) + (y.1 : ℝ) / ‖((k y.2).1 : ℂ)‖ : ℝ) : ℂ) * (k y.2).1
  have hr : ∀ y, ‖r y‖ = (1 - (y.1 : ℝ)) * ‖((k y.2).1 : ℂ)‖ + (y.1 : ℝ) := fun y => by
    have h0 : (0 : ℝ) < ‖((k y.2).1 : ℂ)‖ := lt_trans (by norm_num) (hkn y.2).1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (add_nonneg (sub_nonneg.2 y.1.2.2)
      (div_nonneg y.1.2.1 h0.le))]
    field_simp
  have hr1 : ∀ y, 1 / 2 < ‖r y‖ ∧ ‖r y‖ ≤ 1 := fun y => by
    obtain ⟨h1, h2⟩ := hkn y.2
    have := y.1.2.1
    have := y.1.2.2
    rw [hr]
    constructor <;> nlinarith
  have hrc : Continuous r := by
    refine (Complex.continuous_ofReal.comp ((continuous_const.sub (by fun_prop)).add
      (Continuous.div (by fun_prop) ((continuous_subtype_val.comp (continuous_fst.comp
        (hk.comp continuous_snd))).norm) fun y => (lt_trans (by norm_num) (hkn y.2).1).ne'))).mul
      (continuous_subtype_val.comp (continuous_fst.comp (hk.comp continuous_snd)))
  have hrB : ∀ y, r y ∈ closedBall (0 : ℂ) 1 := fun y => mem_closedBall_zero_iff.2 (hr1 y).2
  let G : C(I × P, P) := ⟨fun y => ⟨⟨⟨f (k y.2).2 (r y),
      mem_closedBall_zero_iff.2 (h.norm_lt _ _ (h2 (hrB y))).le⟩, fun hx =>
        (hr1 y).1.not_ge (mem_closedBall_zero_iff.1
          ((h.mem_iUnion_image_iff (hh.trans h2) _ (h2 (hrB y))).1 hx))⟩,
      mem_iUnion.2 ⟨_, _, hrB y, rfl⟩⟩, by
    have : (fun y => f (k y.2).2 (r y)) = q ∘ fun y => (⟨r y, hrB y⟩, (k y.2).2) := rfl
    refine (((?_ : Continuous fun y => f (k y.2).2 (r y)).subtype_mk _).subtype_mk _).subtype_mk _
    rw [this]
    exact hq.continuous.comp ((hrc.subtype_mk _).prodMk (continuous_snd.comp
      (hk.comp continuous_snd)))⟩
  have hfix : ∀ (s : I) (x : P), (s = 0 ∨ ‖((k x).1 : ℂ)‖ = 1) → G (s, x) = x := fun s x hs => by
    refine Subtype.ext (Subtype.ext (Subtype.ext ((?_ : f (k x).2 (r (s, x)) = _).trans (hkq x))))
    have : (1 - (s : ℝ) + (s : ℝ) / ‖((k x).1 : ℂ)‖) = 1 := by
      rcases hs with rfl | hs
      · simp
      · rw [hs]; ring
    simp only [r, this, Complex.ofReal_one, one_mul, q]
  obtain ⟨eq⟩ := exists_homotopyEquiv_of_part (A := H) (P := P)
    (h.isCompact_holedDisc.isClosed.preimage hcY)
    ((isClosed_iUnion_of_finite fun i => ((isCompact_closedBall _ _).image_of_continuousOn
      ((h.continuousOn i).mono h2)).isClosed).preimage hcY)
    (eq_univ_of_forall fun x => (h.union_discs.symm ▸ (x : D).2 :
      ((x : D) : ℂ) ∈ holedDisc R f ∪ ⋃ i, f i '' closedBall 0 1))
    G (fun x => hfix 0 x (Or.inl rfl))
    (fun x => (h.mem_holedDisc_iff _ (h2 (hrB _))).2 (by rw [hr]; simp))
    (fun s x hx => hfix s x (Or.inr (le_antisymm (hkn x).2 ((h.mem_holedDisc_iff _
      (h2 (k x).1.2)).1 (by rw [show f (k x).2 (k x).1 = _ from hkq x]; exact hx)))))
  refine ⟨b, (hb.of_homotopyEquiv eq.symm).of_homeomorph
    { toFun := fun x => ⟨(((x : Y) : D) : ℂ), x.2⟩
      invFun := fun x => ⟨⟨⟨x, x.2.1⟩, fun hx => x.2.2
        (iUnion_mono (fun i => image_mono (closedBall_subset_ball (by norm_num))) hx)⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (hcY.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _ }⟩

/-- **The Euler characteristic of the holed disc is `1 - n`.** -/
theorem hasEulerChar_holedDisc (h : IsHoleFamily R f) (hR : 0 ≤ R) :
    HasEulerChar (holedDisc R f) (1 - n) := by
  classical
  obtain ⟨a, ha⟩ := h.exists_hasEulerChar_holedDisc hR
  have h2 : closedBall (0 : ℂ) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall one_le_two
  have key : ∀ s : Finset (Fin n), IsCompact (holedDisc R f ∪ ⋃ i ∈ s, f i '' closedBall 0 1) ∧
      HasEulerChar ↥(holedDisc R f ∪ ⋃ i ∈ s, f i '' closedBall 0 1) (a + s.card) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have he : holedDisc R f ∪ ⋃ i ∈ (∅ : Finset (Fin n)), f i '' closedBall 0 1 =
          holedDisc R f := by simp
      rw [he]
      exact ⟨h.isCompact_holedDisc, by simpa using ha⟩
    | insert i s hi ih =>
      obtain ⟨hc, hχ⟩ := ih
      rw [Finset.set_biUnion_insert, union_comm (f i '' _), ← union_assoc,
        Finset.card_insert_of_notMem hi, Nat.cast_succ, ← add_assoc]
      refine ⟨hc.union ((isCompact_closedBall _ _).image_of_continuousOn
          ((h.continuousOn i).mono h2)),
        hχ.union_disc hc.isClosed ((h.continuousOn i).mono h2)
          (fun v hv w hw e => (h.injective i i v (h2 hv) w (h2 hw) e).2) fun z hz =>
            ⟨fun hz' => ?_, fun hz' => Or.inl ((h.mem_holedDisc_iff i (h2 hz)).2 hz'.ge)⟩⟩
      rw [mem_closedBall_zero_iff] at hz
      rcases hz' with hh | hh
      · exact le_antisymm hz
          ((h.mem_holedDisc_iff i (h2 (mem_closedBall_zero_iff.2 hz))).1 hh)
      · obtain ⟨j, hj, v, hv, he⟩ := mem_iUnion₂.1 hh
        exact absurd ((h.injective j i v (h2 hv) z
          (h2 (mem_closedBall_zero_iff.2 hz)) he).1 ▸ hj) hi
  obtain ⟨-, hu⟩ := key Finset.univ
  rw [show (⋃ i ∈ Finset.univ, f i '' closedBall 0 1) = ⋃ i, f i '' closedBall 0 1 by simp,
    h.union_discs, Finset.card_univ, Fintype.card_fin] at hu
  have : ContractibleSpace ↥(closedBall (0 : ℂ) R) :=
    (convex_closedBall (0 : ℂ) R).contractibleSpace ⟨0, mem_closedBall_self hR⟩
  rw [show 1 - (n : ℤ) = a by linarith [hu.unique hasEulerChar_of_contractible]]
  exact ha

/-- **The holed disc is connected.** -/
theorem isPreconnected_holedDisc (h : IsHoleFamily R f) : IsPreconnected (holedDisc R f) := by
  classical
  have h2 : closedBall (0 : ℂ) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall one_le_two
  have hB : ∀ i, IsClosed (f i '' closedBall 0 1) := fun i =>
    ((isCompact_closedBall _ _).image_of_continuousOn ((h.continuousOn i).mono h2)).isClosed
  have hA := h.isCompact_holedDisc.isClosed
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro u v hu hv huv hd
  -- each circle, with its disc, goes to the side it is on
  have hcirc : ∀ i, f i '' sphere 0 1 ⊆ u ∨ f i '' sphere 0 1 ⊆ v := fun i => by
    have hsub : f i '' sphere 0 1 ⊆ holedDisc R f := by
      rintro _ ⟨w, hw, rfl⟩
      exact (h.mem_holedDisc_iff i (h2 (sphere_subset_closedBall hw))).2
        (mem_sphere_zero_iff_norm.1 hw).ge
    exact isPreconnected_iff_subset_of_disjoint_closed.1
      ((isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ) 1).image _
        ((h.continuousOn i).mono (sphere_subset_closedBall.trans h2))) u v hu hv (hsub.trans huv)
      (subset_empty_iff.1 ((inter_subset_inter_left _ hsub).trans hd.subset))
  set Ku : Set ℂ := (holedDisc R f ∩ u) ∪ ⋃ i ∈ {i | f i '' sphere 0 1 ⊆ u}, f i '' closedBall 0 1
  set Kv : Set ℂ := (holedDisc R f ∩ v) ∪ ⋃ i ∈ {i | ¬ f i '' sphere 0 1 ⊆ u}, f i '' closedBall 0 1
  have hKu : IsClosed Ku :=
    (hA.inter hu).union ((toFinite _).isClosed_biUnion fun i _ => hB i)
  have hKv : IsClosed Kv :=
    (hA.inter hv).union ((toFinite _).isClosed_biUnion fun i _ => hB i)
  have hedge : ∀ i w, w ∈ closedBall (0 : ℂ) 1 → f i w ∈ holedDisc R f →
      f i w ∈ f i '' sphere 0 1 := fun i w hw hx => ⟨w, mem_sphere_zero_iff_norm.2
    (le_antisymm (mem_closedBall_zero_iff.1 hw) ((h.mem_holedDisc_iff i (h2 hw)).1 hx)), rfl⟩
  have hdisj : closedBall 0 R ∩ (Ku ∩ Kv) = ∅ := by
    refine eq_empty_of_forall_notMem fun x ⟨_, hxu, hxv⟩ => ?_
    rcases hxu with ⟨hxA, hxu⟩ | hxu
    · rcases hxv with ⟨-, hxv⟩ | hxv
      · exact hd.subset ⟨hxA, hxu, hxv⟩
      · obtain ⟨i, hi, w, hw, rfl⟩ := mem_iUnion₂.1 hxv
        exact hd.subset ⟨hxA, hxu, ((hcirc i).resolve_left hi) (hedge i w hw hxA)⟩
    · obtain ⟨i, hi, w, hw, rfl⟩ := mem_iUnion₂.1 hxu
      rcases hxv with ⟨hxA, hxv⟩ | hxv
      · exact hd.subset ⟨hxA, hi (hedge i w hw hxA), hxv⟩
      · obtain ⟨j, hj, w', hw', he⟩ := mem_iUnion₂.1 hxv
        exact hj ((h.injective j i w' (h2 hw') w (h2 hw) he).1 ▸ hi)
  have hcov : closedBall 0 R ⊆ Ku ∪ Kv := by
    rw [← h.union_discs]
    rintro x (hx | hx)
    · exact (huv hx).imp (fun hxu => Or.inl ⟨hx, hxu⟩) fun hxv => Or.inl ⟨hx, hxv⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      by_cases hiu : f i '' sphere 0 1 ⊆ u
      · exact Or.inl (Or.inr (mem_biUnion hiu hi))
      · exact Or.inr (Or.inr (mem_biUnion hiu hi))
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 (convex_closedBall (0 : ℂ) R).isPreconnected
    Ku Kv hKu hKv hcov hdisj with hall | hall
  · refine Or.inl fun x hx => ?_
    rcases hall hx.1 with hxu | hxu
    · exact hxu.2
    · obtain ⟨i, hi, w, hw, rfl⟩ := mem_iUnion₂.1 hxu
      exact hi (hedge i w hw hx)
  · refine Or.inr fun x hx => ?_
    rcases hall hx.1 with hxv | hxv
    · exact hxv.2
    · obtain ⟨i, hi, w, hw, rfl⟩ := mem_iUnion₂.1 hxv
      exact ((hcirc i).resolve_left hi) (hedge i w hw hx)

end IsHoleFamily

end FloerLinks.GrigsbyNi

end
