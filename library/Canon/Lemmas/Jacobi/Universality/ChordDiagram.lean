/-
Configuration space integrals of chord diagrams at the resolutions of double points.
-/
import Canon.Lemmas.Jacobi.Universality.ChordBounds
import Canon.Lemmas.Jacobi.Universality.Circle
import Canon.Lemmas.Jacobi.Universality.Localisation
import Canon.Lemmas.Jacobi.Universality.Namings
import Canon.Lemmas.Jacobi.Invariance.PairForm
import Canon.Lemmas.Jacobi.Invariance.Renaming
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Chord diagrams with as many chords as double points

For a diagram of `k` chords and curves with windows at `k` double points, the alternating sum of
the integrals tends, as the windows shrink, to the number of the ways to name the legs by the
branches such that chords join the two branches of a double point and the cyclic orders agree.

## Main definitions

* `Jacobi.Universality.IsCyclic`: parameters in their cyclic order.
* `Jacobi.Universality.IsMatching`: a naming of the legs of a chord diagram by the branches.

## Main results

* `Jacobi.Universality.density_eq_prod`: the density of a chord diagram is a product.
* `Jacobi.Universality.isCyclic_iff_of_near`: the cyclic order of separated points is stable.
* `Jacobi.Universality.tendsto_altSum_chordDiagram`: the limit of the alternating sum.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Filter Set
open scoped Topology Real Manifold

noncomputable section

namespace Jacobi.Universality

variable {s k : ℕ}

/-- The parameter of a branch at a double point. -/
def endParam (a b : Fin k → ℝ) (x : Fin k × Bool) : ℝ :=
  cond x.2 (a x.1) (b x.1)

/-- The parameters increase along some rotation of the natural order. -/
def IsCyclic (x : Fin s → ℝ) : Prop :=
  ∃ r : List (Fin s), r.IsRotated (List.finRange s) ∧ r.Pairwise fun i j => x i < x j

/-- The legs are named by the branches, each chord joining the branches of one double point. -/
def IsMatching (D : Diagram (Fin 0) (Fin (2 * k))) (φ : Fin (2 * k) ≃ Fin k × Bool) : Prop :=
  ∀ l, D.pair (Sum.inr l) = Sum.inr (φ.symm ((φ l).1, !(φ l).2))

/-! ### The circle of parameters -/

/-- The representative in the standard interval, shifted. -/
def turn (c x : ℝ) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (x + c)

theorem turn_mem (c x : ℝ) : turn c x ∈ Ico 0 (2 * π) := by
  simpa [turn] using toIcoMod_mem_Ico Real.two_pi_pos 0 (x + c)

theorem exists_turn_eq (c x : ℝ) : ∃ m : ℤ, turn c x = x + c + m * (2 * π) :=
  ⟨-toIcoDiv Real.two_pi_pos 0 (x + c), by
    rw [turn, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]; push_cast; ring⟩

theorem circleDist_turn (c x y : ℝ) : circleDist (turn c x) (turn c y) = circleDist x y := by
  obtain ⟨m, hm⟩ := exists_turn_eq c x
  obtain ⟨n, hn⟩ := exists_turn_eq c y
  rw [hm, hn, circleDist_add_turns, circleDist_comm, circleDist_add_turns, circleDist_comm]
  simp [circleDist]

theorem turn_of_lt {c x : ℝ} (hx : 0 ≤ x + c) (h : x + c < 2 * π) : turn c x = x + c :=
  (toIcoMod_eq_self Real.two_pi_pos).2 ⟨hx, by linarith⟩

theorem turn_of_le {c x : ℝ} (hx : 2 * π ≤ x + c) (h : x + c < 4 * π) :
    turn c x = x + c - 2 * π := by
  rw [turn, ← toIcoMod_sub, toIcoMod_eq_self]
  exact ⟨by linarith, by linarith⟩

/-- A sorted list splits at every bound. -/
theorem exists_split {α : Type*} (f : α → ℝ) (B : ℝ) {L : List α}
    (h : L.Pairwise fun i j => f i < f j) :
    ∃ L₁ L₂, L = L₁ ++ L₂ ∧ (∀ i ∈ L₁, f i < B) ∧ ∀ i ∈ L₂, B ≤ f i := by
  induction L with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.pairwise_cons.1 h
    by_cases hB : f i < B
    · obtain ⟨L₁, L₂, rfl, h₁, h₂⟩ := ih hL
      exact ⟨i :: L₁, L₂, rfl, by simpa [hB] using h₁, h₂⟩
    · refine ⟨[], i :: L, rfl, by simp, fun j hj => ?_⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · exact not_lt.1 hB
      · exact (not_lt.1 hB).trans (hi j hj).le

/-- A cyclic order stays when the circle turns. -/
theorem IsCyclic.turn {x : Fin s → ℝ} (hx : ∀ l, x l ∈ Ico 0 (2 * π)) (h : IsCyclic x) {c : ℝ}
    (hc : c ∈ Ico 0 (2 * π)) : IsCyclic fun l => turn c (x l) := by
  obtain ⟨L, hL, hp⟩ := h
  obtain ⟨L₁, L₂, rfl, h₁, h₂⟩ := exists_split x (2 * π - c) hp
  refine ⟨L₂ ++ L₁, List.isRotated_append.trans hL, ?_⟩
  obtain ⟨p₁, p₂, -⟩ := List.pairwise_append.1 hp
  have e₁ : ∀ i ∈ L₁, Universality.turn c (x i) = x i + c := fun i hi =>
    turn_of_lt (by linarith [(hx i).1, hc.1]) (by linarith [h₁ i hi])
  have e₂ : ∀ i ∈ L₂, Universality.turn c (x i) = x i + c - 2 * π := fun i hi =>
    turn_of_le (by linarith [h₂ i hi]) (by linarith [(hx i).2, hc.2])
  refine List.pairwise_append.2 ⟨?_, ?_, fun i hi j hj => ?_⟩
  · exact p₂.imp_of_mem fun hi hj hij => by beta_reduce; rw [e₂ _ hi, e₂ _ hj]; linarith
  · exact p₁.imp_of_mem fun hi hj hij => by beta_reduce; rw [e₁ _ hi, e₁ _ hj]; linarith
  · beta_reduce
    rw [e₂ i hi, e₁ j hj]
    linarith [(hx i).2, (hx j).1]

theorem isCyclic_turn_iff {x : Fin s → ℝ} (hx : ∀ l, x l ∈ Ico 0 (2 * π)) {c : ℝ}
    (hc : c ∈ Ico 0 (2 * π)) : IsCyclic (fun l => turn c (x l)) ↔ IsCyclic x := by
  refine ⟨fun h => ?_, fun h => h.turn hx hc⟩
  rcases eq_or_lt_of_le hc.1 with rfl | hc0
  · simpa [fun l => turn_of_lt (c := 0) (x := x l) (by simpa using (hx l).1)
      (by simpa using (hx l).2)] using h
  · have h2 := h.turn (fun l => turn_mem c (x l)) (c := 2 * π - c)
      ⟨by linarith [hc.2], by linarith⟩
    have e : (fun l => Universality.turn (2 * π - c) (Universality.turn c (x l))) = x := by
      funext l
      rcases lt_or_ge (x l + c) (2 * π) with hl | hl
      · rw [turn_of_lt (by linarith [(hx l).1]) hl,
          turn_of_le (by linarith [(hx l).1]) (by linarith [(hx l).2, hc.2, Real.pi_pos])]
        ring
      · rw [turn_of_le hl (by linarith [(hx l).2, hc.2]),
          turn_of_lt (by linarith [(hx l).1]) (by linarith [(hx l).2])]
        ring
    rwa [e] at h2

/-- Points far from the cut and from each other keep their order under small moves. -/
theorem lt_iff_lt_of_near {x y x' y' δ : ℝ} (hx : |x - y| ≤ δ) (hx' : |x' - y'| ≤ δ)
    (h : 4 * δ < |y - y'|) : x < x' ↔ y < y' := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  obtain ⟨h3, h4⟩ := abs_le.1 hx'
  constructor <;> intro hlt <;> rcases abs_cases (y - y') with ⟨e, _⟩ | ⟨e, _⟩ <;> linarith

/-- The cyclic order of points within `δ` of points more than `4 δ` apart is theirs. -/
theorem isCyclic_iff_of_near {x y : Fin s → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ l, x l ∈ Ico 0 (2 * π)) (hy : ∀ l, y l ∈ Ico 0 (2 * π))
    (hxy : ∀ l, circleDist (x l) (y l) ≤ δ)
    (hsep : ∀ l m, l ≠ m → 4 * δ < circleDist (y l) (y m)) : IsCyclic x ↔ IsCyclic y := by
  rcases Nat.lt_or_ge s 2 with hs | hs
  · have : Subsingleton (Fin s) := ⟨fun i j => Fin.ext (by omega)⟩
    have hall : ∀ z : Fin s → ℝ, IsCyclic z := fun z =>
      ⟨List.finRange s, List.IsRotated.refl _,
        (List.nodup_finRange s).imp fun {i j} hij => absurd (Subsingleton.elim i j) hij⟩
    exact iff_of_true (hall x) (hall y)
  · let o : Fin s := ⟨0, by omega⟩
    have hδπ : 4 * δ < π :=
      (hsep o ⟨1, by omega⟩ (fun e => absurd (congrArg Fin.val e) (by simp [o]))).trans_le
        (circleDist_le_pi _ _)
    set c := Universality.turn (-(y o + 2 * δ)) 0 with hc_def
    obtain ⟨n, hn⟩ := exists_turn_eq (-(y o + 2 * δ)) 0
    have hc : c ∈ Ico 0 (2 * π) := turn_mem _ _
    rw [← isCyclic_turn_iff hx hc, ← isCyclic_turn_iff hy hc]
    have hfar : ∀ l, 2 * δ ≤ circleDist (Universality.turn c (y l)) 0 := by
      intro l
      obtain ⟨m, hm⟩ := exists_turn_eq c (y l)
      rw [hm, circleDist_add_turns, hc_def, hn,
        show y l + (0 + -(y o + 2 * δ) + n * (2 * π)) = y l - (y o + 2 * δ) + n * (2 * π) by ring,
        circleDist_add_turns]
      have hself : circleDist (y o) (y o + 2 * δ) = 2 * δ := by
        unfold circleDist
        rw [show y o - (y o + 2 * δ) = -(2 * δ) by ring, QuotientAddGroup.mk_neg, norm_neg,
          (AddCircle.norm_coe_eq_abs_iff _ (by positivity)).2]
        · exact abs_of_pos (by linarith)
        · rw [abs_of_pos (by linarith : 0 < 2 * δ), abs_of_pos Real.two_pi_pos]
          linarith
      have he : circleDist (y l - (y o + 2 * δ)) 0 = circleDist (y l) (y o + 2 * δ) := by
        simp [circleDist]
      rw [he]
      rcases eq_or_ne l o with rfl | hl
      · exact hself.ge
      · linarith [hsep l o hl, circleDist_triangle (y l) (y o + 2 * δ) (y o),
          circleDist_comm (y o + 2 * δ) (y o)]
    have hnear : ∀ l, |Universality.turn c (x l) - Universality.turn c (y l)| ≤ δ := by
      intro l
      have hy' := turn_mem c (y l)
      have hx' := turn_mem c (x l)
      have hd := (circleDist_turn c (x l) (y l)).trans_le (hxy l)
      obtain ⟨m, hm⟩ := exists_eq_circleDist (Universality.turn c (x l))
        (Universality.turn c (y l))
      rw [hm] at hd
      obtain ⟨hd₁, hd₂⟩ := abs_le.1 hd
      have h₁ := (hfar l).trans (circleDist_le_abs _ _)
      rw [sub_zero, abs_of_nonneg hy'.1] at h₁
      have h₂ := (hfar l).trans_eq
        (circleDist_add_turns (Universality.turn c (y l)) 0 (-1)).symm
      have h₂' := h₂.trans (circleDist_le_abs _ _)
      rw [sub_zero, abs_of_nonpos (by push_cast; linarith [hy'.2])] at h₂'
      push_cast at h₂'
      rcases lt_trichotomy m 0 with hm0 | rfl | hm0
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        nlinarith [Real.pi_pos, hx'.1, hy'.2]
      · simpa using hd
      · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
        nlinarith [Real.pi_pos, hx'.2, hy'.1]
    have hiff : ∀ l m, l ≠ m → ((Universality.turn c (x l) < Universality.turn c (x m)) ↔
        Universality.turn c (y l) < Universality.turn c (y m)) := fun l m hlm =>
      lt_iff_lt_of_near (hnear l) (hnear m)
        ((hsep l m hlm).trans_le ((circleDist_turn c _ _).symm.trans_le (circleDist_le_abs _ _)))
    constructor <;> rintro ⟨L, hL, hp⟩ <;>
      refine ⟨L, hL, List.Pairwise.imp₂ (fun i j hne h => ?_)
        (hL.nodup_iff.2 (List.nodup_finRange s)) hp⟩
    · exact (hiff i j hne).1 h
    · exact (hiff i j hne).2 h

/-! ### The density of a chord diagram -/

theorem solidAngleForm_swap (G A B : Space) :
    Manifold.solidAngleForm G ![B, A] = -Manifold.solidAngleForm G ![A, B] := by
  have e : (![B, A] : Fin 2 → Space) = ![A, B] ∘ Equiv.swap 0 1 := by
    ext i j; fin_cases i <;> simp
  rw [e]
  exact (Manifold.solidAngleForm G).toAlternatingMap.map_swap _ (by decide)

/-- The density of a chord with the velocity of the tail reversed. -/
theorem chordDensity_eq_neg (γ : ℝ → Space) (u v : ℝ) :
    chordDensity γ u v = Manifold.solidAngleForm (γ v - γ u) ![-deriv γ u, deriv γ v] := by
  have h : ∀ G A B : Space,
      Manifold.solidAngleForm G ![-A, B] = -Manifold.solidAngleForm G ![A, B] := fun G A B => by
    have h1 := (Manifold.solidAngleForm G).toAlternatingMap.map_vecCons_smul ![B] (-1 : ℝ) A
    simpa using h1
  rw [h, solidAngleForm_swap _ (deriv γ v), neg_neg, chordDensity]

/-- The density of a chord diagram is the product over the chords. -/
theorem density_eq_prod (D : Diagram (Fin 0) (Fin (2 * k)))
    (T : Finset (HalfEdge (Fin 0) (Fin (2 * k)))) (hT : D.IsEdgeDirection T)
    {φ : Fin (2 * k) ≃ Fin k × Bool} (hφ : IsMatching D φ) (γ : ℝ → Space)
    (c : (Fin (2 * k) → ℝ) × (Fin 0 → Space)) :
    D.knotConfigurationDensity T γ c =
      ∏ j, chordDensity γ (c.1 (φ.symm (j, true))) (c.1 (φ.symm (j, false))) := by
  classical
  let ψ : HalfEdge (Fin 0) (Fin (2 * k)) ≃ Fin k × Bool :=
    (Equiv.emptySum _ _).trans φ
  let flip : Fin k × Bool → Fin k × Bool := fun x => (x.1, !x.2)
  have hψ : ∀ x, ψ.symm x = Sum.inr (φ.symm x) := fun _ => rfl
  have hpair : ∀ x, D.pair (ψ.symm x) = ψ.symm (flip x) := fun x => by
    rw [hψ, hφ, hψ]; simp [flip]
  let tail : Fin k → Bool := fun j => decide (ψ.symm (j, true) ∈ T)
  have htail : ∀ j β, ψ.symm (j, β) ∈ T ↔ β = tail j := by
    intro j β
    cases β
    · have h := hT (ψ.symm (j, true))
      rw [hpair] at h
      simp only [flip, Bool.not_true] at h
      by_cases h' : ψ.symm (j, false) ∈ T <;> simp_all [tail]
    · simp [tail]
  have hprod : ∀ F : HalfEdge (Fin 0) (Fin (2 * k)) → ℝ,
      ∏ h ∈ T, F h = ∏ j, F (ψ.symm (j, tail j)) := fun F => by
    refine Finset.prod_nbij' (fun h => (ψ h).1) (fun j => ψ.symm (j, tail j)) (by simp)
      (fun j _ => (htail j _).2 rfl) (fun h hh => ?_) (fun j _ => by simp) (fun h hh => ?_)
    all_goals
      have h' := (htail (ψ h).1 (ψ h).2).1 (by simpa using hh)
      rw [← h', ψ.symm_apply_apply]
  have hcard : T.card = k := by
    refine Eq.trans ?_ (Finset.card_fin k)
    refine Finset.card_nbij' (fun h => (ψ h).1) (fun j => ψ.symm (j, tail j)) (by simp [Set.MapsTo])
      (fun j _ => (htail j _).2 rfl) (fun h hh => ?_) (fun j _ => by simp)
    have h' := (htail (ψ h).1 (ψ h).2).1 (by simpa using hh)
    beta_reduce
    rw [← h', ψ.symm_apply_apply]
  let p := Diagram.knotPosition γ c
  let w := Diagram.knotCoordinateVector γ c
  let A : Fin k → Fin k × Bool → Space := fun j x =>
    w (ψ.symm x) (Sum.inr (φ.symm (j, !tail j))) - w (ψ.symm x) (Sum.inr (φ.symm (j, tail j)))
  let M : Fin k → Fin k × Bool → Fin k × Bool → ℝ := fun j x x' =>
    Manifold.solidAngleForm (p (Sum.inr (φ.symm (j, !tail j))) - p (Sum.inr (φ.symm (j, tail j))))
      ![A j x, A j x']
  have hzero : ∀ j x, x.1 ≠ j → A j x = 0 := fun j x hx => by
    have h : ∀ β, (j, β) ≠ x := fun β e => hx (by rw [← e])
    simp [A, w, Diagram.knotCoordinateVector, hψ, Pi.single_apply, h]
  have key : D.knotConfigurationDensity T γ c = ((2 : ℝ) ^ k)⁻¹ *
      ∑ σ : Equiv.Perm (Fin k × Bool), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ j, M j (σ (j, tail j)) (σ (j, !tail j)) := by
    rw [Diagram.knotConfigurationDensity, Diagram.directionFormValue, hcard]
    congr 1
    refine Fintype.sum_equiv ψ.permCongr _ _ fun σ => ?_
    rw [Equiv.Perm.sign_permCongr, hprod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hpair]
    simp only [M, A, w, p, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    simp only [flip, hψ]
    rfl
  rw [key]
  let σf : (Fin k → Bool) → Equiv.Perm (Fin k × Bool) := fun f =>
    Equiv.prodCongrRight fun j => if f j then Equiv.swap false true else 1
  have hsum : ∑ σ : Equiv.Perm (Fin k × Bool), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ j, M j (σ (j, tail j)) (σ (j, !tail j)) = ∑ f : Fin k → Bool,
        ((Equiv.Perm.sign (σf f) : ℤ) : ℝ) *
          ∏ j, M j ((σf f) (j, tail j)) ((σf f) (j, !tail j)) := by
    refine (Finset.sum_of_injOn σf ?_ (by simp) (fun σ _ hσ => ?_) fun _ _ => rfl).symm
    · intro f _ g _ h
      funext j
      have := congrArg (fun e : Equiv.Perm (Fin k × Bool) => e (j, true)) h
      cases hf : f j <;> cases hg : g j <;> simp [σf, hf, hg] at this ⊢
    · by_contra hne
      have hne' : ∀ j β, (σ (j, β)).1 = j := by
        intro j β
        by_contra hx
        refine hne (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_))
        rcases eq_or_ne β (tail j) with rfl | hβ
        · simp only [M]
          exact ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) (hzero _ _ hx)
        · obtain rfl : β = !tail j := by cases β <;> cases ht : tail j <;> simp_all
          simp only [M]
          exact ContinuousAlternatingMap.map_coord_zero _ (1 : Fin 2) (hzero _ _ hx)
      refine hσ ⟨fun j => decide ((σ (j, true)).2 = false), by simp, ?_⟩
      refine Equiv.ext fun ⟨j, β⟩ => Prod.ext (by simp [σf, hne']) ?_
      have hne2 : σ (j, true) ≠ σ (j, false) := fun e => by simpa using σ.injective e
      have hne3 : (σ (j, true)).2 ≠ (σ (j, false)).2 := fun e =>
        hne2 (Prod.ext (by rw [hne', hne']) e)
      cases β <;> cases h1 : (σ (j, true)).2 <;> cases h2 : (σ (j, false)).2 <;>
        simp_all [σf]
  rw [hsum]
  have hM : ∀ j, M j (j, tail j) (j, !tail j) =
      chordDensity γ (c.1 (φ.symm (j, true))) (c.1 (φ.symm (j, false))) := fun j => by
    have h1 : φ.symm (j, true) ≠ φ.symm (j, false) := by simp
    have hA : A j (j, tail j) = -deriv γ (c.1 (φ.symm (j, tail j))) ∧
        A j (j, !tail j) = deriv γ (c.1 (φ.symm (j, !tail j))) := by
      cases ht : tail j <;>
        simp [A, w, Diagram.knotCoordinateVector, hψ, ht, Pi.single_apply, h1, h1.symm]
    simp only [M, hA.1, hA.2]
    cases ht : tail j
    · rw [chordDensity_comm, chordDensity_eq_neg]
      rfl
    · rw [chordDensity_eq_neg]
      rfl
  have hterm : ∀ f : Fin k → Bool, ((Equiv.Perm.sign (σf f) : ℤ) : ℝ) *
      ∏ j, M j ((σf f) (j, tail j)) ((σf f) (j, !tail j)) =
        ∏ j, chordDensity γ (c.1 (φ.symm (j, true))) (c.1 (φ.symm (j, false))) := by
    intro f
    rw [Equiv.Perm.sign_prodCongrRight, Units.coe_prod, Int.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← hM j]
    cases hf : f j <;> cases ht : tail j <;>
      simp [σf, M, hf, ht, solidAngleForm_swap _ (A j (j, false))]
  rw [Finset.sum_congr rfl fun f _ => hterm f, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-! ### Products over boxes -/

/-- The parameters of the legs, sorted by double points. -/
def chordEquiv (φ : Fin (2 * k) ≃ Fin k × Bool) : (Fin (2 * k) → ℝ) ≃ᵐ (Fin k → ℝ × ℝ) :=
  let ψ : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.refl _)).trans
      ((Equiv.boolProdEquivSum (Fin k)).symm.trans (Equiv.prodComm _ _))).trans φ.symm
  (((MeasurableEquiv.piCongrLeft (fun _ => ℝ) ψ).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ)).trans
      ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin k)).symm.trans
        (MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.prodComm))

theorem chordEquiv_apply (φ : Fin (2 * k) ≃ Fin k × Bool) (u : Fin (2 * k) → ℝ) (j : Fin k) :
    chordEquiv φ u j = (u (φ.symm (j, true)), u (φ.symm (j, false))) :=
  rfl

theorem measurePreserving_chordEquiv (φ : Fin (2 * k) ≃ Fin k × Bool) :
    MeasurePreserving (chordEquiv φ) := by
  unfold chordEquiv
  refine (((volume_measurePreserving_piCongrLeft (fun _ => ℝ) _).symm _).trans
    (volume_measurePreserving_sumPiEquivProdPi fun _ => ℝ)).trans ?_
  refine ((volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k)).symm _).trans ?_
  exact volume_preserving_pi (f := fun _ => (Prod.swap : ℝ × ℝ → ℝ × ℝ)) fun _ =>
    Measure.measurePreserving_swap

/-- The integral of a product of functions of the chords over a box. -/
theorem setIntegral_chords (φ : Fin (2 * k) ≃ Fin k × Bool) (S : Fin k → Set (ℝ × ℝ))
    (F : Fin k → ℝ × ℝ → ℝ) :
    ∫ u in {u : Fin (2 * k) → ℝ | ∀ j, (u (φ.symm (j, true)), u (φ.symm (j, false))) ∈ S j},
        ∏ j, F j (u (φ.symm (j, true)), u (φ.symm (j, false))) = ∏ j, ∫ p in S j, F j p := by
  have h := (measurePreserving_chordEquiv φ).setIntegral_preimage_emb
    (chordEquiv φ).measurableEmbedding (fun x => ∏ j, F j (x j)) (univ.pi S)
  have hr : (volume : Measure (Fin k → ℝ × ℝ)).restrict (univ.pi S) =
      Measure.pi fun j => (volume : Measure (ℝ × ℝ)).restrict (S j) :=
    Measure.restrict_pi_pi (fun _ : Fin k => (volume : Measure (ℝ × ℝ))) S
  rw [hr, integral_fintype_prod_eq_prod] at h
  rw [← h]
  simp only [chordEquiv_apply]
  refine setIntegral_congr_set (Eventually.of_forall fun u => propext
    ⟨fun hu j _ => by rw [chordEquiv_apply]; exact hu j,
      fun hu j => by simpa [chordEquiv_apply] using hu j (mem_univ j)⟩)

/-- A product of functions of the chords is integrable on a box. -/
theorem integrableOn_chords (φ : Fin (2 * k) ≃ Fin k × Bool) {S : Fin k → Set (ℝ × ℝ)}
    {F : Fin k → ℝ × ℝ → ℝ} (hF : ∀ j, IntegrableOn (F j) (S j)) :
    IntegrableOn (fun u => ∏ j, F j (u (φ.symm (j, true)), u (φ.symm (j, false))))
      {u : Fin (2 * k) → ℝ | ∀ j, (u (φ.symm (j, true)), u (φ.symm (j, false))) ∈ S j} := by
  have h : IntegrableOn (fun x => ∏ j, F j (x j)) (univ.pi S) := by
    rw [IntegrableOn, show (volume : Measure (Fin k → ℝ × ℝ)).restrict (univ.pi S) = _ from
      Measure.restrict_pi_pi (fun _ : Fin k => (volume : Measure (ℝ × ℝ))) S]
    exact Integrable.fintype_prod fun j => hF j
  have h' := ((measurePreserving_chordEquiv φ).integrableOn_comp_preimage
    (chordEquiv φ).measurableEmbedding).2 h
  exact h'.congr_set_ae (Eventually.of_forall fun u => propext
    ⟨fun hu j _ => by rw [chordEquiv_apply]; exact hu j,
      fun hu j => by simpa [chordEquiv_apply] using hu j (mem_univ j)⟩)

/-- Forgetting the points of no trivalent vertex keeps the volume. -/
theorem measurePreserving_forget :
    MeasurePreserving (Prod.fst : (Fin s → ℝ) × (Fin 0 → Space) → Fin s → ℝ) :=
  have : IsProbabilityMeasure (volume : Measure (Fin 0 → Space)) :=
    ⟨by rw [volume_pi, Measure.pi_empty_univ]⟩
  measurePreserving_fst

theorem measurableEmbedding_forget :
    MeasurableEmbedding (Prod.fst : (Fin s → ℝ) × (Fin 0 → Space) → Fin s → ℝ) :=
  (MeasurableEquiv.mk (Equiv.prodUnique (Fin s → ℝ) (Fin 0 → Space)) measurable_fst
    (measurable_id.prodMk measurable_const)).measurableEmbedding

/-- An integral of a nonnegative function over a part of a finite union. -/
theorem setIntegral_le_sum {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) {T : Set X} {S : ι → Set X} (I : Finset ι)
    (hS : ∀ i ∈ I, MeasurableSet (S i)) (hint : ∀ i ∈ I, IntegrableOn f (S i) μ)
    (hT : T ⊆ ⋃ i ∈ I, S i) : ∫ x in T, f x ∂μ ≤ ∑ i ∈ I, ∫ x in S i, f x ∂μ := by
  have hU : MeasurableSet (⋃ i ∈ I, S i) := I.measurableSet_biUnion hS
  have hi : IntegrableOn f (⋃ i ∈ I, S i) μ := integrableOn_finset_iUnion.2 hint
  refine (setIntegral_mono_set hi (Eventually.of_forall hf) hT.eventuallyLE).trans ?_
  rw [← integral_indicator hU]
  have h : ∀ i ∈ I, Integrable ((S i).indicator f) μ := fun i hi' =>
    (hint i hi').integrable_indicator (hS i hi')
  calc ∫ x, (⋃ i ∈ I, S i).indicator f x ∂μ ≤ ∫ x, ∑ i ∈ I, (S i).indicator f x ∂μ := by
        refine integral_mono (hi.integrable_indicator hU) (integrable_finsetSum _ h) fun x => ?_
        by_cases hx : x ∈ ⋃ i ∈ I, S i
        · obtain ⟨i, hi', hxi⟩ := mem_iUnion₂.1 hx
          rw [indicator_of_mem hx]
          exact (le_of_eq (indicator_of_mem hxi f).symm).trans (Finset.single_le_sum
            (f := fun i => (S i).indicator f x)
            (fun j _ => indicator_nonneg (fun y _ => hf y) x) hi')
        · rw [indicator_of_notMem hx]
          exact Finset.sum_nonneg fun j _ => indicator_nonneg (fun y _ => hf y) x
    _ = ∑ i ∈ I, ∫ x in S i, f x ∂μ := by
        rw [integral_finsetSum _ h]
        exact Finset.sum_congr rfl fun i hi' => integral_indicator (hS i hi')

/-! ### The limit -/

theorem circleDist_turn_zero (x y : ℝ) : circleDist (turn 0 x) y = circleDist x y := by
  obtain ⟨m, hm⟩ := exists_turn_eq 0 x
  rw [hm, circleDist_add_turns, add_zero]

/-- A curve with the uniform bounds does not meet itself within a period. -/
theorem CurveBounds.injOn {γ : ℝ → Space} {P : Finset ℝ} {r η C : ℝ}
    (h : CurveBounds γ P r η C) : InjOn γ (Ico 0 (2 * π)) := by
  intro u hu v hv e
  have h1 := h.long u v
  rw [e, sub_self, norm_zero, mul_zero] at h1
  have h2 : circleDist u v ≤ 0 := by
    rcases le_total (circleDist u v) (scaleAt P r u + scaleAt P r v) with h' | h'
    · rwa [min_eq_left h'] at h1
    · rw [min_eq_right h'] at h1
      linarith [h.scaleAt_pos u, h.scaleAt_pos v]
  obtain ⟨m, hm⟩ := exists_eq_circleDist u v
  have h3 : u - v - m * (2 * π) = 0 := by
    rw [← abs_nonpos_iff]
    linarith
  have hm0 : m = 0 := by
    have h4 : |(m : ℝ)| * (2 * π) < 1 * (2 * π) := by
      rw [one_mul, ← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos]
      exact abs_lt.2 ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
    have h5 : |(m : ℝ)| < 1 := lt_of_mul_lt_mul_right h4 (by positivity)
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
  rw [hm0, Int.cast_zero, zero_mul, sub_zero] at h3
  linarith

/-- The leg at the other end of the chord. -/
def partner (D : Diagram (Fin 0) (Fin s)) (l : Fin s) : Fin s :=
  Sum.elim (fun a => a.1.elim0) id (D.pair (Sum.inr l))

theorem pair_inr (D : Diagram (Fin 0) (Fin s)) (l : Fin s) :
    D.pair (Sum.inr l) = Sum.inr (partner D l) := by
  unfold partner
  rcases D.pair (Sum.inr l) with ⟨v, i⟩ | m
  · exact v.elim0
  · rfl

/-- Legs in different parts, as many as the chords, name all the legs. -/
theorem exists_matching_of_isConfined (D : Diagram (Fin 0) (Fin (2 * k)))
    {ℓ : Fin k → Fin (2 * k)} (h : IsConfined D ℓ) :
    ∃ φ : Fin (2 * k) ≃ Fin k × Bool, IsMatching D φ ∧ ∀ j, φ.symm (j, true) = ℓ j := by
  obtain ⟨f, hedge, hf⟩ := h
  let e : Fin k × Bool → Fin (2 * k) := fun x => if x.2 then ℓ x.1 else partner D (ℓ x.1)
  have hfe : ∀ x, f (Sum.inr (e x)) = some x.1 := by
    rintro ⟨j, β⟩
    cases β
    · have h1 := hedge (Sum.inr (ℓ j))
      rw [pair_inr] at h1
      exact h1.trans (hf j)
    · exact hf j
  have hinj : Function.Injective e := by
    rintro ⟨i, β⟩ ⟨j, β'⟩ he
    obtain rfl : i = j := by simpa [hfe] using congrArg (fun l => f (Sum.inr l)) he
    cases β <;> cases β' <;> first | rfl | skip
    · exact absurd ((pair_inr D (ℓ i)).trans (congrArg Sum.inr he)) (D.pair_ne _)
    · exact absurd ((pair_inr D (ℓ i)).trans (congrArg Sum.inr he.symm)) (D.pair_ne _)
  let ψ : Fin k × Bool ≃ Fin (2 * k) := Equiv.ofBijective e
    ((Fintype.bijective_iff_injective_and_card e).2 ⟨hinj, by simp [mul_comm]⟩)
  refine ⟨ψ.symm, fun l => ?_, fun j => rfl⟩
  obtain ⟨⟨j, β⟩, rfl⟩ := ψ.surjective l
  rw [ψ.symm_apply_apply, ψ.symm_symm]
  cases β
  · have h1 := D.pair_pair (Sum.inr (ℓ j))
    rw [pair_inr] at h1
    exact h1
  · exact pair_inr D (ℓ j)

/-- The integral over the configurations with given parameters of the chords. -/
theorem setIntegral_chordDiagram (D : Diagram (Fin 0) (Fin (2 * k)))
    {φ : Fin (2 * k) ≃ Fin k × Bool} (hφ : IsMatching D φ) (γ : ℝ → Space)
    (S : Fin k → Set (ℝ × ℝ)) (F : ℝ → ℝ) (hF : ∀ (g : Fin k → ℝ), F (∏ j, g j) = ∏ j, F (g j)) :
    ∫ c in Prod.fst ⁻¹' {u : Fin (2 * k) → ℝ |
        ∀ j, (u (φ.symm (j, true)), u (φ.symm (j, false))) ∈ S j},
      F (D.knotConfigurationDensity D.edgeTails γ c) =
        ∏ j, ∫ p in S j, F (chordDensity γ p.1 p.2) := by
  rw [← setIntegral_chords φ S, ← measurePreserving_forget.setIntegral_preimage_emb
    measurableEmbedding_forget]
  simp only [density_eq_prod D _ (Invariance.isEdgeDirection_edgeTails D) hφ, hF]

/-- The integral is integrable on the configurations with given parameters of the chords. -/
theorem integrableOn_chordDiagram (D : Diagram (Fin 0) (Fin (2 * k)))
    {φ : Fin (2 * k) ≃ Fin k × Bool} (hφ : IsMatching D φ) (γ : ℝ → Space)
    {S : Fin k → Set (ℝ × ℝ)}
    (h : ∀ j, IntegrableOn (fun p => chordDensity γ p.1 p.2) (S j)) :
    IntegrableOn (D.knotConfigurationDensity D.edgeTails γ) (Prod.fst ⁻¹' {u : Fin (2 * k) → ℝ |
        ∀ j, (u (φ.symm (j, true)), u (φ.symm (j, false))) ∈ S j}) := by
  have h' := (measurePreserving_forget.integrableOn_comp_preimage measurableEmbedding_forget).2
    (integrableOn_chords φ h)
  refine h'.congr (Eventually.of_forall fun c => ?_)
  simp [density_eq_prod D _ (Invariance.isEdgeDirection_edgeTails D) hφ]

open Classical in
/-- **The alternating sum of a diagram of as many chords as double points** tends to the number of
the namings of its legs by the branches that match the chords and the cyclic order. -/
theorem tendsto_altSum_chordDiagram {D : Diagram (Fin 0) (Fin (2 * k))} (hD : UniformBounds D)
    {η C r₀ : ℝ} (hr₀ : 0 < r₀) {γ : ℝ → (Fin k → Bool) → ℝ → Space} {P : Finset ℝ}
    {a b : Fin k → ℝ} {p : Fin k → Space}
    (hγ : ∀ r ∈ Ioo 0 r₀, ResolutionBounds (γ r) P a p r η C)
    (hsep : ∀ x y, x ≠ y → 0 < circleDist (endParam a b x) (endParam a b y))
    {η₁ : ℝ} (hη₁ : 0 < η₁) {S : Fin k → Bool → ℝ}
    (hlim : ∀ j σ, ∀ δ ∈ Ioc 0 η₁, Tendsto (fun r =>
      ∫ q in (window r (a j) ∩ Ico 0 (2 * π)) ×ˢ ({v | circleDist v (b j) ≤ δ} ∩ Ico 0 (2 * π)),
        chordDensity (γ r σ) q.1 q.2) (𝓝[>] 0) (𝓝 (S j (σ j))))
    (hnear : ∀ j σ, ∀ δ ∈ Ioc 0 η₁, ∃ M, ∀ᶠ r in 𝓝[>] 0,
      IntegrableOn (fun q => chordDensity (γ r σ) q.1 q.2)
          ((window r (a j) ∩ Ico 0 (2 * π)) ×ˢ Ico 0 (2 * π)) ∧
        ∫ q in (window r (a j) ∩ Ico 0 (2 * π)) ×ˢ ({v | circleDist v (b j) ≤ δ} ∩ Ico 0 (2 * π)),
          |chordDensity (γ r σ) q.1 q.2| ≤ M)
    (hrest : ∀ j σ, ∀ δ ∈ Ioc 0 η₁, Tendsto (fun r =>
      ∫ q in (window r (a j) ∩ Ico 0 (2 * π)) ×ˢ
          (Ico 0 (2 * π) \ {v | circleDist v (b j) ≤ δ}),
        |chordDensity (γ r σ) q.1 q.2|) (𝓝[>] 0) (𝓝 0))
    {up : Fin k → Bool} (hjump : ∀ j, S j (up j) - S j (!up j) = 1) :
    Tendsto (fun r => altSum fun ε => D.knotConfigurationIntegral
      (γ r fun j => decide (ε j = up j))) (𝓝[>] 0)
      (𝓝 (namingCount (fun j β => toIcoMod Real.two_pi_pos 0 (endParam a b (j, β))) D : ℝ)) := by
  set Φ : Finset (Fin (2 * k) ≃ Fin k × Bool) := Finset.univ.filter (IsMatching D) with hΦ
  set N := (Φ.filter fun φ => IsCyclic fun l => turn 0 (endParam a b (φ l))).card
  have hN : namingCount (fun j β => toIcoMod Real.two_pi_pos 0 (endParam a b (j, β))) D = N := by
    simp only [namingCount, N, hΦ, Finset.filter_filter]
    refine congrArg Finset.card (Finset.filter_congr fun φ _ => ?_)
    simp only [IsNaming, IsMatching, IsCyclic, turn, add_zero]
  rw [hN]
  -- a radius that separates the branches
  obtain ⟨δ, hδ, hδη, hδsep⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ η₁ ∧
      ∀ x y, x ≠ y → 4 * δ < circleDist (endParam a b x) (endParam a b y) := by
    obtain ⟨d, hd, hd'⟩ : ∃ d : ℝ, 0 < d ∧
        ∀ x y, x ≠ y → d ≤ circleDist (endParam a b x) (endParam a b y) := by
      let I := Finset.univ.filter fun q : (Fin k × Bool) × (Fin k × Bool) => q.1 ≠ q.2
      let g := fun q : (Fin k × Bool) × (Fin k × Bool) =>
        circleDist (endParam a b q.1) (endParam a b q.2)
      rcases (I.image g).eq_empty_or_nonempty with h0 | h0
      · exact ⟨1, one_pos, fun x y hxy => absurd
          (Finset.mem_image_of_mem g (show (x, y) ∈ I by simp [I, hxy])) (by rw [h0]; simp)⟩
      · refine ⟨(I.image g).min' h0, ?_, fun x y hxy =>
          Finset.min'_le _ _ (Finset.mem_image_of_mem g (show (x, y) ∈ I by simp [I, hxy]))⟩
        obtain ⟨⟨x, y⟩, hq, he⟩ := Finset.mem_image.1 ((I.image g).min'_mem h0)
        rw [← he]
        exact hsep x y (by simpa [I] using hq)
    exact ⟨min η₁ (d / 5), lt_min hη₁ (by linarith), min_le_left _ _, fun x y hxy => by
      linarith [hd' x y hxy, min_le_right η₁ (d / 5)]⟩
  have hδ' : δ ∈ Ioc 0 η₁ := ⟨hδ, hδη⟩
  -- the pieces that occupy every window
  have hpiece : ∀ σ, Tendsto (fun r => windowPiece D (γ r σ) (fun j => window r (a j))
      Finset.univ) (𝓝[>] 0) (𝓝 (N * ∏ j, S j (σ j))) := by
    intro σ
    set W := fun (r : ℝ) (j : Fin k) => window r (a j) ∩ Ico 0 (2 * π)
    set Nb := fun j : Fin k => {v : ℝ | circleDist v (b j) ≤ δ}
    set K := fun (r : ℝ) (q : ℝ × ℝ) => chordDensity (γ r σ) q.1 q.2
    set SB := fun (r : ℝ) (i j : Fin k) =>
      W r j ×ˢ if j = i then Ico 0 (2 * π) \ Nb j else Ico 0 (2 * π)
    choose M hM using fun j => hnear j σ δ hδ'
    obtain ⟨C', n, β, hβ, hU⟩ := hD η C k P.card
    -- the bound on what is left
    set R := fun r : ℝ => (∑ _x : Φ, ∑ i, ∏ j, ∫ q in SB r i j, |K r q|) +
      ∑ _ℓ : Fin k → Fin (2 * k), |C'| * (r ^ β * (1 + |Real.log r|) ^ n)
    have hR : Tendsto R (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => ∑ _ℓ : Fin k → Fin (2 * k),
          |C'| * (r ^ β * (1 + |Real.log r|) ^ n)) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun (_ : Fin k → Fin (2 * k)) _ =>
          (tendsto_rpow_mul_log_pow hβ n).const_mul |C'|
      have h2 : ∀ i, Tendsto (fun r => ∏ j, ∫ q in SB r i j, |K r q|) (𝓝[>] 0) (𝓝 0) := by
        intro i
        have hb : Tendsto (fun r => (∫ q in W r i ×ˢ (Ico 0 (2 * π) \ Nb i), |K r q|) *
            ∏ j ∈ Finset.univ.erase i, (M j + 1)) (𝓝[>] 0) (𝓝 0) := by
          simpa using (hrest i σ δ hδ').mul_const (∏ j ∈ Finset.univ.erase i, (M j + 1))
        refine squeeze_zero' (Eventually.of_forall fun r => Finset.prod_nonneg fun j _ =>
          integral_nonneg fun q => abs_nonneg _) ?_ hb
        have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j,
            ∫ q in W r j ×ˢ (Ico 0 (2 * π) \ Nb j), |K r q| < 1 :=
          eventually_all.2 fun j => (hrest j σ δ hδ').eventually (eventually_lt_nhds one_pos)
        filter_upwards [hsmall, eventually_all.2 hM] with r hr1 hr2
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [SB, if_true]
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod
          (fun j _ => integral_nonneg fun q => abs_nonneg _) fun j hj => ?_)
          (integral_nonneg fun q => abs_nonneg _)
        rw [if_neg (Finset.ne_of_mem_erase hj)]
        have hsub : W r j ×ˢ Ico 0 (2 * π) =
            W r j ×ˢ (Nb j ∩ Ico 0 (2 * π)) ∪ W r j ×ˢ (Ico 0 (2 * π) \ Nb j) := by
          rw [← prod_union, inter_comm, inter_union_sdiff]
        have hmeas : MeasurableSet (W r j ×ˢ (Ico 0 (2 * π) \ Nb j)) :=
          ((isClosed_window _ _).measurableSet.inter measurableSet_Ico).prod
            (measurableSet_Ico.diff (isClosed_le (continuous_norm.comp
              (continuous_quotient_mk'.comp (continuous_id.sub continuous_const)))
                continuous_const).measurableSet)
        have hint : IntegrableOn (K r) (W r j ×ˢ Ico 0 (2 * π)) := (hr2 j).1
        rw [hsub] at hint ⊢
        rw [setIntegral_union (disjoint_left.2 fun q h h' => h'.2.2 h.2.1) hmeas
          hint.left_of_union.abs hint.right_of_union.abs]
        linarith [(hr2 j).2, (hr1 j).le]
      simpa [R] using (tendsto_finsetSum (Finset.univ : Finset Φ) fun _ _ =>
        tendsto_finsetSum Finset.univ fun i _ => h2 i).add h1
    -- the main term
    have hmain : Tendsto (fun r => (N : ℝ) *
        ∏ j, ∫ q in W r j ×ˢ (Nb j ∩ Ico 0 (2 * π)), K r q) (𝓝[>] 0) (𝓝 (N * ∏ j, S j (σ j))) :=
      (tendsto_finsetProd _ fun j _ => hlim j σ δ hδ').const_mul _
    refine hmain.congr_dist (squeeze_zero' (Eventually.of_forall fun r => dist_nonneg) ?_ hR)
    filter_upwards [eventually_all.2 hM, Ioo_mem_nhdsGT (lt_min hr₀ (by linarith : 0 < δ / 3))]
      with r hr2 hr
    have hres := hγ r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    have hrδ : 3 * r ≤ δ := by linarith [hr.2.trans_le (min_le_right r₀ (δ / 3))]
    set g := γ r σ
    have hg := hres.curve σ
    obtain ⟨hint, -, hfine⟩ := hU g P r hg le_rfl
    set f := D.knotConfigurationDensity D.edgeTails g
    set Ω := D.knotConfigurationDomain g
    set E := Ω ∩ {c | occupied (fun j => window r (a j)) c.1 = Finset.univ}
    -- near two branches are only equal parameters
    have huniq : ∀ (x : ℝ) (q q' : Fin k × Bool), circleDist x (endParam a b q) ≤ δ →
        circleDist x (endParam a b q') ≤ δ → q = q' := fun x q q' h h' => by
      by_contra hne
      linarith [hδsep q q' hne, circleDist_triangle (endParam a b q) x (endParam a b q'),
        circleDist_comm (endParam a b q) x]
    let box : (Fin k → Set (ℝ × ℝ)) → (Fin (2 * k) ≃ Fin k × Bool) →
        Set ((Fin (2 * k) → ℝ) × (Fin 0 → Space)) := fun T φ =>
      Prod.fst ⁻¹' {u | ∀ j, (u (φ.symm (j, true)), u (φ.symm (j, false))) ∈ T j}
    let T₀ : Fin k → Set (ℝ × ℝ) := fun j => W r j ×ˢ (Nb j ∩ Ico 0 (2 * π))
    -- the configurations in a box are near the branches
    have hbox : ∀ φ, ∀ c ∈ box T₀ φ, ∀ l,
        c.1 l ∈ Ico 0 (2 * π) ∧ circleDist (c.1 l) (endParam a b (φ l)) ≤ δ := by
      intro φ c hc l
      obtain ⟨⟨j, β⟩, rfl⟩ := φ.symm.surjective l
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc j
      rw [φ.apply_symm_apply]
      cases β
      · exact ⟨h4, h3⟩
      · exact ⟨h2, le_trans (by exact h1) hrδ⟩
    have hord : ∀ φ, ∀ c ∈ box T₀ φ,
        (IsCyclic c.1 ↔ IsCyclic fun l => turn 0 (endParam a b (φ l))) := fun φ c hc =>
      isCyclic_iff_of_near hδ (fun l => (hbox φ c hc l).1) (fun l => turn_mem _ _)
        (fun l => by rw [circleDist_comm, circleDist_turn_zero, circleDist_comm]
                     exact (hbox φ c hc l).2)
        fun l m hlm => by
          rw [circleDist_turn_zero, circleDist_comm, circleDist_turn_zero, circleDist_comm]
          exact hδsep _ _ fun e => hlm (φ.injective e)
    have hdom : ∀ φ, Ω ∩ box T₀ φ =
        if IsCyclic (fun l => turn 0 (endParam a b (φ l))) then box T₀ φ else ∅ := by
      intro φ
      split_ifs with hc'
      · refine inter_eq_right.2 fun c hc => ⟨fun l => (hbox φ c hc l).1, (hord φ c hc).2 hc', ?_⟩
        rintro (v | l) (v' | m) e
        · exact v.elim0
        · exact v.elim0
        · exact v'.elim0
        · refine congrArg Sum.inr (φ.injective (huniq _ _ _ (hbox φ c hc l).2 ?_))
          rw [hg.injOn (hbox φ c hc l).1 (hbox φ c hc m).1 e]
          exact (hbox φ c hc m).2
      · exact eq_empty_of_forall_notMem fun c ⟨h1, h2⟩ => hc' ((hord φ c h2).1 h1.2.1)
    set A := fun φ : Fin (2 * k) ≃ Fin k × Bool => Ω ∩ box T₀ φ
    have hAE : ∀ φ, A φ ⊆ E := fun φ c hc => ⟨hc.1, Finset.eq_univ_iff_forall.2 fun j =>
      mem_occupied.2 ⟨φ.symm (j, true), (hc.2 j).1.1⟩⟩
    have hdisj : Pairwise fun φ φ' => Disjoint (A φ) (A φ') := fun φ φ' hne =>
      disjoint_left.2 fun c hc hc' => hne (Equiv.ext fun l =>
        huniq (c.1 l) _ _ (hbox φ c hc.2 l).2 (hbox φ' c hc'.2 l).2)
    have hΩ := measurableSet_domain D hg.smooth.continuous
    have hboxm : ∀ T : Fin k → Set (ℝ × ℝ), (∀ j, MeasurableSet (T j)) → ∀ φ,
        MeasurableSet (box T φ) := fun T hT φ => by
      simp only [box, ofPred_forall]
      exact measurable_fst (MeasurableSet.iInter fun j =>
        (hT j).preimage ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
    have hNb : ∀ j, MeasurableSet (Nb j) := fun j => (isClosed_le (continuous_norm.comp
      (continuous_quotient_mk'.comp (continuous_id.sub continuous_const)))
        continuous_const).measurableSet
    have hWm : ∀ j, MeasurableSet (W r j) := fun j =>
      (isClosed_window _ _).measurableSet.inter measurableSet_Ico
    have hSBm : ∀ i j, MeasurableSet (SB r i j) := fun i j => by
      simp only [SB]
      split_ifs
      · exact (hWm j).prod (measurableSet_Ico.diff (hNb j))
      · exact (hWm j).prod measurableSet_Ico
    have hSBs : ∀ i j, SB r i j ⊆ W r j ×ˢ Ico 0 (2 * π) := fun i j => by
      simp only [SB]
      split_ifs
      · exact prod_mono_right sdiff_subset
      · exact subset_rfl
    have hAm : ∀ φ, MeasurableSet (A φ) := fun φ =>
      hΩ.inter (hboxm _ (fun j => (hWm j).prod ((hNb j).inter measurableSet_Ico)) φ)
    have hEint : IntegrableOn f E := hint.mono_set inter_subset_left
    -- the main term is the integral over the boxes
    have hsumA : ∑ φ ∈ Φ, ∫ c in A φ, f c =
        N * ∏ j, ∫ q in W r j ×ˢ (Nb j ∩ Ico 0 (2 * π)), K r q := by
      simp only [N, A, hdom, apply_ite (fun s => ∫ c in s, f c), setIntegral_empty,
        ← Finset.sum_filter]
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun φ hφ => ?_
      exact setIntegral_chordDiagram D (Finset.mem_filter.1 (Finset.mem_filter.1 hφ).1).2 g T₀ id
        fun _ => rfl
    -- the rest is in the other boxes or near two centres on one chord
    let U : (Φ × Fin k) ⊕ {ℓ : Fin k → Fin (2 * k) // ¬ IsConfined D ℓ} →
        Set ((Fin (2 * k) → ℝ) × (Fin 0 → Space)) :=
      Sum.elim (fun x => Ω ∩ box (SB r x.2) x.1.1) fun ℓ =>
        Ω ∩ {c | ∀ j, ‖g (c.1 (ℓ.1 j)) - p j‖ ≤ C * r}
    have hcover : E \ ⋃ φ ∈ Φ, A φ ⊆ ⋃ x ∈ Finset.univ, U x := by
      rintro c ⟨⟨hcΩ, hocc⟩, hcA⟩
      have hl : ∀ j, ∃ l, c.1 l ∈ window r (a j) := fun j =>
        mem_occupied.1 (by rw [hocc]; exact Finset.mem_univ j)
      choose ℓ hℓ using hl
      simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
      by_cases hconf : IsConfined D ℓ
      · obtain ⟨φ, hφ, hφℓ⟩ := exists_matching_of_isConfined D hconf
        have hφΦ : φ ∈ Φ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hφ⟩
        obtain ⟨i, hi⟩ : ∃ i, c.1 (φ.symm (i, false)) ∉ Nb i := by
          by_contra! h
          exact hcA (mem_iUnion₂.2 ⟨φ, hφΦ, hcΩ, fun j =>
            ⟨⟨by rw [hφℓ]; exact hℓ j, hcΩ.1 _⟩, h j, hcΩ.1 _⟩⟩)
        refine ⟨Sum.inl (⟨φ, hφΦ⟩, i), hcΩ, fun j => ⟨⟨by rw [hφℓ]; exact hℓ j, hcΩ.1 _⟩, ?_⟩⟩
        split_ifs with hji
        · subst hji
          exact ⟨hcΩ.1 _, hi⟩
        · exact hcΩ.1 _
      · exact ⟨Sum.inr ⟨ℓ, hconf⟩, hcΩ, fun j => hres.near σ j _ (hℓ j)⟩
    have hUm : ∀ x, MeasurableSet (U x) := by
      rintro (x | ℓ)
      · exact hΩ.inter (hboxm _ (hSBm _) _)
      · refine hΩ.inter ?_
        simp only [ofPred_forall]
        exact MeasurableSet.iInter fun j => (isClosed_le ((((hg.smooth.continuous).comp
          ((continuous_apply (ℓ.1 j)).comp continuous_fst)).sub continuous_const).norm)
            continuous_const).measurableSet
    have hUsub : ∀ x, U x ⊆ Ω := by
      rintro (x | ℓ) <;> exact inter_subset_left
    have hUint : ∀ x ∈ Finset.univ, IntegrableOn (fun c => |f c|) (U x) := fun x _ =>
      (hint.mono_set (hUsub x)).abs
    have hUle : ∑ x, ∫ c in U x, |f c| ≤ R r := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      refine add_le_add (Finset.sum_le_sum fun φ _ => Finset.sum_le_sum fun i _ => ?_) ?_
      · have hφ : IsMatching D φ.1 := (Finset.mem_filter.1 φ.2).2
        refine (setIntegral_mono_set (integrableOn_chordDiagram D hφ g fun j =>
          IntegrableOn.mono_set (hr2 j).1 (hSBs i j)).abs
          (Eventually.of_forall fun c => abs_nonneg _)
            inter_subset_right.eventuallyLE).trans_eq ?_
        exact setIntegral_chordDiagram D hφ g _ abs fun _ => Finset.abs_prod _ _
      · refine le_trans (Finset.sum_le_sum fun ℓ _ => ?_) ((Finset.sum_map _
          (Function.Embedding.subtype _) _).symm.trans_le (Finset.sum_le_univ_sum_of_nonneg
            fun ℓ => by have := hr.1; positivity))
        refine (hfine p ℓ.1 (hres.centre σ) ℓ.2).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (by have := hr.1; positivity)
    show dist _ (∫ c in E, f c) ≤ _
    rw [dist_comm, Real.dist_eq, ← hsumA, ← integral_biUnion_finset Φ (fun φ _ => hAm φ)
      (hdisj.set_pairwise _) fun φ _ => hEint.mono_set (hAE φ)]
    rw [← setIntegral_sdiff (Φ.measurableSet_biUnion fun φ _ => hAm φ) hEint
      (iUnion₂_subset fun φ _ => hAE φ)]
    exact abs_integral_le_integral_abs.trans ((setIntegral_le_sum (fun c => abs_nonneg _)
      Finset.univ (fun x _ => hUm x) hUint hcover).trans hUle)
  -- the alternating sum
  have hσ : ∀ ε : Fin k → Bool, ∏ j, S j (decide (ε j = up j)) *
      (if ε j then 1 else -1) = (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        ∏ j, S j (decide (ε j = up j)) := fun ε => by
    rw [Finset.prod_mul_distrib, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_comm]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    simp
  have hsum : altSum (fun ε : Fin k → Bool => (N : ℝ) * ∏ j, S j (decide (ε j = up j))) = N := by
    simp only [altSum, ← mul_smul_comm, ← Finset.mul_sum]
    rw [← Finset.sum_congr rfl (fun ε _ => hσ ε), ← Fintype.prod_sum (fun j (β : Bool) =>
      S j (decide (β = up j)) * (if β then (1 : ℝ) else -1)), Finset.prod_eq_one, mul_one]
    intro j _
    rw [Fintype.sum_bool]
    have h1 := hjump j
    cases hu : up j <;> rw [hu] at h1 <;> simp at h1 ⊢ <;> linarith
  rw [← hsum]
  refine Tendsto.congr' ?_ (tendsto_finsetSum _ fun ε _ =>
    (hpiece fun j => decide (ε j = up j)).const_smul _)
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  have hres := hγ r hr
  refine (altSum_integral_eq D (W := fun j => window r (a j))
    (γ := fun ε => γ r fun j => decide (ε j = up j)) (fun ε ε' x h => hres.isLocal _ _ x
      fun j hj => by rw [h j hj]) (fun j => isClosed_window _ _)
    (fun ε => (hres.curve _).smooth.continuous) fun ε => ?_).symm
  obtain ⟨C', n, β, -, hU⟩ := hD η C k P.card
  exact (hU _ P r (hres.curve _) le_rfl).1

variable {K : Knot.MarkedSingularLink 𝓘(ℝ, Space) Space 1 k}

/-- The branches of a singular knot have distinct parameters. -/
theorem circleDist_endParam_pos {x y : Fin k × Bool} (h : x ≠ y) :
    0 < circleDist (endParam (fun j => (K.branch j true).2) (fun j => (K.branch j false).2) x)
      (endParam (fun j => (K.branch j true).2) (fun j => (K.branch j false).2) y) := by
  have e : ∀ z : Fin k × Bool,
      endParam (fun j => (K.branch j true).2) (fun j => (K.branch j false).2) z =
        (K.branch z.1 z.2).2 := by
    rintro ⟨j, β⟩
    cases β <;> rfl
  refine (circleDist_nonneg _ _).lt_of_ne fun h0 => h (branchParam_injective K ?_)
  obtain ⟨m, hm⟩ := exists_eq_circleDist
    (endParam (fun j => (K.branch j true).2) (fun j => (K.branch j false).2) x)
    (endParam (fun j => (K.branch j true).2) (fun j => (K.branch j false).2) y)
  rw [← h0, eq_comm, abs_eq_zero, e, e] at hm
  refine (toIcoMod_eq_toIcoMod _).2 ⟨-m, ?_⟩
  rw [zsmul_eq_mul]
  push_cast
  linarith

/-- The count for the parameters of a singular knot. -/
theorem namingCount_endParam (D : Diagram (Fin 0) (Fin (2 * k))) :
    namingCount (fun j β => toIcoMod Real.two_pi_pos 0
      (endParam (fun j => (K.branch j true).2) (fun j => (K.branch j false).2) (j, β))) D =
      namingCount (branchParam K) D := by
  congr 1
  funext j β
  cases β <;> rfl

end Jacobi.Universality
