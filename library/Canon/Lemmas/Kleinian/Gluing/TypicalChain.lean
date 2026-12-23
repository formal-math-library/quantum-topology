/-
The chain argument at typical points: a strict contraction of the composite of the operators.
-/
import Canon.Lemmas.Kleinian.Gluing.Chain
import Canon.Lemmas.Kleinian.Gluing.Theorem
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-!
# Chains of short curves at typical points

Each `x` has a space of points `Pt x`, on which a differential `φ` is a measure `m x φ` of total
mass at least its norm, and the points over `T x` go down to those over `x` by `π x`.  If little
norm is lost along a segment of the orbit, the measure at the top of the segment is almost at
most the pullback of each measure below, so some point at the top stays typical all the way down.

At a typical point at the bottom some short curve passes within bounded displacement.  A curve
that is short enough for this bound is joined, at a typical point one step up, to a curve that is
no longer and no farther.  The two bounds depend on one another, which a gap in the lengths at
the bottom resolves.  So a chain of joined curves climbs the segment, all of them short at the
bottom, where there are boundedly many: a long segment closes a cycle.

## Main results

* `Kleinian.Gluing.measure_preimage_descend_le`: the measures along a segment of small loss.
* `Kleinian.Gluing.exists_joined_chain`: the chain above a typical point.
* `Kleinian.Gluing.exists_norm_composite_le_of_typical`: a composite of the operators is a
  uniform strict contraction.
* `Kleinian.Gluing.existsUnique_isFixedPt_of_typical`: the gluing map has exactly one fixed
  point.
-/

open Filter Topology Function MeasureTheory Set

namespace Kleinian.Gluing

variable {X : Type*} [MetricSpace X] {T : X → X}
variable {Q : X → Type*} [∀ x, NormedAddCommGroup (Q x)] [∀ x, NormedSpace ℂ (Q x)]
variable {θ : ∀ x, Q (T x) →ₗ[ℂ] Q x} {Pt : X → Type*}

/-- The point under a point at the top of a segment of the orbit. -/
def descendPoint (π : ∀ x, Pt (T x) → Pt x) : ∀ n x, Pt (T^[n] x) → Pt x
  | 0, _ => id
  | n + 1, x => fun z => π x (descendPoint π n (T x) z)

omit [MetricSpace X] in
/-- Composites of operators that do not increase norms do not increase them. -/
theorem norm_composite_le (hθ : ∀ x φ, ‖θ x φ‖ ≤ ‖φ‖) :
    ∀ n x φ, ‖composite θ n x φ‖ ≤ ‖φ‖
  | 0, _, _ => le_rfl
  | n + 1, x, φ => (hθ x _).trans (norm_composite_le hθ n (T x) φ)

variable [∀ x, MeasurableSpace (Pt x)] (m : ∀ x, Q x → Measure (Pt x))
  (π : ∀ x, Pt (T x) → Pt x)

omit [MetricSpace X] in
/-- If each operator loses at least what the preimage of a set has beyond the set, so does their
composite along a segment. -/
theorem measure_preimage_descend_le (hθ : ∀ x φ, ‖θ x φ‖ ≤ ‖φ‖)
    (hdown : ∀ x φ A, m (T x) φ (π x ⁻¹' A) ≤
      m x (θ x φ) A + ENNReal.ofReal (‖φ‖ - ‖θ x φ‖)) :
    ∀ n x φ A, m (T^[n] x) φ (descendPoint π n x ⁻¹' A) ≤
      m x (composite θ n x φ) A + ENNReal.ofReal (‖φ‖ - ‖composite θ n x φ‖)
  | 0, _, _, _ => le_self_add
  | n + 1, x, φ, A => by
    refine (measure_preimage_descend_le hθ hdown n (T x) φ (π x ⁻¹' A)).trans ?_
    refine (add_le_add_left (hdown x _ A) _).trans ?_
    rw [add_assoc, ← ENNReal.ofReal_add (sub_nonneg.2 (hθ x _))
      (sub_nonneg.2 (norm_composite_le hθ n (T x) φ))]
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    exact le_of_eq (by rw [sub_add_sub_comm, add_comm ‖composite θ n (T x) φ‖,
      add_sub_add_right_eq_sub]; rfl)

variable {C : Type*} {ℓ : X → C → ℝ} {near : ∀ x, ℝ → Pt x → C → Prop} {joined : C → C → Prop}

/-- If one step joins the short curves near a typical point to no longer ones one step up, then
over all but a small set of points at the top of a segment of small loss a short curve starts a
chain of joined curves that climbs the segment. -/
theorem exists_joined_chain {D κ R ε' η : ℝ} (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    (hT : LipschitzWith 1 T) (hθ : ∀ x φ, ‖θ x φ‖ ≤ ‖φ‖)
    (hdown : ∀ x φ A, m (T x) φ (π x ⁻¹' A) ≤
      m x (θ x φ) A + ENNReal.ofReal (‖φ‖ - ‖θ x φ‖))
    (hjoin : ∀ x φ, dist x (T x) ≤ D → ‖φ‖ ≤ 1 → ‖φ‖ - ‖θ x φ‖ < η →
      ∃ B, m (T x) φ B ≤ ENNReal.ofReal κ ∧ ∀ z ∉ B, ∀ c, ℓ x c < ε' → near x R (π x z) c →
        ∃ c', joined c c' ∧ ℓ (T x) c' ≤ ℓ x c ∧ near (T x) R z c') :
    ∀ (n : ℕ) x φ, dist x (T x) ≤ D → ‖φ‖ ≤ 1 → ‖φ‖ - ‖composite θ n x φ‖ < η →
      ∃ B, m (T^[n] x) φ B ≤ ENNReal.ofReal (n * (κ + η)) ∧ ∀ z ∉ B, ∀ c, ℓ x c < ε' →
        near x R (descendPoint π n x z) c → ∃ g : ℕ → C, g 0 = c ∧
          (∀ j < n, joined (g j) (g (j + 1))) ∧ ∀ j ≤ n, ℓ (T^[j] x) (g j) ≤ ℓ x c := by
  intro n
  induction n with
  | zero =>
    intro x φ _ _ _
    exact ⟨∅, measure_empty.trans_le zero_le, fun _ _ c _ _ =>
      ⟨fun _ => c, rfl, fun j hj => absurd hj (by omega),
      fun j hj => by rw [Nat.le_zero.1 hj]; rfl⟩⟩
  | succ n ih =>
    intro x φ hx hφ hloss
    have hTx : dist (T x) (T (T x)) ≤ D := le_trans (by simpa using hT.dist_le_mul x (T x)) hx
    have h1 := hθ x (composite θ n (T x) φ)
    have h2 := norm_composite_le hθ n (T x) φ
    have h3 := lt_of_le_of_lt (sub_le_sub_left h1 _) hloss
    obtain ⟨B, hB, hBgood⟩ := ih (T x) φ hTx hφ h3
    obtain ⟨B₀, hB₀, hB₀good⟩ :=
      hjoin x _ hx (h2.trans hφ) (lt_of_le_of_lt (sub_le_sub_right h2 _) hloss)
    refine ⟨B ∪ descendPoint π n (T x) ⁻¹' B₀, ?_, fun z hz c hc hd => ?_⟩
    · refine (measure_union_le (μ := m (T^[n + 1] x) φ) _ _).trans ?_
      refine (add_le_add hB ((measure_preimage_descend_le m π hθ hdown n (T x) φ B₀).trans
        (add_le_add hB₀ (ENNReal.ofReal_le_ofReal h3.le)))).trans ?_
      rw [← ENNReal.ofReal_add hκ hη, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by push_cast; ring))
    · obtain ⟨c', hcc', hℓ', hd'⟩ := hB₀good _ (fun h => hz (Or.inr h)) c hc hd
      obtain ⟨g, hg0, hgj, hgℓ⟩ := hBgood z (fun h => hz (Or.inl h)) c' (hℓ'.trans_lt hc) hd'
      refine ⟨fun j => Nat.casesOn j c g, rfl, fun j hj => ?_, fun j hj => ?_⟩
      · cases j with
        | zero => show joined c (g 0); rwa [hg0]
        | succ j => exact hgj j (by omega)
      · cases j with
        | zero => exact le_rfl
        | succ j => exact (hgℓ j (by omega)).trans hℓ'

/-- **Typical points force a contraction.**  If at a typical point some curve as short as one
likes passes within a bound that depends on the shortness, if a curve short enough for a bound is
joined one step up to a curve that is no longer and within the same bound, if there are at most
`N` short curves and no chain of joined curves closes up, then the composite of `N + 1` operators
is a uniform strict contraction at the points that `T` moves by at most `D`. -/
theorem exists_norm_composite_le_of_typical (hT : LipschitzWith 1 T)
    (hθ : ∀ x φ, ‖θ x φ‖ ≤ ‖φ‖) (hmass : ∀ x φ, ENNReal.ofReal ‖φ‖ ≤ m x φ univ)
    (hdown : ∀ x φ A, m (T x) φ (π x ⁻¹' A) ≤
      m x (θ x φ) A + ENNReal.ofReal (‖φ‖ - ‖θ x φ‖))
    {D ε₀ : ℝ} (hD : 0 ≤ D) (hε₀ : 0 < ε₀) {N : ℕ}
    (hℓ : ∀ x y c, ℓ y c ≤ Real.exp (2 * dist x y) * ℓ x c)
    (hfin : ∀ x, ∃ S : Finset C, S.card ≤ N ∧ ∀ c, ℓ x c < ε₀ → c ∈ S)
    (hshort : ∀ κ > 0, ∀ ε > 0, ∃ R : ℝ, ∃ η > 0, ∀ x φ, dist x (T x) ≤ D → ‖φ‖ ≤ 1 →
      ‖φ‖ - ‖θ x φ‖ < η → ∃ B, m (T x) φ B ≤ ENNReal.ofReal κ ∧
        ∀ z ∉ B, ∃ c, ℓ x c < ε ∧ near x R (π x z) c)
    (hjoin : ∀ κ > 0, ∀ R : ℝ, ∃ ε' > 0, ∃ η > 0, ∀ x φ, dist x (T x) ≤ D → ‖φ‖ ≤ 1 →
      ‖φ‖ - ‖θ x φ‖ < η → ∃ B, m (T x) φ B ≤ ENNReal.ofReal κ ∧
        ∀ z ∉ B, ∀ c, ℓ x c < ε' → near x R (π x z) c →
          ∃ c', joined c c' ∧ ℓ (T x) c' ≤ ℓ x c ∧ near (T x) R z c')
    (hacyclic : ∀ c, ¬ Relation.TransGen joined c c) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ x, dist x (T x) ≤ D → ∀ φ, ‖composite θ (N + 1) x φ‖ ≤ c * ‖φ‖ := by
  classical
  set κ : ℝ := 1 / (4 * ((N : ℝ) + 2)) with hκ
  have hκ0 : 0 < κ := by positivity
  choose R ηs hηs hshort using hshort κ hκ0
  choose thr hthr ηj hηj hjoin using hjoin κ hκ0
  set E := Real.exp (2 * (((N : ℝ) + 1) * D)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- each threshold is below what the bound at the threshold before needs
  let next : {e : ℝ // 0 < e} → {e : ℝ // 0 < e} :=
    fun e => ⟨min e.1 (thr (R e.1 e.2)), lt_min e.2 (hthr _)⟩
  let e : ℕ → {e : ℝ // 0 < e} := fun k => next^[k] ⟨ε₀ / E, div_pos hε₀ hE0⟩
  have he_succ : ∀ k, (e (k + 1)).1 = min (e k).1 (thr (R (e k).1 (e k).2)) := fun k => by
    simp only [e, Function.iterate_succ_apply', next]
  have he : Antitone fun k => (e k).1 :=
    antitone_nat_of_succ_le fun k => (he_succ k).trans_le (min_le_left _ _)
  let η' : ℕ → ℝ := fun k => min (ηs _ (e k).2) (ηj (R (e k).1 (e k).2))
  let η := min κ ((Finset.range (N + 1)).inf' (by simp) η')
  have hη : 0 < η :=
    lt_min hκ0 ((Finset.lt_inf'_iff _).2 fun k _ => lt_min (hηs _ _) (hηj _))
  refine ⟨max (1 - η) 0, le_max_right _ _, max_lt (by linarith) one_pos, fun x hx φ₀ => ?_⟩
  rcases eq_or_ne φ₀ 0 with rfl | hφ₀
  · rw [map_zero, norm_zero, norm_zero, mul_zero]
  set φ := ((‖φ₀‖⁻¹ : ℝ) : ℂ) • φ₀ with hφ
  have hnorm : ‖φ‖ = 1 := by
    rw [hφ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hφ₀)]
  suffices h : η ≤ ‖φ‖ - ‖composite θ (N + 1) x φ‖ by
    have hscale : ‖composite θ (N + 1) x φ‖ = ‖composite θ (N + 1) x φ₀‖ / ‖φ₀‖ := by
      rw [hφ, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_eq_div]
    have h' : ‖composite θ (N + 1) x φ₀‖ / ‖φ₀‖ ≤ max (1 - η) 0 :=
      le_trans (by linarith) (le_max_left _ _)
    exact (div_le_iff₀ (norm_pos_iff.2 hφ₀)).1 h'
  by_contra hlt
  push Not at hlt
  -- a gap in the lengths at the bottom
  obtain ⟨S, hS, hSmem⟩ := hfin x
  obtain ⟨k, hk, hgap⟩ := exists_gap (f := ℓ x) he hS fun c hc => hSmem c
    (hc.trans_le (div_le_self hε₀.le (Real.one_le_exp (by positivity))))
  have hηk : η ≤ η' k :=
    (min_le_right _ _).trans (Finset.inf'_le η' (Finset.mem_range.2 (by omega)))
  -- the sets to be avoided at the top
  have h1 := hθ x (composite θ N (T x) φ)
  have h2 := norm_composite_le hθ N (T x) φ
  have h3 := lt_of_le_of_lt (sub_le_sub_left h1 _) hlt
  obtain ⟨B₁, hB₁, hgood₁⟩ := hshort (e k).1 (e k).2 x _ hx (h2.trans hnorm.le)
    ((lt_of_le_of_lt (sub_le_sub_right h2 _) hlt).trans_le (hηk.trans (min_le_left _ _)))
  obtain ⟨B, hB, hgood⟩ := exists_joined_chain m π hκ0.le hη.le hT hθ hdown
    (fun y ψ hy hψ hl => hjoin (R (e k).1 (e k).2) y ψ hy hψ
      (hl.trans_le (hηk.trans (min_le_right _ _)))) (N + 1) x φ hx hnorm.le hlt
  obtain ⟨z, hz⟩ : ∃ z, z ∉ B ∪ descendPoint π N (T x) ⁻¹' B₁ := by
    by_contra hall
    push Not at hall
    have hle : m (T^[N + 1] x) φ univ ≤
        ENNReal.ofReal (((N + 1 : ℕ) : ℝ) * (κ + η)) + ENNReal.ofReal (κ + η) := by
      refine (measure_mono fun z _ => hall z).trans ((measure_union_le _ _).trans ?_)
      refine add_le_add hB ((measure_preimage_descend_le m π hθ hdown N (T x) φ B₁).trans ?_)
      rw [ENNReal.ofReal_add hκ0.le hη.le]
      exact add_le_add hB₁ (ENNReal.ofReal_le_ofReal h3.le)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hle
    have hone := (hmass (T^[N + 1] x) φ).trans hle
    rw [hnorm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hone
    have hκη : η ≤ κ := min_le_left _ _
    have hκN : κ * (4 * ((N : ℝ) + 2)) = 1 := by
      rw [hκ]; exact one_div_mul_cancel (by positivity)
    push_cast at hone
    nlinarith
  obtain ⟨c, hcℓ, hcd⟩ := hgood₁ _ (fun h => hz (Or.inr h))
  have hclow := hgap c hcℓ
  obtain ⟨g, -, hgj, hgℓ⟩ := hgood z (fun h => hz (Or.inl h)) c
    (hclow.trans_le ((he_succ k).trans_le (min_le_right _ _))) hcd
  -- every curve of the chain is short at the bottom
  have hdist : ∀ j, dist (T^[j] x) x ≤ (j : ℝ) * D := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      calc dist (T^[j + 1] x) x ≤ dist (T (T^[j] x)) (T x) + dist (T x) x := by
            rw [Function.iterate_succ_apply']; exact dist_triangle _ _ _
        _ ≤ dist (T^[j] x) x + D :=
            add_le_add (by simpa using hT.dist_le_mul (T^[j] x) x) (by rwa [dist_comm])
        _ ≤ ((j + 1 : ℕ) : ℝ) * D := by push_cast; linarith
  have hgS : ∀ j ≤ N + 1, g j ∈ S := fun j hj => hSmem _ <| by
    have hexp : Real.exp (2 * dist (T^[j] x) x) ≤ E := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((hdist j).trans ?_) zero_le_two)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hD
    calc ℓ x (g j) ≤ Real.exp (2 * dist (T^[j] x) x) * ℓ (T^[j] x) (g j) := hℓ _ _ _
      _ < Real.exp (2 * dist (T^[j] x) x) * (e 0).1 :=
          mul_lt_mul_of_pos_left (((hgℓ j hj).trans_lt hcℓ).trans_le (he (Nat.zero_le k)))
            (Real.exp_pos _)
      _ ≤ E * (e 0).1 := mul_le_mul_of_nonneg_right hexp (e 0).2.le
      _ = ε₀ := mul_div_cancel₀ ε₀ hE0.ne'
  obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin (N + 1) => (⟨g j, hgS j (by omega)⟩ : S))
    (by simp only [Fintype.card_coe, Fintype.card_fin]; omega)
  have hab' : g a = g b := congrArg Subtype.val hab
  wlog hab_lt : (a : ℕ) < b generalizing a b
  · exact this b a hne.symm hab.symm hab'.symm
      (lt_of_le_of_ne (not_lt.1 hab_lt) (Fin.val_ne_of_ne hne.symm))
  have hcycle : Relation.TransGen joined (g a) (g b) :=
    (transGen_of_succ_of_lt (fun i j : ℕ => joined (g i) (g j)) (n := (a : ℕ)) (m := b)
      (fun i hi => hgj i (by have := hi.2; omega)) hab_lt).lift g fun _ _ h => h
  exact hacyclic (g a) (hab' ▸ hcycle)

variable {V : X → Type*} [∀ x, NormedAddCommGroup (V x)]

/-- **The gluing theorem in abstract form, by typical points.**  With the hypotheses of the chain
argument for every bound on the steps and the infinitesimal description of the distance, the
gluing map has exactly one fixed point. -/
theorem existsUnique_isFixedPt_of_typical [CompleteSpace X] [Nonempty X]
    (param : ∀ x, V x → X) (pair : ∀ x, V x → Q x → ℂ) (A : ∀ x, V x → V (T x))
    (hT : LipschitzWith 1 T) (hθ : ∀ x φ, ‖θ x φ‖ ≤ ‖φ‖)
    (hmass : ∀ x φ, ENNReal.ofReal ‖φ‖ ≤ m x φ univ)
    (hdown : ∀ x φ A, m (T x) φ (π x ⁻¹' A) ≤
      m x (θ x φ) A + ENNReal.ofReal (‖φ‖ - ‖θ x φ‖))
    (hpath : ∀ x y : X, ∀ ε > (0 : ℝ), ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) ≤ (dist x y + ε) * |s - t|)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {N : ℕ}
    (hℓ : ∀ x y c, ℓ y c ≤ Real.exp (2 * dist x y) * ℓ x c)
    (hfin : ∀ x, ∃ S : Finset C, S.card ≤ N ∧ ∀ c, ℓ x c < ε₀ → c ∈ S)
    (hshort : ∀ D ≥ (0 : ℝ), ∀ κ > 0, ∀ ε > 0, ∃ R : ℝ, ∃ η > 0, ∀ x φ,
      dist x (T x) ≤ D → ‖φ‖ ≤ 1 → ‖φ‖ - ‖θ x φ‖ < η →
      ∃ B, m (T x) φ B ≤ ENNReal.ofReal κ ∧ ∀ z ∉ B, ∃ c, ℓ x c < ε ∧ near x R (π x z) c)
    (hjoin : ∀ D ≥ (0 : ℝ), ∀ κ > 0, ∀ R : ℝ, ∃ ε' > 0, ∃ η > 0, ∀ x φ,
      dist x (T x) ≤ D → ‖φ‖ ≤ 1 → ‖φ‖ - ‖θ x φ‖ < η →
      ∃ B, m (T x) φ B ≤ ENNReal.ofReal κ ∧ ∀ z ∉ B, ∀ c, ℓ x c < ε' → near x R (π x z) c →
        ∃ c', joined c c' ∧ ℓ (T x) c' ≤ ℓ x c ∧ near (T x) R z c')
    (hacyclic : ∀ c, ¬ Relation.TransGen joined c c)
    (hpair : ∀ x ν φ, ‖pair x ν φ‖ ≤ ‖ν‖ * ‖φ‖) (hA : ∀ x ν, ‖A x ν‖ ≤ ‖ν‖)
    (hadj : ∀ x ν φ, pair (T x) (A x ν) φ = pair x ν (θ x φ))
    (hTparam : ∀ x ν, ‖ν‖ < 1 → T (param x ν) = param (T x) (A x ν))
    (hsurj : ∀ x, ∀ η > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∃ ν, param x ν = y ∧ ‖ν‖ ≤ (1 + η) * dist y x)
    (hdual : ∀ x, ∀ η > (0 : ℝ), ∀ᶠ μ in 𝓝 (0 : V x), ∀ b ≥ (0 : ℝ), (∀ φ, ‖pair x μ φ‖ ≤ b * ‖φ‖) →
      dist (param x μ) x ≤ b + η * ‖μ‖) :
    ∃! x, IsFixedPt T x := by
  refine existsUnique_isFixedPt hT hpath fun D => ?_
  obtain ⟨c, hc0, hc1, hc⟩ := exists_norm_composite_le_of_typical m π hT hθ hmass hdown
    (le_max_right D 0) hε₀ hℓ hfin (hshort _ (le_max_right D 0)) (hjoin _ (le_max_right D 0))
    hacyclic
  refine ⟨N + 1, (1 + c) / 2, by linarith, fun x hx => ?_⟩
  have := eventually_dist_iterate_le param pair A hpair hA hadj hTparam hsurj hdual hc0
    (hc x (hx.trans (le_max_left _ _))) (show 0 < (1 - c) / 2 by linarith)
  exact this.mono fun y hy => hy.trans_eq (by ring)

end Kleinian.Gluing
