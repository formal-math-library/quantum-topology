/-
Coefficients near linear problems that hang at each other in a chain.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CutLevel
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PlacedLists

/-!
# The levels of a chain

Problems hang at each other in a chain, each at the last puncture of the one before it, and
operators are put in at all punctures that remain.  Coefficients on the half plane that are near all
of these at their places belong to a framed problem, with bounds that do not see the scales.  Its
sign is the product of their signs, up to the order of the equations.

## Main definitions

* `KnotContact.DiscProblem.IsSignedBy`: a problem with its sign.
* `KnotContact.DiscProblem.IsLinked`: problems whose ends match along a chain.
* `KnotContact.DiscProblem.IsUnfoldedChain`: coefficients near such problems.

## Main results

* `KnotContact.DiscProblem.exists_hasSign_chain`: the sign.
-/

open List Set
open scoped ContDiff

noncomputable section

namespace KnotContact.DiscProblem

open ScaledHalfPlane (scale)

/-- The equations `Q` frame the problem `P`, which has the sign `σ` for the operators `top` and
`C i` at its ends, and `X` is a marking of it. -/
structure IsSignedBy (P : DiscProblem) (X : Finset ℂ) (top : EndOperator)
    (C : Fin P.arity → EndOperator) (r : Fin P.arity → Vec) {n : ℕ} (Q : Fin n → (ℂ → Vec) → ℝ)
    (σ : ℤˣ) : Prop where
  exists_hasIndex : ∃ k, P.HasIndex k
  isCap_top : top.IsCap P.radial
  isCap : ∀ i, (C i).IsCap (r i)
  hasEnds : P.HasEnds top C
  isFramedBy : P.IsFramedBy Q
  hasSign : P.HasSign top C Q σ
  isMarkedBy : P.IsMarkedBy X

/-- **A problem with a piece at its last puncture** and operators at the others, cut off far out, is
a piece of the level above, with the product of the signs. -/
theorem IsSignedBy.exists_hasSign_cut_last {P : DiscProblem} {X : Finset ℂ} {top : EndOperator}
    {C : Fin P.arity → EndOperator} {r : Fin P.arity → Vec} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ}
    {σ : ℤˣ} (h : P.IsSignedBy X top C r Q σ) {l₀ : Fin P.arity} (hl₀ : (l₀ : ℕ) + 1 = P.arity) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ (N : ℕ) (A M : ℝ), ∃ (N' : ℕ) (A' M' η : ℝ), 0 < η ∧
      ∀ κ ∈ Ioc (0 : ℝ) 1, ∃ t > 0, ∀ (U : List (ℂ → Vec)) (S : List ((ℂ → Vec) → ℝ)) (τ : ℤˣ)
        (y : Fin P.arity → ℝ) (μ ν κ' : ℝ) (φ : Fin P.unknowns → ℂ → Vec)
        (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)),
        ContDiff ℝ ∞ T.1 → ContDiffOn ℝ ∞ T.2 upperHalf → 0 < μ ∧ μ ≤ t → 0 < ν ∧ ν ≤ t →
        1 ≤ t * κ' → (∀ l, |y l - P.puncture l| ≤ t) →
        IsNearBy (scale X) {z | z ∉ X ∧ ‖z‖ ≤ 2 * κ' ∧ ∀ l, t ≤ ‖z - P.puncture l‖} η
          (P.frame, P.potential) T →
        (∀ l : Fin P.arity, (l : ℕ) + 1 < P.arity → IsNearBy (scale {-Complex.I})
          {z | μ * ‖z‖ ≤ 2 * κ} η ((C l).frame, (C l).potential) (T.zoom (y l) μ)) →
        IsNearBy (‖·‖) {ζ | t ≤ ν * ‖ζ‖ ∧ ν * ‖ζ‖ ≤ 2 * κ} η ((C l₀).frame, (C l₀).potential)
          (T.zoom (y l₀) ν) →
        (let T₁ := Coefficients.cut (κ / ν) (T.zoom (y l₀) ν) ((C l₀).frame, (C l₀).potential)
          let Z := EndProblem.ofLists T₁.1 T₁.2 U S
          Z.IsComparable (C l₀) (r l₀) ∧ Z.HasSign (C l₀) (r l₀) τ ∧ Z.IsPiece N A M δ) →
        Even U.length → (∀ f ∈ U, f ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
        (∀ j z, ‖φ j z - P.image j z‖ ≤ η ∧ (P.image j =ᶠ[nhds z] 0 → φ j z = 0)) →
        (∀ j, φ j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
        let T' := Coefficients.cut κ' T (top.frame, top.potential)
        let D := EndProblem.ofLists T'.1 T'.2
          (ofFn φ ++ U.map (placeImage (y l₀) ν))
          (ofFn Q ++ ((ofFn fun l : Fin P.arity => if (l : ℕ) + 1 < P.arity then
            (ofFn (C l).forms).map (placeForm (y l) μ) else []).flatten ++
              S.map (placeForm (y l₀) ν)))
        D.IsComparable top P.radial ∧ D.HasSign top P.radial (σ * τ) ∧ D.IsPiece N' A' M' δ := by
  obtain ⟨k, hk⟩ := h.exists_hasIndex
  choose δc hδc hcap using fun i => (h.isCap i).exists_hasSign_cut
  obtain ⟨⟨δ₀, hδ₀⟩, hδ₀'⟩ := Finite.exists_ge fun i => (⟨δc i, hδc i⟩ : Ioi (0 : ℝ))
  obtain ⟨δ₁, hδ₁, hlevel⟩ := exists_hasSign_cut_assembled hk h.isCap_top h.isCap h.hasEnds
    h.isFramedBy h.hasSign h.isMarkedBy
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun δ hδ N A M => ?_⟩
  choose Nc Ac Mc ηc hηc hcap using fun i =>
    hcap i δ ⟨hδ.1, (hδ.2.trans_le (min_le_left _ _)).trans_le (hδ₀' i)⟩
  obtain ⟨N₀, hN₀⟩ := Finite.exists_le (Option.elim · N Nc)
  obtain ⟨A₀, hA₀⟩ := Finite.exists_le (Option.elim · A Ac)
  obtain ⟨M₀, hM₀⟩ := Finite.exists_le (Option.elim · M Mc)
  obtain ⟨⟨η₀, hη₀⟩, hη₀'⟩ := Finite.exists_ge fun i => (⟨ηc i, hηc i⟩ : Ioi (0 : ℝ))
  replace hη₀ : 0 < η₀ := hη₀
  obtain ⟨N', A', M', η₁, hη₁, hlevel⟩ :=
    hlevel δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ N₀ A₀ M₀
  refine ⟨N', A', M', min η₀ (η₁ / 2), by positivity, fun κ hκ => ?_⟩
  have he0 : 0 < min η₀ (η₁ / 2) := by positivity
  have he1 : min η₀ (η₁ / 2) ≤ η₀ := min_le_left _ _
  have he2 : 2 * min η₀ (η₁ / 2) ≤ η₁ := by linarith [min_le_right η₀ (η₁ / 2)]
  generalize min η₀ (η₁ / 2) = e at he0 he1 he2
  obtain ⟨t₁, ht₁, hlevel⟩ := hlevel κ hκ
  have hκ0 := hκ.1
  have ht0 : 0 < min (t₁ / 2) κ := by positivity
  refine ⟨min (t₁ / 2) κ, ht0, fun U S τ y μ ν κ' φ T hT hT' hμ hν hκ' hy hnear hcaps hann hpiece hU
    hU' hφ hφ' => ?_⟩
  have ht1 : min (t₁ / 2) κ ≤ t₁ / 2 := min_le_left _ _
  have ht2 : min (t₁ / 2) κ ≤ κ := min_le_right _ _
  generalize min (t₁ / 2) κ = t at ht0 ht1 ht2 hμ hν hκ' hy hnear hann
  have hne {l : Fin P.arity} (hl : l ≠ l₀) : (l : ℕ) + 1 < P.arity := by
    have := Fin.val_ne_of_ne hl
    lia
  have hc l (hl : l ≠ l₀) := hcap l (T.zoom (y l) μ) (κ / μ)
    ((one_le_div hμ.1).2 (hμ.2.trans ht2)) (Coefficients.contDiff_zoom hT _ _)
    (Coefficients.contDiffOn_zoom hT' _ hμ.1.le) ((hcaps l (hne hl)).mono (fun z hz => by
      have h1 : ‖z‖ ≤ 2 * (κ / μ) := hz
      rwa [← mul_div_assoc, le_div_iff₀' hμ.1] at h1) le_rfl he0.le
      ((one_mul e).trans_le (he1.trans (hη₀' l))) fun z _ => (one_mul _).ge)
  let W (i : Fin P.arity) : EndProblem :=
    let T' := Coefficients.cut (κ / μ) (T.zoom (y i) μ) ((C i).frame, (C i).potential)
    { (C i).toProblem with frame := T'.1, potential := T'.2 }
  let Z : EndProblem :=
    let T₁ := Coefficients.cut (κ / ν) (T.zoom (y l₀) ν) ((C l₀).frame, (C l₀).potential)
    .ofLists T₁.1 T₁.2 U S
  let F : Fin P.arity → EndProblem × ℝ × ℤˣ := Function.update (fun i => (W i, μ, 1)) l₀ (Z, ν, τ)
  have hF : F l₀ = (Z, ν, τ) := Function.update_self ..
  have hF' {l} (hl : l ≠ l₀) : F l = (W l, μ, 1) := Function.update_of_ne hl ..
  have key := hlevel (fun l => (F l).1) (fun l => (F l).2.2) y (fun l => (F l).2.1) κ' φ T hT hT'
    (hκ'.trans (mul_le_mul_of_nonneg_right (by linarith) (pos_of_mul_pos_right
      (one_pos.trans_le hκ') ht0.le).le))
    (fun l => ?_)
    (hnear.mono (fun z hz => ⟨hz.1, hz.2.1, fun i => by linarith [hz.2.2 i]⟩) le_rfl he0.le
      (by linarith) fun z _ => (one_mul _).ge)
    (fun l => ?_) (fun l => ?_) (fun l => ?_) (fun l => ?_)
    (fun j z => ⟨(hφ j z).1.trans (by linarith), (hφ j z).2⟩) hφ'
  · have hne' {l : Fin P.arity} (hl : (l : ℕ) + 1 < P.arity) : l ≠ l₀ := fun h => by
      rw [h] at hl
      exact hl.ne hl₀
    have h1 : (ofFn fun l => (ofFn (F l).1.image).map (placeImage (y l) (F l).2.1)).flatten =
        U.map (placeImage (y l₀) ν) := by
      rw [flatten_ofFn_eq_append _ hl₀, hF, show ofFn Z.image = U from ofFn_get U,
        append_left_eq_self, flatten_eq_nil_iff,
        forall_mem_ofFn_iff]
      intro l
      split_ifs with hl
      · rw [hF' (hne' hl)]
        exact congrArg (map _) ofFn_zero
      · rfl
    have h2 : (ofFn fun l => (ofFn (F l).1.form).map (placeForm (y l) (F l).2.1)).flatten =
        (ofFn fun l : Fin P.arity => if (l : ℕ) + 1 < P.arity then
          (ofFn (C l).forms).map (placeForm (y l) μ) else []).flatten ++
            S.map (placeForm (y l₀) ν) := by
      rw [flatten_ofFn_eq_append _ hl₀, hF, show ofFn Z.form = S from ofFn_get S]
      refine congrArg (fun f => (ofFn f).flatten ++ _) (funext fun l => ?_)
      split_ifs with hl
      · rw [hF' (hne' hl)]
        rfl
      · rfl
    rwa [EndProblem.assembled_eq_ofLists, h1, h2,
      Finset.prod_eq_single l₀ (fun l _ hl => by rw [hF' hl]) (by simp), hF] at key
  · by_cases hl : l = l₀
    · subst hl
      rw [hF]
      exact ⟨hν.1, by linarith, (hy l).trans (by linarith)⟩
    · rw [hF' hl]
      exact ⟨hμ.1, by linarith, (hy l).trans (by linarith)⟩
  · by_cases hl : l = l₀
    · subst hl
      rw [hF]
      exact hann.mono (fun z hz => ⟨by linarith [hz.1], hz.2⟩) le_rfl he0.le (by linarith)
        fun z _ => (one_mul _).ge
    · rw [hF' hl]
      refine (hcaps l (hne hl)).mono_inter (fun z hz => hz.1.2) one_le_two he0.le he2 fun z hz => ?_
      have h1 : t₁ ≤ μ * ‖z‖ := hz.1.1
      have h2 : 2 ≤ ‖z‖ := le_of_mul_le_mul_left (by linarith) hμ.1
      have h3 := norm_sub_norm_le z (-Complex.I)
      rw [scale_singleton]
      rw [norm_neg, Complex.norm_I] at h3
      linarith
  · by_cases hl : l = l₀
    · subst hl
      rw [hF]
      rfl
    · rw [hF' hl]
  · by_cases hl : l = l₀
    · subst hl
      rw [hF]
      exact ⟨hpiece.1, hU, hpiece.2.1, hpiece.2.2.mono (hN₀ none) (hA₀ none) (hM₀ none)⟩
    · rw [hF' hl]
      exact ⟨(hc l hl).1, Even.zero, (hc l hl).2.1,
        (hc l hl).2.2.mono (hN₀ (some l)) (hA₀ (some l)) (hM₀ (some l))⟩
  · by_cases hl : l = l₀
    · subst hl
      rw [hF]
      exact fun k => hU' _ (get_mem U k)
    · rw [hF' hl]
      exact fun k => k.elim0

variable {m : ℕ} (P : Fin (m + 1) → DiscProblem)

/-- The problem `P (i + 1)` hangs at the last puncture of `P i`, so the operator `e (i + 1)` at its
end is that at this puncture. -/
structure IsLinked (e : Fin (m + 1) → EndOperator) (E : ∀ i, Fin (P i).arity → EndOperator)
    (r : ∀ i, Fin (P i).arity → Vec) : Prop where
  pos : ∀ i : Fin m, 0 < (P i.castSucc).arity
  eq : ∀ (i : Fin m) (l : Fin (P i.castSucc).arity), (l : ℕ) + 1 = (P i.castSucc).arity →
    E i.castSucc l = e i.succ ∧ r i.castSucc l = (P i.succ).radial
  even : ∀ i : Fin m, Even (P i.succ).unknowns

/-- In the coordinate `(z - y i) / lam i` the coefficients `T` are within `η` of those of `P i`, up
to the distance `2 * K i` and away from its punctures, which are at the points `b i l`.  The next
problem hangs at the last one; about the others the coefficients are within `η` of those of the
operators `E i l`, in the coordinate `(z - b i l) / μ`. -/
structure IsUnfoldedChain (X : Fin (m + 1) → Finset ℂ) (E : ∀ i, Fin (P i).arity → EndOperator)
    (y lam K : Fin (m + 1) → ℝ) (b : ∀ i, Fin (P i).arity → ℝ) (μ κ t η : ℝ)
    (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)) : Prop where
  pos : 0 < μ
  lam_pos : ∀ i, 0 < lam i
  le_lam : ∀ i, μ ≤ t * lam i
  one_le : ∀ i, 1 ≤ t * K i
  outer_eq : ∀ i : Fin m, K i.succ * lam i.succ = κ * lam i.castSucc
  eq_centre : ∀ (i : Fin m) (l : Fin (P i.castSucc).arity), (l : ℕ) + 1 = (P i.castSucc).arity →
    b i.castSucc l = y i.succ
  abs_sub_le : ∀ i l, |(b i l - y i) / lam i - (P i).puncture l| ≤ t
  near : ∀ i, IsNearBy (scale (X i))
    {z | z ∉ X i ∧ ‖z‖ ≤ 2 * K i ∧ ∀ l, t ≤ ‖z - (P i).puncture l‖} η
    ((P i).frame, (P i).potential) (T.zoom (y i) (lam i))
  near_end : ∀ i (l : Fin (P i).arity), (i = Fin.last m ∨ (l : ℕ) + 1 < (P i).arity) →
    IsNearBy (scale {-Complex.I}) {z | μ * ‖z‖ ≤ 2 * κ * lam i} η
      ((E i l).frame, (E i l).potential) (T.zoom (b i l) μ)

/-- The equations of the operators at the punctures that remain. -/
def chainCaps (E : ∀ i, Fin (P i).arity → EndOperator) (b : ∀ i, Fin (P i).arity → ℝ) (μ : ℝ) :
    List ((ℂ → Vec) → ℝ) :=
  (ofFn fun i => (ofFn fun l : Fin (P i).arity => if i = Fin.last m ∨ (l : ℕ) + 1 < (P i).arity then
    (ofFn (E i l).forms).map (placeForm (b i l) μ) else []).flatten).flatten

/-- The number of these equations that come from the problem `P i`. -/
def chainIndex (E : ∀ i, Fin (P i).arity → EndOperator) (i : Fin (m + 1)) : ℕ :=
  ∑ l : Fin (P i).arity, if i = Fin.last m ∨ (l : ℕ) + 1 < (P i).arity then (E i l).index else 0

variable {P} {X : Fin (m + 1) → Finset ℂ} {e : Fin (m + 1) → EndOperator}
  {E : ∀ i, Fin (P i).arity → EndOperator} {r : ∀ i, Fin (P i).arity → Vec} {n : Fin (m + 1) → ℕ}
  {Q : ∀ i, Fin (n i) → (ℂ → Vec) → ℝ} {σ : Fin (m + 1) → ℤˣ}

private theorem map_chainCaps {P : Fin (m + 1 + 1) → DiscProblem}
    {E : ∀ i, Fin (P i).arity → EndOperator} {b : ∀ i, Fin (P i).arity → ℝ} {μ y lam : ℝ} :
    (chainCaps P E b μ).map (placeForm (-y / lam) lam⁻¹) =
      (ofFn fun l : Fin (P 0).arity => if (l : ℕ) + 1 < (P 0).arity then (ofFn (E 0 l).forms).map
        (placeForm ((b 0 l - y) / lam) (μ / lam)) else []).flatten ++
          (chainCaps (fun i => P i.succ) (fun i => E i.succ) (fun i => b i.succ) μ).map
            (placeForm (-y / lam) lam⁻¹) := by
  have h0 : (0 : Fin (m + 1 + 1)) ≠ Fin.last (m + 1) := Fin.last_pos.ne
  rw [chainCaps, ofFn_succ, flatten_cons, map_append, map_flatten, map_ofFn]
  refine congrArg₂ (fun f g => (ofFn f).flatten ++ (ofFn g).flatten.map _) (funext fun l => ?_)
    (funext fun i => ?_)
  · have h1 : placeForm (-y / lam) lam⁻¹ ∘ placeForm (b 0 l) μ =
        placeForm ((b 0 l - y) / lam) (μ / lam) := funext fun q => by
      rw [Function.comp_apply, placeForm_placeForm]
      congr 1 <;> ring
    simp only [Function.comp_apply, h0, false_or]
    split_ifs
    · rw [map_map, h1]
    · rfl
  · simp only [Fin.succ_eq_last_succ]

private theorem prod_neg_one_pow_succ (n c : Fin (m + 1) → ℕ) :
    ∏ i, (-1 : ℤˣ) ^ (n i * ∑ j with j < i, c j) = (-1) ^ ((∑ i : Fin m, n i.succ) * c 0) *
      ∏ i : Fin m, (-1) ^ (n i.succ * ∑ j with j < i, c j.succ) := by
  have h (i : Fin m) : ∑ j with j < i.succ, c j = c 0 + ∑ j with j < i, c j.succ := by
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.succ_pos, if_true, Fin.succ_lt_succ_iff]
  have h0 : ∑ j with j < (0 : Fin (m + 1)), c j = 0 := by simp
  rw [Fin.prod_univ_succ, h0, mul_zero, pow_zero, one_mul, Finset.sum_mul,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [h, mul_add, pow_add]

/-- **The sign of a chain of problems.**  The equations of a problem pass those of the operators
that belong to the problems before it. -/
theorem exists_hasSign_chain
    (h : ∀ i, (P i).IsSignedBy (X i) (e i) (E i) (r i) (Q i) (σ i)) (hl : IsLinked P e E r) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∃ (N : ℕ) (A M η : ℝ), 0 < η ∧ ∀ κ ∈ Ioc (0 : ℝ) 1,
      ∃ t > 0, ∀ (y lam K : Fin (m + 1) → ℝ) (b : ∀ i, Fin (P i).arity → ℝ) (μ : ℝ)
        (φ : ∀ i, Fin (P i).unknowns → ℂ → Vec)
        (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)),
        ContDiff ℝ ∞ T.1 → ContDiffOn ℝ ∞ T.2 upperHalf →
        IsUnfoldedChain P X E y lam K b μ κ t η T →
        (∀ i j z, ‖φ i j z - (P i).image j z‖ ≤ η ∧
          ((P i).image j =ᶠ[nhds z] 0 → φ i j z = 0)) →
        (∀ i j, φ i j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
        let T' := Coefficients.cut (K 0) (T.zoom (y 0) (lam 0)) ((e 0).frame, (e 0).potential)
        let D := EndProblem.ofLists T'.1 T'.2
          ((ofFn fun i => (ofFn (φ i)).map (placeImage (y i) (lam i))).flatten.map
            (placeImage (-y 0 / lam 0) (lam 0)⁻¹))
          (((ofFn fun i => (ofFn (Q i)).map (placeForm (y i) (lam i))).flatten ++
            chainCaps P E b μ).map (placeForm (-y 0 / lam 0) (lam 0)⁻¹))
        D.IsComparable (e 0) (P 0).radial ∧ D.HasSign (e 0) (P 0).radial
          ((∏ i, (-1) ^ (n i * ∑ j with j < i, chainIndex P E j)) * ∏ i, σ i) ∧
            D.IsPiece N A M δ := by
  induction m with
  | zero =>
    obtain ⟨k, hk⟩ := (h 0).exists_hasIndex
    obtain ⟨δ₀, hδ₀, hcut⟩ := exists_hasSign_cut hk (h 0).isCap_top (h 0).isCap (h 0).hasEnds
      (h 0).isFramedBy (h 0).hasSign (h 0).isMarkedBy
    refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
    obtain ⟨N, A, M, η, hη, hcut⟩ := hcut δ hδ
    refine ⟨N, A, M, η, hη, fun κ hκ => ?_⟩
    obtain ⟨t, ht, hcut⟩ := hcut κ hκ
    refine ⟨t, ht, fun y lam K b μ φ T hT hT' hU hφ hφ' => ?_⟩
    have hlam := hU.lam_pos 0
    have key := hcut (fun l => (b 0 l - y 0) / lam 0) (μ / lam 0) (K 0) (φ 0)
      (T.zoom (y 0) (lam 0)) (Coefficients.contDiff_zoom hT _ _)
      (Coefficients.contDiffOn_zoom hT' _ hlam.le) (div_pos hU.pos hlam)
      ((div_le_iff₀ hlam).2 (hU.le_lam 0)) (hU.one_le 0) (hU.abs_sub_le 0) (hU.near 0)
      (fun l => ?_) (hφ 0) (hφ' 0)
    · intro T'
      have h1 : -y 0 / lam 0 + (lam 0)⁻¹ * y 0 = 0 := by
        rw [neg_div, div_eq_inv_mul, neg_add_cancel]
      have h2 (l) : -y 0 / lam 0 + (lam 0)⁻¹ * b 0 l = (b 0 l - y 0) / lam 0 := by ring
      have h3 : (lam 0)⁻¹ * lam 0 = 1 := inv_mul_cancel₀ hlam.ne'
      have h4 : (lam 0)⁻¹ * μ = μ / lam 0 := by ring
      have h5 (i : Fin (P 0).arity) : ofFn (E 0 i).toProblem.image = [] := ofFn_zero
      have h6 (i : Fin (P 0).arity) : ofFn (E 0 i).toProblem.form = ofFn (E 0 i).forms := rfl
      rw [EndProblem.assembled_eq_ofLists] at key
      simp only [h5, h6, map_nil, ofFn_const, flatten_replicate_nil, append_nil] at key
      simpa [chainCaps, map_flatten, map_ofFn, Function.comp_def, placeImage_placeImage,
        placeForm_placeForm, h1, h2, h3, h4, placeImage_zero_one, placeForm_zero_one] using key
    · have h1 := hU.near_end 0 l (.inl rfl)
      rw [Coefficients.zoom_zoom, mul_div_cancel₀ _ hlam.ne', mul_div_cancel₀ _ hlam.ne',
        add_sub_cancel]
      refine h1.mono (fun z hz => ?_) le_rfl hη.le (one_mul _).le fun z _ => (one_mul _).ge
      have h2 : μ / lam 0 * ‖z‖ ≤ 2 * κ := hz
      rwa [div_mul_eq_mul_div, div_le_iff₀ hlam] at h2
  | succ m ih =>
    let l₀ : Fin (P 0).arity := ⟨(P 0).arity - 1, Nat.sub_one_lt (hl.pos 0).ne'⟩
    have hl₀ : (l₀ : ℕ) + 1 = (P 0).arity := Nat.sub_add_cancel (hl.pos 0)
    obtain ⟨hE₀, hr₀⟩ : E 0 l₀ = e 1 ∧ r 0 l₀ = (P 1).radial := hl.eq 0 l₀ hl₀
    obtain ⟨δ₁, hδ₁, hlow⟩ := ih (P := fun i => P i.succ) (fun i => h i.succ)
      ⟨fun i => hl.pos i.succ, fun i => hl.eq i.succ, fun i => hl.even i.succ⟩
    obtain ⟨δ₂, hδ₂, hup⟩ := (h 0).exists_hasSign_cut_last hl₀
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ => ?_⟩
    obtain ⟨N₁, A₁, M₁, η₁, hη₁, hlow⟩ := hlow δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
    obtain ⟨N, A, M, η₂, hη₂, hup⟩ := hup δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ N₁ A₁ M₁
    obtain ⟨R, hR, htop⟩ := (h 1).hasEnds.top.exists_isNearBy_top (half_pos hη₂)
    obtain ⟨d, hd, hfar⟩ := exists_norm_le_scale (h 1).isMarkedBy.1.1
    obtain ⟨B, hB⟩ := Finite.exists_le fun l => |(P 1).puncture l|
    set c := 2 * √(X 1).card with hc
    have hc0 : 0 ≤ c := by positivity
    refine ⟨N, A, M, min η₁ (η₂ / (2 * (c + 1))), by positivity, fun κ hκ => ?_⟩
    have he0 : 0 < min η₁ (η₂ / (2 * (c + 1))) := by positivity
    have he1 : min η₁ (η₂ / (2 * (c + 1))) ≤ η₁ := min_le_left _ _
    have he2 : (c + 1) * min η₁ (η₂ / (2 * (c + 1))) ≤ η₂ / 2 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
      field_simp
    generalize min η₁ (η₂ / (2 * (c + 1))) = η at he0 he1 he2
    have he3 : η ≤ η₂ := by nlinarith
    obtain ⟨t₁, ht₁, hlow⟩ := hlow κ hκ
    obtain ⟨t₂, ht₂, hup⟩ := hup κ hκ
    set L := R + d + |B| + 1 with hL
    have hL0 : 0 < L := by positivity
    refine ⟨min (min t₁ 1) (t₂ / (L + 1)), by positivity,
      fun y lam K b μ φ T hT hT' hU hφ hφ' => ?_⟩
    have ht0 : 0 < min (min t₁ 1) (t₂ / (L + 1)) := by positivity
    have ht1 : min (min t₁ 1) (t₂ / (L + 1)) ≤ t₁ := (min_le_left _ _).trans (min_le_left _ _)
    have ht4 : min (min t₁ 1) (t₂ / (L + 1)) ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have ht2 : min (min t₁ 1) (t₂ / (L + 1)) * (L + 1) ≤ t₂ :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    generalize min (min t₁ 1) (t₂ / (L + 1)) = t at ht0 ht1 ht2 ht4 hU
    have ht3 : t ≤ t₂ := by nlinarith
    have hlam := hU.lam_pos 0
    have hlam' := hU.lam_pos 1
    have hK (i) : 0 < K i := pos_of_mul_pos_right (one_pos.trans_le (hU.one_le i)) ht0.le
    have hout : K 1 * lam 1 = κ * lam 0 := hU.outer_eq 0
    have hle : lam 1 ≤ t * lam 0 := by
      have h1 := mul_le_mul_of_nonneg_right (hU.one_le 1) hlam'.le
      have h2 := mul_le_mul_of_nonneg_right hκ.2 hlam.le
      nlinarith
    have htail : IsUnfoldedChain (fun i => P i.succ) (fun i => X i.succ) (fun i => E i.succ)
        (fun i => y i.succ) (fun i => lam i.succ) (fun i => K i.succ) (fun i => b i.succ) μ κ t₁ η₁
        T := by
      refine ⟨hU.pos, fun i => hU.lam_pos i.succ, fun i => (hU.le_lam i.succ).trans
        (mul_le_mul_of_nonneg_right ht1 (hU.lam_pos _).le), fun i => (hU.one_le i.succ).trans
        (mul_le_mul_of_nonneg_right ht1 (hK _).le), fun i => hU.outer_eq i.succ,
        fun i => hU.eq_centre i.succ, fun i l => (hU.abs_sub_le i.succ l).trans ht1,
        fun i => (hU.near i.succ).mono (fun z hz => ⟨hz.1, hz.2.1, fun l => ht1.trans (hz.2.2 l)⟩)
          le_rfl he0.le (by rwa [one_mul]) fun z _ => (one_mul _).ge, fun i l hil => ?_⟩
      exact (hU.near_end i.succ l (hil.imp_left fun h => by rw [h, Fin.succ_last])).mono
        (fun z hz => hz) le_rfl he0.le (by rwa [one_mul]) fun z _ => (one_mul _).ge
    have hD := hlow (fun i => y i.succ) (fun i => lam i.succ) (fun i => K i.succ)
      (fun i => b i.succ) μ (fun i => φ i.succ) T hT hT' htail
      (fun i j z => ⟨(hφ i.succ j z).1.trans he1, (hφ i.succ j z).2⟩) fun i => hφ' i.succ
    have hq : y 0 + lam 0 * ((b 0 l₀ - y 0) / lam 0) = y 1 := by
      rw [mul_div_cancel₀ _ hlam.ne', add_sub_cancel]
      exact hU.eq_centre 0 l₀ hl₀
    have hν : lam 0 * (lam 1 / lam 0) = lam 1 := mul_div_cancel₀ _ hlam.ne'
    have key := hup _ _ _ (fun l => (b 0 l - y 0) / lam 0) (μ / lam 0) (lam 1 / lam 0) (K 0) (φ 0)
      (T.zoom (y 0) (lam 0)) (Coefficients.contDiff_zoom hT _ _)
      (Coefficients.contDiffOn_zoom hT' _ hlam.le)
      ⟨div_pos hU.pos hlam, (div_le_iff₀ hlam).2 ((hU.le_lam 0).trans
        (mul_le_mul_of_nonneg_right ht3 hlam.le))⟩
      ⟨div_pos hlam' hlam, (div_le_iff₀ hlam).2 (hle.trans
        (mul_le_mul_of_nonneg_right ht3 hlam.le))⟩
      ((hU.one_le 0).trans (mul_le_mul_of_nonneg_right ht3 (hK 0).le))
      (fun l => (hU.abs_sub_le 0 l).trans ht3)
      ((hU.near 0).mono (fun z hz => ⟨hz.1, hz.2.1, fun l => ht3.trans (hz.2.2 l)⟩) le_rfl he0.le
        (by rwa [one_mul]) fun z _ => (one_mul _).ge)
      (fun l hl => ?_) ?_ (by
        rw [Coefficients.zoom_zoom, hq, hν, hE₀, hr₀, show κ / (lam 1 / lam 0) = K 1 by
          rw [div_div_eq_mul_div, ← hout, mul_div_cancel_right₀ _ hlam'.ne']]
        exact hD) ?_ ?_ (fun j z => ⟨(hφ 0 j z).1.trans he3, (hφ 0 j z).2⟩) (hφ' 0)
    · have h1 : (b 0 l₀ - y 0) / lam 0 + lam 1 / lam 0 * (-y 1 / lam 1) = -y 0 / lam 0 := by
        rw [show b 0 l₀ = y 1 from hU.eq_centre 0 l₀ hl₀]
        field_simp
        ring
      have h2 : lam 1 / lam 0 * (lam 1)⁻¹ = (lam 0)⁻¹ := by field_simp
      have h3 : placeImage ((b 0 l₀ - y 0) / lam 0) (lam 1 / lam 0) ∘
          placeImage (-y 1 / lam 1) (lam 1)⁻¹ = placeImage (-y 0 / lam 0) (lam 0)⁻¹ :=
        funext fun f => by rw [Function.comp_apply, placeImage_placeImage, h1, h2]
      have h4 : placeForm ((b 0 l₀ - y 0) / lam 0) (lam 1 / lam 0) ∘
          placeForm (-y 1 / lam 1) (lam 1)⁻¹ = placeForm (-y 0 / lam 0) (lam 0)⁻¹ :=
        funext fun f => by rw [Function.comp_apply, placeForm_placeForm, h1, h2]
      simp only [Fin.succ_zero_eq_one, map_map, map_append, h3, h4] at key
      rw [← append_assoc (ofFn (Q 0))] at key
      have key' := (h 0).isCap_top.exchange key
      have h5 : map (placeImage (-y 0 / lam 0) (lam 0)⁻¹)
          (ofFn fun i => map (placeImage (y i) (lam i)) (ofFn (φ i))).flatten = ofFn (φ 0) ++
            map (placeImage (-y 0 / lam 0) (lam 0)⁻¹)
              (ofFn fun i => map (placeImage (y i.succ) (lam i.succ))
                (ofFn (φ i.succ))).flatten := by
        rw [ofFn_succ, flatten_cons, map_append, map_map, placeImage_comp_placeImage hlam.ne',
          map_id]
      have h6 : map (placeForm (-y 0 / lam 0) (lam 0)⁻¹)
          (ofFn fun i => map (placeForm (y i) (lam i)) (ofFn (Q i))).flatten = ofFn (Q 0) ++
            map (placeForm (-y 0 / lam 0) (lam 0)⁻¹)
              (ofFn fun i => map (placeForm (y i.succ) (lam i.succ))
                (ofFn (Q i.succ))).flatten := by
        rw [ofFn_succ, flatten_cons, map_append, map_map, placeForm_comp_placeForm hlam.ne', map_id]
      have h7 : length (map (placeForm (-y 0 / lam 0) (lam 0)⁻¹) (ofFn fun i =>
          map (placeForm (y i.succ) (lam i.succ)) (ofFn (Q i.succ))).flatten) =
            ∑ i : Fin (m + 1), n i.succ := by
        rw [length_map, length_flatten, map_ofFn, sum_ofFn]
        exact Finset.sum_congr rfl fun i _ => by rw [Function.comp_apply, length_map, length_ofFn]
      have h8 : length (ofFn fun l : Fin (P 0).arity => if (l : ℕ) + 1 < (P 0).arity then
          map (placeForm ((b 0 l - y 0) / lam 0) (μ / lam 0)) (ofFn (E 0 l).forms)
            else []).flatten = chainIndex P E 0 := by
        have h0 : (0 : Fin (m + 1 + 1)) ≠ Fin.last (m + 1) := Fin.last_pos.ne
        simp [length_flatten, map_ofFn, sum_ofFn, chainIndex, h0, apply_ite length]
      have h9 (i : Fin (m + 1)) : chainIndex (fun i => P i.succ) (fun i => E i.succ) i =
          chainIndex P E i.succ := by
        simp only [chainIndex, Fin.succ_eq_last_succ]
      rw [map_append, h5, h6, map_chainCaps, prod_neg_one_pow_succ, Fin.prod_univ_succ σ]
      simp only [h7, h8, h9] at key'
      have h10 (a b c d : ℤˣ) : a * b * (c * d) = a * (c * (b * d)) := by
        rw [mul_assoc, mul_left_comm b]
      rwa [h10]
    · rw [Coefficients.zoom_zoom, mul_div_cancel₀ _ hlam.ne', mul_div_cancel₀ _ hlam.ne',
        add_sub_cancel]
      refine (hU.near_end 0 l (.inr hl)).mono (fun z hz => ?_) le_rfl he0.le (by rwa [one_mul])
        fun z _ => (one_mul _).ge
      have h2 : μ / lam 0 * ‖z‖ ≤ 2 * κ := hz
      rwa [div_mul_eq_mul_div, div_le_iff₀ hlam] at h2
    · rw [Coefficients.zoom_zoom, hq, hν, hE₀]
      have h1 {z : ℂ} (hz : t₂ ≤ lam 1 / lam 0 * ‖z‖) : L ≤ ‖z‖ := by
        have h2 : lam 1 / lam 0 ≤ t := (div_le_iff₀ hlam).2 hle
        have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg z)
        have h4 : L + 1 ≤ ‖z‖ := le_of_mul_le_mul_left (by linarith) ht0
        linarith
      refine ((htop.mono (fun z hz => ?_) le_rfl (half_pos hη₂).le (one_mul _).le
        fun z _ => (one_mul _).ge).trans ((hU.near 1).mono (fun z hz => ⟨?_, ?_, fun l => ?_⟩)
          (le_add_of_nonneg_left hc0) he0.le he2 fun z hz => ?_)
        fun z _ => norm_nonneg z).mono subset_rfl le_rfl (by positivity)
          (by rw [one_mul, add_halves]) fun z _ => (one_mul _).ge
      · show R ≤ ‖z‖
        linarith [h1 hz.1, abs_nonneg B]
      · exact (hfar z (by linarith [h1 hz.1, abs_nonneg B])).1
      · have h2 := mul_le_mul_of_nonneg_right hz.2 hlam.le
        rw [mul_right_comm, div_mul_cancel₀ _ hlam.ne', mul_assoc, ← hout, ← mul_assoc,
          mul_comm] at h2
        exact le_of_mul_le_mul_right h2 hlam'
      · have h2 := norm_sub_norm_le z ((P 1).puncture l)
        rw [Complex.norm_real, Real.norm_eq_abs] at h2
        linarith [h1 hz.1, hB l, le_abs_self B]
      · refine (hfar z (by linarith [h1 hz.1, abs_nonneg B])).2.trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 (Real.sqrt_nonneg _))
    · rw [length_map, length_flatten, map_ofFn, sum_ofFn]
      exact Finset.even_sum _ fun i _ => by simpa using hl.even i
    · intro f hf
      obtain ⟨f, h1, rfl⟩ := mem_map.1 hf
      obtain ⟨l, h2, h3⟩ := mem_flatten.1 h1
      obtain ⟨i, rfl⟩ := mem_ofFn.1 h2
      obtain ⟨g, hg, rfl⟩ := mem_map.1 h3
      obtain ⟨j, rfl⟩ := mem_ofFn.1 hg
      exact placeImage_mem_discTargets (placeImage_mem_discTargets (hφ' i.succ j)
        (hU.lam_pos i.succ)) (inv_pos.2 hlam')

end KnotContact.DiscProblem
