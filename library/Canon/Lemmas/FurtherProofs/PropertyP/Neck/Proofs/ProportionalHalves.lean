/-
Three halves over the neck of genus two, one of which makes all numbers zero.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LengthChange
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Replacement
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionConnected
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Proofs.NeckPairing

/-!
# Proportional halves over the neck of genus two

The numbers of the unions of halves over the neck of genus two are products of vectors with two
components.  Let three halves on one side be given, and let some half on the other side have the
number zero with the third of them, but not with the first two.  Then all vectors which are
orthogonal to that of the third half are proportional, if this is not zero.  So if all numbers with
the third half are zero, those with the first two are proportional.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.HasNumber`: the number without insertions.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.exists_forall_number_eq_mul_sum`: the numbers as products
  of vectors, for necks of any length.
* `FurtherProofs.PropertyP.IsFramedNeck.exists_forall_number_eq_mul`: the numbers are
  proportional.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

open InstantonFloer.Closed (OrientedFrame)

section Number

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- The number of solutions without insertions on a connected union of the halves is `n`, up to the
sign. -/
def TwistedHalf.HasNumber (L : TwistedHalf f A c) (R : TwistedHalf f' A' c) (n : ℤ) : Prop :=
  ∃ (X : TwistedSpace) (i : OpenPartialHomeomorph L.toPiece X)
    (k : OpenPartialHomeomorph R.toPiece X) (T : ℝ), L.IsUnion R X i k T ∧ X.IsConnected ∧
      |number X []| = |n|

namespace TwistedHalf.HasNumber

variable {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} {n : ℤ}

theorem preconnectedSpace [ConnectedSpace N] (h : L.HasNumber R n) :
    PreconnectedSpace L.toPiece := by
  obtain ⟨X, i, k, T, h, hX, -⟩ := h
  exact h.preconnectedSpace hX

theorem exists_isUnion (h : L.HasNumber R n) : ∃ X i k T, L.IsUnion R X i k T ∧ X.IsConnected := by
  obtain ⟨X, i, k, T, h, hX, -⟩ := h
  exact ⟨X, i, k, T, h, hX⟩

theorem abs_eq (h : L.HasNumber R n) {m : ℤ} (h' : ∀ X i k T, L.IsUnion R X i k T →
    X.IsConnected → ∃ ε : ℤˣ, number X [] = ε * m) : |m| = |n| := by
  obtain ⟨X, i, k, T, h, hX, hn⟩ := h
  obtain ⟨ε, hε⟩ := h' X i k T h hX
  rw [← hn, hε, abs_mul]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

end TwistedHalf.HasNumber

end Number

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  [MulAction (Fin 2 → ℤˣ) N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **The numbers of unions as products of vectors**, for necks of any length and finitely many
lists of insertions on each half. -/
theorem IsFramedNeck.exists_forall_number_eq_mul_sum
    (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low) {ι₁ ι₂ α : Type*} [Finite ι₁]
    [Finite ι₂] [Finite α] {L : ι₁ → TwistedHalf f.toFun A c}
    {R : ι₂ → TwistedHalf (fun i y => -f.toFun i y) (fun y => -A y) c}
    (hL : ∀ i, PreconnectedSpace (L i).toPiece) (hR : ∀ j, PreconnectedSpace (R j).toPiece)
    (hLR : ∀ i j, ∃ X φ ψ T, (L i).IsUnion (R j) X φ ψ T ∧ X.IsConnected)
    {l : ∀ i, α → List (Place (L i).toPiece)} (hl : ∀ i t, IsSeparated (l i t))
    (hlt : ∀ i t, ∀ p ∈ l i t, p.region ⊆ {x | (L i).neckTime x < 1 / 2}) :
    ∃ (u : ι₁ → α → (Fin 3 → ℤˣ) → ℤ) (v : ι₂ → (Fin 3 → ℤˣ) → ℤ),
      (∀ i t k k', u i t k ≠ 0 → u i t k' ≠ 0 → k' = k ∨ k' = ![k 1, k 0, k 2]) ∧
      (∀ j k k', v j k ≠ 0 → v j k' ≠ 0 → k' = k ∨ k' = ![k 1, k 0, k 2]) ∧
      ∀ i j X φ ψ T, (L i).IsUnion (R j) X φ ψ T → X.IsConnected → ∃ ε : ℤˣ,
        ∀ t n, List.Forall₂ (Place.IsImage φ) (l i t) n →
          number X n = ε * ∑ k, u i t k * v j k := by
  have : Nonempty N := ⟨up 0⟩
  obtain ⟨T₀, H⟩ := hN.exists_forall_number_eq_sum (L := fun z : ι₁ × α => L z.1) (R := R)
    (fun z => hL z.1) hR (l := fun z => l z.1 z.2) (fun z => hl z.1 z.2)
    fun z p hp x hx => hlt z.1 z.2 p hp hx.1
  choose Y φ₀ ψ₀ hY using fun i j => (L i).exists_isUnion (R j) (le_max_right T₀ 1)
  have hYc (i j) : (Y i j).IsConnected := by
    obtain ⟨X, φ, ψ, T, h, hX⟩ := hLR i j
    exact h.isConnected (hY i j) hX
  obtain ⟨u, v, hu, hv, h⟩ := H _ (le_max_left T₀ 1) (fun z j => Y z.1 j) (fun z j => φ₀ z.1 j)
    (fun z j => ψ₀ z.1 j) fun z j => ⟨hY z.1 j, hYc _ _⟩
  refine ⟨fun i t => u (i, t), v, fun i t => hu _, hv, fun i j X φ ψ T hU hX => ?_⟩
  obtain ⟨ε, hε⟩ := (hY i j).exists_forall_number_eq isInvariant_number (hYc i j) hU
  refine ⟨ε, fun t n hn => ?_⟩
  have h1 : ∀ p ∈ l i t, p.region ⊆ {x | (L i).neckTime x < 1} := fun p hp x hx =>
    lt_trans (α := ℝ) (hlt i t p hp hx) (by norm_num)
  have h2 : ∀ p ∈ l i t, p.zeros ⊆ {x | (L i).neckTime x < 1} := fun p hp x hx => h1 p hp hx.1
  obtain ⟨n', -, hn', -⟩ := (hY i j).exists_places (m := []) h1 (by simp)
  have h3 := ((hY i j).isSeparated_append_iff (m := []) h2 (by simp) hn' .nil).2
    ⟨hl i t, List.Pairwise.nil⟩
  have h4 := hε (l i t) [] n' [] n [] h2 (by simp) hn' .nil hn .nil h3
  rw [List.append_nil] at h3
  rw [List.append_nil, List.append_nil, h (i, t) j n' hn' h3] at h4
  exact h4

/-- Let some vectors have at most two components which are not zero, and let an involution exchange
these.  Then two vectors which are orthogonal to a third one are proportional. -/
private theorem sum_mul_sum_eq {κ : Type*} [Fintype κ] {σ : κ → κ} (hσ : Function.Involutive σ)
    {t u v₀ v₁ v₂ : κ → ℤ} {k₁ k₂ : κ} (ht : ∀ k k', t k ≠ 0 → t k' ≠ 0 → k' = k ∨ k' = σ k)
    (hv₀ : ∀ k k', v₀ k ≠ 0 → v₀ k' ≠ 0 → k' = k ∨ k' = σ k)
    (hv₁ : ∀ k k', v₁ k ≠ 0 → v₁ k' ≠ 0 → k' = k ∨ k' = σ k)
    (hv₂ : ∀ k k', v₂ k ≠ 0 → v₂ k' ≠ 0 → k' = k ∨ k' = σ k) (hk₁ : v₁ k₁ ≠ 0)
    (hk₂ : v₂ k₂ ≠ 0) (hk : k₂ = k₁ ∨ k₂ = σ k₁) (h₀ : ∑ k, t k * v₀ k ≠ 0)
    (h₁ : ∑ k, t k * v₁ k ≠ 0) (h₂ : ∑ k, t k * v₂ k = 0) (hu : ∑ k, u k * v₂ k = 0) :
    (∑ k, u k * v₁ k) * ∑ k, t k * v₀ k = (∑ k, u k * v₀ k) * ∑ k, t k * v₁ k := by
  classical
  have htrans {k k' k'' : κ} (h : k' = k ∨ k' = σ k) (h' : k'' = k' ∨ k'' = σ k') :
      k'' = k ∨ k'' = σ k := by
    rcases h with rfl | rfl
    · exact h'
    · rw [hσ k] at h'
      exact h'.symm
  have hne {v : κ → ℤ} (h : ∑ k, t k * v k ≠ 0) : ∃ k, t k ≠ 0 ∧ v k ≠ 0 := by
    obtain ⟨k, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨k, left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
  obtain ⟨k₃, h3, h3'⟩ := hne h₁
  obtain ⟨k₄, h4, h4'⟩ := hne h₀
  have hk₄ := htrans (hv₁ k₁ k₃ hk₁ h3') (ht k₃ k₄ h3 h4)
  have hsum (u : κ → ℤ) {v : κ → ℤ} (hv : ∀ k, v k ≠ 0 → k = k₁ ∨ k = σ k₁) : ∑ k, u k * v k =
      u k₁ * v k₁ + u (σ k₁) * if σ k₁ = k₁ then 0 else v (σ k₁) := by
    have h5 : ∀ k, k ≠ k₁ → k ≠ σ k₁ → u k * v k = 0 := fun k h h' => by
      rw [not_imp_comm.1 (hv k) (not_or.2 ⟨h, h'⟩), mul_zero]
    split_ifs with h
    · rw [mul_zero, add_zero]
      exact Fintype.sum_eq_single k₁ fun k hk => h5 k hk fun h' => hk (h'.trans h)
    · exact Fintype.sum_eq_add _ _ (Ne.symm h) fun k hk => h5 k hk.1 hk.2
  have hs₀ (k) (h : v₀ k ≠ 0) := htrans hk₄ (hv₀ k₄ k h4' h)
  have hs₂ (k) (h : v₂ k ≠ 0) := htrans hk (hv₂ k₂ k hk₂ h)
  rw [hsum _ hs₂] at h₂ hu
  rw [hsum _ hs₀, hsum _ hs₀, hsum _ fun k => hv₁ k₁ k hk₁, hsum _ fun k => hv₁ k₁ k hk₁]
  -- the two vectors are proportional
  have h5 : u k₁ * t (σ k₁) - u (σ k₁) * t k₁ = 0 := by
    by_cases h6 : v₂ k₁ = 0
    · have h7 : k₂ ≠ k₁ := fun h => hk₂ (h ▸ h6)
      obtain rfl := hk.resolve_left h7
      rw [if_neg h7] at h₂ hu
      exact (mul_eq_zero.1 (show v₂ (σ k₁) * _ = 0 by
        linear_combination u k₁ * h₂ - t k₁ * hu)).resolve_left hk₂
    · exact (mul_eq_zero.1 (show v₂ k₁ * _ = 0 by
        linear_combination t (σ k₁) * hu - u (σ k₁) * h₂)).resolve_left h6
  linear_combination (v₁ k₁ * (if σ k₁ = k₁ then 0 else v₀ (σ k₁)) -
    v₀ k₁ * if σ k₁ = k₁ then 0 else v₁ (σ k₁)) * h5

/-- **Three halves over the neck of genus two**, one of which makes all numbers zero for insertions
of a certain kind: then the numbers of the two others are proportional for these insertions. -/
theorem IsFramedNeck.exists_forall_number_eq_mul
    (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low) {L M M' : TwistedHalf f.toFun A c}
    {R R' R'' : TwistedHalf (fun i y => -f.toFun i y) (fun y => -A y) c} (hM : 0 < M.card)
    (h₁ : ∃ n ≠ 0, M.HasNumber R' n) (h₂ : ∃ n ≠ 0, M.HasNumber R'' n)
    (h₃ : ∃ n ≠ 0, M'.HasNumber R n) (h₄ : ∃ n ≠ 0, M'.HasNumber R' n) (h₅ : M'.HasNumber R'' 0)
    {X X' X'' : TwistedSpace} {i : OpenPartialHomeomorph L.toPiece X}
    {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ}
    {i' : OpenPartialHomeomorph L.toPiece X'} {k' : OpenPartialHomeomorph R'.toPiece X'} {T' : ℝ}
    {i'' : OpenPartialHomeomorph L.toPiece X''} {k'' : OpenPartialHomeomorph R''.toPiece X''}
    {T'' : ℝ} (hX : L.IsUnion R X i k T) (hX' : L.IsUnion R' X' i' k' T')
    (hX'' : L.IsUnion R'' X'' i'' k'' T'') (hXc : X.IsConnected) (hXc' : X'.IsConnected)
    (hXc'' : X''.IsConnected) {P : Set (Place L.toPiece)}
    (hP : ∀ p ∈ P, p.region ⊆ {x | L.neckTime x < 1 / 2})
    (h0 : ∀ (l : List (Place L.toPiece)) (l'' : List (Place X''.toPiece)), IsSeparated l →
      (∀ p ∈ l, p ∈ P) → List.Forall₂ (Place.IsImage i'') l l'' → number X'' l'' = 0) :
    ∃ r : ℚ, r ≠ 0 ∧ ∀ (l : List (Place L.toPiece)) (l₁ : List (Place X.toPiece))
      (l₂ : List (Place X'.toPiece)), IsSeparated l → (∀ p ∈ l, p ∈ P) →
      List.Forall₂ (Place.IsImage i) l l₁ → List.Forall₂ (Place.IsImage i') l l₂ →
      (number X' l₂ : ℚ) = r * number X l₁ := by
  have := hN.preconnectedSpace
  have : ConnectedSpace N := { toNonempty := ⟨up 0⟩ }
  obtain ⟨n₁, hn₁, h₁⟩ := h₁
  obtain ⟨n₂, hn₂, h₂⟩ := h₂
  obtain ⟨n₃, hn₃, h₃⟩ := h₃
  obtain ⟨n₄, hn₄, h₄⟩ := h₄
  have := h₁.preconnectedSpace
  have := hX.symm.preconnectedSpace hXc
  -- two lists of insertions
  have key (l : Bool → List (Place L.toPiece)) (hl : ∀ t, IsSeparated (l t))
      (hlP : ∀ t, ∀ p ∈ l t, p ∈ P) : ∃ r : ℚ, r ≠ 0 ∧ ∀ t l₁ l₂,
        List.Forall₂ (Place.IsImage i) (l t) l₁ → List.Forall₂ (Place.IsImage i') (l t) l₂ →
        (number X' l₂ : ℚ) = r * number X l₁ := by
    have hlt (t) (p) (hp : p ∈ l t) := hP p (hlP t p hp)
    obtain ⟨u, v, hu, hv, h⟩ := hN.exists_forall_number_eq_mul_sum (L := ![L, M, M'])
      (R := ![R, R', R'']) (α := Bool) (l := Fin.cases l fun _ _ => []) (fun i => by
        fin_cases i
        exacts [hX.preconnectedSpace hXc, h₁.preconnectedSpace, h₃.preconnectedSpace]) (fun i => by
        fin_cases i
        exacts [hX.symm.preconnectedSpace hXc, hX'.symm.preconnectedSpace hXc',
          hX''.symm.preconnectedSpace hXc'']) (fun a b => by
        fin_cases a <;> fin_cases b
        · exact ⟨X, i, k, T, hX, hXc⟩
        · exact ⟨X', i', k', T', hX', hXc'⟩
        · exact ⟨X'', i'', k'', T'', hX'', hXc''⟩
        · obtain ⟨Y, φ, ψ, hY⟩ := M.exists_isUnion R le_rfl
          exact ⟨Y, φ, ψ, 1, hY, hY.isConnected_of_card_pos hM⟩
        exacts [h₁.exists_isUnion, h₂.exists_isUnion, h₃.exists_isUnion, h₄.exists_isUnion,
          h₅.exists_isUnion]) (Fin.cases hl fun _ _ => List.Pairwise.nil)
      (Fin.cases hlt fun _ _ _ hp => absurd hp List.not_mem_nil)
    have h0' (a : Fin 2) (b : Fin 3) {n : ℤ}
        (hab : (![M, M'] a).HasNumber (![R, R', R''] b) n) :
        |∑ k, u a.succ true k * v b k| = |n| := hab.abs_eq fun X φ ψ T hU hX =>
      (h a.succ b X φ ψ T hU hX).imp fun ε hε => hε true [] .nil
    have hne (b : Fin 3) {n : ℤ} (hn : n ≠ 0) (hab : M.HasNumber (![R, R', R''] b) n) :
        ∃ k, u 1 true k ≠ 0 ∧ v b k ≠ 0 := by
      obtain ⟨k, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (abs_ne_zero.1 ((h0' 0 b hab).trans_ne (abs_ne_zero.2 hn)))
      exact ⟨k, left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    obtain ⟨k₁, hk₁, hk₁'⟩ := hne 1 hn₁ h₁
    obtain ⟨k₂, hk₂, hk₂'⟩ := hne 2 hn₂ h₂
    have hp : ∑ k, u 2 true k * v 0 k ≠ 0 :=
      abs_ne_zero.1 ((h0' 1 0 h₃).trans_ne (abs_ne_zero.2 hn₃))
    have hq : ∑ k, u 2 true k * v 1 k ≠ 0 :=
      abs_ne_zero.1 ((h0' 1 1 h₄).trans_ne (abs_ne_zero.2 hn₄))
    have hpq (w : (Fin 3 → ℤˣ) → ℤ) := sum_mul_sum_eq (σ := fun s => ![s 1, s 0, s 2]) (u := w)
      (fun s => by ext j; fin_cases j <;> rfl) (hu 2 true) (hv 0) (hv 1) (hv 2) hk₁' hk₂'
      (hu 1 true k₁ k₂ hk₁ hk₂) hp hq (abs_eq_zero.1 ((h0' 1 2 h₅).trans abs_zero))
    obtain ⟨ε, hε⟩ := h 0 0 X i k T hX hXc
    obtain ⟨ε', hε'⟩ := h 0 1 X' i' k' T' hX' hXc'
    obtain ⟨ε'', hε''⟩ := h 0 2 X'' i'' k'' T'' hX'' hXc''
    generalize ∑ k, u 2 true k * v 0 k = p at hp hpq
    generalize ∑ k, u 2 true k * v 1 k = q at hq hpq
    have hp : (p : ℚ) ≠ 0 := Int.cast_ne_zero.2 hp
    refine ⟨ε' * ε * q / p, ?_, fun t l₁ l₂ h1 h2 => ?_⟩
    · refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (Int.cast_ne_zero.2 hq)) hp <;>
        exact Int.cast_ne_zero.2 (Units.ne_zero _)
    · obtain ⟨l₃, -, h3, -⟩ := hX''.exists_places (m := []) (fun p hp x hx =>
        lt_trans (α := ℝ) (hlt t p hp hx) (by norm_num)) (by simp)
      have h4 := hε'' t l₃ h3
      rw [h0 (l t) l₃ (hl t) (hlP t) h3, zero_eq_mul] at h4
      have h5 := hpq (u 0 t) (h4.resolve_left (Units.ne_zero _))
      rw [hε t l₁ h1, hε' t l₂ h2, div_mul_eq_mul_div, eq_div_iff hp]
      generalize ∑ k, u 0 t k * v 0 k = s at h5 ⊢
      generalize ∑ k, u 0 t k * v 1 k = s' at h5 ⊢
      have h5 : (s' * p : ℚ) = s * q := by exact_mod_cast h5
      have h6 : (ε : ℚ) * ε = 1 := by
        rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
      push_cast
      linear_combination (ε' : ℚ) * h5 - ε' * q * s * h6
  by_cases h : ∃ (l : List (Place L.toPiece)) (l₁ : List (Place X.toPiece)), IsSeparated l ∧
      (∀ p ∈ l, p ∈ P) ∧ List.Forall₂ (Place.IsImage i) l l₁ ∧ number X l₁ ≠ 0
  · obtain ⟨l, l₁, hl, hlt, hl₁, h⟩ := h
    obtain ⟨l₂, -, hl₂, -⟩ := hX'.exists_places (m := []) (fun p hp x hx =>
      lt_trans (α := ℝ) (hP p (hlt p hp) hx) (by norm_num)) (by simp)
    refine ⟨number X' l₂ / number X l₁, ?_, fun m m₁ m₂ hm hmt hm₁ hm₂ => ?_⟩
    · obtain ⟨r, hr, h1⟩ := key (fun _ => l) (fun _ => hl) fun _ => hlt
      rw [h1 true l₁ l₂ hl₁ hl₂, mul_div_cancel_right₀ _ (Int.cast_ne_zero.2 h)]
      exact hr
    · obtain ⟨r, hr, h1⟩ := key (fun t => cond t l m) (Bool.forall_bool.2 ⟨hm, hl⟩)
        (Bool.forall_bool.2 ⟨hmt, hlt⟩)
      rw [h1 true l₁ l₂ hl₁ hl₂, mul_div_cancel_right₀ _ (Int.cast_ne_zero.2 h)]
      exact h1 false m₁ m₂ hm₁ hm₂
  · push Not at h
    refine ⟨1, one_ne_zero, fun m m₁ m₂ hm hmt hm₁ hm₂ => ?_⟩
    obtain ⟨r, hr, h1⟩ := key (fun _ => m) (fun _ => hm) fun _ => hmt
    rw [h1 true m₁ m₂ hm₁ hm₂, h m m₁ hm hmt hm₁, Int.cast_zero, mul_zero, mul_zero]

end FurtherProofs.PropertyP
