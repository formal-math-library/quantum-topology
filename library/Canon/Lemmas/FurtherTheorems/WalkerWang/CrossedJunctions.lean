/-
The junctions on an edge on which a string passes between two layers of a loop.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.ExchangeBend
import Canon.Lemmas.FusionTheory.WalkerWang.Plaquette
import Canon.Lemmas.FurtherTheorems.WalkerWang.CrossedEdge

/-!
# The exchange of two strings that cross on an edge

On an edge on which two strings cross, the exchanges at its two ends have opposite senses and
contract to their monodromy. Between two layers of the loop, summed over the inner or outer loop
weighted by its dimension, this is the scalar of a loop round the string.

## Main definitions

* `FurtherTheorems.WalkerWang.crossKernel`: the contraction of the two exchanges.

## Main results

* `FurtherTheorems.WalkerWang.sum_qdim_crossKernel`
-/

-- the sums over junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open FusionTheory FusionTheory.BondPair Matrix

universe u

namespace FurtherTheorems.WalkerWang

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The contraction of the exchanges of a loop `t` and a string `s` at the two ends of an edge on
which they cross: the senses at the two ends are opposite. -/
noncomputable def crossKernel (B : T.Braiding) (σ o : Bool) (t s : M)
    (y y' : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) : ℂ :=
  ∑ z, star (edgeExchange B (!σ) o t s y z) * edgeExchange B σ o t s y' z

/-- The matrix of the monodromy of two strings on pairs of junctions. -/
noncomputable def monodromyGauge (B : T.Braiding) (σ : Bool) (x y D U : M) :
    Matrix (Pairs T x y D U) (Pairs T x y D U) ℂ :=
  gaugeAgainst T x y D U * diagonal (fun l : Fusions T x y D U => B.monodromy σ x y l.1) *
    (gaugeAgainst T x y D U)ᴴ

/-- The contraction where the loop runs along the edge: the string is outside. -/
theorem crossKernel_true (B : T.Braiding) (σ : Bool) (t s : M)
    (y y' : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    crossKernel B σ true t s y y' =
      liftBlocks pairJunctions pairJunctions (fun p => monodromyGauge B σ s t p.1 p.2) y' y := by
  simp only [crossKernel, edgeExchange, star_liftBlocks, mul_comm (liftBlocks _ _ _ _ y)]
  rw [sum_liftBlocks_mul pairJunctions_injective]
  simp only [conjTranspose_exchangeGauge, Bool.not_not, exchangeGauge_mul_exchangeGauge]
  rfl

/-- The contraction where the loop runs against the edge: the string is inside. -/
theorem crossKernel_false (B : T.Braiding) (σ : Bool) (t s : M)
    (y y' : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    crossKernel B σ false t s y y' = liftBlocks (Prod.swap ∘ pairJunctions)
      (Prod.swap ∘ pairJunctions) (fun p => monodromyGauge B σ t s p.1 p.2) y' y := by
  simp only [crossKernel, edgeExchange, star_liftBlocks, mul_comm (liftBlocks _ _ _ _ y)]
  rw [sum_liftBlocks_mul (Prod.swap_injective.comp pairJunctions_injective)]
  simp only [conjTranspose_exchangeGauge, Bool.not_not, exchangeGauge_mul_exchangeGauge]
  rfl

/-- The sums over the junctions of the two loops, with the string outside. -/
theorem sum_junctions_true {s t u w D U X X' : M}
    (κ : ∀ p : M × M, Matrix (Pairs T s t p.1 p.2) (Pairs T s t p.1 p.2) ℂ)
    (G : ∀ p : M × M, Matrix (Pairs T t u p.1 p.2) (Fusions T u t p.1 p.2) ℂ)
    (a : T.V s X U) (a' : T.V s X' U) (i : T.V u t w) (l : T.V w D X) (l' : T.V w D X') :
    ∑ k : Σ a b c, T.V a b c, ∑ k' : Σ a b c, T.V a b c, ∑ m : Σ a b c, T.V a b c,
      liftBlocks pairJunctions pairJunctions κ (⟨s, X', U, a'⟩, k') (⟨s, X, U, a⟩, k) *
        (liftBlocks pairJunctions fusionJunction G (k, m) (⟨w, i⟩, ⟨w, D, X, l⟩) *
          star (liftBlocks pairJunctions fusionJunction G (k', m) (⟨w, i⟩, ⟨w, D, X', l'⟩))) =
      ∑ Y, ∑ k : T.V t Y X, ∑ k' : T.V t Y X', ∑ m : T.V u D Y,
        κ (Y, U) ⟨X', a', k'⟩ ⟨X, a, k⟩ * (G (D, X) ⟨Y, k, m⟩ ⟨w, i, l⟩ *
          star (G (D, X') ⟨Y, k', m⟩ ⟨w, i, l'⟩)) := by
  have hκ : ∀ {Y : M} (k : T.V t Y X) (k' : T.V t Y X'),
      liftBlocks pairJunctions pairJunctions κ (⟨s, X', U, a'⟩, ⟨t, Y, X', k'⟩)
        (⟨s, X, U, a⟩, ⟨t, Y, X, k⟩) = κ (Y, U) ⟨X', a', k'⟩ ⟨X, a, k⟩ := fun {Y} k k' =>
    liftBlocks_apply pairJunctions_injective pairJunctions_injective (Y, U)
      (⟨X', a', k'⟩ : Pairs T s t Y U) (⟨X, a, k⟩ : Pairs T s t Y U)
  have hG : ∀ {X Y : M} (k : T.V t Y X) (m : T.V u D Y) (l : T.V w D X),
      liftBlocks pairJunctions fusionJunction G (⟨t, Y, X, k⟩, ⟨u, D, Y, m⟩)
        (⟨w, i⟩, ⟨w, D, X, l⟩) = G (D, X) ⟨Y, k, m⟩ ⟨w, i, l⟩ := fun {X Y} k m l =>
    liftBlocks_apply pairJunctions_injective fusionJunction_injective (D, X)
      (⟨Y, k, m⟩ : Pairs T t u D X) (⟨w, i, l⟩ : Fusions T u t D X)
  let e (x : Σ Y, T.V t Y X × T.V t Y X' × T.V u D Y) :
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) :=
    (⟨t, x.1, X, x.2.1⟩, ⟨t, x.1, X', x.2.2.1⟩, ⟨u, D, x.1, x.2.2.2⟩)
  have he : Function.Injective e := by
    rintro ⟨Y, k, k', m⟩ ⟨Y', j, j', n⟩ h
    simp only [e, Prod.mk.injEq] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    cases h₁
    cases h₂
    cases h₃
    rfl
  let F (x : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) : ℂ :=
    liftBlocks pairJunctions pairJunctions κ (⟨s, X', U, a'⟩, x.2.1) (⟨s, X, U, a⟩, x.1) *
      (liftBlocks pairJunctions fusionJunction G (x.1, x.2.2) (⟨w, i⟩, ⟨w, D, X, l⟩) *
        star (liftBlocks pairJunctions fusionJunction G (x.2.1, x.2.2) (⟨w, i⟩, ⟨w, D, X', l'⟩)))
  simp only [← Fintype.sum_prod_type', ← hκ, ← hG]
  refine Eq.trans ?_ (Fintype.sum_sigma fun x => F (e x))
  refine (Fintype.sum_of_injective e he _ _ ?_ fun _ => rfl).symm
  rintro ⟨k, k', m⟩ hx
  by_contra hne
  obtain ⟨⟨Y, U'⟩, ⟨X₁, a₁, k₁⟩, ⟨X₂, a₂, k₂⟩, h₁, h₂⟩ :=
    exists_of_liftBlocks_ne_zero (left_ne_zero_of_mul hne)
  obtain ⟨⟨D', X₃⟩, ⟨Y', k₃, m₃⟩, ⟨w', i', l₃⟩, h₃, h₄⟩ :=
    exists_of_liftBlocks_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul hne))
  cases h₁
  cases h₂
  cases h₃
  cases h₄
  exact hx ⟨⟨_, _, _, _⟩, rfl⟩

/-- The sums over the junctions of the two loops, with the string inside. -/
theorem sum_junctions_false {s t u w D U X X' : M}
    (κ : ∀ p : M × M, Matrix (Pairs T t s p.1 p.2) (Pairs T t s p.1 p.2) ℂ)
    (G : ∀ p : M × M, Matrix (Pairs T u t p.1 p.2) (Fusions T u t p.1 p.2) ℂ)
    (a : T.V s D X) (a' : T.V s D X') (i : T.V u t w) (l : T.V w X U) (l' : T.V w X' U) :
    ∑ k : Σ a b c, T.V a b c, ∑ k' : Σ a b c, T.V a b c, ∑ m : Σ a b c, T.V a b c,
      liftBlocks (Prod.swap ∘ pairJunctions) (Prod.swap ∘ pairJunctions) κ
          (⟨s, D, X', a'⟩, k') (⟨s, D, X, a⟩, k) *
        (liftBlocks (Prod.swap ∘ pairJunctions) fusionJunction G (k, m) (⟨w, i⟩, ⟨w, X, U, l⟩) *
          star (liftBlocks (Prod.swap ∘ pairJunctions) fusionJunction G (k', m)
            (⟨w, i⟩, ⟨w, X', U, l'⟩))) =
      ∑ Y, ∑ k : T.V t X Y, ∑ k' : T.V t X' Y, ∑ m : T.V u Y U,
        κ (D, Y) ⟨X', k', a'⟩ ⟨X, k, a⟩ * (G (X, U) ⟨Y, m, k⟩ ⟨w, i, l⟩ *
          star (G (X', U) ⟨Y, m, k'⟩ ⟨w, i, l'⟩)) := by
  have hinj {x y : M} :=
    Prod.swap_injective.comp (pairJunctions_injective (T := T) (x := x) (y := y))
  have hκ : ∀ {Y : M} (k : T.V t X Y) (k' : T.V t X' Y),
      liftBlocks (Prod.swap ∘ pairJunctions) (Prod.swap ∘ pairJunctions) κ
        (⟨s, D, X', a'⟩, ⟨t, X', Y, k'⟩) (⟨s, D, X, a⟩, ⟨t, X, Y, k⟩) =
          κ (D, Y) ⟨X', k', a'⟩ ⟨X, k, a⟩ := fun {Y} k k' =>
    liftBlocks_apply hinj hinj (D, Y) (⟨X', k', a'⟩ : Pairs T t s D Y)
      (⟨X, k, a⟩ : Pairs T t s D Y)
  have hG : ∀ {X Y : M} (k : T.V t X Y) (m : T.V u Y U) (l : T.V w X U),
      liftBlocks (Prod.swap ∘ pairJunctions) fusionJunction G (⟨t, X, Y, k⟩, ⟨u, Y, U, m⟩)
        (⟨w, i⟩, ⟨w, X, U, l⟩) = G (X, U) ⟨Y, m, k⟩ ⟨w, i, l⟩ := fun {X Y} k m l =>
    liftBlocks_apply hinj fusionJunction_injective (X, U)
      (⟨Y, m, k⟩ : Pairs T u t X U) (⟨w, i, l⟩ : Fusions T u t X U)
  let e (x : Σ Y, T.V t X Y × T.V t X' Y × T.V u Y U) :
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) :=
    (⟨t, X, x.1, x.2.1⟩, ⟨t, X', x.1, x.2.2.1⟩, ⟨u, x.1, U, x.2.2.2⟩)
  have he : Function.Injective e := by
    rintro ⟨Y, k, k', m⟩ ⟨Y', j, j', n⟩ h
    simp only [e, Prod.mk.injEq] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    cases h₁
    cases h₂
    cases h₃
    rfl
  let F (x : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) : ℂ :=
    liftBlocks (Prod.swap ∘ pairJunctions) (Prod.swap ∘ pairJunctions) κ
        (⟨s, D, X', a'⟩, x.2.1) (⟨s, D, X, a⟩, x.1) *
      (liftBlocks (Prod.swap ∘ pairJunctions) fusionJunction G (x.1, x.2.2)
          (⟨w, i⟩, ⟨w, X, U, l⟩) *
        star (liftBlocks (Prod.swap ∘ pairJunctions) fusionJunction G (x.2.1, x.2.2)
          (⟨w, i⟩, ⟨w, X', U, l'⟩)))
  simp only [← Fintype.sum_prod_type', ← hκ, ← hG]
  refine Eq.trans ?_ (Fintype.sum_sigma fun x => F (e x))
  refine (Fintype.sum_of_injective e he _ _ ?_ fun _ => rfl).symm
  rintro ⟨k, k', m⟩ hx
  by_contra hne
  obtain ⟨⟨D', Y⟩, ⟨X₁, k₁, a₁⟩, ⟨X₂, k₂, a₂⟩, h₁, h₂⟩ :=
    exists_of_liftBlocks_ne_zero (left_ne_zero_of_mul hne)
  obtain ⟨⟨X₃, U'⟩, ⟨Y', m₃, k₃⟩, ⟨w', i', l₃⟩, h₃, h₄⟩ :=
    exists_of_liftBlocks_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul hne))
  cases h₁
  cases h₂
  cases h₃
  cases h₄
  exact hx ⟨⟨_, _, _, _⟩, rfl⟩

/-- The exchange in the gauge along the edge is a change of the channel. -/
theorem gaugeAlong_apply (B : T.Braiding) (h : Bool) {t u w D X : M} (r : Pairs T t u D X)
    (i : T.V u t w) (l : T.V w D X) :
    gaugeAlong B h t u D X r ⟨w, i, l⟩ =
      ∑ i' : T.V t u w, gaugeAgainst T t u D X r ⟨w, i', l⟩ * B.exchangeMatrix h t u w i' i := by
  rw [gaugeAlong, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single w,
    Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Fintype.sum_eq_single l]
    · simp [crossBlock]
    · intro l' hl
      simp [crossBlock, Matrix.one_apply_ne hl]
  · intro w' hw
    exact Finset.sum_eq_zero fun x _ => by simp [crossBlock, blockDiagonal'_apply_ne _ _ _ hw]

/-- Summed over the channels, the exchange in the gauge along the edge drops out. -/
theorem sum_gaugeAlong_mul_star (B : T.Braiding) (h : Bool) {t u w D X X' : M}
    (r : Pairs T t u D X) (r' : Pairs T t u D X') (l : T.V w D X) (l' : T.V w D X') :
    ∑ i : T.V u t w, gaugeAlong B h t u D X r ⟨w, i, l⟩ *
        star (gaugeAlong B h t u D X' r' ⟨w, i, l'⟩) =
      ∑ i : T.V t u w, gaugeAgainst T t u D X r ⟨w, i, l⟩ *
        star (gaugeAgainst T t u D X' r' ⟨w, i, l'⟩) := by
  have hR : ∀ i j : T.V t u w, ∑ k, B.exchangeMatrix h t u w i k *
      star (B.exchangeMatrix h t u w j k) = if i = j then 1 else 0 := by
    intro i j
    have h' := congrFun (congrFun (B.exchangeMatrix_mul_not h t u w) i) j
    rw [← B.conjTranspose_exchangeMatrix, Matrix.mul_apply, Matrix.one_apply] at h'
    exact h'
  simp only [gaugeAlong_apply, star_sum, star_mul', Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Fintype.sum_eq_single i]
  · have h' := hR i i
    rw [if_pos rfl] at h'
    rw [← mul_one (gaugeAgainst T t u D X r ⟨w, i, l⟩ * _), ← h', Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · intro j hj
    have h' := hR i j
    rw [if_neg hj.symm] at h'
    rw [← mul_zero (gaugeAgainst T t u D X r ⟨w, i, l⟩ *
      star (gaugeAgainst T t u D X' r' ⟨w, j, l'⟩)), ← h', Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- A loop round a string has the same value with the roles of the two strings interchanged. -/
theorem loopValue_eq (B : T.Braiding) (σ : Bool) (s t : M) : loopValue B σ s t =
    (T.qdim s : ℂ)⁻¹ *
      ∑ c, (Fintype.card (T.V t s c) : ℂ) * (T.qdim c : ℂ) * B.monodromy σ t s c := by
  rw [loopValue]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
  rw [B.card_V_comm, Braiding.monodromy, Braiding.monodromy, mul_comm (T.topologicalSpin B s)]

/-- **An edge on which a string passes between two layers of a loop.** Summed over the channels of
the two loops `u` and `t`, weighted by the dimension of `u`, the contraction is the value of a loop
`t` round the string `s`, whatever the directions. -/
theorem sum_qdim_crossKernel (B : T.Braiding) (σ o h : Bool) {s t w : M}
    {a a' l l' : Σ a b c, T.V a b c} (ha : a.1 = s) (ha' : a'.1 = s) (hl : l.1 = w)
    (hl' : l'.1 = w) (h₁ : junctionOld o a = junctionNew o l)
    (h₂ : junctionOld o a' = junctionNew o l') (h₃ : junctionNew o a = junctionNew o a')
    (h₄ : junctionOld o l = junctionOld o l') :
    ∑ u, (T.qdim u : ℂ) * ∑ i : T.V u t w, ∑ k, ∑ k', ∑ m, crossKernel B σ o t s (a, k) (a', k') *
      (bondGauge B t u o h (k, m) (⟨w, i⟩, l) * star (bondGauge B t u o h (k', m) (⟨w, i⟩, l'))) =
      if a = a' ∧ l = l' then T.qdim w * loopValue B σ s t else 0 := by
  obtain ⟨s₁, ab, ac, a⟩ := a
  obtain ⟨s₂, ab', ac', a'⟩ := a'
  obtain ⟨w₁, lb, lc, l⟩ := l
  obtain ⟨w₂, lb', lc', l'⟩ := l'
  obtain rfl : s = s₁ := ha.symm
  obtain rfl : s = s₂ := ha'.symm
  obtain rfl : w = w₁ := hl.symm
  obtain rfl : w = w₂ := hl'.symm
  cases o
  · obtain rfl : ac = lb := h₁
    obtain rfl : ac' = lb' := h₂
    obtain rfl : ab = ab' := h₃
    obtain rfl : lc = lc' := h₄
    have hc := closeLabelLeft_channelScalar (T := T) t s fun c => B.monodromy σ t s c
    rw [← loopValue_eq] at hc
    refine Eq.trans ?_ ((sum_qdim_gauge_outer (κ := fun Y => monodromyGauge B σ t s ab Y)
      (fun Y r' => pairVec_comp_channelScalar _ r') hc (⟨ac, l, a⟩ : Pairs T w s ab lc)
        ⟨ac', l', a'⟩).trans (if_congr ?_ rfl rfl))
    · simp only [crossKernel_false, bondGauge]
      refine Finset.sum_congr rfl fun u _ => congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      exact sum_junctions_false (fun p => monodromyGauge B σ t s p.1 p.2)
        (fun p => gaugeAgainst T u t p.1 p.2) a a' i l l'
    · exact ⟨fun e => by cases e; exact ⟨rfl, rfl⟩, fun ⟨e, e'⟩ => by cases e; cases e'; rfl⟩
  · obtain rfl : ab = lc := h₁
    obtain rfl : ab' = lc' := h₂
    obtain rfl : ac = ac' := h₃
    obtain rfl : lb = lb' := h₄
    have hc := closeLabel_channelScalar (T := T) s t fun c => B.monodromy σ s t c
    refine Eq.trans ?_ ((sum_qdim_gauge_inner (κ := fun Y => monodromyGauge B σ s t Y ac)
      (fun Y r' => pairVec_comp_channelScalar _ r') hc (⟨ab, a, l⟩ : Pairs T s w lb ac)
        ⟨ab', a', l'⟩).trans (if_congr ?_ rfl rfl))
    · simp only [crossKernel_true, bondGauge]
      refine Finset.sum_congr rfl fun u _ => congrArg _ ?_
      rw [Finset.sum_congr rfl fun i _ => sum_junctions_true
        (fun p => monodromyGauge B σ s t p.1 p.2) (fun p => gaugeAlong B h t u p.1 p.2)
          a a' i l l']
      have hcomm : ∀ {ι : Type} [Fintype ι]
          (G : ι → ∀ Y, T.V t Y ab → T.V t Y ab' → T.V u lb Y → ℂ),
          ∑ i, ∑ Y, ∑ k, ∑ k', ∑ m, G i Y k k' m = ∑ Y, ∑ k, ∑ k', ∑ m, ∑ i, G i Y k k' m := by
        intro ι _ G
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun k _ => Finset.sum_comm.trans ?_
        exact Finset.sum_congr rfl fun k' _ => Finset.sum_comm
      rw [hcomm, hcomm]
      simp only [← Finset.mul_sum, sum_gaugeAlong_mul_star]
    · exact ⟨fun e => by cases e; exact ⟨rfl, rfl⟩, fun ⟨e, e'⟩ => by cases e; cases e'; rfl⟩

end FurtherTheorems.WalkerWang
