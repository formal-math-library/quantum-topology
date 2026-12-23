/-
Functions of relative framed links with collared ends which are constant along isotopies.
-/
import Canon.Lemmas.Skein.Relative.EndNormal.AllEnds

/-!
# Isotopies between links with collared ends

Let every framed point have a collar, read in a chart.  A function of subsets which is constant
along the isotopies of relative framed links whose ends are collared throughout takes the same value
at any two isotopic links with collared ends, whatever happens at the ends in between.

This is the part of `Skein.exists_linearMap_of_isCollaredBelow` that does not need the skein
relations: the function may have values in any type.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_eq_of_isEndBackground`: one framed point.
* `FurtherTheorems.GraphLikeBasis.eq_of_isCollaredBelow`: all the framed points.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k : ℕ} {ξ : Fin k → ℝ → W} {M : Type*}

/-- **From links collared at a framed point to all links.**  Within a background `Q` for the framed
point `ξ i`, a function of subsets which is constant along the families that are collared at `ξ i`
agrees, at the links collared at `ξ i`, with a function which is constant along all families. -/
theorem exists_eq_of_isEndBackground {i : Fin k} {Q : ℝ → ∀ m : ℕ, (Fin m → ℝ × ℝ → W) → Prop}
    (hQ : IsEndBackground ξ i Q) (hξ : IsFramedPoints I univ ξ) {x₀ : W} {G : ℝ × ℝ → E}
    (hG : IsChartCollar I ξ i x₀ (-1) 1 G) (Φ : Set W → M)
    (hiso : ∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → W)
      (a : ℝ → Fin m → ℝ × ℝ → W) (j : Fin m) (e : Bool), IsRelFamily I univ ξ b a →
      (∀ u ∈ Icc (0 : ℝ) 1, Q ε m (a u) ∧
        IsCollaredAt ξ i (collarMap I x₀ G) (-1) ε (a u) j e) →
      Φ (bandSet (b 0) ∪ arcSet (a 0)) = Φ (bandSet (b 1) ∪ arcSet (a 1))) :
    ∃ Φ' : Set W → M,
      (∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → W)
        (a : ℝ → Fin m → ℝ × ℝ → W), IsRelFamily I univ ξ b a →
        (∀ u ∈ Icc (0 : ℝ) 1, Q ε m (a u)) →
        Φ' (bandSet (b 0) ∪ arcSet (a 0)) = Φ' (bandSet (b 1) ∪ arcSet (a 1))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W)
        (j : Fin m) (e : Bool), IsRelLinkParam I univ ξ b a → Q ε m a →
        IsCollaredAt ξ i (collarMap I x₀ G) (-1) ε a j e →
        Φ' (bandSet b ∪ arcSet a) = Φ (bandSet b ∪ arcSet a) := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨Ψ, hΨ, hΨc⟩ := exists_collaredValue hQ hξ hG (Or.inr ⟨rfl, rfl⟩) Φ hiso
  -- the value at a parametrised link is the value of `Φ` at the collared end of an end family
  have hend : ∀ {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {j : Fin m}
      {e : Bool} {S : ℝ → ℝ × ℝ → W} {ε ε' : ℝ}, 0 < ε → Q ε m a →
      (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t) → IsEndFamily I ξ b a j e S →
      0 < ε' → IsCollaredAt ξ i (collarMap I x₀ G) (-1) ε' (Function.update a j (S 1)) j e →
      Ψ n m b a = Φ (bandSet b ∪ arcSet (Function.update a j (S 1))) := by
    intro n m b a j e S ε ε' hε hQa hje hS hε' hc
    have hε₀ : 0 < min (min ε ε') (1 / 2) := lt_min (lt_min hε hε') (by norm_num)
    have hQS := hS.forall_background hQ hξ hje (ε := min (min ε ε') (1 / 2))
      (min_le_right _ _) (hQ.mono ((min_le_left _ _).trans (min_le_left _ _)) hQa)
    rw [← hΨc _ hε₀ n m b _ j e (hS.1.2.2 1 h1) (hQS 1 h1)
      (hc.mono ((min_le_left _ _).trans (min_le_right _ _)))]
    refine hΨ _ hε₀ n m (fun _ => b) (fun v => Function.update a j (S v)) hS.1 hQS a _
      (fun j' p hp => ?_) fun _ _ _ => rfl
    rcases eq_or_ne j' j with rfl | hj
    · rw [Function.update_self, hS.2.1 p hp]
    · rw [Function.update_of_ne hj]
  -- the function of subsets
  refine ⟨fun L => if h : ∃ x : M, ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W)
    (ε : ℝ), 0 < ε ∧ IsRelLinkParam I univ ξ b a ∧ Q ε m a ∧ L = bandSet b ∪ arcSet a ∧
      Ψ n m b a = x then h.choose else Φ ∅, ?_⟩
  have hval : ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (ε : ℝ), 0 < ε →
      IsRelLinkParam I univ ξ b a → Q ε m a → (if h : ∃ x : M, ∃ (n' m' : ℕ)
        (b' : Fin n' → ℝ × ℝ → W) (a' : Fin m' → ℝ × ℝ → W) (ε : ℝ), 0 < ε ∧
          IsRelLinkParam I univ ξ b' a' ∧ Q ε m' a' ∧
            bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a' ∧ Ψ n' m' b' a' = x
        then h.choose else Φ ∅) = Ψ n m b a := by
    intro n m b a ε hε hp hQa
    have h : ∃ x : M, ∃ (n' m' : ℕ) (b' : Fin n' → ℝ × ℝ → W) (a' : Fin m' → ℝ × ℝ → W) (ε : ℝ),
        0 < ε ∧ IsRelLinkParam I univ ξ b' a' ∧ Q ε m' a' ∧
          bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a' ∧ Ψ n' m' b' a' = x :=
      ⟨_, n, m, b, a, ε, hε, hp, hQa, rfl, rfl⟩
    rw [dif_pos h]
    obtain ⟨n', m', b', a', ε', hε', hp', hQa', hL, hx⟩ := h.choose_spec
    rw [← hx]
    -- two parametrisations of one link have the same value
    obtain ⟨j, e, hje⟩ := hp.exists_endGerm_eq hξ i
    obtain ⟨j', e', hje'⟩ := hp'.exists_endGerm_eq hξ i
    obtain ⟨ε'', S, S', hε'', hS, hS', hc, hc', hset⟩ :=
      hp.exists_isEndFamily_of_eq hξ hG (Or.inr ⟨rfl, rfl⟩) hje hp' hje' hL
    rw [hend hε hQa hje hS hε'' hc, hend hε' hQa' hje' hS' hε'' hc', hset]
  refine ⟨fun ε hε n m b a hba hQa => ?_, fun ε hε n m b a j e hp hQa hc =>
    (hval n m b a ε hε hp hQa).trans (hΨc ε hε n m b a j e hp hQa hc)⟩
  exact ((hval n m _ _ ε hε (hba.2.2 0 h0) (hQa 0 h0)).trans
    (hΨ ε hε n m b a hba hQa (a 0) (a 1) (fun _ _ _ => rfl) fun _ _ _ => rfl)).trans
      (hval n m _ _ ε hε (hba.2.2 1 h1) (hQa 1 h1)).symm

/-- **From links with collared ends to all links.**  A function of subsets which is constant along
the families whose ends on the first `r` framed points are collared agrees, at the links with such
ends, with a function which is constant along all isotopies of relative framed links. -/
theorem exists_eq_of_isCollaredBelow (hξ : IsFramedPoints I univ ξ) {x₀ : Fin k → W}
    {G : Fin k → ℝ × ℝ → E} (hG : ∀ i, IsChartCollar I ξ i (x₀ i) (-1) 1 (G i)) {r : ℕ}
    (hr : r ≤ k) (Φ : Set W → M)
    (hiso : ∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → W)
      (a : ℝ → Fin m → ℝ × ℝ → W), IsRelFamily I univ ξ b a →
      (∀ u ∈ Icc (0 : ℝ) 1,
        IsCollaredBelow ξ (fun i => collarMap I (x₀ i) (G i)) r ε m (a u)) →
      Φ (bandSet (b 0) ∪ arcSet (a 0)) = Φ (bandSet (b 1) ∪ arcSet (a 1))) :
    ∃ Φ' : Set W → M, (∀ L L', Directed.RelBandIsotopic I univ ξ L L' → Φ' L = Φ' L') ∧
      ∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
        IsRelLinkParam I univ ξ b a →
        IsCollaredBelow ξ (fun i => collarMap I (x₀ i) (G i)) r ε m a →
        Φ' (bandSet b ∪ arcSet a) = Φ (bandSet b ∪ arcSet a) := by
  induction r generalizing Φ with
  | zero =>
    refine ⟨Φ, ?_, fun _ _ _ _ _ _ _ _ => rfl⟩
    rintro L L' ⟨n, m, b, a, hb, ha, hp, rfl, rfl⟩
    exact hiso 1 one_pos n m b a ⟨hb, ha, hp⟩ fun _ _ i hi => absurd hi (Nat.not_lt_zero _)
  | succ r ih =>
    obtain ⟨Φ₁, k1, k2⟩ := exists_eq_of_isEndBackground
      (isEndBackground_isCollaredBelow hξ (fun i => collarMap I (x₀ i) (G i)) ⟨r, hr⟩) hξ
      (hG ⟨r, hr⟩) Φ fun ε hε n m b a j e hba h => hiso ε hε n m b a hba fun u hu =>
        (h u hu).1.succ (hba.2.2 u hu) (h u hu).2 rfl
    obtain ⟨Φ', k3, k4⟩ := ih (Nat.le_of_succ_le hr) Φ₁ k1
    refine ⟨Φ', k3, fun ε hε n m b a hp hc => ?_⟩
    obtain ⟨j, e, hje⟩ := hp.exists_endGerm_eq hξ ⟨r, hr⟩
    rw [k4 ε hε n m b a hp hc.of_succ]
    exact k2 ε hε n m b a j e hp hc.of_succ ⟨hje, hc ⟨r, hr⟩ (Nat.lt_succ_self r) j e hje⟩

/-- **Isotopic links with collared ends.**  A function of subsets which is constant along the
families of relative framed links all of whose ends are collared takes the same value at two
isotopic links all of whose ends are collared. -/
theorem eq_of_isCollaredBelow (hξ : IsFramedPoints I univ ξ) {x₀ : Fin k → W}
    {G : Fin k → ℝ × ℝ → E} (hG : ∀ i, IsChartCollar I ξ i (x₀ i) (-1) 1 (G i)) (Φ : Set W → M)
    (hiso : ∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → W)
      (a : ℝ → Fin m → ℝ × ℝ → W), IsRelFamily I univ ξ b a →
      (∀ u ∈ Icc (0 : ℝ) 1,
        IsCollaredBelow ξ (fun i => collarMap I (x₀ i) (G i)) k ε m (a u)) →
      Φ (bandSet (b 0) ∪ arcSet (a 0)) = Φ (bandSet (b 1) ∪ arcSet (a 1)))
    {n m n' m' : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {b' : Fin n' → ℝ × ℝ → W}
    {a' : Fin m' → ℝ × ℝ → W} {ε : ℝ} (hε : 0 < ε) (hp : IsRelLinkParam I univ ξ b a)
    (hc : IsCollaredBelow ξ (fun i => collarMap I (x₀ i) (G i)) k ε m a)
    (hp' : IsRelLinkParam I univ ξ b' a')
    (hc' : IsCollaredBelow ξ (fun i => collarMap I (x₀ i) (G i)) k ε m' a')
    (h : Relation.EqvGen (Directed.RelBandIsotopic I univ ξ) (bandSet b ∪ arcSet a)
      (bandSet b' ∪ arcSet a')) :
    Φ (bandSet b ∪ arcSet a) = Φ (bandSet b' ∪ arcSet a') := by
  obtain ⟨Φ', k1, k2⟩ := exists_eq_of_isCollaredBelow hξ hG le_rfl Φ hiso
  have hΦ' : ∀ L L', Relation.EqvGen (Directed.RelBandIsotopic I univ ξ) L L' → Φ' L = Φ' L' := by
    intro L L' h
    induction h with
    | rel _ _ h => exact k1 _ _ h
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  rw [← k2 ε hε n m b a hp hc, ← k2 ε hε n' m' b' a' hp' hc', hΦ' _ _ h]

end FurtherTheorems.GraphLikeBasis
