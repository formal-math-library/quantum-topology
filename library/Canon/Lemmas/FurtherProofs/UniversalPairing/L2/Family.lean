/-
The pairing of square summable cocycles of one piece of a family.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Chain
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Pieces

/-!
# One piece of a family

Groups `L i` are mapped to a group `P` with finite quotients `G k`, some of them through a finitely
presented subgroup `X` of `P`.  Subspaces `E k` of families of functions on the quotients, indexed
by finitely many elements of the `L i`, are isotropic for a chain on the `L i`, local for a relation
`r` on pairs of an index and an element of `P`, and close to subspaces that contain the restrictions
of the cocycles of `X`.  Then the pairing of two square summable cocycles of `X` over every union of
classes of `r` vanishes.

## Main results

* `Canon.ProfiniteBoundary.pairing_chain_restrictions_eq_zero`: restrictions of cocycles of a group
  in which the chain bounds are isotropic.
* `Canon.ProfiniteBoundary.sum_linearCombination_tsum_eq_zero`: the pairing of cocycles of a piece.
-/

open Filter Function Module

noncomputable section

namespace Canon.ProfiniteBoundary

/-- **Restrictions of cocycles are isotropic** for a chain that bounds. -/
theorem pairing_chain_restrictions_eq_zero {P X G : Type*} [Group P] [Group X] [Group G]
    [Fintype G] {I : Type} [Fintype I] {L : I → Type} [∀ i, Group (L i)] {F : ∀ i, Finset (L i)}
    {d : ∀ i, L i × L i →₀ ℝ} {a : ∀ i, L i →* X} (u : X →* P) (f : P →* G)
    (hF : ∀ i, ∀ g ∈ (d i).support, g.1 ∈ F i ∧ g.2 ∈ F i)
    (hd : ∀ i (h : L i → ℝ),
      Finsupp.linearCombination ℝ (fun g => h g.1 + h g.2 - h (g.1 * g.2)) (d i) = 0)
    (hb : ∀ b : X → X → ℝ, (∀ x y z, b y z + b x (y * z) = b (x * y) z + b x y) →
      ∑ i, Finsupp.linearCombination ℝ (fun g => b (a i g.1) (a i g.2)) (d i) = 0)
    {e e' : EuclideanSpace ℝ ((Σ i, F i) × G)}
    (he : e ∈ restrictions (f.comp u) (fun m : Σ i, F i => a m.1 m.2) Sigma.fst)
    (he' : e' ∈ restrictions (f.comp u) (fun m : Σ i, F i => a m.1 m.2) Sigma.fst) :
    pairing f (chain F d fun i g => u (a i g)) e e' = 0 := by
  obtain ⟨w, hw, t, h⟩ := he
  obtain ⟨w', hw', t', h'⟩ := he'
  have key := sum_linearCombination_eq_zero hd hb hw hw' (t := t) (t' := t')
    (fun _ _ _ => rfl) fun _ _ _ => rfl
  have e1 : e.ofLp = fun m => w (a m.1.1 m.1.2) m.2 + t m.1.1 (m.2 * f.comp u (a m.1.1 m.1.2)) -
      t m.1.1 m.2 := funext fun m => h m.1 m.2
  have e2 : e'.ofLp = fun m => w' (a m.1.1 m.1.2) m.2 +
      t' m.1.1 (m.2 * f.comp u (a m.1.1 m.1.2)) - t' m.1.1 m.2 := funext fun m => h' m.1 m.2
  rw [e1, e2, pairing_chain f (fun i g => u (a i g)) hF
    (fun i g x => w (a i g) x + t i (x * f.comp u (a i g)) - t i x)
    fun i g x => w' (a i g) x + t' i (x * f.comp u (a i g)) - t' i x]
  simp_rw [tsum_fintype]
  exact key

section Family

variable {P : Type*} [Group P] {G : ℕ → Type} [∀ k, Group (G k)] [∀ k, Fintype (G k)]
  {π : ∀ k, P →* G k} {I : Type} [Fintype I] {L : I → Type} [∀ i, Group (L i)]
  {F : ∀ i, Finset (L i)} {d : ∀ i, L i × L i →₀ ℝ} {a : ∀ i, L i → P}
  {E E' : ∀ k, Submodule ℝ (EuclideanSpace ℝ ((Σ i, F i) × G k))} {r : Setoid (I × P)}

/-- The inclusion of the index set of some of the boundary groups. -/
def inclusion (F : ∀ i, Finset (L i)) (J : Set I) (m : Σ i : J, F i) : Σ i, F i :=
  ⟨m.1, m.2⟩

omit [Fintype I] [∀ i, Group (L i)] in
theorem inclusion_injective (J : Set I) : Injective (inclusion F J) := by
  rintro ⟨⟨i, hi⟩, g⟩ ⟨⟨j, hj⟩, h⟩ hm
  obtain rfl : i = j := congrArg Sigma.fst hm
  simpa [inclusion] using hm

/-- **The pairing of square summable cocycles of one piece in a family**, over classes of the
relation of the other side. -/
theorem sum_linearCombination_tsum_eq_zero (hπ : ∀ p ≠ 1, ∀ᶠ k in atTop, π k p ≠ 1)
    (hF : ∀ i, ∀ g ∈ (d i).support, g.1 ∈ F i ∧ g.2 ∈ F i)
    (hr : ∀ i g p, r (i, p) (i, p * a i g))
    (hE : ∀ n : (Σ i, F i) × P, ∀ ε > 0, ∃ u : (Σ i, F i) × P →₀ ℝ,
      (∀ m ∈ u.support, r (n.1.1, n.2) (m.1.1, m.2)) ∧ ∀ᶠ k in atTop,
        ‖(E k).starProjection (pushVec (Prod.map id (π k)) (.single n 1)) -
          pushVec (Prod.map id (π k)) u‖ ≤ ε)
    (hc : ∀ k, ∀ e ∈ E k, ∀ e' ∈ E k, pairing (π k) (chain F d a) e e' = 0)
    {H : Set (I × P)} (hH : ∀ m n, r m n → (m ∈ H ↔ n ∈ H))
    (hEE' : ∀ n : (Σ i, F i) × P, ∀ ε > 0, ∀ᶠ k in atTop,
      ‖(E k).starProjection (pushVec (Prod.map id (π k)) (.single n 1)) -
        (E' k).starProjection (pushVec (Prod.map id (π k)) (.single n 1))‖ ≤ ε)
    {X : Type} [Group X] [Group.IsFinitelyPresented X] {u : X →* P} (hu : Injective u)
    {J : Set I} [Fintype J] {b : ∀ i : J, L i →* X} (hb : ∀ (i : J) g, a i g = u (b i g))
    (hX : ∀ k, ∀ e ∈ restrictions ((π k).comp u) (fun m : Σ i : J, F i => b m.1 m.2) Sigma.fst,
      WithLp.toLp 2 (extend (Prod.map (inclusion F J) id) e.ofLp 0) ∈ E' k)
    {z : Fin 2 → X → X → ℝ} (hz : ∀ i, IsCocycle (MonoidHom.id X) (z i))
    (hz2 : ∀ i g, Summable fun x => z i g x ^ 2) :
    ∑ i : J, Finsupp.linearCombination ℝ (fun g : L i × L i => ∑' x : {x // (i.1, u x) ∈ H},
      z 0 (b i g.1) x * z 1 (b i g.2) (x * b i g.1)) (d i) = 0 := by
  classical
  have key := pairing_extend_eq_zero (r := r.comap fun n : (Σ i, F i) × P => (n.1.1, n.2))
    (H := {n | (n.1.1, n.2) ∈ H}) hπ hE hc (fun m n h => hH _ _ h) hEE' hu
    (inclusion_injective J) hX hz hz2
  -- the cocycles as families of functions on the boundary groups
  let Z (l : Fin 2) (i : I) (g : L i) (p : P) : ℝ := if h : i ∈ J then
    if (i, p) ∈ H then extend u (z l (b ⟨i, h⟩ g)) 0 p else 0 else 0
  have hZ (l : Fin 2) : Set.indicator {n : (Σ i, F i) × P | (n.1.1, n.2) ∈ H}
      (extend (Prod.map (inclusion F J) u) (fun n => z l (b n.1.1 n.1.2) n.2) 0) =
        fun n => Z l n.1.1 n.1.2 n.2 := by
    have hj : (Prod.map (inclusion F J) u).Injective := (inclusion_injective J).prodMap hu
    ext ⟨⟨i, g⟩, p⟩
    rw [Set.indicator_apply]
    by_cases hi : i ∈ J
    · simp only [Z, dif_pos hi, Set.mem_ofPred_eq]
      refine if_congr Iff.rfl ?_ rfl
      by_cases hp : ∃ x, u x = p
      · obtain ⟨x, rfl⟩ := hp
        rw [hu.extend_apply]
        exact hj.extend_apply _ _ (⟨⟨i, hi⟩, g⟩, x)
      · rw [extend_apply' _ _ _ hp, extend_apply' _ _ _ fun ⟨n, hn⟩ =>
          hp ⟨n.2, congrArg Prod.snd hn⟩]
        rfl
    · simp only [Z, dif_neg hi]
      have hn : ¬ ∃ n, Prod.map (inclusion F J) u n = (⟨i, g⟩, p) := fun ⟨n, hn⟩ => hi <| by
        have h : n.1.1.1 = i := congrArg (fun m : (Σ i, F i) × P => m.1.1) hn
        exact h ▸ n.1.1.2
      rw [extend_apply' _ _ _ hn]
      simp
  rw [hZ, hZ, pairing_chain (MonoidHom.id P) a hF] at key
  refine Eq.trans (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_) key
  · intro i hi
    rw [Subtype.range_coe] at hi
    simp [Z, hi, Finsupp.linearCombination_apply]
  · intro i
    congr 2
    ext g
    have h : (fun p => Z 0 i g.1 p * Z 1 i g.2 (p * MonoidHom.id P (a i g.1))) =
        extend u ({x | (i.1, u x) ∈ H}.indicator
          fun x => z 0 (b i g.1) x * z 1 (b i g.2) (x * b i g.1)) 0 := by
      ext p
      have hHp : (i.1, p) ∈ H ↔ (i.1, p * a i g.1) ∈ H := hH _ _ (hr _ _ _)
      simp only [Z, dif_pos i.2, MonoidHom.id_apply]
      by_cases hp : ∃ x, u x = p
      · obtain ⟨x, rfl⟩ := hp
        rw [hu.extend_apply, hu.extend_apply, hb, ← map_mul, hu.extend_apply]
        rw [hb, ← map_mul] at hHp
        by_cases hx : (i.1, u x) ∈ H
        · rw [if_pos hx, if_pos (hHp.1 hx), Set.indicator_of_mem (by exact hx)]
        · rw [if_neg hx, zero_mul, Set.indicator_of_notMem (by exact hx)]
      · rw [extend_apply' _ _ _ hp, extend_apply' _ _ _ hp]
        simp
    rw [h, tsum_extend_zero hu, ← tsum_subtype]
    rfl

end Family
end Canon.ProfiniteBoundary
