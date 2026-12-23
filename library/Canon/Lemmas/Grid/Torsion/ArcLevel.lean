/-
The parities of cell weights at labels, and the weighted counts on collapsed homology under the
maps of a commutation and of a stabilization.
-/
import Canon.Lemmas.Grid.Torsion.ArcCommutation
import Canon.Lemmas.Grid.Torsion.ArcOp
import Canon.Lemmas.Grid.Torsion.ArcStabilization

/-!
# Cell weights and moves on collapsed homology

For a labelled diagram the parity of a function `c` on the cells at a label is the sum of `c` over
the cells of which the column or the row, but not both, has that label.  The maps of collapsed
homology of a commutation and of a stabilization next to an `X` carry the operator of any weight
to the operator of every weight with the same parities.

## Main definitions

* `Grid.Diagram.labelParity`: the parity.

## Main results

* `Grid.Diagram.cellMap_eq_of_labelParity_eq`: the operators depend only on the parities.
* `Grid.Diagram.isInduced_commPent_cellMap`: commutations.
* `Grid.Diagram.StabX.isInduced_stabEmbed_cellMap`,
  `Grid.Diagram.StabX.isInduced_throughEmbed_cellMap`: stabilizations in the two patterns.
-/

open Finset MonomialGenerators

namespace Grid

namespace Diagram

variable {n n' l : ℕ}

/-- The sum of a function on the cells over the cells whose column or row, but not both, has the
label `t`. -/
def labelParity (G : Diagram n) (lab : Fin n → Fin (l + 1)) (c : Fin n × Fin n → ZMod 2)
    (t : Fin (l + 1)) : ZMod 2 :=
  ∑ p, c p * ((if lab p.1 = t then 1 else 0) + if lab (G.X.symm p.2) = t then 1 else 0)

/-- The parity at a label is the parity at its component. -/
theorem labelParity_eq_cellParity {G : Diagram n} {lab : Fin n → Fin (l + 1)}
    (e : G.Component ≃ Fin (l + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (c : Fin n × Fin n → ZMod 2) (t : Fin (l + 1)) :
    G.labelParity lab c t = G.cellParity c (e.symm t) := by
  unfold labelParity cellParity
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [← he, Equiv.eq_symm_apply]

/-- The operators of cell weights with equal parities at all labels are equal. -/
theorem cellMap_eq_of_labelParity_eq {G : Diagram n} {lab : Fin n → Fin (l + 1)}
    {m : Fin (l + 1) → Fin n} (e : G.Component ≃ Fin (l + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (hm : ∀ t, lab (m t) = t) {c d : Fin n × Fin n → ZMod 2}
    (h : ∀ t, G.labelParity lab c t = G.labelParity lab d t) : G.cellMap m c = G.cellMap m d := by
  refine cellMap_eq_of_cellParity_eq (fun a b hab => ?_) (funext fun u => ?_)
  · rw [← hm a, ← he, ← hm b, ← he]
    exact congrArg e hab
  · obtain ⟨t, rfl⟩ := e.symm.surjective u
    rw [← labelParity_eq_cellParity e he, ← labelParity_eq_cellParity e he, h]

/-- Parities are additive. -/
theorem labelParity_add (G : Diagram n) (lab : Fin n → Fin (l + 1))
    (c d : Fin n × Fin n → ZMod 2) (t : Fin (l + 1)) :
    G.labelParity lab (c + d) t = G.labelParity lab c t + G.labelParity lab d t := by
  simp [labelParity, add_mul, Finset.sum_add_distrib]

/-- The parities of a function on the cells add up to zero. -/
theorem sum_labelParity (G : Diagram n) (lab : Fin n → Fin (l + 1))
    (c : Fin n × Fin n → ZMod 2) : ∑ t, G.labelParity lab c t = 0 := by
  unfold labelParity
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← Finset.mul_sum]
  simp [Finset.sum_add_distrib, CharTwo.add_self_eq_zero]

/-- Every family of parities with sum zero is realised by weights in any one column. -/
theorem exists_labelParity_eq (G : Diagram n) {lab : Fin n → Fin (l + 1)}
    (hlab : Function.Surjective lab) (a : Fin n) {κ : Fin (l + 1) → ZMod 2}
    (hκ : ∑ t, κ t = 0) :
    ∃ c : Fin n × Fin n → ZMod 2,
      (∀ p, p.1 ≠ a → c p = 0) ∧ ∀ t, G.labelParity lab c t = κ t := by
  choose r hr using hlab
  refine ⟨∑ u, κ u • Pi.single (a, G.X (r u)) 1, fun p hp => ?_, fun t => ?_⟩
  · rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h => hp (by rw [h])), smul_zero]
  · unfold labelParity
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Equiv.symm_apply_apply, hr, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
    by_cases ha : lab a = t
    · simp [ha, hκ]
    · simp [ha]

/-- A map intertwining two weighted counts up to a homotopy that respects the marked variables
intertwines the induced operators. -/
theorem isInduced_cellMap_of_homotopy {G : Diagram n} {G' : Diagram n'} {m : Fin (l + 1) → Fin n}
    {m' : Fin (l + 1) → Fin n'} {c : Fin n × Fin n → ZMod 2} {c' : Fin n' × Fin n' → ZMod 2}
    {φ : Gens n →ₗ[ZMod 2] Gens n'} (H : Gens n →ₗ[ZMod 2] Gens n')
    (hH : ∀ t, H ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m t) =
      mulVar (ZMod 2) (Equiv.Perm (Fin n')) (m' t) ∘ₗ H)
    (h : ∀ z, G'.cellOp ∅ c' (φ z) + φ (G.cellOp ∅ c z) +
      (G'.countOp (ZMod 2) ∅ 0 (H z) + H (G.countOp (ZMod 2) ∅ 0 z)) = 0)
    {F : G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m'}
    (hF : IsInduced G m G' m' φ F) (x : G.collapsedHomology m) :
    F (G.cellMap m c x) = G'.cellMap m' c' (F x) := by
  refine LinearMap.congr_fun ((hF.comp (isInduced_cellMap c)).eq_of_homotopic
    ((isInduced_cellMap c').comp hF) (collapseRel_le_comap H hH) fun z => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ZModModule.sub_eq_add, ZModModule.sub_eq_add,
    show φ (G.cellOp ∅ c z) + G'.cellOp ∅ c' (φ z) +
      (H (G.countOp (ZMod 2) ∅ 0 z) + G'.countOp (ZMod 2) ∅ 0 (H z)) = 0 by
      rw [← h z]; abel]
  exact zero_mem _

/-- **Commutations.**  The map of the pentagons carries the operator of a weight to that of every
weight with the same parities. -/
theorem isInduced_commPent_cellMap {G G' : Diagram n} {i j : Fin n} (hij : (i : ℕ) + 1 = j)
    (hO : G'.O = G.O * Equiv.swap i j) (hX : G'.X = G.X * Equiv.swap i j) (ra : Fin n)
    {lab : Fin n → Fin (l + 1)} {m : Fin (l + 1) → Fin n}
    (e : G.Component ≃ Fin (l + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (e' : G'.Component ≃ Fin (l + 1))
    (he' : ∀ c, e' (G'.comp c) = lab (Equiv.swap i j c))
    (hm : ∀ t, lab (m t) = t) {S : EmptyRectB n → ℤˣ}
    {F : G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology (Equiv.swap i j ∘ m)}
    (hF : IsInduced G m G' (Equiv.swap i j ∘ m) (G.commPent (ZMod 2) S univ i j ra) F)
    {c c' : Fin n × Fin n → ZMod 2}
    (hc : ∀ t, G.labelParity lab c t = G'.labelParity (lab ∘ Equiv.swap i j) c' t)
    (x : G.collapsedHomology m) :
    F (G.cellMap m c x) = G'.cellMap (Equiv.swap i j ∘ m) c' (F x) := by
  have hne : i ≠ j := by intro h; rw [h] at hij; omega
  have hlab : Function.Surjective lab := fun t => ⟨m t, hm t⟩
  -- a weight with the same parities off the two columns
  obtain ⟨d, hdi, hdj, hd⟩ : ∃ d : Fin n × Fin n → ZMod 2, (∀ b, d (i, b) = 0) ∧
      (∀ b, d (j, b) = 0) ∧ ∀ t, G.labelParity lab d t = G.labelParity lab c t := by
    by_cases ha : ∃ a, a ≠ i ∧ a ≠ j
    · obtain ⟨a, hai, haj⟩ := ha
      obtain ⟨d, hd₀, hd⟩ := G.exists_labelParity_eq hlab a (G.sum_labelParity lab c)
      exact ⟨d, fun b => hd₀ _ hai.symm, fun b => hd₀ _ haj.symm, hd⟩
    · push Not at ha
      have hnext : G.next i = j := ha _ fun h => by
        have h' := congrArg G.X h
        rw [next, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h'
        exact G.O_ne_X i h'
      have hall : ∀ a, lab a = lab i := fun a => by
        by_cases h : a = i
        · rw [h]
        · rw [ha a h, ← hnext, ← he, G.comp_next, he]
      refine ⟨0, fun b => rfl, fun b => rfl, fun t => ?_⟩
      rw [show t = lab i from (hm t).symm.trans (hall _)]
      unfold labelParity
      simp only [hall, if_true, CharTwo.add_self_eq_zero, mul_zero]
  have hswap : ∀ p : Fin n × Fin n, d p ≠ 0 → Equiv.swap i j p.1 = p.1 := fun p hp =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hp (by rw [← Prod.mk.eta (p := p), h, hdi]))
      fun h => hp (by rw [← Prod.mk.eta (p := p), h, hdj])
  have hd' : ∀ t, G'.labelParity (lab ∘ Equiv.swap i j) c' t =
      G'.labelParity (lab ∘ Equiv.swap i j) d t := fun t => by
    rw [← hc, ← hd]
    unfold labelParity
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : d p = 0
    · simp [hp]
    · rw [Function.comp_apply, Function.comp_apply, hswap p hp, hX,
        show (G.X * Equiv.swap i j).symm p.2 = Equiv.swap i j (G.X.symm p.2) from rfl,
        Equiv.swap_apply_self]
  rw [cellMap_eq_of_labelParity_eq e he hm (fun t => (hd t).symm),
    cellMap_eq_of_labelParity_eq e' he'
      (fun t => by simp [hm]) hd']
  refine isInduced_cellMap_of_homotopy _ (fun t => ?_)
    (commPent_cellOp hij hO hX ra hdi hdj S) hF x
  have h := commPent_weight_comp_mulVar (G := G) (i := i) (j := j) ra (Equiv.swap i j (m t))
    (fun r => chainWeight d r.rect.chain)
  rwa [Equiv.swap_apply_self] at h

section Stabilization

variable {G : Diagram n} {G' : Diagram (n + 1)} {j : Fin n} {p rO rX : Fin (n + 1)}
  {lab : Fin n → Fin (l + 1)} {lab' : Fin (n + 1) → Fin (l + 1)} {m : Fin (l + 1) → Fin n}

/-- A weight pushed to the cells off the inserted column and row keeps its parities. -/
theorem StabX.labelParity_extend (h : G.StabX G' j p rO rX)
    (hl : ∀ a, lab' (p.succAbove a) = lab a) (hlp : lab' p = lab (G.X.symm j))
    (c : Fin n × Fin n → ZMod 2) (t : Fin (l + 1)) :
    G'.labelParity lab' (Function.extend
        (fun q => ((G.X.symm j).succ.succAbove q.1, j.succ.succAbove q.2)) c 0) t =
      G.labelParity lab c t := by
  set c₀ := G.X.symm j with hc₀
  have hc : G.X c₀ = j := G.X.apply_symm_apply j
  have hinj : Function.Injective fun q : Fin n × Fin n =>
      (c₀.succ.succAbove q.1, j.succ.succAbove q.2) := fun q q' hq => by
    simp only [Prod.mk.injEq] at hq
    exact Prod.ext (Fin.succAbove_right_injective hq.1) (Fin.succAbove_right_injective hq.2)
  have hp := eq_castSucc_or_eq_succ_of_adjacent h.val_add_one_eq_or
  have hcol : ∀ a, lab' (c₀.succ.succAbove a) = lab a := fun a => by
    rcases hp with hp | hp
    · by_cases ha : a = c₀
      · rw [ha, Fin.succAbove_succ_self, ← hp, hlp]
      · rw [show c₀.succ.succAbove a = p.succAbove a from by
          rw [hp]
          unfold Fin.succAbove
          simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at ha ⊢
          split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega, hl]
    · rw [← hp, hl]
  have hrow : ∀ b, lab' (G'.X.symm (j.succ.succAbove b)) = lab (G.X.symm b) := fun b => by
    have hrX : rX = j.castSucc ∨ rX = j.succ := by
      rcases h.rows with ⟨-, h1⟩ | ⟨-, h1⟩
      · exact Or.inr h1
      · exact Or.inl h1
    rcases splitRow_eq j hrX b with hb | ⟨hb, hbj⟩
    · rw [show G'.X.symm (j.succ.succAbove b) = p.succAbove (G.X.symm b) from by
        rw [Equiv.symm_apply_eq, h.X_succAbove, Equiv.apply_symm_apply, hb], hl]
    · subst hbj
      rw [show G'.X.symm (b.succ.succAbove b) = p from ?_, hlp]
      rw [Equiv.symm_apply_eq, h.X_new, Fin.succAbove_succ_self]
      rw [splitRow, if_pos rfl] at hb
      rcases h.rows with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h1.symm
      · rw [hb] at h2
        exact absurd h2 (Fin.castSucc_lt_succ (i := b)).ne'
  unfold labelParity
  simp only [Fintype.sum_prod_type]
  rw [Fin.sum_univ_succAbove _ c₀.succ, Finset.sum_eq_zero fun b _ => ?_, zero_add]
  swap
  · rw [Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => Fin.succAbove_ne _ _ (congrArg Prod.fst hq)]
    exact zero_mul _
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_succAbove _ j.succ]
  rw [Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => Fin.succAbove_ne _ _ (congrArg Prod.snd hq),
    Pi.zero_apply, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hinj.extend_apply c 0 (a, b), hcol, hrow]

variable (h : G.StabX G' j p rO rX) (hl : ∀ a, lab' (p.succAbove a) = lab a)
  (hlp : lab' p = lab (G.X.symm j)) (e' : G'.Component ≃ Fin (l + 1))
  (he' : ∀ c, e' (G'.comp c) = lab' c) (hm : ∀ t, lab (m t) = t)
  {c : Fin n × Fin n → ZMod 2} {c' : Fin (n + 1) × Fin (n + 1) → ZMod 2}
  (hc : ∀ t, G.labelParity lab c t = G'.labelParity lab' c' t)

include h hl hlp e' he' hm hc

/-- **Stabilizations of the second pattern.**  The inclusion carries the operator of a weight to
that of every weight with the same parities. -/
theorem StabX.isInduced_stabEmbed_cellMap (hB : G'.BlockTwo p (G.X.symm j) j)
    {F : G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology (p.succAbove ∘ m)}
    (hF : IsInduced G m G' (p.succAbove ∘ m) (stabEmbed (ZMod 2) p (G.X.symm j) j) F)
    (x : G.collapsedHomology m) :
    F (G.cellMap m c x) = G'.cellMap (p.succAbove ∘ m) c' (F x) := by
  set ι := fun q : Fin n × Fin n => ((G.X.symm j).succ.succAbove q.1, j.succ.succAbove q.2)
  have hι : Function.Injective ι := fun q q' hq => Prod.ext
    (Fin.succAbove_right_injective (congrArg Prod.fst hq))
    (Fin.succAbove_right_injective (congrArg Prod.snd hq))
  rw [cellMap_eq_of_labelParity_eq e' he' (fun t => by rw [Function.comp_apply, hl, hm])
    (fun t => ((hc t).symm.trans (h.labelParity_extend hl hlp c t).symm))]
  refine isInduced_cellMap_of_homotopy 0 (fun t => by simp) (fun z => ?_) hF x
  rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero, add_zero,
    h.cellOp_stabEmbed_of_blockTwo hB (f := c) (f' := Function.extend ι c 0)
      (fun i r => hι.extend_apply c 0 (i, r))
      (fun r => Function.extend_apply' _ _ _ fun ⟨q, hq⟩ =>
        Fin.succAbove_ne _ _ (congrArg Prod.fst hq))
      (fun i => Function.extend_apply' _ _ _ fun ⟨q, hq⟩ =>
        Fin.succAbove_ne _ _ (congrArg Prod.snd hq))]
  exact ZModModule.add_self _

/-- **Stabilizations of the first pattern.**  The inclusion followed by the count of the
rectangles through the `O` of the new column carries the operator of a weight to that of every
weight with the same parities. -/
theorem StabX.isInduced_throughEmbed_cellMap (hB : G'.BlockOne p (G.X.symm j) j)
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB (n + 1) → ℤˣ}
    (hSS' : IsSignRestriction (G.X.symm j).succ j.succ S S')
    {F : G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology (p.succAbove ∘ m)}
    (hF : IsInduced G m G' (p.succAbove ∘ m)
      (G'.signedCountOpThrough (ZMod 2) S' p 0 ∘ₗ stabEmbed (ZMod 2) p (G.X.symm j) j) F)
    (x : G.collapsedHomology m) :
    F (G.cellMap m c x) = G'.cellMap (p.succAbove ∘ m) c' (F x) := by
  set ι := fun q : Fin n × Fin n => ((G.X.symm j).succ.succAbove q.1, j.succ.succAbove q.2)
  have hι : Function.Injective ι := fun q q' hq => Prod.ext
    (Fin.succAbove_right_injective (congrArg Prod.fst hq))
    (Fin.succAbove_right_injective (congrArg Prod.snd hq))
  rw [cellMap_eq_of_labelParity_eq e' he' (fun t => by rw [Function.comp_apply, hl, hm])
    (fun t => ((hc t).symm.trans (h.labelParity_extend hl hlp c t).symm))]
  refine isInduced_cellMap_of_homotopy
    ((derivVar p ∘ₗ G'.cellOp ∅ (Function.extend ι c 0) +
      G'.cellOp ∅ (Function.extend ι c 0) ∘ₗ derivVar p) ∘ₗ
        stabEmbed (ZMod 2) p (G.X.symm j) j) (fun t => ?_) (fun z => ?_) hF x
  · refine LinearMap.ext fun z => ?_
    have hne : ¬ p.succAbove (m t) = p := Fin.succAbove_ne _ _
    have hcm : ∀ w, G'.cellOp ∅ (Function.extend ι c 0)
        (mulVar (ZMod 2) _ (p.succAbove (m t)) w) =
        mulVar (ZMod 2) _ (p.succAbove (m t)) (G'.cellOp ∅ (Function.extend ι c 0) w) := fun w =>
      LinearMap.congr_fun (G'.cellOp_comp_mulVar (Function.extend ι c 0) (p.succAbove (m t))) w
    simp only [LinearMap.comp_apply, LinearMap.add_apply, Function.comp_apply, stabEmbed_mulVar,
      hcm, derivVar_mulVar, if_neg hne, add_zero, map_add]
  · exact h.cellOp_stabEmbed_of_blockOne hB (f := c) (f' := Function.extend ι c 0)
      (fun i r => hι.extend_apply c 0 (i, r))
      (fun r => Function.extend_apply' _ _ _ fun ⟨q, hq⟩ =>
        Fin.succAbove_ne _ _ (congrArg Prod.fst hq))
      (fun i => Function.extend_apply' _ _ _ fun ⟨q, hq⟩ =>
        Fin.succAbove_ne _ _ (congrArg Prod.snd hq)) hSS' z

end Stabilization

end Diagram

end Grid
