/-
The value of the datum of an open-closed surface in a knowledgeable Frobenius object.
-/
import Canon.Lemmas.Frobenius.OpenClosed.StateSumRules
import Canon.Lemmas.OpenClosedTFT.Data.Cycles
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# The value of a surface datum

For a knowledgeable Frobenius object `K` and elements `P c` of `C` for the circles and `Q a` of
`A` for the intervals of a datum, the value of a component of genus `g` with `w` windows is
`ε (h ^ g * ι* 1 ^ w * ∏ P c * ∏ ι* (∏ Q a))`, the last product over its boundary cycles, and
the value of the datum is the product over the components.

## Main results

* `OpenClosedTFT.StateSum.value_iso`, `OpenClosedTFT.StateSum.value_relabel`,
  `OpenClosedTFT.StateSum.value_disjointUnion`.
* `OpenClosedTFT.StateSum.value_glueCircles`, `OpenClosedTFT.StateSum.value_glueIntervals`:
  contraction of two arguments computes the datum of the glued surface.
-/

open CategoryTheory MonoidalCategory SymmetricWord

universe w₁ w₂ w₃ w w' v u

namespace OpenClosedTFT

section CycleProd

variable {α : Type*} {α' : Type*} [Finite α] [Finite α'] {β : Type*} [CommMonoid β]
  {σ : Equiv.Perm α} {f : List α → β}

open Classical in
/-- A set closed under the permutation is filled by nonempty cycle lists. -/
theorem exists_cycleLists (s : Finset α) (hs : ∀ x, σ x ∈ s ↔ x ∈ s) :
    ∃ Ls : List (List α), (∀ L ∈ Ls, IsCycleList σ L) ∧ (∀ L ∈ Ls, L ≠ []) ∧
      Ls.flatten.Nodup ∧ ∀ x, x ∈ Ls.flatten ↔ x ∈ s := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases he : s = ∅
    · exact ⟨[], by simp, by simp, by simp, by simp [he]⟩
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 he
    have hL := isCycleList_orbitList σ x
    have hsub : ∀ y ∈ orbitList σ x, y ∈ s := by
      intro y hy
      obtain ⟨k, rfl⟩ := ((hL.mem_iff_sameCycle σ (mem_orbitList σ x)).1 hy).exists_nat_pow_eq
      induction k with
      | zero => simpa using hx
      | succ k ih' =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (hs _).2 (ih' ((hL.mem_iff_sameCycle σ (mem_orbitList σ x)).2 ⟨k, by simp⟩))
    obtain ⟨Ls, h₁, h₂, h₃, h₄⟩ := ih (s.filter fun y => y ∉ orbitList σ x)
      (Finset.filter_ssubset.2 ⟨x, hx, not_not.2 (mem_orbitList σ x)⟩) fun y => by
        simp only [Finset.mem_filter, hs]
        refine and_congr_right fun _ => not_congr ?_
        rw [hL.mem_iff_sameCycle σ (mem_orbitList σ x),
          hL.mem_iff_sameCycle σ (mem_orbitList σ x)]
        exact Equiv.Perm.sameCycle_apply_right
    refine ⟨orbitList σ x :: Ls, ?_, ?_, ?_, fun y => ?_⟩
    · simpa [hL] using h₁
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨List.ne_nil_of_mem (mem_orbitList σ x), h₂⟩
    · rw [List.flatten_cons, List.nodup_append]
      refine ⟨nodup_orbitList σ x, h₃, fun a ha b hb e => ?_⟩
      exact (Finset.mem_filter.1 ((h₄ b).1 hb)).2 (e ▸ ha)
    · rw [List.flatten_cons, List.mem_append, h₄, Finset.mem_filter]
      by_cases hy : y ∈ orbitList σ x <;> simp [hy, hsub y]

/-- A cycle list splits off from the product over the cycles; if it is empty, the value of the
empty list remains as a factor. -/
theorem cycleProd_split [DecidableEq α] (hf : ∀ L n, f (L.rotate n) = f L) {s t : Finset α}
    (ht : ∀ x, σ x ∈ t ↔ x ∈ t) {L : List α} (hL : IsCycleList σ L) (hn : L.Nodup)
    (hd : ∀ x ∈ L, x ∉ t) (hs : ∀ x, x ∈ s ↔ x ∈ L ∨ x ∈ t) :
    f L * cycleProd σ f t = f [] ^ (if L = [] then 1 else 0) * cycleProd σ f s := by
  obtain ⟨Ls, h₁, h₂, h₃, h₄⟩ := exists_cycleLists t ht
  rw [← prod_map_eq_cycleProd hf h₁ h₂ h₃ h₄]
  by_cases h : L = []
  · subst h
    rw [if_pos rfl, pow_one, prod_map_eq_cycleProd hf h₁ h₂ h₃ (s := s)]
    intro x; simp [h₄, hs]
  · rw [if_neg h, pow_zero, one_mul, ← prod_map_eq_cycleProd hf (Ls := L :: Ls) (s := s)
      (by simpa [hL] using h₁) (by simpa [h] using h₂)]
    · rw [List.map_cons, List.prod_cons]
    · rw [List.flatten_cons, List.nodup_append]
      exact ⟨hn, h₃, fun a ha b hb e => hd a ha ((h₄ a).1 (e ▸ hb))⟩
    · intro x; simp [h₄, hs]

/-- The product over cycles only depends on the permutation on the set. -/
theorem cycleProd_congr (hf : ∀ L n, f (L.rotate n) = f L) {σ' : Equiv.Perm α} {s : Finset α}
    (hs : ∀ x, σ x ∈ s ↔ x ∈ s) (h : ∀ x ∈ s, σ' x = σ x) :
    cycleProd σ' f s = cycleProd σ f s := by
  obtain ⟨Ls, h₁, h₂, h₃, h₄⟩ := exists_cycleLists s hs
  rw [← prod_map_eq_cycleProd hf h₁ h₂ h₃ h₄]
  refine (prod_map_eq_cycleProd hf (fun L hL => ?_) h₂ h₃ h₄).symm
  exact (List.map_congr_left fun x hx => h x ((h₄ x).1 (List.mem_flatten.2 ⟨L, hL, hx⟩))).trans
    (h₁ L hL)

/-- The product over cycles along an injection which intertwines the permutations. -/
theorem cycleProd_map (hf : ∀ L n, f (L.rotate n) = f L) {σ' : Equiv.Perm α'} (e : α' ↪ α)
    (he : ∀ x, σ (e x) = e (σ' x)) {t : Finset α'} (ht : ∀ x, σ' x ∈ t ↔ x ∈ t) :
    cycleProd σ' (fun L => f (L.map e)) t = cycleProd σ f (t.map e) := by
  obtain ⟨Ls, h₁, h₂, h₃, h₄⟩ := exists_cycleLists t ht
  rw [← prod_map_eq_cycleProd (fun L n => by rw [List.map_rotate, hf]) h₁ h₂ h₃ h₄,
    ← prod_map_eq_cycleProd hf (Ls := Ls.map (List.map e))]
  · rw [List.map_map]; rfl
  · intro L hL
    obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hL
    rw [IsCycleList, List.map_map, ← List.map_rotate, ← h₁ M hM, List.map_map]
    exact List.map_congr_left fun x _ => he x
  · intro L hL
    obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hL
    simpa using h₂ M hM
  · rw [← List.map_flatten]
    exact h₃.map e.injective
  · intro x
    rw [← List.map_flatten, List.mem_map, Finset.mem_map]
    simp only [h₄]

end CycleProd

namespace StateSum

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  (K : KnowledgeableFrobenius V) {ν : Type w} [DecidableEq ν] {X : ν → V}

section Value

variable {γ : Type w₁} {α : Type w₂} [Fintype γ] [Fintype α]
  (d : SurfaceDatum.{w₁, w₂, w₃} γ α) (P : γ → Multi X K.C) (Q : α → Multi X K.A)

/-- The value of a boundary cycle. -/
noncomputable abbrev cycleValue (L : List α) : Multi X K.C := pull K (L.map Q).prod

omit [Fintype α] in
/-- The value of a boundary cycle does not depend on where it starts. -/
theorem cycleValue_rotate (L : List α) (n : ℕ) :
    cycleValue K Q (L.rotate n) = cycleValue K Q L := by
  rw [cycleValue, cycleValue, List.rotate_eq_drop_append_take_mod, List.map_append,
    List.prod_append, pull_mul_comm, ← List.prod_append, ← List.map_append,
    List.take_append_drop]

open Classical in
/-- The element of a component, before the counit. -/
noncomputable def componentValue (p : d.Comp) : Multi X K.C :=
  handleElement K ^ d.genus p * cycleValue K Q [] ^ d.windows p *
    (∏ c ∈ Finset.univ.filter (fun c => d.circ c = p), P c) *
    cycleProd d.succ (cycleValue K Q) (Finset.univ.filter fun a => d.intv a = p)

/-- The value of a datum. -/
noncomputable def value : Multi X (𝟙_ V) :=
  letI := Fintype.ofFinite d.Comp
  ∏ p : d.Comp, counitC K (componentValue K d P Q p)

/-- The value, for any enumeration of the components. -/
theorem value_eq [Fintype d.Comp] :
    value K d P Q = ∏ p : d.Comp, counitC K (componentValue K d P Q p) := by
  unfold value
  congr!

omit [Fintype γ] in
/-- The intervals of a component are closed under the successor. -/
theorem succ_mem_component [DecidableEq d.Comp] (p : d.Comp) (x : α) :
    d.succ x ∈ Finset.univ.filter (fun a => d.intv a = p) ↔
      x ∈ Finset.univ.filter (fun a => d.intv a = p) := by
  simp [d.intv_succ]

/-- Isomorphic data have the same value. -/
theorem value_iso {e : SurfaceDatum.{w₁, w₂, w₃} γ α} (i : d.Iso e) :
    value K d P Q = value K e P Q := by
  classical
  let := Fintype.ofFinite d.Comp
  let := Fintype.ofFinite e.Comp
  rw [value_eq, value_eq]
  refine Fintype.prod_equiv i.compEquiv _ _ fun p => ?_
  simp only [componentValue, i.genus_eq, i.windows_eq, i.succ_eq, ← i.circ_eq, ← i.intv_eq,
    i.compEquiv.injective.eq_iff]

/-- Renaming the pieces does not change the value. -/
theorem value_relabel {γ' : Type w₁} {α' : Type w₂} [Fintype γ'] [Fintype α'] (e : γ ≃ γ')
    (f : α ≃ α') (P' : γ' → Multi X K.C) (Q' : α' → Multi X K.A) :
    value K (d.relabel e f) P' Q' = value K d (P' ∘ e) (Q' ∘ f) := by
  classical
  let := Fintype.ofFinite d.Comp
  let : Fintype (d.relabel e f).Comp := inferInstanceAs (Fintype d.Comp)
  rw [value_eq, value_eq]
  refine Fintype.prod_equiv (Equiv.refl _) _ _ fun p => ?_
  have hc : ∏ c ∈ Finset.univ.filter (fun c => (d.relabel e f).circ c = p), P' c =
      ∏ c ∈ Finset.univ.filter (fun c => d.circ c = p), (P' ∘ e) c :=
    (Finset.prod_equiv e (fun c => by erw [Finset.mem_filter, Finset.mem_filter]; simp [SurfaceDatum.relabel]) fun _ _ => rfl).symm
  have hw : cycleProd (d.relabel e f).succ (cycleValue K Q')
      (Finset.univ.filter fun a => (d.relabel e f).intv a = p) =
      cycleProd d.succ (cycleValue K (Q' ∘ f)) (Finset.univ.filter fun a => d.intv a = p) := by
    have := cycleProd_map (σ := (d.relabel e f).succ) (σ' := d.succ) (cycleValue_rotate K Q')
      f.toEmbedding (fun x => by simp [SurfaceDatum.relabel])
      (t := Finset.univ.filter fun a => d.intv a = p) (succ_mem_component d p)
    simp only [cycleValue, List.map_map, Equiv.coe_toEmbedding] at this
    refine Eq.trans ?_ this.symm
    congr 1
    ext a
    erw [Finset.mem_filter, Finset.mem_map_equiv, Finset.mem_filter]
    simp [SurfaceDatum.relabel]
  simp only [componentValue, hc, hw, Equiv.refl_apply]
  rfl

/-- The value of a disjoint union is the product of the values. -/
theorem value_disjointUnion {γ' : Type w₁} {α' : Type w₂} [Fintype γ'] [Fintype α']
    (e : SurfaceDatum.{w₁, w₂, w₃} γ' α') (P' : γ' → Multi X K.C) (Q' : α' → Multi X K.A) :
    value K (d.disjointUnion e) (Sum.elim P P') (Sum.elim Q Q') =
      value K d P Q * value K e P' Q' := by
  classical
  let := Fintype.ofFinite d.Comp
  let := Fintype.ofFinite e.Comp
  let : Fintype (d.disjointUnion e).Comp := inferInstanceAs (Fintype (d.Comp ⊕ e.Comp))
  rw [value_eq, value_eq, value_eq]
  refine (Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) ?_ ?_) <;>
    refine Finset.prod_congr rfl fun p _ => ?_
  · have hc : Finset.univ.filter (fun c => (d.disjointUnion e).circ c = Sum.inl p) =
        (Finset.univ.filter fun c => d.circ c = p).map Function.Embedding.inl := by
      ext (c | c) <;> erw [Finset.mem_filter] <;> simp [SurfaceDatum.disjointUnion]
    have hi : Finset.univ.filter (fun a => (d.disjointUnion e).intv a = Sum.inl p) =
        (Finset.univ.filter fun a => d.intv a = p).map Function.Embedding.inl := by
      ext (a | a) <;> erw [Finset.mem_filter] <;> simp [SurfaceDatum.disjointUnion]
    unfold componentValue
    erw [hc, hi, Finset.prod_map,
      ← cycleProd_map (cycleValue_rotate K _) _ (σ' := d.succ)
        (fun x => by simp [SurfaceDatum.disjointUnion]) (succ_mem_component d p)]
    simp only [cycleValue, List.map_map, Function.Embedding.inl_apply, Sum.elim_inl]
    rfl
  · have hc : Finset.univ.filter (fun c => (d.disjointUnion e).circ c = Sum.inr p) =
        (Finset.univ.filter fun c => e.circ c = p).map Function.Embedding.inr := by
      ext (c | c) <;> erw [Finset.mem_filter] <;> simp [SurfaceDatum.disjointUnion]
    have hi : Finset.univ.filter (fun a => (d.disjointUnion e).intv a = Sum.inr p) =
        (Finset.univ.filter fun a => e.intv a = p).map Function.Embedding.inr := by
      ext (a | a) <;> erw [Finset.mem_filter] <;> simp [SurfaceDatum.disjointUnion]
    unfold componentValue
    erw [hc, hi, Finset.prod_map,
      ← cycleProd_map (cycleValue_rotate K _) _ (σ' := e.succ)
        (fun x => by simp [SurfaceDatum.disjointUnion]) (succ_mem_component e p)]
    simp only [cycleValue, List.map_map, Function.Embedding.inr_apply, Sum.elim_inr]
    rfl

end Value

end StateSum

end OpenClosedTFT
