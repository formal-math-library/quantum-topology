/-
Codes made of blocks of crossings, for integrals of any type.
-/
import Canon.Lemmas.Hennings.TypedIntegrals.Families
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Factors
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Words

/-!
# Digons and blocks of crossings, for integrals of any type

Two neighbouring crossings of a lower and an upper circle which bound a digon can be left out: the
axiom of the antipode holds for integrals of any type. So the scalar of a code whose crossings lie
in blocks depends on the blocks with an odd number of crossings only.

## Main definitions

* `AdditionalLemmas.Hennings.blockContraction`: the scalar of a code made of blocks.

## Main results

* `AdditionalLemmas.Hennings.contraction_digon`, `AdditionalLemmas.Hennings.contraction_digon_anti`: the
  two-point move.
* `AdditionalLemmas.Hennings.blockContraction_eq`: two codes with the same blocks.
-/

open CategoryTheory MonoidalCategory Kuperberg
open Function
open FurtherProofs.KuperbergFramed (reorder reorder_refl single perm_block perm_block_iff
  comulPow_singleton_comp comp_mulPow_singleton comulPow_tensorMap_two mulPow_two reorder_two
  comul_tensorHom_mul direct oddPart oddPart_sublist oddPart_eq IsDigonPair IsBlockSystem
  flatMap_update flatMap_update_of_notMem)
open scoped MonObj ComonObj HopfObj

universe w w' v u

namespace AdditionalLemmas.Hennings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {H : C} [HopfObj H] {L : C} (P : TypedIntegrals H L) {X : Type w}

/-- Two crossings which follow each other on the lower circle and on the upper circle. -/
theorem comul_crossing_mul {n n' : ℤ} (t : ℤ) (h : Even n ∧ n' = n + 1 ∨ Even n' ∧ n = n' + 1) :
    Δ ≫ (crossing P n t ⊗ₘ crossing P n' t) ≫ μ = ε ≫ η := by
  have e : ∀ n : ℤ, crossing P (n + 1) t = 𝒮[H] ≫ crossing P n t := by
    intro n
    rw [← crossing_one_zero P, crossing_comp_crossing, zero_add, add_comm]
  obtain ⟨hn, rfl⟩ | ⟨hn, rfl⟩ := h
  · have := isBimonHom_crossing P hn t
    rw [e]
    exact (comul_tensorHom_mul _).1
  · have := isBimonHom_crossing P hn t
    rw [e]
    exact (comul_tensorHom_mul _).2

/-- Two crossings which follow each other on the lower circle, and in the opposite order on the
upper circle. -/
theorem comul_crossing_braiding_mul {n n' : ℤ} (t : ℤ)
    (h : Odd n ∧ n' = n + 1 ∨ Odd n' ∧ n = n' + 1) :
    Δ ≫ (crossing P n t ⊗ₘ crossing P n' t) ≫ (β_ H H).hom ≫ μ = ε ≫ η := by
  have e : ∀ n : ℤ, crossing P n t = crossing P (n - 1) t ≫ 𝒮[H] := by
    intro n
    rw [← crossing_one_zero P, crossing_comp_crossing, sub_add_cancel, add_zero]
  have h' : Even (n - 1) ∧ n' - 1 = n - 1 + 1 ∨ Even (n' - 1) ∧ n - 1 = n' - 1 + 1 := by
    obtain ⟨hn, rfl⟩ | ⟨hn, rfl⟩ := h
    · exact .inl ⟨hn.sub_odd odd_one, by ring⟩
    · exact .inr ⟨hn.sub_odd odd_one, by ring⟩
  rw [e n, e n', ← tensorHom_comp_tensorHom_assoc, ← HopfObj.mul_antipode,
    reassoc_of% comul_crossing_mul P t h', HopfObj.one_antipode]

section Names

variable [DecidableEq X] {e : ℤ → (L ⟶ H)} {i : ℤ → (H ⟶ L)} {lower upper : List (ℤ × List X)}
  {x y : X} {l₁ l₂ u₁ u₂ : List X} {m m' : ℤ}

/-- A crossing which carries the counit followed by the unit can be left out. -/
theorem network_erase {f g : X → (H ⟶ H)} (hg : g x = ε ≫ η)
    (hfg : ∀ a ∈ l₁ ++ (l₂ ++ lower.flatMap Prod.snd), f a = g a)
    (h : (((m, l₁ ++ ([x] ++ l₂)) :: lower).flatMap Prod.snd).Perm
      (((m', u₁ ++ ([x] ++ u₂)) :: upper).flatMap Prod.snd))
    (h' : (((m, l₁ ++ l₂) :: lower).flatMap Prod.snd).Perm
      (((m', u₁ ++ u₂) :: upper).flatMap Prod.snd))
    (hL : (((m, l₁ ++ ([x] ++ l₂)) :: lower).flatMap Prod.snd).Nodup) :
    network e i f h' = network e i g h := by
  have key : ((ρ_ H).hom ≫ ε) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ (η ≫ (ρ_ H).inv) =
      (ε ≫ η) ⊗ₘ 𝟙 (𝟙_ C) := by
    rw [tensorHom_id, whiskerRight_id]
    simp only [Category.assoc, Category.id_comp]
  have hL' : (((m, l₁ ++ l₂) :: lower).flatMap Prod.snd).Nodup := by
    refine hL.sublist ?_
    change ((l₁ ++ l₂) ++ _).Sublist ((l₁ ++ ([x] ++ l₂)) ++ _)
    exact (((List.sublist_append_right [x] l₂).append_left l₁)).append_right _
  refine network_replace e i (x := [x]) (y := []) (y' := []) ((single H x).hom ≫ comulPow H 0)
    (mulPow H 0 ≫ (single H x).inv) (comulPow_singleton_comp H x ([] : List X))
    (comp_mulPow_singleton H x ([] : List X)) .nil ?_ h h' hL hL' hfg
  rw [reorder_refl H _ List.nodup_nil]
  change _ = g x ⊗ₘ 𝟙 (𝟙_ C)
  rw [hg]
  exact key

/-- Two crossings which follow each other on two circles, in one order or the other, can be left
out if their endomorphisms between the coproduct and the product are the counit followed by the
unit. -/
theorem network_erase_two {f : X → (H ⟶ H)} {y' : List X}
    (hy : [x, y].Perm y') {k : H ⊗ H ⟶ H}
    (hk : reorder H hy ≫ mulPow H y'.length = H ◁ (ρ_ H).hom ≫ k)
    (hf : Δ ≫ (f x ⊗ₘ f y) ≫ k = ε ≫ η)
    (h : (((m, l₁ ++ ([x, y] ++ l₂)) :: lower).flatMap Prod.snd).Perm
      (((m', u₁ ++ (y' ++ u₂)) :: upper).flatMap Prod.snd))
    (h' : (((m, l₁ ++ l₂) :: lower).flatMap Prod.snd).Perm
      (((m', u₁ ++ u₂) :: upper).flatMap Prod.snd))
    (hL : (((m, l₁ ++ ([x, y] ++ l₂)) :: lower).flatMap Prod.snd).Nodup) :
    network e i f h = network e i f h' := by
  have h₁ : (((m, l₁ ++ ([x] ++ l₂)) :: lower).flatMap Prod.snd).Perm
      (((m', u₁ ++ ([x] ++ u₂)) :: upper).flatMap Prod.snd) :=
    (perm_block_iff (List.Perm.refl [x])).2 h'
  have hx : x ∉ l₁ ++ (l₂ ++ lower.flatMap Prod.snd) := by
    have := (perm_block l₁ [x, y] l₂ (lower.flatMap Prod.snd)).nodup_iff.1 hL
    exact fun hx => (List.nodup_cons.1 this).1 (List.mem_cons_of_mem _ hx)
  have hL₁ : (((m, l₁ ++ ([x] ++ l₂)) :: lower).flatMap Prod.snd).Nodup := by
    refine hL.sublist ?_
    change ((l₁ ++ ([x] ++ l₂)) ++ _).Sublist ((l₁ ++ ([x, y] ++ l₂)) ++ _)
    refine ((List.Sublist.append_left ?_ l₁)).append_right _
    exact (List.Sublist.cons_cons x (List.sublist_cons_self y l₂))
  have hfg : ∀ a ∈ l₁ ++ (l₂ ++ lower.flatMap Prod.snd), f a = Function.update f x (ε ≫ η) a :=
    fun a ha => (Function.update_of_ne (ne_of_mem_of_not_mem ha hx) _ _).symm
  rw [network_erase (g := Function.update f x (ε ≫ η)) (Function.update_self x _ f) hfg h₁ h' hL₁]
  refine network_replace e i (x := [x]) (y := [x, y]) (y' := y')
    ((single H x).hom ≫ comulPow H [x, y].length) (mulPow H y'.length ≫ (single H x).inv)
    (comulPow_singleton_comp H x [x, y]) (comp_mulPow_singleton H x y') hy ?_ h₁ h hL₁ hL hfg
  rw [reassoc_of% hk]
  have key := comulPow_tensorMap_two f x y x k
  rw [hf] at key
  refine key.trans ?_
  change _ = Function.update f x (ε ≫ η) x ⊗ₘ 𝟙 (𝟙_ C)
  rw [Function.update_self, tensorHom_id]

end Names

variable [Preadditive C] [DecidableEq X]

/-- **The two-point move, parallel.** A lower and an upper circle pass the neighbouring crossings
`x`, `y` in the same order; the odd exponent of the antipode is one more than the even one. -/
theorem contraction_digon (lower upper : List (ℤ × List X)) (m k : ℤ)
    (l₁ l₂ u₁ u₂ : List X) {x y : X} (n t : X → ℤ)
    (hL : (((m, l₁ ++ x :: y :: l₂) :: lower).flatMap Prod.snd).Nodup) (ht : t x = t y)
    (hn : Even (n y) ∧ n x = n y + 1 ∨ Even (n x) ∧ n y = n x + 1) :
    contraction P ((m, l₁ ++ x :: y :: l₂) :: lower) ((k, u₁ ++ x :: y :: u₂) :: upper) n t =
      contraction P ((m, l₁ ++ l₂) :: lower) ((k, u₁ ++ u₂) :: upper) n t := by
  refine .trans ?_ (Category.id_comp _)
  refine contraction_eq_of_network P (perm_block_iff (.refl [x, y])) fun h h' => ?_
  refine (congrArg powScalar (network_erase_two (y' := [x, y]) (.refl _) (k := μ) ?_ ?_ h h'
    hL)).trans (Category.id_comp _).symm
  · rw [reorder_refl H _ (hL.sublist ?_), Category.id_comp, mulPow_two]
    exact (List.sublist_append_left [x, y] l₂).trans ((List.sublist_append_right l₁ _).trans
      (List.sublist_append_left _ _))
  · rw [ht]
    exact comul_crossing_mul P (t y) hn.symm

/-- **The two-point move, antiparallel.** The circles pass `x`, `y` in opposite orders; the even
exponent of the antipode is one more than the odd one. -/
theorem contraction_digon_anti (lower upper : List (ℤ × List X)) (m k : ℤ)
    (l₁ l₂ u₁ u₂ : List X) {x y : X} (n t : X → ℤ)
    (hL : (((m, l₁ ++ x :: y :: l₂) :: lower).flatMap Prod.snd).Nodup) (ht : t x = t y)
    (hn : Even (n x) ∧ n x = n y + 1 ∨ Even (n y) ∧ n y = n x + 1) :
    contraction P ((m, l₁ ++ x :: y :: l₂) :: lower) ((k, u₁ ++ y :: x :: u₂) :: upper) n t =
      contraction P ((m, l₁ ++ l₂) :: lower) ((k, u₁ ++ u₂) :: upper) n t := by
  have hxy : x ≠ y := by
    have := (perm_block l₁ [x, y] l₂ (lower.flatMap Prod.snd)).nodup_iff.1 hL
    exact fun e => (List.nodup_cons.1 this).1 (e ▸ List.mem_cons_self)
  have hn' : Odd (n x) ∧ n y = n x + 1 ∨ Odd (n y) ∧ n x = n y + 1 := by
    obtain ⟨h, e⟩ | ⟨h, e⟩ := hn
    · exact .inr ⟨by rw [e] at h; exact (Int.even_add_one.1 h |> Int.not_even_iff_odd.1), e⟩
    · exact .inl ⟨by rw [e] at h; exact (Int.even_add_one.1 h |> Int.not_even_iff_odd.1), e⟩
  refine .trans ?_ (Category.id_comp _)
  refine contraction_eq_of_network P (perm_block_iff (.swap y x [])) fun h h' => ?_
  refine (congrArg powScalar (network_erase_two (y' := [y, x]) (.swap y x [])
    (k := (β_ H H).hom ≫ μ) ?_ ?_ h h' hL)).trans (Category.id_comp _).symm
  · rw [mulPow_two]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ μ) (reorder_two hxy _)).trans (Category.assoc _ _ _))
  · rw [ht]
    exact comul_crossing_braiding_mul P (t y) hn'

section Blocks

variable {g g' : ℕ} {K : Type w'}

/-- The scalar of a code made of blocks: the upper circle `i` has the index `mu i` and runs through
the blocks `σ i`, the lower circle `j` has the index `el j` and runs through the blocks `τ j`,
forwards or backwards as `r` says, and the block `c` consists of the crossings `w c`. -/
noncomputable def blockContraction (el : Fin g' → ℤ) (mu : Fin g → ℤ) (τ : Fin g' → List K)
    (σ : Fin g → List K) (r : K → Bool) (w : K → List X) (a t : X → ℤ) : End (𝟙_ C) :=
  contraction P (List.ofFn fun j => (el j, (τ j).flatMap fun c => direct (r c) (w c)))
    (List.ofFn fun i => (mu i, (σ i).flatMap w)) a t

variable {P} {el : Fin g' → ℤ} {mu : Fin g → ℤ} {τ : Fin g' → List K} {σ : Fin g → List K}
  {r : K → Bool} {w : K → List X} {a t : X → ℤ}

/-- A block loses two neighbours which bound a digon. -/
theorem blockContraction_update [DecidableEq K] {c : K} {x y : X} {l : List X}
    (hw : w c = x :: y :: l) {i : Fin g} {j : Fin g'} (hi : c ∈ σ i) (hj : c ∈ τ j)
    (hσ : ∀ i', c ∈ σ i' → i' = i) (hτ : ∀ j', c ∈ τ j' → j' = j) (hσ' : (σ i).Nodup)
    (hτ' : (τ j).Nodup) (hxy : IsDigonPair a t (r c) x y)
    (hnd : ((List.ofFn fun j => (el j, (τ j).flatMap fun c => direct (r c) (w c))).flatMap
      Prod.snd).Nodup) :
    blockContraction P el mu τ σ r (update w c l) a t = blockContraction P el mu τ σ r w a t := by
  obtain ⟨σ₁, σ₂, hσi⟩ := List.append_of_mem hi
  obtain ⟨τ₁, τ₂, hτj⟩ := List.append_of_mem hj
  obtain _ | g := g
  · exact i.elim0
  obtain _ | g' := g'
  · exact j.elim0
  have hup : ∀ v : List X, (fun i' => (mu i', (σ i').flatMap (update w c v))) =
      update (fun i' => (mu i', (σ i').flatMap w)) i
        (mu i, σ₁.flatMap w ++ (v ++ σ₂.flatMap w)) := fun v => by
    funext i'
    by_cases h : i' = i
    · subst h
      rw [update_self]
      rw [hσi] at hσ' ⊢
      exact congrArg (Prod.mk _) (flatMap_update hσ' (fun _ l => l) v)
    · rw [update_of_ne h]
      exact congrArg (Prod.mk _)
        (flatMap_update_of_notMem (fun h' => h (hσ i' h')) (fun _ l => l) v)
  have hlow : ∀ v : List X, (fun j' => (el j', (τ j').flatMap fun d =>
      direct (r d) (update w c v d))) =
      update (fun j' => (el j', (τ j').flatMap fun d => direct (r d) (w d))) j
        (el j, (τ₁.flatMap fun d => direct (r d) (w d)) ++
          (direct (r c) v ++ τ₂.flatMap fun d => direct (r d) (w d))) := fun v => by
    funext j'
    by_cases h : j' = j
    · subst h
      rw [update_self]
      rw [hτj] at hτ' ⊢
      exact congrArg (Prod.mk _) (flatMap_update hτ' (fun d l => direct (r d) l) v)
    · rw [update_of_ne h]
      exact congrArg (Prod.mk _)
        (flatMap_update_of_notMem (fun h' => h (hτ j' h')) (fun d l => direct (r d) l) v)
  generalize hF : (fun j' => (el j', (τ j').flatMap fun d => direct (r d) (w d))) = F at hnd hlow
  generalize hG : (fun i' => (mu i', (σ i').flatMap w)) = G at hup
  have key : ∀ v : List X, ((List.ofFn fun j' => (el j', (τ j').flatMap fun d =>
      direct (r d) (update w c v d))).flatMap Prod.snd).Nodup →
      blockContraction P el mu τ σ r (update w c v) a t =
      signScalar L (Equiv.swap 0 j).sign ≫ signScalar L (Equiv.swap 0 i).sign ≫
        contraction P ((el j, (τ₁.flatMap fun d => direct (r d) (w d)) ++
          (direct (r c) v ++ τ₂.flatMap fun d => direct (r d) (w d))) ::
            List.ofFn fun k : Fin g' => F (Equiv.swap 0 j k.succ))
          ((mu i, σ₁.flatMap w ++ (v ++ σ₂.flatMap w)) ::
            List.ofFn fun k : Fin g => G (Equiv.swap 0 i k.succ)) a t := fun v hv => by
    rw [hlow] at hv
    rw [blockContraction, hup, hlow, contraction_ofFn_update_lower P _ j _ _ _ _ hv,
      contraction_ofFn_update_upper P (((perm_ofFn_update F j _).flatMap_right _).nodup_iff.1 hv)]
  have hw' : update w c (w c) = w := update_eq_self _ _
  have h₁ := key (w c) (by rwa [hw', hF])
  rw [hw'] at h₁
  have hlow' := hlow (w c)
  rw [hw', hF] at hlow'
  have hnd' := ((perm_ofFn_update F j _).flatMap_right Prod.snd).nodup_iff.1 (hlow' ▸ hnd)
  rw [h₁, key l ?_]
  · refine congrArg _ (congrArg _ ?_)
    rw [hw] at hnd' ⊢
    cases hr : r c
    · rw [hr] at hnd' hxy
      exact (contraction_digon P _ _ (el j) (mu i) (τ₁.flatMap fun d => direct (r d) (w d))
        (l ++ τ₂.flatMap fun d => direct (r d) (w d)) (σ₁.flatMap w) (l ++ σ₂.flatMap w) a t hnd'
        hxy.1 hxy.2).symm
    · rw [hr] at hnd' hxy
      have h₁ : ∀ z : List X, (τ₁.flatMap fun d => direct (r d) (w d)) ++
          (direct true (x :: y :: l) ++ z) =
          ((τ₁.flatMap fun d => direct (r d) (w d)) ++ l.reverse) ++ y :: x :: z := fun z => by
        simp [direct]
      have h₂ : ∀ z : List X, (τ₁.flatMap fun d => direct (r d) (w d)) ++ (direct true l ++ z) =
          ((τ₁.flatMap fun d => direct (r d) (w d)) ++ l.reverse) ++ z := fun z => by
        simp [direct]
      rw [h₁] at hnd' ⊢
      rw [h₂]
      exact (contraction_digon_anti P _ _ (el j) (mu i)
        ((τ₁.flatMap fun d => direct (r d) (w d)) ++ l.reverse)
        (τ₂.flatMap fun d => direct (r d) (w d)) (σ₁.flatMap w) (l ++ σ₂.flatMap w) a t hnd'
        hxy.1.symm hxy.2.symm).symm
  · rw [hlow]
    refine ((perm_ofFn_update F j _).flatMap_right Prod.snd).nodup_iff.2 (hnd'.sublist ?_)
    rw [List.flatMap_cons, List.flatMap_cons]
    refine List.Sublist.append_right ((List.Sublist.refl _).append (List.Sublist.append_right ?_ _))
      _
    rw [hw]
    cases r c
    · exact (List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)
    · exact ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)).reverse

/-- A block in which neighbours bound digons is replaced by its odd part. -/
theorem blockContraction_update_oddPart [DecidableEq K] (h : IsBlockSystem τ σ w) (c : K)
    (hc : (w c).IsChain (IsDigonPair a t (r c))) :
    blockContraction P el mu τ σ r (update w c (oddPart (w c))) a t =
      blockContraction P el mu τ σ r w a t := by
  induction hl : w c using oddPart.induct generalizing w with
  | case1 => rw [oddPart, ← hl, update_eq_self]
  | case2 x => rw [oddPart, ← hl, update_eq_self]
  | case3 x y l ih =>
    rw [hl] at hc
    obtain ⟨i, hi, hi'⟩ := h.existsUnique_upper c
    obtain ⟨j, hj, hj'⟩ := h.existsUnique_lower c
    have h₁ := blockContraction_update (P := P) (el := el) (mu := mu) hl hi hj hi' hj'
      (h.nodup_upper i) (h.nodup_lower j) hc.rel (h.nodup_flatMap el r)
    have hs : ∀ d, (update w c l d).Sublist (w d) := fun d => by
      by_cases hd : d = c
      · subst hd
        rw [update_self, hl]
        exact (List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)
      · rw [update_of_ne hd]
    have h₂ := ih (w := update w c l) (h.of_sublist hs) (by
      rw [update_self]
      exact hc.tail.tail) (update_self _ _ _)
    rw [oddPart, ← h₁, ← h₂, update_idem]

/-- **Blocks are replaced by their odd parts.** -/
theorem blockContraction_oddPart [Finite K] (h : IsBlockSystem τ σ w)
    (hw : ∀ c, (w c).IsChain (IsDigonPair a t (r c))) :
    blockContraction P el mu τ σ r (fun c => oddPart (w c)) a t =
      blockContraction P el mu τ σ r w a t := by
  classical
  have := Fintype.ofFinite K
  suffices key : ∀ s : Finset K, blockContraction P el mu τ σ r
      (fun c => if c ∈ s then oddPart (w c) else w c) a t =
        blockContraction P el mu τ σ r w a t by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have hs : ∀ d, (if d ∈ s then oddPart (w d) else w d).Sublist (w d) := fun d => by
      split_ifs
      exacts [oddPart_sublist _, .refl _]
    rw [← ih, ← blockContraction_update_oddPart (h.of_sublist hs) c (by simpa [hc] using hw c)]
    congr 1
    funext d
    by_cases hd : d = c
    · subst hd
      simp [hc]
    · simp [hd]

/-- Blocks with one crossing at most: the crossings can be named after their blocks. -/
theorem blockContraction_eq_of_subsingleton [DecidableEq K] {S : K → Prop} [DecidablePred S]
    {e : {c // S c} → X} (he : Injective e)
    (hw : ∀ c, w c = if h : S c then [e ⟨c, h⟩] else []) :
    blockContraction P el mu τ σ r w a t = blockContraction P el mu τ σ r
      (fun c => if h : S c then [⟨c, h⟩] else []) (fun c => a (e c)) fun c => t (e c) := by
  have hd : ∀ c, direct (r c) (w c) =
      (direct (r c) (if h : S c then [(⟨c, h⟩ : {c // S c})] else [])).map e := fun c => by
    rw [hw]
    by_cases h : S c <;> cases r c <;> simp [h, direct]
  have hd' : ∀ c, w c = (if h : S c then [(⟨c, h⟩ : {c // S c})] else []).map e := fun c => by
    rw [hw]
    by_cases h : S c <;> simp [h]
  unfold blockContraction
  rw [← contraction_map P he, List.map_ofFn, List.map_ofFn]
  congr 1
  · refine congrArg List.ofFn (funext fun j => ?_)
    rw [comp_apply, Prod.map_apply, List.map_flatMap]
    exact congrArg (Prod.mk _) (List.flatMap_congr fun c _ => hd c)
  · refine congrArg List.ofFn (funext fun i => ?_)
    rw [comp_apply, Prod.map_apply, List.map_flatMap]
    exact congrArg (Prod.mk _) (List.flatMap_congr fun c _ => hd' c)

/-- **Only the odd parts of the blocks matter.** Two codes made of the same blocks, in which
neighbours in a block bound digons, have one scalar if the same blocks have an odd number of
crossings and the last crossings of these have the same labels. -/
theorem blockContraction_eq [Finite K] {X' : Type*} [DecidableEq X'] {w' : K → List X'}
    {a' t' : X' → ℤ} (h : IsBlockSystem τ σ w) (h' : IsBlockSystem τ σ w')
    (hw : ∀ c, (w c).IsChain (IsDigonPair a t (r c)))
    (hw' : ∀ c, (w' c).IsChain (IsDigonPair a' t' (r c)))
    (heq : ∀ c, (oddPart (w c)).map (fun x => (a x, t x)) =
      (oddPart (w' c)).map fun x => (a' x, t' x)) :
    blockContraction P el mu τ σ r w a t = blockContraction P el mu τ σ r w' a' t' := by
  classical
  have hS : ∀ c, oddPart (w' c) = [] ↔ oddPart (w c) = [] := fun c => by
    have := congrArg List.length (heq c)
    rw [List.length_map, List.length_map] at this
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, this]
  have he : ∀ c : {c // oddPart (w c) ≠ []}, ∃ x, oddPart (w c) = [x] := fun c =>
    (oddPart_eq _).resolve_left c.2
  have he' : ∀ c : {c // oddPart (w c) ≠ []}, ∃ x, oddPart (w' c) = [x] := fun c =>
    (oddPart_eq _).resolve_left fun h => c.2 ((hS _).1 h)
  choose e he using he
  choose e' he' using he'
  have hlab : ∀ c, (a (e c), t (e c)) = (a' (e' c), t' (e' c)) := fun c => by
    have := heq c
    rwa [he, he', List.map_singleton, List.map_singleton, List.singleton_inj] at this
  have inj : Injective e := fun c d hcd => Subtype.ext <| by_contra fun hne =>
    h.disjoint hne ((oddPart_sublist _).subset (he c ▸ List.mem_singleton_self _))
      ((oddPart_sublist _).subset (he d ▸ hcd ▸ List.mem_singleton_self _))
  have inj' : Injective e' := fun c d hcd => Subtype.ext <| by_contra fun hne =>
    h'.disjoint hne ((oddPart_sublist _).subset (he' c ▸ List.mem_singleton_self _))
      ((oddPart_sublist _).subset (he' d ▸ hcd ▸ List.mem_singleton_self _))
  rw [← blockContraction_oddPart h hw, ← blockContraction_oddPart h' hw',
    blockContraction_eq_of_subsingleton inj fun c => ?_,
    blockContraction_eq_of_subsingleton inj' fun c => ?_]
  · congr 1
    · exact funext fun c => congrArg Prod.fst (hlab c)
    · exact funext fun c => congrArg Prod.snd (hlab c)
  · split_ifs with hc
    · exact he' ⟨c, hc⟩
    · exact (hS c).2 (not_not.1 hc)
  · split_ifs with hc
    · exact he ⟨c, hc⟩
    · exact not_not.1 hc

end Blocks

end AdditionalLemmas.Hennings
