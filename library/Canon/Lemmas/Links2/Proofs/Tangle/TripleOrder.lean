/-
Three strands over a disc that cross each other once.
-/
import Canon.Lemmas.Links2.Proofs.Tangle.SmoothArc

/-!
# The order of the crossings of three strands

Over a disc, every two of three strands cross once.  When the strands are replaced by others with
the same ends and the two crossings on one strand change their order, then so do those on the other
two.

## Main definitions and results

* `Published2.Links.TangleBox.CrossPairwise`: three strands, every two of which cross once.
* `Published2.Links.TangleBox.IsTriple.lt_iff_lt`: the change of the orders of the crossings.
-/

open Canon Set

noncomputable section

namespace Published2.Links.TangleBox

/-- Every two of the strands `α` cross exactly once, the strand `i` at its parameter `x i j` with
the strand `j`, and strands with a smaller number pass over those with a larger one. -/
structure CrossPairwise (α : Fin 3 → ℝ → ℝ × ℝ × ℝ) (x : Fin 3 → Fin 3 → ℝ) : Prop where
  mem_Icc : ∀ i j, i ≠ j → x i j ∈ Icc (0 : ℝ) 1
  eq_iff : ∀ i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
    TangleB.proj (α i t) = TangleB.proj (α j u) ↔ t = x i j ∧ u = x j i
  over : ∀ i j, i < j → (α i (x i j)).2.1 < (α j (x j i)).2.1

theorem crossOnceAt_iff {α β : ℝ → ℝ × ℝ × ℝ} (hα : InjOn α (Icc 0 1)) (hβ : InjOn β (Icc 0 1))
    {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    TangleB.CrossOnceAt (α '' Icc 0 1) (β '' Icc 0 1) (α t) (β u) ↔
      (∀ t' ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
        TangleB.proj (α t') = TangleB.proj (β u') ↔ t' = t ∧ u' = u) ∧ (α t).2.1 < (β u).2.1 := by
  constructor
  · rintro ⟨-, -, hf, huniq⟩
    refine ⟨fun t' ht' u' hu' => ⟨fun e => ?_, ?_⟩, hf.2⟩
    · obtain ⟨e₁, e₂⟩ := huniq _ (mem_image_of_mem _ ht') _ (mem_image_of_mem _ hu') e
      exact ⟨hα ht' ht e₁, hβ hu' hu e₂⟩
    · rintro ⟨rfl, rfl⟩
      exact hf.1
  · rintro ⟨huniq, hlt⟩
    refine ⟨mem_image_of_mem _ ht, mem_image_of_mem _ hu, ⟨(huniq t ht u hu).2 ⟨rfl, rfl⟩, hlt⟩, ?_⟩
    rintro _ ⟨t', ht', rfl⟩ _ ⟨u', hu', rfl⟩ e
    obtain ⟨rfl, rfl⟩ := (huniq t' ht' u' hu').1 e
    exact ⟨rfl, rfl⟩

/-- The official conditions on the crossings of three strands, with the parameters of all
crossings. -/
theorem exists_crossOnceAt_iff {α : Fin 3 → ℝ → ℝ × ℝ × ℝ} (hα : ∀ j, InjOn (α j) (Icc 0 1))
    {s u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    (∃ q₁ q₂ q₃ r₃, TangleB.CrossOnceAt (α 0 '' Icc 0 1) (α 1 '' Icc 0 1) (α 0 s) q₁ ∧
      TangleB.CrossOnceAt (α 0 '' Icc 0 1) (α 2 '' Icc 0 1) (α 0 u) q₂ ∧
      TangleB.CrossOnceAt (α 1 '' Icc 0 1) (α 2 '' Icc 0 1) q₃ r₃) ↔
    ∃ x, CrossPairwise α x ∧ x 0 1 = s ∧ x 0 2 = u := by
  constructor
  · rintro ⟨q₁, q₂, q₃, r₃, h₁, h₂, h₃⟩
    obtain ⟨t₁, ht₁, rfl⟩ := h₁.2.1
    obtain ⟨t₂, ht₂, rfl⟩ := h₂.2.1
    obtain ⟨t₃, ht₃, rfl⟩ := h₃.1
    obtain ⟨t₄, ht₄, rfl⟩ := h₃.2.1
    rw [crossOnceAt_iff (hα _) (hα _) (by assumption) (by assumption)] at h₁ h₂ h₃
    refine ⟨![![0, s, u], ![t₁, 0, t₃], ![t₂, t₄, 0]], ⟨fun i j hij => ?_, fun i j hij => ?_,
      fun i j hij => ?_⟩, rfl, rfl⟩
    · fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, hs, hu, ht₁, absurd rfl hij, ht₃, ht₂, ht₄, absurd rfl hij]
    · have hsymm {i j : Fin 3} {t u : ℝ} (h : ∀ t' ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
          TangleB.proj (α i t') = TangleB.proj (α j u') ↔ t' = t ∧ u' = u) (t' : ℝ)
          (ht' : t' ∈ Icc (0 : ℝ) 1) (u' : ℝ) (hu' : u' ∈ Icc (0 : ℝ) 1) :
          TangleB.proj (α j t') = TangleB.proj (α i u') ↔ t' = u ∧ u' = t := by
        rw [eq_comm, h u' hu' t' ht', and_comm]
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, h₁.1, h₂.1, hsymm h₁.1, absurd rfl hij, h₃.1, hsymm h₂.1, hsymm h₃.1,
        absurd rfl hij]
    · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
      exacts [h₁.2, h₂.2, h₃.2]
  · rintro ⟨x, hx, rfl, rfl⟩
    have h {i j : Fin 3} (hij : i < j) := (crossOnceAt_iff (hα i) (hα j) (hx.mem_Icc i j hij.ne)
      (hx.mem_Icc j i hij.ne')).2 ⟨hx.eq_iff i j hij.ne, hx.over i j hij⟩
    exact ⟨_, _, _, _, h (by decide), h (by decide), h (by decide)⟩

/-- Three strands of a tangle in generic position over a disc, every two of which cross once. -/
structure IsTriple {a c : ℕ} (S : TangleB a c) (z : ℝ × ℝ) (r : ℝ) (α : Fin 3 → ℝ → ℝ × ℝ × ℝ)
    (x : Fin 3 → Fin 3 → ℝ) : Prop where
  generic : S.HasGenericProjection
  strand : ∀ j, IsStrandOver (disc z r) (openDisc z r) (α j)
  smooth : ∀ j, ∃ P g, SmoothArc S (α j) P g
  subset : ∀ j, α j '' Icc 0 1 ⊆ S.carrier
  cross : CrossPairwise α x

section Order

variable {a c : ℕ} {S : TangleB a c} {α : Fin 3 → ℝ → ℝ × ℝ × ℝ} {x : Fin 3 → Fin 3 → ℝ}
  {z : ℝ × ℝ} {r : ℝ} {i j l : Fin 3}

theorem CrossPairwise.disjoint (h : CrossPairwise α x) (hij : i ≠ j) :
    Disjoint (α i '' Icc 0 1) (α j '' Icc 0 1) := by
  rw [disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, e⟩
  obtain ⟨rfl, rfl⟩ := (h.eq_iff i j hij t ht u hu).1 (congrArg TangleB.proj e.symm)
  rcases hij.lt_or_gt with hij | hij
  · exact (h.over i j hij).ne (by rw [e])
  · exact (h.over j i hij).ne (by rw [e])

/-- The two crossings on a strand are different, as there are no triple points. -/
theorem IsTriple.ne (h : IsTriple S z r α x) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    x i j ≠ x i l := by
  intro e
  have hm (i j : Fin 3) (hij : i ≠ j) : α i (x i j) ∈ α i '' Icc 0 1 :=
    mem_image_of_mem _ (h.cross.mem_Icc i j hij)
  have hp (i j : Fin 3) (hij : i ≠ j) :
      TangleB.proj (α i (x i j)) = TangleB.proj (α j (x j i)) :=
    (h.cross.eq_iff i j hij _ (h.cross.mem_Icc i j hij) _ (h.cross.mem_Icc j i hij.symm)).2
      ⟨rfl, rfl⟩
  have h₁ := hp i j hij
  have h₂ := hp i l hil
  rw [← e] at h₂
  rcases h.generic.2.2 _ (h.subset i (hm i j hij)) _ (h.subset j (hm j i hij.symm)) _
    (h.subset l (hm l i hil.symm)) h₁ (h₁.symm.trans h₂) with e | e | e
  · exact (h.cross.disjoint hij).le_bot ⟨hm i j hij, e ▸ hm j i hij.symm⟩
  · exact (h.cross.disjoint hjl).le_bot ⟨hm j i hij.symm, e ▸ hm l i hil.symm⟩
  · exact (h.cross.disjoint hil).le_bot ⟨hm i j hij, e ▸ hm l i hil.symm⟩

/-- The orders of the crossings on two of the strands are related by the ends of the strands. -/
theorem IsTriple.exists_parity (h : IsTriple S z r α x) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (h₁ : x i l ∈ Ioo (0 : ℝ) 1) (h₂ : x l i ∈ Ioo (0 : ℝ) 1) (h₃ : x j l ∈ Ioo (0 : ℝ) 1)
    (h₄ : x l j ∈ Ioo (0 : ℝ) 1) :
    ∃ k : ℤ, arcSide z (TangleB.proj (α l 0)) (TangleB.proj (α l 1)) (TangleB.proj (α i 0)) -
        arcSide z (TangleB.proj (α l 0)) (TangleB.proj (α l 1)) (TangleB.proj (α j 1)) = k ∧
      (Even k ↔ (x i l < x i j ↔ x j i < x j l)) := by
  classical
  have hij' := h.cross.mem_Icc i j hij
  have hji' := h.cross.mem_Icc j i hij.symm
  let A : Finset (ℝ × ℝ) := if x i l < x i j then {(x i l, x l i)} else ∅
  let B : Finset (ℝ × ℝ) := if x j i < x j l then {(x j l, x l j)} else ∅
  have hA {p : ℝ × ℝ} : p ∈ A ↔ x i l < x i j ∧ p = (x i l, x l i) := by
    by_cases h : x i l < x i j <;> simp [A, h]
  have hB {p : ℝ × ℝ} : p ∈ B ↔ x j i < x j l ∧ p = (x j l, x l j) := by
    by_cases h : x j i < x j l <;> simp [B, h]
  obtain ⟨k, hk, hk'⟩ := exists_parity_strands h.generic (h.strand i) (h.strand j) (h.strand l)
    (h.smooth i) (h.smooth j) (h.smooth l) (h.cross.disjoint hil) (h.cross.disjoint hjl) hij' hji'
    ((h.cross.eq_iff i j hij _ hij' _ hji').2 ⟨rfl, rfl⟩) (A := A) (B := B)
    (fun p hp => by
      obtain ⟨hlt, rfl⟩ := hA.1 hp
      exact ⟨⟨h₁.1, hlt⟩, h₂⟩)
    (fun p hp => by
      obtain ⟨hlt, rfl⟩ := hB.1 hp
      exact ⟨⟨hlt, h₃.2⟩, h₄⟩)
    (fun t ht u hu => by
      rw [h.cross.eq_iff i l hil t ⟨ht.1, ht.2.trans hij'.2⟩ u hu, hA, Prod.mk_inj]
      refine ⟨fun e => ⟨?_, e⟩, And.right⟩
      exact (e.1 ▸ ht.2).lt_of_ne (h.ne hil hij hjl.symm))
    (fun t ht u hu => by
      rw [h.cross.eq_iff j l hjl t ⟨hji'.1.trans ht.1, ht.2⟩ u hu, hB, Prod.mk_inj]
      refine ⟨fun e => ⟨?_, e⟩, And.right⟩
      exact (e.1 ▸ ht.1).lt_of_ne (h.ne hij.symm hjl hil))
  refine ⟨k, hk, hk'.trans ?_⟩
  by_cases h : x i l < x i j <;> by_cases h' : x j i < x j l <;> simp [A, B, h, h']

/-- If two of the strands cross over the boundary, the order of the crossings on the third strand is
determined by the ends of the strands. -/
theorem IsTriple.exists_parity_end (h : IsTriple S z r α x) (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) (h₁ : x i l ∈ Ioo (0 : ℝ) 1) (h₂ : x l i ∈ Ioo (0 : ℝ) 1)
    (h₃ : x j i ∈ Ioo (0 : ℝ) 1) {e : ℝ} (he : e = 0 ∨ e = 1) (h₄ : x j l = e) :
    ∃ k : ℤ, arcSide z (TangleB.proj (α l 0)) (TangleB.proj (α l 1)) (TangleB.proj (α i 0)) -
        arcSide z (TangleB.proj (α l 0)) (TangleB.proj (α l 1)) (TangleB.proj (α j (1 - e))) = k ∧
      (Even k ↔ ¬x i l < x i j) := by
  classical
  have hij' := h.cross.mem_Icc i j hij
  let A : Finset (ℝ × ℝ) := if x i l < x i j then {(x i l, x l i)} else ∅
  have hA {p : ℝ × ℝ} : p ∈ A ↔ x i l < x i j ∧ p = (x i l, x l i) := by
    by_cases h : x i l < x i j <;> simp [A, h]
  have hmain {β : ℝ → ℝ × ℝ × ℝ} (hβ : IsStrandOver (disc z r) (openDisc z r) β)
      (sβ : ∃ P g, SmoothArc S β P g) (hβ' : β '' Icc 0 1 = α j '' Icc 0 1) {y : ℝ}
      (hy : y ∈ Icc (0 : ℝ) 1) (hxy : TangleB.proj (α i (x i j)) = TangleB.proj (β y))
      (hno : ∀ t ∈ Icc y 1, ∀ u ∈ Icc (0 : ℝ) 1, TangleB.proj (β t) ≠ TangleB.proj (α l u)) :
      ∃ k : ℤ, arcSide z (TangleB.proj (α l 0)) (TangleB.proj (α l 1)) (TangleB.proj (α i 0)) -
          arcSide z (TangleB.proj (α l 0)) (TangleB.proj (α l 1)) (TangleB.proj (β 1)) = k ∧
        (Even k ↔ ¬x i l < x i j) := by
    obtain ⟨k, hk, hk'⟩ := exists_parity_strands h.generic (h.strand i) hβ (h.strand l)
      (h.smooth i) sβ (h.smooth l) (h.cross.disjoint hil) (hβ' ▸ h.cross.disjoint hjl) hij' hy hxy
      (A := A) (B := ∅)
      (fun p hp => by
        obtain ⟨hlt, rfl⟩ := hA.1 hp
        exact ⟨⟨h₁.1, hlt⟩, h₂⟩)
      (by simp)
      (fun t ht u hu => by
        rw [h.cross.eq_iff i l hil t ⟨ht.1, ht.2.trans hij'.2⟩ u hu, hA, Prod.mk_inj]
        refine ⟨fun e => ⟨?_, e⟩, And.right⟩
        exact (e.1 ▸ ht.2).lt_of_ne (h.ne hil hij hjl.symm))
      (fun t ht u hu => by simpa using hno t ht u hu)
    refine ⟨k, hk, hk'.trans ?_⟩
    by_cases h : x i l < x i j <;> simp [A, h]
  have hxy := (h.cross.eq_iff i j hij _ hij' _ (Ioo_subset_Icc_self h₃)).2 ⟨rfl, rfl⟩
  rcases he with rfl | rfl
  · rw [sub_zero]
    refine hmain (h.strand j) (h.smooth j) rfl (Ioo_subset_Icc_self h₃) hxy fun t ht u hu e => ?_
    have := ((h.cross.eq_iff j l hjl t ⟨h₃.1.le.trans ht.1, ht.2⟩ u hu).1 e).1
    linarith [h₃.1, ht.1]
  · obtain ⟨P, g, sj⟩ := h.smooth j
    exact hmain (β := fun t => α j (1 - t)) (h.strand j).reverse ⟨_, _, sj.reverse⟩
      (image_reverse _) (y := 1 - x j i) ⟨by linarith [h₃.2], by linarith [h₃.1]⟩
      (by rw [hxy, sub_sub_cancel]) fun t ht u hu e => by
        have := ((h.cross.eq_iff j l hjl (1 - t) ⟨by linarith [ht.2], by linarith [ht.1, h₃.2]⟩ u
          hu).1 e).1
        linarith [h₃.2, ht.1]

variable {a' c' : ℕ} {S' : TangleB a' c'} {α' : Fin 3 → ℝ → ℝ × ℝ × ℝ} {x' : Fin 3 → Fin 3 → ℝ}

/-- A crossing over the boundary of the disc is the same for strands with the same ends. -/
theorem IsTriple.eq_of_end (h : IsTriple S z r α x) (h' : IsTriple S' z r α' x')
    (hends : ∀ j, α j 0 = α' j 0 ∧ α j 1 = α' j 1) (hij : i ≠ j) {e : ℝ} (he : e = 0 ∨ e = 1)
    (hx : x i j = e) : x' i j = e ∧ x j i ∉ Ioo (0 : ℝ) 1 := by
  have hI {e : ℝ} (he : e = 0 ∨ e = 1) : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  have hxy := (h.cross.eq_iff i j hij _ (h.cross.mem_Icc i j hij) _
    (h.cross.mem_Icc j i hij.symm)).2 ⟨rfl, rfl⟩
  have hno : x j i ∉ Ioo (0 : ℝ) 1 := fun hji => by
    have := (h.strand j).2.2.1 _ hji
    rw [← hxy, hx] at this
    rcases he with rfl | rfl
    exacts [(h.strand i).2.2.2.1.2 this, (h.strand i).2.2.2.2.2 this]
  refine ⟨?_, hno⟩
  obtain ⟨e', he', hx'⟩ : ∃ e', (e' = 0 ∨ e' = 1) ∧ x j i = e' := by
    have := h.cross.mem_Icc j i hij.symm
    refine ⟨_, ?_, rfl⟩
    by_contra hcon
    push Not at hcon
    exact hno ⟨this.1.lt_of_ne hcon.1.symm, this.2.lt_of_ne hcon.2⟩
  have hE (j : Fin 3) {e : ℝ} (he : e = 0 ∨ e = 1) : α j e = α' j e := by
    rcases he with rfl | rfl
    exacts [(hends j).1, (hends j).2]
  rw [hx, hx', hE i he, hE j he'] at hxy
  exact ((h'.cross.eq_iff i j hij _ (hI he) _ (hI he')).1 hxy).1.symm

theorem CrossPairwise.mem_Ioo_or (h : CrossPairwise α x) (hij : i ≠ j) :
    x i j ∈ Ioo (0 : ℝ) 1 ∨ ∃ e, (e = 0 ∨ e = 1) ∧ x i j = e := by
  have := h.mem_Icc i j hij
  rcases this.1.eq_or_lt with h₀ | h₀
  · exact Or.inr ⟨0, Or.inl rfl, h₀.symm⟩
  · rcases this.2.eq_or_lt with h₁ | h₁
    exacts [Or.inr ⟨1, Or.inr rfl, h₁⟩, Or.inl ⟨h₀, h₁⟩]

/-- The condition that the two crossings on a strand change their order does not depend on which of
them is named first. -/
theorem IsTriple.lt_iff_lt_swap (h : IsTriple S z r α x) (h' : IsTriple S' z r α' x') (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) (ho : x i j < x i l ↔ x' i l < x' i j) :
    x i l < x i j ↔ x' i j < x' i l := by
  rw [← not_iff_not, not_lt, not_lt, (h.ne hij hil hjl).le_iff_lt,
    (h'.ne hil hij hjl.symm).le_iff_lt, ho]

/-- If the strands have the same ends and the two crossings on the first strand change their order,
these crossings do not lie over the boundary of the disc. -/
theorem IsTriple.mem_Ioo_zero (h : IsTriple S z r α x) (h' : IsTriple S' z r α' x')
    (hends : ∀ j, α j 0 = α' j 0 ∧ α j 1 = α' j 1) (ho : x 0 1 < x 0 2 ↔ x' 0 2 < x' 0 1) :
    x 0 1 ∈ Ioo (0 : ℝ) 1 ∧ x 0 2 ∈ Ioo (0 : ℝ) 1 := by
  have hne : x 0 1 ≠ x 0 2 := h.ne (by decide) (by decide) (by decide)
  have hne' : x' 0 1 ≠ x' 0 2 := h'.ne (by decide) (by decide) (by decide)
  have m₁ := h.cross.mem_Icc 0 1 (by decide)
  have m₂ := h.cross.mem_Icc 0 2 (by decide)
  have m₁' := h'.cross.mem_Icc 0 1 (by decide)
  have m₂' := h'.cross.mem_Icc 0 2 (by decide)
  constructor
  · refine (h.cross.mem_Ioo_or (by decide)).resolve_right ?_
    rintro ⟨e, he, hx⟩
    have hx' := (h.eq_of_end h' hends (by decide) he hx).1
    rw [hx, hx'] at ho
    rcases he with rfl | rfl
    · exact hne (hx.trans (m₂.1.antisymm (not_lt.1 fun h => m₂'.1.not_gt (ho.1 h))))
    · exact hne' (hx'.trans (m₂'.2.antisymm (not_lt.1 fun h => m₂.2.not_gt (ho.2 h))).symm)
  · refine (h.cross.mem_Ioo_or (by decide)).resolve_right ?_
    rintro ⟨e, he, hx⟩
    have hx' := (h.eq_of_end h' hends (by decide) he hx).1
    rw [hx, hx'] at ho
    rcases he with rfl | rfl
    · exact hne' ((m₁'.1.antisymm (not_lt.1 fun h => m₁.1.not_gt (ho.2 h))).symm.trans hx'.symm)
    · exact hne ((m₁.2.antisymm (not_lt.1 fun h => m₁'.2.not_gt (ho.1 h))).trans hx.symm)

/-- If the strands have the same ends and the two crossings on the first strand change their order,
no crossing lies over the boundary of the disc. -/
theorem IsTriple.mem_Ioo (h : IsTriple S z r α x) (h' : IsTriple S' z r α' x')
    (hends : ∀ j, α j 0 = α' j 0 ∧ α j 1 = α' j 1) (ho : x 0 1 < x 0 2 ↔ x' 0 2 < x' 0 1)
    (hij : i ≠ j) : x i j ∈ Ioo (0 : ℝ) 1 := by
  have hends' (j : Fin 3) : α' j 0 = α j 0 ∧ α' j 1 = α j 1 := ⟨(hends j).1.symm, (hends j).2.symm⟩
  have ho' := (h.lt_iff_lt_swap h' (by decide) (by decide) (by decide) ho).symm
  obtain ⟨h₁, h₂⟩ := h.mem_Ioo_zero h' hends ho
  obtain ⟨h₁', h₂'⟩ := h'.mem_Ioo_zero h hends' ho'
  have hswap {i j : Fin 3} (hij : i ≠ j) (hx : x i j ∈ Ioo (0 : ℝ) 1) : x j i ∈ Ioo (0 : ℝ) 1 :=
    (h.cross.mem_Ioo_or hij.symm).resolve_right fun ⟨_, he, hx'⟩ =>
      (h.eq_of_end h' hends hij.symm he hx').2 hx
  have hswap' {i j : Fin 3} (hij : i ≠ j) (hx : x' i j ∈ Ioo (0 : ℝ) 1) : x' j i ∈ Ioo (0 : ℝ) 1 :=
    (h'.cross.mem_Ioo_or hij.symm).resolve_right fun ⟨_, he, hx'⟩ =>
      (h'.eq_of_end h hends' hij.symm he hx').2 hx
  have h₃ : x 1 2 ∈ Ioo (0 : ℝ) 1 := by
    refine (h.cross.mem_Ioo_or (by decide)).resolve_right ?_
    rintro ⟨e, he, hx⟩
    have hx' := (h.eq_of_end h' hends (by decide) he hx).1
    obtain ⟨k, hk, hk'⟩ := h.exists_parity_end (i := 0) (j := 1) (l := 2) (by decide) (by decide)
      (by decide) h₂ (hswap (by decide) h₂) (hswap (by decide) h₁) he hx
    obtain ⟨k', hk₂, hk₂'⟩ := h'.exists_parity_end (i := 0) (j := 1) (l := 2) (by decide)
      (by decide) (by decide) h₂' (hswap' (by decide) h₂') (hswap' (by decide) h₁') he hx'
    have he' : α 1 (1 - e) = α' 1 (1 - e) := by
      rcases he with rfl | rfl
      · rw [sub_zero, (hends 1).2]
      · rw [sub_self, (hends 1).1]
    rw [(hends 2).1, (hends 2).2, (hends 0).1, he', hk₂] at hk
    obtain rfl : k' = k := by exact_mod_cast hk
    rw [hk', not_iff_not, ← ho'] at hk₂'
    have hne : x' 0 1 ≠ x' 0 2 := h'.ne (by decide) (by decide) (by decide)
    rcases hne.lt_or_gt with o | o
    exacts [o.asymm (hk₂'.1 o), o.asymm (hk₂'.2 o)]
  fin_cases i <;> fin_cases j
  exacts [absurd rfl hij, h₁, h₂, hswap (by decide) h₁, absurd rfl hij, h₃, hswap (by decide) h₂,
    hswap (by decide) h₃, absurd rfl hij]

/-- If the strands have the same ends, and the two crossings on the first strand change their order,
so do those on the other two. -/
theorem IsTriple.lt_iff_lt (h : IsTriple S z r α x) (h' : IsTriple S' z r α' x')
    (hends : ∀ j, α j 0 = α' j 0 ∧ α j 1 = α' j 1) (ho : x 0 1 < x 0 2 ↔ x' 0 2 < x' 0 1)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : x i j < x i l ↔ x' i l < x' i j := by
  have hends' (j : Fin 3) : α' j 0 = α j 0 ∧ α' j 1 = α j 1 := ⟨(hends j).1.symm, (hends j).2.symm⟩
  have ho' := (h.lt_iff_lt_swap h' (by decide) (by decide) (by decide) ho).symm
  have hI {i j : Fin 3} (hij : i ≠ j) := h.mem_Ioo h' hends ho hij
  have hI' {i j : Fin 3} (hij : i ≠ j) := h'.mem_Ioo h hends' ho' hij
  have hpar {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
      (x i l < x i j ↔ x j i < x j l) ↔ (x' i l < x' i j ↔ x' j i < x' j l) := by
    obtain ⟨k, hk, hk'⟩ := h.exists_parity hij hil hjl (hI hil) (hI hil.symm) (hI hjl) (hI hjl.symm)
    obtain ⟨k', hk₂, hk₂'⟩ :=
      h'.exists_parity hij hil hjl (hI' hil) (hI' hil.symm) (hI' hjl) (hI' hjl.symm)
    rw [(hends l).1, (hends l).2, (hends i).1, (hends j).2, hk₂] at hk
    obtain rfl : k' = k := by exact_mod_cast hk
    rw [← hk', hk₂']
  have hflip {j l : Fin 3} (hj : 0 ≠ j) (hl : 0 ≠ l) (hjl : j ≠ l)
      (ho : x 0 l < x 0 j ↔ x' 0 j < x' 0 l) : x j 0 < x j l ↔ x' j l < x' j 0 := by
    have h₁ := hpar hj hl hjl
    have h₂ : x' 0 l < x' 0 j ↔ ¬x' 0 j < x' 0 l := by
      rw [not_lt, (h'.ne hl hj hjl.symm).le_iff_lt]
    have h₃ : x' j l < x' j 0 ↔ ¬x' j 0 < x' j l := by
      rw [not_lt, (h'.ne hjl hj.symm hl.symm).le_iff_lt]
    rw [ho, h₂] at h₁
    rw [h₃]
    by_cases o : x' 0 j < x' 0 l
    · simpa [o] using h₁
    · exact (not_iff_comm.1 (by simpa [o] using h₁)).symm
  have h₁ := hflip (j := 1) (l := 2) (by decide) (by decide) (by decide) ho'.symm
  have h₂ := hflip (j := 2) (l := 1) (by decide) (by decide) (by decide) ho
  fin_cases i <;> fin_cases j <;> fin_cases l <;> first
    | exact absurd rfl hij | exact absurd rfl hil | exact absurd rfl hjl | skip
  exacts [ho, ho'.symm, h₁, h.lt_iff_lt_swap h' (by decide) (by decide) (by decide) h₁, h₂,
    h.lt_iff_lt_swap h' (by decide) (by decide) (by decide) h₂]

end Order

end Published2.Links.TangleBox
