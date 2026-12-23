/-
Local changes of families of arrows, read on based Gauss diagrams.
-/
import Canon.GaussDiagram.Formula.LongVirtualKnot
import Canon.Lemmas.GaussDiagram.Long.Code

/-!
# Reidemeister moves of based Gauss diagrams, from families of arrows

A change of a family of arrows on the line which deletes an arrow with neighbouring ends, deletes
two arrows of opposite signs with neighbouring tails and neighbouring heads, or exchanges the
neighbouring ends on three arcs in the orders of a triangle gives one of the moves
`BasedGaussDiagram.IsReidemeisterMove` between the based Gauss diagrams of the two families.  The
line is not closed up, so the first and the last point are no neighbours.

## Main results

* `BasedGaussDiagram.eq_restrict_of_isCodeOf`: deleting arrows of a family is `restrict`.
* `BasedGaussDiagram.isOmega1_of_family`, `BasedGaussDiagram.isOmega2_of_family`,
  `BasedGaussDiagram.isOmega3_of_family`.
-/

namespace BasedGaussDiagram

variable {κ κ' : Type*} {D D' : BasedGaussDiagram} {w : κ × Bool → ℝ} {ε : κ → ℤˣ}
  {w' : κ' × Bool → ℝ} {ε' : κ' → ℤˣ} {f : Fin (2 * D.arrows) ≃ κ × Bool}

/-- In the numbering of the ends by position, smaller numbers are exactly smaller positions. -/
theorem apply_lt_iff_symm_lt (hf : StrictMono (w ∘ f)) (x y : κ × Bool) :
    w x < w y ↔ f.symm x < f.symm y := by
  rw [← hf.lt_iff_lt]
  simp

/-- Two ends with no end in between are consecutive points of the diagram. -/
theorem symm_succ_eq_of_forall_not_between (hf : StrictMono (w ∘ f)) {x y : κ × Bool}
    (hxy : w x < w y) (hno : ∀ z, w x < w z → w z < w y → False) :
    (f.symm x : ℕ) + 1 = f.symm y := by
  have h1 : (f.symm x : ℕ) < f.symm y := (apply_lt_iff_symm_lt hf x y).1 hxy
  by_contra hne
  have h2 : (f.symm x : ℕ) + 1 < f.symm y := by omega
  let i : Fin (2 * D.arrows) := ⟨(f.symm x : ℕ) + 1, h2.trans (f.symm y).2⟩
  refine hno (f i) ((apply_lt_iff_symm_lt hf x (f i)).2 ?_)
    ((apply_lt_iff_symm_lt hf (f i) y).2 ?_)
  · rw [Equiv.symm_apply_apply]
    exact Fin.lt_def.2 (by simp [i])
  · rw [Equiv.symm_apply_apply]
    exact Fin.lt_def.2 (by simpa [i] using h2)

/-- Two ends with no end in between, in either order, are neighbouring points. -/
theorem neighbours_of_forall_not_between (hf : StrictMono (w ∘ f)) {x y : κ × Bool}
    (hne : x ≠ y) (hno : ∀ z, min (w x) (w y) < w z → w z < max (w x) (w y) → False) :
    D.Neighbours (f.symm x) (f.symm y) := by
  have hw : w x ≠ w y := fun h => hne (by
    have := hf.injective (a₁ := f.symm x) (a₂ := f.symm y) (by simpa using h)
    simpa using congrArg f this)
  rcases lt_or_gt_of_ne hw with h | h
  · rw [min_eq_left h.le, max_eq_right h.le] at hno
    exact Or.inl (symm_succ_eq_of_forall_not_between hf h hno)
  · rw [min_eq_right h.le, max_eq_left h.le] at hno
    exact Or.inr (symm_succ_eq_of_forall_not_between hf h hno)

/-- Two ends with no end in between differ in their numbers by the unit given by their order. -/
theorem sub_eq_of_forall_not_between (hf : StrictMono (w ∘ f)) {x y : κ × Bool} (hne : x ≠ y)
    (hno : ∀ z, min (w x) (w y) < w z → w z < max (w x) (w y) → False) {o : ℤˣ}
    (ho : o = 1 ↔ w x < w y) : ((f.symm y : ℕ) : ℤ) - (f.symm x : ℕ) = (o : ℤ) := by
  have hw : w x ≠ w y := fun h => hne (by
    have := hf.injective (a₁ := f.symm x) (a₂ := f.symm y) (by simpa using h)
    simpa using congrArg f this)
  rcases lt_or_gt_of_ne hw with h | h
  · rw [min_eq_left h.le, max_eq_right h.le] at hno
    have h1 := symm_succ_eq_of_forall_not_between hf h hno
    rw [ho.2 h, Units.val_one]
    omega
  · rw [min_eq_right h.le, max_eq_left h.le] at hno
    have h1 := symm_succ_eq_of_forall_not_between hf h hno
    rw [(Int.units_eq_one_or o).resolve_left fun e => lt_asymm h (ho.1 e), Units.val_neg,
      Units.val_one]
    omega

/-- **Deleting arrows of a family gives a subdiagram.**  If `f` numbers the ends of the family of
`D`, and `E` is the diagram of the arrows that an injection `ι` selects, then `E` is the
subdiagram of the heads of the selected arrows. -/
theorem eq_restrict_of_isCodeOf [Finite κ'] (hf : StrictMono (w ∘ f))
    (hD : ∀ i, (f i).2 = D.isHead i ∧ f (D.partner i) = ((f i).1, !(f i).2) ∧
      ε (f i).1 = D.sign i)
    {ι : κ' → κ} (hι : Function.Injective ι) {E : BasedGaussDiagram}
    (hE : E.IsCodeOf (fun x : κ' × Bool => w (ι x.1, x.2)) fun k => ε (ι k))
    {S : Finset (Fin (2 * D.arrows))}
    (hS : ∀ i, i ∈ S ↔ D.isHead i = true ∧ ∃ k, ι k = (f i).1) : E = D.restrict S := by
  classical
  refine hE.unique ?_
  have hend : ∀ i, i ∈ D.ends S ↔ ∃ k, ι k = (f i).1 := by
    intro i
    rw [D.mem_ends, hS]
    have h1 : (f (D.headOf i)).1 = (f i).1 := by
      unfold headOf
      split_ifs
      · rfl
      · rw [(hD i).2.1]
    have h2 : D.isHead (D.headOf i) = true := by
      unfold headOf
      split_ifs with h
      · exact h
      · rw [D.isHead_partner]
        simpa using h
    rw [h1]
    exact and_iff_right h2
  let o := (D.ends S).orderIsoOfFin (D.card_ends S)
  choose k hk using fun j => (hend (o j)).1 (o j).2
  let g : Fin (2 * (D.restrict S).arrows) → κ' × Bool := fun j => (k j, (f (o j)).2)
  have hg : ∀ j, (ι (g j).1, (g j).2) = f (o j) := fun j => Prod.ext (hk j) rfl
  have hbij : Function.Bijective g := by
    refine ⟨fun i j hij => o.injective (Subtype.ext (f.injective ?_)), ?_⟩
    · rw [← hg i, ← hg j, hij]
    · rintro ⟨k', b⟩
      refine ⟨o.symm ⟨f.symm (ι k', b), (hend _).2 ⟨k', by simp⟩⟩, ?_⟩
      refine Prod.ext (hι ?_) ?_
      · show ι (k _) = ι k'
        rw [hk]
        simp
      · simp [g]
  refine ⟨Equiv.ofBijective g hbij, fun i j hij => ?_, fun j => ⟨?_, ?_, ?_⟩⟩
  · show w (ι (g i).1, (g i).2) < w (ι (g j).1, (g j).2)
    rw [hg, hg]
    exact hf (o.strictMono hij)
  · show (f (o j)).2 = (D.restrict S).isHead j
    exact (hD _).1
  · show g ((D.restrict S).partner j) = ((g j).1, !(g j).2)
    have h1 : (o ((D.restrict S).partner j) : Fin (2 * D.arrows)) = D.partner (o j) := by
      show ((o (o.symm ⟨D.partner (o j), _⟩)) : Fin (2 * D.arrows)) = _
      rw [OrderIso.apply_symm_apply]
    have h2 := hg ((D.restrict S).partner j)
    rw [h1, (hD _).2.1, ← hg j] at h2
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    exact Prod.ext (hι h3) h4
  · show ε (ι (k j)) = D.sign (o j)
    exact (congrArg ε (hk j)).trans (hD _).2.2

/-- **The first move of families.**  If the arrow `k₀` of the family of `D'` has no end between
its two ends, then deleting it is a first move. -/
theorem isOmega1_of_family [Finite κ] (h' : D'.IsCodeOf w' ε') {k₀ : κ'} {ι : κ → κ'}
    (hι : Function.Injective ι) (hrange : ∀ x, (∃ y, ι y = x) ↔ x ≠ k₀)
    (hno : ∀ z, min (w' (k₀, false)) (w' (k₀, true)) < w' z →
      w' z < max (w' (k₀, false)) (w' (k₀, true)) → False)
    (h : D.IsCodeOf (fun x : κ × Bool => w' (ι x.1, x.2)) fun k => ε' (ι k)) :
    IsOmega1 D D' := by
  classical
  obtain ⟨f', hf', hD'⟩ := h'
  have hp : D'.partner (f'.symm (k₀, true)) = f'.symm (k₀, false) := by
    rw [eq_comm, Equiv.symm_apply_eq, (hD' _).2.1]
    simp
  refine ⟨f'.symm (k₀, true), ?_, ?_, ?_⟩
  · rw [← (hD' _).1]
    simp
  · rw [hp]
    exact (neighbours_of_forall_not_between hf' (x := (k₀, false)) (y := (k₀, true))
      (by simp) hno).symm
  · refine eq_restrict_of_isCodeOf hf' hD' hι h fun i => ?_
    simp only [Finset.mem_sdiff, Finset.mem_singleton, heads, Finset.mem_filter, hrange, ne_eq,
      Equiv.eq_symm_apply]
    constructor
    · rintro ⟨⟨-, h2⟩, h1⟩
      exact ⟨h2, fun h3 => h1 (Prod.ext h3 ((hD' i).1.trans h2))⟩
    · rintro ⟨h2, h1⟩
      exact ⟨⟨Finset.mem_univ _, h2⟩, fun h3 => h1 (by rw [h3])⟩

/-- **The second move of families.**  If the two arrows `k₁`, `k₂` of opposite signs of the
family of `D'` have no end between their tails and none between their heads, then deleting them
is a second move. -/
theorem isOmega2_of_family [Finite κ] (h' : D'.IsCodeOf w' ε') {k₁ k₂ : κ'} {ι : κ → κ'}
    (hι : Function.Injective ι) (hne : k₁ ≠ k₂)
    (hrange : ∀ x, (∃ y, ι y = x) ↔ x ≠ k₁ ∧ x ≠ k₂) (hsign : ε' k₁ * ε' k₂ = -1)
    (hnot : ∀ b z, min (w' (k₁, b)) (w' (k₂, b)) < w' z →
      w' z < max (w' (k₁, b)) (w' (k₂, b)) → False)
    (h : D.IsCodeOf (fun x : κ × Bool => w' (ι x.1, x.2)) fun k => ε' (ι k)) :
    IsOmega2 D D' := by
  classical
  obtain ⟨f', hf', hD'⟩ := h'
  have hp : ∀ k, D'.partner (f'.symm (k, true)) = f'.symm (k, false) := fun k => by
    rw [eq_comm, Equiv.symm_apply_eq, (hD' _).2.1]
    simp
  have hh : ∀ k, D'.isHead (f'.symm (k, true)) = true := fun k => by
    rw [← (hD' _).1]
    simp
  refine ⟨_, _, hh k₁, hh k₂, ?_, ?_, ?_, ?_⟩
  · rw [← (hD' _).2.2, ← (hD' _).2.2]
    simpa using hsign
  · exact neighbours_of_forall_not_between hf' (by simp [hne]) (hnot true)
  · rw [hp, hp]
    exact neighbours_of_forall_not_between hf' (by simp [hne]) (hnot false)
  · refine eq_restrict_of_isCodeOf hf' hD' hι h fun i => ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or, heads,
      Finset.mem_filter, hrange, ne_eq, Equiv.eq_symm_apply]
    constructor
    · rintro ⟨⟨-, hh⟩, h1, h2⟩
      exact ⟨hh, fun h3 => h1 (Prod.ext h3 ((hD' i).1.trans hh)),
        fun h3 => h2 (Prod.ext h3 ((hD' i).1.trans hh))⟩
    · rintro ⟨hh, h1, h2⟩
      exact ⟨⟨Finset.mem_univ _, hh⟩, fun h3 => h1 (by rw [h3]), fun h3 => h2 (by rw [h3])⟩

/-- **The third move of families.**  Let the arrows `a`, `b`, `c` of the family of `D` have
neighbouring ends on three arcs, in the orders of a triangle in the plane, and let the ends of a
second family with the same signs be in the order of the first after the exchange on the three
arcs.  Then the two diagrams differ by a third move. -/
theorem isOmega3_of_family {w₂ : κ × Bool → ℝ} [DecidableEq κ] (h : D.IsCodeOf w ε)
    (h₂ : D'.IsCodeOf w₂ ε) {a b c : κ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {o : ℤˣ}
    (hT : o * ε a * ε c = 1 ↔ w (a, false) < w (b, false))
    (hM : o * ε a * ε b = 1 ↔ w (a, true) < w (c, false))
    (hB : o = 1 ↔ w (b, true) < w (c, true))
    (hnoT : ∀ z, min (w (a, false)) (w (b, false)) < w z →
      w z < max (w (a, false)) (w (b, false)) → False)
    (hnoM : ∀ z, min (w (a, true)) (w (c, false)) < w z →
      w z < max (w (a, true)) (w (c, false)) → False)
    (hnoB : ∀ z, min (w (b, true)) (w (c, true)) < w z →
      w z < max (w (b, true)) (w (c, true)) → False)
    {τ : Equiv.Perm (κ × Bool)}
    (hτ : τ = Equiv.swap (a, false) (b, false) * Equiv.swap (a, true) (c, false) *
      Equiv.swap (b, true) (c, true))
    (hord : ∀ x y, w x < w y → w₂ (τ x) < w₂ (τ y)) : IsOmega3 D D' := by
  have hinj := h₂.injective
  obtain ⟨f, hf, hD⟩ := h
  obtain ⟨f', hf', hD'⟩ := h₂
  have hm : 2 * D.arrows = 2 * D'.arrows := Fin.equiv_iff_eq.1 ⟨f.trans f'.symm⟩
  -- the end at the point `i` of `D'` is the exchanged end at the point `i` of `D`
  have hf'τ : ∀ i, f' (Fin.cast hm i) = τ (f i) := by
    have h1 : StrictMono (w₂ ∘ f' ∘ Fin.cast hm) := hf'.comp fun i j hij => hij
    have h2 : StrictMono (w₂ ∘ τ ∘ f) := fun i j hij => hord _ _ (hf hij)
    have hr : Set.range (w₂ ∘ f' ∘ Fin.cast hm) = Set.range (w₂ ∘ τ ∘ f) := by
      have e1 : Function.Surjective (f' ∘ Fin.cast hm) :=
        f'.surjective.comp (finCongr hm).surjective
      have e2 : Function.Surjective (τ ∘ f) := τ.surjective.comp f.surjective
      rw [Set.range_comp, Set.range_comp _ (τ ∘ f), e1.range_eq, e2.range_eq]
    exact fun i => hinj (congrFun ((h1.range_inj h2).1 hr) i)
  have hp : ∀ k, D.partner (f.symm (k, true)) = f.symm (k, false) := fun k => by
    rw [eq_comm, Equiv.symm_apply_eq, (hD _).2.1]
    simp
  have hs : ∀ k, D.sign (f.symm (k, true)) = ε k := fun k => by
    rw [← (hD _).2.2]
    simp
  have hh : ∀ k, D.isHead (f.symm (k, true)) = true := fun k => by
    rw [← (hD _).1]
    simp
  refine ⟨f.symm (a, true), f.symm (b, true), f.symm (c, true), o, by simp [hab], by simp [hac],
    by simp [hbc], hh a, hh b, hh c, ?_, ?_, ?_, ?_⟩
  · rw [hp, hp, hs, hs]
    exact sub_eq_of_forall_not_between hf (by simp [hab]) hnoT hT
  · rw [hp, hs, hs]
    exact sub_eq_of_forall_not_between hf (by simp) hnoM hM
  · exact sub_eq_of_forall_not_between hf (by simp [hbc]) hnoB hB
  · rw [hp, hp, hp]
    generalize hπ : Equiv.swap (f.symm (a, false)) (f.symm (b, false)) *
      Equiv.swap (f.symm (a, true)) (f.symm (c, false)) *
      Equiv.swap (f.symm (b, true)) (f.symm (c, true)) = π
    have hπi : ∀ j, f (π j) = τ (f j) := fun j => by
      rw [← hπ, hτ]
      simp only [Equiv.Perm.mul_apply]
      rw [f.injective.map_swap, f.injective.map_swap, f.injective.map_swap]
      simp
    -- the point `j` of `D'` is the point `π j` of `D`
    have key : ∀ j, f' (Fin.cast hm j) = f (π j) := fun j => by rw [hf'τ, hπi]
    obtain ⟨m', p', h', s', _, _, _⟩ := D'
    dsimp only at hm f' hD' key
    obtain rfl : m' = D.arrows := by omega
    simp only [Fin.cast_refl, id] at key
    unfold permute
    congr 1
    · funext j
      refine f'.injective ?_
      rw [(hD' j).2.1, key, key, Equiv.apply_symm_apply, (hD _).2.1]
    · funext j
      rw [← (hD' j).1, key, (hD _).1]
    · funext j
      rw [← (hD' j).2.2, key, (hD _).2.2]

end BasedGaussDiagram
