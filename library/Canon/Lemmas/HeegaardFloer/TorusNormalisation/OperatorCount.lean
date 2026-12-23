/-
The homology of a complex modulo one more operator that acts as zero.
-/
import Canon.Lemmas.FloerAnalysis.LINK.LevelCube
import Mathlib.GroupTheory.Index

/-!
# One more operator that acts as zero

Let a levelled complex with commuting operators be divided by subgroups `R`, and let the operator
`op ω` be regular modulo `R` and act as zero on the homology modulo `R`.  Then the homology modulo
`R` and the image of `op ω` is an extension of the homology modulo `R` at one index by that at
another, so its order is the product of the two orders.

## Main results

* `FloerAnalysis.Link.card_quotientHomology_sup_map`: the orders.
-/

namespace FloerAnalysis.Link

variable {I Ω X : Type*} [AddCommGroup I] [AddCommGroup X] {δ : I} {v : Ω → I}
  {L R : I → AddSubgroup X} {d : X →+ X} {op : Ω → X →+ X}

/-- The image of an operator of a list lies in the subgroup spanned by the images. -/
theorem op_mem_modPart {ω : Ω} {i : I} {c : X} (hc : c ∈ L (i + v ω)) :
    ∀ {l : List Ω}, ω ∈ l → op ω c ∈ modPart v L op l i
  | ω' :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact AddSubgroup.mem_sup_right ⟨c, hc, rfl⟩
    · exact AddSubgroup.mem_sup_left (op_mem_modPart hc h)

/-- The images of the operators lie in the levels. -/
theorem IsOperatorComplex.modPart_le (h : IsOperatorComplex δ v L d op) :
    ∀ (l : List Ω) (i : I), modPart v L op l i ≤ L i
  | [], _ => bot_le
  | ω :: l, i => sup_le (h.modPart_le l i) fun _ ⟨b, hb, hbc⟩ => hbc ▸ h.op_mem ω i b hb

/-- The order of the homology at an index is a relative index of subgroups. -/
theorem card_quotientHomology (i : I) :
    Nat.card (quotientHomology δ L R d i) =
      (R i ⊔ (L (i + δ)).map d).relIndex (L i ⊓ (R (i - δ)).comap d) :=
  rfl

/-- **One more operator that acts as zero.**  If `op ω` is regular modulo `R` and acts as zero on
the homology modulo `R`, the homology modulo `R` and its image has at the index `i` the order of
an extension. -/
theorem card_quotientHomology_sup_map (hX : IsOperatorComplex δ v L d op) (hRL : ∀ i, R i ≤ L i)
    (hRd : ∀ i c, c ∈ R (i + δ) → d c ∈ R i) (ω : Ω)
    (hRop : ∀ i c, c ∈ R (i + v ω) → op ω c ∈ R i)
    (hreg : ∀ i c, c ∈ L (i + v ω) → op ω c ∈ R i → c ∈ R (i + v ω)) {i : I}
    (hzero : ∀ i', i' = i ∨ i' = i - δ → ∀ c ∈ L (i' + v ω), d c ∈ R (i' + v ω - δ) →
      op ω c ∈ R i' ⊔ (L (i' + δ)).map d) :
    Nat.card (quotientHomology δ L (fun j => R j ⊔ (L (j + v ω)).map (op ω)) d i) =
      Nat.card (quotientHomology δ L R d i) *
        Nat.card (quotientHomology δ L R d (i + v ω - δ)) := by
  set j := i + v ω - δ with hj
  have e1 : i - δ + v ω = j := by rw [hj]; abel
  have e2 : j - δ = i - δ - δ + v ω := by rw [hj]; abel
  have e3 : j + δ = i + v ω := by rw [hj]; abel
  simp only [card_quotientHomology]
  set Z := L i ⊓ (R (i - δ)).comap d with hZ
  set B := R i ⊔ (L (i + δ)).map d with hB
  set Z' := L i ⊓ (R (i - δ) ⊔ (L (i - δ + v ω)).map (op ω)).comap d with hZ'
  set B' := R i ⊔ (L (i + v ω)).map (op ω) ⊔ (L (i + δ)).map d with hB'
  set Y := L j ⊓ (R (j - δ)).comap d with hY
  set A := R j ⊔ (L (j + δ)).map d with hA
  have hdd : ∀ c, d (d c) = 0 := hX.d_d
  have hopd : ∀ c, op ω (d c) = d (op ω c) := hX.op_d ω
  have hLd : ∀ c ∈ L (i + δ), d c ∈ L i := hX.d_mem i
  have hRd' : ∀ c ∈ R i, d c ∈ R (i - δ) := fun c hc => hRd _ c (by rwa [sub_add_cancel])
  have hreg' : ∀ c ∈ L j, op ω c ∈ R (i - δ) → c ∈ R j := fun c hc h => by
    rw [← e1] at hc ⊢
    exact hreg _ c hc h
  -- the boundaries modulo the larger subgroups
  have hmem : ∀ c, c ∈ B' ↔ ∃ r ∈ R i, ∃ y ∈ L (j + δ), ∃ a ∈ L (i + δ), r + op ω y + d a = c :=
    fun c => by
    rw [hB', e3]
    constructor
    · intro h
      obtain ⟨_, h', _, ⟨a, ha, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 h
      obtain ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 h'
      exact ⟨r, hr, y, hy, a, ha, rfl⟩
    · rintro ⟨r, hr, y, hy, a, ha, rfl⟩
      exact AddSubgroup.add_mem_sup (AddSubgroup.add_mem_sup hr ⟨y, hy, rfl⟩) ⟨a, ha, rfl⟩
  have hdy : ∀ y ∈ L (j + δ), d y ∈ L j := hX.d_mem j
  have hB'Z' : B' ≤ Z' := fun c hc => by
    obtain ⟨r, hr, y, hy, a, ha, rfl⟩ := (hmem c).1 hc
    refine ⟨add_mem (add_mem (hRL i hr) (hX.op_mem ω i y (e3 ▸ hy))) (hLd a ha), ?_⟩
    change d (r + op ω y + d a) ∈ R (i - δ) ⊔ (L (i - δ + v ω)).map (op ω)
    rw [map_add, map_add, hdd, add_zero, ← hopd]
    exact AddSubgroup.add_mem_sup (hRd' r hr) ⟨_, e1 ▸ hdy y hy, rfl⟩
  have hZZ' : Z ≤ Z' := fun c hc => ⟨hc.1, AddSubgroup.mem_sup_left hc.2⟩
  have hBZ : B' ⊓ Z = B ⊓ Z := by
    refine le_antisymm (fun c hc => ⟨?_, hc.2⟩)
      (inf_le_inf_right _ (sup_le_sup_right le_sup_left _))
    obtain ⟨r, hr, y, hy, a, ha, rfl⟩ := (hmem c).1 hc.1
    have h1 : d (r + op ω y + d a) ∈ R (i - δ) := hc.2.2
    rw [map_add, map_add, hdd, add_zero, ← hopd] at h1
    have h2 := hreg' _ (hdy y hy) ((AddSubgroup.add_mem_cancel_left _ (hRd' r hr)).1 h1)
    exact add_mem (add_mem (AddSubgroup.mem_sup_left hr)
      (hzero i (.inl rfl) y (e3 ▸ hy) (by rwa [← hj]))) (AddSubgroup.mem_sup_right ⟨a, ha, rfl⟩)
  -- the cycles with a witness
  set f : X × X →+ X := d.comp (AddMonoidHom.fst X X) + (op ω).comp (AddMonoidHom.snd X X) with hf
  have hfc : ∀ c b, f (c, b) = d c + op ω b := fun _ _ => rfl
  set K := (L i).prod (L j) ⊓ (R (i - δ)).comap f with hK
  have hfst : K.map (AddMonoidHom.fst X X) = Z' := by
    ext c
    constructor
    · rintro ⟨⟨c, b⟩, ⟨⟨hc, hb⟩, hcb⟩, rfl⟩
      change b ∈ L j at hb
      refine ⟨hc, ?_⟩
      change d c ∈ R (i - δ) ⊔ (L (i - δ + v ω)).map (op ω)
      rw [show d c = d c + op ω b + op ω (-b) by rw [map_neg, add_neg_cancel_right]]
      exact AddSubgroup.add_mem_sup hcb ⟨_, e1 ▸ neg_mem hb, rfl⟩
    · rintro ⟨hc, hdc⟩
      obtain ⟨r, hr, _, ⟨b, hb, rfl⟩, h⟩ := AddSubgroup.mem_sup.1 hdc
      have hb' : -b ∈ L j := neg_mem (e1 ▸ hb)
      refine ⟨(c, -b), ⟨⟨hc, hb'⟩, ?_⟩, rfl⟩
      change d c + op ω (-b) ∈ R (i - δ)
      rw [map_neg, show d c = r + op ω b from h.symm, add_neg_cancel_right]
      exact hr
  have hsnd : K.map (AddMonoidHom.snd X X) = Y := by
    ext b
    constructor
    · rintro ⟨⟨c, b⟩, ⟨⟨hc, hb⟩, hcb⟩, rfl⟩
      refine ⟨hb, ?_⟩
      change d b ∈ R (j - δ)
      have h1 : op ω (d b) ∈ R (i - δ - δ) := by
        have := hRd (i - δ - δ) _ (by rw [sub_add_cancel]; exact hcb)
        rwa [hfc, map_add, hdd, zero_add, ← hopd] at this
      rw [e2]
      refine hreg _ _ ?_ h1
      rw [← e2]
      exact hX.d_mem _ b (by rwa [sub_add_cancel])
    · rintro ⟨hb, hdb⟩
      obtain ⟨r, hr, _, ⟨c, hc, rfl⟩, h⟩ := AddSubgroup.mem_sup.1
        (hzero (i - δ) (.inr rfl) b (e1 ▸ hb) (by rwa [e1]))
      rw [sub_add_cancel] at hc
      have hc' : -c ∈ L i := neg_mem hc
      refine ⟨(-c, b), ⟨⟨hc', hb⟩, ?_⟩, rfl⟩
      change d (-c) + op ω b ∈ R (i - δ)
      rw [← h, map_neg, add_comm r, neg_add_cancel_left]
      exact hr
  have hker : (Z ⊔ B').comap (AddMonoidHom.fst X X) ⊓ K = A.comap (AddMonoidHom.snd X X) ⊓ K := by
    ext ⟨c, b⟩
    refine and_congr_left fun ⟨⟨hc, hb⟩, hcb⟩ => ?_
    change c ∈ Z ⊔ B' ↔ b ∈ A
    change c ∈ L i at hc
    change b ∈ L j at hb
    change d c + op ω b ∈ R (i - δ) at hcb
    constructor
    · intro h
      obtain ⟨z, hz, b', hb', rfl⟩ := AddSubgroup.mem_sup.1 h
      obtain ⟨r, hr, y, hy, a, ha, rfl⟩ := (hmem b').1 hb'
      have h1 : d z + d r + op ω (d y + b) ∈ R (i - δ) := by
        rw [map_add d, map_add d, map_add d, hdd, add_zero, ← hopd] at hcb
        rwa [map_add (op ω), ← add_assoc, add_assoc (d z)]
      have hdz : d z ∈ R (i - δ) := hz.2
      have h2 := hreg' _ (add_mem (hdy y hy) hb)
        ((AddSubgroup.add_mem_cancel_left _ (add_mem hdz (hRd' r hr))).1 h1)
      rw [← neg_add_cancel_left (d y) b, add_comm, ← map_neg]
      exact AddSubgroup.add_mem_sup h2 ⟨_, neg_mem hy, rfl⟩
    · intro h
      obtain ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 h
      have h1 : op ω r ∈ R (i - δ) := hRop _ r (by rwa [e1])
      have h2 : d (c + op ω y) ∈ R (i - δ) := by
        rw [map_add, hopd, add_comm (op ω r), ← add_assoc] at hcb
        rw [map_add]
        exact (AddSubgroup.add_mem_cancel_right _ h1).1 hcb
      have h3 : op ω y ∈ L i := hX.op_mem ω i y (e3 ▸ hy)
      rw [← add_neg_cancel_right c (op ω y), ← map_neg]
      exact AddSubgroup.add_mem_sup ⟨add_mem hc h3, h2⟩
        ((hmem _).2 ⟨0, zero_mem _, -y, neg_mem hy, 0, zero_mem _, by simp⟩)
  rw [← AddSubgroup.relIndex_mul_relIndex B' (Z ⊔ B') Z' le_sup_right (sup_le hZZ' hB'Z'),
    AddSubgroup.relIndex_sup_right, ← AddSubgroup.inf_relIndex_right B', hBZ,
    AddSubgroup.inf_relIndex_right, ← hfst, ← hsnd, ← AddSubgroup.relIndex_comap,
    ← AddSubgroup.relIndex_comap, ← AddSubgroup.inf_relIndex_right ((Z ⊔ B').comap _), hker,
    AddSubgroup.inf_relIndex_right]

end FloerAnalysis.Link
