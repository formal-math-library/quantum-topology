import Canon.Lemmas.Jacobi.GaussianParts.FirstStage
import Canon.Lemmas.Jacobi.GaussianParts.StrutAttach

/-!
# The colours of the hit struts

Summed over the colours of the far ends of the hit struts, the products of the entries and of the
conditions on the colours of the glued legs are the weight of the pairing in the first stage times
the coefficients of the colours of its free legs.

## Main definitions and results

* `Jacobi.GaussianParts.legEnds`: the legs and free legs as the ends.
* `Jacobi.GaussianParts.card_add_card_fixed`: the number of free legs.
* `Jacobi.GaussianParts.sum_itemColours`: the sum.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

variable {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
  (m : LegPairs (L ⊕ M))

instance fintype_items : Fintype (Items m) :=
  Fintype.ofFinite _

/-- The attachment in which every item has a strut of its own. -/
def baseAttach : L ↪ M ⊕ Items m × Bool :=
  attach m (Function.Embedding.refl _) fun _ => false

/-- The free end of a free leg in this attachment. -/
def baseFree : {x : L ⊕ M // m.1 x = x} → M ⊕ Items m × Bool
  | ⟨Sum.inl l, h⟩ => Sum.inr (⟨l, isItem_of_fixed m h⟩, true)
  | ⟨Sum.inr e, _⟩ => Sum.inl e

omit [DecidableEq L] [Fintype M] [DecidableEq M] in
/-- At the base orientation a free leg ends at its base free leg. -/
theorem freeEnd_base (x : {x : L ⊕ M // m.1 x = x}) :
    freeEnd m (Function.Embedding.refl _) (fun _ => false) (Sum.inl x) =
      Sum.inr (baseFree m x) := by
  rcases x with ⟨l | e, h⟩ <;> rfl

omit [Fintype M] in
/-- For a valid pairing the ends of the legs are in bijection with attachments and free legs. -/
theorem legEnds_bijective (hm : CrossValid m) :
    Function.Bijective (Sum.elim (baseAttach m) (baseFree m)) := by
  let e := freeEnds m (Function.Embedding.refl (Items m)) (fun _ => false) hm
  have hne : ∀ l x, baseAttach m l ≠ baseFree m x := fun l x h =>
    attach_ne_freeEnd m _ _ (Sum.inl x) l ((congrArg Sum.inr h).trans (freeEnd_base m x).symm)
  constructor
  · rintro (a | a) (b | b) h
    · exact congrArg Sum.inl ((baseAttach m).injective h)
    · exact absurd h (hne a b)
    · exact absurd h.symm (hne b a)
    · refine congrArg Sum.inr (Sum.inl_injective (e.injective (Subtype.ext ?_)) :)
      exact (freeEnd_base m a).trans ((congrArg Sum.inr h).trans (freeEnd_base m b).symm)
  · intro y
    by_cases h : ∃ l, baseAttach m l = y
    · obtain ⟨l, hl⟩ := h
      exact ⟨Sum.inl l, hl⟩
    · obtain ⟨a, ha⟩ := e.surjective ⟨Sum.inr y, Diagram.matching_inr_of_not_exists _ h⟩
      rcases a with x | ⟨u, c⟩
      · exact ⟨Sum.inr x, Sum.inr_injective
          ((freeEnd_base m x).symm.trans (congrArg Subtype.val ha))⟩
      · exact absurd rfl (u.2 u.1)

/-- The legs of the first graph and the free legs are the legs of the second graph and the ends
of one strut for every item. -/
def legEnds (hm : CrossValid m) : L ⊕ {x : L ⊕ M // m.1 x = x} ≃ M ⊕ Items m × Bool :=
  Equiv.ofBijective _ (legEnds_bijective m hm)

/-- The number of free legs. -/
theorem card_add_card_fixed (hm : CrossValid m) :
    Fintype.card L + Fintype.card {x : L ⊕ M // m.1 x = x} =
      Fintype.card M + Fintype.card (Items m) * 2 := by
  have h := Fintype.card_congr (legEnds m hm)
  rwa [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] at h

omit [DecidableEq L] [DecidableEq M] [Fintype M] in
/-- A general attachment is the basic one with the struts renamed and turned. -/
theorem attachEnd_eq_map {J : Type} (ι : Items m ↪ J) (o : Items m → Bool) (l : L) :
    attachEnd m ι o l = Sum.map id (fun x => (ι x.1, xor (o x.1) x.2)) (baseAttach m l) := by
  rw [baseAttach, attach_apply]
  by_cases h : IsItem m l
  · rw [attachEnd_item m ι o h, attachEnd_item m _ _ h]
    simp
  rcases hl : m.1 (Sum.inl l) with l' | e
  · have hl' := (isItem_or m hl).resolve_left h
    rw [attachEnd_partner m ι o h ⟨l', hl'⟩ hl, attachEnd_partner m _ _ h ⟨l', hl'⟩ hl]
    simp
  · rw [attachEnd_cross m ι o hl, attachEnd_cross m _ _ hl]
    rfl

/-- The pair or the free leg of a leg of `M` or of an item. -/
def pairOrFree (y : M ⊕ Items m) :
    {x : L ⊕ M // m.1 x = x} ⊕ {z : Sym2 (L ⊕ M) // z ∈ movedPairs m.1} :=
  if h : m.1 (Sum.elim Sum.inr (fun i => Sum.inl i.1) y) =
      Sum.elim Sum.inr (fun i => Sum.inl i.1) y then Sum.inl ⟨_, h⟩
  else Sum.inr ⟨_, mk_mem_movedPairs h⟩

/-- For a valid pairing every leg is in exactly one pair or free. -/
theorem pairOrFree_bijective (hm : CrossValid m) : Function.Bijective (pairOrFree m) := by
  set r : M ⊕ Items m → L ⊕ M := Sum.elim Sum.inr fun i => Sum.inl i.1 with hr
  have hrinj : Function.Injective r := by
    rintro (a | a) (b | b) h <;> simp_all [Subtype.ext_iff]
  have hone : ∀ a b, m.1 (r a) = r b → a = b := by
    rintro (a | a) (b | b) h
    · rw [hm a b h]
    · exact absurd (show IsItem m b.1 from b.2) (not_isItem_of_inr m
        (show m.1 (Sum.inl b.1) = Sum.inr a by rw [← show m.1 (Sum.inr a) = Sum.inl b.1 from h, m.2]))
    · exact absurd (show IsItem m a.1 from a.2) (not_isItem_of_inr m h)
    · exact congrArg Sum.inr (Subtype.ext (eq_of_isItem_of_isItem m h a.2 b.2))
  have hreach : ∀ z : L ⊕ M, ∃ y, r y = z ∨ r y = m.1 z := by
    rintro (l | e)
    · rcases hl : m.1 (Sum.inl l) with l' | e
      · rcases isItem_or m hl with h | h
        · exact ⟨Sum.inr ⟨l, h⟩, Or.inl rfl⟩
        · exact ⟨Sum.inr ⟨l', h⟩, Or.inr rfl⟩
      · exact ⟨Sum.inl e, Or.inr rfl⟩
    · exact ⟨Sum.inl e, Or.inl rfl⟩
  constructor
  · intro a b h
    simp only [pairOrFree] at h
    split_ifs at h
    · exact hrinj (congrArg Subtype.val (Sum.inl_injective h))
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val (Sum.inr_injective h)) with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hrinj h1
      · exact hone a b h2
  · rintro (⟨z, hz⟩ | ⟨z, hz⟩)
    · obtain ⟨y, hy⟩ := hreach z
      have hy' : r y = z := hy.elim id fun h => h.trans hz
      have hfix : m.1 (r y) = r y := by rw [hy', hz]
      exact ⟨y, (dif_pos hfix).trans (congrArg Sum.inl (Subtype.ext hy'))⟩
    · induction z using Sym2.ind with
      | _ a b =>
        obtain ⟨hab, hne⟩ := (mk_mem_movedPairs_iff m a b).mp hz
        obtain ⟨y, hy⟩ := hreach a
        have hmov : m.1 (r y) ≠ r y := by
          rcases hy with hy | hy <;> rw [hy]
          · rw [hab]
            exact hne.symm
          · rw [m.2, hab]
            exact hne
        refine ⟨y, (dif_neg hmov).trans (congrArg Sum.inr (Subtype.ext ?_))⟩
        change s(r y, m.1 (r y)) = s(a, b)
        rcases hy with hy | hy <;> rw [hy]
        · rw [hab]
        · rw [m.2, hab, Sym2.eq_swap]

variable {k : Type*} [Field k] [CharZero k] {p : ℕ} (Λ : Matrix (Colour p) (Colour p) k)
  (colL : L → Colour p) (colM : M → Colour p)

omit [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M] in
/-- The colours of both kinds of legs. -/
def stageColour : L ⊕ M → Colour (p + p) :=
  Sum.elim (fun l => Fin.castAdd p (colL l)) fun e => Fin.natAdd p (colM e)

/-- The colours of the ends for colours of the far ends of the struts. -/
def endsColour (η : Items m → Colour p) : M ⊕ Items m × Bool → Colour p :=
  Sum.elim colM (endColour fun i => (colL i.1, η i))

omit [CharZero k] in
/-- A product of entries of the identity is one when the two colourings agree and zero otherwise. -/
theorem prod_one_apply {X : Type*} [Fintype X] (b f : X → Colour p) :
    ∏ x, (1 : Matrix (Colour p) (Colour p) k) (b x) (f x) = if b = f then 1 else 0 := by
  classical
  split_ifs with h
  · subst h
    simp
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ x) (Matrix.one_apply_ne hx)

/-- **The sum over the colours of the far ends.** -/
theorem sum_itemColours (hΛ : Λ.IsSymm) (hm : CrossValid m) {N : Type*} [AddCommGroup N]
    [Module k N] (F : ({x : L ⊕ M // m.1 x = x} → Colour p) → N) :
    ∑ η : Items m → Colour p,
        ((∏ i, Λ (colL i.1) (η i)) *
          ∏ l, (1 : Matrix (Colour p) (Colour p) k) (colL l)
            (endsColour m colL colM η (baseAttach m l))) •
          F (fun x => endsColour m colL colM η (baseFree m x)) =
      pairWeight (firstWeight Λ (stageColour colL colM)) m.1 •
        ∑ b : {x : L ⊕ M // m.1 x = x} → Colour p,
          (∏ x, substMatrix Λ (stageColour colL colM x.1) (b x)) • F b := by
  classical
  have hF : ∀ f, F f = ∑ b, (∏ x, (1 : Matrix (Colour p) (Colour p) k) (b x) (f x)) • F b :=
    fun f => by simp [prod_one_apply]
  conv_lhs => enter [2, η]; rw [hF]; simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_smul, smul_smul]
  congr 1
  set D : M ⊕ Items m × Bool → Colour p :=
    fun y => Sum.elim colL b ((legEnds m hm).symm y) with hD
  have hD1 : ∀ l, D (baseAttach m l) = colL l := fun l => by
    rw [hD]
    exact congrArg (Sum.elim colL b) ((legEnds m hm).symm_apply_apply (Sum.inl l))
  have hD2 : ∀ x, D (baseFree m x) = b x := fun x => by
    rw [hD]
    exact congrArg (Sum.elim colL b) ((legEnds m hm).symm_apply_apply (Sum.inr x))
  have hprod : ∀ η : Items m → Colour p,
      (∏ l, (1 : Matrix (Colour p) (Colour p) k) (colL l)
          (endsColour m colL colM η (baseAttach m l))) *
        ∏ x, (1 : Matrix (Colour p) (Colour p) k) (b x)
          (endsColour m colL colM η (baseFree m x)) =
      (∏ e, (1 : Matrix (Colour p) (Colour p) k) (D (Sum.inl e)) (colM e)) *
        ∏ i, (1 : Matrix (Colour p) (Colour p) k) (D (Sum.inr (i, true))) (η i) := by
    intro η
    have h := (legEnds m hm).prod_comp fun y =>
      (1 : Matrix (Colour p) (Colour p) k) (D y) (endsColour m colL colM η y)
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type] at h
    refine Eq.trans (congrArg₂ (· * ·) (Finset.prod_congr rfl fun l _ => ?_)
      (Finset.prod_congr rfl fun x _ => ?_)) (h.trans (congrArg _ (Finset.prod_congr rfl
        fun i _ => ?_)))
    · exact congrArg (fun c => (1 : Matrix (Colour p) (Colour p) k) c _) (hD1 l).symm
    · exact congrArg (fun c => (1 : Matrix (Colour p) (Colour p) k) c _) (hD2 x).symm
    · have hi : D (Sum.inr (i, false)) = colL i.1 := by
        rw [← hD1 i.1, baseAttach, attach_apply, attachEnd_item _ _ _ i.2]
        rfl
      rw [Fintype.prod_bool, hi]
      change (1 : Matrix (Colour p) (Colour p) k) (D (Sum.inr (i, true))) (η i) *
        (1 : Matrix (Colour p) (Colour p) k) (colL i.1) (colL i.1) = _
      rw [Matrix.one_apply_eq, mul_one]
  simp only [mul_assoc, hprod]
  simp only [mul_left_comm _ (∏ e, (1 : Matrix (Colour p) (Colour p) k) (D (Sum.inl e)) (colM e)),
    ← Finset.mul_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun i c => Λ (colL i.1) c *
    (1 : Matrix (Colour p) (Colour p) k) (D (Sum.inr (i, true))) c]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rw [pairWeight, ← Finset.prod_coe_sort (movedPairs m.1)]
  refine Eq.trans ?_ (mul_comm _ _)
  refine (Fintype.prod_sum_type (Sum.elim _ _)).symm.trans
    (Eq.trans ?_ (Fintype.prod_sum_type (Sum.elim _ _)))
  refine Fintype.prod_bijective (pairOrFree m) (pairOrFree_bijective m hm) _ _ fun y => ?_
  have hsym : (-firstMatrix Λ).IsSymm := (isSymm_firstMatrix hΛ).neg
  rcases y with e | i
  · rcases he : m.1 (Sum.inr e) with l | e'
    · have hl : m.1 (Sum.inl l) = Sum.inr e := by rw [← he, m.2]
      have hne : m.1 (Sum.inr e) ≠ Sum.inr e := by simp [he]
      have hDe : D (Sum.inl e) = colL l := by
        rw [← hD1 l, baseAttach, attach_apply, attachEnd_cross m _ _ hl]
      have h : pairOrFree m (Sum.inl e) = Sum.inr ⟨_, mk_mem_movedPairs hne⟩ := dif_neg hne
      rw [h]
      change (if D (Sum.inl e) = colM e then (1 : k) else 0) =
        firstWeight Λ (stageColour colL colM) s(Sum.inr e, m.1 (Sum.inr e))
      rw [firstWeight, symEntry_mk hsym, he, hDe]
      change _ = -firstMatrix Λ (Fin.natAdd p (colM e)) (Fin.castAdd p (colL l))
      rw [(isSymm_firstMatrix hΛ).apply, firstMatrix_castAdd_natAdd, neg_neg, Matrix.one_apply]
    · obtain rfl := hm e e' he
      have hDe : D (Sum.inl e') = b ⟨Sum.inr e', he⟩ := hD2 ⟨Sum.inr e', he⟩
      have h : pairOrFree m (Sum.inl e') = Sum.inl ⟨Sum.inr e', he⟩ := dif_pos he
      rw [h]
      change (if D (Sum.inl e') = colM e' then (1 : k) else 0) =
        substMatrix Λ (Fin.natAdd p (colM e')) (b ⟨Sum.inr e', he⟩)
      rw [substMatrix_natAdd, Matrix.one_apply, hDe]
      simp only [eq_comm]
  · obtain ⟨l', hl', -⟩ := id i.2
    by_cases hl : l' = i.1
    · subst hl
      have hDi : D (Sum.inr (i, true)) = b ⟨Sum.inl i.1, hl'⟩ := hD2 ⟨Sum.inl i.1, hl'⟩
      have h : pairOrFree m (Sum.inr i) = Sum.inl ⟨Sum.inl i.1, hl'⟩ := dif_pos hl'
      rw [h]
      change Λ (colL i.1) (D (Sum.inr (i, true))) =
        substMatrix Λ (Fin.castAdd p (colL i.1)) (b ⟨Sum.inl i.1, hl'⟩)
      rw [substMatrix_castAdd, hDi]
    · have hne : m.1 (Sum.inl i.1) ≠ Sum.inl i.1 := by simp [hl', hl]
      have hDi : D (Sum.inr (i, true)) = colL l' := by
        rw [← hD1 l', baseAttach, attach_apply, attachEnd_partner m _ _
          (fun h => hl (eq_of_isItem_of_isItem m hl' i.2 h).symm) i (by rw [← hl', m.2])]
        rfl
      have h : pairOrFree m (Sum.inr i) = Sum.inr ⟨_, mk_mem_movedPairs hne⟩ := dif_neg hne
      rw [h]
      change Λ (colL i.1) (D (Sum.inr (i, true))) =
        firstWeight Λ (stageColour colL colM) s(Sum.inl i.1, m.1 (Sum.inl i.1))
      rw [firstWeight, symEntry_mk hsym, hl', hDi]
      change _ = -firstMatrix Λ (Fin.castAdd p (colL i.1)) (Fin.castAdd p (colL l'))
      rw [firstMatrix_castAdd_castAdd, neg_neg]

end GaussianParts

end Jacobi

end
