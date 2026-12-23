/-
The centre of an amalgamated product lies in the amalgamated group.
-/
import Mathlib.GroupTheory.PushoutI
import Mathlib.GroupTheory.Subgroup.Center

/-!
# The centre of an amalgamated product

Let `φ i : H →* G i` be injective homomorphisms, none of them surjective, with at least two
indices.  Then every central element of the amalgamated product `Monoid.PushoutI φ` is in the
image of `H`.

A product of letters `of i g` in which neighbouring letters come from different groups and no
letter comes from `H` is not `1`, unless it is empty
(`Monoid.PushoutI.listProd_ne_one`).  An element outside the image of `H` is such a product
(`Monoid.PushoutI.exists_list_of_notMem_range`), and its commutator with a suitable letter is
again one.

## Main results

* `Monoid.PushoutI.mem_range_base_of_mem_center`.
-/

open Function

namespace Monoid.PushoutI

variable {ι : Type*} {G : ι → Type*} {H : Type*} [∀ i, Group (G i)] [Group H] {φ : ∀ i, H →* G i}

/-- The product of the letters of a list. -/
theorem ofCoprodI_word_prod (w : CoprodI.Word G) :
    ofCoprodI (φ := φ) w.prod = (w.toList.map fun l => of (φ := φ) l.1 l.2).prod := by
  rw [CoprodI.Word.prod, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun l _ => ofCoprodI_of l.1 l.2)

/-- A non-empty product of letters outside the base group, neighbours from different groups, is
not `1`. -/
theorem listProd_ne_one (hφ : ∀ i, Injective (φ i)) {L : List (Σ i, G i)} (hne : L ≠ [])
    (hout : ∀ l ∈ L, l.2 ∉ (φ l.1).range) (hchain : L.IsChain fun l l' => l.1 ≠ l'.1) :
    (L.map fun l => of (φ := φ) l.1 l.2).prod ≠ 1 := by
  intro h
  let w : CoprodI.Word G :=
    ⟨L, fun l hl e => hout l hl (by rw [e]; exact one_mem _), hchain⟩
  have hw : Reduced φ w := hout
  have h2 := hw.eq_empty_of_mem_range hφ ⟨1, by rw [map_one, ofCoprodI_word_prod, h]⟩
  exact hne (congrArg CoprodI.Word.toList h2)

/-- An element outside the base group is a non-empty product of letters outside the base group,
neighbours from different groups. -/
theorem exists_list_of_notMem_range (hφ : ∀ i, Injective (φ i)) {z : PushoutI φ}
    (hz : z ∉ (base φ).range) :
    ∃ L : List (Σ i, G i), L ≠ [] ∧ (∀ l ∈ L, l.2 ∉ (φ l.1).range) ∧
      (L.IsChain fun l l' => l.1 ≠ l'.1) ∧ (L.map fun l => of (φ := φ) l.1 l.2).prod = z := by
  classical
  obtain ⟨d⟩ := NormalWord.transversal_nonempty φ hφ
  obtain ⟨w, rfl⟩ := (NormalWord.equiv (d := d)).symm.surjective z
  have hwz : (NormalWord.equiv (d := d)).symm w = w.prod := rfl
  rw [hwz] at hz ⊢
  have hout : ∀ l ∈ w.toList, l.2 ∉ (φ l.1).range := by
    rintro ⟨i, g⟩ hl hg
    obtain ⟨p, -, huniq⟩ := (d.compl i).existsUnique g
    have h1 := huniq ⟨⟨g, hg⟩, ⟨1, d.one_mem i⟩⟩ (mul_one g)
    have h2 := huniq ⟨⟨1, one_mem _⟩, ⟨g, w.normalized i g hl⟩⟩ (one_mul g)
    exact w.ne_one _ hl (congrArg (fun q => (q.2 : G i)) (h2.trans h1.symm))
  cases hL : w.toList with
  | nil =>
    refine absurd ⟨w.head, ?_⟩ hz
    rw [NormalWord.prod, ofCoprodI_word_prod, hL]
    simp
  | cons l L =>
    obtain ⟨i, g⟩ := l
    refine ⟨⟨i, φ i w.head * g⟩ :: L, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
    · intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact fun h => hout ⟨i, g⟩ (hL ▸ List.mem_cons_self)
          ((Subgroup.mul_mem_cancel_left (φ i).range (MonoidHom.mem_range.2 ⟨w.head, rfl⟩)).1 h)
      · exact hout m (hL ▸ List.mem_cons_of_mem _ hm)
    · have := w.chain_ne
      rw [hL] at this
      cases L with
      | nil => exact List.isChain_singleton _
      | cons m L =>
        rw [List.isChain_cons_cons] at this ⊢
        exact this
    · rw [NormalWord.prod, ofCoprodI_word_prod, hL]
      simp [of_apply_eq_base, mul_assoc]

/-- The list of the inverse letters in reverse order is the inverse. -/
theorem prod_map_reverse_inv (L : List (Σ i, G i)) :
    ((L.reverse.map fun l => (⟨l.1, l.2⁻¹⟩ : Σ i, G i)).map fun l => of (φ := φ) l.1 l.2).prod =
      ((L.map fun l => of (φ := φ) l.1 l.2).prod)⁻¹ := by
  rw [List.prod_inv_reverse, List.map_map, List.map_map, List.map_reverse]
  simp [comp_def]

/-- The central elements of an amalgamated product over proper subgroups lie in the amalgamated
group. -/
theorem mem_range_base_of_mem_center [Nontrivial ι] (hφ : ∀ i, Injective (φ i))
    (hproper : ∀ i, (φ i).range ≠ ⊤) {z : PushoutI φ} (hz : z ∈ Subgroup.center (PushoutI φ)) :
    z ∈ (base φ).range := by
  by_contra hzB
  obtain ⟨L, hne, hout, hchain, hprod⟩ := exists_list_of_notMem_range hφ hzB
  set f : (Σ i, G i) → PushoutI φ := fun l => of (φ := φ) l.1 l.2 with hf
  set inv' : (Σ i, G i) → Σ i, G i := fun l => ⟨l.1, l.2⁻¹⟩ with hinv
  obtain ⟨init, last, rfl⟩ : ∃ init last, L = init ++ [last] :=
    ⟨L.dropLast, L.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
  obtain ⟨j, g⟩ := last
  obtain ⟨i, hij⟩ := exists_ne (((init ++ [⟨j, g⟩] : List (Σ i, G i)).head hne).1)
  have hcomm : ∀ h : G i, z * of i h * z⁻¹ * (of i h)⁻¹ = 1 := fun h => by
    rw [← (Subgroup.mem_center_iff.1 hz (of i h))]
    simp [mul_assoc]
  have houtI : ∀ l ∈ init, l.2 ∉ (φ l.1).range := fun l hl =>
    hout l (List.mem_append_left _ hl)
  have houtg : g ∉ (φ j).range := hout ⟨j, g⟩ (by simp)
  -- an element of the group of index `i` outside the base, also after conjugation by `g` if
  -- the last letter has index `i`
  obtain ⟨h, hh, hhc⟩ : ∃ h : G i, h ∉ (φ i).range ∧
      ∀ e : j = i, (e ▸ g) * h * (e ▸ g)⁻¹ ∉ (φ i).range := by
    by_cases e : j = i
    · subst e
      obtain ⟨a, ha⟩ := SetLike.exists_not_mem_of_ne_top _ (hproper j)
      by_cases ha' : g * a * g⁻¹ ∈ (φ j).range
      · by_cases hb' : g⁻¹ * a * g ∈ (φ j).range
        · refine ⟨a * (g⁻¹ * a * g), fun h => ha ((Subgroup.mul_mem_cancel_right _ hb').1 h),
            fun _ h => ha ?_⟩
          have : g * (a * (g⁻¹ * a * g)) * g⁻¹ = g * a * g⁻¹ * a := by simp [mul_assoc]
          rw [this] at h
          exact (Subgroup.mul_mem_cancel_left _ ha').1 h
        · exact ⟨g⁻¹ * a * g, hb', fun _ => by simpa [mul_assoc] using ha⟩
      · exact ⟨a, ha, fun _ => ha'⟩
    · obtain ⟨a, ha⟩ := SetLike.exists_not_mem_of_ne_top _ (hproper i)
      exact ⟨a, ha, fun e' => absurd e' e⟩
  have hrev : (init.reverse.map inv').IsChain fun l l' => l.1 ≠ l'.1 := by
    rw [List.isChain_map, List.isChain_reverse]
    exact ((List.isChain_append.1 hchain).1).imp fun _ _ h => Ne.symm h
  have hr : ∀ M : List (Σ i, G i), ((M.reverse.map inv').map f).prod = ((M.map f).prod)⁻¹ :=
    prod_map_reverse_inv
  by_cases e : j = i
  · subst e
    have hne' : init ≠ [] := by
      rintro rfl
      exact hij rfl
    refine listProd_ne_one hφ
      (L := init ++ (⟨j, g * h * g⁻¹⟩ :: (init.reverse.map inv' ++ [⟨j, h⁻¹⟩]))) (by simp) ?_ ?_ ?_
    · intro l hl
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_reverse,
        List.not_mem_nil, or_false] at hl
      rcases hl with hl | rfl | ⟨m, hm, rfl⟩ | rfl
      · exact houtI l hl
      · exact hhc rfl
      · exact fun h' => houtI m hm (inv_mem_iff.1 h')
      · exact fun h' => hh (inv_mem_iff.1 h')
    · have hi := List.isChain_append.1 hchain
      have hlast : ∀ x ∈ init.getLast?, x.1 ≠ j := fun x hx => hi.2.2 x hx ⟨j, g⟩ (by simp)
      have hhead : ∀ x ∈ init.head?, x.1 ≠ j := by
        intro x hx
        rw [List.head_append_of_ne_nil hne'] at hij
        rw [List.head?_eq_some_head hne', Option.mem_some] at hx
        exact hx ▸ hij.symm
      refine List.isChain_append.2 ⟨hi.1, ?_, fun x hx y hy => ?_⟩
      · refine List.isChain_cons.2 ⟨fun y hy => ?_, List.isChain_append.2
          ⟨hrev, List.isChain_singleton _, fun x hx y hy => ?_⟩⟩
        · rw [List.head?_append_of_ne_nil _ (by simpa using hne'), List.head?_map,
            List.head?_reverse, Option.mem_map] at hy
          obtain ⟨m, hm, rfl⟩ := hy
          exact (hlast m hm).symm
        · rw [List.getLast?_map, List.getLast?_reverse, Option.mem_map] at hx
          obtain ⟨m, hm, rfl⟩ := hx
          rw [List.head?_singleton, Option.mem_some] at hy
          exact hy ▸ hhead m hm
      · rw [List.head?_cons, Option.mem_some] at hy
        exact hy ▸ hlast x hx
    · have := hcomm h
      rw [← hprod] at this
      change (List.map f _).prod = 1
      rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons, List.map_append,
        List.prod_append, hr]
      simpa [hf, mul_assoc] using this
  · refine listProd_ne_one hφ
      (L := (init ++ [⟨j, g⟩] : List (Σ i, G i)) ++
        (⟨i, h⟩ :: ((init ++ [⟨j, g⟩] : List (Σ i, G i)).reverse.map inv' ++ [⟨i, h⁻¹⟩])))
      (by simp) ?_ ?_ ?_
    · intro l hl
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_reverse,
        List.not_mem_nil, or_false] at hl
      rcases hl with (hl | rfl) | rfl | ⟨m, hm, rfl⟩ | rfl
      · exact houtI l hl
      · exact houtg
      · exact hh
      · exact fun h' => hout m (List.mem_append.2 (by simpa using hm)) (inv_mem_iff.1 h')
      · exact fun h' => hh (inv_mem_iff.1 h')
    · refine List.isChain_append.2 ⟨hchain, ?_, fun x hx y hy => ?_⟩
      · refine List.isChain_cons.2 ⟨fun y hy => ?_, List.isChain_append.2 ⟨?_,
          List.isChain_singleton _, fun x hx y hy => ?_⟩⟩
        · rw [List.head?_append_of_ne_nil _ (by simp), List.head?_map, List.head?_reverse,
            List.getLast?_concat, Option.map_some, Option.mem_some] at hy
          exact hy ▸ Ne.symm e
        · rw [List.isChain_map, List.isChain_reverse]
          exact hchain.imp fun _ _ h => Ne.symm h
        · rw [List.getLast?_map, List.getLast?_reverse, List.head?_eq_some_head hne,
            Option.map_some, Option.mem_some] at hx
          rw [List.head?_singleton, Option.mem_some] at hy
          exact hx ▸ hy ▸ hij.symm
      · rw [List.getLast?_concat, Option.mem_some] at hx
        rw [List.head?_cons, Option.mem_some] at hy
        exact hx ▸ hy ▸ e
    · have := hcomm h
      rw [← hprod] at this
      change (List.map f _).prod = 1
      generalize (init ++ [⟨j, g⟩] : List (Σ i, G i)) = M at this ⊢
      rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons, List.map_append,
        List.prod_append, hr]
      simpa [hf, mul_assoc] using this

end Monoid.PushoutI
