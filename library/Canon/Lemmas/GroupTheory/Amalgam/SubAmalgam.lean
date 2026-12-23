/-
Amalgams of subgroups of the factors of an amalgam.
-/
import Canon.Lemmas.GroupTheory.PushoutCentre

/-!
# Sub-amalgams

Let `η i : G' i →* G i` be injective homomorphisms under `H`.  Then the amalgam of the `G' i`
along `H` injects into that of the `G i`, and a set in its image that is conjugate into a factor
`G i₀` is conjugate by an element of the image into the image of `G' i₀`, or into that of a `G' i`
with `η i` not surjective.  With a proper subgroup in one factor alone, a subgroup of the
sub-amalgam conjugate into that factor is conjugate in it into the subgroup.

## Main results

* `Monoid.PushoutI.subMap_injective`
* `Monoid.PushoutI.exists_conj_mem_range_subMap`
* `Monoid.PushoutI.exists_conj_mem_range_subMap_of_surjective`

This file contains lemmas and auxiliary definitions only.
-/

open Function

namespace Monoid.PushoutI

variable {ι : Type*} {G G' : ι → Type*} {H : Type*} [∀ i, Group (G i)] [∀ i, Group (G' i)]
  [Group H] {φ : ∀ i, H →* G i} {φ' : ∀ i, H →* G' i}

/-- The product of the letters of a list. -/
abbrev listVal (φ : ∀ i, H →* G i) (L : List (Σ i, G i)) : PushoutI φ :=
  (L.map fun l => of (φ := φ) l.1 l.2).prod

theorem listVal_append (L M : List (Σ i, G i)) :
    listVal φ (L ++ M) = listVal φ L * listVal φ M := by
  simp [listVal]

theorem listVal_cons (l : Σ i, G i) (L : List (Σ i, G i)) :
    listVal φ (l :: L) = of l.1 l.2 * listVal φ L := by
  simp [listVal]

/-- A non-empty product of letters outside the base group whose last factor is not `i` is not in
the factor `i`. -/
theorem listVal_ne_of (hφ : ∀ i, Injective (φ i)) {L : List (Σ i, G i)} (hne : L ≠ [])
    (hout : ∀ l ∈ L, l.2 ∉ (φ l.1).range) (hchain : L.IsChain fun l l' => l.1 ≠ l'.1) {i : ι}
    (hlast : ∀ x ∈ L.getLast?, x.1 ≠ i) (a : G i) : listVal φ L ≠ of i a := by
  intro h
  by_cases ha : a ∈ (φ i).range
  · obtain ⟨b, rfl⟩ := ha
    obtain ⟨init, ⟨k, g⟩, rfl⟩ : ∃ init last, L = init ++ [last] :=
      ⟨L.dropLast, L.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    refine listProd_ne_one hφ (L := init ++ [⟨k, g * φ k b⁻¹⟩]) (by simp) ?_ ?_ ?_
    · intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · exact hout l (List.mem_append_left _ hl)
      · obtain rfl := List.mem_singleton.1 hl
        exact fun hg => hout ⟨k, g⟩ (by simp)
          ((Subgroup.mul_mem_cancel_right _ (MonoidHom.mem_range.2 ⟨b⁻¹, rfl⟩)).1 hg)
    · have hc := List.isChain_append.1 hchain
      refine List.isChain_append.2 ⟨hc.1, List.isChain_singleton _, fun x hx y hy => ?_⟩
      rw [List.head?_cons, Option.mem_some] at hy
      exact hy ▸ hc.2.2 x hx ⟨k, g⟩ (by simp)
    · change listVal φ (init ++ [⟨k, g * φ k b⁻¹⟩]) = 1
      rw [listVal_append, listVal_cons] at h ⊢
      simp only [listVal, List.map_nil, List.prod_nil, mul_one, map_mul, of_apply_eq_base,
        map_inv, ← mul_assoc] at h ⊢
      rw [h, mul_inv_cancel]
  · refine listProd_ne_one hφ (L := L ++ [⟨i, a⁻¹⟩]) (by simp) ?_ ?_ ?_
    · intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · exact hout l hl
      · obtain rfl := List.mem_singleton.1 hl
        exact fun hg => ha (inv_mem_iff.1 hg)
    · refine List.isChain_append.2 ⟨hchain, List.isChain_singleton _, fun x hx y hy => ?_⟩
      rw [List.head?_cons, Option.mem_some] at hy
      exact hy ▸ hlast x hx
    · change listVal φ (L ++ [⟨i, a⁻¹⟩]) = 1
      rw [listVal_append, h]
      simp [listVal]

/-- An element outside the factor `j` is a reduced product between two elements of that factor
that begins and ends in others. -/
theorem exists_eq_mul_listVal_mul (hφ : ∀ i, Injective (φ i)) {j : ι} {z : PushoutI φ}
    (hz : z ∉ (of (φ := φ) j).range) :
    ∃ (u v : G j) (M : List (Σ i, G i)), M ≠ [] ∧ (∀ l ∈ M, l.2 ∉ (φ l.1).range) ∧
      (M.IsChain fun l l' => l.1 ≠ l'.1) ∧ (∀ x ∈ M.head?, x.1 ≠ j) ∧
      (∀ x ∈ M.getLast?, x.1 ≠ j) ∧ z = of j u * listVal φ M * of j v := by
  have hzB : z ∉ (base φ).range := fun ⟨b, hb⟩ => hz ⟨φ j b, (of_apply_eq_base φ j b).trans hb⟩
  obtain ⟨L, hne, hout, hchain, rfl⟩ := exists_list_of_notMem_range hφ hzB
  -- strip the first letter
  obtain ⟨u, L₁, hne₁, hout₁, hchain₁, hhead, he⟩ : ∃ (u : G j) (L₁ : List (Σ i, G i)),
      L₁ ≠ [] ∧ (∀ l ∈ L₁, l.2 ∉ (φ l.1).range) ∧ (L₁.IsChain fun l l' => l.1 ≠ l'.1) ∧
        (∀ x ∈ L₁.head?, x.1 ≠ j) ∧ listVal φ L = of j u * listVal φ L₁ := by
    obtain ⟨⟨k, g⟩, L', rfl⟩ := List.exists_cons_of_ne_nil hne
    by_cases hk : k = j
    · subst hk
      refine ⟨g, L', fun h => hz ⟨g, by simp [h]⟩, fun l hl => hout l (List.mem_cons_of_mem _ hl),
        (List.isChain_cons.1 hchain).2, fun x hx => ((List.isChain_cons.1 hchain).1 x hx).symm,
        listVal_cons _ _⟩
    · refine ⟨1, _, hne, hout, hchain, fun x hx => ?_, by simp⟩
      rw [List.head?_cons, Option.mem_some] at hx
      exact hx ▸ hk
  -- strip the last letter
  obtain ⟨init, ⟨k, g⟩, rfl⟩ : ∃ init last, L₁ = init ++ [last] :=
    ⟨L₁.dropLast, L₁.getLast hne₁, (List.dropLast_concat_getLast hne₁).symm⟩
  by_cases hk : k = j
  · subst hk
    have hi : init ≠ [] := by
      rintro rfl
      exact hhead ⟨k, g⟩ (by simp) rfl
    have hc := List.isChain_append.1 hchain₁
    refine ⟨u, g, init, hi, fun l hl => hout₁ l (List.mem_append_left _ hl), hc.1,
      fun x hx => hhead x (by rwa [List.head?_append_of_ne_nil _ hi]),
      fun x hx => hc.2.2 x hx ⟨k, g⟩ (by simp), he.trans ?_⟩
    rw [listVal_append, listVal_cons]
    simp [listVal, mul_assoc]
  · refine ⟨u, 1, _, hne₁, hout₁, hchain₁, hhead, fun x hx => ?_, he.trans (by simp)⟩
    rw [List.getLast?_concat, Option.mem_some] at hx
    exact hx ▸ hk

variable {η : ∀ i, G' i →* G i} (hη : ∀ i, (η i).comp (φ' i) = φ i)

/-- The map of amalgams of the maps of the factors. -/
def subMap : PushoutI φ' →* PushoutI φ :=
  lift (fun i => (of i).comp (η i)) (base φ) fun i => by
    rw [MonoidHom.comp_assoc, hη, of_comp_eq_base]

@[simp] theorem subMap_of (i : ι) (g : G' i) : subMap hη (of i g) = of i (η i g) :=
  lift_of _ _ _ g

@[simp] theorem subMap_base (h : H) : subMap hη (base φ' h) = base φ h :=
  lift_base _ _ _ h

theorem subMap_listVal (L : List (Σ i, G' i)) :
    subMap hη (listVal φ' L) = listVal φ (L.map fun l => ⟨l.1, η l.1 l.2⟩) := by
  simp [listVal, map_list_prod, List.map_map, comp_def]

variable (hinj : ∀ i, Injective (η i)) (hφ : ∀ i, Injective (φ i))

include hη hφ in
/-- The maps into the factors of the sub-amalgam are injective. -/
theorem injective_of_subMap (i : ι) : Injective (φ' i) := fun a b h =>
  hφ i (by rw [← hη i, MonoidHom.comp_apply, MonoidHom.comp_apply, h])

include hinj hη in
/-- Letters stay outside the amalgamated group. -/
theorem map_notMem_range {l : Σ i, G' i} (h : l.2 ∉ (φ' l.1).range) :
    η l.1 l.2 ∉ (φ l.1).range := by
  rintro ⟨b, hb⟩
  rw [← hη] at hb
  exact h ⟨b, hinj _ hb⟩

include hinj hφ in
/-- **A sub-amalgam injects.** -/
theorem subMap_injective : Injective (subMap hη) := by
  have hφ' := injective_of_subMap hη hφ
  refine (injective_iff_map_eq_one _).2 fun z hz => ?_
  by_cases hzB : z ∈ (base φ').range
  · obtain ⟨b, rfl⟩ := hzB
    rw [subMap_base] at hz
    rw [show b = 1 from (map_eq_one_iff _ (base_injective hφ)).1 hz, map_one]
  obtain ⟨L, hne, hout, hchain, rfl⟩ := exists_list_of_notMem_range hφ' hzB
  refine absurd ((subMap_listVal hη L).symm.trans hz) (listProd_ne_one hφ (by simpa using hne)
    ?_ ((List.isChain_map _).2 hchain))
  intro l hl
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
  exact map_notMem_range hη hinj (hout m hm)

include hinj hφ in
/-- An element of the sub-amalgam that a reduced word beginning with a letter outside the subgroup
conjugates into a factor is in the factor of that letter. -/
theorem mem_range_of_conj_mem {i₀ j : ι} {g : G j} (hg : g ∉ (η j).range) {T : List (Σ i, G i)}
    (hout : ∀ l ∈ (⟨j, g⟩ :: T : List (Σ i, G i)), l.2 ∉ (φ l.1).range)
    (hchain : (⟨j, g⟩ :: T : List (Σ i, G i)).IsChain fun l l' => l.1 ≠ l'.1)
    (hlast : ∀ x ∈ (⟨j, g⟩ :: T : List (Σ i, G i)).getLast?, x.1 ≠ i₀) {z : PushoutI φ'}
    {a : G i₀}
    (h : (listVal φ (⟨j, g⟩ :: T))⁻¹ * subMap hη z * listVal φ (⟨j, g⟩ :: T) = of i₀ a) :
    z ∈ (of (φ := φ') j).range := by
  have hφ' := injective_of_subMap hη hφ
  by_contra hz
  obtain ⟨u, v, M, hMne, hMout, hMchain, hMhead, hMlast, rfl⟩ :=
    exists_eq_mul_listVal_mul hφ' hz
  set M' : List (Σ i, G i) := M.map fun l => ⟨l.1, η l.1 l.2⟩
  set R : List (Σ i, G i) := T.reverse.map fun l => ⟨l.1, l.2⁻¹⟩
  have hM'ne : M' ≠ [] := by simpa [M'] using hMne
  refine listVal_ne_of hφ
    (L := R ++ (⟨j, g⁻¹ * η j u⟩ :: (M' ++ ⟨j, η j v * g⟩ :: T))) (by simp) ?_ ?_ (i := i₀) ?_ a ?_
  · intro l hl
    simp only [R, M', List.mem_append, List.mem_cons, List.mem_map, List.mem_reverse] at hl
    rcases hl with ⟨m, hm, rfl⟩ | rfl | ⟨m, hm, rfl⟩ | rfl | hl
    · exact fun h' => hout m (List.mem_cons_of_mem _ hm) (inv_mem_iff.1 h')
    · rintro ⟨b, hb⟩
      refine hg ⟨u * φ' j b⁻¹, ?_⟩
      rw [map_mul, ← MonoidHom.comp_apply, hη, map_inv, hb]
      simp
    · exact map_notMem_range hη hinj (hMout m hm)
    · rintro ⟨b, hb⟩
      refine hg ⟨v⁻¹ * φ' j b, ?_⟩
      rw [map_mul, ← MonoidHom.comp_apply, hη, map_inv, hb]
      simp
    · exact hout l (List.mem_cons_of_mem _ hl)
  · have hT := List.isChain_cons.1 hchain
    refine List.isChain_append.2 ⟨?_, List.isChain_cons.2 ⟨fun y hy => ?_,
      List.isChain_append.2 ⟨(List.isChain_map _).2 hMchain, List.isChain_cons.2 ⟨hT.1, hT.2⟩,
        fun x hx y hy => ?_⟩⟩, fun x hx y hy => ?_⟩
    · rw [List.isChain_map, List.isChain_reverse]
      exact hT.2.imp fun _ _ h => Ne.symm h
    · rw [List.head?_append_of_ne_nil _ hM'ne, List.head?_map, Option.mem_map] at hy
      obtain ⟨m, hm, rfl⟩ := hy
      exact (hMhead m hm).symm
    · rw [List.getLast?_map, Option.mem_map] at hx
      obtain ⟨m, hm, rfl⟩ := hx
      rw [List.head?_cons, Option.mem_some] at hy
      exact hy ▸ hMlast m hm
    · rw [List.getLast?_map, List.getLast?_reverse, Option.mem_map] at hx
      obtain ⟨m, hm, rfl⟩ := hx
      rw [List.head?_cons, Option.mem_some] at hy
      exact hy ▸ (hT.1 m hm).symm
  · intro x hx
    have : (R ++ (⟨j, g⁻¹ * η j u⟩ :: (M' ++ ⟨j, η j v * g⟩ :: T))).getLast? =
        (⟨j, η j v * g⟩ :: T : List (Σ i, G i)).getLast? := by
      simp [List.getLast?_append, List.getLast?_cons]
    rw [this] at hx
    cases T with
    | nil =>
      rw [List.getLast?_singleton, Option.mem_some] at hx
      exact hx ▸ hlast ⟨j, g⟩ (by simp)
    | cons t T =>
      rw [List.getLast?_cons_cons] at hx
      exact hlast x (by rwa [List.getLast?_cons_cons])
  · rw [← h]
    have hR : listVal φ R = (listVal φ T)⁻¹ := prod_map_reverse_inv T
    simp only [listVal_append, listVal_cons, map_mul, map_inv, subMap_of, subMap_listVal, hR]
    simp [M', mul_assoc]

include hinj hφ in
/-- **Conjugacy into a factor inside a sub-amalgam.** -/
theorem exists_conj_mem_range_subMap (i₀ : ι) {X : Set (PushoutI φ)}
    (hX : ∀ x ∈ X, x ∈ (subMap hη).range) (c : PushoutI φ)
    (hc : ∀ x ∈ X, c⁻¹ * x * c ∈ (of (φ := φ) i₀).range) :
    ∃ (h : PushoutI φ') (i : ι), (i = i₀ ∨ ¬Surjective (η i)) ∧
      ∀ x ∈ X, (subMap hη h)⁻¹ * x * subMap hη h ∈ ((of (φ := φ) i).comp (η i)).range := by
  have hφ' := injective_of_subMap hη hφ
  suffices key : ∀ (n : ℕ) (L : List (Σ i, G i)), L.length = n →
      (∀ l ∈ L, l.2 ∉ (φ l.1).range) → (L.IsChain fun l l' => l.1 ≠ l'.1) →
      ∀ X : Set (PushoutI φ), (∀ x ∈ X, x ∈ (subMap hη).range) →
      (∀ x ∈ X, (listVal φ L)⁻¹ * x * listVal φ L ∈ (of (φ := φ) i₀).range) →
      ∃ (h : PushoutI φ') (i : ι), (i = i₀ ∨ ¬Surjective (η i)) ∧
        ∀ x ∈ X, (subMap hη h)⁻¹ * x * subMap hη h ∈ ((of (φ := φ) i).comp (η i)).range by
    by_cases hcB : c ∈ (base φ).range
    · obtain ⟨b, rfl⟩ := hcB
      refine key 0 [] rfl (by simp) List.isChain_nil X hX fun x hx => ?_
      have hb : base φ b ∈ (of (φ := φ) i₀).range := ⟨φ i₀ b, of_apply_eq_base φ i₀ b⟩
      simpa [listVal, mul_assoc] using mul_mem (mul_mem hb (hc x hx)) (inv_mem hb)
    obtain ⟨L, -, hout, hchain, rfl⟩ := exists_list_of_notMem_range hφ hcB
    exact key _ L rfl hout hchain X hX hc
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro L hn hout hchain X hX hc
  by_cases hlast : ∃ x ∈ L.getLast?, x.1 = i₀
  · -- the last letter is in the factor
    obtain ⟨⟨i, g⟩, hx, rfl⟩ := hlast
    obtain ⟨init, rfl⟩ : ∃ init, L = init ++ [⟨i, g⟩] := List.getLast?_eq_some_iff.1 hx
    refine ih init.length (by simp [← hn]) init rfl (fun l hl => hout l (List.mem_append_left _ hl))
      (List.isChain_append.1 hchain).1 X hX fun x hx' => ?_
    have hg : of (φ := φ) i g ∈ (of (φ := φ) i).range := ⟨g, rfl⟩
    have h := mul_mem (mul_mem hg (hc x hx')) (inv_mem hg)
    simpa [listVal_append, listVal, mul_assoc] using h
  push Not at hlast
  cases L with
  | nil =>
    refine ⟨1, i₀, Or.inl rfl, fun x hx => ?_⟩
    obtain ⟨z, rfl⟩ := hX x hx
    obtain ⟨a, ha⟩ := hc _ hx
    simp only [listVal, List.map_nil, List.prod_nil, inv_one, one_mul, mul_one] at ha
    by_cases hz : z ∈ (of (φ := φ') i₀).range
    · obtain ⟨w, rfl⟩ := hz
      exact ⟨w, by simp⟩
    obtain ⟨u, v, M, hMne, hMout, hMchain, -, hMlast, rfl⟩ :=
      exists_eq_mul_listVal_mul hφ' hz
    refine absurd ?_ (listVal_ne_of hφ (L := M.map fun l => ⟨l.1, η l.1 l.2⟩)
      (by simpa using hMne) ?_ ((List.isChain_map _).2 hMchain) (i := i₀) ?_
      ((η i₀ u)⁻¹ * a * (η i₀ v)⁻¹))
    · rw [map_mul, map_mul, ha, map_mul, map_mul, subMap_of, subMap_of, subMap_listVal]
      simp [mul_assoc]
    · intro l hl
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
      exact map_notMem_range hη hinj (hMout m hm)
    · intro y hy
      rw [List.getLast?_map, Option.mem_map] at hy
      obtain ⟨m, hm, rfl⟩ := hy
      exact hMlast m hm
  | cons l T =>
    obtain ⟨j, g⟩ := l
    by_cases hg : g ∈ (η j).range
    · -- the first letter lies in the sub-amalgam
      obtain ⟨g', rfl⟩ := hg
      obtain ⟨h, i, hi, hh⟩ := ih T.length (by simp [← hn]) T rfl
        (fun l hl => hout l (List.mem_cons_of_mem _ hl)) (List.isChain_cons.1 hchain).2
        ((fun x => (of j (η j g'))⁻¹ * x * of j (η j g')) '' X) (by
          rintro _ ⟨x, hx, rfl⟩
          have hm : of (φ := φ) j (η j g') ∈ (subMap hη).range := ⟨of j g', subMap_of hη j g'⟩
          exact mul_mem (mul_mem (inv_mem hm) (hX x hx)) hm) (by
          rintro _ ⟨x, hx, rfl⟩
          simpa [listVal_cons, mul_assoc] using hc x hx)
      refine ⟨of j g' * h, i, hi, fun x hx => ?_⟩
      simpa [mul_assoc] using hh _ ⟨x, hx, rfl⟩
    · refine ⟨1, j, Or.inr fun hs => hg (hs g), fun x hx => ?_⟩
      obtain ⟨z, rfl⟩ := hX x hx
      obtain ⟨a, ha⟩ := hc _ hx
      obtain ⟨w, rfl⟩ := mem_range_of_conj_mem hη hinj hφ hg hout hchain hlast ha.symm
      exact ⟨w, by simp⟩

include hinj hφ in
/-- When the other factors are whole, a set in the sub-amalgam conjugate into a factor is conjugate
in the sub-amalgam into its subgroup. -/
theorem exists_conj_mem_range_subMap_of_surjective (i₀ : ι)
    (hsurj : ∀ i, i ≠ i₀ → Surjective (η i)) {X : Set (PushoutI φ)}
    (hX : ∀ x ∈ X, x ∈ (subMap hη).range) (c : PushoutI φ)
    (hc : ∀ x ∈ X, c⁻¹ * x * c ∈ (of (φ := φ) i₀).range) :
    ∃ h : PushoutI φ',
      ∀ x ∈ X, (subMap hη h)⁻¹ * x * subMap hη h ∈ ((of (φ := φ) i₀).comp (η i₀)).range := by
  obtain ⟨h, i, hi, hh⟩ := exists_conj_mem_range_subMap hη hinj hφ i₀ hX c hc
  obtain rfl : i = i₀ := hi.elim id fun hns => by_contra fun hne => hns (hsurj i hne)
  exact ⟨h, hh⟩

end Monoid.PushoutI
