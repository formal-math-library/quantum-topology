/-
An elementary move applies to an oriented family when its complex supports the bistellar move.
-/
import Canon.Lemmas.Links2.Proofs.CraneYetter.FacetSides
import Canon.Published2.Bistellar.Move

/-!
# When a move of an oriented family of 4-simplices applies

The proofs say by `CraneYetter.Bridge.Facets.CanMove` that an elementary move applies to a family
of oriented 4-simplices.  The official notion is `Published2.Bistellar.Supports`, for simplicial
complexes.  The non-empty sets of vertices of the simplices of a family form a simplicial complex.
A move applies to a closed oriented family exactly when this complex supports the bistellar move
and the six vertices are in an order that fits the orientation.

## Main definitions and results

* `Published2.Links.FacetMove.facetComplex`: the simplicial complex of a family.
* `Published2.Links.FacetMove.canMove_iff`: when an elementary move applies.
* `Published2.Links.FacetMove.supports_iff_exists_canMove`: the bistellar moves that the complex
  supports.
-/

open Finset CraneYetter.Bridge CraneYetter.Bridge.Facets Published2.Bistellar
open Published2.Links.FacetSides

namespace Published2.Links.FacetMove

variable {V : Type*} [DecidableEq V]

/-- The simplicial complex of a family of 4-simplices: its faces are the non-empty sets of vertices
of one simplex of the family. -/
def facetComplex (P : Finset (Fin 5 → V)) : PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ t ∈ P, s ⊆ univ.image t}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hu hne => ⟨hne, hs.2.imp fun _ ht => ⟨ht.1, hu.trans ht.2⟩⟩⟩

/-- The faces of the complex of a family. -/
theorem mem_facetComplex {P : Finset (Fin 5 → V)} {s : Finset V} :
    s ∈ (facetComplex P).faces ↔ s.Nonempty ∧ ∃ t ∈ P, s ⊆ univ.image t := Iff.rfl

variable {P : Finset (Fin 5 → V)} {w : Fin 6 → V} {S : Finset (Fin 6)}

/-- A simplex of the complex with five vertices is the vertex set of a simplex of the family. -/
theorem exists_image_eq {s : Finset V} (h : s ∈ (facetComplex P).faces) (hs : 5 ≤ s.card) :
    ∃ t ∈ P, univ.image t = s := by
  obtain ⟨-, t, ht, hst⟩ := h
  exact ⟨t, ht, (eq_of_subset_of_card_le hst (card_image_le.trans (by simpa using hs))).symm⟩

/-- The vertices of the facet that an ordering of all six vertices lists after the opposite
vertex. -/
theorem image_comp_succ (hw : Function.Injective w) (f : Equiv.Perm (Fin 6)) :
    univ.image (w ∘ f ∘ Fin.succ) = (univ.image w).erase (w (f 0)) := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_erase, Function.comp_apply]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun h => Fin.succ_ne_zero a (f.injective (hw h)), _, rfl⟩
  · rintro ⟨hx, b, rfl⟩
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq.2 fun h : f.symm b = 0 => hx (by simp [← h])
    exact ⟨a, by simp [ha]⟩

/-- A listing of a facet of the simplex comes from an ordering of all six vertices. -/
theorem exists_perm_of_image_eq {t : Fin 5 → V} (ht : Function.Injective t) {i : Fin 6}
    (h : univ.image t = (univ.image w).erase (w i)) :
    ∃ f : Equiv.Perm (Fin 6), f 0 = i ∧ w ∘ f ∘ Fin.succ = t := by
  have hmem : ∀ k, ∃ j, j ≠ i ∧ w j = t k := fun k => by
    have hk := mem_image_of_mem t (mem_univ k)
    rw [h, mem_erase, mem_image] at hk
    obtain ⟨hne, j, -, hj⟩ := hk
    exact ⟨j, fun hji => hne (hj ▸ hji ▸ rfl), hj⟩
  choose l hli hl using hmem
  have hinj : Function.Injective (Fin.cons i l : Fin 6 → Fin 6) := Fin.cons_injective_iff.2
    ⟨fun ⟨k, hk⟩ => hli k hk, fun a b hab => ht (by rw [← hl, ← hl, hab])⟩
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), rfl,
    funext fun k => by simp [hl]⟩

/-- There are orderings of six vertices of each sign that start with two given vertices. -/
theorem exists_perm_zero_one {a b : Fin 6} (hab : a ≠ b) (ε : ℤˣ) :
    ∃ h : Equiv.Perm (Fin 6), h 0 = a ∧ h 1 = b ∧ Equiv.Perm.sign h = ε := by
  let x := Equiv.swap 0 a b
  have hx : x ≠ 0 := fun h =>
    hab ((Equiv.swap_apply_eq_iff.1 h).trans (Equiv.swap_apply_left 0 a)).symm
  let h : Equiv.Perm (Fin 6) := Equiv.swap 0 a * Equiv.swap 1 x
  have h0 : h 0 = a := by simp [h, Equiv.swap_apply_of_ne_of_ne zero_ne_one hx.symm]
  have h1 : h 1 = b := by simp [h, x]
  by_cases hε : Equiv.Perm.sign h = ε
  · exact ⟨h, h0, h1, hε⟩
  · refine ⟨h * Equiv.swap 2 3, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), h0]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), h1]
    · rw [map_mul, Equiv.Perm.sign_swap (by decide), mul_neg, mul_one]
      exact (Int.units_ne_iff_eq_neg.1 (Ne.symm hε)).symm

/-- The vertices at the positions in `S` and those at the other positions are all vertices. -/
theorem image_union_image_compl : S.image w ∪ Sᶜ.image w = univ.image w := by
  rw [← image_union, union_compl]

/-- The complex of a family in which facets of a 5-simplex are exchanged for the others supports the
bistellar move. -/
theorem supports_of_exchange {Q : Finset (Fin 5 → V)} {σ σ' : Fin 6 → ℤˣ}
    (h : Exchange P Q w S σ σ') : Supports (facetComplex P) 4 (S.image w) (Sᶜ.image w) := by
  have hsub : ∀ {i : Fin 6} {T : Finset (Fin 6)}, i ∉ T → T.image w ⊆ (univ.image w).erase (w i) :=
    fun {i T} hi => subset_erase.2 ⟨image_subset_image (subset_univ _), fun hx => by
      obtain ⟨j, hj, hji⟩ := mem_image.1 hx
      exact hi (h.injective hji ▸ hj)⟩
  -- the facets to be removed are faces
  have hface : ∀ {i : Fin 6}, i ∈ Sᶜ → ∃ t ∈ P, univ.image t = (univ.image w).erase (w i) :=
    fun {i} hi => by
      obtain ⟨j, hj⟩ := exists_ne i
      obtain ⟨f, rfl, -, hs⟩ := exists_perm_zero_one hj.symm ((-1) ^ (i : ℕ) * σ i)
      exact ⟨_, h.left_subset ((mem_side_iff _ _ _).2 ⟨f, hi, hs, rfl⟩),
        image_comp_succ h.injective f⟩
  -- no simplex of the family goes through all vertices outside `S`
  have hrange : ∀ t ∈ P, ∃ i ∈ Sᶜ, w i ∉ Set.range t := fun t ht => by
    by_contra! hn
    by_cases hs : t ∈ side w Sᶜ σ
    · obtain ⟨i, hi, hit⟩ := exists_notMem_range h.injective hs
      exact hit (hn i hi)
    · have hQ := h.sdiff_eq ▸ mem_sdiff.2 ⟨ht, hs⟩
      exact (mem_sdiff.1 hQ).2 (h.mem_right t (mem_sdiff.1 hQ).1 hn)
  refine ⟨⟨?_, h.nonempty_compl.image _, ?_, ?_, fun t ht hdt => ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := h.nonempty_compl
    obtain ⟨t, ht, hti⟩ := hface hi
    exact ⟨h.nonempty.image _, t, ht, hti ▸ hsub (mem_compl.1 hi)⟩
  · exact (disjoint_image h.injective).2 disjoint_compl_right
  · rintro ⟨-, t, ht, hst⟩
    obtain ⟨i, hi, hit⟩ := hrange t ht
    exact hit (by simpa using hst (mem_image_of_mem w hi))
  · constructor
    · rintro ⟨-, u, hu, hsu⟩
      obtain ⟨f, hf, -, rfl⟩ := (mem_side_iff _ _ _).1 (h.mem_left u hu fun i hi => by
        simpa using hsu (mem_union_left _ (mem_image_of_mem w hi)))
      rw [image_comp_succ h.injective] at hsu
      have htU := union_subset_iff.1 hsu
      refine ⟨fun x hx => ?_, fun hb => notMem_erase _ _ (htU.2 (hb (mem_image_of_mem w hf)))⟩
      have hxU := (erase_subset _ _) (htU.2 hx)
      rw [← image_union_image_compl (S := S)] at hxU
      exact (mem_union.1 hxU).resolve_left fun hxA => disjoint_left.1 hdt hxA hx
    · intro hts
      obtain ⟨x, hx, hxt⟩ := exists_of_ssubset hts
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      obtain ⟨u, hu, hui⟩ := hface hi
      refine ⟨ht.mono subset_union_right, u, hu, hui ▸ union_subset (hsub (mem_compl.1 hi)) ?_⟩
      exact subset_erase.2 ⟨hts.subset.trans (image_subset_image (subset_univ _)), hxt⟩
  · rw [card_image_of_injective _ h.injective, card_image_of_injective _ h.injective,
      card_add_card_compl, Fintype.card_fin]

/-- The complex of a family to which a move applies supports the bistellar move. -/
theorem supports_of_canMove (h : CanMove P w S) :
    Supports (facetComplex P) 4 (S.image w) (Sᶜ.image w) := supports_of_exchange h.exchange

section Closed

variable (hP : IsClosed P)
include hP

omit [DecidableEq V] in
/-- In a closed family two simplices at one tetrahedron induce opposite orientations on it. -/
theorem cons_swap_mem {a b : V} (hab : a ≠ b) {q : Fin 4 → V}
    (ha : Fin.cons a q ∈ P) (hb : Fin.cons b q ∈ P ∨ Fin.cons b (q ∘ Equiv.swap 0 1) ∈ P) :
    Fin.cons b (q ∘ Equiv.swap 0 1) ∈ P := by
  refine hb.resolve_left fun hb => hab ?_
  obtain ⟨v, hv, -⟩ := hP.existsUnique_opposite _ ha
  obtain ⟨u, -, hu⟩ := hP.existsUnique_opposite _ hv
  have hq : Fin.tail (Fin.cons v (Fin.tail (Fin.cons a q : Fin 5 → V) ∘ Equiv.swap 0 1) :
      Fin 5 → V) ∘ Equiv.swap 0 1 = q := by
    funext l
    simp
  rw [hq] at hu
  exact (hu a ha).trans (hu b hb).symm

omit [DecidableEq V] in
/-- In a closed family the orderings of a simplex that belong to the family are those of one
sign. -/
theorem comp_mem_iff_of_mem {t : Fin 5 → V} (ht : t ∈ P) (e : Equiv.Perm (Fin 5)) :
    t ∘ e ∈ P ↔ Equiv.Perm.sign e = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h
  · exact iff_of_true (hP.comp_mem _ ht _ h) h
  · exact iff_of_false (hP.comp_notMem _ ht _ h) (by rw [h]; decide)

omit [DecidableEq V] in
/-- The same for the facet opposite to one of six vertices, listed by orderings of all of them. -/
theorem comp_succ_mem_iff_of_eq {f g : Equiv.Perm (Fin 6)} (hg : w ∘ g ∘ Fin.succ ∈ P)
    (hfg : f 0 = g 0) :
    w ∘ f ∘ Fin.succ ∈ P ↔ Equiv.Perm.sign f = Equiv.Perm.sign g := by
  obtain ⟨e, he, hs⟩ := exists_succAbove_comp_eq (g⁻¹ * f)
  have h0 : (g⁻¹ * f) 0 = 0 := by simp [hfg]
  rw [h0] at he hs
  have hf : w ∘ f ∘ Fin.succ = (w ∘ g ∘ Fin.succ) ∘ e := funext fun k => by
    have h := congrArg g (congrFun he k)
    simp only [Function.comp_apply, Fin.succAbove_zero] at h ⊢
    rw [← h, ← Equiv.Perm.mul_apply, mul_inv_cancel_left]
  rw [Fin.val_zero, pow_zero, one_mul, map_mul, map_inv] at hs
  rw [hf, comp_mem_iff_of_mem hP hg, ← hs, inv_mul_eq_one, eq_comm]

/-- In a closed family the facets of one 5-simplex are oriented as in its boundary: of all
orderings of the six vertices those of one sign list facets of the family after the opposite
vertex. -/
theorem comp_succ_mem_iff {f g : Equiv.Perm (Fin 6)} (hw : Function.Injective w)
    (hg : w ∘ g ∘ Fin.succ ∈ P) (hf : univ.image (w ∘ f ∘ Fin.succ) ∈ (facetComplex P).faces) :
    w ∘ f ∘ Fin.succ ∈ P ↔ Equiv.Perm.sign f = Equiv.Perm.sign g := by
  by_cases hfg : f 0 = g 0
  · exact comp_succ_mem_iff_of_eq hP hg hfg
  -- an ordering that starts with the two opposite vertices, and those with the two exchanged
  obtain ⟨h, h0, h1, hs⟩ := exists_perm_zero_one (Ne.symm hfg) (Equiv.Perm.sign g)
  let h' : Equiv.Perm (Fin 6) := h * Equiv.swap 0 1
  let h'' : Equiv.Perm (Fin 6) := h' * Equiv.swap 2 3
  have h0' : h' 0 = f 0 := by simp [h', h1]
  have h0'' : h'' 0 = f 0 := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), h0']
  have hs' : Equiv.Perm.sign h' = -Equiv.Perm.sign g := by simp [h', hs]
  have hs'' : Equiv.Perm.sign h'' = Equiv.Perm.sign g := by
    rw [map_mul, hs', Equiv.Perm.sign_swap (by decide), neg_mul_neg, mul_one]
  let q : Fin 4 → V := fun k => w (h k.succ.succ)
  have hq : w ∘ h ∘ Fin.succ = Fin.cons (w (f 0)) q := by
    funext l
    refine Fin.cases ?_ (fun l => ?_) l <;> simp [q, h1]
  have hq' : w ∘ h' ∘ Fin.succ = Fin.cons (w (g 0)) q := by
    funext l
    rw [← h0]
    fin_cases l <;> rfl
  have hq'' : w ∘ h'' ∘ Fin.succ = Fin.cons (w (g 0)) (q ∘ Equiv.swap 0 1) := by
    funext l
    rw [← h0]
    fin_cases l <;> rfl
  have hmem : Fin.cons (w (f 0)) q ∈ P := hq ▸ (comp_succ_mem_iff_of_eq hP hg h0).2 hs
  obtain ⟨t, ht, hti⟩ := exists_image_eq hf (by
    rw [image_comp_succ hw, card_erase_of_mem (mem_image_of_mem w (mem_univ _)),
      card_image_of_injective _ hw]; simp)
  rw [image_comp_succ hw] at hti
  obtain ⟨u, hu, rfl⟩ := exists_perm_of_image_eq (hP.injective _ ht) hti
  have hor : Fin.cons (w (g 0)) q ∈ P ∨ Fin.cons (w (g 0)) (q ∘ Equiv.swap 0 1) ∈ P := by
    rw [← hq', ← hq'', comp_succ_mem_iff_of_eq hP ht (h0'.trans hu.symm),
      comp_succ_mem_iff_of_eq hP ht (h0''.trans hu.symm), hs', hs'']
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign u) with h' | h' <;> simp [h, h']
  rw [comp_succ_mem_iff_of_eq hP (hq'' ▸ cons_swap_mem hP (fun h => hfg (hw h)) hmem hor)
    h0''.symm, hs'']

omit hP in
/-- The facets that a bistellar move removes are simplices. -/
theorem image_comp_succ_mem {K : PreAbstractSimplicialComplex V} (hw : Function.Injective w)
    (hs : Supports K 4 (S.image w) (Sᶜ.image w)) {f : Equiv.Perm (Fin 6)} (hf : f 0 ∉ S) :
    univ.image (w ∘ f ∘ Fin.succ) ∈ K.faces := by
  obtain ⟨⟨hA, -, hd, -, hl⟩, -⟩ := hs
  have hfB : w (f 0) ∈ Sᶜ.image w := mem_image_of_mem w (mem_compl.2 hf)
  rw [image_comp_succ hw, ← image_union_image_compl (S := S), erase_union_distrib,
    erase_eq_of_notMem (disjoint_right.1 hd hfB)]
  rcases ((Sᶜ.image w).erase (w (f 0))).eq_empty_or_nonempty with he | hne
  · rwa [he, union_empty]
  · exact (hl _ hne (hd.mono_right (erase_subset _ _))).2 (erase_ssubset hfB)

/-- If the complex of a closed oriented family supports the bistellar move along six vertices, and
one facet of their simplex is listed by the family, then the simplices of the family through the
vertices at `S` are the facets opposite to the others, listed by the orderings of the same sign. -/
theorem mem_and_subset_iff (hw : Function.Injective w)
    (hs : Supports (facetComplex P) 4 (S.image w) (Sᶜ.image w)) {g : Equiv.Perm (Fin 6)}
    (hg : w ∘ g ∘ Fin.succ ∈ P) {t : Fin 5 → V} :
    t ∈ P ∧ S.image w ⊆ univ.image t ↔ ∃ f : Equiv.Perm (Fin 6), f 0 ∉ S ∧
      Equiv.Perm.sign f = Equiv.Perm.sign g ∧ w ∘ f ∘ Fin.succ = t := by
  have key : ∀ f : Equiv.Perm (Fin 6), f 0 ∉ S →
      (w ∘ f ∘ Fin.succ ∈ P ↔ Equiv.Perm.sign f = Equiv.Perm.sign g) := fun f hf =>
    comp_succ_mem_iff hP hw hg (image_comp_succ_mem hw hs hf)
  obtain ⟨⟨hA, hB, hd, -, hl⟩, -⟩ := hs
  constructor
  · rintro ⟨ht, hAt⟩
    have hr : univ.image t \ S.image w ⊂ Sᶜ.image w := by
      rcases (univ.image t \ S.image w).eq_empty_or_nonempty with he | hne
      · rw [he]
        exact empty_ssubset.2 hB
      · refine (hl _ hne disjoint_sdiff).1 ?_
        rw [union_sdiff_of_subset hAt]
        exact ⟨hA.1.mono hAt, t, ht, subset_rfl⟩
    obtain ⟨b, hb, hbt⟩ := exists_of_ssubset hr
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
    have hti : univ.image t = (univ.image w).erase (w i) := by
      refine eq_of_subset_of_card_le (fun x hx => mem_erase.2 ⟨?_, ?_⟩) ?_
      · rintro rfl
        exact hbt (mem_sdiff.2 ⟨hx, disjoint_right.1 hd hb⟩)
      · rw [← image_union_image_compl (S := S)]
        by_cases hxA : x ∈ S.image w
        · exact mem_union_left _ hxA
        · exact mem_union_right _ (hr.subset (mem_sdiff.2 ⟨hx, hxA⟩))
      · rw [card_erase_of_mem (mem_image_of_mem w (mem_univ i)), card_image_of_injective _ hw,
          card_image_of_injective _ (hP.injective _ ht)]
        simp
    obtain ⟨f, rfl, rfl⟩ := exists_perm_of_image_eq (hP.injective _ ht) hti
    exact ⟨f, mem_compl.1 hi, (key f (mem_compl.1 hi)).1 ht, rfl⟩
  · rintro ⟨f, hf, hfg, rfl⟩
    refine ⟨(key f hf).2 hfg, ?_⟩
    rw [image_comp_succ hw]
    refine subset_erase.2 ⟨image_subset_image (subset_univ _), fun hx => ?_⟩
    obtain ⟨j, hj, hji⟩ := mem_image.1 hx
    exact hf (hw hji ▸ hj)

/-- **When an elementary move applies** to a closed oriented family: when the six vertices are
different, the complex of the family supports the bistellar move, and the order of the vertices
fits the orientation, so that one of the simplices to be removed belongs to the family. -/
theorem canMove_iff : CanMove P w S ↔ Function.Injective w ∧
    Supports (facetComplex P) 4 (S.image w) (Sᶜ.image w) ∧ (oldSide w S ∩ P).Nonempty := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h.nonempty_compl
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨f, hf, -, hs⟩ := exists_perm_zero_one hj.symm (-1)
    have ht := (mem_oldSide_iff (w := w)).2 ⟨f, hf ▸ mem_compl.1 hi, hs, rfl⟩
    exact ⟨h.injective, supports_of_canMove h, _, mem_inter.2 ⟨ht, h.oldSide_subset ht⟩⟩
  rintro ⟨hw, hs, t₀, ht₀⟩
  obtain ⟨ht₀, htP⟩ := mem_inter.1 ht₀
  obtain ⟨g, -, hgs, rfl⟩ := mem_oldSide_iff.1 ht₀
  have key : ∀ t, t ∈ P ∧ S.image w ⊆ univ.image t ↔ t ∈ oldSide w S := fun t => by
    rw [mem_and_subset_iff hP hw hs htP, mem_oldSide_iff, hgs]
  obtain ⟨⟨hA, hB, -, hBn, -⟩, -⟩ := hs
  refine ⟨hw, image_nonempty.1 hA.1, image_nonempty.1 hB, fun t ht => ((key t).2 ht).1,
    fun t ht htA => (key t).1 ⟨ht, fun x hx => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    simpa using htA i hi
  · obtain ⟨b, hb, hbt⟩ := not_subset.1 fun hs : Sᶜ.image w ⊆ univ.image t => hBn ⟨hB, t, ht, hs⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
    exact ⟨i, hi, by simpa using hbt⟩

/-- The complex of a closed oriented family supports a bistellar move exactly when an elementary
move with the same vertices applies to the family. -/
theorem supports_iff_exists_canMove {A B : Finset V} : Supports (facetComplex P) 4 A B ↔
    ∃ (w : Fin 6 → V) (S : Finset (Fin 6)), CanMove P w S ∧ S.image w = A ∧ Sᶜ.image w = B := by
  refine ⟨fun h => ?_, fun ⟨w, S, h, hA, hB⟩ => hA ▸ hB ▸ supports_of_canMove h⟩
  obtain ⟨⟨hA, ⟨b, hb⟩, hd, -, hl⟩, hc⟩ := id h
  have hbA : b ∉ A := disjoint_right.1 hd hb
  obtain ⟨t, ht, hti⟩ : ∃ t ∈ P, univ.image t = (A ∪ B).erase b := by
    refine exists_image_eq ?_ ?_
    · rw [erase_union_distrib, erase_eq_of_notMem hbA]
      rcases (B.erase b).eq_empty_or_nonempty with he | hne
      · rwa [he, union_empty]
      · exact (hl _ hne (hd.mono_right (erase_subset _ _))).2 (erase_ssubset hb)
    · rw [card_erase_of_mem (mem_union_right _ hb), card_union_of_disjoint hd, hc]
  let w : Fin 6 → V := Fin.cons b t ∘ Equiv.swap 0 1
  have hw : Function.Injective w := by
    refine (Fin.cons_injective_iff.2 ⟨?_, hP.injective _ ht⟩).comp (Equiv.injective _)
    rintro ⟨l, hl⟩
    exact notMem_erase b (A ∪ B) (hti ▸ hl ▸ mem_image_of_mem t (mem_univ l))
  have hwU : univ.image w = A ∪ B := by
    rw [← insert_erase (mem_union_right A hb), ← hti, ← image_image, image_univ_equiv]
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  let S : Finset (Fin 6) := univ.filter fun i => w i ∈ A
  have hSA : S.image w = A := by
    rw [← filter_image (p := (· ∈ A)), hwU, filter_mem_eq_inter, union_inter_cancel_left]
  have hSB : Sᶜ.image w = B := by
    rw [compl_filter, ← filter_image (p := (· ∉ A)), hwU, ← sdiff_eq_filter,
      union_sdiff_cancel_left hd]
  refine ⟨w, S, (canMove_iff hP).2 ⟨hw, hSA.symm ▸ hSB.symm ▸ h, t, mem_inter.2 ⟨?_, ht⟩⟩, hSA, hSB⟩
  refine mem_oldSide_iff.2 ⟨Equiv.swap 0 1, ?_, by simp, ?_⟩
  · simpa [S, w] using hbA
  · funext l
    simp [w]

end Closed

end Published2.Links.FacetMove
