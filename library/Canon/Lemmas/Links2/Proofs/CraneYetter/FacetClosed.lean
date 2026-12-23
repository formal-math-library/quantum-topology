/-
Closed oriented families of 4-simplices are the closed oriented pseudomanifolds of dimension four.
-/
import Canon.Lemmas.Links2.Proofs.CraneYetter.FacetExchange
import Canon.Published2.Pseudomanifold.Oriented

/-!
# Closed oriented families of 4-simplices

The proofs describe an oriented triangulation by the family of the positive listings of its
4-simplices, and call the family closed (`CraneYetter.Bridge.Facets.IsClosed`) when each tetrahedron
has a simplex on either side.  The closed families are the official closed oriented pseudomanifolds
of dimension four.

## Main definitions and results

* `Published2.Links.FacetMove.toClosedOriented`: the pseudomanifold of a closed family.
* `Published2.Links.FacetMove.closedEquiv`: closed families are the same as closed oriented
  pseudomanifolds.
-/

open Finset CraneYetter.Bridge.Facets Geometry.SimplicialComplex
open Published2.Pseudomanifold

noncomputable section

namespace Published2.Links.FacetMove

variable {V : Type*} [DecidableEq V] {P : Finset (Fin 5 → V)}

/-- The complex of a family has finitely many faces. -/
theorem finite_facetComplex (P : Finset (Fin 5 → V)) : (facetComplex P).faces.Finite :=
  (P.biUnion fun t => (univ.image t).powerset).finite_toSet.subset fun s hs => by
    obtain ⟨-, t, ht, hst⟩ := hs
    exact mem_coe.2 (mem_biUnion.2 ⟨t, ht, mem_powerset.2 hst⟩)

/-- A set of four vertices is listed by a quadruple. -/
theorem exists_listing {n : ℕ} {r : Finset V} (h : r.card = n) :
    ∃ q : Fin n → V, Function.Injective q ∧ univ.image q = r := by
  let e := r.equivFinOfCardEq h
  refine ⟨fun k => e.symm k, Subtype.val_injective.comp e.symm.injective, ?_⟩
  ext x
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨k, hk⟩ => hk ▸ (e.symm k).2, fun hx => ⟨e ⟨x, hx⟩, by simp⟩⟩

/-- A set with one vertex more is obtained by adding a vertex. -/
theorem exists_insert_eq {r s : Finset V} (h : r ⊆ s) (hs : s.card = r.card + 1) :
    ∃ a ∉ r, insert a r = s := by
  obtain ⟨a, ha, har⟩ := exists_mem_notMem_of_card_lt_card (s := r) (t := s) (by omega)
  exact ⟨a, har, eq_of_subset_of_card_le (insert_subset ha h)
    (by rw [card_insert_of_notMem har, hs])⟩

/-- The vertices listed by a quintuple. -/
theorem image_cons (a : V) (q : Fin 4 → V) :
    univ.image (Fin.cons a q : Fin 5 → V) = insert a (univ.image q) := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ, Fin.cons_zero,
    Fin.cons_succ, eq_comm]

/-- A closed family is a pseudomanifold: each tetrahedron lies in exactly two 4-simplices. -/
theorem isPseudomanifold_facetComplex (hP : IsClosed P) : IsPseudomanifold (facetComplex P) 4 where
  isPure s hs := by
    obtain ⟨-, t, ht, hst⟩ := hs
    exact ⟨univ.image t, ⟨⟨univ_nonempty.image t, t, ht, subset_rfl⟩, by
      rw [card_image_of_injective _ (hP.injective t ht)]; simp⟩, hst⟩
  ncard_facets r hr := by
    obtain ⟨⟨s, ⟨⟨-, t, ht, hst⟩, -⟩, hrs⟩, hcard⟩ := hr
    obtain ⟨a, har, hat⟩ := exists_insert_eq (hrs.trans hst) (by
      rw [card_image_of_injective _ (hP.injective t ht), hcard]; simp)
    -- the tetrahedron, listed in an order that the first simplex gives it
    obtain ⟨q, hq, hqr, haq⟩ : ∃ q : Fin 4 → V, Function.Injective q ∧ univ.image q = r ∧
        Fin.cons a q ∈ P := by
      obtain ⟨q, hq, rfl⟩ := exists_listing hcard
      have hinj : Function.Injective (Fin.cons a q : Fin 5 → V) :=
        Fin.cons_injective_iff.2 ⟨by simpa using har, hq⟩
      have hface : univ.image (Fin.cons a q : Fin 5 → V) ∈ (facetComplex P).faces := by
        rw [image_cons, hat]
        exact ⟨univ_nonempty.image t, t, ht, subset_rfl⟩
      by_cases h : Fin.cons a q ∈ P
      · exact ⟨q, hq, rfl, h⟩
      · exact ⟨q ∘ Equiv.swap 0 1, hq.comp (Equiv.injective _), by
          rw [← image_image, image_univ_equiv], (cons_swap_mem_iff hP hinj hface).2 h⟩
    subst hqr
    have hinj : ∀ {b}, b ∉ univ.image q → Function.Injective (Fin.cons b q : Fin 5 → V) :=
      fun hb => Fin.cons_injective_iff.2 ⟨by simpa using hb, hq⟩
    have hface : ∀ {u}, u ∈ P → univ.image u ∈ (facetComplex P).faces := fun {u} hu =>
      ⟨univ_nonempty.image u, u, hu, subset_rfl⟩
    obtain ⟨v, hv, huniq⟩ := hP.existsUnique_opposite _ haq
    rw [Fin.tail_cons] at hv huniq
    have hswap : univ.image (q ∘ Equiv.swap 0 1) = univ.image q := by
      rw [← image_image, image_univ_equiv]
    have hvr : v ∉ univ.image q := by
      have h := (Fin.cons_injective_iff.1 (hP.injective _ hv)).1
      simpa using h
    have hav : a ≠ v := by
      rintro rfl
      exact (cons_swap_mem_iff hP (hinj har) (hface haq)).1 hv haq
    have hvq : insert v (univ.image q) ∈ (facetComplex P).faces := by
      rw [← hswap, ← image_cons]
      exact hface hv
    refine Set.ncard_eq_two.2 ⟨insert a (univ.image q), insert v (univ.image q), fun h => ?_, ?_⟩
    · exact hav ((mem_insert.1 (h ▸ mem_insert_self a _)).resolve_right har)
    · ext s
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hs, hs5⟩, hrs⟩
        obtain ⟨b, hb, rfl⟩ := exists_insert_eq hrs (by rw [hs5, hcard])
        by_cases hab : a = b
        · exact Or.inl (hab ▸ rfl)
        rw [← image_cons] at hs
        have hbq := (cons_mem_iff hP hab (hinj har) (hface haq) (hinj hb) hs).1 haq
        exact Or.inr (huniq b ((cons_swap_mem_iff hP (hinj hb) hs).2 hbq) ▸ rfl)
      · rintro (rfl | rfl)
        · exact ⟨⟨image_cons a q ▸ hface haq, by rw [card_insert_of_notMem har, hcard]⟩,
            subset_insert _ _⟩
        · exact ⟨⟨hvq, by rw [card_insert_of_notMem hvr, hcard]⟩, subset_insert _ _⟩

/-- The closed oriented pseudomanifold of a closed family. -/
def toClosedOriented (hP : IsClosed P) : ClosedOriented V 4 where
  complex := facetComplex P
  finite := finite_facetComplex P
  isPseudomanifold := isPseudomanifold_facetComplex hP
  orientation := orientation hP

variable (X : ClosedOriented V 4)

/-- The positive listings of the 4-simplices of a closed oriented pseudomanifold. -/
def positive : Finset (Fin 5 → V) :=
  Set.Finite.toFinset (s := {t : Fin 5 → V |
      X.orientation.toFun (fun k => Finsupp.single (t k) (1 : ℝ)) = 1}) <| by
    refine (Set.Finite.pi' fun _ => X.finite.biUnion fun s _ => s.finite_toSet).subset ?_
    intro t ht k
    have h : X.complex.realization.IsOrderedFace fun k => Finsupp.single (t k) (1 : ℝ) := by
      by_contra h
      have h' := X.orientation.toFun_eq_zero _ h
      rw [Set.mem_ofPred_eq] at ht
      omega
    exact Set.mem_biUnion (isOrderedFace_single_iff.1 h).2 (mem_image_of_mem t (mem_univ k))

variable {X}

/-- The members of the family are the listings of positive sign. -/
theorem mem_positive {t : Fin 5 → V} :
    t ∈ positive X ↔ X.orientation.toFun (fun k => Finsupp.single (t k) (1 : ℝ)) = 1 :=
  Set.Finite.mem_toFinset _

/-- The members of the family list simplices. -/
theorem isOrderedFace_of_mem_positive {t : Fin 5 → V} (h : t ∈ positive X) :
    Function.Injective t ∧ univ.image t ∈ X.complex.faces := by
  refine isOrderedFace_single_iff.1 (by_contra fun h' => ?_)
  have h₀ := X.orientation.toFun_eq_zero _ h'
  rw [mem_positive, h₀] at h
  exact zero_ne_one h

/-- Reordering a listing multiplies its sign by the sign of the permutation. -/
theorem toFun_comp (t : Fin 5 → V) (e : Equiv.Perm (Fin 5)) :
    X.orientation.toFun (fun k => Finsupp.single ((t ∘ e) k) (1 : ℝ)) =
      Equiv.Perm.sign e * X.orientation.toFun (fun k => Finsupp.single (t k) (1 : ℝ)) :=
  X.orientation.toFun_comp_perm (fun k => Finsupp.single (t k) (1 : ℝ)) e

/-- Two simplices at one tetrahedron induce opposite orientations on it. -/
theorem toFun_cons {a b : V} (hab : a ≠ b) {q : Fin 4 → V}
    (ha : Function.Injective (Fin.cons a q : Fin 5 → V))
    (ha' : univ.image (Fin.cons a q : Fin 5 → V) ∈ X.complex.faces)
    (hb : Function.Injective (Fin.cons b q : Fin 5 → V))
    (hb' : univ.image (Fin.cons b q : Fin 5 → V) ∈ X.complex.faces) :
    X.orientation.toFun (fun k => Finsupp.single ((Fin.cons a q : Fin 5 → V) k) (1 : ℝ)) =
      -X.orientation.toFun fun k => Finsupp.single ((Fin.cons b q : Fin 5 → V) k) (1 : ℝ) := by
  have hc : ∀ c : V, (fun k => Finsupp.single ((Fin.cons c q : Fin 5 → V) k) (1 : ℝ)) =
      Fin.cons (Finsupp.single c 1) fun k => Finsupp.single (q k) (1 : ℝ) :=
    fun c => funext (Fin.cases rfl fun _ => rfl)
  have h₁ := isOrderedFace_single_iff.2 ⟨ha, ha'⟩
  have h₂ := isOrderedFace_single_iff.2 ⟨hb, hb'⟩
  rw [hc] at h₁ h₂ ⊢
  rw [hc]
  refine X.orientation.opposite _ _ _ (fun h => hab (single_one_injective h)) ?_ h₁ h₂
  refine X.complex.realization.down_closed h₁.2 ?_ (univ_nonempty.image _)
  exact fun x hx => by
    obtain ⟨k, -, rfl⟩ := mem_image.1 hx
    exact mem_image.2 ⟨k.succ, mem_univ _, rfl⟩

/-- The positive listings of a closed oriented pseudomanifold are a closed family. -/
theorem isClosed_positive (X : ClosedOriented V 4) : IsClosed (positive X) where
  injective t ht := (isOrderedFace_of_mem_positive ht).1
  comp_mem t ht e he := by
    rw [mem_positive] at ht ⊢
    rw [toFun_comp, ht, he]
    rfl
  comp_notMem t ht e he := by
    rw [mem_positive] at ht ⊢
    rw [toFun_comp, ht, he]
    decide
  existsUnique_opposite t ht := by
    obtain ⟨hinj, hface⟩ := isOrderedFace_of_mem_positive ht
    obtain ⟨a, q, rfl⟩ : ∃ a q, (Fin.cons a q : Fin 5 → V) = t :=
      ⟨t 0, Fin.tail t, Fin.cons_self_tail t⟩
    rw [Fin.tail_cons]
    obtain ⟨har, hq⟩ := Fin.cons_injective_iff.1 hinj
    have hswap : ∀ b, univ.image (Fin.cons b (q ∘ Equiv.swap 0 1) : Fin 5 → V) =
        insert b (univ.image q) := fun b => by
      rw [image_cons, ← image_image, image_univ_equiv]
    have hsign : ∀ b, X.orientation.toFun (fun k =>
        Finsupp.single ((Fin.cons b (q ∘ Equiv.swap 0 1) : Fin 5 → V) k) (1 : ℝ)) =
        -X.orientation.toFun fun k => Finsupp.single ((Fin.cons b q : Fin 5 → V) k) (1 : ℝ) :=
      fun b => by
        rw [← cons_comp_swap, toFun_comp, Equiv.Perm.sign_swap (by decide)]
        simp
    -- the other simplex at the tetrahedron
    have hr : (univ.image q).card = 4 := by rw [card_image_of_injective _ hq]; simp
    have hmem : ∀ {b}, b ∉ univ.image q → insert b (univ.image q) ∈ X.complex.faces →
        insert b (univ.image q) ∈ {s ∈ PureComplex.facets X.complex 4 | univ.image q ⊆ s} :=
      fun {b} hb hb' => ⟨⟨hb', by rw [card_insert_of_notMem hb, hr]⟩, subset_insert _ _⟩
    have har' : a ∉ univ.image q := by simpa using har
    have ha := hmem har' (image_cons a q ▸ hface)
    obtain ⟨s, hs, hsa, huniq⟩ : ∃ s ∈ {s ∈ PureComplex.facets X.complex 4 | univ.image q ⊆ s},
        s ≠ insert a (univ.image q) ∧
          ∀ u ∈ {s ∈ PureComplex.facets X.complex 4 | univ.image q ⊆ s},
            u = insert a (univ.image q) ∨ u = s := by
      obtain ⟨x, y, hxy, h⟩ := Set.ncard_eq_two.1 (X.isPseudomanifold.ncard_facets _ ⟨⟨_, ha⟩, hr⟩)
      rw [h] at ha ⊢
      rcases ha with ha | ha
      · exact ⟨y, Or.inr rfl, fun h => hxy (ha.symm.trans h.symm), fun u hu => ha ▸ hu⟩
      · exact ⟨x, Or.inl rfl, fun h => hxy (h.trans ha), fun u hu => ha ▸ hu.symm⟩
    obtain ⟨v, hv, rfl⟩ := exists_insert_eq hs.2 (by rw [hs.1.2, hr])
    have hav : a ≠ v := fun h => hsa (h ▸ rfl)
    have hvinj : Function.Injective (Fin.cons v q : Fin 5 → V) :=
      Fin.cons_injective_iff.2 ⟨by simpa using hv, hq⟩
    rw [mem_positive] at ht
    refine ⟨v, ?_, fun y hy => ?_⟩
    · refine mem_positive.2 ?_
      rw [hsign, ← toFun_cons hav hinj hface hvinj (image_cons v q ▸ hs.1.1), ht]
    · obtain ⟨hyinj, hyface⟩ := isOrderedFace_of_mem_positive hy
      have hyr : y ∉ univ.image q := by
        simpa using (Fin.cons_injective_iff.1 hyinj).1
      rcases huniq _ (hmem hyr (hswap y ▸ hyface)) with h | h
      · obtain rfl : y = a := (mem_insert.1 (h ▸ mem_insert_self y _)).resolve_right hyr
        have hy' := mem_positive.1 hy
        rw [hsign, ht] at hy'
        omega
      · exact (mem_insert.1 (h ▸ mem_insert_self y _)).resolve_right hyr

/-- Two closed oriented pseudomanifolds with the same complex and the same signs are equal. -/
theorem closedOriented_ext {n : ℕ} {X Y : ClosedOriented V n} (h : X.complex = Y.complex)
    (h' : X.orientation.toFun = Y.orientation.toFun) : X = Y := by
  obtain ⟨K, _, _, ω⟩ := X
  obtain ⟨L, _, _, ω'⟩ := Y
  obtain rfl : K = L := h
  obtain rfl : ω = ω' := Orientation.ext h'
  rfl

/-- The complex of the positive listings of a pseudomanifold is the given one. -/
theorem facetComplex_positive (X : ClosedOriented V 4) :
    facetComplex (positive X) = X.complex := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨?_, fun hs => ?_⟩)
  · rintro ⟨hs, t, ht, hst⟩
    exact (X.complex.isRelLowerSet_faces (isOrderedFace_of_mem_positive ht).2).2 hst hs
  · refine ⟨(X.complex.isRelLowerSet_faces hs).1, ?_⟩
    obtain ⟨u, ⟨hu, hu5⟩, hsu⟩ := X.isPseudomanifold.isPure s hs
    obtain ⟨t, ht, rfl⟩ := exists_listing hu5
    rcases X.orientation.toFun_eq_one_or _ (isOrderedFace_single_iff.2 ⟨ht, hu⟩) with h | h
    · exact ⟨t, mem_positive.2 h, hsu⟩
    · refine ⟨t ∘ Equiv.swap 0 1, mem_positive.2 ?_, ?_⟩
      · rw [toFun_comp, h, Equiv.Perm.sign_swap (by decide)]
        rfl
      · rwa [← image_image, image_univ_equiv]

/-- Closed families of oriented 4-simplices are the same as the official closed oriented
pseudomanifolds of dimension four: the family of a pseudomanifold consists of the positive listings
of its 4-simplices. -/
def closedEquiv : {P : Finset (Fin 5 → V) // IsClosed P} ≃ ClosedOriented V 4 where
  toFun P := toClosedOriented P.2
  invFun X := ⟨positive X, isClosed_positive X⟩
  left_inv P := by
    refine Subtype.ext (Finset.ext fun t => mem_positive.trans ?_)
    change listingSign P.1 _ = 1 ↔ t ∈ P.1
    by_cases h : Function.Injective t ∧ univ.image t ∈ (facetComplex P.1).faces
    · rw [listingSign_single h.1 h.2]
      split_ifs with ht <;> simp [ht]
    · rw [listingSign_eq_zero P.2 fun h' => h (isOrderedFace_single_iff.1 h')]
      exact iff_of_false zero_ne_one fun ht =>
        h ⟨P.2.injective t ht, univ_nonempty.image t, t, ht, subset_rfl⟩
  right_inv X := by
    refine closedOriented_ext (facetComplex_positive X) (funext fun v => ?_)
    change listingSign (positive X) v = X.orientation.toFun v
    by_cases hv : X.complex.realization.IsOrderedFace v
    · obtain ⟨t, rfl⟩ := exists_single_eq hv
      obtain ⟨ht, hface⟩ := isOrderedFace_single_iff.1 hv
      rw [listingSign_single ht (by rwa [facetComplex_positive])]
      split_ifs with h
      · exact (mem_positive.1 h).symm
      · exact ((X.orientation.toFun_eq_one_or _ hv).resolve_left fun h' =>
          h (mem_positive.2 h')).symm
    · rw [X.orientation.toFun_eq_zero v hv,
        listingSign_eq_zero (isClosed_positive X) (by rwa [facetComplex_positive])]

end Published2.Links.FacetMove
