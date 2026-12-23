/-
Exchanges of facets in closed oriented families are oriented bistellar moves.
-/
import Canon.Lemmas.Links2.Proofs.CraneYetter.FacetMove
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Published2.Bistellar.Oriented

/-!
# Exchanges of facets and oriented bistellar moves

The proofs say by `CraneYetter.Bridge.Facets.Exchange` that two families of oriented 4-simplices
differ in the facets of one 5-simplex.  The official notion is the oriented bistellar move
`Published2.Bistellar.IsOrientedMove` of oriented simplicial complexes.  A closed oriented family
orients its complex.  Two closed oriented families differ by an exchange exactly when their
oriented complexes differ by an oriented bistellar move, and then one family arises from the other
by an elementary move.

## Main definitions and results

* `Published2.Links.FacetMove.orientation`: the orientation that a closed oriented family gives.
* `Published2.Links.FacetMove.isOrientedMove_iff_exists_exchange`: exchanges are oriented moves.
* `Published2.Links.FacetMove.isOrientedMove_iff_exists_move`: they are elementary moves.
-/

open Finset CraneYetter.Bridge CraneYetter.Bridge.Facets Published2.Bistellar
open Geometry.SimplicialComplex Published2.Links.FacetSides

noncomputable section

namespace Published2.Links.FacetMove

variable {V : Type*} [DecidableEq V]

section Realization

variable {K : PreAbstractSimplicialComplex V} {n : ℕ}

/-- A tuple of basis vectors lists a simplex of the realisation exactly when the tuple of the
vertices lists a simplex of the complex. -/
theorem isOrderedFace_single_iff {t : Fin (n + 1) → V} :
    K.realization.IsOrderedFace (fun k => Finsupp.single (t k) (1 : ℝ)) ↔
      Function.Injective t ∧ univ.image t ∈ K.faces := by
  have himage : univ.image (fun k => Finsupp.single (t k) (1 : ℝ)) =
      (univ.image t).image fun i => Finsupp.single i (1 : ℝ) := by
    rw [image_image]
    rfl
  rw [IsOrderedFace, himage, image_single_mem_faces_onFinsupp]
  exact and_congr_left fun _ => single_one_injective.of_comp_iff t

/-- The listings of simplices of the realisation are tuples of basis vectors. -/
theorem exists_single_eq {v : Fin (n + 1) → V →₀ ℝ} (hv : K.realization.IsOrderedFace v) :
    ∃ t : Fin (n + 1) → V, (fun k => Finsupp.single (t k) (1 : ℝ)) = v := by
  obtain ⟨u, -, hu⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hv.2
  have hmem : ∀ k, ∃ x, Finsupp.single x (1 : ℝ) = v k := fun k => by
    have hk := mem_image_of_mem v (mem_univ k)
    rw [← hu, mem_image] at hk
    exact hk.imp fun x hx => hx.2
  choose t ht using hmem
  exact ⟨t, funext ht⟩

end Realization

variable {P Q : Finset (Fin 5 → V)} {w : Fin 6 → V} {S : Finset (Fin 6)}

/-- In a closed family an even reordering of a listing of a simplex belongs to the family exactly
when the listing does, and an odd one exactly when it does not. -/
theorem comp_mem_iff (hP : IsClosed P) {t : Fin 5 → V} (ht : Function.Injective t)
    (h : univ.image t ∈ (facetComplex P).faces) (e : Equiv.Perm (Fin 5)) :
    t ∘ e ∈ P ↔ (t ∈ P ↔ Equiv.Perm.sign e = 1) := by
  obtain ⟨u, hu, hut⟩ := exists_image_eq h (by rw [card_image_of_injective _ ht]; simp)
  have hmem : ∀ i, ∃ j, u j = t i := fun i => by
    have hi := mem_image_of_mem t (mem_univ i)
    rw [← hut] at hi
    simpa using hi
  choose l hl using hmem
  have hinj : Function.Injective l := fun i k hik => ht (by rw [← hl i, ← hl k, hik])
  obtain ⟨d, rfl⟩ : ∃ d : Equiv.Perm (Fin 5), u ∘ d = t :=
    ⟨Equiv.ofBijective l (Finite.injective_iff_bijective.1 hinj), funext hl⟩
  rw [Function.comp_assoc, ← Equiv.Perm.coe_mul, comp_mem_iff_of_mem hP hu,
    comp_mem_iff_of_mem hP hu, map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign d) with h | h <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h' | h' <;> simp [h, h']

open Classical in
/-- The sign of a listing of a simplex of the realisation: positive for the quintuples of the
family. -/
def listingSign (P : Finset (Fin 5 → V)) (v : Fin 5 → V →₀ ℝ) : ℤ :=
  if ∃ t ∈ P, (fun k => Finsupp.single (t k) (1 : ℝ)) = v then 1 else
    if (facetComplex P).realization.IsOrderedFace v then -1 else 0

/-- The sign of a listing of a simplex. -/
theorem listingSign_single {t : Fin 5 → V} (ht : Function.Injective t)
    (h : univ.image t ∈ (facetComplex P).faces) :
    listingSign P (fun k => Finsupp.single (t k) (1 : ℝ)) = if t ∈ P then 1 else -1 := by
  classical
  have hiff : (∃ u ∈ P, (fun k => Finsupp.single (u k) (1 : ℝ)) =
      fun k => Finsupp.single (t k) (1 : ℝ)) ↔ t ∈ P :=
    ⟨fun ⟨u, hu, hut⟩ => (single_one_injective.comp_left hut : u = t) ▸ hu, fun h => ⟨t, h, rfl⟩⟩
  rw [listingSign, if_pos (isOrderedFace_single_iff.2 ⟨ht, h⟩)]
  exact if_congr hiff rfl rfl

/-- A tuple that lists no simplex has the sign zero. -/
theorem listingSign_eq_zero (hP : IsClosed P) {v : Fin 5 → V →₀ ℝ}
    (hv : ¬ (facetComplex P).realization.IsOrderedFace v) : listingSign P v = 0 := by
  rw [listingSign, if_neg ?_, if_neg hv]
  rintro ⟨t, ht, rfl⟩
  exact hv (isOrderedFace_single_iff.2 ⟨hP.injective t ht, univ_nonempty.image t, t, ht,
    subset_rfl⟩)

omit [DecidableEq V] in
/-- Exchanging two vertices of a tetrahedron in a listing of a 4-simplex. -/
theorem cons_comp_swap (a : V) (q : Fin 4 → V) :
    (Fin.cons a q : Fin 5 → V) ∘ Equiv.swap 1 2 = Fin.cons a (q ∘ Equiv.swap 0 1) := by
  funext l
  fin_cases l <;> rfl

/-- Exchanging two vertices of the tetrahedron, a listing of a simplex leaves or enters a closed
family. -/
theorem cons_swap_mem_iff (hP : IsClosed P) {x : V} {q : Fin 4 → V}
    (hx : Function.Injective (Fin.cons x q : Fin 5 → V))
    (hx' : univ.image (Fin.cons x q : Fin 5 → V) ∈ (facetComplex P).faces) :
    Fin.cons x (q ∘ Equiv.swap 0 1) ∈ P ↔ Fin.cons x q ∉ P := by
  have h := comp_mem_iff hP hx hx' (Equiv.swap 1 2)
  rwa [cons_comp_swap, Equiv.Perm.sign_swap (by decide),
    iff_false_right (show ¬ (-1 : ℤˣ) = 1 by decide)] at h

/-- Of two listings of different simplices that go on with the same tetrahedron exactly one belongs
to a closed family. -/
theorem cons_mem_iff (hP : IsClosed P) {x y : V} (hxy : x ≠ y) {q : Fin 4 → V}
    (hx : Function.Injective (Fin.cons x q : Fin 5 → V))
    (hx' : univ.image (Fin.cons x q : Fin 5 → V) ∈ (facetComplex P).faces)
    (hy : Function.Injective (Fin.cons y q : Fin 5 → V))
    (hy' : univ.image (Fin.cons y q : Fin 5 → V) ∈ (facetComplex P).faces) :
    Fin.cons x q ∈ P ↔ Fin.cons y q ∉ P := by
  have hq : (q ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = q := by funext l; simp
  have hx'' := cons_swap_mem_iff hP hx hx'
  have hy'' := cons_swap_mem_iff hP hy hy'
  refine ⟨fun h => hy''.1 (cons_swap_mem hP hxy h (by rw [hy'']; exact em _)), fun h => ?_⟩
  have h' := cons_swap_mem hP hxy.symm (hy''.2 h) (b := x)
  rw [hq, hx''] at h'
  exact h' (em' _)

/-- A closed oriented family orients the realisation of its complex: the quintuples of the family
are the positive listings. -/
def orientation (hP : IsClosed P) : (facetComplex P).realization.Orientation 4 where
  toFun := listingSign P
  toFun_eq_zero _ hv := listingSign_eq_zero hP hv
  toFun_eq_one_or v hv := by
    rw [listingSign, if_pos hv]
    split_ifs <;> simp
  toFun_comp_perm v π := by
    by_cases hv : (facetComplex P).realization.IsOrderedFace v
    · obtain ⟨t, rfl⟩ := exists_single_eq hv
      obtain ⟨ht, h⟩ := isOrderedFace_single_iff.1 hv
      have hπ : univ.image (t ∘ π) = univ.image t := by rw [← image_image, image_univ_equiv]
      refine (listingSign_single (ht.comp π.injective) (hπ.symm ▸ h)).trans ?_
      rw [listingSign_single ht h, if_congr (comp_mem_iff hP ht h π) rfl rfl]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> by_cases h' : t ∈ P <;>
        simp [hs, h']
    · rw [listingSign_eq_zero hP hv, listingSign_eq_zero hP fun h => hv ?_, mul_zero]
      exact ⟨(Equiv.injective_comp π v).1 h.1, by
        rw [← image_univ_equiv π, image_image]; exact h.2⟩
  opposite a b g hab hg ha hb := by
    obtain ⟨t, ht⟩ := exists_single_eq ha
    obtain ⟨u, hu⟩ := exists_single_eq hb
    let q : Fin 4 → V := fun k => t k.succ
    have hA : (fun k => Finsupp.single ((Fin.cons (t 0) q : Fin 5 → V) k) (1 : ℝ)) =
        Fin.cons a g := by
      rw [← ht]
      exact funext (Fin.cases rfl fun _ => rfl)
    have hB : (fun k => Finsupp.single ((Fin.cons (u 0) q : Fin 5 → V) k) (1 : ℝ)) =
        Fin.cons b g :=
      funext (Fin.cases (congrFun hu 0) fun k => congrFun ht k.succ)
    rw [← hA] at ha ⊢
    rw [← hB] at hb ⊢
    have hne : t 0 ≠ u 0 := fun h => hab (by
      rw [← Fin.cons_zero (α := fun _ => V →₀ ℝ) a g, ← hA, h]
      exact congrFun hB 0)
    obtain ⟨hx, hx'⟩ := isOrderedFace_single_iff.1 ha
    obtain ⟨hy, hy'⟩ := isOrderedFace_single_iff.1 hb
    rw [listingSign_single hx hx', listingSign_single hy hy',
      if_congr (cons_mem_iff hP hne hx hx' hy hy') rfl rfl]
    split_ifs <;> simp

section Same

variable (hP : IsClosed P) (hQ : IsClosed Q) (h : CanMove P w S)
include hP hQ h

/-- The facets that come in an exchange between closed families have the orientation that the
elementary move gives them: a tetrahedron between a facet that goes and one that comes also lies in
a simplex that stays. -/
theorem exists_comp_succ_mem (hPQ : ∀ t ∈ P, t ∉ oldSide w S → t ∈ Q)
    (hs : Supports (facetComplex Q) 4 (Sᶜ.image w) (S.image w)) :
    ∃ g : Equiv.Perm (Fin 6), Equiv.Perm.sign g = 1 ∧ w ∘ g ∘ Fin.succ ∈ Q := by
  obtain ⟨i, hi⟩ := h.nonempty
  obtain ⟨j, hj⟩ := h.nonempty_compl
  have hji : j ≠ i := fun e => mem_compl.1 hj (e ▸ hi)
  obtain ⟨f, rfl, rfl, hf⟩ := exists_perm_zero_one hji (-1)
  let g : Equiv.Perm (Fin 6) := f * Equiv.swap 0 1
  let q : Fin 4 → V := fun k => w (f k.succ.succ)
  have hfq : w ∘ f ∘ Fin.succ = Fin.cons (w (f 1)) q := by
    funext l
    fin_cases l <;> rfl
  have hgq : w ∘ g ∘ Fin.succ = Fin.cons (w (f 0)) q := by
    funext l
    fin_cases l <;> rfl
  refine ⟨g, by simp [g, hf], ?_⟩
  have hfP := h.oldSide_subset (mem_oldSide_iff.2 ⟨f, mem_compl.1 hj, hf, rfl⟩)
  obtain ⟨v, hv, -⟩ := hP.existsUnique_opposite _ hfP
  rw [hfq, Fin.tail_cons] at hv
  have hq : ∀ k x, w (f x) = q k → x = k.succ.succ := fun k x hx =>
    f.injective (h.injective hx)
  -- the opposite simplex stays
  have hvQ : Fin.cons v (q ∘ Equiv.swap 0 1) ∈ Q := by
    refine hPQ _ hv fun hold => ?_
    obtain ⟨e, he, -, hev⟩ := mem_oldSide_iff.1 hold
    have hmem : w (f 1) ∈ univ.image (w ∘ e ∘ Fin.succ) := by
      rw [image_comp_succ h.injective]
      exact mem_erase.2 ⟨fun h' => he (h.injective h' ▸ hi), mem_image_of_mem w (mem_univ _)⟩
    rw [hev, mem_image] at hmem
    obtain ⟨k, -, hk⟩ := hmem
    induction k using Fin.cases with
    | zero =>
      obtain rfl : v = w (f 1) := hk
      have hinj := hP.injective _ hfP
      rw [hfq] at hfP hinj
      exact (cons_swap_mem_iff hP hinj ⟨univ_nonempty.image _, _, hfP, subset_rfl⟩).1 hv hfP
    | succ k => exact Fin.succ_succ_ne_one _ (hq _ 1 hk.symm).symm
  have hne : v ≠ w (f 0) := by
    rintro rfl
    obtain ⟨m, hm, hmv⟩ := h.not_mem_range _ hv
    obtain ⟨x, rfl⟩ := f.surjective m
    refine hmv ?_
    induction x using Fin.cases with
    | zero => exact ⟨0, rfl⟩
    | succ x =>
      induction x using Fin.cases with
      | zero => exact absurd hi (mem_compl.1 hm)
      | succ x => exact ⟨(Equiv.swap 0 1 x).succ, by simp [q]⟩
  have hface := image_comp_succ_mem (S := Sᶜ) (f := g) h.injective (by rwa [compl_compl])
    (by simpa [g] using hi)
  have hinj := h.injective.comp (g.injective.comp (Fin.succ_injective 5))
  rw [hgq] at hface hinj ⊢
  by_contra hn
  have h1 := cons_swap_mem hQ hne hvQ (Or.inl ((cons_swap_mem_iff hQ hinj hface).2 hn))
  rw [show (q ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = q by funext l; simp] at h1
  exact hn h1

/-- A closed family that agrees with another one outside the facets of a 5-simplex, and has the
other facets of that simplex, arises by the elementary move. -/
theorem eq_move
    (hPQ : ∀ t, t ∈ P ∧ ¬ S.image w ⊆ univ.image t ↔ t ∈ Q ∧ ¬ Sᶜ.image w ⊆ univ.image t)
    (hs : Supports (facetComplex Q) 4 (Sᶜ.image w) (S.image w)) : Q = move P w S := by
  have hold : ∀ t ∈ P, t ∈ oldSide w S ↔ S.image w ⊆ univ.image t := fun t ht =>
    mem_side_iff_subset h.exchange ht
  obtain ⟨g, hg, hgQ⟩ := exists_comp_succ_mem hP hQ h
    (fun t ht hto => ((hPQ t).1 ⟨ht, fun hA => hto ((hold t ht).2 hA)⟩).1) hs
  have hnew : ∀ t, t ∈ Q ∧ Sᶜ.image w ⊆ univ.image t ↔ t ∈ newSide w S := fun t => by
    rw [mem_and_subset_iff hQ h.injective (by rwa [compl_compl]) hgQ, mem_newSide_iff, hg]
    simp only [mem_compl, not_not]
  ext t
  rw [move, mem_union, mem_sdiff, ← hnew]
  constructor
  · intro ht
    by_cases hB : Sᶜ.image w ⊆ univ.image t
    · exact Or.inr ⟨ht, hB⟩
    · obtain ⟨htP, hA⟩ := (hPQ t).2 ⟨ht, hB⟩
      exact Or.inl ⟨htP, fun ho => hA ((hold t htP).1 ho)⟩
  · rintro (⟨ht, hto⟩ | ht)
    · exact ((hPQ t).1 ⟨ht, fun hA => hto ((hold t ht).2 hA)⟩).1
    · exact ht.1

end Same

/-- Two closed oriented families differ by an exchange of facets of a 5-simplex exactly when one
arises from the other by an elementary move. -/
theorem exists_exchange_iff_exists_move (hP : IsClosed P) (hQ : IsClosed Q) :
    (∃ (w : Fin 6 → V) (S : Finset (Fin 6)) (σ σ' : Fin 6 → ℤˣ), Exchange P Q w S σ σ') ↔
      ∃ (w : Fin 6 → V) (S : Finset (Fin 6)), CanMove P w S ∧ Q = move P w S := by
  refine ⟨?_, fun ⟨w, S, h, hQ⟩ => ⟨w, S, _, _, hQ ▸ h.exchange⟩⟩
  rintro ⟨w, S, σ, σ', h⟩
  obtain ⟨w', S', h', hA, hB⟩ := (supports_iff_exists_canMove hP).1 (supports_of_exchange h)
  have hs := supports_of_exchange h.symm
  rw [compl_compl] at hs
  refine ⟨w', S', h', eq_move hP hQ h' (fun t => ?_) (hA ▸ hB ▸ hs)⟩
  have hleft : t ∈ P ∧ ¬ S.image w ⊆ univ.image t ↔ t ∈ P \ side w Sᶜ σ := by
    rw [mem_sdiff]
    exact and_congr_right fun ht => not_congr (mem_side_iff_subset h ht).symm
  have hright : t ∈ Q ∧ ¬ Sᶜ.image w ⊆ univ.image t ↔ t ∈ Q \ side w S σ' := by
    rw [mem_sdiff]
    refine and_congr_right fun ht => not_congr ?_
    rw [← mem_side_iff_subset h.symm ht, compl_compl]
  rw [hA, hB, hleft, hright, h.sdiff_eq]

/-- The sign of a facet of a 5-simplex, listed by an ordering of its six vertices. -/
theorem listingSign_comp_succ (hP : IsClosed P) (hw : Function.Injective w)
    {f g : Equiv.Perm (Fin 6)} (hg : w ∘ g ∘ Fin.succ ∈ P)
    (hf : univ.image (w ∘ f ∘ Fin.succ) ∈ (facetComplex P).faces) :
    listingSign P (fun k => Finsupp.single (w (f (Fin.succ k))) (1 : ℝ)) =
      Equiv.Perm.sign f * Equiv.Perm.sign g := by
  refine (listingSign_single (hw.comp (f.injective.comp (Fin.succ_injective _))) hf).trans ?_
  rw [if_congr (comp_succ_mem_iff hP hw hg hf) rfl rfl]
  rcases Int.units_eq_one_or (Equiv.Perm.sign f) with h | h <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h' | h' <;> simp [h, h']

/-- The oriented complex of a closed family after an elementary move arises by an oriented
bistellar move. -/
theorem isOrientedMove_move (hP : IsClosed P) (h : CanMove P w S) (hQ : IsClosed (move P w S)) :
    IsOrientedMove (orientation hP) (orientation hQ) := by
  have hs' := supports_of_exchange h.exchange.symm
  -- the vertices in an order that fits the official signs
  let p : Fin 6 ↪ V := ⟨w ∘ Equiv.swap 0 1, h.injective.comp (Equiv.injective _)⟩
  let T : Finset (Fin 6) := univ.filter fun i => Equiv.swap 0 1 i ∉ S
  have hT : ∀ i, i ∈ T ↔ Equiv.swap 0 1 i ∉ S := fun i => by simp [T]
  have hTA : Tᶜ.map p = S.image w := by
    ext x
    simp only [mem_map, mem_compl, hT, not_not, mem_image]
    exact ⟨fun ⟨i, hi, hx⟩ => ⟨_, hi, hx⟩, fun ⟨i, hi, hx⟩ => ⟨Equiv.swap 0 1 i, by simpa using hi,
      by simpa [p] using hx⟩⟩
  have hTB : T.map p = Sᶜ.image w := by
    ext x
    simp only [mem_map, mem_compl, hT, mem_image]
    exact ⟨fun ⟨i, hi, hx⟩ => ⟨_, hi, hx⟩, fun ⟨i, hi, hx⟩ => ⟨Equiv.swap 0 1 i, by simpa using hi,
      by simpa [p] using hx⟩⟩
  obtain ⟨i₀, hi₀⟩ := h.nonempty
  obtain ⟨j₀, hj₀⟩ := h.nonempty_compl
  obtain ⟨g, hg0, -, hg⟩ := exists_perm_zero_one (fun e : j₀ = i₀ => mem_compl.1 hj₀ (e ▸ hi₀)) (-1)
  obtain ⟨g', hg0', -, hg'⟩ := exists_perm_zero_one (fun e : i₀ = j₀ => mem_compl.1 hj₀ (e ▸ hi₀)) 1
  have hgP := h.oldSide_subset (mem_oldSide_iff.2 ⟨g, hg0 ▸ mem_compl.1 hj₀, hg, rfl⟩)
  have hgQ : w ∘ g' ∘ Fin.succ ∈ move P w S :=
    mem_union_right _ (mem_newSide_iff.2 ⟨g', hg0' ▸ hi₀, hg', rfl⟩)
  refine ⟨p, T, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun v hv hv' => ?_⟩
  · rw [hTA, hTB]
    exact supports_of_canMove h
  · rw [hTA, hTB]
    exact facetComplex_move h
  · obtain ⟨f, rfl, hf, hs⟩ := exists_perm_succAbove i 1
    have h1 := listingSign_comp_succ (f := Equiv.swap 0 1 * f) hP h.injective hgP
      (image_comp_succ_mem h.injective (supports_of_canMove h) ((hT _).1 hi))
    refine Eq.trans (congrArg (listingSign P) (funext fun k => ?_)) (h1.trans ?_)
    · exact congrArg (fun x => Finsupp.single (p x) (1 : ℝ)) (congrFun hf k).symm
    · rw [map_mul, hs, hg]
      simp
  · obtain ⟨f, rfl, hf, hs⟩ := exists_perm_succAbove i 1
    have h1 := listingSign_comp_succ (f := Equiv.swap 0 1 * f) hQ h.injective hgQ
      (image_comp_succ_mem h.injective hs' fun h' => hi ((hT _).2 (mem_compl.1 h')))
    refine Eq.trans (congrArg (listingSign _) (funext fun k => ?_)) (h1.trans ?_)
    · exact congrArg (fun x => Finsupp.single (p x) (1 : ℝ)) (congrFun hf k).symm
    · rw [map_mul, hs, hg']
      simp
  · obtain ⟨t, rfl⟩ := exists_single_eq hv
    obtain ⟨ht, hK⟩ := isOrderedFace_single_iff.1 hv
    have hL := (isOrderedFace_single_iff.1 hv').2
    change listingSign P _ = listingSign _ _
    rw [listingSign_single ht hK, listingSign_single ht hL]
    refine if_congr ⟨fun htP => mem_union_left _ (mem_sdiff.2 ⟨htP, fun ho => ?_⟩),
      fun htQ => ?_⟩ rfl rfl
    · rw [facetComplex_move h] at hL
      have hA := (mem_side_iff_subset h.exchange htP).1 ho
      rcases hL with ⟨-, hn⟩ | ⟨-, -, hn⟩ <;> exact hn hA
    · refine (mem_union.1 htQ).elim (fun ho => (mem_sdiff.1 ho).1) fun hn => ?_
      have hB := (mem_side_iff_subset h.exchange.symm htQ).1 (by rwa [compl_compl])
      exact absurd ⟨h.nonempty_compl.image w, hK.2.imp fun u hu => ⟨hu.1, hB.trans hu.2⟩⟩
        (supports_of_canMove h).1.2.2.2.1

/-- **Elementary moves are oriented bistellar moves**: the oriented complexes of two closed oriented
families differ by an oriented bistellar move exactly when one family arises from the other by an
elementary move. -/
theorem isOrientedMove_iff_exists_move (hP : IsClosed P) (hQ : IsClosed Q) :
    IsOrientedMove (orientation hP) (orientation hQ) ↔
      ∃ (w : Fin 6 → V) (S : Finset (Fin 6)), CanMove P w S ∧ Q = move P w S := by
  constructor
  · rintro ⟨p, T, hs, hL, -, -, hsame⟩
    obtain ⟨w, S, h, hA, hB⟩ := (supports_iff_exists_canMove hP).1 hs
    rw [← hA, ← hB] at hL
    have hs' := supports_of_exchange h.exchange.symm
    rw [facetComplex_move h, ← hL, compl_compl] at hs'
    have hiff : ∀ {t : Fin 5 → V}, Function.Injective t → univ.image t ∈ (facetComplex P).faces →
        univ.image t ∈ (facetComplex Q).faces → (t ∈ P ↔ t ∈ Q) := fun {t} ht h h' => by
      have hv := hsame (fun k => Finsupp.single (t k) 1) (isOrderedFace_single_iff.2 ⟨ht, h⟩)
        (isOrderedFace_single_iff.2 ⟨ht, h'⟩)
      change listingSign P _ = listingSign Q _ at hv
      rw [listingSign_single ht h, listingSign_single ht h'] at hv
      by_cases h1 : t ∈ P <;> by_cases h2 : t ∈ Q <;> simp_all
    refine ⟨w, S, h, eq_move hP hQ h (fun t => ?_) hs'⟩
    constructor
    · rintro ⟨ht, hAt⟩
      have hK : univ.image t ∈ (facetComplex P).faces := ⟨univ_nonempty.image t, t, ht, subset_rfl⟩
      refine ⟨(hiff (hP.injective t ht) hK (hL ▸ Or.inl ⟨hK, hAt⟩)).1 ht, fun hBt => ?_⟩
      obtain ⟨i, hi, hit⟩ := h.not_mem_range t ht
      exact hit (by simpa using hBt (mem_image_of_mem w hi))
    · rintro ⟨ht, hBt⟩
      have hK' : univ.image t ∈ (facetComplex Q).faces := ⟨univ_nonempty.image t, t, ht, subset_rfl⟩
      rcases (show univ.image t ∈ ((facetComplex P).bistellarFlip _ _).faces from hL ▸ hK') with
        ⟨hK, hAt⟩ | ⟨-, hsub, hAt⟩
      · exact ⟨(hiff (hQ.injective t ht) hK hK').2 ht, hAt⟩
      -- a simplex of the simplex of the move misses only one of its vertices
      · obtain ⟨_, ha, hat⟩ := not_subset.1 hAt
        obtain ⟨_, hb, hbt⟩ := not_subset.1 hBt
        obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hb
        have hij : w j ≠ w i := fun e => mem_compl.1 hj (h.injective e ▸ hi)
        rw [image_union_image_compl] at hsub
        have hle := card_le_card (subset_erase.2 ⟨subset_erase.2 ⟨hsub, hat⟩, hbt⟩)
        rw [card_erase_of_mem (mem_erase.2 ⟨hij, mem_image_of_mem w (mem_univ j)⟩),
          card_erase_of_mem (mem_image_of_mem w (mem_univ i)), card_image_of_injective _ h.injective,
          card_image_of_injective _ (hQ.injective t ht)] at hle
        simp at hle
  · rintro ⟨w, S, h, rfl⟩
    exact isOrientedMove_move hP h hQ

/-- **Exchanges are oriented bistellar moves**: the oriented complexes of two closed oriented
families differ by an oriented bistellar move exactly when the families differ by an exchange of
facets of a 5-simplex. -/
theorem isOrientedMove_iff_exists_exchange (hP : IsClosed P) (hQ : IsClosed Q) :
    IsOrientedMove (orientation hP) (orientation hQ) ↔
      ∃ (w : Fin 6 → V) (S : Finset (Fin 6)) (σ σ' : Fin 6 → ℤˣ), Exchange P Q w S σ σ' :=
  (isOrientedMove_iff_exists_move hP hQ).trans (exists_exchange_iff_exists_move hP hQ).symm

end Published2.Links.FacetMove
