import Canon.Lemmas.Links2.Proofs.NormalPattern.Complex
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Lift
import Canon.SimplicialComplex.SingularManifold
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Fin

/-!
# Orientations of complexes of tetrahedra

The proofs orient a complex of tetrahedra on ordered vertices by a sign mod 2 on each tetrahedron.
The official orientation of a simplicial complex is the set of its positively ordered tetrahedra.
The sign says whether the increasing order of the vertices is positive, and this makes the two
notions the same.

## Main results

* `Published2.Links.NormalPattern.isOrientation_iff`: signs are an orientation exactly when the
  orderings that they make positive are.
* `Published2.Links.NormalPattern.exists_orderings_eq`: every orientation comes from signs, unique
  by `Published2.Links.NormalPattern.orderings_eq_iff`.
-/

open Finset Canon.TetraComplex

namespace Published2.Links.NormalPattern

variable {V : Type*} [LinearOrder V]

/-- The number of inversions, mod 2, of an ordering of the vertices of a tetrahedron. -/
def inversions (v : Fin 4 → V) : ZMod 2 :=
  ∑ i, ∑ j with i < j, if v j < v i then 1 else 0

/-- An even permutation keeps the parity of the number of inversions, an odd one changes it. -/
theorem inversions_comp {v : Fin 4 → V} (hv : Function.Injective v) (π : Equiv.Perm (Fin 4)) :
    inversions (v ∘ π) = inversions v + if Equiv.Perm.sign π = 1 then 0 else 1 := by
  have h : ∀ σ π : Equiv.Perm (Fin 4),
      inversions (σ * π) = inversions σ + if Equiv.Perm.sign π = 1 then 0 else 1 := by
    decide +kernel
  have hlt : ∀ i j, v i < v j ↔ (Tuple.sort v)⁻¹ i < (Tuple.sort v)⁻¹ j := fun i j => by
    have hm : StrictMono (v ∘ Tuple.sort v) :=
      (Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Tuple.sort v).injective)
    rw [← hm.lt_iff_lt]
    simp
  have := h (Tuple.sort v)⁻¹ π
  simp only [inversions, Equiv.Perm.mul_apply, ← hlt] at this
  exact this

/-- An ordering has as many inversions as the three vertices after the first, and those that the
first vertex makes with the face opposite to it. -/
theorem inversions_eq {v : Fin 4 → V} (hv : Function.Injective v) :
    inversions v = faceSign (univ.image v) {v 1, v 2, v 3} +
      ((if v 2 < v 1 then 1 else 0) + (if v 3 < v 1 then 1 else 0) +
        if v 3 < v 2 then 1 else 0) := by
  have h : ∀ {i j}, i ≠ j → v i ≠ v j := fun h e => h (hv e)
  have hs : univ.image v \ {v 1, v 2, v 3} = {v 0} := by
    ext x
    simp only [mem_sdiff, mem_image, mem_univ, true_and, Fin.exists_fin_succ, mem_insert,
      mem_singleton]
    constructor
    · rintro ⟨h₁, h₂⟩
      simp_all [eq_comm]
    · rintro rfl
      exact ⟨Or.inl rfl, by simp [h]⟩
  rw [faceSign, hs, sum_singleton, sum_insert (by simp [h]), sum_insert (by simp [h]),
    sum_singleton]
  simp only [inversions, sum_filter, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.reduceLT, if_true, if_false]
  ring

/-- Two orderings of the same vertices differ by a permutation. -/
theorem exists_perm {v w : Fin 4 → V} (hv : Function.Injective v) (hw : Function.Injective w)
    (h : univ.image v = univ.image w) : ∃ π : Equiv.Perm (Fin 4), w = v ∘ π := by
  have hr : Set.range (v ∘ Tuple.sort v) = Set.range (w ∘ Tuple.sort w) := by
    rw [(Tuple.sort v).surjective.range_comp, (Tuple.sort w).surjective.range_comp]
    simpa using congrArg (fun s : Finset V => (s : Set V)) h
  have he := ((Tuple.monotone_sort v).strictMono_of_injective
    (hv.comp (Tuple.sort v).injective)).range_inj ((Tuple.monotone_sort w).strictMono_of_injective
    (hw.comp (Tuple.sort w).injective)) |>.1 hr
  refine ⟨(Tuple.sort w)⁻¹.trans (Tuple.sort v), funext fun i => ?_⟩
  have := congrFun he ((Tuple.sort w)⁻¹ i)
  simpa using this.symm

variable (K : Canon.TetraComplex V)

/-- The orderings of the tetrahedra that signs make positive: the sign of a tetrahedron is zero
when the increasing order of its vertices is positive. -/
def orderings (ε : Finset V → ZMod 2) : Set (Fin 4 → V) :=
  {v | Function.Injective v ∧ univ.image v ∈ K.tets ∧ inversions v = ε (univ.image v)}

/-- The vertices of an ordering that span a face span a tetrahedron. -/
theorem image_mem_tets {v : Fin 4 → V} (hv : Function.Injective v)
    (h : univ.image v ∈ (toComplex K).faces) : univ.image v ∈ K.tets :=
  mem_tets_iff.2 ⟨h, by simp [card_image_of_injective _ hv]⟩

/-- Every tetrahedron has an ordering with a given parity of the number of inversions. -/
theorem exists_ordering {s : Finset V} (hs : s.card = 4) (c : ZMod 2) :
    ∃ v : Fin 4 → V, Function.Injective v ∧ univ.image v = s ∧ inversions v = c := by
  have ho := (s.orderEmbOfFin hs).injective
  have hi : univ.image (s.orderEmbOfFin hs) = s := by
    rw [← coe_inj, coe_image, coe_univ, Set.image_univ, range_orderEmbOfFin]
  by_cases h : inversions (s.orderEmbOfFin hs) = c
  · exact ⟨_, ho, hi, h⟩
  · refine ⟨s.orderEmbOfFin hs ∘ Equiv.swap 0 1, ho.comp (Equiv.swap 0 1).injective, ?_, ?_⟩
    · rw [← image_image, image_univ_of_surjective (Equiv.swap (0 : Fin 4) 1).surjective, hi]
    · rw [inversions_comp ho, Equiv.Perm.sign_swap (by decide), if_neg (by decide)]
      generalize inversions (s.orderEmbOfFin hs) = a at h
      revert a c
      decide

/-- Two orderings of tetrahedra that differ in the first entry only: exactly one of them is
positive when the tetrahedra induce opposite orientations on the common face. -/
theorem mem_orderings_iff_notMem {ε : Finset V → ZMod 2} {v w : Fin 4 → V}
    (hv : Function.Injective v) (hvK : univ.image v ∈ K.tets) (hw : Function.Injective w)
    (hwK : univ.image w ∈ K.tets) (h : ∀ i : Fin 4, i ≠ 0 → v i = w i) :
    (v ∈ orderings K ε ↔ w ∉ orderings K ε) ↔
      ε (univ.image v) + faceSign (univ.image v) {v 1, v 2, v 3} +
        (ε (univ.image w) + faceSign (univ.image w) {v 1, v 2, v 3}) = 1 := by
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp only [orderings, Set.mem_ofPred_eq, hv, hw, hvK, hwK, true_and, inversions_eq hv,
    inversions_eq hw, ← h1, ← h2, ← h3]
  generalize ((if v 2 < v 1 then 1 else 0) + (if v 3 < v 1 then 1 else 0) +
        if v 3 < v 2 then 1 else 0 : ZMod 2) = c, ε (univ.image v) = a, ε (univ.image w) = b,
    faceSign (univ.image v) {v 1, v 2, v 3} = d, faceSign (univ.image w) {v 1, v 2, v 3} = e
  revert a b c d e
  decide

/-- **Orientations agree.** Signs on the tetrahedra are an orientation in the sense of the proofs
exactly when the orderings that they make positive are an orientation of the simplicial complex. -/
theorem isOrientation_iff (ε : Finset V → ZMod 2) :
    K.IsOrientation ε ↔ (toComplex K).IsOrientation (orderings K ε) := by
  constructor
  · intro h
    refine ⟨fun v hv => ⟨hv.1, (mem_tets_iff.1 hv.2.1).1⟩, fun v hv hvK π => ?_,
      fun v w hv hvK hw hwK h0 hvw => ?_, finite_faces K, fun s hs => ?_⟩
    · have hi : univ.image (v ∘ π) = univ.image v := by
        rw [← image_image, image_univ_of_surjective π.surjective]
      simp only [orderings, Set.mem_ofPred_eq, hv, hv.comp π.injective, true_and,
        hi, image_mem_tets K hv hvK, inversions_comp hv]
      generalize inversions v = a, ε (univ.image v) = b
      split_ifs with hs <;> simp only [hs, iff_true, iff_false] <;> revert a b <;> decide
    · have hvK := image_mem_tets K hv hvK
      have hwK := image_mem_tets K hw hwK
      refine (mem_orderings_iff_notMem K hv hvK hw hwK hvw).2 ?_
      have hF : ({v 1, v 2, v 3} : Finset V).card = 3 := by
        rw [card_eq_three]
        exact ⟨_, _, _, hv.ne (by decide), hv.ne (by decide), hv.ne (by decide), rfl⟩
      have hFv : {v 1, v 2, v 3} ⊆ univ.image v := by
        simp [insert_subset_iff]
      have hFw : {v 1, v 2, v 3} ⊆ univ.image w := by
        rw [hvw 1 (by decide), hvw 2 (by decide), hvw 3 (by decide)]
        simp [insert_subset_iff]
      refine h _ (K.mem_triangles.2 ⟨_, hvK, hFv, hF⟩) _ (mem_filter.2 ⟨hvK, hFv⟩) _
        (mem_filter.2 ⟨hwK, hFw⟩) fun he => ?_
      have h0v : v 0 ∈ univ.image w := he ▸ mem_image_of_mem _ (mem_univ _)
      obtain ⟨i, -, hi⟩ := mem_image.1 h0v
      by_cases hi0 : i = 0
      · exact h0 (by rw [← hi, hi0])
      · exact hi0 (hv (by rw [hvw i hi0, hi]))
    · obtain ⟨-, t, ht, hst⟩ := hs
      exact K.card_of_mem t ht ▸ card_le_card hst
  · rintro ⟨-, -, h, -⟩ F hF s hs t ht hst
    obtain ⟨hsK, hFs⟩ := mem_filter.1 hs
    obtain ⟨htK, hFt⟩ := mem_filter.1 ht
    obtain ⟨_, _, _, hF3⟩ := K.mem_triangles.1 hF
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hF3
    have key : ∀ {u : Finset V}, u ∈ K.tets → {x, y, z} ⊆ u →
        ∃ a, Function.Injective ![a, x, y, z] ∧ univ.image ![a, x, y, z] = u := by
      intro u hu hFu
      obtain ⟨a, ha⟩ := card_eq_one.1 (show (u \ {x, y, z}).card = 1 by
        rw [card_sdiff_of_subset hFu, hF3, K.card_of_mem u hu])
      have hau : u = {a, x, y, z} := by
        rw [← sdiff_union_of_subset hFu, ha]
        rfl
      have himage : univ.image ![a, x, y, z] = u := by
        rw [hau]
        ext w
        simp [Fin.exists_fin_succ, eq_comm]
      have hinj : Set.InjOn ![a, x, y, z] (univ : Finset (Fin 4)) := card_image_iff.1 (by
        rw [himage, K.card_of_mem u hu, card_univ, Fintype.card_fin])
      exact ⟨a, fun i j h => hinj (mem_univ i) (mem_univ j) h, himage⟩
    obtain ⟨a, hva, rfl⟩ := key hsK hFs
    obtain ⟨b, hwb, rfl⟩ := key htK hFt
    have hab : ∀ i : Fin 4, i ≠ 0 → ![a, x, y, z] i = ![b, x, y, z] i := fun i hi => by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
      rfl
    exact (mem_orderings_iff_notMem K hva hsK hwb htK hab).1 (h _ _ hva (mem_tets_iff.1 hsK).1 hwb
      (mem_tets_iff.1 htK).1 (fun h => hst (by rw [show a = b from h])) hab)

/-- Every orientation of the simplicial complex comes from signs on the tetrahedra. -/
theorem exists_orderings_eq {P : Set (Fin 4 → V)} (hP : (toComplex K).IsOrientation P) :
    ∃ ε, K.IsOrientation ε ∧ orderings K ε = P := by
  classical
  obtain ⟨h₁, h₂, -⟩ := id hP
  let ε : Finset V → ZMod 2 := fun s =>
    if h : ∃ v ∈ P, univ.image v = s then inversions h.choose else 0
  have hε : ∀ v, Function.Injective v → univ.image v ∈ K.tets →
      (inversions v = ε (univ.image v) ↔ v ∈ P) := by
    intro v hv hvK
    have hex : ∃ w ∈ P, univ.image w = univ.image v := by
      by_cases hvP : v ∈ P
      · exact ⟨v, hvP, rfl⟩
      · refine ⟨v ∘ Equiv.swap 0 1, ?_, ?_⟩
        · rw [h₂ v hv (mem_tets_iff.1 hvK).1, Equiv.Perm.sign_swap (by decide)]
          simp [hvP]
        · rw [← image_image, image_univ_of_surjective (Equiv.swap (0 : Fin 4) 1).surjective]
    obtain ⟨hw, hwv⟩ := hex.choose_spec
    obtain ⟨π, hπ⟩ := exists_perm hv (h₁ _ hw).1 hwv.symm
    have hw' := h₂ v hv (mem_tets_iff.1 hvK).1 π
    rw [← hπ] at hw'
    rw [show ε (univ.image v) = inversions hex.choose from dif_pos hex, hπ, inversions_comp hv,
      left_eq_add]
    have := hw'.1 hw
    rw [this]
    simp
  have hPε : orderings K ε = P := by
    ext v
    constructor
    · rintro ⟨hv, hvK, h⟩
      exact (hε v hv hvK).1 h
    · intro h
      have hvK := image_mem_tets K (h₁ v h).1 (h₁ v h).2
      exact ⟨(h₁ v h).1, hvK, (hε v (h₁ v h).1 hvK).2 h⟩
  exact ⟨ε, (isOrientation_iff K ε).2 (hPε ▸ hP), hPε⟩

/-- Signs with the same positive orderings agree on all tetrahedra. -/
theorem orderings_eq_iff {ε ε' : Finset V → ZMod 2} :
    orderings K ε = orderings K ε' ↔ ∀ s ∈ K.tets, ε s = ε' s := by
  constructor
  · intro h s hs
    obtain ⟨v, hv, rfl, hvε⟩ := exists_ordering (K.card_of_mem s hs) (ε s)
    have : v ∈ orderings K ε' := h ▸ ⟨hv, hs, hvε⟩
    exact hvε.symm.trans this.2.2
  · intro h
    ext v
    exact and_congr_right fun _ => and_congr_right fun hs => by rw [h _ hs]

end Published2.Links.NormalPattern
