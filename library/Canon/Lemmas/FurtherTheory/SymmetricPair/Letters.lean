/-
The quantum group of a set of letters inside the quantum group of a Cartan datum.
-/
import Canon.Lemmas.QuantumGroup.GabberKac.Restrict
import Canon.Lemmas.QuantumGroup.PBW.BraidImages
import Canon.Lemmas.QuantumGroup.RootVectorMap
import Canon.Lemmas.QuantumGroup.SymmetricPair.LongestWord
import Canon.QuantumGroup.SymmetricPair

/-!
# Restriction of a Cartan datum to a set of letters, and the elements `T_w (E_i)`

Let `ι : J → I` be injective and let `C` be a Cartan datum on `I`.  Words with letters in `J` have
the same product and are reduced for the restricted datum `C.comap ι hι` exactly when they are for
`C`, and `E_j ↦ E_(ι j)`, `F_j ↦ F_(ι j)`, `K_μ ↦ K_(ι μ)` is a map of quantum groups.

## Main results

* `FurtherTheory.SymmetricPair.isReducedWord_map_iff`,
  `FurtherTheory.SymmetricPair.isLongestWord_of_map`: reduced and longest words.
* `FurtherTheory.SymmetricPair.restrictHom`: the map of quantum groups.
* `FurtherTheory.SymmetricPair.restrictHom_braidImageE`: it carries `T_w (E_j)` to `T_w (E_(ι j))`.
* `FurtherTheory.SymmetricPair.braidImageE_append_singleton`: `T_w T_j (E_i)` in terms of
  `T_w (E_j)` and `T_w (E_i)`.
-/

namespace FurtherTheory.SymmetricPair

open QuantumGroup Finsupp

variable {I J : Type*} {C : CartanDatum I} {ι : J → I} (hι : Function.Injective ι)

/-! ### Reduced words -/

/-- The reflections of the restricted datum are those of the datum. -/
theorem rootLatticeReflection_mapDomain (j : J) (μ : J →₀ ℤ) :
    C.rootLatticeReflection (ι j) (mapDomain ι μ) =
      mapDomain ι ((C.comap ι hι).rootLatticeReflection j μ) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [mapDomain_add, map_add, hf, hg]
  | single l n =>
    rw [mapDomain_single, CartanDatum.rootLatticeReflection_single,
      CartanDatum.rootLatticeReflection_single, sub_eq_add_neg, sub_eq_add_neg, mapDomain_add,
      ← single_neg, ← single_neg, mapDomain_single, mapDomain_single]
    rfl

/-- The products of words of the restricted datum are those of the datum. -/
theorem wordProd_map (w : List J) (μ : J →₀ ℤ) :
    C.wordProd (w.map ι) (mapDomain ι μ) = mapDomain ι ((C.comap ι hι).wordProd w μ) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [List.map_cons, CartanDatum.wordProd_cons, CartanDatum.wordProd_cons,
      AddMonoidHom.comp_apply, ih, rootLatticeReflection_mapDomain hι, AddMonoidHom.comp_apply]

/-- A word is reduced for the restricted datum exactly when it is for the datum. -/
theorem isReducedWord_map_iff (w : List J) :
    C.IsReducedWord (w.map ι) ↔ (C.comap ι hι).IsReducedWord w := by
  have hnonneg : ∀ μ : J →₀ ℤ, 0 ≤ mapDomain ι μ ↔ 0 ≤ μ := fun μ =>
    ⟨fun h j => by simpa [mapDomain_apply hι] using h (ι j), mapDomain_nonneg⟩
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨fun _ => CartanDatum.isReducedWord_nil _, fun _ => CartanDatum.isReducedWord_nil _⟩
  | append_singleton w j ih =>
    have h0 := wordProd_map (C := C) hι w (single j 1)
    rw [mapDomain_single] at h0
    rw [List.map_append, List.map_singleton]
    constructor
    · intro h
      refine CartanDatum.IsReducedWord.append_singleton _
        (ih.1 (CartanDatum.IsReducedWord.of_append_left C h)) j ?_
      rw [← hnonneg, ← h0]
      exact CartanDatum.IsReducedWord.wordProd_single_nonneg_of_append C h
    · intro h
      refine CartanDatum.IsReducedWord.append_singleton _
        (ih.2 (CartanDatum.IsReducedWord.of_append_left _ h)) _ ?_
      rw [h0, hnonneg]
      exact CartanDatum.IsReducedWord.wordProd_single_nonneg_of_append _ h

/-- A longest word with letters in the image of `ι` is a longest word of the restricted datum. -/
theorem isLongestWord_of_map {w : List J} (h : C.IsLongestWordIn (Set.range ι) (w.map ι)) :
    (C.comap ι hι).IsLongestWord w := by
  refine ⟨(isReducedWord_map_iff hι w).1 h.2.1, fun v hv => ?_⟩
  have h1 := h.2.2 (v.map ι) (fun i hi => ?_) ((isReducedWord_map_iff hι v).2 hv)
  · simpa using h1
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
    exact ⟨j, rfl⟩

/-! ### The map of quantum groups -/

section Hom

variable (k : Type*) [Field k] (q : kˣ)

/-- The pairings of the restricted datum are those of the datum. -/
theorem rootLattice_pairing_mapDomain (j : J) (μ : J →₀ ℤ) :
    (RootDatum.rootLattice C).pairing (ι j) (mapDomain ι μ) =
      (RootDatum.rootLattice (C.comap ι hι)).pairing j μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [mapDomain_add, map_add, hf, hg]
  | single l n =>
    rw [mapDomain_single]
    simp [RootDatum.rootLattice, CartanDatum.comap]

/-- The map of quantum groups that sends the generators `E_j`, `F_j`, `K_j` of the restricted datum
to `E_(ι j)`, `F_(ι j)`, `K_(ι j)`. -/
noncomputable def restrictHom :
    Uq k q (RootDatum.rootLattice (C.comap ι hι)) →ₐ[k] Uq k q (RootDatum.rootLattice C) :=
  Uq.lift (fun j => Uq.E k q (RootDatum.rootLattice C) (ι j))
    (fun j => Uq.F k q (RootDatum.rootLattice C) (ι j))
    (fun μ => Uq.K k q (RootDatum.rootLattice C) (mapDomain ι μ))
    (by rw [mapDomain_zero, Uq.K_zero])
    (fun μ ν => by rw [Uq.K_mul_K, mapDomain_add])
    (fun μ j => by rw [Uq.K_mul_E, rootLattice_pairing_mapDomain hι])
    (fun μ j => by rw [Uq.K_mul_F, rootLattice_pairing_mapDomain hι])
    (fun j => by
      rw [Uq.E_mul_F_sub, LatticeDatum.rootLattice_root, LatticeDatum.rootLattice_root,
        ← single_neg, ← single_neg, mapDomain_single, mapDomain_single]
      rfl)
    (fun _ _ h => Uq.E_mul_F_comm (hι.ne h))
    (fun _ _ h => Uq.qSerre_E (hι.ne h))
    (fun _ _ h => Uq.qSerre_F (hι.ne h))

variable {k q}

/-- The map of quantum groups on the `E_j`. -/
@[simp]
theorem restrictHom_E (j : J) :
    restrictHom hι k q (Uq.E k q (RootDatum.rootLattice (C.comap ι hι)) j) =
      Uq.E k q (RootDatum.rootLattice C) (ι j) :=
  Uq.lift_E ..

/-- The map of quantum groups on the `F_j`. -/
@[simp]
theorem restrictHom_F (j : J) :
    restrictHom hι k q (Uq.F k q (RootDatum.rootLattice (C.comap ι hι)) j) =
      Uq.F k q (RootDatum.rootLattice C) (ι j) :=
  Uq.lift_F ..

/-- The map of quantum groups on the `K_μ`. -/
@[simp]
theorem restrictHom_K (μ : J →₀ ℤ) :
    restrictHom hι k q (Uq.K k q (RootDatum.rootLattice (C.comap ι hι)) μ) =
      Uq.K k q (RootDatum.rootLattice C) (mapDomain ι μ) :=
  Uq.lift_K ..

end Hom

/-! ### The elements `T_w (E_i)` -/

section Braid

variable [DecidableEq I] {k : Type*} [Field k] {q : kˣ}

/-- The composite of the substitutions `braidSubst` of the letters of a word, that of the last
letter being applied first. -/
noncomputable def wordSubst (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I) (w : List I) :
    FreeAlgebra k (I ⊕ I ⊕ I ⊕ I) →ₐ[k] FreeAlgebra k (I ⊕ I ⊕ I ⊕ I) :=
  w.foldr (fun i f => (braidSubst k q C i).comp f) (AlgHom.id k _)

/-- The composite of the substitutions applied to an element. -/
theorem wordSubst_apply (w : List I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    wordSubst k q C w x = w.foldr (fun i x => braidSubst k q C i x) x := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.foldr_cons, ← ih]; rfl

/-- `T_w (E_i)` is the value at the generators of the substitutions applied to the symbol of
`E_i`. -/
theorem braidImageE_eq_lift (w : List I) (i : I) :
    Uq.braidImageE k q C w i =
      FreeAlgebra.lift k (Sum.elim (Uq.E k q (RootDatum.rootLattice C))
        (Sum.elim (Uq.F k q (RootDatum.rootLattice C))
          (Sum.elim (fun i => Uq.K k q (RootDatum.rootLattice C) (single i 1))
            fun i => Uq.K k q (RootDatum.rootLattice C) (single i (-1)))))
        (wordSubst k q C w (FreeAlgebra.ι k (Sum.inl i))) := by
  rw [wordSubst_apply]
  simp [Uq.braidImageE, Uq.posRootVector, rootVectorE]

/-- `T_w (E_i)` is `E_i` for the empty word. -/
theorem braidImageE_nil (i : I) :
    Uq.braidImageE k q C [] i = Uq.E k q (RootDatum.rootLattice C) i := by
  simp [braidImageE_eq_lift, wordSubst]

/-- `T_w T_j (E_i)` in terms of `T_w (E_j)` and `T_w (E_i)`, for `i ≠ j`. -/
theorem braidImageE_append_singleton (w : List I) {i j : I} (hij : i ≠ j) :
    Uq.braidImageE k q C (w ++ [j]) i = ∑ s ∈ Finset.range ((-C.cartan j i).toNat + 1),
      ((-1 : k) ^ s * (((q ^ C.d j) ^ (-(s : ℤ)) : kˣ) : k)) •
        (dividedPowerB (q ^ C.d j) (Uq.braidImageE k q C w j) ((-C.cartan j i).toNat - s) *
          Uq.braidImageE k q C w i *
          dividedPowerB (q ^ C.d j) (Uq.braidImageE k q C w j) s) := by
  have h : wordSubst k q C (w ++ [j]) (FreeAlgebra.ι k (Sum.inl i)) =
      wordSubst k q C w (braidSubst k q C j (FreeAlgebra.ι k (Sum.inl i))) := by
    simp only [wordSubst_apply, List.foldr_append, List.foldr_cons, List.foldr_nil]
  simp only [braidImageE_eq_lift]
  rw [h]
  simp only [braidSubst, FreeAlgebra.lift_ι_apply, Sum.elim_inl, if_neg hij, map_sum, map_smul,
    map_mul, map_dividedPower]

variable [DecidableEq J]

/-- The map of quantum groups carries `T_w (E_j)` of the restricted datum to that of the datum. -/
theorem restrictHom_braidImageE (w : List J) (j : J) :
    restrictHom hι k q (Uq.braidImageE k q (C.comap ι hι) w j) =
      Uq.braidImageE k q C (w.map ι) (ι j) := by
  let m : FreeAlgebra k (J ⊕ J ⊕ J ⊕ J) →ₐ[k] FreeAlgebra k (I ⊕ I ⊕ I ⊕ I) :=
    FreeAlgebra.lift k (FreeAlgebra.ι k ∘ Sum.map ι (Sum.map ι (Sum.map ι ι)))
  have hm : ∀ (l : J) (x : FreeAlgebra k (J ⊕ J ⊕ J ⊕ J)),
      m (braidSubst k q (C.comap ι hι) l x) = braidSubst k q C (ι l) (m x) := by
    intro l x
    have h : m.comp (braidSubst k q (C.comap ι hι) l) = (braidSubst k q C (ι l)).comp m := by
      refine FreeAlgebra.hom_ext (funext fun x => ?_)
      rcases x with a | a | a | a
      · by_cases h : a = l
        · simp [m, braidSubst, h]
        · simp [m, braidSubst, h, hι.ne h, map_dividedPower, CartanDatum.comap]
      · by_cases h : a = l
        · simp [m, braidSubst, h]
        · simp [m, braidSubst, h, hι.ne h, map_dividedPower, CartanDatum.comap]
      · simp [m, braidSubst, CartanDatum.comap]
      · simp [m, braidSubst, CartanDatum.comap]
    exact DFunLike.congr_fun h x
  have hw : ∀ (w : List J) (x : FreeAlgebra k (J ⊕ J ⊕ J ⊕ J)),
      m (wordSubst k q (C.comap ι hι) w x) = wordSubst k q C (w.map ι) (m x) := by
    intro w x
    rw [wordSubst_apply, wordSubst_apply]
    induction w with
    | nil => rfl
    | cons l w ih => rw [List.foldr_cons, hm, ih, List.map_cons, List.foldr_cons]
  rw [braidImageE_eq_lift, braidImageE_eq_lift]
  have h1 : m (FreeAlgebra.ι k (Sum.inl j)) = FreeAlgebra.ι k (Sum.inl (ι j)) := by simp [m]
  rw [← h1, ← hw]
  generalize wordSubst k q (C.comap ι hι) w _ = x
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine FreeAlgebra.hom_ext (funext fun x => ?_)
  rcases x with a | a | a | a <;> simp [m, -single_neg, mapDomain_single]

end Braid

end FurtherTheory.SymmetricPair
