import Canon.Lemmas.GoldmanTuraev.CyclicWords
import Canon.Lemmas.Links3.Proofs.KashiwaraVergne.Series

/-!
# Classes of series in the space of cyclic words

The proofs about the Kashiwara–Vergne problem use a space `Canon.CyclicWords K X` of cyclic words of
positive length, the quotient of the series in noncommuting variables by the constants and, in each
degree, the commutators. The class `Canon.CyclicWords.tr a` of a series `a` is its official class
`KV.Ass.cyclicClass` without the coefficient of the empty word.

## Main definitions

* `Published3.Links.KashiwaraVergne.cyclicWordsEquiv`: for finitely many variables, the space of
  cyclic words is the space of all families of coefficients on the nonempty cyclic words.

## Main results

* `Published3.Links.KashiwaraVergne.tr_eq_zero_iff`: the class of a series vanishes for the proofs
  exactly when its official class vanishes on the nonempty cyclic words.
* `Published3.Links.KashiwaraVergne.cyclicWordsEquiv_tr`: the isomorphism sends the class of a
  series to its official class.
* `Published3.Links.KashiwaraVergne.mk_eq_zero_iff_tr_eq_zero`: the other official space of cyclic
  words, `KV.tr`, has the same vanishing classes.
-/

open FreeAlgebra

namespace Published3.Links.KashiwaraVergne

variable {K : Type*} [Field K] {X : Type*}

/-- The family of coefficients of a noncommutative polynomial on cyclic words. -/
private noncomputable def toCycles : FreeAlgebra K X →ₗ[K] (Cycle X →₀ K) :=
  Finsupp.lmapDomain K K (fun w : FreeMonoid X => (↑(FreeMonoid.toList w) : Cycle X)) ∘ₗ
    (basisFreeMonoid K X).repr.toLinearMap

private theorem toCycles_basis (w : FreeMonoid X) :
    toCycles (basisFreeMonoid K X w) = Finsupp.single ↑(FreeMonoid.toList w) 1 := by
  simp [toCycles]

private theorem toCycles_mul_comm (p q : FreeAlgebra K X) :
    toCycles (p * q) = toCycles (q * p) := by
  have h : (LinearMap.mul K (FreeAlgebra K X)).compr₂ toCycles =
      (LinearMap.mul K (FreeAlgebra K X)).flip.compr₂ toCycles := by
    refine (basisFreeMonoid K X).ext fun u => (basisFreeMonoid K X).ext fun v => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.flip_apply,
      basisFreeMonoid_mul, toCycles_basis]
    congr 1
    exact Cycle.coe_eq_coe.2 List.isRotated_append
  exact LinearMap.congr_fun₂ h p q

private theorem toCycles_apply [DecidableEq X] (p : FreeAlgebra K X) (c : Cycle X) :
    toCycles p c =
      ∑ w ∈ c.lists.toFinset, (basisFreeMonoid K X).repr p (FreeMonoid.ofList w) := by
  have h : Finsupp.lapply c ∘ₗ toCycles =
      ∑ w ∈ c.lists.toFinset, (basisFreeMonoid K X).coord (FreeMonoid.ofList w) := by
    classical
    refine (basisFreeMonoid K X).ext fun v => ?_
    rw [LinearMap.comp_apply, toCycles_basis, Finsupp.lapply_apply, Finsupp.single_apply,
      LinearMap.sum_apply]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    have hv (w : List X) : v = FreeMonoid.ofList w ↔ FreeMonoid.toList v = w := Iff.rfl
    simp only [hv, Finset.sum_ite_eq, Multiset.mem_toFinset, Cycle.mem_lists_iff_coe_eq]
  have h' := LinearMap.congr_fun h p
  rwa [LinearMap.sum_apply] at h'

/-- A noncommutative polynomial is a combination of commutators exactly when its coefficients add
up to zero over every cyclic word. -/
private theorem mem_commutatorSpan_iff {p : FreeAlgebra K X} :
    p ∈ Canon.commutatorSpan K X ↔ toCycles p = 0 := by
  constructor
  · intro h
    refine (Submodule.span_le (p := LinearMap.ker toCycles)).2 ?_ h
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact (map_sub _ _ _).trans (sub_eq_zero.2 (toCycles_mul_comm a b))
  · intro h
    -- the word chosen from a cyclic word gives a map back to the quotient by the commutators
    let ψ : (Cycle X →₀ K) →ₗ[K] FreeAlgebra K X ⧸ Canon.commutatorSpan K X :=
      Finsupp.lift _ K _ fun c =>
        (Canon.commutatorSpan K X).mkQ (basisFreeMonoid K X (FreeMonoid.ofList (KV.cycleWord c)))
    have hψ : ψ ∘ₗ toCycles = (Canon.commutatorSpan K X).mkQ := by
      refine (basisFreeMonoid K X).ext fun w => ?_
      obtain ⟨i, hi⟩ := KV.exists_cycleWord_eq_rotate (FreeMonoid.toList w)
      rw [LinearMap.comp_apply, toCycles_basis, Finsupp.lift_apply,
        Finsupp.sum_single_index (by exact zero_smul _ _), one_smul, hi,
        List.rotate_eq_drop_append_take_mod, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq]
      refine Submodule.subset_span ⟨(basisFreeMonoid K X (FreeMonoid.ofList
        ((FreeMonoid.toList w).drop (i % (FreeMonoid.toList w).length))), basisFreeMonoid K X
          (FreeMonoid.ofList ((FreeMonoid.toList w).take (i % (FreeMonoid.toList w).length)))), ?_⟩
      simp only [basisFreeMonoid_mul, ← FreeMonoid.ofList_append, List.take_append_drop]
      rfl
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← hψ, LinearMap.comp_apply, h,
      map_zero]

/-- On a cyclic word the coefficient of a term of a series is that of the series when the degree is
the length of the word, and zero otherwise. -/
private theorem toCycles_component [DecidableEq X] (a : Canon.FreeSeries K X) (d : ℕ)
    (c : Cycle X) : toCycles (Canon.GradedCompletion.component d a) c =
      if c.length = d then KV.Ass.cyclicClass (seriesEquiv a) c else 0 := by
  have hlen : ∀ w ∈ c.lists.toFinset, w.length = c.length := fun w hw => by
    rw [← Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw), Cycle.length_coe]
  rw [toCycles_apply, KV.Ass.cyclicClass_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun w hw => ?_
    rw [KV.Ass.coeff_eq_repr_component, component_seriesEquiv, hlen w hw, h]
  · refine Finset.sum_eq_zero fun w hw => ?_
    exact repr_eq_zero_of_mem_gradedPart (Canon.GradedCompletion.component_mem d a)
      fun h' => h ((hlen w hw).symm.trans h')

/-- **Cyclic words.** The class of a series vanishes for the proofs exactly when its official class
vanishes on every nonempty cyclic word. -/
theorem tr_eq_zero_iff [DecidableEq X] (a : Canon.FreeSeries K X) :
    Canon.CyclicWords.tr K X a = 0 ↔
      ∀ c : Cycle X, c ≠ Cycle.nil → KV.Ass.cyclicClass (seriesEquiv a) c = 0 := by
  rw [Canon.CyclicWords.tr, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Canon.cyclicRelations, Submodule.mem_iInf]
  simp only [Submodule.mem_comap, mem_commutatorSpan_iff, DFunLike.ext_iff, toCycles_component,
    Finsupp.coe_zero, Pi.zero_apply, ite_eq_right_iff]
  constructor
  · intro h c hc
    have hpos : c.length ≠ 0 := by
      induction c using Quotient.inductionOn with
      | h w => exact fun h0 => hc (congrArg Cycle.ofList (List.length_eq_zero_iff.1 h0))
    exact h (c.length - 1) c (by omega)
  · rintro h k c hk
    exact h c (by rintro rfl; simp at hk)

/-- The official class of a series without the coefficient of the empty word. -/
private noncomputable def classOfNonempty [DecidableEq X] :
    Canon.FreeSeries K X →ₗ[K] ({c : Cycle X // c ≠ Cycle.nil} → K) :=
  LinearMap.funLeft K K Subtype.val ∘ₗ KV.Ass.cyclicClass ∘ₗ seriesEquiv.toLinearMap

private theorem ker_classOfNonempty [DecidableEq X] :
    LinearMap.ker (classOfNonempty (K := K) (X := X)) = Canon.cyclicRelations K X := by
  ext a
  rw [← (Canon.cyclicRelations K X).ker_mkQ, LinearMap.mem_ker, LinearMap.mem_ker]
  refine Iff.trans ?_ (tr_eq_zero_iff a).symm
  exact funext_iff.trans Subtype.forall

private theorem classOfNonempty_surjective [DecidableEq X] [Finite X] :
    Function.Surjective (classOfNonempty (K := K) (X := X)) := by
  classical
  intro g
  -- put the coefficient of a cyclic word on the word chosen from it
  obtain ⟨f, hf⟩ := KV.Ass.exists_coeff_eq (K := K) (X := X) fun w =>
    if h : (↑w : Cycle X) ≠ Cycle.nil then if w = KV.cycleWord ↑w then g ⟨↑w, h⟩ else 0 else 0
  refine ⟨seriesEquiv.symm f, funext fun ⟨c, hc⟩ => ?_⟩
  show KV.Ass.cyclicClass (seriesEquiv (seriesEquiv.symm f)) c = _
  rw [AlgEquiv.apply_symm_apply, KV.Ass.cyclicClass_apply, Finset.sum_eq_single (KV.cycleWord c)]
  · rw [hf, KV.coe_cycleWord, dif_pos hc, if_pos rfl]
  · intro w hw hwc
    obtain rfl := Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw)
    rw [hf, dif_pos hc, if_neg hwc]
  · intro h
    exact absurd (Multiset.mem_toFinset.2 (Cycle.mem_lists_iff_coe_eq.2 (KV.coe_cycleWord c))) h

/-- **Isomorphism.** For finitely many variables the space of cyclic words of the proofs is the
space of all families of coefficients on the nonempty cyclic words. -/
noncomputable def cyclicWordsEquiv [DecidableEq X] [Finite X] :
    Canon.CyclicWords K X ≃ₗ[K] ({c : Cycle X // c ≠ Cycle.nil} → K) :=
  LinearEquiv.ofBijective
    ((Canon.cyclicRelations K X).liftQ classOfNonempty ker_classOfNonempty.ge)
    ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ ker_classOfNonempty.le),
      fun g => (classOfNonempty_surjective g).imp' Submodule.Quotient.mk fun _ h => h⟩

/-- The isomorphism sends the class of a series for the proofs to its official class. -/
theorem cyclicWordsEquiv_tr [DecidableEq X] [Finite X] (a : Canon.FreeSeries K X)
    (c : {c : Cycle X // c ≠ Cycle.nil}) :
    cyclicWordsEquiv (Canon.CyclicWords.tr K X a) c = KV.Ass.cyclicClass (seriesEquiv a) c :=
  rfl

/-- The sum over all rotations of a word is a positive multiple of the sum over the different words
in its cyclic word. -/
private theorem sum_rotate_eq [DecidableEq X] (f : KV.Ass K X) {w : List X} (hw : w ≠ []) :
    ∃ m : ℕ, m ≠ 0 ∧ ∑ i ∈ Finset.range w.length, KV.Ass.coeff (w.rotate i) f =
      m * KV.Ass.cyclicClass f ↑w := by
  refine ⟨((Finset.range w.length).filter fun i => w.rotate i = w).card, ?_, ?_⟩
  · exact Finset.card_ne_zero_of_mem (Finset.mem_filter.2
      ⟨Finset.mem_range.2 (List.length_pos_of_ne_nil hw), w.rotate_zero⟩)
  · have hmaps : ∀ i ∈ Finset.range w.length, w.rotate i ∈ (↑w : Cycle X).lists.toFinset :=
      fun i _ => Multiset.mem_toFinset.2 (Cycle.mem_lists_iff_coe_eq.2 (KV.coe_rotate w i))
    rw [KV.Ass.cyclicClass_apply, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
      nsmul_eq_mul]
    congr 2
    obtain ⟨j, rfl⟩ := (Cycle.coe_eq_coe.1
      (Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hv))).symm
    -- the rotations that give `w.rotate j` are those that give `w`, shifted by `j`
    have h := Finset.sum_range_add_of_periodic
      (fun i => if w.rotate i = w.rotate j then 1 else 0) w.length j
      fun i => by rw [List.rotate_add_length_right]
    simp only [← List.rotate_rotate, List.rotate_eq_rotate] at h
    rw [Finset.card_filter, Finset.card_filter, h]

/-- In characteristic zero and for finitely many variables, the class of a series vanishes for the
proofs exactly when it vanishes in the official space `KV.tr K X`. -/
theorem mk_eq_zero_iff_tr_eq_zero [Finite X] [CharZero K] (a : Canon.FreeSeries K X) :
    KV.tr.mk (seriesEquiv a) = 0 ↔ Canon.CyclicWords.tr K X a = 0 := by
  classical
  rw [tr_eq_zero_iff, KV.tr.mk_eq_zero_iff_sum_coeff_rotate]
  constructor
  · intro h c hc
    induction c using Quotient.inductionOn with
    | h w =>
      have hw : w ≠ [] := fun h0 => hc (congrArg Cycle.ofList h0)
      obtain ⟨m, hm, h'⟩ := sum_rotate_eq (seriesEquiv a) hw
      exact (mul_eq_zero.1 (h'.symm.trans (h w hw))).resolve_left (Nat.cast_ne_zero.2 hm)
  · intro h w hw
    obtain ⟨m, -, h'⟩ := sum_rotate_eq (seriesEquiv a) hw
    rw [h', h _ fun h0 => hw ((Cycle.coe_eq_nil w).1 h0), mul_zero]

end Published3.Links.KashiwaraVergne
