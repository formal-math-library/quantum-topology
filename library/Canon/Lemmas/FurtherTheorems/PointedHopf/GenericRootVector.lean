import Canon.Lemmas.FurtherTheorems.PointedHopf.ComponentRootVector

/-!
# Generic root vectors

Lusztig's root vectors of the quantum group with a transcendental parameter `v` are polynomials in
the generators `E i`.  Their coefficients can be taken without pole at a good value `ζ` of the
parameter, and their values at `ζ` give the root vectors of the De Concini–Kac form.

## Main definitions

* `FurtherTheorems.PointedHopf.wordSum`: a polynomial in noncommuting variables by its coefficients.

## Main statements

* `FurtherTheorems.PointedHopf.exists_wordSum_eq_posRootVector`: the coefficients.
* `FurtherTheorems.PointedHopf.toSpec_wordSum_eq_posRootVector`: the values at `ζ`.
-/

noncomputable section

open QuantumGroup QuantumGroup.Uq FreeAlgebra GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf

section WordSum

variable {ι A K : Type*} [AddCommMonoid A] [Field K]

/-- The polynomial `∑ f (c m) m` in noncommuting variables, with the words `m`. -/
def wordSum (f : A → K) (c : List ι →₀ A) : FreeAlgebra K ι :=
  c.sum fun m a => f a • wordProd m

/-- The value of a polynomial given by its coefficients. -/
theorem lift_wordSum {B : Type*} [Ring B] [Algebra K B] (e : ι → B) (f : A → K) (c : List ι →₀ A) :
    lift K e (wordSum f c) = c.sum fun m a => f a • (m.map e).prod := by
  rw [wordSum, map_finsuppSum]
  refine Finsupp.sum_congr fun m _ => ?_
  rw [map_smul, wordProd, map_list_prod, List.map_map]
  simp [Function.comp_def]

/-- The difference of two monomials. -/
theorem wordSum_single_sub_single {R : Type*} [CommRing R] (f : R →+* K) (m m' : List ι) (a b : R) :
    wordSum f (Finsupp.single m a - Finsupp.single m' b) =
      f a • wordProd m - f b • wordProd m' := by
  rw [wordSum, Finsupp.sum_sub_index fun m a b => by rw [map_sub, sub_smul],
    Finsupp.sum_single_index (by rw [map_zero, zero_smul]),
    Finsupp.sum_single_index (by rw [map_zero, zero_smul])]

/-- A polynomial all of whose words have the same degree is homogeneous. -/
theorem wordSum_mem_freePiece [DecidableEq ι] {v : ι → ℤ} (f : A → K) {c : List ι →₀ A}
    (hc : ∀ m ∈ c.support, wordDegree m = v) : wordSum f c ∈ freePiece K v :=
  sum_mem fun m hm => Submodule.smul_mem _ _ (hc m hm ▸ wordProd_mem_freePiece m)

/-- A polynomial whose words have letters with a property is one in these letters. -/
theorem exists_mapDomain_eq {p : ι → Prop} {c : List ι →₀ A} (hc : ∀ m ∈ c.support, ∀ i ∈ m, p i) :
    ∃ c' : List {i // p i} →₀ A, c'.mapDomain (List.map Subtype.val) = c :=
  ⟨c.comapDomain _ (List.map_injective_iff.2 Subtype.val_injective).injOn,
    Finsupp.mapDomain_comapDomain _ (List.map_injective_iff.2 Subtype.val_injective) _
      fun m hm => ⟨m.attachWith p (hc m hm), List.attachWith_map_subtype_val _⟩⟩

/-- A polynomial in letters with a property as one in all letters. -/
theorem wordSum_mapDomain {p : ι → Prop} {F : Type*} [FunLike F A K] [AddMonoidHomClass F A K]
    (f : F) (c : List {i // p i} →₀ A) :
    wordSum f (c.mapDomain (List.map Subtype.val)) = incl (wordSum f c) := by
  rw [wordSum, Finsupp.sum_mapDomain_index_inj (List.map_injective_iff.2 Subtype.val_injective),
    wordSum, map_finsuppSum]
  refine Finsupp.sum_congr fun m _ => ?_
  rw [map_smul]
  simp [wordProd, map_list_prod, Function.comp_def]

end WordSum

variable {ι k : Type*} [Field k] {C : CartanDatum ι} {ζ : kˣ}

/-- The value at `ζ` of a polynomial in the generators `E i` with coefficients that are regular
there. -/
theorem exists_dckLocalMk_eq (c : List ι →₀ regularAt k (ζ : k)) :
    ∃ y : dckLocalForm k C ζ, (y : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
        lift (RatFunc k) (Uq.E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))
          (wordSum (algebraMap (regularAt k (ζ : k)) (RatFunc k)) c) ∧
      dckLocalMk k C ζ y = toSpec C ζ (wordSum (evalAt k (ζ : k)) c) := by
  refine ⟨c.sum fun m a => localSMul a (m.map (localE C ζ)).prod, ?_, ?_⟩
  · rw [lift_wordSum, ← Subalgebra.coe_val, map_finsuppSum]
    refine Finsupp.sum_congr fun m _ => ?_
    change (c m : RatFunc k) • (dckLocalForm k C ζ).val (List.prod _) = _
    rw [map_list_prod, List.map_map]
    rfl
  · rw [toSpec, lift_wordSum, map_finsuppSum]
    refine Finsupp.sum_congr fun m _ => ?_
    rw [dckLocalMk_localSMul, map_list_prod, List.map_map]
    exact congrArg (_ • List.prod ·) (List.map_congr_left fun i _ => dckLocalMk_localE i)

variable [Fintype ι] [DecidableEq ι] {w : List ι}

/-- **The value at `ζ` of a generic root vector** is the root vector of the De Concini–Kac form. -/
theorem toSpec_wordSum_eq_posRootVector (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ)
    {c : List ι →₀ regularAt k (ζ : k)} {r : Fin w.length}
    (h : lift (RatFunc k) (Uq.E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))
        (wordSum (algebraMap (regularAt k (ζ : k)) (RatFunc k)) c) =
      Uq.posRootVector (RatFunc k) (genericParameter k) C w r) :
    toSpec C ζ (wordSum (evalAt k (ζ : k)) c) =
      deConciniKacSpecialization.posRootVector k C ζ w r := by
  obtain ⟨x, hx, hx'⟩ := (specRootVector_eq hζ hC w r).1
  obtain ⟨y, hy, hy'⟩ := exists_dckLocalMk_eq (C := C) c
  rw [← hx', ← hy']
  exact congrArg _ (Subtype.ext (hy.trans (h.trans hx.symm)))

/-- **Generic root vectors** are homogeneous polynomials in the generators `E i`, with coefficients
that are regular at `ζ`. -/
theorem exists_wordSum_eq_posRootVector (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ)
    (hw : C.IsLongestWord w) (r : Fin w.length) :
    ∃ c : List ι →₀ regularAt k (ζ : k), (∀ m ∈ c.support, wordDegree m = C.wordRoot w r) ∧
      lift (RatFunc k) (Uq.E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))
          (wordSum (algebraMap (regularAt k (ζ : k)) (RatFunc k)) c) =
        Uq.posRootVector (RatFunc k) (genericParameter k) C w r := by
  classical
  have hq := Uq.genericParameter_not_root (k := k)
  have hm : Uq.posRootVector (RatFunc k) (genericParameter k) C w r =
      OrderedMonomial.monoInc (Uq.E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))
        (Uq.braidHomFamily hC hq) w (Pi.single r 1) := by
    rw [(Uq.rootVector_eq_foldr_braid hC hq w r).1, OrderedMonomial.monoInc_single]
    rfl
  have hdeg := Uq.monoInc_mem_gradedPart hC hq w (Pi.single r 1)
  rw [← hm, CartanDatum.wordWeight_apply, Finset.sum_eq_single r
    (fun s _ hs => by rw [Pi.single_eq_of_ne hs, zero_smul]) (by simp),
    Pi.single_eq_same, one_smul] at hdeg
  have hpos : Uq.posRootVector (RatFunc k) (genericParameter k) C w r ∈
      Subalgebra.toSubmodule (dckPos (regularAt k (ζ : k)) (genericParameter k) C) := by
    rw [hm, ← Uq.span_monoInc_eq_dckPos (Uq.isFormRing_regularAt hζ) hC hq hw]
    exact Submodule.subset_span ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : Uq.posRootVector (RatFunc k) (genericParameter k) C w r ∈
      LinearMap.range (Finsupp.linearCombination (regularAt k (ζ : k)) fun m : List ι =>
        (m.map (Uq.E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))).prod) := by
    rw [Finsupp.range_linearCombination]
    rw [dckPos, Algebra.adjoin_eq_span] at hpos
    refine Submodule.span_mono (fun y hy => ?_) hpos
    induction hy using Submonoid.closure_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ⟨[i], by simp⟩
    | one => exact ⟨[], rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨m, rfl⟩ := ha
      obtain ⟨m', rfl⟩ := hb
      exact ⟨m ++ m', by simp⟩
  have hd (m : List ι) : (m.map (RootDatum.rootLattice C).root).sum = C.wordRoot w r ↔
      wordDegree m = C.wordRoot w r := by
    rw [← DFunLike.coe_fn_eq]
    refine Eq.congr_left ?_
    induction m with
    | nil => ext j; simp
    | cons i m ih =>
      rw [List.map_cons, List.sum_cons, Finsupp.coe_add, ih, wordDegree_cons,
        LatticeDatum.rootLattice_root, Finsupp.single_eq_pi_single]
  refine ⟨c.filter fun m => wordDegree m = C.wordRoot w r,
    fun m hm => by_contra fun h => Finsupp.mem_support_iff.1 hm (Finsupp.filter_apply_neg _ c h),
    ?_⟩
  have h := Uq.degreeProj_of_mem _ _ _ hdeg (C.wordRoot w r)
  rw [if_pos rfl] at h
  rw [lift_wordSum, ← h, ← hc, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum,
    Finsupp.support_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  change _ = Uq.degreeProj _ _ _ _ ((c m : RatFunc k) • (m.map _).prod)
  rw [map_smul, Uq.degreeProj_of_mem _ _ _ (Uq.prod_E_mem_gradedPart _ _ m)]
  by_cases hm : wordDegree m = C.wordRoot w r
  · rw [if_pos hm, if_pos ((hd m).2 hm), Finsupp.filter_apply_pos _ c hm]
    rfl
  · rw [if_neg hm, if_neg fun h => hm ((hd m).1 h), smul_zero]

end FurtherTheorems.PointedHopf
