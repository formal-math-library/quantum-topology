import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.ReflectionModel
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The reflection theorem for Nichols algebras of diagonal type

Reflecting a large braiding with finite Nichols algebra at an index keeps the graded dimension up
to the change of degrees on the kernel of the derivation at that index.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.kerHilbert`: the dimensions of the parts of the kernel.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.finrank_piece_reflect_le`: one inequality, from the
  model.
* `GarsideBaxter.FiniteGeneration.Pointed.exists_hilbert_factor`: **the reflection theorem**.
-/

noncomputable section

open FreeAlgebra Finset

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k] [DecidableEq ι] {q : ι → ι → k} {i : ι}

omit [DecidableEq ι] in
/-- A linear map vanishing on the kernel of another factors through it. -/
theorem exists_comp_eq {V W U : Type*} [AddCommMonoid V] [Module k V] [AddCommMonoid W]
    [Module k W] [AddCommMonoid U] [Module k U] (e : V →ₗ[k] W) (m : V →ₗ[k] U)
    (h : LinearMap.ker e ≤ LinearMap.ker m) : ∃ g : W →ₗ[k] U, ∀ v, g (e v) = m v := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup U := Module.addCommMonoidToAddCommGroup k
  obtain ⟨g, hg⟩ := LinearMap.exists_extend
    ((LinearMap.ker e).liftQ m h ∘ₗ e.quotKerEquivRange.symm.toLinearMap)
  refine ⟨g, fun v => ?_⟩
  refine (LinearMap.congr_fun hg ⟨e v, LinearMap.mem_range_self e v⟩).trans ?_
  simp [LinearMap.quotKerEquivRange_symm_apply_image e v (LinearMap.mem_range_self e v)]

/-! ### Degrees -/

variable (q) in
/-- A left derivation lowers the degree. -/
theorem leftD_mem_freePiece (l : ι) {v : ι → ℤ} {u : FreeAlgebra k ι}
    (hu : u ∈ freePiece k v) : leftD q l u ∈ freePiece k (v - Pi.single l 1) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil =>
      rw [wordProd_nil, ← map_one (algebraMap k (FreeAlgebra k ι)), leftD_algebraMap]
      exact zero_mem _
    | cons j w ih =>
      have hj : FreeAlgebra.ι k j ∈ freePiece k (Pi.single j (1 : ℤ)) := by
        simpa [wordProd, wordDegree_cons] using wordProd_mem_freePiece (k := k) [j]
      rw [wordProd_cons, leftD_mul, leftD_ι, wordDegree_cons, scaleHom_ι, smul_mul_assoc]
      refine add_mem ?_ (Submodule.smul_mem _ _ (by
        simpa [add_sub_assoc] using mul_mem_freePiece hj ih))
      by_cases h : j = l
      · simpa [h] using wordProd_mem_freePiece (k := k) w
      · simp [h]
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul r x _ hx => simpa using Submodule.smul_mem _ r hx

/-- A string is homogeneous and in the kernel of the derivation. -/
theorem string_mem_derivKerPiece {j : ι} (hj : j ≠ i) (n : ℕ) :
    string q i j n ∈ derivKerPiece q i ((n : ℤ) • Pi.single i 1 + Pi.single j 1) :=
  ⟨string_mem_derivKer hj n, string_mem_piece i j n⟩

/-- Degrees add under products in the kernel. -/
theorem mul_mem_derivKerPiece {v w : ι → ℤ} {b c : NullQuotient q}
    (hb : b ∈ derivKerPiece q i v) (hc : c ∈ derivKerPiece q i w) :
    b * c ∈ derivKerPiece q i (v + w) := by
  obtain ⟨hb₁, u, hu, rfl⟩ := hb
  obtain ⟨hc₁, u', hu', rfl⟩ := hc
  exact ⟨Subalgebra.mul_mem _ hb₁ hc₁, u * u', mul_mem_freePiece hu hu', map_mul (nullMk q) u u'⟩

/-- The twist keeps the degrees of the kernel. -/
theorem twistQ_mem_derivKerPiece {v : ι → ℤ} {b : NullQuotient q}
    (hb : b ∈ derivKerPiece q i v) : twistQ q i b ∈ derivKerPiece q i v := by
  obtain ⟨hb₁, u, hu, rfl⟩ := hb
  exact ⟨twistQ_mem_derivKer hb₁, _, scaleHom_mem_freePiece _ hu, (scaleQ_nullMk _ u).symm⟩

/-- The lowering derivation lowers the degree by one step. -/
theorem lowerQ_mem_derivKerPiece {v : ι → ℤ} {b : NullQuotient q}
    (hb : b ∈ derivKerPiece q i v) :
    lowerQ q i b ∈ derivKerPiece q i (v - Pi.single i 1) := by
  obtain ⟨hb₁, u, hu, rfl⟩ := hb
  exact ⟨lowerQ_mem_derivKer hb₁, _,
    leftD_mem_freePiece q i (scaleHom_mem_freePiece (fun l => (q l i)⁻¹) hu),
    by simp [lowerQ_apply, twistQ]⟩

variable (q i) in
/-- The elements of the model of old degree `d`. -/
def modelPiece (d : ι → ℤ) : Submodule k (ℕ →₀ NullQuotient q) :=
  ⨅ n : ℕ, (derivKerPiece q i (d + (n : ℤ) • Pi.single i 1)).comap (Finsupp.lapply n)

/-- The pieces of the model, coefficient by coefficient. -/
theorem mem_modelPiece {d : ι → ℤ} {m : ℕ →₀ NullQuotient q} : m ∈ modelPiece q i d ↔
    ∀ n : ℕ, m n ∈ derivKerPiece q i (d + (n : ℤ) • Pi.single i 1) := by
  simp [modelPiece]

/-- The degree of a monomial of the model. -/
theorem single_mem_modelPiece {d : ι → ℤ} {n : ℕ} {b : NullQuotient q}
    (hb : b ∈ derivKerPiece q i (d + (n : ℤ) • Pi.single i 1)) :
    Finsupp.single n b ∈ modelPiece q i d := mem_modelPiece.2 fun l => by
  by_cases h : n = l
  · subst h; simpa using hb
  · simp [h]

/-- The shift lowers the degree of the model by one step. -/
theorem shiftModel_mem_modelPiece {d : ι → ℤ} {m : ℕ →₀ NullQuotient q}
    (hm : m ∈ modelPiece q i d) : shiftModel q m ∈ modelPiece q i (d - Pi.single i 1) := by
  refine mem_modelPiece.2 ?_
  rintro (_ | n)
  · rw [shiftModel, Finsupp.lmapDomain_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
    exact zero_mem _
  · rw [shiftModel, Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply (add_left_injective 1)]
    convert mem_modelPiece.1 hm n using 2
    push_cast
    module

/-- The product adds degrees. -/
theorem mulModel_mem_modelPiece {w d : ι → ℤ} {b : NullQuotient q}
    (hb : b ∈ derivKerPiece q i w) {m : ℕ →₀ NullQuotient q} (hm : m ∈ modelPiece q i d) :
    mulModel q i b m ∈ modelPiece q i (w + d) := by
  rw [← Finsupp.sum_single m, Finsupp.sum, map_sum]
  refine sum_mem fun n _ => ?_
  suffices h : ∀ (n : ℕ) (w d : ι → ℤ), ∀ b ∈ derivKerPiece q i w,
      ∀ c ∈ derivKerPiece q i (d + (n : ℤ) • Pi.single i 1),
      mulModel q i b (Finsupp.single n c) ∈ modelPiece q i (w + d) from
    h n w d b hb _ (mem_modelPiece.1 hm n)
  intro n
  clear! m
  induction n with
  | zero =>
    intro w d b hb c hc
    rw [mulModel_single_zero]
    exact single_mem_modelPiece (by simpa [add_assoc] using mul_mem_derivKerPiece hb hc)
  | succ n ih =>
    intro w d b hb c hc
    have hc' : c ∈ derivKerPiece q i (d + Pi.single i 1 + (n : ℤ) • Pi.single i 1) := by
      convert hc using 2
      push_cast
      module
    rw [← shiftModel_single, mulModel_shiftModel]
    refine add_mem ?_ ?_
    · have h := shiftModel_mem_modelPiece (ih _ _ _ (twistQ_mem_derivKerPiece hb) c hc')
      rwa [show w + (d + Pi.single i 1) - Pi.single i 1 = w + d by abel] at h
    · have h := ih _ _ _ (lowerQ_mem_derivKerPiece hb) c hc'
      rwa [show w - Pi.single i 1 + (d + Pi.single i 1) = w + d by abel] at h

variable [Fintype ι]

/-- The action of a homogeneous element on the unit has the reflected degree. -/
theorem modelRep_mem_modelPiece {v : ι → ℤ} {u : FreeAlgebra k ι} (hu : u ∈ freePiece k v) :
    modelRep q i u (Finsupp.single 0 1) ∈ modelPiece q i (reflectDegree q i v) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil =>
      rw [wordProd_nil, wordDegree_nil, map_zero, map_one, Module.End.one_apply]
      exact single_mem_modelPiece ⟨(derivKer q i).one_mem, 1,
        by simpa using wordProd_mem_freePiece (k := k) ([] : List ι), map_one (nullMk q)⟩
    | cons j w ih =>
      rw [wordProd_cons, map_mul, Module.End.mul_apply, wordDegree_cons, map_add,
        reflectDegree_single]
      by_cases hj : j = i
      · rw [hj, modelRep_ι_self, reflectBasis_self, neg_add_eq_sub]
        exact shiftModel_mem_modelPiece ih
      · rw [modelRep_ι_of_ne hj, reflectBasis_of_ne q hj, add_comm (Pi.single j (1 : ℤ) : ι → ℤ)]
        exact mulModel_mem_modelPiece (string_mem_derivKerPiece hj _) ih
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ r hx

/-! ### The inequality -/

variable [Module.Finite k (NullQuotient q)] [CharZero k]

variable (q i) in
/-- The values on the unit of the model determine the class in the reflected Nichols algebra. -/
theorem exists_fromModel (hq : IsLargeBraiding q) :
    ∃ g : (ℕ →₀ NullQuotient q) →ₗ[k] NullQuotient (reflect q i),
      (∀ u, g (modelRep q i u (Finsupp.single 0 1)) = nullMk (reflect q i) u) ∧
      ∀ (n : ℕ), ∀ b ∈ derivKer q i, g (Finsupp.single n b) =
        gen (reflect q i) i ^ n * g (Finsupp.single 0 b) := by
  let e : FreeAlgebra k ι →ₗ[k] ℕ →₀ NullQuotient q :=
    LinearMap.applyₗ (Finsupp.single 0 1) ∘ₗ (modelRep q i).toLinearMap
  obtain ⟨g, h1⟩ := exists_comp_eq e (nullMk (reflect q i)).toLinearMap
    fun u hu => nullMk_eq_zero_iff.2 (isNull_of_modelRep_eq_zero hq hu)
  refine ⟨g, h1, fun n b hb => ?_⟩
  obtain ⟨u, hu⟩ := exists_modelRep_eq_mulModel hq hb
  have h0 : modelRep q i u (Finsupp.single 0 1) = Finsupp.single 0 b := by simp [hu]
  have hn : ∀ n : ℕ, modelRep q i (FreeAlgebra.ι k i ^ n * u) (Finsupp.single 0 1) =
      Finsupp.single n b := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [pow_succ', mul_assoc, map_mul, Module.End.mul_apply, ih, modelRep_ι_self,
        shiftModel_single]
  conv_lhs => rw [← hn n]
  rw [← h0]
  refine (h1 _).trans ?_
  simp only [AlgHom.toLinearMap_apply, map_mul, map_pow]
  exact congrArg (gen _ i ^ n * ·) (h1 u).symm

/-- The powers of the reflected generator above the order vanish. -/
theorem gen_reflect_pow_eq_zero {n : ℕ} (hn : orderOf (q i i) ≤ n) :
    gen (reflect q i) i ^ n = 0 := by
  have hN := orderOf_diag_pos (q := q) i
  refine gen_pow_eq_zero_iff.2 ⟨orderOf (q i i) - 1, by omega, ?_⟩
  rw [reflect_diag, Nat.sub_add_cancel hN,
    geom_sum_eq_zero_iff_orderOf_dvd (diag_ne_one (q := q) i)]

/-- **One inequality of the reflection theorem.** -/
theorem finrank_piece_reflect_le (hq : IsLargeBraiding q) (v : ι → ℤ) :
    Module.finrank k (piece (reflect q i) v) ≤ ∑ n ∈ range (orderOf (q i i)),
      Module.finrank k (derivKerPiece q i (reflectDegree q i v + (n : ℤ) • Pi.single i 1)) := by
  classical
  obtain ⟨g, hg, hgn⟩ := exists_fromModel q i hq
  let N := orderOf (q i i)
  let T := fun n : Fin N => derivKerPiece q i (reflectDegree q i v + ((n : ℕ) : ℤ) • Pi.single i 1)
  let f : ((n : Fin N) → T n) →ₗ[k] NullQuotient (reflect q i) :=
    ∑ n : Fin N, g ∘ₗ Finsupp.lsingle (n : ℕ) ∘ₗ (T n).subtype ∘ₗ LinearMap.proj n
  have hle : piece (reflect q i) v ≤ LinearMap.range f := by
    rintro _ ⟨u, hu, rfl⟩
    have hm := modelRep_mem_modelPiece (q := q) (i := i) hu
    refine ⟨fun n => ⟨_, mem_modelPiece.1 hm n⟩, ?_⟩
    change _ = nullMk (reflect q i) u
    rw [← hg u]
    generalize modelRep q i u (Finsupp.single 0 1) = m at hm ⊢
    conv_rhs => rw [← Finsupp.sum_single m, Finsupp.sum, map_sum]
    have hz : ∀ n : ℕ, m n = 0 ∨ N ≤ n → g (Finsupp.single n (m n)) = 0 := by
      rintro n (h | h)
      · simp [h]
      · rw [hgn n _ (mem_modelPiece.1 hm n).1, gen_reflect_pow_eq_zero h, zero_mul]
    simp only [f, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Submodule.subtype_apply, Finsupp.lsingle_apply]
    rw [Fin.sum_univ_eq_sum_range fun n => g (Finsupp.single n (m n))]
    refine (sum_subset (Finset.subset_union_left (s₁ := range N) (s₂ := m.support))
      fun n _ hn => hz n (Or.inr (by simpa using hn))).trans
      (sum_subset Finset.subset_union_right fun n _ hn => hz n (Or.inl (by simpa using hn))).symm
  have : ∀ n, Module.Free k (T n) := fun n =>
    @Module.Free.of_divisionRing k _ _ (Submodule.addCommGroup _) _
  refine (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le f).trans ?_)
  rw [Module.finrank_pi_fintype, ← Fin.sum_univ_eq_sum_range]

/-- The reflected Nichols algebra is finite. -/
theorem finite_nullQuotient_reflect (hq : IsLargeBraiding q) :
    Module.Finite k (NullQuotient (reflect q i)) := by
  classical
  obtain ⟨g, hg, hgn⟩ := exists_fromModel q i hq
  let N := orderOf (q i i)
  let f : (Fin N → NullQuotient q) →ₗ[k] NullQuotient (reflect q i) :=
    ∑ n : Fin N, g ∘ₗ Finsupp.lsingle (n : ℕ) ∘ₗ LinearMap.proj n
  refine Module.Finite.of_surjective f fun b => ?_
  obtain ⟨u, rfl⟩ := nullMk_surjective _ b
  set m := modelRep q i u (Finsupp.single 0 1) with hm_def
  have hm : m ∈ modelKer q i := modelRep_mem_modelKer u _ (single_mem_modelKer (one_mem _) 0)
  refine ⟨fun n => m n, ?_⟩
  rw [← hg u, ← hm_def]
  conv_rhs => rw [← Finsupp.sum_single m, Finsupp.sum, map_sum]
  have hz : ∀ n : ℕ, m n = 0 ∨ N ≤ n → g (Finsupp.single n (m n)) = 0 := by
    rintro n (h | h)
    · simp [h]
    · rw [hgn n _ (hm n), gen_reflect_pow_eq_zero h, zero_mul]
  simp only [f, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Finsupp.lsingle_apply]
  rw [Fin.sum_univ_eq_sum_range fun n => g (Finsupp.single n (m n))]
  exact (sum_subset (Finset.subset_union_left (s₁ := range N) (s₂ := m.support))
    fun n _ hn => hz n (Or.inr (by simpa using hn))).trans
    (sum_subset Finset.subset_union_right fun n _ hn => hz n (Or.inl (by simpa using hn))).symm

/-! ### The equality -/

omit [Fintype ι] [CharZero k] in
/-- Only finitely many pieces of the kernel are non-zero. -/
theorem finite_derivKerPiece_ne_bot : {v | derivKerPiece q i v ≠ ⊥}.Finite :=
  (finite_ne_bot q).subset fun _ hv h => hv (by rw [derivKerPiece, h, inf_bot_eq])

variable (q i) in
/-- The dimensions of the parts of the kernel, as a formal sum. -/
def kerHilbert : AddMonoidAlgebra ℤ (ι → ℤ) :=
  ∑ v ∈ (finite_derivKerPiece_ne_bot (q := q) (i := i)).toFinset,
    AddMonoidAlgebra.single v (Module.finrank k (derivKerPiece q i v) : ℤ)

omit [CharZero k] [Fintype ι] in
/-- The coefficients of the Hilbert series of the kernel are the dimensions of its pieces. -/
theorem coeff_kerHilbert (v : ι → ℤ) :
    (kerHilbert q i).coeff v = Module.finrank k (derivKerPiece q i v) := by
  classical
  rw [kerHilbert, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
    rw [Submodule.finrank_eq_zero.2 h, Nat.cast_zero]

omit [Field k] [DecidableEq ι] [Fintype ι] in
/-- The coefficients of the product with a geometric sum. -/
theorem coeff_geomSum_mul (e : ι → ℤ) (N : ℕ) (P : AddMonoidAlgebra ℤ (ι → ℤ)) (v : ι → ℤ) :
    (geomSum e N * P).coeff v = ∑ n ∈ range N, P.coeff (v - (n : ℤ) • e) := by
  rw [geomSum, sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine sum_congr rfl fun n _ => ?_
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

omit [Fintype ι] in
/-- The graded dimension is the geometric sum times that of the kernel. -/
theorem hilbert_eq_geomSum_mul :
    hilbert q = geomSum (Pi.single i 1) (orderOf (q i i)) * kerHilbert q i := by
  ext v
  rw [hilbert_apply, coeff_geomSum_mul, finrank_piece_eq_sum (i := i), Nat.cast_sum]
  exact sum_congr rfl fun n _ => (coeff_kerHilbert _).symm

omit [Module.Finite k (NullQuotient q)] [CharZero k] in
/-- The reflection of degrees is an involution. -/
theorem reflectDegree_reflectDegree (v : ι → ℤ) :
    reflectDegree q i (reflectDegree q i v) = v := by
  ext b
  by_cases hb : b = i
  · subst hb
    rw [reflectDegree_apply_self, reflectDegree_apply_self, sum_congr rfl fun a ha =>
      congrArg ((stringLength q b a : ℤ) * ·) (reflectDegree_apply_of_ne q
        (Finset.ne_of_mem_erase ha) v)]
    abel
  · rw [reflectDegree_apply_of_ne q hb, reflectDegree_apply_of_ne q hb]

omit [Module.Finite k (NullQuotient q)] [CharZero k] in
/-- The coefficients of a series moved by the reflection. -/
theorem coeff_mapDomain_reflectDegree (P : AddMonoidAlgebra ℤ (ι → ℤ)) (v : ι → ℤ) :
    (AddMonoidAlgebra.mapDomain (reflectDegree q i) P).coeff v =
      P.coeff (reflectDegree q i v) := by
  conv_lhs => rw [← reflectDegree_reflectDegree (q := q) (i := i) v]
  rw [AddMonoidAlgebra.coeff_mapDomain]
  exact Finsupp.mapDomain_apply (Function.Involutive.injective reflectDegree_reflectDegree) _ _

/-- The reflection does not lower the graded dimension of the kernel side. -/
theorem coeff_hilbert_reflect_le (hq : IsLargeBraiding q)
    [Module.Finite k (NullQuotient (reflect q i))] (v : ι → ℤ) :
    (hilbert (reflect q i)).coeff v ≤ (geomSum (Pi.single i 1) (orderOf (q i i)) *
      AddMonoidAlgebra.mapDomain (reflectDegree q i) (kerHilbert q i)).coeff v := by
  rw [hilbert_apply, coeff_geomSum_mul]
  refine (Nat.cast_le.2 (finrank_piece_reflect_le hq v)).trans_eq ?_
  rw [Nat.cast_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [coeff_mapDomain_reflectDegree, coeff_kerHilbert, map_sub, map_zsmul, reflectDegree_single,
    reflectBasis_self, smul_neg, sub_neg_eq_add]

omit [Field k] [DecidableEq ι] [Fintype ι] in
/-- Two formal sums, one below the other, with the same total, are equal. -/
theorem eq_of_coeff_le_of_total_eq (T : AddMonoidAlgebra ℤ (ι → ℤ) →+* ℤ)
    (hT : ∀ v r, T (AddMonoidAlgebra.single v r) = r) {A P : AddMonoidAlgebra ℤ (ι → ℤ)}
    (hle : ∀ v, A.coeff v ≤ P.coeff v) (h : T P ≤ T A) : A = P := by
  ext v
  have hs : ∀ X : AddMonoidAlgebra ℤ (ι → ℤ), T X = ∑ v ∈ X.coeff.support, X.coeff v := by
    intro X
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single X]
    rw [Finsupp.sum, map_sum]
    exact sum_congr rfl fun w _ => hT _ _
  have h0 : T (P - A) ≤ 0 := by rw [map_sub]; omega
  rw [hs] at h0
  have hnn : ∀ w, 0 ≤ (P - A).coeff w := fun w => by
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    linarith [hle w]
  have hz := (sum_eq_zero_iff_of_nonneg fun w _ => hnn w).1
    (le_antisymm h0 (sum_nonneg fun w _ => hnn w))
  have hv : (P - A).coeff v = 0 := by
    by_cases hm : v ∈ (P - A).coeff.support
    · exact hz v hm
    · exact Finsupp.notMem_support_iff.1 hm
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hv
  linarith

/-- **The reflection theorem**: both graded dimensions are the geometric sum times that of the
kernel, read in the two bases. -/
theorem exists_hilbert_factor (hq : IsLargeBraiding q) :
    Module.Finite k (NullQuotient (reflect q i)) ∧
    ∃ K : AddMonoidAlgebra ℤ (ι → ℤ), (∀ v, 0 ≤ K.coeff v) ∧ K.coeff 0 = 1 ∧
      (∀ v, K.coeff v ≠ 0 → (∀ j, 0 ≤ v j) ∧ (v ≠ 0 → ∃ j, j ≠ i ∧ 0 < v j)) ∧
      hilbert q = geomSum (Pi.single i 1) (orderOf (q i i)) * K ∧
      hilbert (reflect q i) = geomSum (Pi.single i 1) (orderOf (q i i)) *
        AddMonoidAlgebra.mapDomain (reflectDegree q i) K := by
  have hfin := finite_nullQuotient_reflect (i := i) hq
  refine ⟨hfin, kerHilbert q i, fun v => by rw [coeff_kerHilbert]; positivity, ?_, fun v hv => ?_,
    hilbert_eq_geomSum_mul, ?_⟩
  · have h : derivKerPiece q i 0 = piece q 0 := by
      refine inf_eq_right.2 ?_
      rintro _ ⟨u, hu, rfl⟩
      have h : rightD q i u ∈ freePiece k (0 - Pi.single i 1) := rightD_mem_freePiece q i hu
      have he : freePiece k (0 - Pi.single i (1 : ℤ)) = (⊥ : Submodule k (FreeAlgebra k ι)) := by
        refine Submodule.span_eq_bot.2 ?_
        rintro _ ⟨w, hw, rfl⟩
        have := congrFun hw i
        simp [wordDegree] at this
      rw [he, Submodule.mem_bot] at h
      change rightQ q i (nullMk q u) = 0
      rw [rightQ_nullMk, h, map_zero]
    rw [coeff_kerHilbert, h, ← hilbert_apply, coeff_hilbert_zero]
  · rw [coeff_kerHilbert, Ne, Nat.cast_eq_zero, Submodule.finrank_eq_zero] at hv
    obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
    obtain ⟨hbK, u, hu, rfl⟩ := hb
    have hpos : ∀ j, 0 ≤ v j := by
      by_contra hj
      push Not at hj
      obtain ⟨j, hj⟩ := hj
      refine hb0 ?_
      have he : freePiece k v = (⊥ : Submodule k (FreeAlgebra k ι)) := by
        refine Submodule.span_eq_bot.2 ?_
        rintro _ ⟨w, hw, rfl⟩
        have := congrFun hw j
        simp [wordDegree] at this
        omega
      rw [SetLike.mem_coe, he, Submodule.mem_bot] at hu
      simp [hu]
    refine ⟨hpos, fun hv0 => ?_⟩
    by_contra hj
    push Not at hj
    have hv' : v = ((v i).toNat : ℤ) • Pi.single i 1 := by
      ext j
      by_cases h : j = i
      · subst h; simp [hpos j]
      · simp [h, le_antisymm (hj j h) (hpos j)]
    have hpiece : nullMk q u ∈ piece q (((v i).toNat : ℤ) • Pi.single i 1) := hv' ▸ ⟨u, hu, rfl⟩
    rw [piece_smul_single, Submodule.mem_span_singleton] at hpiece
    obtain ⟨r, hr⟩ := hpiece
    have hp : (v i).toNat ≠ 0 := fun h => hv0 (by rw [hv', h]; simp)
    obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hp
    have hd := mem_derivKer.1 hbK
    change rightQ q i (nullMk q u) = 0 at hd
    rw [← hr, hp, map_smul, ← map_pow, rightQ_nullMk, rightD_ι_pow, if_pos rfl, map_smul,
      smul_smul] at hd
    refine hb0 ?_
    change nullMk q u = 0
    rw [← hr, hp]
    rcases smul_eq_zero.1 hd with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rw [h, zero_smul]
      · rw [nullMk_ι_pow_eq_zero_iff.2 ⟨p, Nat.lt_succ_self p, h⟩, smul_zero]
    · rw [pow_succ, map_pow] at *
      rw [h, zero_mul, smul_zero]
  · have hne := diag_ne_one (q := q) i
    have hq' := isLargeBraiding_reflect hq i
    have hfac : hilbert (reflect q i) =
        geomSum (Pi.single i 1) (orderOf (q i i)) * kerHilbert (reflect q i) i := by
      conv_rhs => rw [← reflect_diag (q := q) i]
      exact hilbert_eq_geomSum_mul
    have hdeg : reflectDegree (reflect q i) i = reflectDegree q i := by
      refine AddMonoidHom.ext fun v => funext fun b => ?_
      by_cases hb : b = i
      · subst hb
        rw [reflectDegree_apply_self, reflectDegree_apply_self]
        exact congrArg _ (sum_congr rfl fun a ha => by
          rw [stringLength_reflect hq hne a (Finset.ne_of_mem_erase ha)])
      · rw [reflectDegree_apply_of_ne _ hb, reflectDegree_apply_of_ne _ hb]
    have : Module.Finite k (NullQuotient (reflect (reflect q i) i)) := by
      rw [reflect_reflect hq hne]; infer_instance
    have hback : ∀ v, (hilbert q).coeff v ≤ (geomSum (Pi.single i 1) (orderOf (q i i)) *
        AddMonoidAlgebra.mapDomain (reflectDegree q i) (kerHilbert (reflect q i) i)).coeff v := by
      intro v
      have h := coeff_hilbert_reflect_le (q := reflect q i) (i := i) hq' v
      rw [hdeg, reflect_diag] at h
      convert h using 3
      rw [reflect_reflect hq hne]
    let T : AddMonoidAlgebra ℤ (ι → ℤ) →+* ℤ :=
      (AddMonoidAlgebra.lift ℤ ℤ (ι → ℤ) 1).toRingHom
    have hT : ∀ v r, T (AddMonoidAlgebra.single v r) = r := fun v r => by simp [T]
    have hTmap : ∀ P, T (AddMonoidAlgebra.mapDomain (reflectDegree q i) P) = T P := by
      intro P
      induction P using AddMonoidAlgebra.induction_on with
      | of v => simp [hT]
      | add x y hx hy => rw [AddMonoidAlgebra.mapDomain_add, map_add, map_add, hx, hy]
      | smul r x hx =>
        rw [show AddMonoidAlgebra.mapDomain (reflectDegree q i) (r • x) =
          r • AddMonoidAlgebra.mapDomain (reflectDegree q i) x from
          map_zsmul (AddMonoidAlgebra.mapDomainRingHom ℤ (reflectDegree q i)) r x,
          map_zsmul, map_zsmul, hx]
    have hmono : ∀ A P : AddMonoidAlgebra ℤ (ι → ℤ), (∀ v, A.coeff v ≤ P.coeff v) → T A ≤ T P := by
      intro A P h
      by_contra hc
      exact hc (le_of_eq (by rw [eq_of_coeff_le_of_total_eq T hT h (le_of_not_ge hc)]))
    refine eq_of_coeff_le_of_total_eq T hT (coeff_hilbert_reflect_le hq) ?_
    rw [map_mul, hTmap, ← map_mul, ← hilbert_eq_geomSum_mul]
    refine (hmono _ _ hback).trans ?_
    rw [map_mul, hTmap, ← map_mul, ← hfac]

end GarsideBaxter.FiniteGeneration.Pointed
