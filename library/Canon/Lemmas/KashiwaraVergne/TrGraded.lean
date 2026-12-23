import Canon.Lemmas.KashiwaraVergne.FreeLie
import Canon.Lemmas.RingTheory.FreeAlgebraWords

/-!
# The grading of the space of cyclic words

The space `KV.tr K X` of noncommutative formal series modulo constants and commutators is graded
by the length of words: `KV.tr.degreePart K X d` is the span of the classes of the words of
length `d`.

* `KV.tr.mem_degreePart_iff`: the part of degree `d` consists of the classes of the series in
  which only words of length `d` occur, so the grading is the one induced by the degree of
  series; `KV.tr.degreePart_zero`: the part of degree zero vanishes.
* `KV.tr.degreePart_eq_span_of_isRotated`, `KV.tr.linearIndependent_mk_prod_gen`: the classes of
  the words of length `d` up to cyclic rotation span the part of degree `d`, and with finitely
  many letters and in characteristic zero they are linearly independent.
* `KV.tr.iSupIndep_degreePart`, `KV.tr.exists_degreeComponent`: with finitely many letters and in
  characteristic zero the parts of different degrees are independent and `tr` is the product of
  its parts.
* `KV.tr.degreePart_eq_span_of_unique`, `KV.tr.mk_gen_pow_ne_zero_of_unique`: in one variable the
  part of degree `d` is the line spanned by the class of `x ^ d`.
-/

open GradedCompletion FreeAlgebra Finset

namespace KV

variable {K : Type*} [Field K] {X : Type*}

/-- The value of a word of the free algebra at the generators of the algebra of series is the
product of the generators along the word. -/
private theorem Ass.lift_gen_basisFreeMonoid (w : FreeMonoid X) :
    FreeAlgebra.lift K (Ass.gen : X → Ass K X) (basisFreeMonoid K X w) =
      ((FreeMonoid.toList w).map Ass.gen).prod := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp [FreeAlgebra.basisFreeMonoid_apply]
  | of_mul x w ih =>
    rw [← FreeAlgebra.basisFreeMonoid_mul, map_mul, ih, FreeAlgebra.basisFreeMonoid_apply K X
      (FreeMonoid.of x), FreeMonoid.lift_eval_of, FreeAlgebra.lift_ι_apply]
    simp

/-- A series in which only words of length `d` occur is the polynomial given by its term of
degree `d`. -/
theorem Ass.eq_lift_gen_component {d : ℕ} {f : Ass K X}
    (hf : ∀ w : List X, w.length ≠ d → Ass.coeff w f = 0) :
    f = FreeAlgebra.lift K (Ass.gen : X → Ass K X) (component (gradedPart K X) d f) := by
  refine Ass.ext fun w => ?_
  rw [Ass.coeff_eq_repr_component w (FreeAlgebra.lift K _ _),
    Ass.component_lift_gen_of_mem (Ass.component_mem d f)]
  split_ifs with h
  · rw [Ass.coeff_eq_repr_component, h]
  · rw [hf w h]
    simp

/-- An element of `tr` lies in the part of degree `d` exactly when it is the class of a series
in which only words of length `d` occur: the grading of `tr` is the one induced by the degree
of series. -/
theorem tr.mem_degreePart_iff {d : ℕ} {t : tr K X} :
    t ∈ tr.degreePart K X d ↔
      ∃ f : Ass K X, (∀ w : List X, w.length ≠ d → Ass.coeff w f = 0) ∧ tr.mk f = t := by
  classical
  constructor
  · intro ht
    have hle : tr.degreePart K X d ≤
        (⨅ w : {w : List X // w.length ≠ d}, LinearMap.ker (Ass.coeff (K := K) w.1)).map
          tr.mk := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, hw, rfl⟩
      refine Submodule.mem_map_of_mem ?_
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]
      intro v hv
      rw [Ass.coeff_prod_map_gen, if_neg]
      rintro rfl
      exact hv hw
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp (hle ht)
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall] at hf
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    rw [Ass.eq_lift_gen_component hf]
    have hp := Ass.component_mem d f
    rw [FreeAlgebra.gradedPart_eq_span_basis] at hp
    have hmap : Submodule.span K (basisFreeMonoid K X '' {w | w.length = d}) ≤
        (tr.degreePart K X d).comap
          (tr.mk ∘ₗ (FreeAlgebra.lift K (Ass.gen : X → Ass K X)).toLinearMap) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, hw, rfl⟩
      change tr.mk (FreeAlgebra.lift K (Ass.gen : X → Ass K X) (basisFreeMonoid K X w)) ∈
        tr.degreePart K X d
      rw [Ass.lift_gen_basisFreeMonoid]
      exact Submodule.subset_span ⟨FreeMonoid.toList w, hw, rfl⟩
    exact hmap hp

/-- The part of degree zero of `tr` is zero: the constants are killed. -/
theorem tr.degreePart_zero : tr.degreePart K X 0 = ⊥ := by
  rw [eq_bot_iff]
  rintro t ht
  obtain ⟨f, hf, rfl⟩ := tr.mem_degreePart_iff.mp ht
  have e : f = Ass.coeff [] f • (1 : Ass K X) := by
    apply Ass.ext
    intro w
    rw [map_smul, Ass.coeff_one, smul_eq_mul]
    split_ifs with hw
    · rw [hw, mul_one]
    · rw [mul_zero]
      exact hf w fun h => hw (List.length_eq_zero_iff.mp h)
  rw [Submodule.mem_bot, e, map_smul, tr.mk_one, smul_zero]

/-- The class of a word of length `d` lies in the part of degree `d` of `tr`. -/
theorem tr.mk_prod_gen_mem_degreePart (w : List X) :
    tr.mk ((w.map Ass.gen).prod : Ass K X) ∈ tr.degreePart K X w.length :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

/-- With finitely many letters and in characteristic zero, the parts of `tr` of different
degrees are linearly independent. -/
theorem tr.iSupIndep_degreePart [Finite X] [CharZero K] : iSupIndep (tr.degreePart K X) := by
  rw [iSupIndep_def]
  intro d
  rw [Submodule.disjoint_def]
  intro t htd ht
  -- the parts of the other degrees consist of classes of series without words of length `d`
  have hle : (⨆ e, ⨆ (_ : e ≠ d), tr.degreePart K X e) ≤
      (⨅ w : {w : List X // w.length = d}, LinearMap.ker (Ass.coeff (K := K) w.1)).map tr.mk := by
    refine iSup₂_le fun e he s hs => ?_
    obtain ⟨f, hf, rfl⟩ := tr.mem_degreePart_iff.mp hs
    refine Submodule.mem_map_of_mem ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]
    exact fun w hw => hf w (hw ▸ he.symm)
  obtain ⟨g, hg, hgt⟩ := Submodule.mem_map.mp (hle ht)
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall] at hg
  obtain ⟨f, hf, rfl⟩ := tr.mem_degreePart_iff.mp htd
  have h0 : tr.mk (f - g) = 0 := by rw [map_sub, hgt, sub_self]
  rw [tr.mk_eq_zero_iff_sum_coeff_rotate] at h0 ⊢
  intro w hw
  by_cases hd : w.length = d
  · have h1 := h0 w hw
    have h2 : ∀ i, Ass.coeff (w.rotate i) g = 0 := fun i =>
      hg _ (by rw [List.length_rotate, hd])
    simpa only [map_sub, h2, sub_zero] using h1
  · exact Finset.sum_eq_zero fun i _ => hf _ (by rw [List.length_rotate]; exact hd)

/-- With finitely many letters and in characteristic zero, `tr` is the product of its parts:
there are linear maps `π d` of `tr`, the components, such that `π d` sends the class of a
series `f` to the class of the term of degree `d` of `f`, the image of `π d` is the part of
degree `d` of `tr`, an element all of whose components vanish is zero, and every family of
elements of the parts is the family of components of an element. -/
theorem tr.exists_degreeComponent [Finite X] [CharZero K] :
    ∃ π : ℕ → tr K X →ₗ[K] tr K X,
      (∀ d (f g : Ass K X),
        (∀ w, Ass.coeff w g = if w.length = d then Ass.coeff w f else 0) →
          π d (tr.mk f) = tr.mk g) ∧
      (∀ d, LinearMap.range (π d) = tr.degreePart K X d) ∧
      (∀ t, (∀ d, π d t = 0) → t = 0) ∧
      ∀ s : ℕ → tr K X, (∀ d, s d ∈ tr.degreePart K X d) → ∃ t, ∀ d, π d t = s d := by
  -- the part of degree `d` of a series, as a series
  let φ : ℕ → Ass K X →ₗ[K] Ass K X := fun d =>
    (FreeAlgebra.lift K (Ass.gen : X → Ass K X)).toLinearMap ∘ₗ
      GradedCompletion.component (FreeAlgebra.gradedPart K X) d
  have hφ : ∀ d f w, Ass.coeff w (φ d f) = if w.length = d then Ass.coeff w f else 0 := by
    intro d f w
    change Ass.coeff w (FreeAlgebra.lift K (Ass.gen : X → Ass K X)
      (GradedCompletion.component (FreeAlgebra.gradedPart K X) d f)) = _
    rw [Ass.coeff_eq_repr_component, Ass.component_lift_gen_of_mem (Ass.component_mem d f)]
    split_ifs with h
    · rw [Ass.coeff_eq_repr_component, h]
    · simp
  have hker : ∀ d, trKer K X ≤ LinearMap.ker (tr.mk ∘ₗ φ d) := by
    intro d f hf
    rw [LinearMap.mem_ker, LinearMap.comp_apply, tr.mk_eq_zero_iff_sum_coeff_rotate]
    intro w hw
    simp only [hφ, List.length_rotate]
    split_ifs with h
    · exact sum_coeff_rotate_eq_zero_of_mem_trKer hf hw
    · exact Finset.sum_const_zero
  have hex : ∀ d, ∃ ψ : tr K X →ₗ[K] tr K X, ∀ f, ψ (tr.mk f) = tr.mk (φ d f) := fun d =>
    ⟨(trKer K X).liftQ (tr.mk ∘ₗ φ d) (hker d), fun f => Submodule.liftQ_apply _ _ _⟩
  choose π hπ using hex
  have hπ' : ∀ d (f g : Ass K X),
      (∀ w, Ass.coeff w g = if w.length = d then Ass.coeff w f else 0) →
        π d (tr.mk f) = tr.mk g := by
    intro d f g hg
    rw [hπ]
    congr 1
    exact Ass.ext fun w => by rw [hφ, hg]
  refine ⟨π, hπ', ?_, ?_, ?_⟩
  · intro d
    ext t
    rw [LinearMap.mem_range, tr.mem_degreePart_iff]
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨f, rfl⟩ := tr.mk_surjective s
      exact ⟨φ d f, fun w hw => by rw [hφ, if_neg hw], (hπ d f).symm⟩
    · rintro ⟨f, hf, rfl⟩
      refine ⟨tr.mk f, ?_⟩
      rw [hπ]
      congr 1
      refine Ass.ext fun w => ?_
      rw [hφ]
      split_ifs with h
      · rfl
      · exact (hf w h).symm
  · intro t ht
    obtain ⟨f, rfl⟩ := tr.mk_surjective t
    rw [tr.mk_eq_zero_iff_sum_coeff_rotate]
    intro w hw
    have h := ht w.length
    rw [hπ, tr.mk_eq_zero_iff_sum_coeff_rotate] at h
    have h' := h w hw
    simpa only [hφ, List.length_rotate, if_true] using h'
  · intro s hs
    have hs' : ∀ d, ∃ f : Ass K X, (∀ w : List X, w.length ≠ d → Ass.coeff w f = 0) ∧
        tr.mk f = s d := fun d => tr.mem_degreePart_iff.mp (hs d)
    choose f hf hfs using hs'
    obtain ⟨F, hF⟩ := Ass.exists_coeff_eq (K := K) fun w : List X => Ass.coeff w (f w.length)
    refine ⟨tr.mk F, fun d => ?_⟩
    rw [← hfs d]
    refine hπ' d F (f d) fun w => ?_
    split_ifs with h
    · rw [hF, h]
    · exact hf d w h

/-- In one variable `x`, the part of degree `d` of `tr` is spanned by the class of `x ^ d`. -/
theorem tr.degreePart_eq_span_of_unique [Unique X] (d : ℕ) :
    tr.degreePart K X d = Submodule.span K {tr.mk ((Ass.gen default : Ass K X) ^ d)} := by
  rw [tr.degreePart]
  congr 1
  ext t
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [show w = List.replicate d default from
      List.eq_replicate_iff.mpr ⟨hw, fun x _ => Subsingleton.elim _ _⟩, List.map_replicate,
      List.prod_replicate]
  · rintro rfl
    exact ⟨List.replicate d default, List.length_replicate, by
      rw [List.map_replicate, List.prod_replicate]⟩

/-- In one variable `x`, the class of `x ^ d` in `tr` is not zero for `d ≥ 1`. -/
theorem tr.mk_gen_pow_ne_zero_of_unique [Unique X] {d : ℕ} (hd : 1 ≤ d) :
    tr.mk ((Ass.gen default : Ass K X) ^ d) ≠ 0 := by
  classical
  intro h
  have h1 := tr.mk_eq_zero_iff_of_subsingleton.mp h (List.replicate d default)
    (by intro h0; have := congrArg List.length h0; simp at this; omega)
  have e : ((Ass.gen default : Ass K X) ^ d) =
      ((List.replicate d (default : X)).map Ass.gen).prod := by
    rw [List.map_replicate, List.prod_replicate]
  rw [e, Ass.coeff_prod_map_gen, if_pos rfl] at h1
  exact one_ne_zero h1

/-- The part of degree `d` of `tr` is spanned by the classes of the words of length `d` taken
up to cyclic rotation: if every word of length `d` is a rotation of a word of `S`, and the
words of `S` have length `d`, the classes of the words of `S` span the part of degree `d`. -/
theorem tr.degreePart_eq_span_of_isRotated {d : ℕ} {S : Set (List X)}
    (hS : ∀ v ∈ S, v.length = d) (hrot : ∀ w : List X, w.length = d → ∃ v ∈ S, v ~r w) :
    tr.degreePart K X d =
      Submodule.span K ((fun w : List X => tr.mk ((w.map Ass.gen).prod : Ass K X)) '' S) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨v, hv, n, rfl⟩ := hrot w hw
    refine Submodule.subset_span ⟨v, hv, ?_⟩
    change tr.mk ((v.map Ass.gen).prod : Ass K X) = tr.mk (((v.rotate n).map Ass.gen).prod)
    rw [List.rotate_eq_drop_append_take_mod, List.map_append, List.prod_append, tr.mk_mul_comm,
      ← List.prod_append, ← List.map_append, List.take_append_drop]
  · exact Submodule.span_mono (Set.image_mono fun v hv => hS v hv)

/-- With finitely many letters and in characteristic zero, the classes in `tr` of nonempty
words no two of which are cyclic rotations of each other are linearly independent. -/
theorem tr.linearIndependent_mk_prod_gen [Finite X] [CharZero K] {ι : Type*} (w : ι → List X)
    (hne : ∀ i, w i ≠ []) (hw : ∀ i j, w i ~r w j → i = j) :
    LinearIndependent K fun i => tr.mk (((w i).map Ass.gen).prod : Ass K X) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  have h0 : tr.mk (∑ j ∈ s, c j • (((w j).map Ass.gen).prod : Ass K X)) = 0 := by
    rw [map_sum, ← hc]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have h1 := tr.mk_eq_zero_iff_sum_coeff_rotate.mp h0 (w i) (hne i)
  simp only [map_sum, map_smul, Ass.coeff_prod_map_gen, smul_eq_mul] at h1
  -- only the word `w i` itself is a rotation of `w i`
  have h2 : ∀ k, ∑ j ∈ s, c j * (if (w i).rotate k = w j then (1 : K) else 0) =
      c i * (if (w i).rotate k = w i then (1 : K) else 0) := by
    intro k
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      rw [if_neg fun h => hji (hw i j ⟨k, h⟩).symm, mul_zero]
    · intro h
      exact absurd hi h
  simp only [h2, ← Finset.mul_sum, Finset.sum_boole] at h1
  have h3 : 0 ∈ (range (w i).length).filter fun k => (w i).rotate k = w i := by
    rw [Finset.mem_filter, mem_range, List.rotate_zero]
    exact ⟨List.length_pos_of_ne_nil (hne i), rfl⟩
  exact (mul_eq_zero.mp h1).resolve_right
    (Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem h3))

/-- With finitely many letters and in characteristic zero, the class of a nonempty word does
not lie in the part of `tr` of a degree other than its length. -/
theorem tr.mk_prod_gen_notMem_degreePart [Finite X] [CharZero K] {w : List X} (hw : w ≠ [])
    {d : ℕ} (hd : w.length ≠ d) :
    tr.mk ((w.map Ass.gen).prod : Ass K X) ∉ tr.degreePart K X d := by
  intro h
  have h1 := Submodule.disjoint_def.mp (tr.iSupIndep_degreePart.pairwiseDisjoint hd) _
    (tr.mk_prod_gen_mem_degreePart (K := K) w) h
  have h2 : tr.mk ((w.map Ass.gen).prod : Ass K X) =
      tr.mk ((([] : List X).map Ass.gen).prod : Ass K X) := by
    rw [h1, List.map_nil, List.prod_nil, tr.mk_one]
  exact hw (List.isRotated_nil_iff.mp ((tr.mk_prod_gen_eq_iff (K := K) w []).mp h2))

end KV
