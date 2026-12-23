/-
Substitution for the extra letter.
-/
import Canon.Lemmas.GoldmanTuraev.Algebra.ExtraDegree
import Canon.Lemmas.GoldmanTuraev.CyclicWords

/-!
# Substitution for the extra letter

A series linear in `T` acts on another one by substitution for `T`, which is the composition of
elements of the completed tensor square.  Its projection to pairs of cyclic series does not see
the order of the two series, and a tangential derivation acts on these pairs.

## Main definitions

* `GoldmanTuraev.insertExtra h g`: the series `h` put for `T` in `g`.

## Main results

* `GoldmanTuraev.pairClass_insertExtra_comm`: the classes of the two compositions agree.
* `GoldmanTuraev.pairClass_tupleDer_eq_zero`: derivations of tuples act on pairs of classes.
-/

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion FreeAlgebra Finset

variable {K : Type*} [Field K] {n : ℕ}

/-! ### Linear maps and words -/

/-- Two linear maps between series that keep starting degrees agree if they agree on words. -/
theorem linearMap_eq_of_words {X Y : Type*} {φ ψ : Ass K X →ₗ[K] Ass K Y}
    (hφ : ∀ m, ∀ f ∈ degreeGE (gradedPart K X) m, φ f ∈ degreeGE (gradedPart K Y) m)
    (hψ : ∀ m, ∀ f ∈ degreeGE (gradedPart K X) m, ψ f ∈ degreeGE (gradedPart K Y) m)
    (h : ∀ w : List X, φ (word w) = ψ (word w)) : φ = ψ :=
  LinearMap.ext fun f => Ass.ext fun w =>
    apply_eq_of_words (φ := Ass.coeff w ∘ₗ φ) (ψ := Ass.coeff w ∘ₗ ψ) (w.length + 1)
      (fun g hg => Ass.mem_degreeGE_iff_coeff.1 (hφ _ g hg) w (by simp))
      (fun g hg => Ass.mem_degreeGE_iff_coeff.1 (hψ _ g hg) w (by simp))
      (fun v => congrArg (Ass.coeff w) (h v)) f

/-- A word that starts in the degree given by its length. -/
theorem word_mem_degreeGE {X : Type*} (w : List X) :
    (word w : Ass K X) ∈ degreeGE (gradedPart K X) w.length := by
  classical
  refine Ass.mem_degreeGE_iff_coeff.2 fun v hv => ?_
  rw [Ass.coeff_prod_map_gen, if_neg (by rintro rfl; omega)]

/-- The word `p T q`. -/
theorem word_split (p q : List (Fin n)) :
    (word (p.map Fin.castSucc ++ Fin.last n :: q.map Fin.castSucc) : Ass K (Fin (n + 1))) =
      extend (word p) * extra * extend (word q) := by
  rw [extend_word, extend_word, extra]
  simp [word, mul_assoc]

/-- The product `a T b` is linear in `T`. -/
theorem isLinearExtra_extend_extra_extend (a b : Ass K (Fin n)) :
    IsLinearExtra (extend a * extra * extend b : Ass K (Fin (n + 1))) :=
  isLinearExtra_extra.extend_mul_extend a b

/-- Two linear maps that kill a piece of the filtration agree on the series linear in `T` if they
agree on the words `p T q`. -/
theorem IsLinearExtra.apply_eq_of_words {M : Type*} [AddCommGroup M] [Module K M] (N : ℕ)
    {φ ψ : Ass K (Fin (n + 1)) →ₗ[K] M}
    (hφ : ∀ f ∈ degreeGE (gradedPart K (Fin (n + 1))) N, φ f = 0)
    (hψ : ∀ f ∈ degreeGE (gradedPart K (Fin (n + 1))) N, ψ f = 0)
    (h : ∀ p q : List (Fin n),
      φ (GoldmanTuraev.extend (word p) * GoldmanTuraev.extra * GoldmanTuraev.extend (word q)) =
        ψ (GoldmanTuraev.extend (word p) * GoldmanTuraev.extra * GoldmanTuraev.extend (word q)))
    {f : Ass K (Fin (n + 1))} (hf : IsLinearExtra f) : φ f = ψ f := by
  let P : Ass K (Fin (n + 1)) →ₗ[K] Ass K (Fin (n + 1)) :=
    ofCoeff ∘ₗ LinearMap.pi fun w => if w.count (Fin.last n) = 1 then Ass.coeff w else 0
  have hP : ∀ g w, Ass.coeff w (P g) =
      if w.count (Fin.last n) = 1 then Ass.coeff w g else 0 := fun g w => by
    simp only [P, LinearMap.comp_apply, coeff_ofCoeff, LinearMap.pi_apply]
    split_ifs <;> rfl
  have hPf : P f = f := Ass.ext fun w => by
    rw [hP]
    split_ifs with hw
    · rfl
    · exact (not_not.1 (mt (hf w) hw)).symm
  have hdeg : ∀ g ∈ degreeGE (gradedPart K (Fin (n + 1))) N,
      P g ∈ degreeGE (gradedPart K (Fin (n + 1))) N := fun g hg =>
    Ass.mem_degreeGE_iff_coeff.2 fun w hw => by
      rw [hP, Ass.mem_degreeGE_iff_coeff.1 hg w hw, ite_self]
  rw [← hPf]
  refine GoldmanTuraev.apply_eq_of_words (φ := φ ∘ₗ P) (ψ := ψ ∘ₗ P) N
    (fun g hg => hφ _ (hdeg g hg)) (fun g hg => hψ _ (hdeg g hg)) (fun w => ?_) f
  simp only [LinearMap.comp_apply]
  by_cases hw : w.count (Fin.last n) = 1
  · have e : P (word w) = word w := Ass.ext fun v => by
      rw [hP, Ass.coeff_prod_map_gen]
      by_cases h2 : v = w
      · subst h2
        rw [if_pos hw]
      · simp [h2]
    obtain ⟨p, q, rfl⟩ := exists_split_of_count hw
    rw [e, word_split]
    exact h p q
  · have e : P (word w) = 0 := Ass.ext fun v => by
      rw [hP, Ass.coeff_prod_map_gen, map_zero]
      by_cases h2 : v = w
      · subst h2
        rw [if_neg hw]
      · simp [h2]
    rw [e, map_zero, map_zero]

/-- The values of a linear map that keeps starting degrees are linear in `T` if those on words
are. -/
theorem isLinearExtra_of_words {φ : Ass K (Fin n) →ₗ[K] Ass K (Fin (n + 1))}
    (hφ : ∀ m, ∀ f ∈ degreeGE (gradedPart K (Fin n)) m,
      φ f ∈ degreeGE (gradedPart K (Fin (n + 1))) m)
    (h : ∀ w : List (Fin n), IsLinearExtra (φ (word w))) (f : Ass K (Fin n)) :
    IsLinearExtra (φ f) := fun v hv => by
  by_contra hc
  refine hv (GoldmanTuraev.apply_eq_of_words (φ := Ass.coeff v ∘ₗ φ) (ψ := 0) (v.length + 1)
    (fun g hg => Ass.mem_degreeGE_iff_coeff.1 (hφ _ g hg) v (by simp)) (fun g _ => rfl)
    (fun w => not_not.1 (mt (h w v) hc)) f)

/-- A series linear in `T` has no constant term. -/
theorem IsLinearExtra.coeff_nil {f : Ass K (Fin (n + 1))} (hf : IsLinearExtra f) :
    Ass.coeff [] f = 0 := by
  by_contra h
  simpa using hf [] h

/-- A linear map that satisfies the Leibniz rule over `extend` and kills the letters is zero. -/
theorem eq_zero_of_leibniz_extend {φ : Ass K (Fin n) →ₗ[K] Ass K (Fin (n + 1))}
    (hφ : ∀ m, ∀ f ∈ degreeGE (gradedPart K (Fin n)) m,
      φ f ∈ degreeGE (gradedPart K (Fin (n + 1))) m)
    (hmul : ∀ a b, φ (a * b) = extend a * φ b + φ a * extend b)
    (hgen : ∀ i, φ (Ass.gen i) = 0) : φ = 0 := by
  refine linearMap_eq_of_words hφ (fun m f _ => by simp) fun w => ?_
  rw [LinearMap.zero_apply]
  induction w with
  | nil =>
    have h := hmul 1 1
    rw [mul_one, extend_one, one_mul, mul_one] at h
    simpa [word] using h
  | cons i w ih => rw [word, List.map_cons, List.prod_cons, hmul, hgen, ih, mul_zero, zero_mul,
      add_zero]

/-! ### Tuples seen with the extra letter -/

theorem extendTuple_castSucc (u : Fin n → Ass K (Fin n)) (i : Fin n) :
    extendTuple u i.castSucc = extend (u i) := by
  simp [extendTuple]

theorem extendTuple_last (u : Fin n → Ass K (Fin n)) :
    extendTuple u (Fin.last n) = 0 := by
  simp [extendTuple]

theorem tupleDer_extendTuple_extra (u : Fin n → Ass K (Fin n)) :
    tupleDer (extendTuple u) (extra : Ass K (Fin (n + 1))) = 0 := by
  rw [extra, tupleDer_gen, extendTuple_last, mul_zero, zero_mul, sub_zero]

theorem tupleDer_extendTuple_extend_mul (u : Fin n → Ass K (Fin n)) (a : Ass K (Fin n))
    (f : Ass K (Fin (n + 1))) :
    tupleDer (extendTuple u) (extend a * f) =
      extend a * tupleDer (extendTuple u) f + extend (tupleDer u a) * f := by
  rw [tupleDer_mul, tupleDer_extendTuple_extend]

theorem tupleDer_extendTuple_mul_extend (u : Fin n → Ass K (Fin n)) (f : Ass K (Fin (n + 1)))
    (a : Ass K (Fin n)) :
    tupleDer (extendTuple u) (f * extend a) =
      f * extend (tupleDer u a) + tupleDer (extendTuple u) f * extend a := by
  rw [tupleDer_mul, tupleDer_extendTuple_extend]

/-- The value of the derivation of a tuple on `a T b`. -/
theorem tupleDer_extendTuple_split (u : Fin n → Ass K (Fin n)) (a b : Ass K (Fin n)) :
    tupleDer (extendTuple u) (extend a * extra * extend b : Ass K (Fin (n + 1))) =
      extend a * extra * extend (tupleDer u b) + extend (tupleDer u a) * extra * extend b := by
  rw [tupleDer_extendTuple_mul_extend, tupleDer_extendTuple_extend_mul, tupleDer_extendTuple_extra,
    mul_zero, zero_add]

/-- The derivations of tuples keep linearity in `T`. -/
theorem IsLinearExtra.tupleDer (u : Fin n → Ass K (Fin n)) {f : Ass K (Fin (n + 1))}
    (hf : IsLinearExtra f) : IsLinearExtra (KV.tupleDer (extendTuple u) f) :=
  (HasExtraDegree.tupleDer (hasExtraDegree_extendTuple u) hf.hasExtraDegree).isLinearExtra

/-! ### Substitution for the extra letter -/

/-- The series `h` put for `T` in a series linear in `T`, as the derivation `T ↦ h`.

Convention: the constant term of `h` is discarded; it vanishes when `h` is linear in `T`. -/
def insertExtra : Ass K (Fin (n + 1)) →ₗ[K] Ass K (Fin (n + 1)) →ₗ[K] Ass K (Fin (n + 1)) where
  toFun h := Ass.der (Pi.single (Fin.last n) (h - algebraMap K _ (Ass.coeff [] h)))
  map_add' h h' := by
    rw [← Ass.der_add, ← Pi.single_add, map_add, map_add]
    congr 2
    abel
  map_smul' c h := by
    rw [RingHom.id_apply, ← Ass.der_smul, ← Pi.single_smul, map_smul, smul_eq_mul, smul_sub]
    congr 3
    rw [map_mul, ← Algebra.smul_def]

theorem insertExtra_values_mem (h : Ass K (Fin (n + 1))) (i : Fin (n + 1)) :
    (Pi.single (Fin.last n) (h - algebraMap K _ (Ass.coeff [] h)) :
        Fin (n + 1) → Ass K (Fin (n + 1))) i ∈ degreeGE (gradedPart K (Fin (n + 1))) 1 := by
  rcases eq_or_ne i (Fin.last n) with rfl | hi
  · rw [Pi.single_eq_same]
    exact Ass.sub_algebraMap_coeff_nil_mem h
  · rw [Pi.single_eq_of_ne hi]
    exact Submodule.zero_mem _

theorem insertExtra_mul (h f g : Ass K (Fin (n + 1))) :
    insertExtra h (f * g) = f * insertExtra h g + insertExtra h f * g :=
  Ass.der_mul (insertExtra_values_mem h) f g

theorem insertExtra_extra {h : Ass K (Fin (n + 1))} (hh : Ass.coeff [] h = 0) :
    insertExtra h extra = h := by
  change Ass.der _ (Ass.gen (Fin.last n)) = h
  rw [Ass.der_gen (insertExtra_values_mem h), Pi.single_eq_same, hh, map_zero, sub_zero]

theorem insertExtra_extend (h : Ass K (Fin (n + 1))) (a : Ass K (Fin n)) :
    insertExtra h (extend a) = 0 := by
  have e : insertExtra h ∘ₗ extend = 0 := by
    refine eq_zero_of_leibniz_extend
      (fun m f hf => Ass.der_mem_degreeGE _ (Ass.subst_mem_degreeGE _ hf)) (fun a b => ?_)
      (fun i => ?_)
    · simp only [LinearMap.comp_apply, extend_mul, insertExtra_mul]
    · rw [LinearMap.comp_apply, extend_gen]
      change Ass.der _ (Ass.gen _) = 0
      rw [Ass.der_gen (insertExtra_values_mem h), Pi.single_eq_of_ne (Fin.castSucc_ne_last i)]
  exact LinearMap.congr_fun e a

theorem insertExtra_extend_mul (h : Ass K (Fin (n + 1))) (a : Ass K (Fin n))
    (f : Ass K (Fin (n + 1))) :
    insertExtra h (extend a * f) = extend a * insertExtra h f := by
  rw [insertExtra_mul, insertExtra_extend, zero_mul, add_zero]

theorem insertExtra_mul_extend (h f : Ass K (Fin (n + 1))) (a : Ass K (Fin n)) :
    insertExtra h (f * extend a) = insertExtra h f * extend a := by
  rw [insertExtra_mul, insertExtra_extend, mul_zero, zero_add]

/-- Substitution in `a T b`. -/
theorem insertExtra_split {h : Ass K (Fin (n + 1))} (hh : Ass.coeff [] h = 0)
    (a b : Ass K (Fin n)) :
    insertExtra h (extend a * extra * extend b) = extend a * h * extend b := by
  rw [insertExtra_mul_extend, insertExtra_extend_mul, insertExtra_extra hh]

/-- What is put for `T` in a series linear in `T` does not lower the degree. -/
theorem insertExtra_mem_degreeGE {h g : Ass K (Fin (n + 1))} {N : ℕ}
    (hh : h ∈ degreeGE (gradedPart K (Fin (n + 1))) N) (hg : IsLinearExtra g) :
    insertExtra h g ∈ degreeGE (gradedPart K (Fin (n + 1))) N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Ass.mem_degreeGE_iff_coeff.2 fun w hw => absurd hw (Nat.not_lt_zero _)
  refine Ass.mem_degreeGE_iff_coeff.2 fun w hw => ?_
  refine hg.apply_eq_of_words (φ := Ass.coeff w ∘ₗ GoldmanTuraev.insertExtra h) (ψ := 0)
    (w.length + 1) (fun f hf => Ass.mem_degreeGE_iff_coeff.1 (Ass.der_mem_degreeGE _ hf) w
      (by simp)) (fun f _ => rfl) fun p q => ?_
  rw [LinearMap.comp_apply, insertExtra_split (Ass.mem_degreeGE_iff_coeff.1 hh [] (by simpa))]
  exact Ass.mem_degreeGE_iff_coeff.1
    (Ass.mul_mem_degreeGE_left (Ass.mul_mem_degreeGE_right _ hh) _) w hw

/-! ### Pairs of classes -/

/-- The coefficient of `p T q` in `a T b`. -/
theorem coeff_split (a b : Ass K (Fin n)) (p q : List (Fin n)) :
    Ass.coeff (p.map Fin.castSucc ++ Fin.last n :: q.map Fin.castSucc)
      (extend a * extra * extend b : Ass K (Fin (n + 1))) = Ass.coeff p a * Ass.coeff q b := by
  rw [mul_assoc, extra, Ass.coeff_mul, Finset.sum_eq_single p.length]
  · rw [List.take_left' (List.length_map _), List.drop_left' (List.length_map _), coeff_extend_map,
      Ass.coeff_gen_mul]
    simp [coeff_extend_map]
  · intro i hi hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · rw [List.drop_append_of_le_length (by simp; omega), Ass.coeff_gen_mul, if_neg, mul_zero]
      rw [List.head?_append_of_ne_nil _ (by simp; omega)]
      intro h
      exact last_notMem_map_castSucc p (List.mem_of_mem_drop (List.mem_of_head? h))
    · rw [(coeff_extend a _).2, zero_mul]
      rw [List.take_append, List.mem_append]
      refine Or.inr ?_
      obtain ⟨d, hd⟩ : ∃ d, i - (p.map Fin.castSucc).length = d + 1 :=
        ⟨i - p.length - 1, by simp; omega⟩
      rw [hd, List.take_succ_cons]
      exact List.mem_cons_self
  · intro h
    exact absurd (Finset.mem_range.2 (by simp)) h

/-- The pair of classes of `a T b`. -/
theorem pairClass_split (a b : Ass K (Fin n)) (cd : Cycle (Fin n) × Cycle (Fin n)) :
    pairClass (extend a * extra * extend b : Ass K (Fin (n + 1))) cd =
      Ass.cyclicClass a cd.1 * Ass.cyclicClass b cd.2 := by
  rw [pairClass_apply, Ass.cyclicClass_apply, Ass.cyclicClass_apply, Finset.sum_mul_sum]
  simp only [coeff_split]

/-- The pairs of classes only see the low degrees. -/
theorem pairClass_eq_zero_of_mem {f : Ass K (Fin (n + 1))} {N : ℕ}
    (hf : f ∈ degreeGE (gradedPart K (Fin (n + 1))) N) (cd : Cycle (Fin n) × Cycle (Fin n))
    (h : cd.1.length + cd.2.length + 1 < N) : pairClass f cd = 0 := by
  rw [pairClass_apply]
  refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq =>
    Ass.mem_degreeGE_iff_coeff.1 hf _ ?_
  rw [Multiset.mem_toFinset, Cycle.mem_lists_iff_coe_eq] at hp hq
  rw [← hp, ← hq, Cycle.length_coe, Cycle.length_coe] at h
  simp only [List.length_append, List.length_cons, List.length_map]
  omega

/-- Substitution into `a T b` and substitution of `a T b` have one pair of classes. -/
theorem pairClass_extend_mul_extend {g : Ass K (Fin (n + 1))} (hg : IsLinearExtra g)
    (a b : Ass K (Fin n)) :
    pairClass (extend a * g * extend b) =
      pairClass (insertExtra (extend a * extra * extend b) g) := by
  funext cd
  refine hg.apply_eq_of_words
    (φ := LinearMap.proj cd ∘ₗ pairClass ∘ₗ LinearMap.mulRight K (GoldmanTuraev.extend b) ∘ₗ
      LinearMap.mulLeft K (GoldmanTuraev.extend a))
    (ψ := LinearMap.proj cd ∘ₗ pairClass ∘ₗ
      GoldmanTuraev.insertExtra (GoldmanTuraev.extend a * GoldmanTuraev.extra *
        GoldmanTuraev.extend b))
    (cd.1.length + cd.2.length + 2)
    (fun f hf => pairClass_eq_zero_of_mem
      (Ass.mul_mem_degreeGE_left (Ass.mul_mem_degreeGE_right _ hf) _) cd (by omega))
    (fun f hf => pairClass_eq_zero_of_mem (Ass.der_mem_degreeGE _ hf) cd (by omega)) fun r s => ?_
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, insertExtra_split (isLinearExtra_extend_extra_extend a b).coeff_nil]
  have e1 : extend a * (extend (word r) * extra * extend (word s)) * extend b =
      extend (a * word r) * extra * (extend (word s * b) : Ass K (Fin (n + 1))) := by
    simp only [extend_mul, mul_assoc]
  have e2 : extend (word r) * (extend a * extra * extend b) * extend (word s) =
      extend (word r * a) * extra * (extend (b * word s) : Ass K (Fin (n + 1))) := by
    simp only [extend_mul, mul_assoc]
  rw [e1, e2, pairClass_split, pairClass_split, Ass.cyclicClass_mul_comm a,
    Ass.cyclicClass_mul_comm (word s)]

/-- The composition of two series linear in `T` has a pair of classes symmetric in the two. -/
theorem pairClass_insertExtra_comm {g h : Ass K (Fin (n + 1))} (hg : IsLinearExtra g)
    (hh : IsLinearExtra h) : pairClass (insertExtra g h) = pairClass (insertExtra h g) := by
  funext cd
  refine hh.apply_eq_of_words
    (φ := LinearMap.proj cd ∘ₗ pairClass ∘ₗ GoldmanTuraev.insertExtra g)
    (ψ := LinearMap.proj cd ∘ₗ pairClass ∘ₗ GoldmanTuraev.insertExtra.flip g)
    (cd.1.length + cd.2.length + 2)
    (fun f hf => pairClass_eq_zero_of_mem (Ass.der_mem_degreeGE _ hf) cd (by omega))
    (fun f hf => pairClass_eq_zero_of_mem (insertExtra_mem_degreeGE hf hg) cd (by omega))
    fun p q => ?_
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, insertExtra_split hg.coeff_nil,
    pairClass_extend_mul_extend hg]

/-- A value on series in `n` letters that does not see the order of a product only depends on the
cyclic word. -/
theorem apply_word_eq_of_coe_eq {M : Type*} [AddCommGroup M] [Module K M]
    {φ : Ass K (Fin n) →ₗ[K] M} (h : ∀ a b, φ (a * b) = φ (b * a)) {p p' : List (Fin n)}
    (hp : (↑p : Cycle (Fin n)) = ↑p') : φ (word p) = φ (word p') := by
  obtain ⟨i, rfl⟩ := Cycle.coe_eq_coe.1 hp
  rw [List.rotate_eq_drop_append_take_mod]
  conv_lhs => rw [← List.take_append_drop (i % p.length) p]
  simp only [word, List.map_append, List.prod_append]
  exact h _ _

/-- The class of the value of a tangential derivation does not see the order of a product. -/
theorem cyclicClass_tupleDer_mul_comm (u : Fin n → Ass K (Fin n)) (a b : Ass K (Fin n)) :
    Ass.cyclicClass (tupleDer u (a * b)) = Ass.cyclicClass (tupleDer u (b * a)) := by
  rw [tupleDer_mul, tupleDer_mul, map_add, map_add, Ass.cyclicClass_mul_comm a,
    Ass.cyclicClass_mul_comm _ b, add_comm]

/-- A linear functional on the series linear in `T` that only sees finitely many degrees and, on
the words `p T q`, only the cyclic words of `p` and `q`, factors through the pairs of classes. -/
theorem apply_eq_zero_of_pairClass_eq_zero (N : ℕ) {φ : Ass K (Fin (n + 1)) →ₗ[K] K}
    (hφ : ∀ f ∈ degreeGE (gradedPart K (Fin (n + 1))) N, φ f = 0)
    (hrot : ∀ p p' q q' : List (Fin n), (↑p : Cycle (Fin n)) = ↑p' → (↑q : Cycle (Fin n)) = ↑q' →
      φ (extend (word p) * extra * extend (word q)) =
        φ (extend (word p') * extra * extend (word q')))
    {f : Ass K (Fin (n + 1))} (hf : IsLinearExtra f) (h0 : pairClass f = 0) : φ f = 0 := by
  let S : Finset (Cycle (Fin n)) := (range N).biUnion (cyclicWords n)
  let ψ : Ass K (Fin (n + 1)) →ₗ[K] K := ∑ c ∈ S, ∑ d ∈ S,
    φ (extend (word (cycleWord c)) * extra * extend (word (cycleWord d))) •
      (LinearMap.proj (c, d) ∘ₗ pairClass)
  have hψ : ψ f = 0 := by
    simp [ψ, h0]
  rw [← hψ]
  have hmem : ∀ c : Cycle (Fin n), c ∈ S ↔ c.length < N := fun c => by
    simp [S, mem_cyclicWords]
  refine hf.apply_eq_of_words (2 * N + 2)
    (fun g hg => hφ g (Ass.degreeGE_antitone (by omega) hg))
    (fun g hg => ?_) fun p q => ?_
  · simp only [ψ, LinearMap.sum_apply, LinearMap.smul_apply]
    refine sum_eq_zero fun c hc => sum_eq_zero fun d hd => ?_
    rw [hmem] at hc hd
    rw [LinearMap.comp_apply, LinearMap.proj_apply,
      pairClass_eq_zero_of_mem hg (c, d) (by simp only; omega), smul_zero]
  simp only [ψ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, pairClass_split, Ass.cyclicClass_prod_gen, smul_eq_mul, mul_ite,
    mul_one, mul_zero, sum_ite_eq, hmem, Cycle.length_coe]
  have big : N ≤ p.length ∨ N ≤ q.length →
      φ (extend (word p) * extra * extend (word q)) = 0 := fun hpq => by
    refine hφ _ ?_
    rw [← word_split]
    exact Ass.degreeGE_antitone (by simp; omega) (word_mem_degreeGE _)
  by_cases hp : p.length < N
  · by_cases hq : q.length < N
    · simp only [hq, if_true, sum_ite_eq, hmem, Cycle.length_coe, hp]
      exact hrot _ _ _ _ (coe_cycleWord _).symm (coe_cycleWord _).symm
    · simp [hq, big (Or.inr (not_lt.1 hq))]
  · simp [big (Or.inl (not_lt.1 hp)), sum_ite_eq, hmem, hp]

/-- A series linear in `T` with no pair of classes keeps this property under every derivation of a
tuple. -/
theorem pairClass_tupleDer_eq_zero (u : Fin n → Ass K (Fin n)) {f : Ass K (Fin (n + 1))}
    (hf : IsLinearExtra f) (h0 : pairClass f = 0) :
    pairClass (tupleDer (extendTuple u) f) = 0 := by
  funext cd
  refine apply_eq_zero_of_pairClass_eq_zero (cd.1.length + cd.2.length + 2)
    (φ := LinearMap.proj cd ∘ₗ pairClass ∘ₗ KV.tupleDer (extendTuple u))
    (fun g hg => pairClass_eq_zero_of_mem (tupleDer_mem_degreeGE _ hg) cd (by omega))
    (fun p p' q q' hp hq => ?_) hf h0
  have h1 : ∀ {p p' : List (Fin n)}, (↑p : Cycle (Fin n)) = ↑p' →
      Ass.cyclicClass (word p : Ass K (Fin n)) = Ass.cyclicClass (word p') ∧
        Ass.cyclicClass (tupleDer u (word p)) = Ass.cyclicClass (tupleDer u (word p')) :=
    fun h => ⟨apply_word_eq_of_coe_eq Ass.cyclicClass_mul_comm h,
      apply_word_eq_of_coe_eq (φ := Ass.cyclicClass ∘ₗ KV.tupleDer u)
        (cyclicClass_tupleDer_mul_comm u) h⟩
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, tupleDer_extendTuple_split, map_add,
    pairClass_split, (h1 hp).1, (h1 hp).2, (h1 hq).1, (h1 hq).2]

/-- Series linear in `T` with one pair of classes keep one pair of classes under every derivation
of a tuple. -/
theorem pairClass_tupleDer_congr (u : Fin n → Ass K (Fin n)) {f g : Ass K (Fin (n + 1))}
    (hf : IsLinearExtra f) (hg : IsLinearExtra g) (h : pairClass f = pairClass g) :
    pairClass (tupleDer (extendTuple u) f) = pairClass (tupleDer (extendTuple u) g) := by
  have h0 := pairClass_tupleDer_eq_zero u (hf.sub hg) (by rw [map_sub, h, sub_self])
  rwa [map_sub, map_sub, sub_eq_zero] at h0

end GoldmanTuraev

end
