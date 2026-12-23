/-
The leading terms of a group-like expansion.
-/
import Canon.GoldmanTuraev.Expansion
import Canon.Lemmas.GoldmanTuraev.CyclicWords
import Canon.Lemmas.KashiwaraVergne.TanExp
import Canon.Lemmas.GoldmanTuraev.Surface.ClassConj
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Leading terms of group-like expansions

For a group-like expansion `θ` and the map `f` that it induces on free classes, the filtration of
`K|π|` goes to series without short words, and the lift of a cyclic word goes to the word plus
longer ones.
-/

open scoped TensorProduct

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

open KV GradedCompletion

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n}

omit [CharZero K] in
/-- The image in `K|π|` of a product does not depend on the order of the two factors. -/
theorem mapDomain_mul_comm (a b : MonoidAlgebra K P.Pi) :
    Finsupp.mapDomain P.classOf (a * b).coeff = Finsupp.mapDomain P.classOf (b * a).coeff := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' =>
    rw [add_mul, mul_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.mapDomain_add,
      Finsupp.mapDomain_add, ha, ha']
  | single g r =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b b' hb hb' =>
      rw [add_mul, mul_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.mapDomain_add,
        Finsupp.mapDomain_add, hb, hb']
    | single h s =>
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single, classOf_mul_comm, mul_comm r]

omit [CharZero K] in
/-- The lift of a cyclic word may be taken along any of its words. -/
theorem wordLift_coe (γ : Fin n → P.Pi) (w : List (Fin n)) :
    wordLift (K := K) γ ↑w = Finsupp.mapDomain P.classOf
      (w.map fun i => MonoidAlgebra.of K P.Pi (γ i) - 1).prod.coeff := by
  obtain ⟨i, hi⟩ := exists_cycleWord_eq_rotate w
  rw [wordLift, hi, List.rotate_eq_drop_append_take_mod, List.map_append, List.prod_append,
    mapDomain_mul_comm, ← List.prod_append, ← List.map_append, List.take_append_drop]

omit [CharZero K] in
/-- The map `f` on the classes of elements of `Kπ` is `|θ|`. -/
theorem extendLoops_mapDomain {θ : P.Pi →* Ass K (Fin n)}
    {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)} (hf : IsInducedMap θ f)
    (a : MonoidAlgebra K P.Pi) :
    extendLoops f (Finsupp.mapDomain P.classOf a.coeff) =
      Ass.cyclicClass (MonoidAlgebra.lift K (Ass K (Fin n)) P.Pi θ a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' =>
    rw [MonoidAlgebra.coeff_add, Finsupp.mapDomain_add, map_add, ha, ha', map_add, map_add]
  | single g r =>
    rw [MonoidAlgebra.coeff_single, Finsupp.mapDomain_single, extendLoops,
      Finsupp.linearCombination_single, hf g, ← MonoidAlgebra.smul_of, map_smul, map_smul,
      MonoidAlgebra.lift_of]

/-- An exponential is `1` up to terms of degree `1`. -/
theorem exp_sub_one_mem (u : Ass K (Fin n)) :
    exp u - 1 ∈ degreeGE (FreeAlgebra.gradedPart K (Fin n)) 1 := by
  refine Ass.mem_degreeGE_iff_coeff.2 fun w hw => ?_
  obtain rfl : w = [] := List.length_eq_zero_iff.1 (by omega)
  rw [map_sub, Ass.coeff_exp, Ass.coeff_one, if_pos rfl]
  simp [Ass.coeff_one]

/-- A special expansion is group-like. -/
theorem IsSpecialExpansion.isGroupLike {γ : Fin n → P.Pi} {θ : P.Pi →* Ass K (Fin n)}
    (h : IsSpecialExpansion γ θ) : IsGroupLikeExpansion γ θ :=
  ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Every value of a group-like expansion is `1` up to terms of degree `1`. -/
theorem IsGroupLikeExpansion.sub_one_mem {γ : Fin n → P.Pi} {θ : P.Pi →* Ass K (Fin n)}
    (h : IsGroupLikeExpansion γ θ) (g : P.Pi) :
    θ g - 1 ∈ degreeGE (FreeAlgebra.gradedPart K (Fin n)) 1 := by
  obtain ⟨u, -, e⟩ := h.1 g
  rw [e]
  exact exp_sub_one_mem u

/-- The loop `γᵢ` goes to `1 + xᵢ` up to terms of degree `2`. -/
theorem IsGroupLikeExpansion.sub_one_sub_gen_mem {γ : Fin n → P.Pi}
    {θ : P.Pi →* Ass K (Fin n)} (h : IsGroupLikeExpansion γ θ) (i : Fin n) :
    θ (γ i) - 1 - Ass.gen i ∈ degreeGE (FreeAlgebra.gradedPart K (Fin n)) 2 := by
  refine Ass.mem_degreeGE_iff_coeff.2 fun w hw => ?_
  rcases w with - | ⟨y, - | ⟨z, w⟩⟩
  · obtain ⟨u, -, e⟩ := h.1 (γ i)
    simp [e, Ass.coeff_exp, Ass.coeff_one, Ass.coeff_gen]
  · have e := h.2.2 (FreeGroup.of i) y
    rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, toAdd_ofAdd] at e
    simp [e, Ass.coeff_one, Ass.coeff_gen, eq_comm]
  · simp at hw

/-- If every value is an exponential and the value at `γᵢ` is conjugate to `e^{xᵢ}` by
exponentials of Lie series, the coefficient of `xᵢ` at the loop of a word is its exponent sum. -/
theorem coeff_singleton_apply_lift {γ : Fin n → P.Pi} {θ : P.Pi →* Ass K (Fin n)}
    (hexp : ∀ α, ∃ u ∈ lie K (Fin n), θ α = exp u)
    (hconj : ∀ i, ∃ v ∈ lie K (Fin n), θ (γ i) = exp v * exp (Ass.gen i) * exp (-v))
    (w : FreeGroup (Fin n)) (i : Fin n) :
    Ass.coeff [i] (θ (FreeGroup.lift γ w)) = Multiplicative.toAdd
      (FreeGroup.lift (fun j => Multiplicative.ofAdd (if j = i then (1 : K) else 0)) w) := by
  have hnil : ∀ α, Ass.coeff [] (θ α) = 1 := fun α => by
    obtain ⟨u, hu, e⟩ := hexp α
    rw [e]
    simp [Ass.coeff_exp, Ass.coeff_one]
  let L : P.Pi →* Multiplicative K :=
    { toFun := fun α => Multiplicative.ofAdd (Ass.coeff [i] (θ α))
      map_one' := by
        show Multiplicative.ofAdd (Ass.coeff [i] (θ (1 : P.Pi))) = 1
        rw [map_one, Ass.coeff_one]
        simp
      map_mul' := fun a b => by
        rw [← ofAdd_add, map_mul, Ass.coeff_mul]
        simp [Finset.sum_range_succ, hnil, add_comm] }
  have key : L.comp (FreeGroup.lift γ) =
      FreeGroup.lift fun j => Multiplicative.ofAdd (if j = i then (1 : K) else 0) :=
    FreeGroup.ext_hom _ _ fun j => by
      obtain ⟨v, hv, e⟩ := hconj j
      have h0 := coeff_nil_of_mem_lie hv
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      show Multiplicative.ofAdd (Ass.coeff [i] (θ (γ j))) = _
      have h1 : ∀ u : Ass K (Fin n), Ass.coeff [] (exp u) = 1 := fun u => by
        simp [Ass.coeff_exp, Ass.coeff_one]
      have hmul : ∀ a b : Ass K (Fin n), Ass.coeff [i] (a * b) =
          Ass.coeff [] a * Ass.coeff [i] b + Ass.coeff [i] a * Ass.coeff [] b := fun a b => by
        simp [Ass.coeff_mul, Finset.sum_range_succ]
      have hinv := congrArg (Ass.coeff [i])
        (GradedCompletion.exp_mul_exp_neg (Ass.component_zero_eq_zero_iff.mpr h0))
      have hg : Ass.coeff [i] (exp (Ass.gen j : Ass K (Fin n))) = if j = i then 1 else 0 := by
        simp [Ass.coeff_exp, Finset.sum_range_succ, Ass.coeff_one, Ass.coeff_gen, eq_comm]
      rw [hmul, h1, h1, Ass.coeff_one, if_neg (List.cons_ne_nil i []), one_mul, mul_one] at hinv
      rw [e, hmul, hmul, h1, Ass.coeff_mul]
      simp only [List.length_nil, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        List.take_nil, List.drop_nil, h1, hg]
      simp only [zero_add, one_mul, mul_one]
      rw [add_left_comm, hinv, add_zero]
  exact (congrArg Multiplicative.toAdd (DFunLike.congr_fun key w) :)

omit [CharZero K] in
/-- A product of `m` series starting in degree `1` starts in degree `m`. -/
theorem prod_mem_degreeGE (l : List (Ass K (Fin n)))
    (h : ∀ a ∈ l, a ∈ degreeGE (FreeAlgebra.gradedPart K (Fin n)) 1) :
    l.prod ∈ degreeGE (FreeAlgebra.gradedPart K (Fin n)) l.length := by
  induction l with
  | nil => exact Ass.mem_degreeGE_iff_coeff.2 fun w hw => absurd hw (Nat.not_lt_zero _)
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons, Nat.add_comm]
    exact Ass.mul_mem_degreeGE (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- The product along a word is the word, up to longer words. -/
theorem IsGroupLikeExpansion.prod_sub_word_mem {γ : Fin n → P.Pi} {θ : P.Pi →* Ass K (Fin n)}
    (h : IsGroupLikeExpansion γ θ) (w : List (Fin n)) :
    (w.map fun i => θ (γ i) - 1).prod - (w.map Ass.gen).prod ∈
      degreeGE (FreeAlgebra.gradedPart K (Fin n)) (w.length + 1) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    have e : (θ (γ i) - 1) * (w.map fun j => θ (γ j) - 1).prod - Ass.gen i * (w.map Ass.gen).prod =
        (θ (γ i) - 1 - Ass.gen i) * (w.map fun j => θ (γ j) - 1).prod +
          Ass.gen i * ((w.map fun j => θ (γ j) - 1).prod - (w.map Ass.gen).prod) := by
      noncomm_ring
    rw [e]
    refine Submodule.add_mem _ ?_ ?_
    · have hl := prod_mem_degreeGE (w.map fun j => θ (γ j) - 1) (by
        intro a ha
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
        exact h.sub_one_mem _)
      rw [List.length_map] at hl
      exact Ass.degreeGE_antitone (by simp only [List.length_cons]; omega)
        (Ass.mul_mem_degreeGE (h.sub_one_sub_gen_mem i) hl)
    · exact Ass.degreeGE_antitone (by simp only [List.length_cons]; omega)
        (Ass.mul_mem_degreeGE (Ass.gen_mem_degreeGE_one i) ih)

omit [CharZero K] in
/-- The class of a series without short words has no short cyclic words. -/
theorem cyclicClass_eq_zero_of_mem {a : Ass K (Fin n)} {m : ℕ}
    (ha : a ∈ degreeGE (FreeAlgebra.gradedPart K (Fin n)) m) {c : Cycle (Fin n)}
    (hc : c.length < m) : Ass.cyclicClass a c = 0 := by
  rw [Ass.cyclicClass_apply]
  refine Finset.sum_eq_zero fun w hw => Ass.mem_degreeGE_iff_coeff.1 ha w ?_
  rwa [← Cycle.length_coe, Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw)]

/-- The lift of a cyclic word goes to the word, up to longer words. -/
theorem IsGroupLikeExpansion.extendLoops_wordLift {γ : Fin n → P.Pi} {θ : P.Pi →* Ass K (Fin n)}
    {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
    (h : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f) (w : List (Fin n)) {c : Cycle (Fin n)}
    (hc : c.length ≤ w.length) :
    extendLoops f (wordLift γ ↑w) c = if (↑w : Cycle (Fin n)) = c then 1 else 0 := by
  rw [wordLift_coe, extendLoops_mapDomain hf, map_list_prod, List.map_map]
  have e : (w.map ((MonoidAlgebra.lift K (Ass K (Fin n)) P.Pi θ) ∘ fun i =>
      MonoidAlgebra.of K P.Pi (γ i) - 1)) = w.map fun i => θ (γ i) - 1 := by
    refine List.map_congr_left fun i _ => ?_
    rw [Function.comp_apply, map_sub, map_one, MonoidAlgebra.lift_of]
  rw [e, ← Ass.cyclicClass_prod_gen (K := K) w c, ← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
  exact cyclicClass_eq_zero_of_mem (h.prod_sub_word_mem w) (by omega)

/-- The map `f` sends the `m`-th step of the filtration to series without cyclic words shorter
than `m`. -/
theorem IsGroupLikeExpansion.extendLoops_eq_zero_of_mem {γ : Fin n → P.Pi}
    {θ : P.Pi →* Ass K (Fin n)} {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
    (h : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f) {m : ℕ} {x : LoopModule K P}
    (hx : x ∈ loopFiltration K P m) {c : Cycle (Fin n)} (hc : c.length < m) :
    extendLoops f x c = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, g, rfl⟩ := hx
    rw [extendLoops_mapDomain hf, map_mul, map_list_prod, List.map_ofFn]
    refine cyclicClass_eq_zero_of_mem (Ass.mul_mem_degreeGE_right _ ?_) hc
    have hl := prod_mem_degreeGE (List.ofFn fun i => θ (g i) - 1) (by
      intro b hb
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
      exact h.sub_one_mem _)
    rw [List.length_ofFn] at hl
    simpa only [Function.comp_def, map_sub, map_one, MonoidAlgebra.lift_of] using hl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, Pi.add_apply, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, Pi.smul_apply, hx, smul_zero]

/-- The pairing of `f ⊗ f` with a pair of cyclic words kills the steps of the filtration of the
square above their total length. -/
theorem IsGroupLikeExpansion.pairCoeff_eq_zero_of_mem {γ : Fin n → P.Pi}
    {θ : P.Pi →* Ass K (Fin n)} {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
    (h : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f) {m : ℕ}
    {z : LoopModule K P ⊗[K] LoopModule K P} (hz : z ∈ pairFiltration K P m)
    {cd : Cycle (Fin n) × Cycle (Fin n)} (hc : cd.1.length + cd.2.length < m) :
    pairCoeff f cd z = 0 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, x, y, hab, hx, hy, rfl⟩ := hz
    simp only [pairCoeff, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.mul_apply']
    by_cases h1 : cd.1.length < a
    · rw [h.extendLoops_eq_zero_of_mem hf hx h1, zero_mul]
    · rw [h.extendLoops_eq_zero_of_mem hf hy (c := cd.2) (by omega), mul_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

end GoldmanTuraev

end
