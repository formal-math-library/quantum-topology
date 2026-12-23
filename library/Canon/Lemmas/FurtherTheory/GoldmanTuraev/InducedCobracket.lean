/-
The transferred framed cobracket and the transferred self-intersection map.
-/
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.InducedBracket

/-!
# The transferred framed cobracket and the transferred self-intersection map

The framed cobracket of free loops is the alternating part of the self-intersection map `μ` of based
loops, with the opposite sign and a term for the trivial loop.  An expansion transfers both, and
the transferred maps are related in the same way.

## Main results

* `FurtherTheory.carriesFramedCobracket_cyclicClass`
-/

open KV GradedCompletion GoldmanTuraev
open scoped TensorProduct

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ : P.Pi →* Ass K (Fin n)} {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
  {D : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K}

omit [CharZero K] in
/-- The coefficient of an interchanged pair. -/
theorem pairCoeff_comm (c d : Cycle (Fin n)) (z : LoopModule K P ⊗[K] LoopModule K P) :
    pairCoeff f (c, d) (TensorProduct.comm K _ _ z) = pairCoeff f (d, c) z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add z z' hz hz' => rw [map_add, map_add, map_add, hz, hz']
  | tmul x y => rw [TensorProduct.comm_tmul]; exact mul_comm _ _

omit [CharZero K] in
/-- The coefficient of a combination of pairs of a free class and a based loop. -/
theorem pairCoeff_classPairs (hf : IsInducedMap θ f) (c d : Cycle (Fin n))
    (m : Goldman.FreeLoopClass P.carrier × P.Pi →₀ K) :
    pairCoeff f (c, d) (classPairs K id (Finsupp.mapDomain (fun q => (q.1, P.classOf q.2)) m)) =
      ∑ v ∈ d.lists.toFinset, m.sum fun q r => r * (f q.1 c * Ass.coeff v (θ q.2)) := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m m' hm hm' =>
    rw [Finsupp.mapDomain_add, map_add, map_add, hm, hm', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ =>
      (Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm
  | single q r =>
    have hgen : ∀ z, extendLoops f (Finsupp.single z 1) = f z := fun z => by
      rw [extendLoops, Finsupp.linearCombination_single, one_smul]
    rw [Finsupp.mapDomain_single, classPairs, Finsupp.linearCombination_single, map_smul]
    show r • (extendLoops f (Finsupp.single q.1 1) c *
      extendLoops f (Finsupp.single (P.classOf q.2) 1) d) = _
    rw [hgen, hgen, hf, Ass.cyclicClass_apply, Finset.mul_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finsupp.sum_single_index (zero_mul _)]

/-- **The transferred framed cobracket is induced by the transferred self-intersection map**: if
the group-like expansion `θ` carries the framed cobracket to `D` and the self-intersection map `μ`
to `T`, then `D |a|` is minus the alternating part of `T a`, its second factor made cyclic, and
`|a| ∧ 1`. -/
theorem carriesFramedCobracket_cyclicClass (h : CarriesFramedCobracket γ θ f D)
    {μ : P.Pi → (Goldman.FreeLoopClass P.carrier × P.Pi →₀ K)}
    (hμ : ∀ x, framedTuraevCobracket K P (loopGen K P (P.classOf x)) =
      -(classPairs K id (Finsupp.mapDomain (fun q => (q.1, P.classOf q.2)) (μ x)) -
        TensorProduct.comm K _ _
          (classPairs K id (Finsupp.mapDomain (fun q => (q.1, P.classOf q.2)) (μ x)))) +
        (loopGen K P (P.classOf x) ⊗ₜ[K] trivialLoop K P -
          trivialLoop K P ⊗ₜ[K] loopGen K P (P.classOf x)))
    {T : Ass K (Fin n) →ₗ[K] (Cycle (Fin n) × List (Fin n) → K)}
    (hT : ∀ x c v, T (θ x) (c, v) = (μ x).sum fun q r => r * (f q.1 c * Ass.coeff v (θ q.2)))
    (hdeg : ∀ p a, (∀ w : List (Fin n), w.length < p → Ass.coeff w a = 0) →
      ∀ (c : Cycle (Fin n)) (v : List (Fin n)), c.length + v.length + 1 < p → T a (c, v) = 0)
    (a : Ass K (Fin n)) (c d : Cycle (Fin n)) :
    D (Ass.cyclicClass a) (c, d) =
      -(∑ v ∈ d.lists.toFinset, T a (c, v) - ∑ v ∈ c.lists.toFinset, T a (d, v)) +
        ((if d = Cycle.nil then Ass.cyclicClass a c else 0) -
          if c = Cycle.nil then Ass.cyclicClass a d else 0) := by
  obtain ⟨hθ, hf, δ, e1, e2, e3⟩ := h
  have h1 := coeff_nil_of_exp hθ.1
  have h2 := sub_one_sub_gen_mem hθ.1 (IsGroupLikeExpansion.coeff_singleton hθ)
  obtain ⟨s, hs, hsx⟩ := exists_completedLoops_eq hθ.2.1.1.2 h1 h2 hf a
  obtain ⟨x, hx, hsx⟩ := hsx (c.length + d.length + 1 + 1)
  let R : Ass K (Fin n) →ₗ[K] K :=
    -(∑ v ∈ d.lists.toFinset, LinearMap.proj (c, v) ∘ₗ T -
        ∑ v ∈ c.lists.toFinset, LinearMap.proj (d, v) ∘ₗ T) +
      ((if d = Cycle.nil then LinearMap.proj c ∘ₗ Ass.cyclicClass else 0) -
        if c = Cycle.nil then LinearMap.proj d ∘ₗ Ass.cyclicClass else 0)
  have hR : ∀ a, R a = -(∑ v ∈ d.lists.toFinset, T a (c, v) - ∑ v ∈ c.lists.toFinset, T a (d, v)) +
      ((if d = Cycle.nil then Ass.cyclicClass a c else 0) -
        if c = Cycle.nil then Ass.cyclicClass a d else 0) := fun a => by
    simp only [R, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sub_apply,
      LinearMap.sum_apply]
    congr 2 <;> split_ifs <;> rfl
  have hgen : ∀ x, extendLoops f (loopGen K P (P.classOf x)) = Ass.cyclicClass (θ x) := fun x => by
    rw [extendLoops, Finsupp.linearCombination_single, one_smul, hf]
  have hone : ∀ u : Cycle (Fin n), extendLoops f (trivialLoop K P) u =
      if u = Cycle.nil then 1 else 0 := fun u => by
    rw [trivialLoop, extendLoops, Finsupp.linearCombination_single, one_smul, hf, map_one]
    have e := Ass.cyclicClass_prod_gen (K := K) ([] : List (Fin n)) u
    rw [List.map_nil, List.prod_nil] at e
    rw [e, Cycle.coe_nil]
    exact if_congr eq_comm rfl rfl
  have htmul : ∀ x y : LoopModule K P, pairCoeff f (c, d) (x ⊗ₜ[K] y) =
      extendLoops f x c * extendLoops f y d := fun _ _ => rfl
  have hloops : ∀ x : P.Pi, pairCoeff f (c, d)
      (framedTuraevCobracket K P (loopGen K P (P.classOf x))) = R (θ x) := fun x => by
    rw [hR, hμ, map_add, map_neg, map_sub, map_sub, pairCoeff_comm, pairCoeff_classPairs hf,
      pairCoeff_classPairs hf, htmul, htmul, hone, hone, hgen]
    simp only [hT, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul]
  have hall : ∀ x : MonoidAlgebra K P.Pi, pairCoeff f (c, d)
      (framedTuraevCobracket K P (Finsupp.mapDomain P.classOf x.coeff)) =
        R (MonoidAlgebra.lift K _ P.Pi θ x) := fun x => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x x' hx hx' =>
      rw [MonoidAlgebra.coeff_add, Finsupp.mapDomain_add, map_add, map_add, hx, hx', map_add,
        map_add]
    | single g r =>
      rw [← MonoidAlgebra.smul_of, MonoidAlgebra.coeff_smul, Finsupp.mapDomain_smul, map_smul,
        map_smul, map_smul, map_smul, MonoidAlgebra.lift_of, ← hloops]
      simp [loopGen]
  have hzero : R (a - MonoidAlgebra.lift K _ P.Pi θ x) = 0 := by
    have hx' := Ass.mem_degreeGE_iff_coeff.1 hx
    have hlen : ∀ u : Cycle (Fin n), ∀ v ∈ u.lists.toFinset, v.length = u.length := fun u v hv => by
      rw [← Cycle.length_coe, Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hv)]
    rw [hR, cyclicClass_eq_zero hx' (by omega), cyclicClass_eq_zero hx' (by omega),
      Finset.sum_eq_zero fun v hv => hdeg _ _ hx' c v (by have := hlen d v hv; omega),
      Finset.sum_eq_zero fun v hv => hdeg _ _ hx' d v (by have := hlen c v hv; omega)]
    simp
  let N : Submodule K (LoopModule K P ⊗[K] LoopModule K P) := ⊥
  let G := fun m => (pairFiltration K P m).map N.mkQ
  let φ := LinearMap.proj (c.length + d.length + 1) ∘ₗ (filtrationCompletion G).subtype ∘ₗ δ
  have hφ : φ s = φ (filtrationCompletion.of _ (Finsupp.mapDomain P.classOf x.coeff)) :=
    sub_eq_zero.1 ((map_sub φ _ _).symm.trans (e2 _ _ hsx))
  rw [map_sub, sub_eq_zero] at hzero
  rw [← hR, hzero, ← hall, ← hs]
  exact (e3 s _ (c, d) trivial (Nat.lt_succ_self _) _
    (hφ.trans (congrFun (congrArg Subtype.val (e1 _)) _)).symm).symm

end FurtherTheory

end
