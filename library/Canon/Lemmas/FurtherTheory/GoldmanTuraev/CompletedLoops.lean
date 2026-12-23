/-
Series of cyclic words as images of completed free loops.
-/
import Canon.GoldmanTuraev.Expansion.Basic
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.TransferredKappa

/-!
# Series of cyclic words from completed loops

The class `|a|` of a series `a` is the image, under a group-like expansion, of an element of the
completion of the span of the free loops, and combinations of loops approach both.

## Main results

* `FurtherTheory.completedLoops_eq_of_sub_mem`: the coefficients, read on a combination of loops.
* `FurtherTheory.exists_completedLoops_eq`: the element over the class of a series.
-/

open GoldmanTuraev GradedCompletion KV

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory

variable {K : Type*} [Field K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ : P.Pi →* Ass K (Fin n)} {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}

/-- The class of a series has no cyclic word shorter than the words of the series. -/
theorem cyclicClass_eq_zero {a : Ass K (Fin n)} {p : ℕ}
    (ha : ∀ w : List (Fin n), w.length < p → Ass.coeff w a = 0) {c : Cycle (Fin n)}
    (hc : c.length < p) : Ass.cyclicClass a c = 0 := by
  rw [Ass.cyclicClass_apply]
  refine Finset.sum_eq_zero fun w hw => ha w ?_
  rwa [← Cycle.length_coe w, Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw)]

/-- The linear extension of the map of free classes that `θ` induces. -/
theorem extendLoops_mapDomain (hf : IsInducedMap θ f) (a : MonoidAlgebra K P.Pi) :
    extendLoops f (Finsupp.mapDomain P.classOf a.coeff) =
      Ass.cyclicClass (MonoidAlgebra.lift K (Ass K (Fin n)) P.Pi θ a) := by
  rw [extendLoops]
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' =>
    rw [MonoidAlgebra.coeff_add, Finsupp.mapDomain_add, map_add, ha, ha', map_add, map_add]
  | single g r =>
    rw [MonoidAlgebra.coeff_single, Finsupp.mapDomain_single, Finsupp.linearCombination_single,
      hf g, ← MonoidAlgebra.smul_of, map_smul, map_smul, MonoidAlgebra.lift_of]

/-- The step `m` of the filtration of the loops has no coefficient at a shorter cyclic word. -/
theorem extendLoops_eq_zero (hf : IsInducedMap θ f) (h1 : ∀ α, Ass.coeff [] (θ α) = 1) {m : ℕ}
    {x : LoopModule K P} (hx : x ∈ loopFiltration K P m) {c : Cycle (Fin n)} (hc : c.length < m) :
    extendLoops f x c = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, g, rfl⟩ := hx
    have hg := wordProduct_mem (K := K) (γ := g) (List.finRange m)
    rw [List.length_finRange, wordProduct, ← List.ofFn_eq_map] at hg
    have := lift_mem_degreeGE h1 (mul_mem_augmentationPower_right (MonoidAlgebra.of K P.Pi h) hg)
    rw [extendLoops_mapDomain hf]
    exact cyclicClass_eq_zero (Ass.mem_degreeGE_iff_coeff.1 this) hc
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, Pi.add_apply, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, Pi.smul_apply, hx, smul_zero]

/-- A step of the augmentation filtration is spanned by the products `h (g₁ - 1) ⋯ (g_m - 1)`. -/
theorem augmentationPower_le_span (G : Type*) [Group G] (m : ℕ) :
    augmentationPower K G m ≤ Submodule.span K {x | ∃ (h : G) (g : Fin m → G), x =
      MonoidAlgebra.of K G h * (List.ofFn fun i => MonoidAlgebra.of K G (g i) - 1).prod} := by
  induction m with
  | zero =>
    intro a _
    induction a using MonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add a a' ha ha' => exact add_mem (ha trivial) (ha' trivial)
    | single g r =>
      rw [← MonoidAlgebra.smul_of]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨g, Fin.elim0, by simp⟩)
  | succ m ih =>
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, b, hb, rfl⟩
    replace hb := ih hb
    induction hb using Submodule.span_induction with
    | zero => simp
    | add b b' _ _ h h' => rw [mul_add]; exact add_mem h h'
    | smul r b _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
    | mem b hb =>
      obtain ⟨h, k, rfl⟩ := hb
      refine Submodule.subset_span ⟨h, Fin.cons (h⁻¹ * g * h) k, ?_⟩
      rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, ← mul_assoc, sub_mul, mul_sub, ← map_mul,
        ← map_mul, one_mul, mul_one]
      simp [mul_assoc]

/-- The classes of the step `m` of the augmentation filtration. -/
theorem mapDomain_mem_loopFiltration {m : ℕ} {a : MonoidAlgebra K P.Pi}
    (ha : a ∈ augmentationPower K P.Pi m) :
    Finsupp.mapDomain P.classOf a.coeff ∈ loopFiltration K P m := by
  replace ha := augmentationPower_le_span P.Pi m ha
  induction ha using Submodule.span_induction with
  | zero => simp
  | add b b' _ _ h h' =>
    rw [MonoidAlgebra.coeff_add, Finsupp.mapDomain_add]
    exact add_mem h h'
  | smul r b _ h =>
    rw [MonoidAlgebra.coeff_smul, Finsupp.mapDomain_smul]
    exact Submodule.smul_mem _ r h
  | mem b hb =>
    obtain ⟨h, k, rfl⟩ := hb
    exact Submodule.subset_span ⟨h, k, rfl⟩

/-- The coefficients of the image of a completed loop, read on an element of the module that agrees
with it up to a step of the filtration. -/
theorem completedLoops_eq_of_sub_mem (hf : IsInducedMap θ f) (h1 : ∀ α, Ass.coeff [] (θ α) = 1)
    {s : filtrationCompletion (loopFiltration K P)} {m : ℕ} {y : LoopModule K P}
    (hy : s - filtrationCompletion.of (loopFiltration K P) y ∈
      filtrationCompletion.filtration (loopFiltration K P) m) {c : Cycle (Fin n)}
    (hc : c.length < m) : completedLoops f s c = extendLoops f y c := by
  have hy' : s.1 m - (loopFiltration K P m).mkQ y = 0 := hy
  obtain ⟨z, hz, hz'⟩ := s.2 (c.length + 1) m
  have e1 := extendLoops_eq_zero hf h1
    ((Submodule.Quotient.eq _).1 (hz'.trans (sub_eq_zero.1 hy'))) hc
  have e2 := extendLoops_eq_zero hf h1 ((Submodule.Quotient.eq _).1
    ((Quotient.out_eq (s.1 (c.length + 1))).trans hz.symm)) c.length.lt_succ_self
  rw [map_sub, Pi.sub_apply, sub_eq_zero] at e1 e2
  exact e2.trans e1

/-- Every completed loop lies in the lowest step of the filtration. -/
theorem mem_filtration_zero (s : filtrationCompletion (loopFiltration K P)) :
    s ∈ filtrationCompletion.filtration (loopFiltration K P) 0 := by
  obtain ⟨z, hz, -⟩ := s.2 0 0
  refine LinearMap.mem_ker.2 (hz.symm.trans ((Submodule.Quotient.mk_eq_zero _).2 ?_))
  obtain ⟨l, rfl⟩ := Finsupp.mapDomain_surjective P.classOf_surjective z
  exact mapDomain_mem_loopFiltration (a := .ofCoeff l) trivial

/-- **The completed loop over the class of a series** `a`, with the combinations of loops that
approach both. -/
theorem exists_completedLoops_eq (hγ : Function.Surjective (FreeGroup.lift γ))
    (h1 : ∀ α, Ass.coeff [] (θ α) = 1)
    (h2 : ∀ i, θ (γ i) - 1 - Ass.gen i ∈ degreeGE (FreeAlgebra.gradedPart K (Fin n)) 2)
    (hf : IsInducedMap θ f) (a : Ass K (Fin n)) :
    ∃ s : filtrationCompletion (loopFiltration K P), completedLoops f s = Ass.cyclicClass a ∧
      ∀ m, ∃ x : MonoidAlgebra K P.Pi,
        a - MonoidAlgebra.lift K (Ass K (Fin n)) P.Pi θ x ∈
            degreeGE (FreeAlgebra.gradedPart K (Fin n)) m ∧
          s - filtrationCompletion.of (loopFiltration K P) (Finsupp.mapDomain P.classOf x.coeff) ∈
            filtrationCompletion.filtration (loopFiltration K P) m := by
  have h0 : a ∈ degreeGE (FreeAlgebra.gradedPart K (Fin n)) 0 :=
    Ass.mem_degreeGE_iff_coeff.2 fun w hw => absurd hw (Nat.not_lt_zero _)
  choose x hx using fun m => (exists_sub_lift_mem h1 h2 h0 m).imp fun _ h => h.2
  have hmem : ∀ m m', m ≤ m' → Finsupp.mapDomain P.classOf (x m').coeff -
      Finsupp.mapDomain P.classOf (x m).coeff ∈ loopFiltration K P m := fun m m' hm => by
    have : x m' - x m ∈ augmentationPower K P.Pi m := by
      refine mem_augmentationPower_of_lift_mem hγ h1 h2 ?_
      have := sub_mem (hx m) (Ass.degreeGE_antitone hm (hx m'))
      rwa [sub_sub_sub_cancel_left, ← map_sub] at this
    have := mapDomain_mem_loopFiltration this
    rwa [MonoidAlgebra.coeff_sub, Finsupp.mapDomain_sub] at this
  let s : filtrationCompletion (loopFiltration K P) :=
    ⟨fun m => (loopFiltration K P m).mkQ (Finsupp.mapDomain P.classOf (x m).coeff), fun m m' =>
      ⟨Finsupp.mapDomain P.classOf (x (max m m')).coeff,
        (Submodule.Quotient.eq _).2 (hmem m _ (le_max_left _ _)),
        (Submodule.Quotient.eq _).2 (hmem m' _ (le_max_right _ _))⟩⟩
  have hs : ∀ m, s - filtrationCompletion.of (loopFiltration K P)
      (Finsupp.mapDomain P.classOf (x m).coeff) ∈
        filtrationCompletion.filtration (loopFiltration K P) m := fun m =>
    sub_self ((loopFiltration K P m).mkQ (Finsupp.mapDomain P.classOf (x m).coeff))
  refine ⟨s, funext fun c => ?_, fun m => ⟨x m, hx m, hs m⟩⟩
  rw [completedLoops_eq_of_sub_mem hf h1 (hs (c.length + 1)) c.length.lt_succ_self,
    extendLoops_mapDomain hf, eq_comm, ← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
  exact cyclicClass_eq_zero (Ass.mem_degreeGE_iff_coeff.1 (hx _)) c.length.lt_succ_self

end FurtherTheory

end
