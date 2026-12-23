/-
The transferred operations of based loops exist and are unique.
-/
import Canon.GoldmanTuraev.Expansion.BasedTransfers
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedOperations
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.TransferredKappa

/-!
# The transferred operations of based loops

An expansion of a planar surface carries the double bracket to exactly one continuous bilinear
operation on series, and the self-intersection map to exactly one continuous linear map.

## Main results

* `FurtherTheory.existsUnique_carriesDoubleBracket`
* `FurtherTheory.existsUnique_carriesSelfIntersectionMap`
-/

open GoldmanTuraev GradedCompletion KV

noncomputable section

namespace FurtherTheory

variable {n : ℕ} {K : Type*} [Field K] {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ : P.Pi →* Ass K (Fin n)}

/-- If the loops `γᵢ` go to series with constant term `1`, all loops do. -/
theorem coeff_nil_of_surjective (hγ : Function.Surjective (FreeGroup.lift γ))
    (h : ∀ i, Ass.coeff [] (θ (γ i)) = 1) (x : P.Pi) : Ass.coeff [] (θ x) = 1 := by
  have hmul : ∀ x y, Ass.coeff [] (θ (x * y)) = Ass.coeff [] (θ x) * Ass.coeff [] (θ y) :=
    fun x y => by simp [map_mul, Ass.coeff_mul]
  have hone : Ass.coeff [] (θ 1) = 1 := by rw [map_one, Ass.coeff_one, if_pos rfl]
  obtain ⟨w, rfl⟩ := hγ x
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one, hone]
  | mul a b ha hb => rw [map_mul, hmul, ha, hb, mul_one]
  | of i => rw [FreeGroup.lift_apply_of, h]
  | inv_of i ih =>
    have e := hmul (γ i)⁻¹ (γ i)
    rw [inv_mul_cancel, hone, h, mul_one] at e
    rw [map_inv, FreeGroup.lift_apply_of, ← e]

/-- The terms of `θ(γᵢ)` of length at most one, as a congruence. -/
theorem sub_one_sub_gen_mem_of_coeff (h : ∀ i, Ass.coeff [] (θ (γ i)) = 1 ∧
      ∀ j, Ass.coeff [j] (θ (γ i)) = if i = j then 1 else 0) (i : Fin n) :
    θ (γ i) - 1 - Ass.gen i ∈ degreeGE (FreeAlgebra.gradedPart K (Fin n)) 2 := by
  refine Ass.mem_degreeGE_iff_coeff.2 fun w hw => ?_
  rcases w with - | ⟨y, - | ⟨z, w⟩⟩
  · simp [(h i).1, Ass.coeff_one, Ass.coeff_gen]
  · simp [(h i).2, Ass.coeff_one, Ass.coeff_gen, eq_comm]
  · simp at hw

/-- Every combination of pairs of a free class and a based loop is that of pairs of based loops. -/
theorem exists_mapDomain_classOf (m : Goldman.FreeLoopClass P.carrier × P.Pi →₀ K) :
    ∃ l : P.Pi × P.Pi →₀ K, l.mapDomain (Prod.map P.classOf id) = m :=
  Finsupp.mapDomain_surjective (Function.Surjective.prodMap P.classOf_surjective
    Function.surjective_id) m

/-- The transferred self-intersection map on a loop, by the map of free loops that `θ` induces. -/
theorem CarriesSelfIntersectionMap.exists_apply_eq
    {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
    (hf : ∀ x, f (P.classOf x) = Ass.cyclicClass (θ x))
    {T : Ass K (Fin n) →ₗ[K] (Cycle (Fin n) × List (Fin n) → K)}
    (h : CarriesSelfIntersectionMap θ T) : ∃ μ, IsSelfIntersectionMap K μ ∧ ∀ x c v,
      T (θ x) (c, v) = (μ x).sum fun q r => r * (f q.1 c * Ass.coeff v (θ q.2)) := by
  obtain ⟨μ, hμ, hT, -⟩ := h
  refine ⟨μ, hμ, fun x c v => ?_⟩
  obtain ⟨l, hl⟩ := exists_mapDomain_classOf (μ x)
  rw [hT x l hl, ← hl, Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  simp only [Prod.map, hf, id]

/-- The class of the value of a homomorphism depends only on the free class. -/
theorem exists_freeValue (θ : P.Pi →* Ass K (Fin n)) :
    ∃ f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n),
      ∀ x, f (P.classOf x) = Ass.cyclicClass (θ x) := by
  refine ⟨fun c => Ass.cyclicClass (θ (Function.surjInv P.classOf_surjective c)), fun x => ?_⟩
  obtain ⟨c, hx⟩ := exists_eq_conj_of_classOf_eq
    (Function.surjInv_eq P.classOf_surjective (P.classOf x))
  conv_rhs => rw [hx, θ.map_mul, θ.map_mul, Ass.cyclicClass_mul_comm, ← mul_assoc, ← θ.map_mul,
    inv_mul_cancel, θ.map_one, one_mul]

variable (hγ : P.IsStandardSystem γ) (h : ∀ i, Ass.coeff [] (θ (γ i)) = 1 ∧
  ∀ j, Ass.coeff [j] (θ (γ i)) = if i = j then 1 else 0)

include hγ h

/-- A continuous bilinear operation on series is determined by its values on an expansion. -/
theorem eq_of_forall_apply_apply_eq
    {T T' : Ass K (Fin n) →ₗ[K] Ass K (Fin n) →ₗ[K] (List (Fin n) × List (Fin n) → K)}
    (hT : ∀ u v, ∃ m, ∀ a ∈ degreeGE (FreeAlgebra.gradedPart K (Fin n)) m, ∀ b,
      T a b (u, v) = 0 ∧ T b a (u, v) = 0)
    (hT' : ∀ u v, ∃ m, ∀ a ∈ degreeGE (FreeAlgebra.gradedPart K (Fin n)) m, ∀ b,
      T' a b (u, v) = 0 ∧ T' b a (u, v) = 0)
    (e : ∀ x y u v, T (θ x) (θ y) (u, v) = T' (θ x) (θ y) (u, v)) : T = T' := by
  have h1 := coeff_nil_of_surjective hγ.1.2 fun i => (h i).1
  have h2 := sub_one_sub_gen_mem_of_coeff h
  refine LinearMap.ext₂ fun a b => funext fun uv => ?_
  obtain ⟨m, hm⟩ := hT uv.1 uv.2
  obtain ⟨m', hm'⟩ := hT' uv.1 uv.2
  have hz : ∀ a ∈ degreeGE (FreeAlgebra.gradedPart K (Fin n)) (max m m'), ∀ b,
      T a b uv = T' a b uv ∧ T b a uv = T' b a uv := fun a ha b => by
    obtain ⟨e1, e2⟩ := hm a (Ass.degreeGE_antitone (le_max_left _ _) ha) b
    obtain ⟨e3, e4⟩ := hm' a (Ass.degreeGE_antitone (le_max_right _ _) ha) b
    exact ⟨e1.trans e3.symm, e2.trans e4.symm⟩
  have key : T.compr₂ (LinearMap.proj uv) = T'.compr₂ (LinearMap.proj uv) :=
    eq_of_forall_apply_eq (m := max m m') h1 h2 (fun x =>
      eq_of_forall_apply_eq (m := max m m') h1 h2 (fun y => e x y uv.1 uv.2) fun b hb =>
        (hz b hb _).2) fun a ha => LinearMap.ext fun b => (hz a ha b).1
  exact LinearMap.congr_fun₂ key a b

/-- A continuous linear map of series is determined by its values on an expansion. -/
theorem eq_of_forall_apply_eq_of_continuous
    {T T' : Ass K (Fin n) →ₗ[K] (Cycle (Fin n) × List (Fin n) → K)}
    (hT : ∀ c v, ∃ m, ∀ a ∈ degreeGE (FreeAlgebra.gradedPart K (Fin n)) m, T a (c, v) = 0)
    (hT' : ∀ c v, ∃ m, ∀ a ∈ degreeGE (FreeAlgebra.gradedPart K (Fin n)) m, T' a (c, v) = 0)
    (e : ∀ x c v, T (θ x) (c, v) = T' (θ x) (c, v)) : T = T' := by
  refine LinearMap.ext fun a => funext fun cv => ?_
  obtain ⟨m, hm⟩ := hT cv.1 cv.2
  obtain ⟨m', hm'⟩ := hT' cv.1 cv.2
  have key : LinearMap.proj cv ∘ₗ T = LinearMap.proj cv ∘ₗ T' :=
    eq_of_forall_apply_eq (m := max m m') (coeff_nil_of_surjective hγ.1.2 fun i => (h i).1)
      (sub_one_sub_gen_mem_of_coeff h) (fun x => e x cv.1 cv.2) fun b hb =>
        (hm b (Ass.degreeGE_antitone (le_max_left _ _) hb)).trans
          (hm' b (Ass.degreeGE_antitone (le_max_right _ _) hb)).symm
  exact LinearMap.congr_fun key a

variable [CharZero K]

/-- An expansion carries the double bracket to an operation of degree `-1`. -/
theorem exists_carriesDoubleBracket : ∃ T, CarriesDoubleBracket θ T ∧
    ∀ p q a b, (∀ w : List (Fin n), w.length < p → Ass.coeff w a = 0) →
      (∀ w : List (Fin n), w.length < q → Ass.coeff w b = 0) →
        ∀ u v, u.length + v.length + 1 < p + q → T a b (u, v) = 0 := by
  obtain ⟨κ, hκ, -⟩ := existsUnique_isDoubleBracket K P
  obtain ⟨hl, hr, hof⟩ := (isDoubleBracket_iff hγ).1 hκ
  obtain ⟨T, ⟨hT, hdeg⟩, -⟩ := existsUnique_transferredKappa hγ
    (coeff_nil_of_surjective hγ.1.2 fun i => (h i).1) (sub_one_sub_gen_mem_of_coeff h) hl hr hof
  refine ⟨T, ⟨κ, hκ, hT, fun u v => ⟨u.length + v.length + 2, fun a ha b => ?_⟩⟩, hdeg⟩
  have ha' := Ass.mem_degreeGE_iff_coeff.1 ha
  have hb : ∀ w : List (Fin n), w.length < 0 → Ass.coeff w b = 0 := fun w hw =>
    absurd hw (Nat.not_lt_zero _)
  exact ⟨hdeg _ 0 a b ha' hb u v (by omega), hdeg 0 _ b a hb ha' u v (by omega)⟩

/-- **The transferred double bracket**: an expansion carries the double bracket of based loops to
exactly one operation on series. -/
theorem existsUnique_carriesDoubleBracket : ∃! T, CarriesDoubleBracket θ T := by
  obtain ⟨T, hT, -⟩ := exists_carriesDoubleBracket hγ h
  refine ⟨T, hT, ?_⟩
  obtain ⟨κ, hκ, hT, hc⟩ := hT
  rintro T' ⟨κ', hκ', hT', hc'⟩
  obtain rfl := (existsUnique_isDoubleBracket K P).unique hκ hκ'
  exact eq_of_forall_apply_apply_eq hγ h hc' hc fun x y u v => (hT' x y u v).trans (hT x y u v).symm

/-- An expansion carries the self-intersection map to a map of degree `-1`. -/
theorem exists_carriesSelfIntersectionMap : ∃ T, CarriesSelfIntersectionMap θ T ∧
    ∀ p a, (∀ w : List (Fin n), w.length < p → Ass.coeff w a = 0) →
      ∀ (c : Cycle (Fin n)) (v : List (Fin n)), c.length + v.length + 1 < p → T a (c, v) = 0 := by
  obtain ⟨κ, hκ, -⟩ := existsUnique_isDoubleBracket K P
  obtain ⟨μ, hμ, -⟩ := existsUnique_isSelfIntersectionMap K P
  obtain ⟨hl, hr, hof⟩ := (isDoubleBracket_iff hγ).1 hκ
  obtain ⟨f, hf⟩ := exists_freeValue θ
  obtain ⟨T, ⟨hT, hdeg⟩, -⟩ := existsUnique_transferredMu hγ
    (coeff_nil_of_surjective hγ.1.2 fun i => (h i).1) (sub_one_sub_gen_mem_of_coeff h) hl hr hof hf
    ((isSelfIntersectionMap_iff hγ hκ).1 hμ).1
  refine ⟨T, ⟨μ, hμ, fun x l hl c v => ?_, fun c v => ⟨c.length + v.length + 2, fun a ha =>
    hdeg _ a (Ass.mem_degreeGE_iff_coeff.1 ha) c v (by omega)⟩⟩, hdeg⟩
  rw [hT, ← hl, Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  simp only [Prod.map, hf, id]

/-- **The transferred self-intersection map**: an expansion carries the self-intersection map of
based loops to exactly one map on series. -/
theorem existsUnique_carriesSelfIntersectionMap : ∃! T, CarriesSelfIntersectionMap θ T := by
  obtain ⟨T, hT, -⟩ := exists_carriesSelfIntersectionMap hγ h
  refine ⟨T, hT, ?_⟩
  obtain ⟨μ, hμ, hT, hc⟩ := hT
  rintro T' ⟨μ', hμ', hT', hc'⟩
  obtain rfl := (existsUnique_isSelfIntersectionMap K P).unique hμ hμ'
  refine eq_of_forall_apply_eq_of_continuous hγ h hc' hc fun x c v => ?_
  obtain ⟨l, hl⟩ := exists_mapDomain_classOf (μ x)
  exact (hT' x l hl c v).trans (hT x l hl c v).symm

end FurtherTheory

end
