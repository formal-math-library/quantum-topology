/-
The Lie bialgebra of loops on a planar surface.
-/
import Canon.GoldmanTuraev.SurfaceOperations
import Canon.Lemmas.GoldmanTuraev.Bialgebra.CoJacobi
import Canon.Lemmas.GoldmanTuraev.Bialgebra.Involutive
import Canon.Lemmas.GoldmanTuraev.Surface.Operations
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The Lie bialgebra of loops

The identities of the gap formulas carried to a planar surface: the cocycle identity, co-Jacobi
and involutivity, for the framed cobracket and for Turaev's, and the formula of the framed
cobracket by the self-intersection map.

## Main results

* `GoldmanTuraev.framedTuraevCobracket_goldmanBracket`,
  `GoldmanTuraev.turaevCobracket_goldmanBracket`
* `GoldmanTuraev.framedTuraevCobracket_coJacobi`, `GoldmanTuraev.turaevCobracket_coJacobi`
* `GoldmanTuraev.goldmanBracket_framedTuraevCobracket`,
  `GoldmanTuraev.goldmanBracket_turaevCobracket`
* `GoldmanTuraev.exists_selfIntersection_formula`
-/

open scoped TensorProduct
open FreeGroup (of)

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

namespace Gap

variable {n : ℕ} {K : Type*} [Field K]

variable (K) in
/-- The double bracket `κ` of the self-intersection map. -/
def intersectionBracket (a b : FreeGroup (Fin n)) : Pairs K n :=
  -swappedBracket K a b + (1 / 2 : K) • (Finsupp.single (1, a * b) 1 +
    Finsupp.single (b * a, 1) 1 - Finsupp.single (a, b) 1 - Finsupp.single (b, a) 1)

variable [CharZero K]

theorem intersectionBracket_mul_left (a b c : FreeGroup (Fin n)) :
    intersectionBracket K (a * b) c = push K (inR b) (intersectionBracket K a c) +
      push K (inL a) (intersectionBracket K b c) := by
  simp only [intersectionBracket, swappedBracket_mul_left, map_add, map_sub, map_neg, map_smul,
    push_single, inL, inR, one_mul, mul_one, mul_assoc]
  module

theorem intersectionBracket_mul_right (a b c : FreeGroup (Fin n)) :
    intersectionBracket K a (b * c) = push K (outR c) (intersectionBracket K a b) +
      push K (outL b) (intersectionBracket K a c) := by
  simp only [intersectionBracket, swappedBracket_mul_right, map_add, map_sub, map_neg, map_smul,
    push_single, outL, outR, one_mul, mul_one, mul_assoc]
  module

theorem intersectionBracket_of (i j : Fin n) :
    intersectionBracket K (of i) (of j) =
      if i = j then Finsupp.single (1, of i * of i) 1 - Finsupp.single (of i, of i) 1
      else if j < i then Finsupp.single (1, of i * of j) 1 + Finsupp.single (of j * of i, 1) 1 -
        Finsupp.single (of i, of j) 1 - Finsupp.single (of j, of i) 1
      else 0 := by
  simp only [intersectionBracket, swappedBracket_of]
  rcases lt_trichotomy i j with hij | hij | hij
  all_goals
    first
    | subst hij
      simp only [sub_self, halfSign_zero, ↓reduceIte, zero_smul, zero_add]
      module
    | simp only [Fin.lt_def] at hij ⊢
      simp (disch := omega) only [halfSign_of_pos, halfSign_of_neg, if_neg, if_pos, Fin.ext_iff,
        zero_smul, add_zero]
      module

omit [CharZero K] in
/-- The join term is `κ` with its first entry a free loop. -/
theorem joinTerm_eq (a b : FreeGroup (Fin n)) :
    joinTerm K a b =
      push K (fun z => (ConjClasses.mk z.1, z.2)) (intersectionBracket K a b) := by
  simp only [joinTerm, intersectionBracket, swappedBracket, splitLoop_eq, map_add, map_sub,
    map_neg, map_smul, push_push, push_single, Function.comp_def, Prod.swap,
    conjClasses_mk_mul_comm b a]

end Gap

open Gap (push spread)

section Transfer

variable {n : ℕ} {P : PlanarSurface n} {K : Type*} [Field K] {ι : Type*}
  (c : ι → Goldman.FreeLoopClass P.carrier)

variable (K) in
/-- A combination of triples, as the tensor of the loops at their images. -/
def classTriples : (ι × ι × ι →₀ K) →ₗ[K]
    (LoopModule K P ⊗[K] LoopModule K P) ⊗[K] LoopModule K P :=
  Finsupp.linearCombination K fun z =>
    (Finsupp.single (c z.1) 1 ⊗ₜ[K] Finsupp.single (c z.2.1) 1) ⊗ₜ[K] Finsupp.single (c z.2.2) 1

theorem classPairs_push_left (p : ι) (v : ι →₀ K) :
    classPairs K c (push K (fun q => (q, p)) v) =
      Finsupp.mapDomain c v ⊗ₜ[K] Finsupp.single (c p) 1 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.mapDomain_add, TensorProduct.add_tmul, hx, hy]
  | single q r => simp [classPairs, TensorProduct.smul_tmul']

theorem classPairs_push_right (p : ι) (v : ι →₀ K) :
    classPairs K c (push K (fun q => (p, q)) v) =
      Finsupp.single (c p) 1 ⊗ₜ[K] Finsupp.mapDomain c v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.mapDomain_add, TensorProduct.tmul_add, hx, hy]
  | single q r => simp [classPairs, ← TensorProduct.tmul_smul]

theorem classTriples_push (p : ι) (v : ι × ι →₀ K) :
    classTriples K c (push K (fun q => (q.1, q.2, p)) v) =
      classPairs K c v ⊗ₜ[K] Finsupp.single (c p) 1 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  | single q r => simp [classPairs, classTriples, TensorProduct.smul_tmul']

end Transfer

section Surface

variable (K : Type*) [Field K] [CharZero K] {n : ℕ} (P : PlanarSurface n)

/-- The cyclic permutation `a ⊗ b ⊗ c ↦ c ⊗ a ⊗ b` of three loops. -/
def cyclePerm : (LoopModule K P ⊗[K] LoopModule K P) ⊗[K] LoopModule K P →ₗ[K]
    (LoopModule K P ⊗[K] LoopModule K P) ⊗[K] LoopModule K P :=
  (TensorProduct.assoc K _ _ _).symm.toLinearMap ∘ₗ (TensorProduct.comm K _ _).toLinearMap

/-- The sum of the three cyclic permutations of three loops. -/
def cyclicSum : (LoopModule K P ⊗[K] LoopModule K P) ⊗[K] LoopModule K P →ₗ[K]
    (LoopModule K P ⊗[K] LoopModule K P) ⊗[K] LoopModule K P :=
  LinearMap.id + cyclePerm K P + cyclePerm K P ∘ₗ cyclePerm K P

/-- A loop acting on a tensor square by the bracket. -/
def squareAction (x : LoopModule K P) :
    LoopModule K P ⊗[K] LoopModule K P →ₗ[K] LoopModule K P ⊗[K] LoopModule K P :=
  TensorProduct.map (goldmanBracket K P x) LinearMap.id +
    TensorProduct.map LinearMap.id (goldmanBracket K P x)

variable {P} {γ : Fin n → P.Pi}

/-- The operations on the classes of a standard system. -/
theorem operations_classMap (hγ : P.IsStandardSystem γ) :
    (∀ x y, goldmanBracket K P (Finsupp.single (classMap (FreeGroup.lift γ) x) 1)
        (Finsupp.single (classMap (FreeGroup.lift γ) y) 1) =
      Finsupp.mapDomain (classMap (FreeGroup.lift γ)) (Gap.classBracket K x y)) ∧
    (∀ x, framedTuraevCobracket K P (Finsupp.single (classMap (FreeGroup.lift γ) x) 1) =
      classPairs K (classMap (FreeGroup.lift γ)) (Gap.classCobracket K x)) ∧
    framedTuraevCobracket K P (trivialLoop K P) = 0 ∧
    turaevCobracket K P = (trivialPairs K P).mkQ ∘ₗ framedTuraevCobracket K P := by
  obtain ⟨br, δ, -, hbrU, -, hδU, h0, -, hTU, hb, hc⟩ := exists_operations K hγ
  obtain rfl : goldmanBracket K P = br :=
    hbrU _ (existsUnique_isGoldmanBracket K P).exists.choose_spec
  obtain rfl : framedTuraevCobracket K P = δ :=
    hδU _ (existsUnique_isFramedTuraevCobracket K P).exists.choose_spec
  exact ⟨hb, hc, h0, hTU _ (existsUnique_isTuraevCobracket K P).exists.choose_spec⟩

variable {K}

/-- A standard class acting on a pair of classes. -/
theorem squareAction_classPairs (hγ : P.IsStandardSystem γ)
    (x : ConjClasses (FreeGroup (Fin n)))
    (u : ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) →₀ K) :
    squareAction K P (Finsupp.single (classMap (FreeGroup.lift γ) x) 1)
        (classPairs K (classMap (FreeGroup.lift γ)) u) =
      classPairs K (classMap (FreeGroup.lift γ)) (Gap.pairAction K x u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    simp only [Gap.pairAction, Gap.spread_single, map_smul, map_add, classPairs_push_left,
      classPairs_push_right, ← (operations_classMap K hγ).1]
    simp [squareAction, classPairs]

/-- The cocycle identity on the loops of words. -/
theorem framedTuraevCobracket_bracket_classes (hγ : P.IsStandardSystem γ)
    (x y : ConjClasses (FreeGroup (Fin n))) :
    framedTuraevCobracket K P (goldmanBracket K P
        (Finsupp.single (classMap (FreeGroup.lift γ) x) 1)
        (Finsupp.single (classMap (FreeGroup.lift γ) y) 1)) =
      squareAction K P (Finsupp.single (classMap (FreeGroup.lift γ) x) 1)
          (framedTuraevCobracket K P (Finsupp.single (classMap (FreeGroup.lift γ) y) 1)) -
        squareAction K P (Finsupp.single (classMap (FreeGroup.lift γ) y) 1)
          (framedTuraevCobracket K P (Finsupp.single (classMap (FreeGroup.lift γ) x) 1)) := by
  obtain ⟨hb, hc, -⟩ := operations_classMap K hγ
  have hlin : ∀ u, framedTuraevCobracket K P
      (Finsupp.mapDomain (classMap (FreeGroup.lift γ)) u) =
      classPairs K (classMap (FreeGroup.lift γ)) (spread K (Gap.classCobracket K) u) := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [Finsupp.mapDomain_add, map_add, ha, hb]
    | single z r =>
      rw [Finsupp.mapDomain_single, ← Finsupp.smul_single_one _ r, map_smul, hc,
        Gap.spread_single, map_smul]
  rw [hb, hlin, Gap.classCobracket_classBracket, hc, hc, squareAction_classPairs hγ,
    squareAction_classPairs hγ, map_sub]

/-- **The cocycle identity** of the framed cobracket. -/
theorem framedTuraevCobracket_goldmanBracket (x y : LoopModule K P) :
    framedTuraevCobracket K P (goldmanBracket K P x y) =
      squareAction K P x (framedTuraevCobracket K P y) -
        squareAction K P y (framedTuraevCobracket K P x) := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  have hadd : ∀ a b u, squareAction K P (a + b) u =
      squareAction K P a u + squareAction K P b u := fun a b u => by
    simp only [squareAction, map_add, TensorProduct.map_add_left, TensorProduct.map_add_right,
      LinearMap.add_apply]
    abel
  have hsmul : ∀ (r : K) a u, squareAction K P (r • a) u = r • squareAction K P a u :=
    fun r a u => by
      simp only [squareAction, map_smul, TensorProduct.map_smul_left,
        TensorProduct.map_smul_right, LinearMap.add_apply, LinearMap.smul_apply, smul_add]
  induction x using Finsupp.induction_linear with
  | zero => simp [squareAction]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, hadd, ha, hb]; abel
  | single X r =>
  induction y using Finsupp.induction_linear with
  | zero => simp [squareAction]
  | add a b ha hb => simp only [map_add, hadd, ha, hb]; abel
  | single Y s =>
    obtain ⟨x, rfl⟩ := (classMap_bijective hγ.1 P.classOf_surjective).2 X
    obtain ⟨y, rfl⟩ := (classMap_bijective hγ.1 P.classOf_surjective).2 Y
    rw [← Finsupp.smul_single_one _ r, ← Finsupp.smul_single_one _ s]
    simp only [map_smul, LinearMap.smul_apply, hsmul,
      framedTuraevCobracket_bracket_classes hγ, smul_sub]
    module

/-- The bracket of the two loops of the framed cobracket is zero. -/
theorem goldmanBracket_framedTuraevCobracket (x : LoopModule K P) :
    TensorProduct.lift (goldmanBracket K P) (framedTuraevCobracket K P x) = 0 := by
  suffices h : TensorProduct.lift (goldmanBracket K P) ∘ₗ framedTuraevCobracket K P = 0 from
    LinearMap.congr_fun h x
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨hb, hc, -⟩ := operations_classMap K hγ
  refine Finsupp.lhom_ext' fun X => LinearMap.ext_ring ?_
  obtain ⟨x, rfl⟩ := (classMap_bijective hγ.1 P.classOf_surjective).2 X
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply, hc]
  have h : ∀ u, TensorProduct.lift (goldmanBracket K P)
      (classPairs K (classMap (FreeGroup.lift γ)) u) =
      Finsupp.mapDomain (classMap (FreeGroup.lift γ))
        (spread K (fun p => Gap.classBracket K p.1 p.2) u) := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, Finsupp.mapDomain_add, ha, hb]
    | single p r => simp [classPairs, Finsupp.mapDomain_smul, hb]
  rw [h, Gap.classBracket_classCobracket, Finsupp.mapDomain_zero]

/-- **Co-Jacobi identity** of the framed cobracket. -/
theorem framedTuraevCobracket_coJacobi (x : LoopModule K P) :
    cyclicSum K P
      (TensorProduct.map (framedTuraevCobracket K P) LinearMap.id
        (framedTuraevCobracket K P x)) = 0 := by
  suffices h : cyclicSum K P ∘ₗ
      TensorProduct.map (framedTuraevCobracket K P) LinearMap.id ∘ₗ
        framedTuraevCobracket K P = 0 from LinearMap.congr_fun h x
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨-, hc, -⟩ := operations_classMap K hγ
  refine Finsupp.lhom_ext' fun X => LinearMap.ext_ring ?_
  obtain ⟨x, rfl⟩ := (classMap_bijective hγ.1 P.classOf_surjective).2 X
  have h : ∀ u, TensorProduct.map (framedTuraevCobracket K P) LinearMap.id
      (classPairs K (classMap (FreeGroup.lift γ)) u) =
      classTriples K (classMap (FreeGroup.lift γ)) (spread K (fun p =>
        push K (fun q => (q.1, q.2, p.2)) (Gap.classCobracket K p.1)) u) := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single p r =>
      rw [Gap.spread_single, map_smul, classTriples_push]
      simp [classPairs, hc]
  have hp : ∀ u, cyclePerm K P (classTriples K (classMap (FreeGroup.lift γ)) u) =
      classTriples K (classMap (FreeGroup.lift γ)) (push K Gap.cycleEntries u) := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single p r => simp [classTriples, cyclePerm, Gap.cycleEntries]
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    cyclicSum, LinearMap.add_apply, LinearMap.id_apply, hc, h, hp, ← map_add]
  exact (congrArg _ (Gap.classCobracket_coJacobi x)).trans (map_zero _)

/-! ### Turaev's cobracket -/

variable (K P) in
/-- The projection `ϖ` of `K|π|` onto `K|π|/K1`. -/
def loopProjection : LoopModule K P →ₗ[K] LoopModule K P ⧸ Submodule.span K {trivialLoop K P} :=
  (Submodule.span K {trivialLoop K P}).mkQ

omit [CharZero K] in
theorem loopProjection_trivialLoop : loopProjection K P (trivialLoop K P) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _)

omit [CharZero K] in
/-- Pairs with a trivial loop vanish in the square of the quotient. -/
theorem trivialPairs_le_ker :
    trivialPairs K P ≤ LinearMap.ker (TensorProduct.map (loopProjection K P)
      (loopProjection K P)) := by
  refine Submodule.span_le.2 ?_
  rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩) <;>
    simp [loopProjection_trivialLoop]

/-- The constant loop is central and is killed by the framed cobracket. -/
theorem trivialLoop_operations : framedTuraevCobracket K P (trivialLoop K P) = 0 ∧
    ∀ x, goldmanBracket K P (trivialLoop K P) x = 0 ∧
      goldmanBracket K P x (trivialLoop K P) = 0 := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨hb, -, h0, -⟩ := operations_classMap K hγ
  refine ⟨h0, fun x => ?_⟩
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha.1, ha.2, hb.1, hb.2, add_zero, and_self]
  | single X r =>
    obtain ⟨x, rfl⟩ := (classMap_bijective hγ.1 P.classOf_surjective).2 X
    have ht : trivialLoop K P = Finsupp.single
        (classMap (FreeGroup.lift γ) (ConjClasses.mk 1)) (1 : K) := by
      rw [trivialLoop, ← map_one (FreeGroup.lift γ)]
      rfl
    rw [← Finsupp.smul_single_one _ r, ht]
    simp only [map_smul, LinearMap.smul_apply, hb, Gap.classBracket_one_left,
      Gap.classBracket_swap (ConjClasses.mk 1) x, neg_zero, Finsupp.mapDomain_zero, smul_zero,
      and_self]

/-- A loop acting by the bracket preserves the pairs with a trivial loop. -/
theorem squareAction_mem_trivialPairs (x : LoopModule K P)
    {u : LoopModule K P ⊗[K] LoopModule K P} (hu : u ∈ trivialPairs K P) :
    squareAction K P x u ∈ trivialPairs K P := by
  refine (Submodule.span_le (p := (trivialPairs K P).comap (squareAction K P x))).2 ?_ hu
  rintro z (⟨y, rfl⟩ | ⟨y, rfl⟩) <;>
    simp only [SetLike.mem_coe, Submodule.mem_comap, squareAction, LinearMap.add_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, (trivialLoop_operations.2 x).2,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero]
  · exact Submodule.subset_span (Or.inl ⟨_, rfl⟩)
  · exact Submodule.subset_span (Or.inr ⟨_, rfl⟩)

/-- A lift of a value of Turaev's cobracket differs from the framed one by trivial pairs. -/
theorem sub_framed_mem_trivialPairs {x : LoopModule K P}
    {u : LoopModule K P ⊗[K] LoopModule K P}
    (hu : (trivialPairs K P).mkQ u = turaevCobracket K P x) :
    u - framedTuraevCobracket K P x ∈ trivialPairs K P := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  rw [(operations_classMap K hγ).2.2.2] at hu
  exact (Submodule.Quotient.eq _).1 hu

/-- **The cocycle identity** of Turaev's cobracket, computed on any lifts of its values. -/
theorem turaevCobracket_goldmanBracket (x y : LoopModule K P)
    {u v : LoopModule K P ⊗[K] LoopModule K P}
    (hu : (trivialPairs K P).mkQ u = turaevCobracket K P x)
    (hv : (trivialPairs K P).mkQ v = turaevCobracket K P y) :
    turaevCobracket K P (goldmanBracket K P x y) =
      (trivialPairs K P).mkQ (squareAction K P x v - squareAction K P y u) := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  rw [(operations_classMap K hγ).2.2.2, LinearMap.comp_apply,
    framedTuraevCobracket_goldmanBracket]
  refine ((Submodule.Quotient.eq _).2 ?_).symm
  have e := sub_mem (squareAction_mem_trivialPairs x (sub_framed_mem_trivialPairs hv))
    (squareAction_mem_trivialPairs y (sub_framed_mem_trivialPairs hu))
  rw [map_sub, map_sub] at e
  convert e using 1
  abel

/-- **Involutivity** of Turaev's cobracket, on any lift of its value. -/
theorem goldmanBracket_turaevCobracket (x : LoopModule K P)
    {u : LoopModule K P ⊗[K] LoopModule K P}
    (hu : (trivialPairs K P).mkQ u = turaevCobracket K P x) :
    TensorProduct.lift (goldmanBracket K P) u = 0 := by
  have hle : trivialPairs K P ≤ LinearMap.ker (TensorProduct.lift (goldmanBracket K P)) := by
    refine Submodule.span_le.2 ?_
    rintro z (⟨y, rfl⟩ | ⟨y, rfl⟩) <;>
      simp only [SetLike.mem_coe, LinearMap.mem_ker, TensorProduct.lift.tmul,
        (trivialLoop_operations.2 y).1, (trivialLoop_operations.2 y).2]
  have e := hle (sub_framed_mem_trivialPairs hu)
  rwa [LinearMap.mem_ker, map_sub, goldmanBracket_framedTuraevCobracket, sub_zero] at e

/-- **Co-Jacobi identity** of Turaev's cobracket, computed on any lift of it, in the cube of
`K|π|/K1`. -/
theorem turaevCobracket_coJacobi {D : LoopModule K P →ₗ[K] LoopModule K P ⊗[K] LoopModule K P}
    (hD : (trivialPairs K P).mkQ ∘ₗ D = turaevCobracket K P) (x : LoopModule K P) :
    TensorProduct.map (TensorProduct.map (loopProjection K P) (loopProjection K P))
        (loopProjection K P)
      (cyclicSum K P
        (TensorProduct.map D LinearMap.id (D x))) = 0 := by
  set ϖ := loopProjection K P
  set π₃ := TensorProduct.map (TensorProduct.map ϖ ϖ) ϖ
  have hmem : ∀ y, D y - framedTuraevCobracket K P y ∈ trivialPairs K P := fun y =>
    sub_framed_mem_trivialPairs (LinearMap.congr_fun hD y)
  have hinner : ∀ w, π₃ (TensorProduct.map D LinearMap.id w) =
      π₃ (TensorProduct.map (framedTuraevCobracket K P) LinearMap.id w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      have e := trivialPairs_le_ker (hmem a)
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at e
      simp only [π₃, ϖ, TensorProduct.map_tmul, e]
  have houter : trivialPairs K P ≤ LinearMap.ker
      (π₃ ∘ₗ TensorProduct.map (framedTuraevCobracket K P) LinearMap.id) := by
    refine Submodule.span_le.2 ?_
    rintro z (⟨y, rfl⟩ | ⟨y, rfl⟩) <;>
      simp [π₃, ϖ, trivialLoop_operations.1, loopProjection_trivialLoop]
  have hfirst : π₃ (TensorProduct.map D LinearMap.id (D x)) =
      π₃ (TensorProduct.map (framedTuraevCobracket K P) LinearMap.id
        (framedTuraevCobracket K P x)) := by
    have e := houter (hmem x)
    rw [LinearMap.mem_ker, LinearMap.comp_apply, map_sub, map_sub, sub_eq_zero] at e
    rw [hinner, e]
  let σ := (TensorProduct.assoc K (LoopModule K P ⧸ Submodule.span K {trivialLoop K P})
      (LoopModule K P ⧸ Submodule.span K {trivialLoop K P})
      (LoopModule K P ⧸ Submodule.span K {trivialLoop K P})).symm.toLinearMap ∘ₗ
    (TensorProduct.comm K _ _).toLinearMap
  have hσ : π₃ ∘ₗ cyclePerm K P = σ ∘ₗ π₃ := by
    refine TensorProduct.ext_threefold fun a b d => ?_
    simp [π₃, σ, cyclePerm, ϖ]
  have hπ : ∀ w, π₃ (cyclePerm K P w) = σ (π₃ w) := fun w => LinearMap.congr_fun hσ w
  have e := congrArg π₃ (framedTuraevCobracket_coJacobi (K := K) (P := P) x)
  simp only [cyclicSum, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, map_add,
    map_zero, hπ, hfirst] at e ⊢
  exact e

/-! ### The self-intersection map -/

/-- **The formula of the framed cobracket**: a double bracket `κ` with the values of a standard
system determines one map `μ` by the product rule and `μ(γᵢ) = 0`, and
`δ⁺|x| = -alt (1 ⊗ |·|) μ(x) + |x| ∧ 1`. -/
theorem exists_selfIntersection_formula (hγ : P.IsStandardSystem γ) :
    ∃ (κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K))
      (μ : P.Pi → (Goldman.FreeLoopClass P.carrier × P.Pi →₀ K)),
      (∀ x y z, κ (x * y) z = Finsupp.mapDomain (fun q => (q.1 * y, q.2)) (κ x z) +
        Finsupp.mapDomain (fun q => (q.1, x * q.2)) (κ y z)) ∧
      (∀ x y z, κ x (y * z) = Finsupp.mapDomain (fun q => (q.1, q.2 * z)) (κ x y) +
        Finsupp.mapDomain (fun q => (y * q.1, q.2)) (κ x z)) ∧
      (∀ i j, κ (γ i) (γ j) =
        if i = j then Finsupp.single (1, γ i * γ i) 1 - Finsupp.single (γ i, γ i) 1
        else if j < i then Finsupp.single (1, γ i * γ j) 1 + Finsupp.single (γ j * γ i, 1) 1 -
          Finsupp.single (γ i, γ j) 1 - Finsupp.single (γ j, γ i) 1
        else 0) ∧
      (∀ x y, μ (x * y) = Finsupp.mapDomain (fun q => (q.1, q.2 * y)) (μ x) +
        Finsupp.mapDomain (fun q => (q.1, x * q.2)) (μ y) +
          Finsupp.mapDomain (fun q => (P.classOf q.1, q.2)) (κ x y)) ∧
      (∀ i, μ (γ i) = 0) ∧
      (∀ μ', (∀ x y, μ' (x * y) = Finsupp.mapDomain (fun q => (q.1, q.2 * y)) (μ' x) +
          Finsupp.mapDomain (fun q => (q.1, x * q.2)) (μ' y) +
            Finsupp.mapDomain (fun q => (P.classOf q.1, q.2)) (κ x y)) →
        (∀ i, μ' (γ i) = 0) → μ' = μ) ∧
      ∀ x, framedTuraevCobracket K P (loopGen K P (P.classOf x)) =
        -(classPairs K id (Finsupp.mapDomain (fun q => (q.1, P.classOf q.2)) (μ x)) -
          TensorProduct.comm K _ _
            (classPairs K id (Finsupp.mapDomain (fun q => (q.1, P.classOf q.2)) (μ x)))) +
          (loopGen K P (P.classOf x) ⊗ₜ[K] trivialLoop K P -
            trivialLoop K P ⊗ₜ[K] loopGen K P (P.classOf x)) := by
  set e := MulEquiv.ofBijective (FreeGroup.lift γ) hγ.1
  set c := classMap (P := P) (FreeGroup.lift γ) with hcdef
  have heof : ∀ i, e.symm (γ i) = of i := fun i => by
    rw [MulEquiv.symm_apply_eq]
    exact FreeGroup.lift_apply_of.symm
  have hce : ∀ a, c (ConjClasses.mk a) = P.classOf (e a) := fun _ => rfl
  refine ⟨fun x y => Finsupp.mapDomain (Prod.map e e)
      (Gap.intersectionBracket K (e.symm x) (e.symm y)),
    fun x => Finsupp.mapDomain (Prod.map c e) (Gap.selfIntersection K (e.symm x)),
    fun x y z => ?_, fun x y z => ?_, fun i j => ?_, fun x y => ?_, fun i => ?_,
    fun μ' hmul hof => ?_, fun x => ?_⟩
  · simp only [map_mul, Gap.intersectionBracket_mul_left, Finsupp.mapDomain_add, push,
      Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    unfold Gap.inL Gap.inR
    simp only [Function.comp_def, Prod.map_apply, Prod.map_fst, Prod.map_snd, map_mul,
      MulEquiv.apply_symm_apply]
  · simp only [map_mul, Gap.intersectionBracket_mul_right, Finsupp.mapDomain_add, push,
      Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    unfold Gap.outL Gap.outR
    simp only [Function.comp_def, Prod.map_apply, Prod.map_fst, Prod.map_snd, map_mul,
      MulEquiv.apply_symm_apply]
  · have h : ∀ k, e (of k) = γ k := fun k => FreeGroup.lift_apply_of
    simp only [heof, Gap.intersectionBracket_of]
    split_ifs <;> simp [Finsupp.mapDomain_add, Finsupp.mapDomain_sub, Prod.map, h]
  · simp only [map_mul, Gap.selfIntersection_mul, Gap.joinTerm_eq, Finsupp.mapDomain_add, push,
      Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    unfold Gap.loopL Gap.loopR
    simp only [Function.comp_def, Prod.map_apply, Prod.map_fst, Prod.map_snd, map_mul,
      MulEquiv.apply_symm_apply, hce]
  · simp only [heof, Gap.selfIntersection_of, Finsupp.mapDomain_zero]
  · funext x
    obtain ⟨g, rfl⟩ := e.surjective x
    simp only [MulEquiv.symm_apply_apply]
    refine sub_eq_zero.1 ?_
    refine Gap.eq_zero_of_mul_rule
      (α := Goldman.FreeLoopClass P.carrier × P.Pi →₀ K)
      (fun g => μ' (e g) - Finsupp.mapDomain (Prod.map c e) (Gap.selfIntersection K g))
      (fun a => Finsupp.mapDomain.addMonoidHom fun q => (q.1, e a * q.2))
      (fun b => Finsupp.mapDomain.addMonoidHom fun q => (q.1, q.2 * e b))
      (fun a b => ?_) (fun m => ?_) (fun a => ?_) (fun i => ?_) g
    · simp only [map_mul, hmul, Gap.selfIntersection_mul, Gap.joinTerm_eq, Finsupp.mapDomain_add,
        push, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp, MulEquiv.symm_apply_apply,
        map_sub, Finsupp.mapDomain.addMonoidHom_apply]
      unfold Gap.loopL Gap.loopR
      simp only [Function.comp_def, Prod.map_apply, Prod.map_fst, Prod.map_snd, map_mul, hce]
      abel
    · show Finsupp.mapDomain (fun q => (q.1, q.2 * e 1)) m = m
      simp only [map_one, mul_one]
      exact Finsupp.mapDomain_id
    · exact Finsupp.mapDomain_injective fun p q h => by simpa [Prod.ext_iff] using h
    · simp only [show e (of i) = γ i from FreeGroup.lift_apply_of, hof,
        Gap.selfIntersection_of, Finsupp.mapDomain_zero, sub_self]
  · obtain ⟨g, rfl⟩ := e.surjective x
    have hpairs : ∀ f : ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →
        ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)), ∀ u,
        classPairs K c (push K f u) =
          classPairs K id (Finsupp.mapDomain (fun m => (c (f m).1, c (f m).2)) u) :=
      fun f u => by
        rw [push, Finsupp.lmapDomain_apply, ← Function.id_comp c, ← classPairs_mapDomain,
          ← Finsupp.mapDomain_comp]
        rfl
    have hswap : ∀ v, TensorProduct.comm K _ _ (classPairs K id v) =
        classPairs (P := P) K id (Finsupp.mapDomain Prod.swap v) := fun v => by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, Finsupp.mapDomain_add, ha, hb]
      | single z r => simp [classPairs]
    have h1 : c (ConjClasses.mk 1) = P.classOf 1 := by rw [hce, map_one]
    rw [loopGen, ← hce, (operations_classMap K hγ).2.1, Gap.classCobracket_eq_selfIntersection]
    simp only [← hcdef, map_add, map_sub, map_neg, hpairs, hswap, ← Finsupp.mapDomain_comp,
      MulEquiv.symm_apply_apply]
    simp only [classPairs, Finsupp.linearCombination_single, one_smul, h1, hce, trivialLoop,
      loopGen, Function.comp_def, Prod.map_fst, Prod.map_snd, Prod.swap, id]

end Surface

end GoldmanTuraev

end
