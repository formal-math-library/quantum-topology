/-
Families of quantum observables satisfy descent for Weiss covers.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FurtherNotions.CompletedDescent.FamilyCech
import Canon.Lemmas.FurtherNotions.CompletedDescent.FamilyLift
import Canon.Lemmas.FurtherNotions.CompletedDescent.QuantumDescent

/-!
# Descent for families of quantum observables

Fix a space `K` of bounded functions of a parameter whose families bounded linear maps keep.  The
families of quantum observables with values in `K` are series of families.  They are an extension of
such families of classical observables by `ħ` times themselves, because classical observables have
lifts that depend linearly on them.  So they satisfy descent as quantum observables do.

## Main results

* `SeriesDescent.IsSummableComplex.families`: complexes of series of families.
* `FurtherNotions.PrefactorizationAlgebra.satisfiesSeriesDescent_familyObservables`: descent for
  families of quantum observables.
-/

open scoped Manifold ContDiff
open MeasureTheory Set TopologicalSpace BVTheory BVTheory.QuantisationOf
  FurtherTheory.QuantumObservables

noncomputable section

universe u v w

/-- The families with values in complexes with sums form complexes with sums, if they are closed
under what makes complexes and sums. -/
theorem SeriesDescent.IsSummableComplex.families {X : Type w} [TopologicalSpace X] {α β : Type*}
    {P : α → Type*} [∀ a, AddCommGroup (P a)] {S : Opens X → ℤ → Set (∀ a, P a)}
    {d : (∀ a, P a) → ∀ a, P a} {dep : α → Finset α} (hS : IsSummableComplex S d dep)
    {S' : Opens X → ℤ → Set (∀ a, β → P a)}
    (hS' : ∀ {U q x}, x ∈ S' U q → ∀ t, (fun a => x a t) ∈ S U q) (hzero : ∀ U q, 0 ∈ S' U q)
    (hsub : ∀ U q, ∀ x ∈ S' U q, ∀ y ∈ S' U q, x - y ∈ S' U q)
    (hd : ∀ U q, ∀ x ∈ S' U q, (fun a t => d (fun b => x b t) a) ∈ S' U (q + 1))
    (hmono : ∀ {U V}, U ≤ V → ∀ q, S' U q ⊆ S' V q)
    (hsum : ∀ U q (J : Type w) (x : J → ∀ a, β → P a), (∀ j, x j ∈ S' U q) →
      (∀ a, {j | x j a ≠ 0}.Finite) → (fun a => ∑ᶠ j, x j a) ∈ S' U q) :
    IsSummableComplex S' (fun x a t => d (fun b => x b t) a) dep where
  complex U :=
    { zero_mem := hzero U
      sub_mem := hsub U
      d_mem := hd U
      d_sub := fun q x hx y hy => funext fun a => funext fun t =>
        congrFun ((hS.complex U).d_sub q _ (hS' hx t) _ (hS' hy t)) a
      d_d := fun q x hx => funext fun a => funext fun t =>
        congrFun ((hS.complex U).d_d q _ (hS' hx t)) a }
  mono := hmono
  d_dep U q x hx a h := funext fun t => hS.d_dep U q _ (hS' hx t) a fun b hb => congrFun (h b hb) t
  sum_mem := hsum
  d_sum U q J x hx hfin a := by
    have hfin' (t : β) (a : α) : {j | x j a t ≠ 0}.Finite :=
      (hfin a).subset fun j hj h => hj (congrFun h t)
    have hdfin : {j | (fun t => d (fun b => x j b t) a) ≠ 0}.Finite := by
      refine ((dep a).finite_toSet.biUnion fun b _ => hfin b).subset fun j hj => ?_
      by_contra h
      simp only [mem_iUnion, not_exists, mem_ofPred_eq, not_not] at h
      exact hj (funext fun t => hS.d_dep U q _ (hS' (hx j) t) a fun b hb => congrFun (h b hb) t)
    funext t
    rw [finsum_families hdfin, ← hS.d_sum U q J _ (fun j => hS' (hx j) t) (hfin' t) a]
    exact congrArg (fun y => d y a) (funext fun b => finsum_families (hfin b) t)

namespace FurtherNotions.PrefactorizationAlgebra

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)
  {β : Type v} (K : Submodule ℝ (β → ℝ))

/-- The series of one member of a family. -/
def seriesMember (x : ∀ a : ℕ × ℕ, β → Parametrix G → Functional T.bundle a.2) (t : β) :
    QuantumSeries G :=
  fun a => x a t

/-- The families of quantum observables of degree `p` on `U` with values in `K`, as series of
families. -/
def familyObservables (U : Opens M) (p : ℤ) :
    Set (∀ a : ℕ × ℕ, β → Parametrix G → Functional T.bundle a.2) :=
  {x | (∀ t, I.IsObservable U p (seriesMember x t).family) ∧
    ∀ q : ObservableProbe G (U : Set M), (fun t => q.eval (seriesMember x t)) ∈ K}

variable (β) in
/-- The multiplication of series of families by `ħ`. -/
def familyShift : (∀ a : ℕ × ℕ, β → Parametrix G → Functional T.bundle a.2) →+
    ∀ a : ℕ × ℕ, β → Parametrix G → Functional T.bundle a.2 where
  toFun x
    | (0, _) => 0
    | (i + 1, k) => x (i, k)
  map_zero' := by
    funext a
    rcases a with ⟨_ | i, k⟩ <;> rfl
  map_add' x y := by
    funext a
    rcases a with ⟨_ | i, k⟩
    · exact (add_zero 0).symm
    · rfl

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [BorelSpace M] in
/-- The multiplication of families by `ħ` is that of each member. -/
theorem seriesMember_familyShift (x : ∀ a : ℕ × ℕ, β → Parametrix G → Functional T.bundle a.2)
    (t : β) :
    seriesMember (familyShift β x) t = (PowerSeries.X : PowerSeries ℝ) • seriesMember x t := by
  rw [← pow_one (PowerSeries.X : PowerSeries ℝ)]
  funext a
  rcases a with ⟨_ | i, k⟩
  · exact (QuantumSeries.X_pow_smul_of_lt _ one_pos).symm
  · rw [add_comm i 1]
    refine Eq.trans ?_ (QuantumSeries.X_pow_smul_add 1 i k _).symm
    rw [add_comm 1 i]
    rfl

variable {I K}

/-- The zero family consists of observables. -/
theorem zero_mem_familyObservables {U : Opens M} {p : ℤ} :
    (0 : ∀ a : ℕ × ℕ, β → Parametrix G → Functional T.bundle a.2) ∈ familyObservables I K U p := by
  refine ⟨fun t => I.isObservable_zero isContractionKernel_of_difference U.isOpen, fun q => ?_⟩
  convert K.zero_mem
  exact finsum_eq_zero_of_forall_eq_zero fun _ => rfl

/-- The multiples by `ħ` of a family of observables form one. -/
theorem familyShift_mem {U : Opens M} {p : ℤ}
    {x : ∀ a : ℕ × ℕ, β → Parametrix G → Functional T.bundle a.2}
    (hx : x ∈ familyObservables I K U p) : familyShift β x ∈ familyObservables I K U p := by
  refine ⟨fun t => ?_, fun ⟨⟨i, k⟩, Φ, w, hw, h⟩ => ?_⟩
  · rw [seriesMember_familyShift x t]
    exact I.isObservable_powerSeries_smul isContractionKernel_of_difference _ (hx.1 t)
  · rcases i with _ | i
    · convert K.zero_mem
      exact finsum_eq_zero_of_forall_eq_zero fun _ => rfl
    · exact hx.2 ⟨(i, k), Φ, w, hw, h⟩

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [BorelSpace M] in
/-- Real multiples are multiples by constant series. -/
theorem real_smul_eq (r : ℝ) (O : QuantumSeries G) : r • O = PowerSeries.C r • O :=
  funext fun a => funext fun Φ => funext fun s => by
    rw [QuantumSeries.smul_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    rfl

/-- Sums of observables, on probes. -/
theorem eval_sum {U : Opens M} {p : ℤ} (q : ObservableProbe G (U : Set M)) {J : Type*}
    (s : Finset J) {x : J → QuantumSeries G} (hx : ∀ j, I.IsObservable U p (x j).family) :
    q.eval (∑ j ∈ s, x j) = ∑ j ∈ s, q.eval (x j) := by
  classical
  have hconv := I.isConvenientOn_eval (p := p) exists_isPropagatorDifference (exists_within G)
    U.isOpen
  have hmem (s : Finset J) : I.IsObservable U p (∑ j ∈ s, x j).family := by
    induction s using Finset.induction_on with
    | empty => exact hconv.zero_mem
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact hconv.add_mem _ (hx j) _ ih
  induction s using Finset.induction_on with
  | empty => exact (q.eval_eq_sum (O := 0) (N := 0) fun _ _ => rfl).trans (Finset.sum_range_zero _)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
    exact hconv.map_add q _ (hx j) _ (hmem s)

variable (K) in
/-- The families of classical observables of degree `p` on `U` with values in `K`, as series of
families. -/
def familyClassicalObservables (T : ClassicalTheory n M) (U : Opens M) (p : ℤ) :
    Set (∀ k, β → Functional T.bundle k) :=
  {O | (∀ t, IsClassicalObservable (U : Set M) p fun k => O k t) ∧
    ∀ a : SectionOver T.bundle (U : Set M),
      (fun t => observableValue (U : Set M) a fun k => O k t) ∈ K}

variable (I) in
/-- The classical limits of a family. -/
def familyLimit (x : ∀ a : ℕ × ℕ, β → Parametrix G → Functional T.bundle a.2) :
    ∀ k, β → Functional T.bundle k :=
  fun k t => I.limitOf (seriesMember x t) k

/-- A family of observables whose classical limits are zero consists of the multiples by `ħ` of a
family of observables. -/
theorem familyLimit_eq_zero_iff {U : Opens M} {p : ℤ}
    {x : ∀ a : ℕ × ℕ, β → Parametrix G → Functional T.bundle a.2}
    (hx : x ∈ familyObservables I K U p) :
    familyLimit I x = 0 ↔ ∃ y ∈ familyObservables I K U p, x = familyShift β y := by
  refine ⟨fun h => ?_, fun ⟨y, _, hy⟩ => funext fun k => funext fun t =>
    I.limitOf_apply_eq_zero (exists_limit I) (hx.1 t) (congrFun (congrFun hy (0, k)) t)⟩
  choose y hy hxy using fun t => I.exists_eq_X_smul_of_limitOf_eq_zero (exists_within G) (hx.1 t)
    (funext fun k => congrFun (congrFun h k) t)
  have hxy' : x = familyShift β fun a t => y t a := funext fun a => funext fun t =>
    (congrFun (hxy t) a).trans (congrFun (seriesMember_familyShift (fun a t => y t a) t) a).symm
  refine ⟨fun a t => y t a, ⟨hy, fun ⟨⟨i, k⟩, Φ, w, hw, hl⟩ => ?_⟩, hxy'⟩
  have h := hx.2 ⟨(i + 1, k), Φ, w, hw, hl⟩
  rwa [hxy'] at h

variable (hK : FamilyClass.IsStable.{u} K)
include hK

/-- The classical limits of a family of observables form one. -/
theorem familyLimit_mem {U : Opens M} {p : ℤ}
    {x : ∀ a : ℕ × ℕ, β → Parametrix G → Functional T.bundle a.2}
    (hx : x ∈ familyObservables I K U p) :
    familyLimit I x ∈ familyClassicalObservables K T U p := by
  have hconv := I.isConvenientOn_eval (p := p) exists_isPropagatorDifference (exists_within G)
    U.isOpen
  have hcl := isConvenientOn_observableValue (E := T.bundle) U.isOpen p
  refine ⟨fun t => (I.limitOf_spec (exists_limit I) (hx.1 t)).1,
    hK.map hconv (fun a r O hO O' hO' => ?_) (I.isScalarlyBoundedMap_limitOf (exists_within G) U p)
      hx.1 hx.2⟩
  have hl (O : QuantumSeries G) (hO : I.IsObservable U p O.family) :=
    (I.limitOf_spec (exists_limit I) hO).1
  have hsmul : I.limitOf (r • O) = r • I.limitOf O := by
    rw [real_smul_eq, I.limitOf_smul (exists_limit I) _ hO, PowerSeries.constantCoeff_C]
  rw [I.limitOf_add (exists_limit I) (hconv.smul_mem r O hO) hO', hsmul,
    hcl.map_add a _ (hcl.smul_mem r _ (hl O hO)) _ (hl O' hO'), hcl.map_smul a r _ (hl O hO)]

/-- Families of classical observables have lifts, finite index by index. -/
theorem exists_familyLimit_eq {U : Opens M} {p : ℤ} {o : ∀ k, β → Functional T.bundle k}
    (ho : o ∈ familyClassicalObservables K T U p) :
    ∃ x ∈ familyObservables I K U p, familyLimit I x = o ∧
      ∀ a : ℕ × ℕ, (∀ k ∈ Finset.range (2 * a.1 + a.2 + 1), o k = 0) → x a = 0 := by
  obtain ⟨O, hO, hOK⟩ := I.exists_family_lift hK (exists_within G) U p ho.1 ho.2
  exact ⟨fun a t => O t a, ⟨fun t => (hO t).1, hOK⟩,
    funext fun k => funext fun t => congrFun (hO t).2.1 k, fun a ha => funext fun t =>
      (hO t).2.2 a fun k hk => congrFun (ha k (Finset.mem_range_succ_iff.2 hk)) t⟩

variable {F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
  {d : QuantumSeries G → QuantumSeries G}
  (hF : F.IsAlgebraOfElements e (fun (U : Opens M) p => {O | I.IsObservable U p O.family})
    (QuantumSeries.one G) mul d)
  (hd : ∀ (U : Opens M) (p : ℤ) (O : QuantumSeries G), I.IsObservable U p O.family →
    I.IsObservableDifferential O.family (d O).family)
  (hS : T.IsClassicalInteraction S₀)
include hF hd hS

/-- The families of quantum observables form complexes with sums. -/
theorem isSummableComplex_familyObservables :
    SeriesDescent.IsSummableComplex
      (P := fun a : ℕ × ℕ => β → Parametrix G → Functional T.bundle a.2) (familyObservables I K)
      (fun x a t => d (fun b => x b t) a)
      fun a => Finset.range (2 * a.1 + a.2 + 1) ×ˢ Finset.range (2 * a.1 + a.2 + 1) := by
  have hconv (U : Opens M) (p : ℤ) := I.isConvenientOn_eval (p := p) exists_isPropagatorDifference
    (exists_within G) U.isOpen
  refine (isSummableComplex_quantumObservables hF hd hS).families (fun hx => hx.1)
    (fun _ _ => zero_mem_familyObservables) (fun U p x hx y hy => ?_) (fun U p x hx => ?_)
    (fun {U V} h p x hx => ?_) fun U p J x hx hfin => ?_
  · have hy' (t : β) := (hconv U p).smul_mem (-1) _ (hy.1 t)
    have hxy (t : β) : seriesMember (x - y) t = seriesMember x t + (-1 : ℝ) • seriesMember y t := by
      rw [neg_one_smul, ← sub_eq_add_neg]
      rfl
    refine ⟨fun t => ?_, fun q => ?_⟩
    · rw [hxy t]
      exact (hconv U p).add_mem _ (hx.1 t) _ (hy' t)
    · convert K.sub_mem (hx.2 q) (hy.2 q) using 1
      refine funext fun t => ?_
      rw [hxy t, (hconv U p).map_add q _ (hx.1 t) _ (hy' t), (hconv U p).map_smul q _ _ (hy.1 t),
        neg_one_mul, ← sub_eq_add_neg]
      rfl
  · refine ⟨fun t => hF.d_mem (hx.1 t), fun q => ?_⟩
    convert hK.map (hconv U p) (ψ := ObservableProbe.eval (G := G) (U := (U : Set M)))
      (fun q r O hO O' hO' => ?_) (I.isScalarlyBoundedMap_differentialOf
        exists_isPropagatorDifference (exists_within G) (exists_differential I) U p) hx.1 hx.2 q
      using 1
    · exact funext fun t => congrArg q.eval (differentialOf_eq_of_elements hF hd (hx.1 t)).symm
    · have hdO := (differential_spec I U p hO).1
      rw [(differential_laws I U p).1 _ ((hconv U p).smul_mem r O hO) _ hO', real_smul_eq,
        (differential_laws I U p).2.1 _ O hO, ← real_smul_eq,
        (hconv U (p + 1)).map_add q _ ((hconv U (p + 1)).smul_mem r _ hdO) _
          (differential_spec I U p hO').1, (hconv U (p + 1)).map_smul q r _ hdO]
  · exact ⟨fun t => (hx.1 t).mono V.isOpen (SetLike.coe_subset_coe.2 h), fun q =>
      hx.2 (q.restrictOpen (SetLike.coe_subset_coe.2 h))⟩
  · have hfin' (t : β) (a : ℕ × ℕ) : {j | x j a t ≠ 0}.Finite :=
      (hfin a).subset fun j hj h => hj (congrFun h t)
    have hmember (t : β) : seriesMember (fun a => ∑ᶠ j, x j a) t =
        fun a => ∑ᶠ j, seriesMember (x j) t a :=
      funext fun a => SeriesDescent.finsum_families (hfin a) t
    refine ⟨fun t => ?_, fun q => ?_⟩
    · rw [hmember t]
      exact I.isObservable_finsum isContractionKernel_of_difference U.isOpen
        (fun j => (hx j).1 t) (hfin' t)
    · convert K.sum_mem fun j (_ : j ∈ (hfin q.index).toFinset) => (hx j).2 q using 1
      refine funext fun t => ?_
      have he : seriesMember (fun a => ∑ᶠ j, x j a) t q.index =
          (∑ j ∈ (hfin q.index).toFinset, seriesMember (x j) t) q.index := by
        rw [hmember t]
        refine (finsum_eq_sum_of_support_subset _ fun j hj => ?_).trans
          (Finset.sum_apply q.index _ fun j => seriesMember (x j) t).symm
        exact (hfin q.index).mem_toFinset.2 fun h => hj (congrFun h t)
      rw [show q.eval (seriesMember (fun a => ∑ᶠ j, x j a) t) =
          q.eval (∑ j ∈ (hfin q.index).toFinset, seriesMember (x j) t) from
        finsum_congr fun j => congrFun (congrFun he _) _, eval_sum q _ fun j => (hx j).1 t,
        Finset.sum_apply]

/-- **Families of quantum observables satisfy descent**, and so do those without
coefficients of weight below `N`. -/
theorem satisfiesSeriesDescent_familyObservables (N : ℕ) :
    SatisfiesSeriesDescent (P := fun a : ℕ × ℕ => β → Parametrix G → Functional T.bundle a.2)
      (fun U p => {x ∈ familyObservables I K U p | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < N → x a = 0})
      fun x a t => d (fun b => x b t) a := by
  have hsc := isSummableComplex_familyObservables hK hF hd hS
  have hcl := hS.isCommDGAlgebraOn
  -- the classical differential is bounded
  have hbd (U : Opens M) (p : ℤ) : IsScalarlyBoundedMap (observableValue (U : Set M))
      (observableValue (U : Set M)) {O | IsClassicalObservable (U : Set M) p O}
        (T.differentialWith S₀) := by
    intro B hB hb
    obtain ⟨A, hA, hAb, rfl⟩ := exists_lifts I U p B hB hb
    have h := I.isScalarlyBoundedMap_limitOf (exists_within G) U (p + 1) _ (image_subset_iff.2
      fun O hO => (differential_spec I U p (hA hO)).1) (I.isScalarlyBoundedMap_differentialOf
        exists_isPropagatorDifference (exists_within G) (exists_differential I) U p A hA hAb)
    rw [image_image] at h ⊢
    rwa [image_congr fun O hO => differentialWith_limitOf hS (hA hO)]
  have hclassical (N : ℕ) : SatisfiesSeriesDescent (P := fun k => β → Functional T.bundle k)
      (fun U p => {O ∈ familyClassicalObservables K T U p | ∀ k < N, O k = 0})
      fun O k t => T.differentialWith S₀ (fun j => O j t) k :=
    satisfiesSeriesDescent_families (isLocallyFiniteComplex_observables
      (fun U => (hcl U).d_mem) (fun _ _ _ _ hO hO' _ =>
        hS.differentialWith_congr hO.isDistribution hO'.isDistribution)
      (fun _ _ O O' _ _ => T.differentialWith_add S₀ O O') fun U => (hcl U).d_d)
      (fun _ _ r O _ => T.differentialWith_smul S₀ r O) hbd hK N
  -- the differential keeps the weight and is linear over formal series
  have hweight (N : ℕ) (U : Opens M) (p : ℤ)
      (x : ∀ a : ℕ × ℕ, β → Parametrix G → Functional T.bundle a.2)
      (hx : x ∈ familyObservables I K U p) (h0 : ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < N → x a = 0)
      (a : ℕ × ℕ) (ha : 2 * a.1 + a.2 < N) : (fun t => d (seriesMember x t) a) = 0 :=
    funext fun t => observableDifferential_eq_zero (hF.d_mem (hx.1 t)) (hd U p _ (hx.1 t))
      (fun a ha => congrFun (h0 a ha) t) ha
  -- the maps of the extension
  have hπ (U : Opens M) (p : ℤ) (x : ∀ a : ℕ × ℕ, β → Parametrix G → Functional T.bundle a.2)
      (hx : x ∈ familyObservables I K U p) :
      familyLimit I x ∈ familyClassicalObservables K T U p ∧
        familyLimit I (fun a t => d (fun b => x b t) a) =
          (fun k t => T.differentialWith S₀ (fun j => familyLimit I x j t) k) ∧
        ∀ y ∈ familyObservables I K U p,
          familyLimit I (x + y) = familyLimit I x + familyLimit I y := by
    refine ⟨familyLimit_mem hK hx, funext fun k => funext fun t => ?_, fun y hy => funext fun k =>
      funext fun t => congrFun (I.limitOf_add (exists_limit I) (hx.1 t) (hy.1 t)) k⟩
    exact (congrArg (fun O => I.limitOf O k)
      (differentialOf_eq_of_elements hF hd (hx.1 t)).symm).trans
        (congrFun (differentialWith_limitOf hS (hx.1 t)).symm k)
  have hπ₀ (U : Opens M) (p : ℤ) (x : ∀ a : ℕ × ℕ, β → Parametrix G → Functional T.bundle a.2)
      (hx : x ∈ familyObservables I K U p) (k : ℕ)
      (h : ∀ a ∈ ({(0, k)} : Finset (ℕ × ℕ)), x a = 0) : familyLimit I x k = 0 :=
    funext fun t => I.limitOf_apply_eq_zero (exists_limit I) (hx.1 t)
      (congrFun (h _ (Finset.mem_singleton_self _)) t)
  have hshift (U : Opens M) (p : ℤ) (x : ∀ a : ℕ × ℕ, β → Parametrix G → Functional T.bundle a.2)
      (hx : x ∈ familyObservables I K U p) : familyShift β x ∈ familyObservables I K U p ∧
        (fun a t => d (fun b => familyShift β x b t) a) =
          familyShift β fun a t => d (fun b => x b t) a := by
    refine ⟨familyShift_mem hx, funext fun a => funext fun t => ?_⟩
    refine (congrFun ((congrArg d (seriesMember_familyShift x t)).trans (hF.d_smul _ (hx.1 t)))
      a).trans ?_
    exact (congrFun (seriesMember_familyShift (fun a t => d (fun b => x b t) a) t) a).symm
  have hdepShift (x : ∀ a : ℕ × ℕ, β → Parametrix G → Functional T.bundle a.2) (a : ℕ × ℕ)
      (h : ∀ b ∈ ({(a.1 - 1, a.2)} : Finset (ℕ × ℕ)), x b = 0) : familyShift β x a = 0 := by
    rcases a with ⟨_ | i, k⟩
    · rfl
    · exact h (i, k) (by simp)
  have hunshift (x : ∀ a : ℕ × ℕ, β → Parametrix G → Functional T.bundle a.2) (a : ℕ × ℕ)
      (h : ∀ b ∈ ({(a.1 + 1, a.2)} : Finset (ℕ × ℕ)), familyShift β x b = 0) : x a = 0 :=
    h (a.1 + 1, a.2) (Finset.mem_singleton_self _)
  have hlevel (x : ∀ a : ℕ × ℕ, β → Parametrix G → Functional T.bundle a.2) (a : ℕ × ℕ) (i : ℕ)
      (h : a.1 < i) : (familyShift β)^[i] x a = 0 := by
    induction i generalizing a with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      rcases a with ⟨_ | j, k⟩
      · rfl
      · exact ih (j, k) (Nat.lt_of_succ_lt_succ h)
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases N with _ | N
  · have h0 (U : Opens M) (p : ℤ) : {x ∈ familyObservables I K U p |
        ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < 0 → x a = 0} = familyObservables I K U p :=
      Set.ext fun x => and_iff_left fun a ha => absurd ha (Nat.not_lt_zero _)
    simp only [h0]
    exact satisfiesSeriesDescent_of_reduction (level := Prod.fst) hsc.complex hsc.mono hsc.d_dep
      hsc.sum_mem hsc.d_sum hπ hπ₀ hshift hunshift (fun U p x hx => familyLimit_eq_zero_iff hx)
      hdepShift hlevel (fun U p o ho => exists_familyLimit_eq hK ho) (by simpa using hclassical 0)
  · refine satisfiesSeriesDescent_of_extension
      (depLift := fun a => Finset.range (2 * a.1 + a.2 + 1)) (hsc.truncation (hweight (N + 1 - 2)))
      (hsc.truncation (hweight (N + 1))) (fun U p x hx => ?_) (fun U p x hx => hπ₀ U p x hx.1)
      (fun U p x hx => ?_) hdepShift hunshift (fun U p x hx => ?_) (fun U p o ho => ?_)
      (ih (N + 1 - 2) (by omega)) (hclassical (N + 1))
    · obtain ⟨h1, h2, h3⟩ := hπ U p x hx.1
      refine ⟨⟨h1, fun k hk => hπ₀ U p x hx.1 k fun a ha => hx.2 a ?_⟩, h2, fun y hy => h3 y hy.1⟩
      rw [Finset.mem_singleton.1 ha]
      simpa using hk
    · refine ⟨⟨familyShift_mem hx.1, fun a ha => ?_⟩, (hshift U p x hx.1).2⟩
      rcases a with ⟨_ | i, k⟩
      · rfl
      · exact hx.2 (i, k) (by simp only at ha ⊢; omega)
    · refine (familyLimit_eq_zero_iff hx.1).trans ⟨fun ⟨y, hy, h⟩ => ⟨y, ⟨hy, fun a ha => ?_⟩, h⟩,
        fun ⟨y, hy, h⟩ => ⟨y, hy.1, h⟩⟩
      exact (congrFun h (a.1 + 1, a.2)).symm.trans (hx.2 _ (by simp only; omega))
    · obtain ⟨x, hx, hxo, h⟩ := exists_familyLimit_eq (I := I) hK ho.1
      refine ⟨x, ⟨hx, fun a ha => h a fun k hk => ho.2 k ?_⟩, hxo, h⟩
      rw [Finset.mem_range] at hk
      omega

end FurtherNotions.PrefactorizationAlgebra
