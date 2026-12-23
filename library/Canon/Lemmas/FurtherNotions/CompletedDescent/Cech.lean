/-
Čech complexes of algebras of series with completed direct sums.
-/
import Canon.Lemmas.FurtherNotions.CompletedDescent.FilteredSum
import Canon.Lemmas.FurtherNotions.CompletedDescent.Transport

/-!
# Descent with completed sums for algebras of series

The values of a prefactorization algebra made of series have the filtration by the weights of the
coefficients.  When each step leaves out finitely many coefficients, the Čech complex with direct
sums completed for this filtration is the one with coefficientwise sums, so descent in the first
sense follows from descent in the second, step by step.

* `FurtherNotions.PrefactorizationAlgebra.isComplexIso_toSeries`: the two Čech complexes.
* `FurtherNotions.PrefactorizationAlgebra.satisfiesCompletedWeissDescent_of_elements`: descent.
-/

open TopologicalSpace

universe u v v' w

namespace FurtherNotions.PrefactorizationAlgebra

variable {R : Type*} [CommRing R] {X : Type w} [TopologicalSpace X] {α : Type u}
  {P : α → Type v'} [∀ a, AddCommGroup (P a)] [Module R (∀ a, P a)]
  {F : PrefactorizationAlgebra.{v} R X} {e : ∀ U p, (F.obj U).X p →ₗ[R] ∀ a, P a}
  {S₀ : Opens X → ℤ → Set (∀ a, P a)} {one : ∀ a, P a}
  {mul : (∀ a, P a) → (∀ a, P a) → ∀ a, P a} {d : (∀ a, P a) → ∀ a, P a} {wt : α → ℕ}

/-- The series of a family of elements on the intersections, in total degree `m`. -/
def toSeries (e : ∀ U p, (F.obj U).X p →ₗ[R] ∀ a, P a) {ι : Type w} (V : ι → Opens X) (m : ℤ) :
    CechFamily F V →+ WeissDescent.CechFamily (∀ a, P a) ι where
  toFun c p i := e _ (m + p) (c p i (m + p))
  map_zero' := funext fun p => funext fun _ => map_zero (e _ (m + p))
  map_add' _ _ := funext fun p => funext fun _ => map_add (e _ (m + p)) _ _

/-- The series of a family on given members. -/
theorem toSeries_apply {ι : Type w} {V : ι → Opens X} (m : ℤ) (c : CechFamily F V) (p : ℕ)
    (i : Fin (p + 1) → ι) : toSeries e V m c p i = e _ (m + p) (c p i (m + p)) := rfl

/-- The differential of an algebra of elements, for any two consecutive degrees. -/
theorem map_d_of_add_one_eq (hF : F.IsAlgebraOfElements e S₀ one mul d) {U : Opens X} {p q : ℤ}
    (h : p + 1 = q) (x : (F.obj U).X p) : e U q ((F.obj U).d p q x) = d (e U p x) := by
  subst h
  exact hF.map_d U p x

section Cochain

variable {ι : Type w} {V : ι → Opens X} {m : ℤ} {c : CechFamily F V}

/-- Finitely many members of a cochain of series have a given coefficient. -/
theorem finite_coefficients
    (hc : IsCompletedCechCochain F (fun k U p => {x | ∀ a, wt a < k → e U p x a = 0}) V m c)
    (a : α) : {σ : Σ p : ℕ, Fin (p + 1) → ι | toSeries e V m c σ.1 σ.2 a ≠ 0}.Finite :=
  (hc.2 (wt a + 1)).subset fun _ hσ h => hσ (h a (Nat.lt_succ_self _))

/-- The members of a cochain with a given vertex added are finitely many outside each step of the
filtration. -/
theorem finite_faces
    (hc : IsCompletedCechCochain F (fun k U p => {x | ∀ a, wt a < k → e U p x a = 0}) V m c)
    (hF : F.IsAlgebraOfElements e S₀ one mul d) (p : ℕ) (i : Fin (p + 1) → ι) (r : Fin (p + 2))
    (q : ℤ) (k : ℕ) :
    {j | ¬ ∀ a, wt a < k → e _ q ((F.extend (iInf_insertNth_le r j i)).f q
      (c (p + 1) (Fin.insertNth r j i) q)) a = 0}.Finite := by
  by_cases hq : q = m + (p + 1 : ℕ)
  · subst hq
    refine ((hc.2 k).preimage (f := fun j => (⟨p + 1, Fin.insertNth r j i⟩ :
      Σ p : ℕ, Fin (p + 1) → ι)) ?_).subset fun j hj => ?_
    · intro j _ j' _ h
      have h' := eq_of_heq (Sigma.mk.inj h).2
      have := congrFun h' r
      simpa using this
    · simp only [hF.map_extend] at hj
      exact hj
  · refine Set.finite_empty.subset fun j hj => hj fun a _ => ?_
    rw [hF.map_extend, hc.1 _ _ _ hq, map_zero]
    rfl

/-- The differential of the Čech complex, on series. -/
theorem toSeries_cechDifferential
    (hS : IsCompleteFiltration F fun k U p => {x | ∀ a, wt a < k → e U p x a = 0})
    (hF : F.IsAlgebraOfElements e S₀ one mul d)
    (hc : IsCompletedCechCochain F (fun k U p => {x | ∀ a, wt a < k → e U p x a = 0}) V m c) :
    toSeries e V (m + 1) (cechDifferential F
        (fun k U p => {x | ∀ a, wt a < k → e U p x a = 0}) V m c) =
      SeriesDescent.cechDifferential d m (toSeries e V m c) := by
  have hunits : ∀ (u : ℤˣ) {a : α} (f : ι → P a), ∑ᶠ j, u • f j = u • ∑ᶠ j, f j := fun u a f => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simp [finsum_neg_distrib]
  funext p i a
  have h0 : ∀ q, q = m + p → e _ q (c p i q) = toSeries e V m c p i := by
    rintro _ rfl
    rfl
  have h1 : ∀ q, q = m + (p + 1 : ℕ) → ∀ i', e _ q (c (p + 1) i' q) =
      toSeries e V m c (p + 1) i' := by
    rintro _ rfl i'
    rfl
  rw [toSeries_apply, cechDifferential, SeriesDescent.cechDifferential, map_add, Pi.add_apply,
    map_d_of_add_one_eq hF (sub_add_cancel _ _), h0 _ (by ring)]
  congr 1
  rw [Units.smul_def, map_zsmul, Pi.smul_apply, ← Units.smul_def, map_sum, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Units.smul_def, map_zsmul, Pi.smul_apply, ← Units.smul_def,
    filteredSum_apply hS (finite_faces hc hF p i r _), hunits]
  congr 1
  refine finsum_congr fun j => ?_
  rw [hF.map_extend, h1 _ (by push_cast; ring)]

/-- A family is a cochain of the completed complex when it is concentrated in its total degree and
its coefficients are summable. -/
theorem isCompletedCechCochain_iff (hfin : ∀ k, {a | wt a < k}.Finite) :
    IsCompletedCechCochain F (fun k U p => {x | ∀ a, wt a < k → e U p x a = 0}) V m c ↔
      (∀ (p : ℕ) i q, q ≠ m + p → c p i q = 0) ∧
        ∀ a, {σ : Σ p : ℕ, Fin (p + 1) → ι | toSeries e V m c σ.1 σ.2 a ≠ 0}.Finite := by
  refine ⟨fun hc => ⟨hc.1, finite_coefficients hc⟩, fun hc => ⟨hc.1, fun k => ?_⟩⟩
  refine ((hfin k).biUnion fun a _ => hc.2 a).subset fun σ hσ => ?_
  simp only [Set.mem_ofPred_eq, not_forall] at hσ
  obtain ⟨a, ha, hσ⟩ := hσ
  exact Set.mem_biUnion ha hσ

/-- The cochains of the completed complex of an algebra of series are those with coefficientwise
sums. -/
theorem bijOn_toSeries (hF : F.IsAlgebraOfElements e S₀ one mul d)
    (hfin : ∀ k, {a | wt a < k}.Finite) (m : ℤ) :
    Set.BijOn (toSeries e V m) {c | IsCompletedCechCochain F
        (fun k U p => {x | ∀ a, wt a < k → e U p x a = 0}) V m c}
      {c | SeriesDescent.IsCechCochain S₀ V m c} := by
  refine ⟨fun c hc => ⟨fun p i => ?_, finite_coefficients hc⟩, fun c hc c' hc' hcc => ?_,
    fun c₀ hc₀ => ?_⟩
  · rw [← hF.range_eq]
    exact Set.mem_range_self _
  · funext p i q
    by_cases hq : q = m + p
    · subst hq
      exact hF.injective _ _ (congrFun (congrFun hcc p) i)
    · rw [hc.1 p i q hq, hc'.1 p i q hq]
  · classical
    let c : CechFamily F V := fun p i q =>
      if q = m + p then Function.invFun (e _ q) (c₀ p i) else 0
    have hc : toSeries e V m c = c₀ := funext fun p => funext fun i => by
      rw [toSeries_apply]
      simp only [c, if_true]
      exact Function.invFun_eq (by
        have := hc₀.1 p i
        rwa [← hF.range_eq] at this)
    exact ⟨c, (isCompletedCechCochain_iff hfin).2 ⟨fun p i q hq => if_neg hq, hc ▸ hc₀.2⟩, hc⟩

/-- A cochain lies in a step of the filtration when its series do. -/
theorem toSeries_mem_iff (hF : F.IsAlgebraOfElements e S₀ one mul d)
    (hc : IsCompletedCechCochain F (fun k U p => {x | ∀ a, wt a < k → e U p x a = 0}) V m c)
    (k : ℕ) :
    SeriesDescent.IsCechCochain (fun U p => {x ∈ S₀ U p | ∀ a, wt a < k → x a = 0}) V m
        (toSeries e V m c) ↔
      ∀ p i q a, wt a < k → e _ q (c p i q) a = 0 := by
  refine ⟨fun hk p i q a ha => ?_, fun hk => ⟨fun p i => ⟨?_, hk p i _⟩, finite_coefficients hc⟩⟩
  · by_cases hq : q = m + p
    · subst hq
      exact (hk.1 p i).2 a ha
    · rw [hc.1 p i q hq, map_zero]
      rfl
  · rw [← hF.range_eq]
    exact Set.mem_range_self _

/-- A sum of zeros is zero. -/
theorem filteredSum_eq_zero {A : Type*} [AddCommGroup A] (N : ℕ → Set A) {ι : Type*} {f : ι → A}
    (hf : ∀ j, f j = 0) : filteredSum N f = 0 := by
  obtain rfl : f = fun _ => 0 := funext hf
  simp [filteredSum]

/-- The completed Čech complex of an algebra of series is the Čech complex with coefficientwise
sums. -/
theorem isComplexIso_toSeries
    (hS : IsCompleteFiltration F fun k U p => {x | ∀ a, wt a < k → e U p x a = 0})
    (hF : F.IsAlgebraOfElements e S₀ one mul d) (hfin : ∀ k, {a | wt a < k}.Finite)
    (h : IsComplexOn (fun m => {c | SeriesDescent.IsCechCochain S₀ V m c})
      (fun m => SeriesDescent.cechDifferential d m)) :
    IsComplexIso (fun m => {c | IsCompletedCechCochain F
        (fun k U p => {x | ∀ a, wt a < k → e U p x a = 0}) V m c})
      (cechDifferential F (fun k U p => {x | ∀ a, wt a < k → e U p x a = 0}) V)
      (fun m => {c | SeriesDescent.IsCechCochain S₀ V m c})
      (fun m => SeriesDescent.cechDifferential d m) (toSeries e V) where
  bijOn := bijOn_toSeries hF hfin
  zero_mem m := (isCompletedCechCochain_iff hfin).2 ⟨fun _ _ _ _ => rfl, fun a => by
    rw [map_zero]
    simp⟩
  sub_mem m a ha b hb := (isCompletedCechCochain_iff hfin).2
    ⟨fun p i q hq => by
      change a p i q - b p i q = 0
      rw [ha.1 p i q hq, hb.1 p i q hq, sub_zero], fun x => by
      refine ((finite_coefficients ha x).union (finite_coefficients hb x)).subset fun σ hσ => ?_
      rw [map_sub] at hσ
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
      exact hσ (by
        change toSeries e V m a σ.1 σ.2 x - toSeries e V m b σ.1 σ.2 x = 0
        rw [hcon.1, hcon.2, sub_zero])⟩
  d_mem m c hc := by
    refine (isCompletedCechCochain_iff hfin).2 ⟨fun p i q hq => ?_, ?_⟩
    · rw [cechDifferential, hc.1 p i (q - 1) (by omega), map_zero, zero_add]
      refine (congrArg _ (Finset.sum_eq_zero fun r _ => ?_)).trans (smul_zero _)
      rw [filteredSum_eq_zero, smul_zero]
      intro j
      rw [hc.1 _ _ _ (by push_cast; omega), map_zero]
    · rw [toSeries_cechDifferential hS hF hc]
      exact (h.d_mem m _ ⟨fun p i => by rw [← hF.range_eq]; exact Set.mem_range_self _,
        finite_coefficients hc⟩).2
  map_d m c hc := toSeries_cechDifferential hS hF hc

end Cochain

/-- The value in degree `m` of a family of elements of all degrees, as a series. -/
def degreeSeries (e : ∀ U p, (F.obj U).X p →ₗ[R] ∀ a, P a) (U : Opens X) (m : ℤ) :
    (∀ q, (F.obj U).X q) →+ ∀ a, P a :=
  (e U m).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ m)

/-- The complex of an open, as families of elements concentrated in one degree, is the complex of
its series. -/
theorem isComplexIso_degreeSeries (hF : F.IsAlgebraOfElements e S₀ one mul d) (U : Opens X) :
    IsComplexIso (fun m => {b : ∀ q, (F.obj U).X q | ∀ q, q ≠ m → b q = 0})
      (fun _ b q => (F.obj U).d (q - 1) q (b (q - 1))) (S₀ U) (fun _ => d)
      (degreeSeries e U) where
  bijOn m := by
    refine ⟨fun b hb => ?_, fun b hb b' hb' hbb => ?_, fun x hx => ?_⟩
    · rw [← hF.range_eq]
      exact Set.mem_range_self _
    · funext q
      by_cases hq : q = m
      · subst hq
        exact hF.injective _ _ hbb
      · rw [hb q hq, hb' q hq]
    · rw [← hF.range_eq] at hx
      obtain ⟨y, rfl⟩ := hx
      exact ⟨Pi.single (M := fun q => (F.obj U).X q) m y,
        fun q hq => Pi.single_eq_of_ne (M := fun q => (F.obj U).X q) hq y,
        congrArg (e U m) (Pi.single_eq_same (M := fun q => (F.obj U).X q) m y)⟩
  zero_mem m := fun _ _ => rfl
  sub_mem m a ha b hb := fun q hq => by
    change a q - b q = 0
    rw [ha q hq, hb q hq, sub_zero]
  d_mem m a ha := fun q hq => by
    change (F.obj U).d (q - 1) q (a (q - 1)) = 0
    rw [ha (q - 1) (by omega), map_zero]
  map_d m a ha := by
    change e U (m + 1) ((F.obj U).d (m + 1 - 1) (m + 1) (a (m + 1 - 1))) = d (e U m (a m))
    rw [map_d_of_add_one_eq hF (sub_add_cancel _ _)]
    congr 1
    have : ∀ q, q = m → e U q (a q) = e U m (a m) := by
      rintro _ rfl
      rfl
    exact this _ (add_sub_cancel_right _ _)

/-- An element of one degree lies in a step of the filtration when its series does. -/
theorem degreeSeries_mem_iff (hF : F.IsAlgebraOfElements e S₀ one mul d) {U : Opens X} {m : ℤ}
    {b : ∀ q, (F.obj U).X q} (hb : ∀ q, q ≠ m → b q = 0) (k : ℕ) :
    degreeSeries e U m b ∈ {x ∈ S₀ U m | ∀ a, wt a < k → x a = 0} ↔
      ∀ q a, wt a < k → e U q (b q) a = 0 := by
  refine ⟨fun hk q a ha => ?_, fun hk => ⟨?_, hk m⟩⟩
  · by_cases hq : q = m
    · subst hq
      exact hk.2 a ha
    · rw [hb q hq, map_zero]
      rfl
  · rw [← hF.range_eq]
    exact Set.mem_range_self _

/-- The sum over the single members of a cover, on series. -/
theorem degreeSeries_cechAugmentation
    (hS : IsCompleteFiltration F fun k U p => {x | ∀ a, wt a < k → e U p x a = 0})
    (hF : F.IsAlgebraOfElements e S₀ one mul d) {U : Opens X} {ι : Type w} {V : ι → Opens X}
    (hV : ∀ i, V i ≤ U) {m : ℤ} {c : CechFamily F V}
    (hc : IsCompletedCechCochain F (fun k U p => {x | ∀ a, wt a < k → e U p x a = 0}) V m c) :
    degreeSeries e U m
        (cechAugmentation F (fun k U p => {x | ∀ a, wt a < k → e U p x a = 0}) V hV c) =
      SeriesDescent.cechAugmentation (toSeries e V m c) := by
  have h0 : ∀ i, e _ m (c 0 i m) = toSeries e V m c 0 i := fun i => by
    have : ∀ q, q = m → e _ m (c 0 i m) = e _ q (c 0 i q) := by
      rintro _ rfl
      rfl
    exact this _ (by simp)
  funext a
  refine (filteredSum_apply hS (fun k => ?_) a).trans (finsum_congr fun j => ?_)
  · refine ((hc.2 k).preimage (f := fun j => (⟨0, fun _ => j⟩ :
      Σ p : ℕ, Fin (p + 1) → ι)) fun j _ j' _ h => ?_).subset fun j hj => ?_
    · exact congrFun (eq_of_heq (Sigma.mk.inj h).2) 0
    · simp only [hF.map_extend, h0] at hj
      exact hj
  · rw [hF.map_extend, h0]

/-- **Descent with completed direct sums, from series.**  An algebra of series satisfies descent
for the filtration by the weights of the coefficients when its elements of each weight and more
satisfy descent with coefficientwise sums, and finitely many coefficients have a given weight. -/
theorem satisfiesCompletedWeissDescent_of_elements
    (hS : IsCompleteFiltration F fun k U p => {x | ∀ a, wt a < k → e U p x a = 0})
    (hF : F.IsAlgebraOfElements e S₀ one mul d) (hfin : ∀ k, {a | wt a < k}.Finite)
    (h : ∀ k, SatisfiesSeriesDescent (fun U p => {x ∈ S₀ U p | ∀ a, wt a < k → x a = 0}) d) :
    SatisfiesCompletedWeissDescent F fun k U p => {x | ∀ a, wt a < k → e U p x a = 0} := by
  have h0 : SatisfiesSeriesDescent S₀ d := by simpa using h 0
  refine ⟨hS, fun U ι V hV k => (h k U ι V hV).of_isComplexIso
    ((isComplexIso_toSeries hS hF hfin (h0 U ι V hV).source).restrict (h k U ι V hV).source
      (fun m c hc => ⟨fun p i => (hc.1 p i).1, hc.2⟩) fun m c => and_congr_right fun hc =>
        (toSeries_mem_iff hF hc k).symm)
    ((isComplexIso_degreeSeries hF U).restrict (h k U ι V hV).target (fun m x hx => hx.1)
      fun m b => and_congr_right fun hb => (degreeSeries_mem_iff hF hb k).symm)
    fun m c hc => ?_⟩
  have hsum := degreeSeries_cechAugmentation hS hF hV.1 hc.1
  have hz : ∀ q, q ≠ m → cechAugmentation F
      (fun k U p => {x | ∀ a, wt a < k → e U p x a = 0}) V hV.1 c q = 0 := fun q hq =>
    filteredSum_eq_zero _ fun j => by rw [hc.1.1 0 _ q (by simpa using hq), map_zero]
  refine ⟨⟨hz, fun q a ha => ?_⟩, hsum⟩
  by_cases hq : q = m
  · subst hq
    refine (congrFun hsum a).trans (finsum_eq_zero_of_forall_eq_zero fun j => ?_)
    exact hc.2 0 _ _ a ha
  · rw [hz q hq, map_zero]
    rfl

end FurtherNotions.PrefactorizationAlgebra
