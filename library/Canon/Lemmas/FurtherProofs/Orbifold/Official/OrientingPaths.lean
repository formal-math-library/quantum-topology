/-
The sections on which orientation operators act as slow paths of smooth pairs over a bifold.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Sections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlidingTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowSpaces
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Solvable
import Canon.Lemmas.FurtherProofs.Orbifold.Official.DecayingPath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovedBorders

/-!
# Orienting sections as slow paths

The operators which orient critical connections over a closed bifold act on sections over the
cylinder which decay late and grow less than every exponential early.  These are the slow paths of
smooth pairs.  The borders which frame the operators use evaluations at a time and a point, which
are bounded in a high order.

## Main definitions

* `FurtherProofs.Orbifold.Official.orientingSubmodule`: the space of the sections.
* `FurtherProofs.Orbifold.Official.orientingPath`: the sections as paths.

## Main results

* `FurtherProofs.Orbifold.Official.isSlowSpace_orientingPath`: the slow paths.
* `FurtherProofs.Orbifold.Official.isPathOperator_timeDerivative_add`: operators on them.
* `FurtherProofs.Orbifold.Official.areLocalForms_pointEvaluations`: the evaluations.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module InstantonWeb GaugeAnalysis
open FarTopology.Excision (OrbifoldField PairPaths orientingSections pointEvaluations
  restrictToCharts timeDerivative)
open FarTopology.InstantonClosed.Cylinder (weightExponent)
open FurtherProofs.InstantonKnot (AreLocalForms IsPathOperator IsSlowSpace orderSize
  weightedPaths)
open FurtherProofs.InstantonKnot.Official (IsWeightedPair isWeightedPair_weightExponent_iff)

noncomputable section

namespace FurtherProofs.Orbifold

section Point

open UniformSpace FurtherProofs.Orbifold.OrbifoldSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X]
  [CompactSpace X] {n : ℕ} {T : MetricFrame I X n} {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {ι : Type*} [Fintype ι]
  {bas : Basis ι ℝ E} {D : End ℝ (SmoothSection F)} {a b} (h : F.readings.IsDirac bas D a b)

/-- **A linear form which depends on the value at one point** is bounded in a high order. -/
theorem exists_abs_le_embed (x : X) {l : SmoothSection F →ₗ[ℝ] ℝ} (hl : ∀ u, u x = 0 → l u = 0) :
    ∃ C, ∀ u, |l u| ≤ C * ‖h.solvableOperator.embed (1 + Fintype.card ι) u‖ := by
  obtain ⟨c, v, hv, rfl⟩ := T.exists_mem_window x
  obtain ⟨L, -, hL⟩ :=
    h.exists_contDiffOn_evaluation (k := 0) (m := 1 + Fintype.card ι) (by omega) c
  let e : SmoothSection F →ₗ[ℝ] V :=
    { toFun u := F.cover.turn (T.cover.index (lift (c : X))) v (u (proj v))
      map_add' u w := map_add (F.cover.turn (T.cover.index (lift (c : X))) v) (u (proj v)) _
      map_smul' r u := map_smul (F.cover.turn (T.cover.index (lift (c : X))) v) r (u (proj v)) }
  have h1 : l ∈ LinearMap.range e.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun u hu => hl u ((map_eq_zero_iff _
      (F.cover.turn (T.cover.index (lift (c : X))) v).injective).1 hu)
  obtain ⟨φ, rfl⟩ := h1
  refine ⟨‖φ.toContinuousLinearMap ∘L L (chart I (c : X) v)‖, fun u => ?_⟩
  have h2 : e u = L (chart I (c : X) v) (h.solvableOperator.embed (1 + Fintype.card ι) u) := by
    rw [hL _ ((T.image_window c).subset (mem_image_of_mem _ hv))]
    exact congrArg (F.cover.read (T.cover.index (lift (c : X))) (u ∘ proj))
      ((chart I (c : X)).left_inv (T.window_subset_source c hv)).symm
  rw [LinearMap.dualMap_apply, h2]
  exact (φ.toContinuousLinearMap ∘L L (chart I (c : X) v)).le_opNorm _

end Point

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {K : Set M} {A : BifoldAtlas 3 I M K}
  {P : BifoldBundle A}

section Evaluations

variable {q : PairPaths A → ℝ}

/-- Linear forms on endomorphisms are inner products. -/
private theorem exists_innerEnd_eq (φ : End3 →ₗ[ℝ] ℝ) : ∃ a, ∀ v, φ v = innerEnd v a := by
  let e : End3 →ₗ[ℝ] Module.Dual ℝ End3 := LinearMap.mk₂ ℝ (fun a v => innerEnd v a)
    (fun a b v => by simp only [innerEnd_comm v, innerEnd_add_left])
    (fun c a v => innerEnd_smul_right c v a) (fun a v w => innerEnd_add_left v w a)
    fun c a v => innerEnd_smul_left c v a
  have he : Function.Injective e := (injective_iff_map_eq_zero e).2 fun a ha =>
    innerEnd_self_eq_zero (DFunLike.congr_fun ha a)
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 he φ
  exact ⟨a, fun v => (DFunLike.congr_fun ha v).symm⟩

/-- **The evaluations** at a point are the linear forms in the value there. -/
theorem mem_pointEvaluations_iff : q ∈ pointEvaluations A ↔ ∃ (t : ℝ) (i : A.Index) (x : Coord 3)
    (φ : End3 × (Fin 3 → End3) →ₗ[ℝ] ℝ), x ∈ A.domain i ∧
      q = fun u => φ ((u t).1 i x, (u t).2 i x) := by
  constructor
  · rintro ⟨t, i, x, a, b, hx, rfl⟩
    refine ⟨t, i, x, ⟨⟨fun v => innerEnd v.1 a + ∑ μ, innerEnd (v.2 μ) (b μ), fun v w => ?_⟩,
      fun c v => ?_⟩, hx, rfl⟩
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, innerEnd_add_left,
        Finset.sum_add_distrib]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, innerEnd_smul_left, Finset.mul_sum,
        mul_add, RingHom.id_apply, smul_eq_mul]
  · rintro ⟨t, i, x, φ, hx, rfl⟩
    obtain ⟨a, ha⟩ := exists_innerEnd_eq (φ ∘ₗ .inl ℝ _ _)
    choose b hb using fun μ => exists_innerEnd_eq
      (φ ∘ₗ .inr ℝ _ _ ∘ₗ .single ℝ (fun _ : Fin 3 => End3) μ)
    refine ⟨t, i, x, a, b, hx, funext fun u => ?_⟩
    have h (v : End3) (w : Fin 3 → End3) :
        (v, w) = LinearMap.inl ℝ End3 (Fin 3 → End3) v +
          ∑ μ, LinearMap.inr ℝ End3 (Fin 3 → End3) (Pi.single μ (w μ)) := by
      rw [← map_sum, Finset.univ_sum_single]
      simp
    rw [h, map_add, map_sum]
    exact congrArg₂ (· + ·) (ha _) (Finset.sum_congr rfl fun μ _ => hb μ _)

theorem isLinearMap_pointEvaluations (hq : q ∈ pointEvaluations A) : IsLinearMap ℝ q := by
  obtain ⟨t, i, x, φ, -, rfl⟩ := mem_pointEvaluations_iff.1 hq
  exact ⟨fun u v => map_add φ ((u t).1 i x, (u t).2 i x) ((v t).1 i x, (v t).2 i x),
    fun c u => map_smul φ c ((u t).1 i x, (u t).2 i x)⟩

theorem smul_mem_pointEvaluations (c : ℝ) (hq : q ∈ pointEvaluations A) :
    c • q ∈ pointEvaluations A := by
  obtain ⟨t, i, x, φ, hx, rfl⟩ := mem_pointEvaluations_iff.1 hq
  exact mem_pointEvaluations_iff.2 ⟨t, i, x, c • φ, hx, rfl⟩

/-- The evaluations after a translation in time. -/
theorem comp_translate_mem_pointEvaluations (c : ℝ) (hq : q ∈ pointEvaluations A) :
    (fun u => q (FarTopology.Excision.translate c u)) ∈ pointEvaluations A := by
  obtain ⟨t, i, x, φ, hx, rfl⟩ := mem_pointEvaluations_iff.1 hq
  exact mem_pointEvaluations_iff.2 ⟨t - c, i, x, φ, hx, rfl⟩

/-- The evaluations after the complex structure of a field. -/
theorem neg_comp_pairI_mem_pointEvaluations {g : BifoldMetric A} (ξ : OrbifoldField g)
    (hq : q ∈ pointEvaluations A) :
    (fun u => -q fun t => ξ.pairI (u t)) ∈ pointEvaluations A := by
  obtain ⟨t, i, x, φ, hx, rfl⟩ := mem_pointEvaluations_iff.1 hq
  let J (v : End3 × (Fin 3 → End3)) : FramePair A := ξ.pairI (fun _ _ => v.1, fun _ _ => v.2)
  refine mem_pointEvaluations_iff.2 ⟨t, i, x, -φ ∘ₗ ⟨⟨fun v => ((J v).1 i x, (J v).2 i x),
    fun v w => ?_⟩, fun c v => ?_⟩, hx, rfl⟩
  · refine Prod.ext ?_ (funext fun μ => ?_) <;>
    simp [J, OrbifoldField.pairI, starTwo, Fin.sum_univ_three] <;> module
  · refine Prod.ext ?_ (funext fun μ => ?_) <;>
    simp [J, OrbifoldField.pairI, starTwo, Fin.sum_univ_three] <;> module

/-- The evaluations separate the paths of pairs of forms. -/
theorem eq_zero_of_pointEvaluations {u : PairPaths A} (hu : ∀ t, u t ∈ pairForms P)
    (h : ∀ q ∈ pointEvaluations A, q u = 0) : u = 0 := by
  have key (t : ℝ) (i : A.Index) (x : Coord 3) (hx : x ∈ A.domain i) :
      (u t).1 i x = 0 ∧ ∀ μ, (u t).2 i x μ = 0 := by
    have h1 := h _ ⟨t, i, x, (u t).1 i x, (u t).2 i x, hx, rfl⟩
    have h2 := Finset.sum_nonneg fun μ (_ : μ ∈ Finset.univ) => innerEnd_self_nonneg ((u t).2 i x μ)
    have h3 := innerEnd_self_nonneg ((u t).1 i x)
    exact ⟨innerEnd_self_eq_zero (by linarith), fun μ => innerEnd_self_eq_zero
      ((Finset.sum_eq_zero_iff_of_nonneg fun μ _ => innerEnd_self_nonneg _).1 (by linarith) μ
        (Finset.mem_univ μ))⟩
  funext t
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · by_cases hx : x ∈ A.domain i
    exacts [(key t i x hx).1, (hu t).1.2.1 i x hx]
  · by_cases hx : x ∈ A.domain i
    exacts [(key t i x hx).2 μ, congrFun ((hu t).2.2.1 i x hx) μ]

end Evaluations

/-- **The orienting sections** in the charts. -/
private theorem mem_orientingSections_iff_isWeightedPair {u : PairPaths A}
    (hu : ∀ t, u t ∈ pairForms P) : u ∈ orientingSections P ↔
      ∃ δ > 0, ∀ η > 0, IsWeightedPair (fun t => Real.exp (-weightExponent η δ t)) u := by
  simp only [isWeightedPair_weightExponent_iff]
  constructor
  · rintro ⟨-, hs, ⟨δ, hδ, h1⟩, h2⟩
    exact ⟨δ, hδ, fun η hη => ⟨hs, fun i C hC hCU k => ⟨h2 η hη i C hC hCU k, h1 i C hC hCU k⟩⟩⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨hu, (h 1 one_pos).1, ⟨δ, hδ, fun i C hC hCU k => ((h 1 one_pos).2 i C hC hCU k).2⟩,
      fun η hη i C hC hCU k => ((h η hη).2 i C hC hCU k).1⟩

variable (P) in
/-- The sections on which the operators that orient critical connections act. -/
def orientingSubmodule : Submodule ℝ (PairPaths A) :=
  (TwistedOrientation.exists_submodule_orientingSections P).choose.copy (orientingSections P)
    (TwistedOrientation.exists_submodule_orientingSections P).choose_spec.symm

theorem apply_mem_pairForms (u : orientingSubmodule P) (t : ℝ) : u.1 t ∈ pairForms P :=
  u.2.1 t

variable [CompactSpace M] [T2Space M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A} (hB : P.IsConnection B)

/-- An orienting section as a path of smooth sections. -/
def orientingPath : orientingSubmodule P →ₗ[ℝ]
    ℝ → SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs :=
  LinearMap.pi fun t => (pairEquiv g ho hA hB).toLinearMap ∘ₗ
    (LinearMap.proj t ∘ₗ (orientingSubmodule P).subtype).codRestrict (pairForms P) fun u =>
      apply_mem_pairForms u t

/-- The pair of forms at a time of an orienting section. -/
theorem symm_orientingPath (u : orientingSubmodule P) (t : ℝ) :
    ((pairEquiv g ho hA hB).symm (orientingPath g ho hA hB u t)).1 = u.1 t :=
  congrArg Subtype.val ((pairEquiv g ho hA hB).symm_apply_apply _)

/-- Sections of which the paths differ by a translation in time. -/
theorem eq_translate {v w : orientingSubmodule P} {c : ℝ}
    (h : ∀ t, orientingPath g ho hA hB v t = orientingPath g ho hA hB w (t - c)) :
    (v : PairPaths A) = FarTopology.Excision.translate c w := funext fun t => by
  rw [← symm_orientingPath g ho hA hB v t, h, symm_orientingPath]
  rfl

variable {ι : Type*} [Fintype ι] {bas : Basis ι ℝ (Coord 3)}
  {D : End ℝ (SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs)} {a b}
  (h : (quaternionBundle g ho hA hB).imaginaryPairs.readings.IsDirac bas D a b)

/-- **The orienting sections are the slow paths** of smooth pairs. -/
theorem isSlowSpace_orientingPath :
    IsSlowSpace h.solvableOperator (orientingPath g ho hA hB) 0 where
  injective u u' e := Subtype.ext <| funext fun t => by
    rw [← symm_orientingPath g ho hA hB u t, e, symm_orientingPath]
  mem_range_iff p := by
    have key (q : ℝ → pairForms P) {r s : ℝ} :
        (fun t => pairEquiv g ho hA hB (q t)) ∈ weightedPaths h.solvableOperator r s ↔
          IsWeightedPair (fun t => Real.exp (-weightExponent r s t)) fun t => (q t).1 :=
      (mem_weightedPaths_iff h).trans
        (isReadingPath_pairEquiv_iff g ho hA hB fun t => (Real.exp_pos _).le)
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨δ, hδ, hu⟩ := (mem_orientingSections_iff_isWeightedPair
        (apply_mem_pairForms u)).1 u.2
      exact ⟨⟨δ, hδ⟩, fun j => (key fun t => ⟨u.1 t, apply_mem_pairForms u t⟩).2 (hu j j.2)⟩
    · rintro ⟨i, hi⟩
      let q : ℝ → pairForms P := fun t => (pairEquiv g ho hA hB).symm (p t)
      have hq : (fun t => pairEquiv g ho hA hB (q t)) = p :=
        funext fun t => (pairEquiv g ho hA hB).apply_symm_apply (p t)
      exact ⟨⟨fun t => (q t).1, (mem_orientingSections_iff_isWeightedPair fun t => (q t).2).2
        ⟨i, i.2, fun η hη => (key q).1 (hq ▸ hi ⟨η, hη⟩)⟩⟩, hq⟩

/-- The sum of the derivative in time and the operator at one time. -/
private theorem add_eq_of_eq {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup X]
    [Module ℝ X] (φ : V →ₗ[ℝ] X) {D T : End ℝ V} {x y : V} {a b c : X}
    (ha : a = φ (y + T x - (D + T) x)) (hb : b = φ (D x)) (hc : φ y = c) : a + b = c := by
  rw [ha, hb, ← hc, ← map_add, LinearMap.add_apply]
  congr 1
  abel

variable {g ho hA hB} in
/-- **The derivative in time and operators `E t`** on pairs of forms, on slow paths of smooth
pairs. -/
theorem isPathOperator_timeDerivative_add
    {D : ℝ → End ℝ (SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs)}
    {E : ℝ → FramePair A → FramePair A} (hE : ∀ t v, restrictToCharts
      (E t ((pairEquiv g ho hA hB).symm v).1) = ((pairEquiv g ho hA hB).symm (D t v)).1)
    (T : End ℝ (SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs)) :
    IsPathOperator T (fun t => D t + T) (orientingPath g ho hA hB)
      fun u t => restrictToCharts (timeDerivative u t + E t (u t)) := fun u v hs => by
  obtain ⟨a, b, h⟩ := (quaternionBundle g ho hA hB).exists_isDirac_hessian
    (quaternionBundle g ho hA hB).isConnection_zero.1
  obtain ⟨i, hi⟩ := ((isSlowSpace_orientingPath g ho hA hB h).mem_range_iff _).1 ⟨u, rfl⟩
  funext t
  have h1 := restrictToCharts_timeDerivative g ho hA hB (u := u.1) (apply_mem_pairForms u) (t := t)
    fun x => hasDerivAt_apply h (hi ⟨1, mem_Ioi.2 one_pos⟩) (hs t) x
  have h3 := hE t (orientingPath g ho hA hB u t)
  rw [symm_orientingPath] at h3
  exact (restrictToCharts_add _ _).trans (add_eq_of_eq ((pairForms P).subtype ∘ₗ
    (pairEquiv g ho hA hB).symm.toLinearMap) h1 h3 (symm_orientingPath g ho hA hB v t))

/-- The values of a pair of forms in a chart at a point where it vanishes. -/
private theorem ofForm_eq_zero {f : Bifold A → ℍ[ℝ]} {e : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {i : A.Index} {x : Coord 3} (hf : f (A.chart i x) = 0) (he : e (A.chart i x) = 0) :
    ofSection P f i x = 0 ∧ ofForm g hA P e i x = 0 := by
  constructor
  · unfold ofSection
    split_ifs
    · rw [hf, map_zero, mul_zero, zero_mul]
    · rfl
  · have h1 (y : Over A) : components g hA (0 : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) y = 0 := by
      unfold components InstantonKnot.Official.ofForm
      split_ifs
      · funext μ
        simp [InstantonKnot.Official.vectorValue]
      · rfl
    unfold ofForm
    split_ifs
    · simp [he, h1]
      rfl
    · rfl

/-- **The evaluations** depend on one time and are bounded in a high order. -/
theorem areLocalForms_pointEvaluations : ∃ m, AreLocalForms (orientingPath g ho hA hB)
    (orderSize h.solvableOperator m) (pointEvaluations A) := by
  refine ⟨1 + Fintype.card ι, fun q hq => ?_⟩
  have hlin := isLinearMap_pointEvaluations hq
  obtain ⟨t, i, x, φ, -, rfl⟩ := mem_pointEvaluations_iff.1 hq
  let e : FramePair A →ₗ[ℝ] End3 × (Fin 3 → End3) :=
    ⟨⟨fun v => (v.1 i x, v.2 i x), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨C, hC⟩ := exists_abs_le_embed h (A.chart i x) (l := φ ∘ₗ e ∘ₗ (pairForms P).subtype ∘ₗ
    (pairEquiv g ho hA hB).symm.toLinearMap) fun v hv => by
      have h1 := ofForm_eq_zero (P := P) g hA (f := fun x => (v x).1.fst)
        (e := fun x => (v x).1.snd) (congrArg (·.1.fst) hv) (congrArg (·.1.snd) hv)
      exact (congrArg φ (Prod.ext h1.1 h1.2)).trans (map_zero φ)
  refine ⟨⟨fun u v => hlin.map_add u v, fun c u => hlin.map_smul c u⟩, t, C,
    fun u => le_of_eq_of_le (congrArg abs ?_) (hC (orientingPath g ho hA hB u t))⟩
  exact congrArg (fun v => φ (e v)) (symm_orientingPath g ho hA hB u t).symm

end Official

end FurtherProofs.Orbifold
