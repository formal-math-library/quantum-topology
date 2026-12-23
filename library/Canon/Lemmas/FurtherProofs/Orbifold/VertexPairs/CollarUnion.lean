/-
Collars of disjoint unions of closed orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ChangedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Prescribed
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Sigma

/-!
# Collars of disjoint unions

The disjoint union of finitely many closed orbifolds with bundles is an orbifold with a bundle.  Its
metric and its connection are the given ones.  Disjoint collars of the orbifolds are one collar of
their disjoint union.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_sigma_isIdentification`: disjoint unions.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_collar_sigma`: their collars.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Function Topology

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The summand `X i` of a disjoint union. -/
def summand {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)] (i : ι) [Nonempty (X i)] :
    OpenPartialHomeomorph (X i) (Σ i, X i) :=
  IsOpenEmbedding.sigmaMk.toOpenPartialHomeomorph (Sigma.mk i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {n : ℕ}
  {ι : Type*} [Finite ι] [Nonempty ι] {S : ι → Type*} [∀ i, Nonempty (S i)]
  [∀ i, TopologicalSpace (S i)]

namespace QuaternionBundle

/-- **Disjoint unions** of closed orbifolds with bundles, with their metrics and connections. -/
theorem exists_sigma_isIdentification [∀ i, T2Space (S i)] [∀ i, CompactSpace (S i)]
    [∀ i, OrbifoldSpace I (S i)] {T : ∀ i, MetricFrame I (S i) n}
    (F : ∀ i, QuaternionBundle (T i)) :
    ∃ (_ : OrbifoldSpace I (Σ i, S i)) (T₀ : MetricFrame I (Σ i, S i) n)
      (F₀ : QuaternionBundle T₀), ∀ i, (F i).IsIdentification F₀.toMetricBundle (summand S i) := by
  obtain ⟨_, T₀, F₀, h⟩ := exists_sigma F
  have hj (i : ι) : (F i).AgreesAlong F₀.toMetricBundle (summand S i) := .of_forall fun x _ => h i x
  have ht (i : ι) : (summand S i).target = range (Sigma.mk i) := by simp [summand]
  have hd : Pairwise (onFun Disjoint fun i => (summand S i).target) := fun i k hik => by
    refine disjoint_left.2 fun z hz hz' => hik ?_
    obtain ⟨x, rfl⟩ := (ht i).le hz
    obtain ⟨y, hy⟩ := (ht k).le hz'
    exact (congrArg Sigma.fst hy).symm
  obtain ⟨T₁, F₁, -, h1⟩ := exists_forall_isIdentification (fun i => (hj i).isPositive)
    (fun i => (hj i).isCovered) hd (fun i => isClosedMap_sigmaMk.isClosed_range)
    fun i => (ht i).ge
  refine ⟨_, T₁, F₁, fun i => ?_⟩
  obtain ⟨s, hs, h2, h3⟩ := h1 i
  refine h3.of_eqOnSource ⟨?_, fun _ _ => rfl⟩
  ext x
  have h4 := ((summand S i).restrOpen s hs).map_target (h2 (mem_range_self x))
  have h5 : (summand S i).symm ⟨i, x⟩ = x := (summand S i).left_inv (mem_univ x)
  exact ⟨fun _ => ⟨mem_univ x, h5 ▸ h4.2⟩, fun _ => mem_univ x⟩

omit [I.Boundaryless] [I'.Boundaryless] in
/-- **Maps of bundles** are given near each point. -/
theorem IsBundleMap.of_forall {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {X' : Type*}
    [TopologicalSpace X'] [OrbifoldSpace I' X'] {T : MetricFrame I X n} {T' : MetricFrame I' X' n}
    {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X' X}
    {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X' → Matrix (Fin n) (Fin n) ℝ}
    {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : ∀ x ∈ j.source,
      ∃ (i : OpenPartialHomeomorph X' X) (U' : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
        (B' : X' → Matrix (Fin n) (Fin n) ℝ) (b' : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]),
        F'.IsBundleMap F i U' B' b' ∧ x ∈ i.source ∧ ∀ y ∈ i.source, y ∈ j.source ∧ j y = i y ∧
          U' y = U y ∧ B' y = B y ∧ b' y = b y)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q) (hre : ∀ x i, (b x i).re = 0) :
    F'.IsBundleMap F j U B b where
  exists_lift {x} hx := by
    obtain ⟨i, U', B', b', hi, hxi, h1⟩ := h x hx
    obtain ⟨e, W, C, c, he⟩ := hi.exists_lift hxi
    refine ⟨e, W, C, c, he.toIsLift.congr fun y hy => ?_, he.isBundleMap, fun {y} hy hy' => ?_⟩
    · obtain ⟨h2, h3, -⟩ := h1 _ (he.proj_mem_source hy)
      exact ⟨h2, h3⟩
    · obtain ⟨-, -, h2, h3, h4⟩ := h1 _ (he.proj_mem_source hy)
      rw [← h2, ← h3, ← h4]
      exact he.apply_eq hy hy'
  map_mul := hmul
  re_eq_zero := hre

omit [I.Boundaryless] [Finite ι] in
/-- **Disjoint collars** of closed orbifolds are one collar of their disjoint union. -/
theorem exists_collar_sigma [∀ i, OrbifoldSpace I' (S i)] [OrbifoldSpace I' (Σ i, S i)]
    {T₀ : MetricFrame I' (Σ i, S i) n} {F₀ : QuaternionBundle T₀} {TS : ∀ i, MetricFrame I' (S i) n}
    {G : ∀ i, QuaternionBundle (TS i)}
    (hG : ∀ i, (G i).IsIdentification F₀.toMetricBundle (summand S i)) {X : Type*}
    [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X (n + 1)} {F : QuaternionBundle T}
    {w : ∀ i, OpenPartialHomeomorph (ℝ × S i) X} (hw : ∀ i, (w i).source = univ)
    (hd : Pairwise (onFun Disjoint fun i => (w i).target))
    (hT : ∀ i, (TS i).cylinder.IsPositive T (w i)) :
    ∃ u : OpenPartialHomeomorph (ℝ × Σ i, S i) X, u.source = univ ∧
      (∀ t i s, u (t, ⟨i, s⟩) = w i (t, s)) ∧ T₀.cylinder.IsPositive T u ∧
      ∀ {m : ∀ i, ℝ × S i → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
        {B : ∀ i, ℝ × S i → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {b : ∀ i, ℝ × S i → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]},
        (∀ i, (G i).cylinder.IsBundleMap F (w i) (m i) (B i) (b i)) →
          F₀.cylinder.IsBundleMap F u (fun p => m p.2.1 (p.1, p.2.2))
            (fun p => B p.2.1 (p.1, p.2.2)) fun p => b p.2.1 (p.1, p.2.2) := by
  let κ (i : ι) : OpenPartialHomeomorph (ℝ × S i) (ℝ × Σ i, S i) :=
    (OpenPartialHomeomorph.refl ℝ).prod (summand S i)
  have hκ (i : ι) (t : ℝ) (s : S i) : (κ i).symm (t, ⟨i, s⟩) = (t, s) := (κ i).left_inv
    (x := (t, s)) ⟨mem_univ _, mem_univ _⟩
  have hκt {i : ι} {p : ℝ × Σ i, S i} (hp : p ∈ (κ i).target) : ∃ t s, p = (t, ⟨i, s⟩) := by
    have h1 : p.2 ∈ (summand S i).target := hp.2
    obtain ⟨s, hs⟩ : p.2 ∈ range (Sigma.mk i) := by simpa [summand] using h1
    exact ⟨p.1, s, Prod.ext rfl hs.symm⟩
  have hκm (i : ι) (t : ℝ) (s : S i) : (t, (⟨i, s⟩ : Σ i, S i)) ∈ (κ i).target :=
    (κ i).map_source (x := (t, s)) ⟨mem_univ _, mem_univ _⟩
  have h0 (i : ι) := (hG i).cylinder.symm
  have hs (i : ι) {p : ℝ × Σ i, S i} (hp : p ∈ (κ i).target) :
      p ∈ ((κ i).symm.trans (w i)).source := ⟨hp, (hw i).ge (mem_univ _)⟩
  have hf : InjOn (fun p : ℝ × Σ i, S i => w p.2.1 (p.1, p.2.2)) univ := by
    rintro ⟨t, i, s⟩ - ⟨t', k, s'⟩ - (hp : w i (t, s) = w k (t', s'))
    have h1 (i : ι) (p : ℝ × S i) : p ∈ (w i).source := (hw i).ge (mem_univ p)
    obtain rfl : i = k := by
      by_contra hik
      exact disjoint_left.1 (hd hik) ((w i).map_source (h1 i _)) (hp ▸ (w k).map_source (h1 k _))
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ((w i).injOn (h1 i _) (h1 i _) hp)
    rfl
  have he (i : ι) {p : ℝ × Σ i, S i} (hp : p ∈ (κ i).target) :
      (κ i).symm.trans (w i) p = w p.2.1 (p.1, p.2.2) := by
    obtain ⟨t, s, rfl⟩ := hκt hp
    exact congrArg (w i) (hκ i t s)
  have : Nonempty (Σ i, S i) := ⟨⟨Classical.arbitrary ι, Classical.arbitrary _⟩⟩
  obtain ⟨u, hu, hu'⟩ := MetricBundle.exists_openPartialHomeomorph isOpen_univ hf fun p _ =>
    ⟨(κ p.2.1).symm.trans (w p.2.1), hs _ (hκm _ _ _), by
      filter_upwards [(κ p.2.1).open_target.mem_nhds (hκm _ p.1 p.2.2)] with q hq using he _ hq⟩
  refine ⟨u, hu, fun t i s => hu' _, .of_forall fun p _ => ⟨(κ p.2.1).symm.trans (w p.2.1),
    hs _ (hκm _ _ _), ?_, (h0 p.2.1).agreesAlong.isPositive.trans (hT p.2.1)⟩,
    fun h => .of_forall (fun p _ => ⟨_, _, _, _, (h p.2.1).comp_isIdentification (h0 p.2.1),
      hs _ (hκm _ _ _), fun q hq => ?_⟩) (fun p => (h p.2.1).map_mul _)
        fun p => (h p.2.1).re_eq_zero _⟩
  · filter_upwards [(κ p.2.1).open_target.mem_nhds (hκm _ p.1 p.2.2)] with q hq
    exact (he _ hq).trans (hu' q).symm
  · obtain ⟨t, s, rfl⟩ := hκt hq.1
    refine ⟨hu.ge (mem_univ _), (hu' _).trans (he _ hq.1).symm, ?_, ?_, ?_⟩ <;>
      exact congrArg _ (hκ _ t s)

end QuaternionBundle

end FurtherProofs.Orbifold
