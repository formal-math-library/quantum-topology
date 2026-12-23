/-
The numbers of solutions on two levels of a condition agree, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.WithCondition
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Level
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Parallel
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Numbers of solutions on the levels of a condition over orbifolds

Let `u` be a condition on the solutions of a problem of dimension one.  The classes of solutions
form a curve, on which `u` is a differentiable function.  So the signed numbers of solutions on two
regular levels of `u` agree, if the part of the curve between them is compact.

## Main results

* `FurtherProofs.Orbifold.Problem.IsLinearization.level`: the linearised problem with the
  condition `u`.
* `FurtherProofs.Orbifold.Problem.IsSlice.restrict`: slices for a part of the solutions.
* `FurtherProofs.Orbifold.Problem.HasSlices.finite_quotient_level`: finitely many solutions
  on a level.
* `FurtherProofs.Orbifold.Problem.HasSlices.number_eq_sum`: the number of solutions on a
  level as a sum over representatives.
* `FurtherProofs.Orbifold.Problem.HasSlices.number_level_eq`: the numbers of solutions agree.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (Invariance.IsRegular)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (continuous_withCondition)

open FurtherProofs.InstantonKnot (eventually_isRegular exists_sum_withCondition_eq)

open FurtherProofs.InstantonKnot (isInvertible_withCondition_iff isRegular_of_comp)

open FurtherProofs.InstantonKnot (isRegular_of_isInvertible_prod withCondition)

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {V D : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

section General

variable {A B C : Type*}

private theorem exists_mem_nhds_prod [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {a : A} {b : B} {c : C} {p : A × B × C → Prop} (h : ∀ᶠ x in 𝓝 (a, b, c), p x) :
    ∃ N₁ ∈ 𝓝 a, ∃ N₂ ∈ 𝓝 b, ∃ N₃ ∈ 𝓝 c, ∀ x ∈ N₁, ∀ y ∈ N₂, ∀ w ∈ N₃, p (x, y, w) := by
  rw [nhds_prod_eq, nhds_prod_eq] at h
  obtain ⟨N₁, hN₁, N, hN, h2⟩ := mem_prod_iff.1 h
  obtain ⟨N₂, hN₂, N₃, hN₃, h3⟩ := mem_prod_iff.1 hN
  exact ⟨N₁, hN₁, N₂, hN₂, N₃, hN₃, fun x hx y hy w hw => h2 ⟨hx, h3 ⟨hy, hw⟩⟩⟩

private theorem tendsto_subtype_prod [TopologicalSpace A] [TopologicalSpace B] {R : Set A} {z : R}
    {b : B} : Tendsto (fun x : R × B => (x.1.1, x.2)) (𝓝 (z, b)) (𝓝 (z.1, b)) :=
  ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousAt

variable [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C]
  [NormedSpace ℝ C]

private theorem tendsto_prodMap_zero (i : B →L[ℝ] C) :
    Tendsto (fun x : A × B => (x.1, i x.2)) (𝓝 0) (𝓝 0) := by
  have h : Continuous fun x : A × B => (x.1, i x.2) := by fun_prop
  have h1 := h.tendsto 0
  rw [Prod.fst_zero, Prod.snd_zero, map_zero] at h1
  exact h1

private theorem eventually_comp_mem {ι : A → C →L[ℝ] C} (hι : Continuous ι) (v : B →L[ℝ] C) (l : A)
    {X : Type*} [NormedAddCommGroup X] {N : Set (B →L[ℝ] C)} (hN : N ∈ 𝓝 (ι l ∘L v)) :
    ∀ᶠ x : A × X in 𝓝 0, ι (l + x.1) ∘L v ∈ N := by
  have h : Continuous fun x : A × X => ι (l + x.1) ∘L v :=
    (hι.comp (by fun_prop)).clm_comp continuous_const
  refine h.continuousAt.eventually_mem ?_
  rwa [Prod.fst_zero, add_zero]

/-- The function `c` near `p` on a smaller space. -/
private theorem contDiff_add_comp {c : C → ℝ} (hc : ContDiff ℝ 1 c) (i : B →L[ℝ] C) (p : C)
    (e : ℝ) : ContDiff ℝ 1 (fun x => c (p + i x) - e) ∧
      fderiv ℝ (fun x => c (p + i x) - e) 0 = fderiv ℝ c p ∘L i := by
  refine ⟨(hc.comp (contDiff_const.add i.contDiff)).sub contDiff_const, ?_⟩
  have h1 : HasFDerivAt c (fderiv ℝ c p) (p + i 0) := by
    rw [map_zero, add_zero]
    exact (hc.differentiable one_ne_zero _).hasFDerivAt
  exact ((h1.comp (0 : B) (i.hasFDerivAt.const_add _)).sub_const _).fderiv

end General

namespace Theory

open FurtherProofs.InstantonKnot (continuous_withCondition)

open FurtherProofs.InstantonKnot (eventually_isRegular exists_sum_withCondition_eq)

open FurtherProofs.InstantonKnot (isInvertible_withCondition_iff isRegular_of_comp)

open FurtherProofs.InstantonKnot (isRegular_of_isInvertible_prod withCondition)

variable {A B : M → V} {z y y' : Λ × (M → V)} {x x' : Λ × 𝒯.bundle.jets} {u : Λ → (M → V) → ℝ}
  {c c' : Λ × 𝒯.bundle.jets → ℝ}

omit [FiniteDimensional ℝ D] [I.Boundaryless] in
theorem difference_eq {w : Lp D 2 T.volume}
    (h : (fun p => 𝒯.inclusion (w p)) =ᵐ[T.volume] B - A) : 𝒯.difference A B = w := by
  have h' : ∃ w : Lp D 2 T.volume, (fun p => 𝒯.inclusion (w p)) =ᵐ[T.volume] B - A := ⟨w, h⟩
  rw [difference, dif_pos h']
  refine Lp.ext ?_
  filter_upwards [h, h'.choose_spec] with p h1 h2
  exact 𝒯.inclusion.injective (h2.trans h1.symm)

omit [NormedSpace ℝ Λ]

omit [I.Boundaryless] in
theorem isTranslate_zero (z : Λ × (M → V)) : 𝒯.IsTranslate z 0 z :=
  ⟨0, .zero, Prod.ext (add_zero _).symm (funext fun p =>
    ((congrArg (z.2 p + ·) (map_zero 𝒯.inclusion)).trans (add_zero _)).symm)⟩

namespace IsTranslate

open FurtherProofs.InstantonKnot (continuous_withCondition)

open FurtherProofs.InstantonKnot (eventually_isRegular exists_sum_withCondition_eq)

open FurtherProofs.InstantonKnot (isInvertible_withCondition_iff isRegular_of_comp)

open FurtherProofs.InstantonKnot (isRegular_of_isInvertible_prod withCondition)

theorem eq (h : 𝒯.IsTranslate z x y) (h' : 𝒯.IsTranslate z x y') :
    y = y' := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w', hw', rfl⟩ := h'
  rw [hw.section_eq hw']

omit [I.Boundaryless] in
theorem fst_eq (h : 𝒯.IsTranslate z x y) : y.1 = z.1 + x.1 := by
  obtain ⟨w, hw, rfl⟩ := h
  rfl

omit [I.Boundaryless] in
theorem difference_eq (h : 𝒯.IsTranslate z x y) (h' : 𝒯.IsTranslate z x' y') :
    𝒯.difference y.2 y'.2 = 𝒯.bundle.jetValue (x' - x).2 := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w', hw', rfl⟩ := h'
  refine Theory.difference_eq ?_
  filter_upwards [(hw'.sub hw).fst_ae_eq] with p hp
  refine (congrArg 𝒯.inclusion hp).trans ?_
  simp

omit [I.Boundaryless] in
/-- The value of a function of the fields at a translate. -/
theorem apply_eq (h : 𝒯.IsTranslate z x y) (hu : ∀ (l : Λ) (J : 𝒯.bundle.jets) (w : M → D),
      𝒯.bundle.IsJet J.1 w → u l (z.2 + fun x => 𝒯.inclusion (w x)) = c (l, J)) :
    u y.1 y.2 = c ((z.1, 0) + x) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact (hu (z.1 + x.1) x.2 w hw).trans (congrArg c (Prod.ext rfl (zero_add _).symm))

omit [I.Boundaryless] in
/-- The values of a function of the fields near a translate. -/
theorem apply_eq_add (h : 𝒯.IsTranslate z x y) (hc : Continuous c) (hc' : Continuous c')
    (hu : ∀ (l : Λ) (J : 𝒯.bundle.jets) (w : M → D), 𝒯.bundle.IsJet J.1 w →
      u l (z.2 + fun x => 𝒯.inclusion (w x)) = c (l, J))
    (hu' : ∀ (l : Λ) (J : 𝒯.bundle.jets) (w : M → D), 𝒯.bundle.IsJet J.1 w →
      u l (y.2 + fun x => 𝒯.inclusion (w x)) = c' (l, J)) (q : Λ × 𝒯.bundle.jets) :
    c' q = c ((0, x.2) + q) := by
  obtain ⟨l, J⟩ := q
  obtain ⟨w, hw, rfl⟩ := h
  refine MetricBundle.jets_induction (P := fun J => c' (l, J) = c ((0, x.2) + (l, J)))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J v _ hJ => ?_) J
  have h1 : ((0 : Λ), x.2) + (l, J) = (l, x.2 + J) := Prod.ext (zero_add _) rfl
  rw [h1, ← hu' l J v hJ, ← hu l (x.2 + J) _ (hw.add hJ)]
  refine congrArg (u l) ((add_assoc z.2 _ _).trans (congrArg (z.2 + ·) (funext fun p => ?_)))
  exact (map_add 𝒯.inclusion _ _).symm

end IsTranslate

end Theory

omit [I.Boundaryless] in
/-- The derivative of a function of the fields at a translate. -/
theorem Theory.IsTranslate.fderiv_eq {z y : Λ × (M → V)} {x : Λ × 𝒯.bundle.jets}
    (h : 𝒯.IsTranslate z x y) {u : Λ → (M → V) → ℝ} {c c' : Λ × 𝒯.bundle.jets → ℝ}
    (hc : Continuous c) (hc' : Continuous c')
    (hu : ∀ (l : Λ) (J : 𝒯.bundle.jets) (w : M → D), 𝒯.bundle.IsJet J.1 w →
      u l (z.2 + fun x => 𝒯.inclusion (w x)) = c (l, J))
    (hu' : ∀ (l : Λ) (J : 𝒯.bundle.jets) (w : M → D), 𝒯.bundle.IsJet J.1 w →
      u l (y.2 + fun x => 𝒯.inclusion (w x)) = c' (l, J)) :
    fderiv ℝ c' (y.1, 0) = fderiv ℝ c ((z.1, 0) + x) := by
  have h1 : c' = fun q => c ((0, x.2) + q) := funext (h.apply_eq_add hc hc' hu hu')
  have h2 : ((0 : Λ), x.2) + (y.1, 0) = (z.1, 0) + x := by
    rw [h.fst_eq]
    exact Prod.ext (zero_add _) ((add_zero _).trans (zero_add _).symm)
  rw [h1, fderiv_comp_add_left, h2]

namespace Problem

open FurtherProofs.InstantonKnot (continuous_withCondition)

open FurtherProofs.InstantonKnot (eventually_isRegular exists_sum_withCondition_eq)

open FurtherProofs.InstantonKnot (isInvertible_withCondition_iff isRegular_of_comp)

open FurtherProofs.InstantonKnot (isRegular_of_isInvertible_prod withCondition)

variable {P : Problem 𝒯 Λ Φ}

omit [I.Boundaryless] in
/-- **The linearised problem with the condition `u`.** -/
theorem IsLinearization.level {z : Λ × (M → V)} {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ}
    (h : P.IsLinearization z L) {u : Λ → (M → V) → ℝ} {c : Λ × 𝒯.bundle.jets → ℝ}
    (hu : ∀ (l : Λ) (J : 𝒯.bundle.jets) (w : M → D), 𝒯.bundle.IsJet J.1 w →
      u l (z.2 + fun x => 𝒯.inclusion (w x)) = c (l, J)) (hc : DifferentiableAt ℝ c (z.1, 0))
    (a : ℝ) : (P.level u a).IsLinearization z (withCondition L (fderiv ℝ c (z.1, 0))) := by
  intro l J w hJ y
  refine ⟨(h l J w hJ).1, (h l J w hJ).2.prodMk ?_⟩
  have h1 : HasDerivAt (fun s : ℝ => (z.1 + s • l, s • J)) (l, J) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).smul_const l).const_add z.1).prodMk
      ((hasDerivAt_id (0 : ℝ)).smul_const J)
    rwa [one_smul, one_smul] at this
  have h2 : HasFDerivAt c (fderiv ℝ c (z.1, 0)) (z.1 + (0 : ℝ) • l, (0 : ℝ) • J) := by
    rw [zero_smul, zero_smul, add_zero]
    exact hc.hasFDerivAt
  refine ((h2.comp_hasDerivAt (0 : ℝ) h1).sub_const a).congr_of_eventuallyEq
    (.of_forall fun s => ?_)
  refine congrArg (· - a) ((congrArg (u _) ?_).trans (hu (z.1 + s • l) (s • J) _ (hJ.smul s)))
  exact congrArg (z.2 + ·) (funext fun x => (map_smul 𝒯.inclusion s (w x)).symm)

variable {X Y S G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {W : SliceSpaces 𝒯 Λ X Y} [PseudoEMetricSpace S] [Group G] [MulAction G S]
  {f : S → Λ × (M → V)} {z : S} {Ψ : Λ × X → Y × Φ} {U : Set (Λ × X)} {u : Λ → (M → V) → ℝ}
  {c : S → Λ × 𝒯.bundle.jets → ℝ}
  {sgn : Λ × (M → V) → (Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ × ℝ) → ℤ}

omit [PseudoEMetricSpace S] [NormedSpace ℝ Λ] [I.Boundaryless] in
theorem isTranslate_variation_zero (W : SliceSpaces 𝒯 Λ X Y) (z : S) :
    𝒯.IsTranslate (f z) ((0 : Λ × X).1, W.variation (0 : Λ × X).2) (f z) := by
  rw [Prod.snd_zero, map_zero]
  exact Theory.isTranslate_zero _

namespace IsSlice

open FurtherProofs.InstantonKnot (continuous_withCondition)

open FurtherProofs.InstantonKnot (eventually_isRegular exists_sum_withCondition_eq)

open FurtherProofs.InstantonKnot (isInvertible_withCondition_iff isRegular_of_comp)

open FurtherProofs.InstantonKnot (isRegular_of_isInvertible_prod withCondition)

variable (h : P.IsSlice W G f z Ψ U)
include h

omit [I.Boundaryless] in
/-- **Slices for a part of the solutions** which contains all solutions near `z`. -/
theorem restrict (R : SubMulAction G S) (hz : z ∈ R)
    (hR : ∀ᶠ x in 𝓝 0, Ψ x = 0 → ∀ y,
      𝒯.IsTranslate (f z) (x.1, W.variation x.2) (f y) → y ∈ R) :
    ∃ U', P.IsSlice W G (fun y : R => f y) ⟨z, hz⟩ Ψ U' := by
  obtain ⟨N, hN, hNo, h0⟩ := _root_.eventually_nhds_iff.1 hR
  obtain ⟨C, hC⟩ := h.edist_le
  refine ⟨U ∩ N, {
    isOpen := h.isOpen.inter hNo
    zero_mem := ⟨h.zero_mem, h0⟩
    contDiffOn := h.contDiffOn.mono inter_subset_left
    isLinearization := h.isLinearization
    isPart := h.isPart
    exists_of_eq_zero := fun x hx hx0 => by
      obtain ⟨y, hy⟩ := h.exists_of_eq_zero x hx.1 hx0
      exact ⟨⟨y, hN x hx.2 hx0 y hy⟩, hy⟩
    edist_le := ⟨C, fun x hx x' hx' y y' hy hy' => hC x hx.1 x' hx'.1 y y' hy hy'⟩
    eventually_exists := fun N' hN' => by
      filter_upwards [continuous_subtype_val.continuousAt.eventually (h.eventually_exists N' hN')]
        with y hy using hy
    eq_of_smul := fun x hx x' hx' h1 h2 g y hy hy' =>
      h.eq_of_smul x hx.1 x' hx'.1 h1 h2 g y hy hy'
    eventually_linearization_mem := fun N' hN' => by
      filter_upwards [h.eventually_linearization_mem N' hN'] with x hx h1 y hy using hx h1 y hy
    eventually_inner_le := fun k hk c hc => by
      have h1 : Continuous fun p : R × R => ((p.1 : S), (p.2 : S)) := by fun_prop
      filter_upwards [h1.continuousAt.eventually (h.eventually_inner_le k hk c hc)] with p hp
        ⟨g, hg⟩
      exact hp ⟨g, congrArg Subtype.val hg⟩ }⟩

omit [I.Boundaryless] in
/-- The signs of the linearised problems with a condition are locally constant. -/
theorem eventually_sgn_eq (hsgn : (P.level u 0).IsSign f sgn)
    {l : S → Λ × 𝒯.bundle.jets →L[ℝ] ℝ}
    (hQ : ∀ y, (P.level u 0).IsLinearization (f y) (withCondition (P.linearization (f y)) (l y)))
    {m : Λ × 𝒯.bundle.jets →L[ℝ] ℝ} (hm : ((P.linearization (f z)).prod m).IsInvertible) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 → ∀ y, 𝒯.IsTranslate (f z) (x.1, W.variation x.2) (f y) →
      sgn (f y) (withCondition (P.linearization (f y)) m) =
        sgn (f z) (withCondition (P.linearization (f z)) m) := by
  have h1 := hsgn.eventually_eq (hQ z) (isInvertible_withCondition_iff.2 hm) fun _ => rfl
  obtain ⟨N₁, hN₁, N₂, hN₂, N₃, hN₃, h2⟩ := exists_mem_nhds_prod h1
  filter_upwards [h.eventually_mem (isTranslate_variation_zero W z) hN₁,
    tendsto_prodMap_zero W.variation hN₂, h.eventually_linearization_mem _
      ((continuous_withCondition m).continuousAt.preimage_mem_nhds hN₃)] with x hx hx' hx'' h0 y hy
  exact h2 y (hx y hy) _ hx' _ (hx'' h0 y hy) hy _ (hQ y) fun _ => rfl

end IsSlice

omit [PseudoEMetricSpace S] [I.Boundaryless] in
/-- The derivatives of a condition are continuous. -/
theorem eventually_fderiv_mem (hc : ∀ z, ContDiff ℝ 1 (c z))
    (hu : ∀ (z : S) (l : Λ) (J : 𝒯.bundle.jets) (w : M → D), 𝒯.bundle.IsJet J.1 w →
      u l ((f z).2 + fun x => 𝒯.inclusion (w x)) = c z (l, J))
    {N : Set (Λ × 𝒯.bundle.jets →L[ℝ] ℝ)} (hN : N ∈ 𝓝 (fderiv ℝ (c z) ((f z).1, 0))) :
    ∀ᶠ x in 𝓝 0, ∀ y, 𝒯.IsTranslate (f z) x (f y) → fderiv ℝ (c y) ((f y).1, 0) ∈ N := by
  have h1 : ContinuousAt (fun x => fderiv ℝ (c z) (((f z).1, 0) + x)) 0 :=
    (((hc z).continuous_fderiv one_ne_zero).comp
      (continuous_const.add continuous_id)).continuousAt
  have h2 := h1.eventually_mem (by rwa [add_zero])
  filter_upwards [h2] with x hx y hy
  rwa [hy.fderiv_eq (hc z).continuous (hc y).continuous (hu z) (hu y)]

/-- The operator `L` carried along by isomorphisms. -/
private theorem exists_conjugate {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (a : X ≃L[ℝ] X) (b : Y ≃ₗᵢ[ℝ] Y)
    (L : Λ × X →L[ℝ] Y × Φ) :
    ∃ L' : Λ × X →L[ℝ] Y × Φ, ∀ q x, L' (q, a x) = (b (L (q, x)).1, (L (q, x)).2) :=
  ⟨(b.toContinuousLinearEquiv.prodCongr (.refl ℝ Φ)).toContinuousLinearMap ∘L L ∘L
    ((ContinuousLinearEquiv.refl ℝ Λ).prodCongr a.symm).toContinuousLinearMap, fun q x => by
      simp [Prod.map]⟩

section Equivariant

variable {g : G} {a : 𝒯.bundle.jets ≃L[ℝ] 𝒯.bundle.jets}
  {b r : Lp D 2 T.volume ≃ₗᵢ[ℝ] Lp D 2 T.volume} (h : (P.level u 0).IsEquivariant W f sgn g a b r)
include h

omit [PseudoEMetricSpace S]

omit [I.Boundaryless] in
theorem IsEquivariant.embedding_jetValue {l l' : Λ} (hl : l = l') (J : 𝒯.bundle.jets) :
    W.embedding l (𝒯.bundle.jetValue (a J)) = r (W.embedding l' (𝒯.bundle.jetValue J)) := by
  subst hl
  exact (congrArg _ (h.jetValue_apply J)).trans (h.embedding_apply _ _)

omit [I.Boundaryless] in
theorem IsEquivariant.embedding_difference {l l' : Λ} (hl : l = l') (y y' : S) :
    W.embedding l (𝒯.difference (f (g • y)).2 (f (g • y')).2) =
      r (W.embedding l' (𝒯.difference (f y).2 (f y').2)) := by
  subst hl
  exact (congrArg _ (h.difference_smul y y')).trans (h.embedding_apply _ _)

omit [I.Boundaryless] in
/-- Gauge transformations carry the linearised problems with a condition along. -/
theorem IsEquivariant.withCondition_apply {l : S → Λ × 𝒯.bundle.jets →L[ℝ] ℝ}
    (hQ : ∀ y, (P.level u 0).IsLinearization (f y) (withCondition (P.linearization (f y)) (l y)))
    (y : S) (q : Λ) (J : 𝒯.bundle.jets) :
    withCondition (P.linearization (f (g • y))) (l (g • y)) (q, a J) =
      (b (withCondition (P.linearization (f y)) (l y) (q, J)).1,
        (withCondition (P.linearization (f y)) (l y) (q, J)).2) := by
  obtain ⟨L', hL'⟩ := exists_conjugate a b (withCondition (P.linearization (f y)) (l y))
  rw [(hQ (g • y)).eq (h.isLinearization (hQ y) hL'), hL']

omit [I.Boundaryless] in
/-- Gauge transformations of a part of the solutions. -/
theorem IsEquivariant.restrict (R : SubMulAction G S) :
    (P.level u 0).IsEquivariant W (fun y : R => f y) sgn g a b r :=
  ⟨h.jetValue_apply, h.embedding_apply, fun y y' => h.difference_smul y y',
    fun h1 => h.isLinearization h1, fun h1 => h.sgn_eq h1⟩

end Equivariant

omit [I.Boundaryless] in
/-- The signs for a part of the solutions. -/
theorem IsSign.restrict (h : (P.level u 0).IsSign f sgn) (R : Set S) :
    (P.level u 0).IsSign (fun y : R => f y) sgn where
  eq_one_or := h.eq_one_or
  eq_mul_relSign := h.eq_mul_relSign
  eventually_eq h1 h2 h3 := by
    have h4 := h.eventually_eq h1 h2 h3
    exact tendsto_subtype_prod.eventually h4

namespace HasSlices

open FurtherProofs.InstantonKnot (continuous_withCondition)

open FurtherProofs.InstantonKnot (eventually_isRegular exists_sum_withCondition_eq)

open FurtherProofs.InstantonKnot (isInvertible_withCondition_iff isRegular_of_comp)

open FurtherProofs.InstantonKnot (isRegular_of_isInvertible_prod withCondition)

variable {K : Set (Λ × (M → V))} (h : P.HasSlices W K G f)
include h

omit [I.Boundaryless] in
theorem mem_solutions (y : S) : f y ∈ P.solutions K := h.range_eq ▸ mem_range_self y

omit [I.Boundaryless] in
theorem fst_smul (g : G) (y : S) : (f (g • y)).1 = (f y).1 :=
  ((h.exists_smul_eq_iff (y := y)).1 ⟨g, rfl⟩).1.symm

omit [I.Boundaryless] in
theorem exists_smul_eq {y y' : S} (h' : f y = f y') : ∃ g : G, g • y = y' :=
  h.exists_smul_eq_iff.2 ⟨congrArg Prod.fst h', h' ▸ 𝒯.equivalence.refl _⟩

omit [I.Boundaryless] in
theorem condition_smul (hu : 𝒯.IsCondition u) (g : G) (y : S) :
    u (f (g • y)).1 (f (g • y)).2 = u (f y).1 (f y).2 := by
  obtain ⟨h1, h2⟩ := (h.exists_smul_eq_iff (y := y) (y' := g • y)).1 ⟨g, rfl⟩
  rw [← h1, hu.eq_of_isGaugeEquivalent _ (h.mem_solutions y).1.isField h2]

omit [I.Boundaryless] in
/-- **A condition is continuous** on the space of solutions. -/
theorem continuous_condition (hu : 𝒯.IsCondition u) : Continuous fun y => u (f y).1 (f y).2 := by
  refine continuous_iff_continuousAt.2 fun z N hN => ?_
  obtain ⟨Ψ, U, hz⟩ := h.exists_isSlice z
  obtain ⟨c, hc, hcu⟩ := hu.exists_contDiff (h.mem_solutions z).1.isField
  have h1 : Tendsto (fun x : Λ × X => c (((f z).1, 0) + (x.1, W.variation x.2))) (𝓝 0)
      (𝓝 (u (f z).1 (f z).2)) := by
    have h2 : Continuous fun x : Λ × X => c (((f z).1, 0) + (x.1, W.variation x.2)) :=
      hc.continuous.comp (by fun_prop)
    have h3 := h2.tendsto 0
    rw [Prod.fst_zero, Prod.snd_zero, map_zero] at h3
    rwa [(Theory.isTranslate_zero (f z)).apply_eq hcu]
  refine (hz.eventually_exists _ (h1 hN)).mono fun y ⟨x, hx, _, g, hg⟩ => ?_
  show u (f y).1 (f y).2 ∈ N
  rw [← h.condition_smul hu g, hg.apply_eq hcu]
  exact hx

omit [I.Boundaryless] in
/-- A part of the solutions which contains all solutions near each of its points. -/
theorem restrict (R : SubMulAction G S) (hR : ∀ z ∈ R, ∀ Ψ U, P.IsSlice W G f z Ψ U →
      ∀ᶠ x in 𝓝 0, Ψ x = 0 → ∀ y, 𝒯.IsTranslate (f z) (x.1, W.variation x.2) (f y) → y ∈ R) :
    P.HasSlices W (range fun y : R => f y) G fun y : R => f y where
  range_eq := by
    refine Subset.antisymm ?_ fun z hz => hz.2
    rintro _ ⟨y, rfl⟩
    exact ⟨(h.mem_solutions y).1, y, rfl⟩
  exists_smul_eq_iff {y y'} := by
    rw [← h.exists_smul_eq_iff]
    exact exists_congr fun g => Subtype.ext_iff
  exists_isSlice z := by
    obtain ⟨Ψ, U, hz⟩ := h.exists_isSlice z
    exact ⟨Ψ, hz.restrict R z.2 (hR z z.2 Ψ U hz)⟩

omit [I.Boundaryless] in
/-- The linearised problems with a condition. -/
theorem exists_isLinearization (hu : 𝒯.IsCondition u) : ∃ l : S → Λ × 𝒯.bundle.jets →L[ℝ] ℝ,
    ∀ y a, (P.level u a).IsLinearization (f y) (withCondition (P.linearization (f y)) (l y)) := by
  choose c hc hcu using fun z => hu.exists_contDiff (h.mem_solutions z).1.isField
  refine ⟨fun z => fderiv ℝ (c z) ((f z).1, 0), fun y a => ?_⟩
  obtain ⟨Ψ, U, hy⟩ := h.exists_isSlice y
  exact hy.isLinearization.level (hcu y) ((hc y).differentiable two_ne_zero _) a

omit [I.Boundaryless] in
/-- **The number of solutions on a level** as a sum over representatives. -/
theorem number_eq_sum (hu : 𝒯.IsCondition u)
    (hG : ∀ g : G, ∃ a b r, (P.level u 0).IsEquivariant W f sgn g a b r) {e : ℝ}
    (he : ∀ z ∈ (P.level u e).solutions K, (P.level u e).IsRegular z) {R : Finset S}
    (hR : ∀ r ∈ R, u (f r).1 (f r).2 = e)
    (hR' : ∀ y, u (f y).1 (f y).2 = e → ∃! r, r ∈ R ∧ ∃ g : G, g • y = r) :
    (P.level u e).number K sgn = ∑ r ∈ R, sgn (f r) ((P.level u 0).linearization (f r)) := by
  classical
  obtain ⟨l, hl⟩ := h.exists_isLinearization hu
  have hmem {z} (hz : z ∈ (P.level u e).solutions K) : ∃ y, f y = z ∧ u (f y).1 (f y).2 = e := by
    obtain ⟨h1, h2⟩ := mem_solutions_level.1 hz
    rw [← h.range_eq] at h1
    obtain ⟨y, rfl⟩ := h1
    exact ⟨y, rfl, h2⟩
  have hmem' {r} (hr : r ∈ R) : f r ∈ (P.level u e).solutions K :=
    mem_solutions_level.2 ⟨h.mem_solutions r, hR r hr⟩
  have hinj : InjOn f R := fun r hr r' hr' h' =>
    (hR' r (hR r hr)).unique ⟨hr, 1, one_smul G r⟩ ⟨hr', h.exists_smul_eq h'⟩
  rw [number, count_eq_sum (R := R.image f) (P.level u e) ?_ ?_ ?_, Finset.sum_image hinj]
  · exact Finset.sum_congr rfl fun r _ => by
      rw [(hl r e).linearization_eq, (hl r 0).linearization_eq]
  · intro z hz z' hz' h1 h2 _
    refine ⟨he z' hz', ?_⟩
    obtain ⟨y, rfl, -⟩ := hmem hz
    obtain ⟨y', rfl, -⟩ := hmem hz'
    obtain ⟨g, rfl⟩ := h.exists_smul_eq_iff.2 ⟨h1, h2⟩
    obtain ⟨L, hL, hi⟩ := he _ hz
    rw [← (hl y e).eq hL] at hi
    rw [(hl y e).linearization_eq, (hl _ e).linearization_eq]
    obtain ⟨a, b, r, h'⟩ := hG g
    exact (h'.sgn_eq (hl y 0) hi (fun _ => rfl) (h'.withCondition_apply (fun y => hl y 0) y)).symm
  · intro r hr
    obtain ⟨r, hr₁, rfl⟩ := Finset.mem_image.1 hr
    exact ⟨hmem' hr₁, he _ (hmem' hr₁)⟩
  · intro z hz _
    obtain ⟨y, rfl, hy⟩ := hmem hz
    obtain ⟨r, ⟨hr, hg⟩, hu'⟩ := hR' y hy
    obtain ⟨h1, h2⟩ := h.exists_smul_eq_iff.1 hg
    refine ⟨f r, ⟨Finset.mem_image_of_mem f hr, h1.symm, 𝒯.equivalence.symm h2⟩, ?_⟩
    rintro _ ⟨hr', h3, h4⟩
    obtain ⟨r', hr₁, rfl⟩ := Finset.mem_image.1 hr'
    rw [hu' r' ⟨hr₁, h.exists_smul_eq_iff.2 ⟨h3.symm, 𝒯.equivalence.symm h4⟩⟩]

end HasSlices

section Regular

variable [FiniteDimensional ℝ Λ] [CompleteSpace Φ] [SigmaCompactSpace M] [T2Space M]
  [IsIsometricSMul G S] [CompleteSpace X] [CompleteSpace Y] {K : Set (Λ × (M → V))}
  (h : P.HasSlices W K G f)
include h

omit [SigmaCompactSpace M] [T2Space M] [IsIsometricSMul G S] in
/-- A regular solution on a level of a condition is isolated modulo the group. -/
theorem HasSlices.eventually_exists_smul_eq (hu : 𝒯.IsCondition u) {a : ℝ} {z : S}
    (hz : u (f z).1 (f z).2 = a)
    (ha : ∀ z ∈ (P.level u a).solutions K, (P.level u a).IsRegular z) :
    ∀ᶠ y in 𝓝 z, u (f y).1 (f y).2 = u (f z).1 (f z).2 → ∃ g : G, g • z = y := by
  obtain ⟨Ψ, U, hΨ⟩ := h.exists_isSlice z
  obtain ⟨c, hc, hcu⟩ := hu.exists_contDiff (h.mem_solutions z).1.isField
  have hc1 : ContDiff ℝ 1 c := hc.of_le one_le_two
  obtain ⟨L, hL, hi⟩ := ha (f z) (mem_solutions_level.2 ⟨h.mem_solutions z, hz⟩)
  have h1 := hΨ.isLinearization.level hcu (hc1.differentiable one_ne_zero _) a
  rw [← h1.eq hL] at hi
  have h2 := isInvertible_withCondition_iff.1 hi
  obtain ⟨h3, h4⟩ := contDiff_add_comp hc1 ((ContinuousLinearMap.id ℝ Λ).prodMap W.variation)
    ((f z).1, 0) (u (f z).1 (f z).2)
  exact hΨ.eventually_exists_smul_eq (isTranslate_variation_zero W z)
    (fun x y y' h' h'' => h.exists_smul_eq (h'.eq h'')) (h.condition_smul hu) h3
    (fun x y h' => congrArg (· - _) (h'.apply_eq hcu))
    (h4 ▸ hΨ.isPart.isInvertible (isRegular_of_isInvertible_prod h2) h2)

omit [SigmaCompactSpace M] [T2Space M] in
/-- **The signed numbers of classes on two levels of a condition agree**, if the problem is regular
without the condition. -/
theorem HasSlices.exists_sum_sgn_eq (hu : 𝒯.IsCondition u) (hsgn : (P.level u 0).IsSign f sgn)
    (hG : ∀ g : G, ∃ a b r, (P.level u 0).IsEquivariant W f sgn g a b r)
    (hreg : ∀ y, Invariance.IsRegular (P.linearization (f y))) {a b : ℝ} (hab : a < b)
    (hcompact : ∀ y : ℕ → S, (∀ n, u (f (y n)).1 (f (y n)).2 ∈ Icc a b) →
      ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
        StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (hend : ∀ y, u (f y).1 (f y).2 = a ∨ u (f y).1 (f y).2 = b → (P.level u 0).IsRegular (f y)) :
    ∃ Ra Rb : Finset S, ((∀ r ∈ Ra, u (f r).1 (f r).2 = a) ∧ ∀ y, u (f y).1 (f y).2 = a →
        ∃! r, r ∈ Ra ∧ ∃ g : G, g • y = r) ∧
      ((∀ r ∈ Rb, u (f r).1 (f r).2 = b) ∧ ∀ y, u (f y).1 (f y).2 = b →
        ∃! r, r ∈ Rb ∧ ∃ g : G, g • y = r) ∧
      ∑ r ∈ Ra, sgn (f r) ((P.level u 0).linearization (f r)) =
        ∑ r ∈ Rb, sgn (f r) ((P.level u 0).linearization (f r)) := by
  choose Ψ U hU using h.exists_isSlice
  choose c hc hcu using fun z => hu.exists_contDiff (h.mem_solutions z).1.isField
  have hc1 z : ContDiff ℝ 1 (c z) := (hc z).of_le one_le_two
  have hQ z : (P.level u 0).IsLinearization (f z)
      (withCondition (P.linearization (f z)) (fderiv ℝ (c z) ((f z).1, 0))) :=
    (hU z).isLinearization.level (hcu z) ((hc1 z).differentiable one_ne_zero _) 0
  simp only [fun z => (hQ z).linearization_eq]
  let i : Λ × X →L[ℝ] Λ × 𝒯.bundle.jets := (ContinuousLinearMap.id ℝ Λ).prodMap W.variation
  have hi {p : Λ × 𝒯.bundle.jets → Prop} (hp : ∀ᶠ x in 𝓝 0, p x) :
      ∀ᶠ x : Λ × X in 𝓝 0, p (i x) := by
    have h1 := i.continuous.tendsto 0
    rw [map_zero] at h1
    exact h1.eventually hp
  refine exists_sum_withCondition_eq (s := fun z => sgn (f z))
    (L := fun z => P.linearization (f z)) (l := fun z => fderiv ℝ (c z) ((f z).1, 0))
    (t := fun z x y => 𝒯.IsTranslate (f z) (x.1, W.variation x.2) (f y))
    (v := fun y => W.embedding (f y).1 ∘L 𝒯.bundle.jetValue)
    (δ := fun y y' => W.embedding (f y).1 (𝒯.difference (f y).2 (f y').2))
    (w := fun y => (f y).1) (τ := fun y => u (f y).1 (f y).2)
    (κ := fun z x => c z (((f z).1, 0) + i x) - u (f z).1 (f z).2)
    (fun z => (W.injective_embedding _).comp 𝒯.bundle.injective_jetValue) hreg ?_ ?_
    (fun z => (hU z).toIsTranslateChart) (fun z => ?_)
    (fun z x y y' h' h'' => h.exists_smul_eq (h'.eq h'')) (fun z => (hU z).isPart)
    (fun z => (contDiff_add_comp (hc1 z) i _ _).1) (fun z => (contDiff_add_comp (hc1 z) i _ _).2)
    (fun z x y h' => congrArg (· - _) (h'.apply_eq (hcu z)))
    (fun z x y x' y' h' h'' => ⟨?_, ?_⟩)
    (fun z N hN => (hU z).eventually_linearization_mem N hN)
    (fun z N hN => (hi (eventually_fderiv_mem hc1 hcu hN)).mono fun x hx _ => hx)
    (fun z N hN => ?_)
    (fun z m hm => (hU z).eventually_sgn_eq hsgn hQ hm) h.fst_smul (fun g => ?_) ?_
    (h.continuous_condition hu) (h.condition_smul hu) hab hcompact ?_
  · exact fun z l hl => hsgn.eq_one_or (hQ z) (isInvertible_withCondition_iff.2 hl) fun _ => rfl
  · exact fun z l m hl hm => hsgn.eq_mul_relSign (hQ z) (isInvertible_withCondition_iff.2 hl)
      (isInvertible_withCondition_iff.2 hm) (fun _ => rfl) fun _ => rfl
  · exact isTranslate_variation_zero W z
  · rw [h'.fst_eq, h''.fst_eq, add_sub_add_left_eq_sub, Prod.fst_sub]
  · exact congrArg (W.embedding _) ((h'.difference_eq h'').trans
      (congrArg 𝒯.bundle.jetValue (map_sub W.variation _ _).symm))
  · filter_upwards [eventually_comp_mem W.continuous_embedding 𝒯.bundle.jetValue (f z).1 hN]
      with x hx _ y hy
    rwa [hy.fst_eq]
  · exact (hG g).imp fun a => Exists.imp fun b => Exists.imp fun r h' =>
      ⟨fun y => h'.embedding_jetValue (h.fst_smul g y),
        fun y => h'.embedding_difference (h.fst_smul g y) y, h'.withCondition_apply hQ,
        fun y A A' hA hA' h'' => h'.sgn_eq (hQ y) hA hA' h''⟩
  · intro z k hk e he
    simp only [← map_sub]
    exact (hU z).eventually_inner_le k hk e he
  · intro z hz
    obtain ⟨L', hL', hi⟩ := hend z hz
    rwa [← (hQ z).eq hL'] at hi

omit [I.Boundaryless] [CompleteSpace Φ] [FiniteDimensional ℝ Λ] [IsIsometricSMul G S]
  [SigmaCompactSpace M] [T2Space M] [CompleteSpace X] [CompleteSpace Y] in
/-- Gauge transformations carry regular linearised problems along. -/
theorem HasSlices.isRegular_smul (hu : 𝒯.IsCondition u)
    (hG : ∀ g : G, ∃ a b r, (P.level u 0).IsEquivariant W f sgn g a b r) (g : G) {y : S}
    (hy : Invariance.IsRegular (P.linearization (f y))) :
    Invariance.IsRegular (P.linearization (f (g • y))) := by
  obtain ⟨l, hl⟩ := h.exists_isLinearization hu
  obtain ⟨a, b, r, h'⟩ := hG g
  refine isRegular_of_comp hy
    (A := ((ContinuousLinearEquiv.refl ℝ Λ).prodCongr a).toContinuousLinearMap)
    ContinuousLinearMap.isInvertible_equiv
    (B := (b.toContinuousLinearEquiv.prodCongr (.refl ℝ Φ)).toContinuousLinearMap)
    ContinuousLinearMap.isInvertible_equiv fun x => ?_
  have h1 := h'.withCondition_apply (fun y => hl y 0) y x.1 x.2
  have h2 : (P.linearization (f (g • y)) (x.1, a x.2)).1 = b (P.linearization (f y) x).1 :=
    congrArg Prod.fst h1
  have h3 : (P.linearization (f (g • y)) (x.1, a x.2)).2 = (P.linearization (f y) x).2 :=
    congrArg (fun p => p.2.1) h1
  exact Prod.ext h2 h3

omit [SigmaCompactSpace M] [T2Space M] [IsIsometricSMul G S] in
/-- **Finitely many solutions on a level.**  The classes of the solutions at which the condition `u`
has the value `a` are finite in number, if they are regular and compact modulo the group. -/
theorem HasSlices.finite_quotient_level (hu : 𝒯.IsCondition u) {a : ℝ}
    (hcompact : ∀ y : ℕ → S, (∀ n, u (f (y n)).1 (f (y n)).2 = a) →
      ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
        StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (ha : ∀ z ∈ (P.level u a).solutions K, (P.level u a).IsRegular z) :
    Finite (Quotient ((P.level u a).setoid K)) := by
  obtain ⟨R, hR, hR'⟩ := PropertyP.Invariance.exists_finset_representatives (G := G)
    (τ := fun y => u (f y).1 (f y).2) (h.condition_smul hu) (h.continuous_condition hu) hcompact
    fun z hz => h.eventually_exists_smul_eq hu hz ha
  have hmem (r : R) : f r ∈ (P.level u a).solutions K :=
    mem_solutions_level.2 ⟨h.mem_solutions r, hR r r.2⟩
  refine Finite.of_surjective (fun r : R => (⟦⟨f r, hmem r⟩⟧ : Quotient _)) fun c => ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := Quotient.exists_rep c
  obtain ⟨h1, h2⟩ := mem_solutions_level.1 hz
  rw [← h.range_eq] at h1
  obtain ⟨y, rfl⟩ := h1
  obtain ⟨r, ⟨hr, hg⟩, -⟩ := hR' y h2
  obtain ⟨h3, h4⟩ := h.exists_smul_eq_iff.1 hg
  exact ⟨⟨r, hr⟩, Quotient.sound ⟨h3.symm, 𝒯.equivalence.symm h4⟩⟩

omit [SigmaCompactSpace M] [T2Space M] in
/-- **The numbers of solutions on two levels of a condition agree.**  The solutions over `[a, b]`
are compact modulo the group, and there the linearised problem without the condition is onto with a
kernel of dimension one. -/
theorem HasSlices.number_level_eq (hu : 𝒯.IsCondition u) (hsgn : (P.level u 0).IsSign f sgn)
    (hG : ∀ g : G, ∃ a b r, (P.level u 0).IsEquivariant W f sgn g a b r) {a b : ℝ} (hab : a ≤ b)
    (hreg : ∀ y, u (f y).1 (f y).2 ∈ Icc a b → Invariance.IsRegular (P.linearization (f y)))
    (hcompact : ∀ y : ℕ → S, (∀ n, u (f (y n)).1 (f (y n)).2 ∈ Icc a b) →
      ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
        StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (ha : ∀ z ∈ (P.level u a).solutions K, (P.level u a).IsRegular z)
    (hb : ∀ z ∈ (P.level u b).solutions K, (P.level u b).IsRegular z) :
    (P.level u a).number K sgn = (P.level u b).number K sgn := by
  rcases hab.eq_or_lt with rfl | hab
  · rfl
  -- the regular solutions
  let R : SubMulAction G S :=
    { carrier := {y | Invariance.IsRegular (P.linearization (f y))}
      smul_mem' := fun g y hy => h.isRegular_smul hu hG g hy }
  have hR (z) (hz : z ∈ R) (Ψ U) (h' : P.IsSlice W G f z Ψ U) : ∀ᶠ x in 𝓝 0, Ψ x = 0 → ∀ y,
      𝒯.IsTranslate (f z) (x.1, W.variation x.2) (f y) → y ∈ R :=
    h'.eventually_linearization_mem _ (eventually_isRegular hz)
  have : IsIsometricSMul G R := ⟨fun g y y' => edist_smul_left g (y : S) (y' : S)⟩
  have hend (e : ℝ) (he : ∀ z ∈ (P.level u e).solutions K, (P.level u e).IsRegular z) (y : S)
      (hy : u (f y).1 (f y).2 = e) : (P.level u 0).IsRegular (f y) := by
    obtain ⟨l, hl⟩ := h.exists_isLinearization hu
    obtain ⟨L, hL, hi⟩ := he (f y) (mem_solutions_level.2 ⟨h.mem_solutions y, hy⟩)
    exact ⟨_, hl y 0, (hl y e).eq hL ▸ hi⟩
  have hcompact' (y : ℕ → R) (hy : ∀ n, u (f (y n)).1 (f (y n)).2 ∈ Icc a b) :
      ∃ (z : R) (φ : ℕ → ℕ) (g : ℕ → G),
        StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z) := by
    obtain ⟨z, φ, g, hφ, hz⟩ := hcompact (fun n => y n) hy
    have h1 : u (f z).1 (f z).2 ∈ Icc a b :=
      isClosed_Icc.mem_of_tendsto (((h.continuous_condition hu).tendsto z).comp hz)
        (.of_forall fun n => by
          rw [Function.comp_apply, h.condition_smul hu]
          exact hy _)
    exact ⟨⟨z, hreg z h1⟩, φ, g, hφ, tendsto_subtype_rng.2 hz⟩
  obtain ⟨Ra, Rb, hRa, hRb, hsum⟩ := (h.restrict R hR).exists_sum_sgn_eq hu (hsgn.restrict R)
    (fun g => (hG g).imp fun a => Exists.imp fun b => Exists.imp fun r h' => h'.restrict R)
    (fun y => y.2) hab hcompact' fun y hy => hy.elim (hend a ha y) (hend b hb y)
  have hnum {e : ℝ} (he : ∀ z ∈ (P.level u e).solutions K, (P.level u e).IsRegular z)
      (heI : e ∈ Icc a b) {Re : Finset R} (hRe : (∀ r ∈ Re, u (f r).1 (f r).2 = e) ∧
        ∀ y : R, u (f y).1 (f y).2 = e → ∃! r, r ∈ Re ∧ ∃ g : G, g • y = r) :
      (P.level u e).number K sgn = ∑ r ∈ Re, sgn (f r) ((P.level u 0).linearization (f r)) := by
    rw [h.number_eq_sum hu hG he (R := Re.map (Function.Embedding.subtype _)) ?_ ?_, Finset.sum_map]
    · rfl
    · intro r hr
      obtain ⟨r, hr₁, rfl⟩ := Finset.mem_map.1 hr
      exact hRe.1 r hr₁
    · intro y hy
      obtain ⟨r, ⟨hr, g, hg⟩, hr'⟩ := hRe.2 ⟨y, hreg y (hy ▸ heI)⟩ hy
      refine ⟨r, ⟨Finset.mem_map_of_mem _ hr, g, congrArg Subtype.val hg⟩, ?_⟩
      rintro _ ⟨hs, g', hg'⟩
      obtain ⟨s, hs₁, rfl⟩ := Finset.mem_map.1 hs
      exact congrArg Subtype.val (hr' s ⟨hs₁, g', Subtype.ext hg'⟩)
  rw [hnum ha (left_mem_Icc.2 hab.le) hRa, hnum hb (right_mem_Icc.2 hab.le) hRb, hsum]

end Regular

end Problem

end FurtherProofs.Orbifold
