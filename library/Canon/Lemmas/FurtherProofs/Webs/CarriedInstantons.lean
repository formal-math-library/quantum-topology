/-
Instantons on cobordisms of webs under isomorphisms of marked bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceLifts
import Canon.Lemmas.FurtherProofs.Webs.CarriedEnds

/-!
# Instantons and isomorphisms of marked bundles

Isomorphic marked connections over a cobordism of webs, both of which tend to limits on the ends,
are both instantons or not, both regular or not, and have the same index.  If the isomorphism does
not depend on the time far out on the ends, then the second connection has limits as soon as the
first has.

## Main definition

* `InstantonWeb.CylinderCobordism.IsStaticIso`: isomorphisms which are constant in time far out.

## Main results

* `InstantonWeb.CylinderCobordism.isInstanton_of_isIso`: isomorphic connections with limits.
* `InstantonWeb.CylinderCobordism.IsStaticIso.isInstanton`,
  `InstantonWeb.CylinderCobordism.IsStaticIso.hasIndex`: static isomorphisms.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis GaugeAnalysis.BifoldConnection FurtherProofs.Orbifold.Official
open FarTopology.Excision.FrameHolonomy (isBundleIso_star mul_star_of_isRotation)

noncomputable section

namespace InstantonWeb

section Index

variable {V W V' W' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup V'] [Module ℝ V'] [AddCommGroup W'] [Module ℝ W']

/-- A linear equation on the sets `𝒱` and `𝒲` has the index `d`. -/
private def HasLinearIndex (𝒱 : Set V) (𝒲 : Set W) (R : V → W → Prop) (d : ℤ) : Prop :=
  ∃ (k m : ℕ) (u : Fin k → V) (z : Fin m → W), (k : ℤ) - m = d ∧ LinearIndependent ℝ u ∧
    (∀ j, u j ∈ 𝒱 ∧ R (u j) 0) ∧ (∀ r ∈ 𝒱, R r 0 → r ∈ Submodule.span ℝ (range u)) ∧
      (∀ j, z j ∈ 𝒲) ∧ ∀ y ∈ 𝒲, ∃! c : Fin m → ℝ, ∃ r ∈ 𝒱, R r (y - ∑ j, c j • z j)

/-- Isomorphic equations have the same index. -/
private theorem HasLinearIndex.map {𝒱 : Set V} {𝒲 : Set W} {R : V → W → Prop} {𝒱' : Set V'}
    {𝒲' : Set W'} {R' : V' → W' → Prop} {d : ℤ} (h : HasLinearIndex 𝒱 𝒲 R d) (φ : V →ₗ[ℝ] V')
    (φ' : V' →ₗ[ℝ] V) (ψ : W →ₗ[ℝ] W') (ψ' : W' →ₗ[ℝ] W)
    (h1 : ∀ v ∈ 𝒱, φ v ∈ 𝒱' ∧ φ' (φ v) = v ∧ ∀ w, R v w → R' (φ v) (ψ w))
    (h2 : ∀ v ∈ 𝒱', φ' v ∈ 𝒱 ∧ φ (φ' v) = v ∧ ∀ w, R' v w → R (φ' v) (ψ' w))
    (h3 : ∀ w ∈ 𝒲, ψ w ∈ 𝒲' ∧ ψ' (ψ w) = w) (h4 : ∀ w ∈ 𝒲', ψ' w ∈ 𝒲 ∧ ψ (ψ' w) = w) :
    HasLinearIndex 𝒱' 𝒲' R' d := by
  obtain ⟨k, m, u, z, hd, hu, hu0, hs, hz, hy⟩ := h
  refine ⟨k, m, φ ∘ u, ψ ∘ z, hd, ?_, fun j => ⟨(h1 _ (hu0 j).1).1, ?_⟩, fun r hr h0 => ?_,
    fun j => (h3 _ (hz j)).1, fun y hyW => ?_⟩
  · exact .of_comp φ' ((funext fun j => (h1 _ (hu0 j).1).2.1 : φ' ∘ φ ∘ u = u).symm ▸ hu)
  · exact ψ.map_zero ▸ (h1 _ (hu0 j).1).2.2 0 (hu0 j).2
  · have h5 := Submodule.mem_map_of_mem (f := φ)
      (hs _ (h2 r hr).1 (ψ'.map_zero ▸ (h2 r hr).2.2 0 h0))
    rwa [(h2 r hr).2.1, Submodule.map_span, ← range_comp] at h5
  · refine (existsUnique_congr fun c => ⟨?_, ?_⟩).1 (hy _ (h4 y hyW).1)
    · rintro ⟨r, hr, h0⟩
      have h5 := (h1 r hr).2.2 _ h0
      simp only [map_sub, map_sum, map_smul, (h4 y hyW).2] at h5
      exact ⟨_, (h1 r hr).1, h5⟩
    · rintro ⟨r, hr, h0⟩
      have h5 := (h2 r hr).2.2 _ h0
      simp only [map_sub, map_sum, map_smul, Function.comp_apply, (h3 _ (hz _)).2] at h5
      exact ⟨_, (h2 r hr).1, h5⟩

end Index

section Forms

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A}

/-- Rotations of the frames act on one-forms. -/
private def turnOneForm (τ : FrameZeroForm A) : FrameOneForm A →ₗ[ℝ] FrameOneForm A where
  toFun := conjForm τ
  map_add' u v := by
    funext i x μ
    simp only [conjForm, Pi.add_apply, mul_add, add_mul]
  map_smul' a u := by
    funext i x μ
    simp only [conjForm, Pi.smul_apply, mul_smul_end3, smul_mul_end3, RingHom.id_apply]

/-- Rotations of the frames act on pairs of a section and a two-form. -/
private def turnValue (τ : FrameZeroForm A) :
    FrameZeroForm A × FrameTwoForm A →ₗ[ℝ] FrameZeroForm A × FrameTwoForm A where
  toFun v := (conjSection τ v.1, conjTwoForm τ v.2)
  map_add' u v := by
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => funext fun ν => ?_) <;>
    simp only [conjSection, conjTwoForm, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_mul]
  map_smul' a u := by
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => funext fun ν => ?_) <;>
    simp only [conjSection, conjTwoForm, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      mul_smul_end3, smul_mul_end3, RingHom.id_apply]

variable {τ : FrameZeroForm A} (hτ : ∀ i, ∀ x ∈ A.domain i, IsRotation (τ i x))
include hτ

/-- The inverse rotations. -/
private theorem star_mul_mul {i : A.Index} {x : Coord n} {a : End3} (h : x ∉ A.domain i → a = 0) :
    star (τ i x) * (τ i x * a * star (τ i x)) * star (star (τ i x)) = a := by
  by_cases hx : x ∈ A.domain i
  · have h1 := (hτ i x hx).1
    simp only [star_star, ← mul_assoc, h1, one_mul]
    rw [mul_assoc, h1, mul_one]
  · simp [h hx]

private theorem turnOneForm_turnOneForm {u : FrameOneForm A} (hu : P.IsOneForm u) :
    turnOneForm (fun i x => star (τ i x)) (turnOneForm τ u) = u :=
  funext fun i => funext fun x => funext fun μ =>
    star_mul_mul hτ fun hx => congrFun (hu.2.1 i x hx) μ

private theorem turnValue_turnValue {v : FrameZeroForm A × FrameTwoForm A} (h0 : P.IsZeroForm v.1)
    (h2 : P.IsTwoForm v.2) : turnValue (fun i x => star (τ i x)) (turnValue τ v) = v :=
  Prod.ext (funext fun i => funext fun x => star_mul_mul hτ (h0.2.1 i x))
    (funext fun i => funext fun x => funext fun μ => funext fun ν =>
      star_mul_mul hτ fun hx => congrFun (congrFun (h2.2.1 i x hx) μ) ν)

end Forms

/-- The slices of an isomorphism of marked connections are isomorphisms of marked bundles. -/
theorem ProductEnd.isCompatible_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S U w : Set M} {S₄ U₄ w₄ : Set (ℝ × M)}
    {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄} {A₃ : BifoldAtlas 3 I M S} {g : BifoldMetric A}
    {g₃ : BifoldMetric A₃} {T : Set ℝ} (e : ProductEnd g g₃ T) (hT : IsOpen T)
    {P P' : BifoldBundle A} {Q Q' : BifoldBundle A₃} (hP' : IsPullBack P' Q' T e.index)
    {L : SpinLift P (U₄ \ (S₄ ∪ w₄))} {L' : SpinLift P' (U₄ \ (S₄ ∪ w₄))}
    {l : SpinLift Q (U \ (S ∪ w))} {l' : SpinLift Q' (U \ (S ∪ w))}
    (hL : IsLiftPullBack L l T e.index) (hL' : IsLiftPullBack L' l' T e.index)
    {τ : FrameZeroForm A} (hτ : P.IsBundleIso P' τ) {t : ℝ} (ht : t ∈ T)
    (hU : {p | (t, p) ∈ U₄} = U ∧ {p | (t, p) ∈ w₄} = w)
    (h : L.IsCompatible L' (U₄ \ (S₄ ∪ w₄)) τ) :
    l.IsCompatible l' (U \ (S ∪ w)) fun i x => τ (e.index i) (timeCons t x) := by
  refine ((e.isPiece hT).isCompatible_slice_iff hP' hL hL' hτ ht (subset_inter subset_rfl
    subset_rfl)).2 (isCompatible_mono ?_ h)
  rintro _ ⟨⟨s, m⟩, ⟨hs, hm⟩, rfl⟩
  obtain rfl : s = t := hs
  rw [← hU.1, ← hU.2] at hm
  refine ⟨hm.1, fun h1 => hm.2 (h1.imp_left fun h1 => ?_)⟩
  obtain ⟨i, x, hx, rfl⟩ := A₃.exists_chart m
  exact (A₃.chart_mem_iff i x hx).2 fun h2 => (A.chart_mem_iff _ _ ((e.isPiece hT).timeCons_mem ht
    hx)).1 (((e.isPiece hT).chart_timeCons i ht hx).symm ▸ h1) ((e.isPiece hT).isFree_iff.2 h2)

namespace CylinderCobordism

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w S' U' w' : Set M}
  {A₃ : BifoldAtlas 3 I M S} {A₃' : BifoldAtlas 3 I M S'} {g₀ : BifoldMetric A₃}
  {π₀ : Perturbation A₃ U w} {g₁ : BifoldMetric A₃'} {π₁ : Perturbation A₃' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)} (X : CylinderCobordism g₀ π₀ g₁ π₁ S₄ U₄ w₄)

section Isomorphism

variable {X} {T T' : X.Triple} {τ : FrameZeroForm X.atlas} (h : X.HasLimits T)
  (h' : X.HasLimits T') (hτ : T.1.IsIso T'.1 τ)
include h h' hτ

/-- The obstructions. -/
private theorem turnValue_mem_obstructions {v : FrameZeroForm X.atlas × FrameTwoForm X.atlas}
    (hv : v ∈ X.obstructions T) : turnValue τ v ∈ X.obstructions T' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  refine ⟨isZeroForm_conjSection hτ.1 h1, isTwoForm_conjTwoForm hτ.1 h2, fun i z hz μ ν => ?_, ?_,
    ?_⟩
  · exact (selfDualPart_conj X.metric (fun _ _ => rfl) μ ν).trans
      (congrArg (τ i z * · * star (τ i z)) (h3 i z hz μ ν))
  · exact ProductEnd.isExpSmall_conjTwoForm isOpen_Iio (Iic_subset_Iio.2 (by norm_num)) hτ.1 hτ.2.1
      h.2.2.1 h'.2.2.1 h1.1 h2.1 h4
  · exact ProductEnd.isExpSmall_conjTwoForm isOpen_Ioi (Ici_subset_Ioi.2 (by norm_num)) hτ.1 hτ.2.1
      h.2.2.2 h'.2.2.2 h1.1 h2.1 h5

private theorem isCompatible_left (t : ℝ) (ht : t ∈ Iio 0) :
    T.2.1.spin.IsCompatible T'.2.1.spin (U \ (S ∪ w))
      fun i x => τ (X.left.index i) (timeCons t x) :=
  X.left.isCompatible_slice isOpen_Iio h'.2.2.1.1 ⟨h.2.2.1.2.1, h.2.2.1.2.2.1⟩
    ⟨h'.2.2.1.2.1, h'.2.2.1.2.2.1⟩ hτ.1 ht (X.marking_left t ht) hτ.2.2

private theorem isCompatible_right (t : ℝ) (ht : t ∈ Ioi 1) :
    T.2.2.spin.IsCompatible T'.2.2.spin (U' \ (S' ∪ w'))
      fun i x => τ (X.right.index i) (timeCons t x) :=
  X.right.isCompatible_slice isOpen_Ioi h'.2.2.2.1 ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
    ⟨h'.2.2.2.2.1, h'.2.2.2.2.2.1⟩ hτ.1 ht (X.marking_right t ht) hτ.2.2

variable [IsManifold I ∞ M] [T2Space M]

/-- The variations. -/
private theorem conjForm_mem_variations {u : FrameOneForm X.atlas} (hu : u ∈ X.variations T) :
    conjForm τ u ∈ X.variations T' ∧
      ∀ v, X.SolvesLinearized T u v → X.SolvesLinearized T' (conjForm τ u) (turnValue τ v) := by
  obtain ⟨h1, h2, h3⟩ := hu
  refine ⟨⟨isOneForm_conjForm hτ.1 h1, ?_, ?_⟩, fun v ⟨h4, h5, h6, h7⟩ =>
    ⟨fun i z hz => ?_, fun i z hz hz' μ ν => ?_, ?_, ?_⟩⟩
  · exact ProductEnd.isExpSmall_conjForm isOpen_Iio (Iic_subset_Iio.2 (by norm_num)) hτ.1 hτ.2.1
      h.2.2.1 h'.2.2.1 h1.1 h2
  · exact ProductEnd.isExpSmall_conjForm isOpen_Ioi (Ici_subset_Ioi.2 (by norm_num)) hτ.1 hτ.2.1
      h.2.2.2 h'.2.2.2 h1.1 h3
  · rw [covAdjoint_conjForm hτ.1 hz hτ.2.1 h1, h4 i z hz]
    rfl
  · rw [selfDualPart_conj X.metric (covCurl_conjForm hτ.1 hz hτ.2.1 h1), h5 i z hz hz']
    rfl
  · exact h6.of_carries isOpen_Iio h.2.2.1.1 h'.2.2.1.1 hτ.1 hτ.2.1 (isCompatible_left h h' hτ) h1
  · exact h7.of_carries isOpen_Ioi h.2.2.2.1 h'.2.2.2.1 hτ.1 hτ.2.1 (isCompatible_right h h' hτ) h1

omit h h' hτ [IsManifold I ∞ M] [T2Space M] in
/-- The index as that of a linear equation. -/
private theorem hasIndex_iff {d : ℤ} : X.HasIndex T d ↔ X.HasLimits T ∧
    HasLinearIndex (X.variations T) (X.obstructions T) (X.SolvesLinearized T) d := by
  unfold HasIndex HasLinearIndex
  rfl

variable (X) in
/-- **Isomorphic connections with limits** are both instantons or not, both regular or not, and
they have the same index. -/
theorem isInstanton_of_isIso : (X.IsInstanton T → X.IsInstanton T') ∧
    (X.IsRegular T → X.IsRegular T') ∧ ∀ d, X.HasIndex T d → X.HasIndex T' d := by
  have hσ := isIso_symm hτ
  have h1 (u) (hu : u ∈ X.variations T') :
      turnOneForm τ (turnOneForm (fun i x => star (τ i x)) u) = u := by
    simpa only [star_star] using turnOneForm_turnOneForm hσ.1.2.1 hu.1
  have h2 (v) (hv : v ∈ X.obstructions T') :
      turnValue τ (turnValue (fun i x => star (τ i x)) v) = v := by
    simpa only [star_star] using turnValue_turnValue hσ.1.2.1 hv.1 hv.2.1
  refine ⟨fun hT => ?_, fun hT v hv => ?_, fun d hT => hasIndex_iff.2 ⟨h', ?_⟩⟩
  · obtain ⟨-, -, -, -, h5, h6, h7⟩ := hT
    refine ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2, fun i z hz hz' μ ν => ?_,
      h6.of_carries isOpen_Iio h.2.2.1.1 h'.2.2.1.1 hτ.1 hτ.2.1 (isCompatible_left h h' hτ),
      h7.of_carries isOpen_Ioi h.2.2.2.1 h'.2.2.2.1 hτ.1 hτ.2.1 (isCompatible_right h h' hτ)⟩
    rw [selfDualPart_conj X.metric (curvature_eq_conj hτ.1 hz hτ.2.1 T.1.isConnection
      T'.1.isConnection), h5 i z hz hz', mul_zero, zero_mul]
  · obtain ⟨u, hu, hv'⟩ := hT _ (turnValue_mem_obstructions h' h hσ hv)
    exact ⟨_, (conjForm_mem_variations h h' hτ hu).1,
      h2 v hv ▸ (conjForm_mem_variations h h' hτ hu).2 _ hv'⟩
  · exact (hasIndex_iff.1 hT).2.map (turnOneForm τ) (turnOneForm fun i x => star (τ i x))
      (turnValue τ) (turnValue fun i x => star (τ i x))
      (fun u hu => ⟨(conjForm_mem_variations h h' hτ hu).1, turnOneForm_turnOneForm hτ.1.2.1 hu.1,
        (conjForm_mem_variations h h' hτ hu).2⟩)
      (fun u hu => ⟨(conjForm_mem_variations h' h hσ hu).1, h1 u hu,
        (conjForm_mem_variations h' h hσ hu).2⟩)
      (fun v hv => ⟨turnValue_mem_obstructions h h' hτ hv,
        turnValue_turnValue hτ.1.2.1 hv.1 hv.2.1⟩)
      fun v hv => ⟨turnValue_mem_obstructions h' h hσ hv, h2 v hv⟩

end Isomorphism

/-- On the ends the marked bundle of the first connection is the pull-back of those of its
limits. -/
structure IsOverEnds (T : X.Triple) : Prop where
  left : IsPullBack T.1.bundle T.2.1.bundle (Iio 0) X.left.index
  left_spin : IsLiftPullBack T.1.spin T.2.1.spin (Iio 0) X.left.index
  right : IsPullBack T.1.bundle T.2.2.bundle (Ioi 1) X.right.index
  right_spin : IsLiftPullBack T.1.spin T.2.2.spin (Ioi 1) X.right.index

/-- The isomorphism `τ` of the first connections is static: far out on the ends it is `σ` and `σ'`,
isomorphisms of the limits. -/
structure IsStaticIso (T T' : X.Triple) (τ : FrameZeroForm X.atlas) (σ : FrameZeroForm A₃)
    (σ' : FrameZeroForm A₃') : Prop where
  isOverEnds : X.IsOverEnds T
  isOverEnds' : X.IsOverEnds T'
  isIso : T.1.IsIso T'.1 τ
  isIso_left : T.2.1.IsIso T'.2.1 σ
  isIso_right : T.2.2.IsIso T'.2.2 σ'
  left_eq : ∀ t ∈ Iio (-1 / 2 : ℝ), ∀ i, ∀ x ∈ A₃.domain i,
    τ (X.left.index i) (timeCons t x) = σ i x
  right_eq : ∀ t ∈ Ioi (3 / 2 : ℝ), ∀ i, ∀ x ∈ A₃'.domain i,
    τ (X.right.index i) (timeCons t x) = σ' i x

namespace IsStaticIso

variable {X} {T T' : X.Triple} {τ : FrameZeroForm X.atlas} {σ : FrameZeroForm A₃}
  {σ' : FrameZeroForm A₃'} (h : X.IsStaticIso T T' τ σ σ')
include h

/-- The inverse isomorphism. -/
theorem symm : X.IsStaticIso T' T (fun i x => star (τ i x)) (fun i x => star (σ i x))
    fun i x => star (σ' i x) :=
  ⟨h.isOverEnds', h.isOverEnds, isIso_symm h.isIso, isIso_symm h.isIso_left,
    isIso_symm h.isIso_right, fun t ht i x hx => congrArg star (h.left_eq t ht i x hx),
    fun t ht i x hx => congrArg star (h.right_eq t ht i x hx)⟩

variable [IsManifold I ∞ M] [T2Space M]

/-- The limits. -/
theorem hasLimits (hT : X.HasLimits T) : X.HasLimits T' := by
  obtain ⟨h1, h2, h3, h4⟩ := hT
  refine ⟨?_, ?_, ⟨h.isOverEnds'.left, h.isOverEnds'.left_spin.1, h.isOverEnds'.left_spin.2, ?_⟩,
    ⟨h.isOverEnds'.right, h.isOverEnds'.right_spin.1, h.isOverEnds'.right_spin.2, ?_⟩⟩
  · exact (keeps_of_isCompatible h.isIso_left.1 h.isIso_left.2.2).mem_criticalSet h.isIso_left.1
      T'.2.1.isConnection h.isIso_left.2.1 h1
  · exact (keeps_of_isCompatible h.isIso_right.1 h.isIso_right.2.2).mem_criticalSet h.isIso_right.1
      T'.2.2.isConnection h.isIso_right.2.1 h2
  · exact X.left.isExpSmall_sub_of_carries isOpen_Iio h.isIso_left.1.1 isOpen_Iio
      (Iio_subset_Iio (by norm_num)) (Iic_subset_Iio.2 (by norm_num)) h.left_eq h.isIso.1
        h.isIso.2.1 h.isIso_left.2.1 h3.2.2.2
  · exact X.right.isExpSmall_sub_of_carries isOpen_Ioi h.isIso_right.1.1 isOpen_Ioi
      (Ioi_subset_Ioi (by norm_num)) (Ici_subset_Ioi.2 (by norm_num)) h.right_eq h.isIso.1
        h.isIso.2.1 h.isIso_right.2.1 h4.2.2.2

/-- **Instantons** under static isomorphisms. -/
theorem isInstanton (hT : X.IsInstanton T) : X.IsInstanton T' :=
  have h1 : X.HasLimits T := ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1⟩
  (X.isInstanton_of_isIso h1 (h.hasLimits h1) h.isIso).1 hT

/-- **The index** under static isomorphisms. -/
theorem hasIndex {d : ℤ} (hT : X.HasIndex T d) : X.HasIndex T' d :=
  (X.isInstanton_of_isIso hT.1 (h.hasLimits hT.1) h.isIso).2.2 d hT

end IsStaticIso

end CylinderCobordism

end InstantonWeb
