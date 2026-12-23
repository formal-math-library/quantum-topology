/-
Paths of almost complex structures between two given ones, for a moving reference structure.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.FollowPaths

/-!
# Blended paths

Let `J₀` and `B` be paths of almost complex structures close to the reference paths `I₀` and `I₁`,
and let `I` be another reference path.  With `N = (1 - c) (J₀ - I₀) + c (B - I₁) + 2 I` the path
`N I N⁻¹` consists of almost complex structures.  It is `J₀` for `c = 0` and `I = I₀`, it is `B` for
`c = 1` and `I = I₁`, and it is `I` wherever `J₀ = I₀` and `B = I₁`.  If `B` tends to `J₀` and the
reference paths tend to `I₀`, the blended path tends to `J₀`, for all `c` in `[0, 1]` at once.

## Main definitions

* `blendPath`: the path.

## Main results

* `IsSmoothLimit.smul_of_bounded`: multiples with bounded factors of functions that tend to zero.
* `endAt_blendPath_mul_self`: it consists of almost complex structures.
* `contDiffOn_coefficients_blendPath`: it depends smoothly on parameters.
* `eventually_isUnit_blendSum`, `tendsto_blendPath`: the limit.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis

noncomputable section

namespace FurtherTheory.FloerNaturality

section Limit

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {l : Filter ι} {s : Set E}

/-- Functions that tend to zero still do so after they are multiplied by bounded numbers. -/
theorem IsSmoothLimit.smul_of_bounded (hs : UniqueDiffOn ℝ s) {f : ι → E → F}
    (hf : IsSmoothLimit l s f 0) {c : ι → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C) :
    IsSmoothLimit l s (fun i x => c i • f i x) 0 := by
  have h0 : ∀ j x, iteratedFDerivWithin ℝ j (0 : E → F) s x = 0 := fun j x => by
    rw [iteratedFDerivWithin_zero]
    rfl
  refine ⟨fun i => contDiffOn_const.smul (hf.contDiffOn i), hf.contDiffOn_limit, fun x hx j => ?_⟩
  have h := hf.tendsto_deriv x hx j
  rw [h0] at h ⊢
  refine squeeze_zero_norm' ?_ (by simpa using h.norm.const_mul C)
  filter_upwards [tendsto_snd.eventually eventually_mem_nhdsWithin] with p hp
  rw [show (fun y => c p.1 • f p.1 y) = c p.1 • f p.1 from rfl,
    iteratedFDerivWithin_const_smul_apply (((hf.contDiffOn p.1) p.2 hp).of_le
      (by exact_mod_cast le_top)) hs hp, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)

end Limit

section Algebra

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- The element `(1 - c) (J₀ - I₀) + c (B - I₁)`. -/
def blendDiff (c : ℝ) (J₀ I₀ B I₁ : R) : R :=
  (1 - c) • (J₀ - I₀) + c • (B - I₁)

/-- With `N = (1 - c) (J₀ - I₀) + c (B - I₁) + 2 I`, the element `N I N⁻¹`. -/
def blendStructure (c : ℝ) (J₀ I₀ B I₁ I : R) : R :=
  deformStructure (blendDiff c J₀ I₀ B I₁) 0 I

variable {c : ℝ} {J₀ I₀ B I₁ I : R}

theorem blendStructure_zero (hJ : J₀ * J₀ = -1) (hI : I₀ * I₀ = -1) (hN : IsUnit (J₀ + I₀)) :
    blendStructure 0 J₀ I₀ B I₁ I₀ = J₀ := by
  have h := deformStructure_self hJ hI hN
  rw [deformStructure] at h
  rw [blendStructure, deformStructure, blendDiff]
  simpa using h

theorem blendStructure_one (hB : B * B = -1) (hI : I₁ * I₁ = -1) (hN : IsUnit (B + I₁)) :
    blendStructure 1 J₀ I₀ B I₁ I₁ = B := by
  have h := deformStructure_self hB hI hN
  rw [deformStructure] at h
  rw [blendStructure, deformStructure, blendDiff]
  simpa using h

theorem blendStructure_of_eq (hJ : J₀ = I₀) (hB : B = I₁) (hI : IsUnit (I + I)) :
    blendStructure c J₀ I₀ B I₁ I = I := by
  subst hJ hB
  have h0 : blendDiff c J₀ J₀ B B = 0 := by simp [blendDiff]
  rw [blendStructure, h0]
  exact deformStructure_of_eq rfl (by simpa using hI)

theorem blendDiff_conj (u : Rˣ) : blendDiff c ((u : R) * J₀ * ↑u⁻¹) (↑u * I₀ * ↑u⁻¹)
    (↑u * B * ↑u⁻¹) (↑u * I₁ * ↑u⁻¹) = ↑u * blendDiff c J₀ I₀ B I₁ * ↑u⁻¹ := by
  simp only [blendDiff, ← sub_mul, ← mul_sub, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

theorem blendStructure_conj (u : Rˣ) : blendStructure c ((u : R) * J₀ * ↑u⁻¹) (↑u * I₀ * ↑u⁻¹)
    (↑u * B * ↑u⁻¹) (↑u * I₁ * ↑u⁻¹) (↑u * I * ↑u⁻¹) =
      ↑u * blendStructure c J₀ I₀ B I₁ I * ↑u⁻¹ := by
  rw [blendStructure, blendDiff_conj, blendStructure, ← deformStructure_conj, mul_zero, zero_mul]

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The endomorphism `N = (1 - c) (J₀ - I₀) + c (B - I₁) + 2 I` that has to be invertible. -/
def blendSum (c : ℝ) (J₀ I₀ B I₁ I : EndomorphismPath 𝓘(ℝ, E) X) : EndomorphismPath 𝓘(ℝ, E) X :=
  fun s x => (blendDiff c (endAt J₀ s x) (endAt I₀ s x) (endAt B s x) (endAt I₁ s x) +
    (endAt I s x + endAt I s x) : E →L[ℝ] E)

/-- The path `N I N⁻¹` for `N = (1 - c) (J₀ - I₀) + c (B - I₁) + 2 I`. -/
def blendPath (c : ℝ) (J₀ I₀ B I₁ I : EndomorphismPath 𝓘(ℝ, E) X) : EndomorphismPath 𝓘(ℝ, E) X :=
  fun s x => (blendStructure c (endAt J₀ s x) (endAt I₀ s x) (endAt B s x) (endAt I₁ s x)
    (endAt I s x) : E →L[ℝ] E)

variable {c : ℝ} {J₀ I₀ B I₁ I : EndomorphismPath 𝓘(ℝ, E) X}

/-- The blended path squares to `-1`. -/
theorem endAt_blendPath_mul_self {s : ℝ} {x : X} (hI : endAt I s x * endAt I s x = -1)
    (hN : IsUnit (endAt (blendSum c J₀ I₀ B I₁ I) s x)) :
    endAt (blendPath c J₀ I₀ B I₁ I) s x * endAt (blendPath c J₀ I₀ B I₁ I) s x = -1 :=
  deformStructure_mul_self hI (by rwa [sub_zero])

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The coefficients of the sum. -/
theorem coefficients_blendSum (x₀ : X) {q : ℝ × E} (hq : q.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    coefficients (blendSum c J₀ I₀ B I₁ I) x₀ q = blendDiff c (coefficients J₀ x₀ q)
      (coefficients I₀ x₀ q) (coefficients B x₀ q) (coefficients I₁ x₀ q) +
        (coefficients I x₀ q + coefficients I x₀ q) := by
  obtain ⟨s, y⟩ := q
  obtain ⟨u, hu⟩ := exists_units_coefficients_eq (X := X) x₀ (y := y) hq
  rw [hu (blendSum c J₀ I₀ B I₁ I) s, hu J₀ s, hu I₀ s, hu B s, hu I₁ s, hu I s, blendDiff_conj,
    ← add_mul, ← mul_add, ← add_mul, ← mul_add]
  rfl

/-- The coefficients of the blended path. -/
theorem coefficients_blendPath (x₀ : X) {q : ℝ × E} (hq : q.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    coefficients (blendPath c J₀ I₀ B I₁ I) x₀ q =
      blendStructure c (coefficients J₀ x₀ q) (coefficients I₀ x₀ q) (coefficients B x₀ q)
        (coefficients I₁ x₀ q) (coefficients I x₀ q) := by
  obtain ⟨s, y⟩ := q
  obtain ⟨u, hu⟩ := exists_units_coefficients_eq (X := X) x₀ (y := y) hq
  rw [hu (blendPath c J₀ I₀ B I₁ I) s, hu J₀ s, hu I₀ s, hu B s, hu I₁ s, hu I s,
    blendStructure_conj]
  rfl

/-- The coefficients of a path are invertible where the path is. -/
theorem isUnit_coefficients {N : EndomorphismPath 𝓘(ℝ, E) X} {x₀ : X} {q : ℝ × E}
    (hq : q.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) : IsUnit (coefficients N x₀ q) ↔
      IsUnit (endAt N q.1 ((extChartAt 𝓘(ℝ, E) x₀).symm q.2)) := by
  obtain ⟨s, y⟩ := q
  obtain ⟨u, hu⟩ := exists_units_coefficients_eq (X := X) x₀ (y := y) hq
  rw [hu N s, Units.isUnit_mul_units, Units.isUnit_units_mul]

/-- The structure `N I N⁻¹` with `N = X + 2 I` is smooth in `X` and `I` where `N` is invertible. -/
theorem contDiffOn_deformStructure {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] : ContDiffOn ℝ ∞ (fun p : A × A => deformStructure p.1 0 p.2)
      {p | IsUnit (p.1 + (p.2 + p.2))} := by
  rintro p ⟨u, hu⟩
  have hr := contDiffAt_ringInverse ℝ u (n := (∞ : ℕ∞ω))
  have hN : ContDiff ℝ ∞ fun p : A × A => p.1 - 0 + (p.2 + p.2) :=
    (contDiff_fst.sub contDiff_const).add (contDiff_snd.add contDiff_snd)
  rw [hu, ← sub_zero p.1] at hr
  exact ((hN.contDiffAt.mul contDiffAt_snd).mul
    (hr.comp (f := fun p : A × A => p.1 - 0 + (p.2 + p.2)) p hN.contDiffAt)).contDiffWithinAt

section Family

variable [FiniteDimensional ℝ E] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Λ : Set P}

/-- **The blended path depends smoothly on parameters.** -/
theorem contDiffOn_coefficients_blendPath {c : P → ℝ} (hc : ContDiffOn ℝ ∞ c Λ)
    {I : P → EndomorphismPath 𝓘(ℝ, E) X} {x₀ : X}
    (hJ₀ : ContDiffOn ℝ ∞ (coefficients J₀ x₀) (PathSpace.chartDomain E x₀))
    (hI₀ : ContDiffOn ℝ ∞ (coefficients I₀ x₀) (PathSpace.chartDomain E x₀))
    (hB : ContDiffOn ℝ ∞ (coefficients B x₀) (PathSpace.chartDomain E x₀))
    (hI₁ : ContDiffOn ℝ ∞ (coefficients I₁ x₀) (PathSpace.chartDomain E x₀))
    (hI : ContDiffOn ℝ ∞ (fun b : P × (ℝ × E) => coefficients (I b.1) x₀ b.2)
      (Λ ×ˢ PathSpace.chartDomain E x₀))
    (hN : ∀ a ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      IsUnit (endAt (blendSum (c a) J₀ I₀ B I₁ (I a)) s x)) :
    ContDiffOn ℝ ∞
      (fun b : P × (ℝ × E) => coefficients (blendPath (c b.1) J₀ I₀ B I₁ (I b.1)) x₀ b.2)
      (Λ ×ˢ PathSpace.chartDomain E x₀) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hsnd : ∀ {A : EndomorphismPath 𝓘(ℝ, E) X},
      ContDiffOn ℝ ∞ (coefficients A x₀) (PathSpace.chartDomain E x₀) → ContDiffOn ℝ ∞
        (fun b : P × (ℝ × E) => coefficients A x₀ b.2) (Λ ×ˢ PathSpace.chartDomain E x₀) := fun h =>
    h.comp contDiff_snd.contDiffOn fun _ hb => hb.2
  have hc' : ContDiffOn ℝ ∞ (fun b : P × (ℝ × E) => c b.1) (Λ ×ˢ PathSpace.chartDomain E x₀) :=
    hc.comp contDiff_fst.contDiffOn fun _ hb => hb.1
  have hX : ContDiffOn ℝ ∞ (fun b : P × (ℝ × E) => blendDiff (c b.1) (coefficients J₀ x₀ b.2)
      (coefficients I₀ x₀ b.2) (coefficients B x₀ b.2) (coefficients I₁ x₀ b.2))
      (Λ ×ˢ PathSpace.chartDomain E x₀) :=
    ((contDiffOn_const.sub hc').smul ((hsnd hJ₀).sub (hsnd hI₀))).add
      (hc'.smul ((hsnd hB).sub (hsnd hI₁)))
  refine (contDiffOn_deformStructure.comp (hX.prodMk hI) fun b hb => ?_).congr
    fun b hb => coefficients_blendPath x₀ hb.2.2
  have h := (isUnit_coefficients (N := blendSum (c b.1) J₀ I₀ B I₁ (I b.1)) hb.2.2).2
    (hN b.1 hb.1 _ hb.2.1 _)
  rwa [coefficients_blendSum x₀ hb.2.2] at h

end Family

section Limit

variable [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The coefficient domain of paths has unique derivatives. -/
theorem uniqueDiffOn_chartDomain (x₀ : X) : UniqueDiffOn ℝ (PathSpace.chartDomain E x₀) :=
  (uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₀).uniqueDiffOn

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Smooth paths whose coefficients have a smooth limit converge. -/
theorem tendsto_path_of_isSmoothLimit {A : ι → EndomorphismPath 𝓘(ℝ, E) X}
    {A₀ : EndomorphismPath 𝓘(ℝ, E) X}
    (h : ∀ x₀, IsSmoothLimit l (PathSpace.chartDomain E x₀) (fun i => coefficients (A i) x₀)
      (coefficients A₀ x₀)) : Tendsto A l (𝓝 A₀) :=
  PathSpace.tendsto_nhds_iff.2 fun x₀ j _ hK hKs =>
    (h x₀).tendstoUniformlyOn (uniqueDiffOn_chartDomain x₀) hK hKs j

/-- **Invertibility is open.**  If the coefficients of paths converge to those of an invertible
path, the paths are eventually invertible. -/
theorem eventually_isUnit [CompactSpace X] {N : ι → EndomorphismPath 𝓘(ℝ, E) X}
    {N₀ : EndomorphismPath 𝓘(ℝ, E) X}
    (h : ∀ x₀, IsSmoothLimit l (PathSpace.chartDomain E x₀) (fun i => coefficients (N i) x₀)
      (coefficients N₀ x₀)) (hN₀ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (endAt N₀ s x)) :
    ∀ᶠ i in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (endAt (N i) s x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have key : ∀ᶠ i in l, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set X), IsUnit (endAt (N i) q.1 q.2) := by
    refine (isCompact_Icc.prod isCompact_univ).induction_on
      (p := fun A => ∀ᶠ i in l, ∀ q ∈ A, IsUnit (endAt (N i) q.1 q.2))
      (Eventually.of_forall fun i q hq => hq.elim)
      (fun A B hAB hB => hB.mono fun i hi q hq => hi q (hAB hq))
      (fun A B hA hB => (hA.and hB).mono fun i hi q hq => hq.elim (hi.1 q) (hi.2 q))
      fun q₀ hq₀ => ?_
    set x₀ := q₀.2
    set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
    have hy₀ : φ x₀ ∈ φ.target := mem_extChartAt_target x₀
    have hmem : (q₀.1, φ x₀) ∈ PathSpace.chartDomain E x₀ := ⟨hq₀.1, hy₀⟩
    have hunit : IsUnit (coefficients N₀ x₀ (q₀.1, φ x₀)) :=
      (isUnit_coefficients hy₀).2 (hN₀ _ hq₀.1 _)
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1
      (((h x₀).tendsto hmem).eventually (Units.isOpen.mem_nhds hunit))
    rw [nhdsWithin_prod_eq, (isOpen_extChartAt_target x₀).nhdsWithin_eq hy₀, mem_prod_iff] at hB
    obtain ⟨C, hC, D, hD, hCD⟩ := hB
    refine ⟨C ×ˢ (φ.source ∩ φ ⁻¹' D), ?_, ?_⟩
    · rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact prod_mem_prod hC (inter_mem (extChartAt_source_mem_nhds x₀)
        ((continuousAt_extChartAt x₀).preimage_mem_nhds hD))
    · filter_upwards [hA] with i hi q hq
      obtain ⟨hqC, hqs, hqD⟩ := hq
      have hu := (isUnit_coefficients (N := N i) (q := (q.1, φ q.2)) (φ.map_source hqs)).1
        (@hAB (i, (q.1, φ q.2)) ⟨hi, hCD ⟨hqC, hqD⟩⟩)
      rwa [φ.left_inv hqs] at hu
  exact key.mono fun i hi s hs x => hi (s, x) ⟨hs, mem_univ x⟩

variable {b : ι → ℝ} {B I₁ I : ι → EndomorphismPath 𝓘(ℝ, E) X}
  (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1)
  (hJ₀ : ∀ x₀, ContDiffOn ℝ ∞ (coefficients J₀ x₀) (PathSpace.chartDomain E x₀))
  (hI₀ : ∀ x₀, ContDiffOn ℝ ∞ (coefficients I₀ x₀) (PathSpace.chartDomain E x₀))
  (hB : ∀ i x₀, ContDiffOn ℝ ∞ (coefficients (B i) x₀) (PathSpace.chartDomain E x₀))
  (hI₁ : ∀ i x₀, ContDiffOn ℝ ∞ (coefficients (I₁ i) x₀) (PathSpace.chartDomain E x₀))
  (hI : ∀ i x₀, ContDiffOn ℝ ∞ (coefficients (I i) x₀) (PathSpace.chartDomain E x₀))
  (hBlim : Tendsto B l (𝓝 J₀)) (hI₁lim : Tendsto I₁ l (𝓝 I₀)) (hIlim : Tendsto I l (𝓝 I₀))

include hb hJ₀ hI₀ hB hI₁ hBlim hI₁lim

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The differences converge, whatever the weights in `[0, 1]` are. -/
theorem isSmoothLimit_blendDiff (x₀ : X) : IsSmoothLimit l (PathSpace.chartDomain E x₀)
    (fun i q => blendDiff (b i) (coefficients J₀ x₀ q) (coefficients I₀ x₀ q)
      (coefficients (B i) x₀ q) (coefficients (I₁ i) x₀ q))
    fun q => coefficients J₀ x₀ q - coefficients I₀ x₀ q := by
  have hs := uniqueDiffOn_chartDomain (E := E) x₀
  have h₀ := IsSmoothLimit.const (l := l) hs ((hJ₀ x₀).sub (hI₀ x₀))
  have h₁ := (((isSmoothLimit_path hB hJ₀ hBlim x₀).prodMk hs
    (isSmoothLimit_path hI₁ hI₀ hI₁lim x₀)).prodMk hs h₀).comp_left hs isOpen_univ
      (g := fun p : ((E →L[ℝ] E) × (E →L[ℝ] E)) × (E →L[ℝ] E) => p.1.1 - p.1.2 - p.2)
      ((contDiff_fst.fst.sub contDiff_fst.snd).sub contDiff_snd).contDiffOn
      (fun _ => mapsTo_univ _ _) (mapsTo_univ _ _)
  have h₂ := (h₁.congr (g₀ := 0) (fun _ _ _ => rfl) fun q _ => (sub_self _).symm).smul_of_bounded
    hs (c := b) (C := 1) fun i => abs_le.2 ⟨by linarith [(hb i).1], (hb i).2⟩
  refine ((h₀.prodMk hs h₂).comp_left hs isOpen_univ
    (g := fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1 + p.2)
    (contDiff_fst.add contDiff_snd).contDiffOn (fun _ => mapsTo_univ _ _)
    (mapsTo_univ _ _)).congr (fun i q _ => ?_) fun q _ => (add_zero _).symm
  simp only [blendDiff, comp_apply, sub_smul, smul_sub, one_smul]
  abel

include hI hIlim

/-- The sums converge, whatever the weights in `[0, 1]` are. -/
theorem isSmoothLimit_blendSum (x₀ : X) : IsSmoothLimit l (PathSpace.chartDomain E x₀)
    (fun i => coefficients (blendSum (b i) J₀ I₀ (B i) (I₁ i) (I i)) x₀)
    (coefficients (fun s x => (endAt J₀ s x + endAt I₀ s x : E →L[ℝ] E)) x₀) := by
  have hs := uniqueDiffOn_chartDomain (E := E) x₀
  refine (((isSmoothLimit_blendDiff hb hJ₀ hI₀ hB hI₁ hBlim hI₁lim x₀).prodMk hs
    (isSmoothLimit_path hI hI₀ hIlim x₀)).comp_left hs isOpen_univ
      (g := fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1 + (p.2 + p.2))
      (contDiff_fst.add (contDiff_snd.add contDiff_snd)).contDiffOn
      (fun _ => mapsTo_univ _ _) (mapsTo_univ _ _)).congr
      (fun i q hq => coefficients_blendSum x₀ hq.2) fun q hq => ?_
  obtain ⟨s, y⟩ := q
  obtain ⟨u, hu⟩ := exists_units_coefficients_eq (X := X) x₀ (y := y) hq.2
  show coefficients (fun s x => (endAt J₀ s x + endAt I₀ s x : E →L[ℝ] E)) x₀ (s, y) =
    coefficients J₀ x₀ (s, y) - coefficients I₀ x₀ (s, y) +
      (coefficients I₀ x₀ (s, y) + coefficients I₀ x₀ (s, y))
  rw [hu (fun s x => (endAt J₀ s x + endAt I₀ s x : E →L[ℝ] E)) s, hu J₀ s, hu I₀ s,
    sub_add_add_cancel, ← add_mul, ← mul_add]

/-- Where the sum of the limit and the reference structure is invertible, so are eventually those
that give the blended paths. -/
theorem eventually_isUnit_blendSum [CompactSpace X]
    (hN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (endAt J₀ s x + endAt I₀ s x)) :
    ∀ᶠ i in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      IsUnit (endAt (blendSum (b i) J₀ I₀ (B i) (I₁ i) (I i)) s x) :=
  eventually_isUnit (isSmoothLimit_blendSum hb hJ₀ hI₀ hB hI₁ hI hBlim hI₁lim hIlim) hN

/-- **The blended paths converge**, whatever the weights in `[0, 1]` are. -/
theorem tendsto_blendPath [CompactSpace X]
    (hN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (endAt J₀ s x + endAt I₀ s x))
    (hJsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, endAt J₀ s x * endAt J₀ s x = -1)
    (hIsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, endAt I₀ s x * endAt I₀ s x = -1) :
    Tendsto (fun i => blendPath (b i) J₀ I₀ (B i) (I₁ i) (I i)) l (𝓝 J₀) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set G := {i | ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
    IsUnit (endAt (blendSum (b i) J₀ I₀ (B i) (I₁ i) (I i)) s x)} with hGdef
  have hG : G ∈ l := eventually_isUnit_blendSum hb hJ₀ hI₀ hB hI₁ hI hBlim hI₁lim hIlim hN
  rw [← map_comap_of_mem (m := ((↑) : G → ι)) (show range ((↑) : G → ι) ∈ l by
    rwa [Subtype.range_coe]), tendsto_map'_iff]
  have hlim : ∀ {A : ι → EndomorphismPath 𝓘(ℝ, E) X} {A₀ : EndomorphismPath 𝓘(ℝ, E) X},
      Tendsto A l (𝓝 A₀) → Tendsto (fun i : G => A i) (comap (↑) l) (𝓝 A₀) := fun h =>
    h.comp tendsto_comap
  refine tendsto_path_of_isSmoothLimit fun x₀ => ?_
  have hs := uniqueDiffOn_chartDomain (E := E) x₀
  have h := isSmoothLimit_blendDiff (b := fun i : G => b i) (fun i => hb i) hJ₀ hI₀
    (fun i => hB i) (fun i => hI₁ i) (hlim hBlim) (hlim hI₁lim) x₀
  refine ((h.prodMk hs (isSmoothLimit_path (A := fun i : G => I i) (fun i => hI i) hI₀
    (hlim hIlim) x₀)).comp_left hs
    (Units.isOpen.preimage (by fun_prop)) contDiffOn_deformStructure (fun i q hq => ?_)
    fun q hq => ?_).congr (fun i q hq => coefficients_blendPath x₀ hq.2) fun q hq => ?_
  · have h := (isUnit_coefficients (N := blendSum (b i) J₀ I₀ (B i) (I₁ i) (I i)) hq.2).2
      (i.2 _ hq.1 _)
    rwa [coefficients_blendSum x₀ hq.2] at h
  all_goals
    obtain ⟨s, y⟩ := q
    obtain ⟨u, hu⟩ := exists_units_coefficients_eq (X := X) x₀ (y := y) hq.2
    have hunit := hN s hq.1 ((extChartAt 𝓘(ℝ, E) x₀).symm y)
  · show IsUnit (_ - _ + (_ + _))
    rw [sub_add_add_cancel, hu J₀ s, hu I₀ s, ← add_mul, ← mul_add, Units.isUnit_mul_units,
      Units.isUnit_units_mul]
    exact hunit
  · have h := deformStructure_self (hJsq s hq.1 ((extChartAt 𝓘(ℝ, E) x₀).symm y))
      (hIsq s hq.1 _) hunit
    rw [deformStructure] at h
    show coefficients J₀ x₀ (s, y) = deformStructure
      (coefficients J₀ x₀ (s, y) - coefficients I₀ x₀ (s, y)) 0 (coefficients I₀ x₀ (s, y))
    rw [hu J₀ s, hu I₀ s, ← sub_mul, ← mul_sub]
    conv_rhs => rw [← zero_mul (↑u⁻¹ : E →L[ℝ] E), ← mul_zero (↑u : E →L[ℝ] E)]
    rw [deformStructure_conj, deformStructure, sub_zero, h]

end Limit

end FurtherTheory.FloerNaturality
