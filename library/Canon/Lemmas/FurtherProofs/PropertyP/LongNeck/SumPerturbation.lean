/-
Perturbations on disjoint unions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Perturbation
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.OrderSize

/-!
# Perturbations on disjoint unions

Perturbations on finitely many framed four-manifolds are a perturbation on their disjoint union.

## Main definitions

* `FurtherProofs.PropertyP.Piece.sigmaElim`: functions which are given on the parts.
* `FurtherProofs.PropertyP.Perturbation.IsSum P Q j`: the perturbation `P` on a disjoint union is
  the perturbation `Q a` on each part.

## Main result

* `FurtherProofs.PropertyP.Piece.exists_sigma_perturbation`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {G : Type} [Group G] {q : G → ℍ[ℝ]}

namespace Piece

section Embedding

variable {X Y : Piece G q} {j : X → Y} (hj : IsEmbedding j)

include hj

/-- Connections on a piece restrict to embedded pieces. -/
theorem IsEmbedding.isConnection_comp {κ : Type*} {A : κ → Y → ℍ[ℝ]} (hA : IsConnection (𝓡 4) q A) :
    IsConnection (𝓡 4) q fun i x => A i (j x) := fun i =>
  ⟨(hA i).1.comp hj.contMDiff, fun _ => (hA i).2.1 _, fun g x =>
    (congrArg (A i) (hj.map_smul g x)).trans ((hA i).2.2 g _)⟩

/-- Gauge transformations on a piece restrict to embedded pieces. -/
theorem IsEmbedding.comp_mem_gaugeGroup {u : Y → ℍ[ℝ]} (hu : u ∈ gaugeGroup (𝓡 4) q) :
    (fun x => u (j x)) ∈ gaugeGroup (𝓡 4) q :=
  ⟨hu.1.comp hj.contMDiff, fun _ => hu.2.1 _, fun g x =>
    (congrArg (fun y => u y * q g) (hj.map_smul g x)).trans (hu.2.2 g _)⟩

/-- Gauge transforms of restrictions. -/
theorem IsEmbedding.gaugeTransform_comp (A : Fin 4 → Y → ℍ[ℝ]) {u : Y → ℍ[ℝ]}
    (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u) :
    (fun k x => gaugeTransform Y.frame u A k (j x)) =
      gaugeTransform X.frame (fun x => u (j x)) fun k x => A k (j x) := by
  funext k x
  rw [gaugeTransform, gaugeTransform, hj.frameDeriv_comp hu]

/-- The sizes of the derivatives of restrictions. -/
theorem IsEmbedding.orderSize_comp {κ : Type*} [Fintype κ] (m : ℕ) {a : κ → Y → ℍ[ℝ]}
    (ha : ∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) (x : X) :
    orderSize Y.frame m a (j x) = orderSize X.frame m (fun i x => a i (j x)) x := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨i, rfl, hi, -, hij⟩ := hj.exists_identification
  exact (orderSize_eq_of_identification hij Y.isLocalFrameOn isOpen_univ hi.superset m ha
    (fun _ _ _ => rfl) trivial).symm

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

theorem IsEmbedding.measurableEmbedding : MeasurableEmbedding j :=
  hj.isOpenEmbedding.measurableEmbedding

/-- **The volume** of an embedded piece. -/
theorem IsEmbedding.map_frameVolume :
    (frameVolume X.frame).map j = (frameVolume Y.frame).restrict (range j) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [range_eq_empty, Measure.restrict_empty, Measure.eq_zero_of_isEmpty (frameVolume X.frame),
      Measure.map_zero]
  · obtain ⟨i, rfl, hi, hi', hij⟩ := hj.exists_identification
    rw [← hi', ← hij.map_restrict, hi, Measure.restrict_univ]

end Embedding

section Sigma

variable {α : Type*} {M : α → Piece G q} {X : Piece G q} {j : ∀ a, M a → X}
  (hj : ∀ a, IsEmbedding (j a)) (hb : Bijective fun p : Σ a, M a => j p.1 p.2)

/-- The function on a disjoint union which is given on the parts. -/
def sigmaElim {V : Type*} (F : ∀ a, M a → V) (z : X) : V :=
  F ((Equiv.ofBijective _ hb).symm z).1 ((Equiv.ofBijective _ hb).symm z).2

theorem sigmaElim_apply {V : Type*} (F : ∀ a, M a → V) (a : α) (x : M a) :
    sigmaElim hb F (j a x) = F a x :=
  congrArg (fun p : Σ a, M a => F p.1 p.2) ((Equiv.ofBijective _ hb).symm_apply_apply ⟨a, x⟩)

include hb in
/-- Every point of a disjoint union belongs to a part. -/
theorem exists_eq_of_sigma (z : X) : ∃ a x, j a x = z := by
  obtain ⟨⟨a, x⟩, hx⟩ := hb.2 z
  exact ⟨a, x, hx⟩

include hb in
/-- The parts of a disjoint union are disjoint. -/
theorem eq_of_sigma_eq {a b : α} {x : M a} {y : M b} (h : j a x = j b y) : a = b :=
  congrArg Sigma.fst (hb.1 (a₁ := ⟨a, x⟩) (a₂ := ⟨b, y⟩) h)

include hj hb

/-- The parts of a disjoint union are closed. -/
theorem isClosedEmbedding_sigma (a : α) : Topology.IsClosedEmbedding (j a) := by
  refine ⟨(hj a).isOpenEmbedding.isEmbedding, ?_⟩
  have h1 : (range (j a))ᶜ = ⋃ b, ⋃ _ : b ≠ a, range (j b) := by
    ext z
    obtain ⟨b, x, rfl⟩ := exists_eq_of_sigma hb z
    simp only [mem_compl_iff, mem_iUnion, mem_range, exists_prop]
    refine ⟨fun h => ⟨b, fun hba => h (hba ▸ ⟨x, rfl⟩), x, rfl⟩, ?_⟩
    rintro ⟨c, hc, y, hy⟩ ⟨x', hx'⟩
    exact hc (eq_of_sigma_eq hb (hy.trans hx'.symm))
  rw [← isOpen_compl_iff, h1]
  exact isOpen_iUnion fun b => isOpen_iUnion fun _ => (hj b).isOpenEmbedding.isOpen_range

/-- Functions on a disjoint union are smooth if they are smooth on the parts. -/
theorem contMDiff_of_sigma {Q F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [TopologicalSpace Q] [ChartedSpace H Q]
    {w : X → Q} (hw : ∀ a, ContMDiff (𝓡 4) J ∞ fun x => w (j a x)) : ContMDiff (𝓡 4) J ∞ w :=
  fun z => by
    obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
    exact ((hj a).isLocalDiffeomorph x).contMDiffAt_comp_iff.1 (hw a x)

variable [∀ a, MeasurableSpace (M a)] [∀ a, BorelSpace (M a)] [MeasurableSpace X] [BorelSpace X]

/-- Functions on a disjoint union are measurable if they are measurable on the parts. -/
theorem measurable_of_sigma [Countable α] {Q : Type*} [MeasurableSpace Q] {w : X → Q}
    (hw : ∀ a, Measurable fun x => w (j a x)) : Measurable w := fun s hs => by
  have h1 : w ⁻¹' s = ⋃ a, j a '' ((fun x => w (j a x)) ⁻¹' s) := by
    ext z
    simp only [mem_preimage, mem_iUnion, mem_image]
    refine ⟨fun hz => ?_, ?_⟩
    · obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
      exact ⟨a, x, hz, rfl⟩
    · rintro ⟨a, x, hx, rfl⟩
      exact hx
  rw [h1]
  exact .iUnion fun a => (hj a).measurableEmbedding.measurableSet_image.2 (hw a hs)

omit hb in
/-- The norm of a function on a part. -/
theorem eLpNorm_sigma_le (w : X → ℝ≥0∞) (p : ℝ≥0∞) (a : α) :
    eLpNorm (fun x => w (j a x)) p (frameVolume (M a).frame) ≤
      eLpNorm w p (frameVolume X.frame) := by
  refine ((hj a).measurableEmbedding.eLpNorm_map_measure (g := w)).symm.trans_le ?_
  rw [(hj a).map_frameVolume]
  exact eLpNorm_mono_measure w Measure.restrict_le_self

/-- The norm of a function is at most the sum of the norms on the parts. -/
theorem eLpNorm_le_sum_sigma [Fintype α] {w : X → ℝ≥0∞} (hw : Measurable w) {p : ℝ≥0∞}
    (hp : 1 ≤ p) : eLpNorm w p (frameVolume X.frame) ≤
      ∑ a, eLpNorm (fun x => w (j a x)) p (frameVolume (M a).frame) := by
  have h1 : w = ∑ a, (range (j a)).indicator w := by
    ext z
    obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
    rw [Finset.sum_apply, Finset.sum_eq_single a (fun b _ hba => indicator_of_notMem
      (s := range (j b)) (fun ⟨y, hy⟩ => hba (eq_of_sigma_eq hb hy)) w)
      (fun h => absurd (Finset.mem_univ a) h), indicator_of_mem (mem_range_self x)]
  have h2 : ∀ a, MeasurableSet (range (j a)) := fun a =>
    (hj a).isOpenEmbedding.isOpen_range.measurableSet
  conv_lhs => rw [h1]
  refine (eLpNorm_sum_le (fun a _ => (hw.indicator (h2 a)).aestronglyMeasurable) hp).trans_eq
    (Finset.sum_congr rfl fun a _ => ?_)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (h2 a), ← (hj a).map_frameVolume]
  exact (hj a).measurableEmbedding.eLpNorm_map_measure

end Sigma

end Piece

section Perturbation

open Piece

variable {α : Type*} {M : α → Piece G q} {X : Piece G q} {j : ∀ a, M a → X}
  [∀ a, MeasurableSpace (M a)] [∀ a, BorelSpace (M a)] [MeasurableSpace X] [BorelSpace X]

variable [Fintype α]

/-- The perturbation `P` on a disjoint union is the perturbation `Q a` on each part. -/
structure Perturbation.IsSum (P : Perturbation (I := 𝓡 4) X.frame q)
    (Q : ∀ a, Perturbation (I := 𝓡 4) (M a).frame q) (j : ∀ a, M a → X) : Prop where
  toFun_eq (a : α) (A : Fin 4 → X → ℍ[ℝ]) (i : Fin 3) (x : M a) :
    P.toFun A i (j a x) = (Q a).toFun (fun k y => A k (j a y)) i x
  deriv_eq (a : α) (A b : Fin 4 → X → ℍ[ℝ]) (i : Fin 3) (x : M a) :
    P.deriv A b i (j a x) = (Q a).deriv (fun k y => A k (j a y)) (fun k y => b k (j a y)) i x
  majorant_eq (a : α) (f : X → ℝ≥0∞) (x : M a) :
    P.majorant.toFun f (j a x) = (Q a).majorant.toFun (fun y => f (j a y)) x
  support_eq : P.support = ⋃ a, j a '' (Q a).support
  bound_eq : P.bound = ∑ a, (Q a).bound
  majorant_bound_eq : P.majorant.bound = ∑ a, (Q a).majorant.bound

variable (hj : ∀ a, IsEmbedding (j a)) (hb : Bijective fun p : Σ a, M a => j p.1 p.2)

include hj in
/-- The averages on the parts as averages on a disjoint union. -/
private def Majorant.sigma (m : ∀ a, Majorant (frameVolume (M a).frame)) :
    Majorant (frameVolume X.frame) where
  toFun w := sigmaElim hb fun a => (m a).toFun fun x => w (j a x)
  bound := ∑ a, (m a).bound
  mono {f h} hfh z := by
    obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
    simp only [sigmaElim_apply]
    exact (m a).mono (fun x => hfh (j a x)) x
  add_le {f h} hf hh z := by
    obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
    simp only [sigmaElim_apply, Pi.add_apply]
    exact (m a).add_le (hf.comp (hj a).contMDiff.continuous.measurable)
      (hh.comp (hj a).contMDiff.continuous.measurable) x
  smul c f hf := by
    funext z
    obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
    simp only [sigmaElim_apply]
    exact congrFun ((m a).smul c (hf.comp (hj a).contMDiff.continuous.measurable)) x
  measurable {f} hf := measurable_of_sigma hj hb fun a => by
    simp only [sigmaElim_apply]
    exact (m a).measurable (hf.comp (hj a).contMDiff.continuous.measurable)
  eLpNorm_le {f p} hf hp := by
    refine (eLpNorm_le_sum_sigma hj hb (measurable_of_sigma hj hb fun a => ?_) hp).trans ?_
    · simp only [sigmaElim_apply]
      exact (m a).measurable (hf.comp (hj a).contMDiff.continuous.measurable)
    · simp only [sigmaElim_apply, ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ => ((m a).eLpNorm_le
        (hf.comp (hj a).contMDiff.continuous.measurable) hp).trans
          (mul_le_mul_right (eLpNorm_sigma_le hj f p a) _)

include hj hb in
/-- **Perturbations on disjoint unions.** -/
theorem Piece.exists_sigma_perturbation (P : ∀ a, Perturbation (I := 𝓡 4) (M a).frame q) :
    ∃ Q : Perturbation (I := 𝓡 4) X.frame q, Q.IsSum P j := by
  have hX := exists_eq_of_sigma hb
  have hc : ∀ {κ : Type} {A : κ → X → ℍ[ℝ]} (a : α), IsConnection (𝓡 4) q A →
      IsConnection (𝓡 4) q fun k x => A k (j a x) := fun a hA => (hj a).isConnection_comp hA
  -- the terms
  let T : (Fin 4 → X → ℍ[ℝ]) → Fin 3 → X → ℍ[ℝ] := fun A i =>
    sigmaElim hb fun a => (P a).toFun (fun k x => A k (j a x)) i
  let D : (Fin 4 → X → ℍ[ℝ]) → (Fin 4 → X → ℍ[ℝ]) → Fin 3 → X → ℍ[ℝ] := fun A b i =>
    sigmaElim hb fun a => (P a).deriv (fun k x => A k (j a x)) (fun k x => b k (j a x)) i
  let m : Majorant (frameVolume X.frame) := .sigma hj hb fun a => (P a).majorant
  have hT : ∀ A a i x, T A i (j a x) = (P a).toFun (fun k x => A k (j a x)) i x := fun A a i x =>
    sigmaElim_apply hb _ a x
  have hD : ∀ A b a i x, D A b i (j a x) =
      (P a).deriv (fun k x => A k (j a x)) (fun k x => b k (j a x)) i x := fun A b a i x =>
    sigmaElim_apply hb _ a x
  have hm : ∀ w a x, m.toFun w (j a x) = (P a).majorant.toFun (fun x => w (j a x)) x :=
    fun w a x => sigmaElim_apply hb (fun a => (P a).majorant.toFun fun x => w (j a x)) a x
  have hTc : ∀ {A : Fin 4 → X → ℍ[ℝ]} (i : Fin 3), IsConnection (𝓡 4) q A →
      ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ (T A i) := fun {A} i hA => contMDiff_of_sigma hj hb fun a => by
    simp only [hT]
    exact (P a).contMDiff i (hc a hA)
  have hDc : ∀ {A b : Fin 4 → X → ℍ[ℝ]} (i : Fin 3), IsConnection (𝓡 4) q A →
      IsConnection (𝓡 4) q b → ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ (D A b i) := fun {A b} i hA hb' =>
    contMDiff_of_sigma hj hb fun a => by
      simp only [hD]
      exact (P a).contMDiff_deriv i (hc a hA) (hc a hb')
  have hB : ∀ (c : α → ℝ≥0) a, (c a : ℝ≥0∞) ≤ (∑ a, c a : ℝ≥0) := fun c a =>
    ENNReal.coe_le_coe.2 (Finset.single_le_sum (f := c) (fun _ _ => zero_le) (Finset.mem_univ a))
  -- the sizes of the derivatives
  have hO : ∀ {A : Fin 4 → X → ℍ[ℝ]} (a : α) (n : ℕ), IsConnection (𝓡 4) q A →
      (fun x => orderSize X.frame n A (j a x)) =
        orderSize (M a).frame n fun k x => A k (j a x) := fun a n hA =>
    funext fun x => (hj a).orderSize_comp n (fun i => (hA i).1) x
  have hd : ∀ {h : Fin 3 → X → ℍ[ℝ]} (a : α) (x : M a), (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ (h i)) →
      ∑ k, formSize (fun i => frameDeriv X.frame k (h i)) (j a x) =
        ∑ k, formSize (fun i => frameDeriv (M a).frame k fun x => h i (j a x)) x := fun a x hh =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      congrArg _ ((hj a).frameDeriv_comp (hh i) k x)
  have hJ : ∀ {A : Fin 4 → X → ℍ[ℝ]} (a : α), IsConnection (𝓡 4) q A →
      (fun x => jetSize X.frame A (j a x)) = jetSize (M a).frame fun k x => A k (j a x) :=
    fun a hA => hO a 1 hA
  refine ⟨{ toFun := T
            deriv := D
            majorant := m
            bound := ∑ a, (P a).bound
            support := ⋃ a, j a '' (P a).support
            contMDiff := hTc
            re_eq_zero := fun {A} i z hA => ?_
            isTwisted := fun {A} i hA g z => ?_
            eq_zero := fun {A} i z hz => ?_
            gaugeTransform := fun {A u} i z hA hu => ?_
            formSize_mul_sub_le := fun {A B f} z hA hB hf hfG => ?_
            formSize_le := fun {A} z hA => ?_
            jetSize_le := fun {A} z hA => ?_
            contMDiff_deriv := hDc
            deriv_add := fun {A b c} hA hb' hc' => funext₂ fun i z => ?_
            deriv_smul := fun {A b} c hA hb' => funext₂ fun i z => ?_
            formSize_deriv_le := fun {A b} z hA hb' => ?_
            formSize_sub_le := fun {A b} z hA hb' => ?_
            formSize_deriv_sub_le := fun {A b c} z hA hb' hc' => ?_
            jetSize_deriv_le := fun {A b} z hA hb' => ?_
            formSize_secondDifference_le := fun {A b c d} z hA hb' hc' hd' => ?_
            exists_isCompact := fun {K} hK => ?_
            eLpNorm_six_le := fun {b} hb' => ?_
            orderSize_le := fun n _ => ?_
            orderSize_deriv_le := fun n _ => ?_ },
    fun a A i x => hT A a i x, fun a A b i x => hD A b a i x, fun a w x => hm w a x, rfl, rfl,
    rfl⟩
  · obtain ⟨a, x, rfl⟩ := hX z
    rw [hT]
    exact (P a).re_eq_zero i x (hc a hA)
  · obtain ⟨a, x, rfl⟩ := hX z
    rw [← (hj a).map_smul, hT, hT]
    exact (P a).isTwisted i (hc a hA) g x
  · obtain ⟨a, x, rfl⟩ := hX z
    rw [hT]
    exact (P a).eq_zero i fun h => hz (mem_iUnion.2 ⟨a, x, h, rfl⟩)
  · obtain ⟨a, x, rfl⟩ := hX z
    rw [hT, hT, (hj a).gaugeTransform_comp A hu.1]
    exact (P a).gaugeTransform i x (hc a hA) ((hj a).comp_mem_gaugeGroup hu)
  · obtain ⟨a, x, rfl⟩ := hX z
    have h1 := (P a).formSize_mul_sub_le x (hc a hA) (hc a hB) (hf.comp (hj a).contMDiff)
      fun g y => (congrArg f ((hj a).map_smul g y)).trans (hfG g (j a y))
    rw [hm]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) (h1.trans_eq
      (congrArg (fun w => (P a).majorant.toFun w x) (funext fun y => Finset.sum_congr rfl
        fun i _ => ?_)))
    · simp only [hT, Function.comp_apply]
    · exact congrArg (fun v => ‖v + A i (j a y) * f (j a y) - f (j a y) * B i (j a y)‖ₑ)
        ((hj a).frameDeriv_comp hf i y).symm
  · obtain ⟨a, x, rfl⟩ := hX z
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_)
      (((P a).formSize_le x (hc a hA)).trans (hB (fun a => (P a).bound) a))
    rw [hT]
  · obtain ⟨a, x, rfl⟩ := hX z
    rw [hd a x fun i => hTc i hA, hm, hJ a hA]
    simp only [hT]
    exact ((P a).jetSize_le x (hc a hA)).trans (add_le_add_left (hB (fun a => (P a).bound) a) _)
  · obtain ⟨a, x, rfl⟩ := hX z
    rw [Pi.add_apply, Pi.add_apply, hD, hD, hD]
    exact congrFun₂ ((P a).deriv_add (hc a hA) (hc a hb') (hc a hc')) i x
  · obtain ⟨a, x, rfl⟩ := hX z
    rw [Pi.smul_apply, Pi.smul_apply, hD, hD]
    exact congrFun₂ ((P a).deriv_smul c (hc a hA) (hc a hb')) i x
  · obtain ⟨a, x, rfl⟩ := hX z
    rw [hm]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_)
      ((P a).formSize_deriv_le x (hc a hA) (hc a hb'))
    rw [hD]
  · obtain ⟨a, x, rfl⟩ := hX z
    rw [hm]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_)
      ((P a).formSize_sub_le x (hc a hA) (hc a hb'))
    simp only [Pi.sub_apply, hT, hD]
    rfl
  · obtain ⟨a, x, rfl⟩ := hX z
    rw [hm, hm]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_)
      ((P a).formSize_deriv_sub_le x (hc a hA) (hc a hb') (hc a hc'))
    simp only [Pi.sub_apply, hD]
    rfl
  · obtain ⟨a, x, rfl⟩ := hX z
    rw [hd a x fun i => hDc i hA hb', hm, hm, hm, hJ a hA, hJ a hb']
    simp only [hD]
    exact (P a).jetSize_deriv_le x (hc a hA) (hc a hb')
  · obtain ⟨a, x, rfl⟩ := hX z
    rw [hm, hm, hm]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_)
      ((P a).formSize_secondDifference_le x (hc a hA) (hc a hb') (hc a hc') (hc a hd'))
    simp only [Pi.sub_apply, Pi.add_apply, hD]
    rfl
  · choose L hL h1 using fun a => (P a).exists_isCompact
      ((isClosedEmbedding_sigma hj hb a).isCompact_preimage hK)
    refine ⟨⋃ a, j a '' L a, isCompact_iUnion fun a => (hL a).image (hj a).contMDiff.continuous,
      fun f h hfh z hz => ?_⟩
    obtain ⟨a, x, rfl⟩ := hX z
    rw [hm, hm]
    exact h1 a _ _ (fun y hy => hfh (mem_iUnion.2 ⟨a, y, hy, rfl⟩)) hz
  · refine (eLpNorm_le_sum_sigma hj hb (m.measurable (measurable_orderSize X.isLocalFrameOn 0
      fun i => (hb' i).1)) (by norm_num)).trans ?_
    simp only [hm, ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ((P a).eLpNorm_six_le (hc a hb')).trans
      (mul_le_mul_right ?_ _)
    rw [← hJ a hb']
    exact eLpNorm_sigma_le hj _ 2 a
  · choose C hC using fun a => (P a).orderSize_le n (M a).isLocalFrameOn
    refine ⟨∑ a, C a, fun A z R hA hR h1 => ?_⟩
    obtain ⟨a, x, rfl⟩ := hX z
    rw [(hj a).orderSize_comp n (fun i => hTc i hA)]
    simp only [hT]
    refine (hC a _ x R (hc a hA) hR fun i h2 h3 => ?_).trans (mul_le_mul_left (hB C a) _)
    have h4 := h1 i h2 h3
    rwa [hm, hO a i hA] at h4
  · choose C hC using fun a => (P a).orderSize_deriv_le n (M a).isLocalFrameOn
    refine ⟨∑ a, C a, fun A b z R B hA hb' hR h1 h1' => ?_⟩
    obtain ⟨a, x, rfl⟩ := hX z
    rw [(hj a).orderSize_comp n (fun i => hDc i hA hb')]
    simp only [hD]
    refine (hC a _ _ x R B (hc a hA) (hc a hb') hR (fun i h2 h3 => ?_) fun i h2 => ?_).trans
      (mul_le_mul_left (mul_le_mul_left (hB C a) _) _)
    · have h4 := h1 i h2 h3
      rwa [hm, hO a i hA] at h4
    · have h4 := h1' i h2
      rwa [hm, hO a i hb'] at h4

namespace Perturbation.IsSum

variable {P : Perturbation (I := 𝓡 4) X.frame q} {Q : ∀ a, Perturbation (I := 𝓡 4) (M a).frame q}
  (h : P.IsSum Q j)

include h

include hb

theorem hasDomain {K : Set X} (hQ : ∀ a, (Q a).HasDomain (j a ⁻¹' K)) : P.HasDomain K :=
  fun f f' hf => funext fun z => by
    obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
    rw [h.majorant_eq, h.majorant_eq]
    exact congrFun (hQ a _ _ fun y hy => hf hy) x

theorem isLocalOver {π : X → ℝ} (hQ : ∀ a, (Q a).IsLocalOver fun x => π (j a x)) :
    P.IsLocalOver π := fun f f' z hf => by
  obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
  rw [h.majorant_eq, h.majorant_eq]
  exact hQ a _ _ x fun y hy => hf _ hy

end Perturbation.IsSum

end Perturbation

end FurtherProofs.PropertyP
