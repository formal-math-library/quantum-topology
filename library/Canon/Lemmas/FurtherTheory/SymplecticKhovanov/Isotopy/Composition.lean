import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactIsotopic
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.MovedPath
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Composition of paths of graded Lagrangian submanifolds

Paths of graded exact Lagrangian submanifolds can be run one after the other and backwards.

## Main results

* `FurtherTheory.SymplecticKhovanov.AreJoined.trans`
* `FurtherTheory.SymplecticKhovanov.AreJoined.symm`
-/

open Set Function EmbeddedKahler SeidelSmith.Transport
open Real (smoothTransition)
open scoped ContDiff

noncomputable section

namespace FurtherTheory.SymplecticKhovanov

/-- One path of vectors after the other one, moved to the end of the first. -/
def concat {V : Type*} [AddCommGroup V] (c c' : ℝ → V) (r : ℝ) : V :=
  c (smoothTransition (2 * r)) + (c' (smoothTransition (2 * r - 1)) - c' 0)

section Concat

variable {V : Type*} [AddCommGroup V] {c c' : ℝ → V} {r : ℝ}

/-- In the first half of the time the composite is the first path. -/
theorem concat_of_le (hr : r ≤ 1 / 2) : concat c c' r = c (smoothTransition (2 * r)) := by
  rw [concat, smoothTransition.zero_of_nonpos (x := 2 * r - 1) (by linarith), sub_self, add_zero]

/-- In the second half of the time it is the second path. -/
theorem concat_of_ge (h : c 1 = c' 0) (hr : 1 / 2 ≤ r) :
    concat c c' r = c' (smoothTransition (2 * r - 1)) := by
  rw [concat, smoothTransition.one_of_one_le (x := 2 * r) (by linarith), h, add_sub_cancel]

/-- The composite depends smoothly on the paths and on the time. -/
theorem contDiff_concat {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → X → V} {f' : ℝ → Y → V} {g : X → Y} (hf : ContDiff ℝ ∞ (uncurry f))
    (hf' : ContDiff ℝ ∞ (uncurry f')) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (uncurry fun r x => concat (fun s => f s x) (fun s => f' s (g x)) r) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × X => smoothTransition (2 * p.1) :=
    smoothTransition.contDiff.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × X => smoothTransition (2 * p.1 - 1) :=
    smoothTransition.contDiff.comp (by fun_prop)
  have h3 : ContDiff ℝ ∞ fun p : ℝ × X => g p.2 := hg.comp contDiff_snd
  exact (hf.comp (h1.prodMk contDiff_snd)).add ((hf'.comp (h2.prodMk h3)).sub
    (hf'.comp (contDiff_const.prodMk h3)))

end Concat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {F F' F'' : ℝ → Set E}
  {A : Set E} {f f' : ℝ → E → E}

/-- The times of the composite lie in the unit interval. -/
theorem smoothTransition_mem (x : ℝ) : smoothTransition x ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg x, smoothTransition.le_one x⟩

/-- **Paths of exact Lagrangians can be composed.** -/
theorem IsExactPath.trans (h : IsExactPath d F A f) (h' : IsExactPath d F' (f 1 '' A) f')
    (hF : ∀ r ∈ Icc (0 : ℝ) (1 / 2), F (smoothTransition (2 * r)) = F'' r)
    (hF' : ∀ r ∈ Icc (1 / 2 : ℝ) 1, F' (smoothTransition (2 * r - 1)) = F'' r) :
    IsExactPath d F'' A fun r y => concat (fun s => f s y) (fun s => f' s (f 1 y)) r := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨k, hk, hke⟩ := h.exact
  obtain ⟨k', hk', hke'⟩ := h'.exact
  have hfd := differentiable_of_uncurry h.contDiff
  have hfd' := differentiable_of_uncurry h'.contDiff
  have hkd := differentiable_of_uncurry hk
  have hkd' := differentiable_of_uncurry hk'
  have hf1 : ContDiff ℝ ∞ (f 1) := h.contDiff.comp (contDiff_prodMk_right 1)
  have hg := contDiff_concat h.contDiff h'.contDiff hf1
  have hgd := differentiable_of_uncurry hg
  -- in the first half of the time
  have hl : ∀ r ≤ 1 / 2, (fun y => concat (fun s => f s y) (fun s => f' s (f 1 y)) r) =
      f (smoothTransition (2 * r)) := fun r hr => funext fun y => concat_of_le hr
  -- in the second half
  have hr : ∀ r, 1 / 2 ≤ r → EqOn (fun y => concat (fun s => f s y) (fun s => f' s (f 1 y)) r)
      (fun y => f' (smoothTransition (2 * r - 1)) (f 1 y)) A := fun r hr y hy =>
    concat_of_ge (h'.zero _ (mem_image_of_mem _ hy)).symm hr
  have hrd : ∀ r, 1 / 2 ≤ r → ∀ y ∈ A, ∀ v ∈ tangent A y,
      fderiv ℝ (fun y => concat (fun s => f s y) (fun s => f' s (f 1 y)) r) y v =
        fderiv ℝ (f' (smoothTransition (2 * r - 1))) (f 1 y) (fderiv ℝ (f 1) y v) :=
    fun r hr' y hy v hv => by
      rw [fderiv_apply_eq_of_eqOn (hgd r y) ((hfd' _ _).comp y (hfd 1 y)) (hr r hr') hy hv,
        fderiv_comp y (hfd' _ _) (hfd 1 y)]
      rfl
  have ht : ∀ y ∈ A, ∀ v ∈ tangent A y, fderiv ℝ (f 1) y v ∈ tangent (f 1 '' A) (f 1 y) :=
    fun y _ v hv => fderiv_mem_tangent (hfd 1 y) (mapsTo_image _ _) hv
  refine ⟨h.isCompact, h.isSubmanifold, hg, fun y hy => ?_, fun r hr01 => ?_, fun r hr01 => ?_,
    fun r hr01 y hy v hv h0 => ?_, _, contDiff_concat hk hk' hf1, fun r hr01 y hy v hv => ?_⟩
  · rw [concat_of_le (by norm_num), mul_zero, smoothTransition.zero, h.zero y hy]
  all_goals rcases le_total r (1 / 2) with hr' | hr'
  · rw [hl r hr', ← hF r ⟨hr01.1, hr'⟩]
    exact h.mapsTo _ (smoothTransition_mem _)
  · rw [(hr r hr').mapsTo_iff, ← hF' r ⟨hr', hr01.2⟩]
    exact (h'.mapsTo _ (smoothTransition_mem _)).comp (mapsTo_image _ _)
  · rw [hl r hr']
    exact h.injOn _ (smoothTransition_mem _)
  · rw [(hr r hr').injOn_iff]
    exact (h'.injOn _ (smoothTransition_mem _)).comp (h.injOn 1 h1) (mapsTo_image _ _)
  · rw [hl r hr'] at h0
    exact h.injective_fderiv _ (smoothTransition_mem _) y hy v hv h0
  · rw [hrd r hr' y hy v hv] at h0
    exact h.injective_fderiv 1 h1 y hy v hv (h'.injective_fderiv _ (smoothTransition_mem _) _
      (mem_image_of_mem _ hy) _ (ht y hy v hv) h0)
  · have hlk : (fun y => concat (fun s => k s y) (fun s => k' s (f 1 y)) r) =
        k (smoothTransition (2 * r)) := funext fun y => concat_of_le hr'
    rw [hl r hr', hlk, concat_of_le hr']
    exact hke _ (smoothTransition_mem _) y hy v hv
  · have h2 : fderiv ℝ (k' 0) (f 1 y) (fderiv ℝ (f 1) y v) = fderiv ℝ (k 1) y v := by
      have h3 := fderiv_apply_eq_of_eqOn (g := id) (hfd' 0 (f 1 y)) differentiableAt_id
        (fun z hz => h'.zero z hz) (mem_image_of_mem _ hy) (ht y hy v hv)
      rw [← hke' 0 h0 _ (mem_image_of_mem _ hy) _ (ht y hy v hv),
        h'.zero _ (mem_image_of_mem _ hy), h3, fderiv_id, ← hke 1 h1 y hy v hv]
      rfl
    have h3 : HasFDerivAt (fun y => concat (fun s => k s y) (fun s => k' s (f 1 y)) r) _ y :=
      (hkd (smoothTransition (2 * r)) y).hasFDerivAt.add
        (((hkd' _ (f 1 y)).hasFDerivAt.comp y (hfd 1 y).hasFDerivAt).sub
          ((hkd' 0 (f 1 y)).hasFDerivAt.comp y (hfd 1 y).hasFDerivAt))
    rw [hrd r hr' y hy v hv, h3.fderiv]
    have h4 := hr r hr' hy
    beta_reduce at h4
    rw [h4, hke' _ (smoothTransition_mem _) _ (mem_image_of_mem _ hy) _ (ht y hy v hv),
      smoothTransition.one_of_one_le (x := 2 * r) (by linarith)]
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, h2]
    ring

variable {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L L' L'' : Set E} {a a' a'' : E → ℝ}

/-- **Joined submanifolds can be joined to further ones.** -/
theorem AreJoined.trans (h : AreJoined η F L a L' a') (h' : AreJoined η F' L' a' L'' a'')
    (hF : ∀ r ∈ Icc (0 : ℝ) (1 / 2), F (smoothTransition (2 * r)) = F'' r)
    (hF' : ∀ r ∈ Icc (1 / 2 : ℝ) 1, F' (smoothTransition (2 * r - 1)) = F'' r) :
    AreJoined η F'' L a L'' a'' := by
  obtain ⟨f, θ, hf, h0, rfl, h1⟩ := h
  obtain ⟨f', θ', hf', h0', rfl, h1'⟩ := h'
  have hθ : ∀ y ∈ L, θ y 1 = θ' (f 1 y) 0 := fun y hy =>
    (h1 y hy).symm.trans (h0' _ (mem_image_of_mem _ hy)).symm
  have hff : ∀ y ∈ L, f 1 y = f' 0 (f 1 y) := fun y hy =>
    (hf'.zero _ (mem_image_of_mem _ hy)).symm
  have hi : ∀ r, 1 / 2 ≤ r → (fun y => concat (fun s => f s y) (fun s => f' s (f 1 y)) r) '' L =
      f' (smoothTransition (2 * r - 1)) '' (f 1 '' L) := fun r hr => by
    rw [image_image]
    exact image_congr fun y hy => concat_of_ge (hff y hy) hr
  refine ⟨_, fun y r => concat (θ y) (θ' (f 1 y)) r,
    ⟨hf.toIsExactPath.trans hf'.toIsExactPath hF hF', ?_, fun y hy r hr => ?_⟩, fun y hy => ?_, ?_,
    fun y hy => ?_⟩
  · have hc := smoothTransition.continuous
    have hf1 : Continuous (f 1) := (hf.contDiff.comp (contDiff_prodMk_right 1)).continuous
    refine (hf.continuousOn.comp (f := fun p : E × ℝ => (p.1, smoothTransition (2 * p.2)))
      (by fun_prop) fun p hp => ⟨hp.1, smoothTransition_mem _⟩).add
      ((hf'.continuousOn.comp (f := fun p : E × ℝ => (f 1 p.1, smoothTransition (2 * p.2 - 1)))
        (by fun_prop) fun p hp => ⟨mem_image_of_mem _ hp.1, smoothTransition_mem _⟩).sub
        (hf'.continuousOn.comp (f := fun p : E × ℝ => (f 1 p.1, (0 : ℝ)))
          (by fun_prop) fun p hp => ⟨mem_image_of_mem _ hp.1, left_mem_Icc.2 zero_le_one⟩))
  · rcases le_total r (1 / 2) with hr' | hr'
    · have hl : (fun y => concat (fun s => f s y) (fun s => f' s (f 1 y)) r) =
          f (smoothTransition (2 * r)) := funext fun y => concat_of_le hr'
      rw [hl, concat_of_le hr', concat_of_le hr']
      exact hf.hasSquaredPhase y hy _ (smoothTransition_mem _)
    · rw [hi r hr', concat_of_ge (hff y hy) hr', concat_of_ge (hθ y hy) hr']
      exact hf'.hasSquaredPhase _ (mem_image_of_mem _ hy) _ (smoothTransition_mem _)
  · beta_reduce
    rw [concat_of_le (by norm_num), mul_zero, smoothTransition.zero, h0 y hy]
  · rw [hi 1 (by norm_num), smoothTransition.one_of_one_le (by norm_num)]
  · beta_reduce
    rw [concat_of_ge (hff y hy) (by norm_num), concat_of_ge (hθ y hy) (by norm_num),
      smoothTransition.one_of_one_le (by norm_num), h1' _ (mem_image_of_mem _ hy)]

/-- **Joined submanifolds are joined in the other direction** over the reversed family. -/
theorem AreJoined.symm [FiniteDimensional ℂ E] (h : AreJoined η F L a L' a') :
    AreJoined η (fun r => F (1 - r)) L' a' L a := by
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hr : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → 1 - r ∈ Icc (0 : ℝ) 1 := fun h =>
    ⟨sub_nonneg.2 h.2, sub_le_self 1 h.1⟩
  obtain ⟨f, θ, hf, h0, rfl, h1⟩ := h
  obtain ⟨k, hk, hke⟩ := hf.exact
  obtain ⟨ρ, hρ, hρf⟩ := hf.exists_leftInverse h01
  have hs : ContDiff ℝ ∞ fun p : ℝ × E => (1 - p.1, p.2) := by fun_prop
  have h2 : IsExactPath d (fun _ => L) L fun _ => id :=
    { hf.start with mapsTo := fun _ _ => mapsTo_id L }
  have h3 := h2.comp (Φ := fun r => f (1 - r)) (Ψ := ρ) (F' := fun r => F (1 - r)) (c := fun _ => 0)
    (κ := fun r => k (1 - r)) (hf.contDiff.comp hs) hρ (by simpa using hρf)
    (fun r h => hf.mapsTo _ (hr h)) (fun r h => hf.injOn _ (hr h))
    (fun r h => hf.injective_fderiv _ (hr h)) contDiff_const (hk.comp hs)
    fun r h y hy v hv => by rw [hke _ (hr h) y hy v hv, zero_mul, zero_add]
  simp only [sub_zero, id_eq] at h3
  refine ⟨_, fun z r => θ (ρ z) (1 - r), ⟨h3, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact hf.continuousOn.comp (f := fun p : E × ℝ => (ρ p.1, 1 - p.2))
      (by have := hρ.continuous; fun_prop) (by
        rintro ⟨_, r⟩ ⟨⟨y, hy, rfl⟩, h⟩
        exact ⟨by simpa only [hρf y hy] using hy, hr h⟩)
  · rintro _ ⟨y, hy, rfl⟩ r h
    have h4 : (fun z => f (1 - r) (ρ z)) '' (f 1 '' L) = f (1 - r) '' L := by
      rw [image_image]
      exact image_congr fun z hz => congrArg _ (hρf z hz)
    rw [h4, hρf y hy]
    exact hf.hasSquaredPhase y hy _ (hr h)
  · rintro _ ⟨y, hy, rfl⟩
    simp only [hρf y hy, sub_zero, h1 y hy]
  · rw [image_image, sub_self]
    exact (image_congr fun y hy => by rw [hρf y hy, hf.zero y hy]).trans (image_id' L)
  · rintro _ ⟨y, hy, rfl⟩
    simp only [sub_self, hρf y hy, hf.zero y hy, h0 y hy]

/-- The first of two joined submanifolds is graded. -/
theorem AreJoined.isGrading_left (h : AreJoined η F L a L' a') : IsGrading η L a := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨f, θ, hf, h0, -, -⟩ := h
  refine ⟨(hf.continuousOn.comp (f := fun y : E => (y, (0 : ℝ))) (by fun_prop)
    fun y hy => ⟨hy, h01⟩).congr fun y hy => (h0 y hy).symm, fun y hy => ?_⟩
  have h1 := hf.hasSquaredPhase y hy 0 h01
  rwa [image_congr hf.zero, image_id', hf.zero y hy, h0 y hy] at h1

/-- The second of two joined submanifolds is graded. -/
theorem AreJoined.isGrading_right [FiniteDimensional ℂ E] (h : AreJoined η F L a L' a') :
    IsGrading η L' a' :=
  h.symm.isGrading_left

/-- A graded exact Lagrangian submanifold is joined to itself. -/
theorem areJoined_self {Y : Set E} (h : IsExactPath d (fun _ => Y) L fun _ => id)
    (ha : IsGrading η L a) : AreJoined η (fun _ => Y) L a L a :=
  ⟨fun _ => id, fun y _ => a y, ⟨h, ha.1.comp continuousOn_fst fun _ hp => hp.1, fun y hy r _ => by
    rw [image_id]
    exact ha.2 y hy⟩, fun _ _ => rfl, image_id L, fun _ _ => rfl⟩

/-- The grading of a submanifold continues along maps that fix its points. -/
theorem isGradingAlong_of_eqOn (ha : IsGrading η L a)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, EqOn (f s) id L) : IsGradingAlong η L f fun y _ => a y :=
  IsGradingAlong.congr (f := fun _ => id) ⟨ha.1.comp continuousOn_fst fun _ hp => hp.1,
    fun y hy s _ => by
      rw [image_id]
      exact ha.2 y hy⟩ hf

section Square

variable {B W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {G : B × E → W} {b : ℝ × ℝ → B}

/-- Transport along a constant path without rescaling is the identity. -/
theorem eqOn_evolution {σ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ → E → E}
    (hφ : IsEvolution G b σ (Icc 0 1) (Icc 0 1) φ) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hσ : σ q = 0)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, b (q, s) = b (q, 0)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    EqOn (φ q 0 s) id (level G (b (q, 0))) := fun y hy =>
  (hφ.unique q hq 0 1 Subset.rfl (fun _ => y) (fun t ht => ⟨(congrArg (level G) (hb t ht)).ge hy,
    0, hasDerivWithinAt_const _ _ _, fun v _ => by simp [hσ]⟩) s hs).symm

/-- **Deformation of the family**: the path of parameters over which submanifolds are joined may be
deformed with fixed ends. -/
theorem AreJoined.of_square [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [FiniteDimensional ℝ B] {O : Set B}
    (hG : IsTameFamily G O) (hη : IsVolumeFamily G O η) (hb : ContDiff ℝ ∞ b)
    (hbO : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, b (r, s) ∈ O)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, b (0, s) = b (0, 0)) (h1 : ∀ s ∈ Icc (0 : ℝ) 1, b (1, s) = b (1, 0))
    (h : AreJoined η (fun r => level G (b (r, 0))) L a L' a') :
    AreJoined η (fun r => level G (b (r, 1))) L a L' a' := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨φ, hφ⟩ := hG.exists_isEvolution
    ((isCompact_Icc.prod isCompact_Icc).image hb.continuous : IsCompact (b '' Icc 0 1 ×ˢ Icc 0 1))
    (image_subset_iff.2 fun p hp => hbO p.1 hp.1 p.2 hp.2) hb (σ := fun _ => 0) contDiff_const
    (S := Icc 0 1) ordConnected_Icc fun r hr s hs => mem_image_of_mem b ⟨hr, hs⟩
  have hL : L ⊆ level G (b (0, 0)) := by
    obtain ⟨f, θ, hf, -⟩ := h
    exact fun y hy => hf.zero y hy ▸ hf.mapsTo 0 h00 hy
  have hL' : L' ⊆ level G (b (1, 0)) := by
    obtain ⟨f, θ, hf, -, rfl, -⟩ := h
    exact (hf.mapsTo 1 h11).image_subset
  have e0 : ∀ s ∈ Icc (0 : ℝ) 1, EqOn (φ 0 0 s) id L := fun s hs =>
    (eqOn_evolution hφ h00 rfl h0 hs).mono hL
  have e1 : ∀ s ∈ Icc (0 : ℝ) 1, EqOn (φ 1 0 s) id L' := fun s hs =>
    (eqOn_evolution hφ h11 rfl h1 hs).mono hL'
  have h2 := h.transport hη hG contDiff_const hφ hbO (isGradingAlong_of_eqOn h.isGrading_left e0)
    (fun _ _ => rfl) (isGradingAlong_of_eqOn h.isGrading_right e1) (fun _ _ => rfl) (a₁ := a)
    (a₁' := a') (fun y hy => congrArg a (e0 1 h11 hy)) fun y hy => congrArg a' (e1 1 h11 hy)
  rwa [(e0 1 h11).image_eq, (e1 1 h11).image_eq, image_id, image_id] at h2

end Square

end FurtherTheory.SymplecticKhovanov
