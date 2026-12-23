/-
Restrictions of smooth functions, and averages over a family of cocompact groups.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Parametrix

/-!
# Averages in smooth families

The members of a family of cocompact groups are parametrised by a subset of a vector space.  A
function of the parameter is smooth if near every parameter it is the restriction of a smooth
function.  Averages over the groups are smooth in this sense.

## Main definitions

* `FurtherTheory.Faithful.IsSmoothWithin`

## Main results

* `FurtherTheory.Faithful.IsFactorFamily.isSmoothWithin_average_sub`
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

section Smooth

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f g : X → Y} {s : Set X} {x : X}

/-- Near `x` the function is on `s` the restriction of a smooth function. -/
def IsSmoothWithin (f : X → Y) (s : Set X) (x : X) : Prop :=
  ∃ F : X → Y, ContDiffAt ℝ ∞ F x ∧ f =ᶠ[𝓝[s] x] F

/-- A function that is smooth within a neighbourhood is smooth. -/
theorem IsSmoothWithin.contDiffAt (hf : IsSmoothWithin f s x) (hs : s ∈ 𝓝 x) :
    ContDiffAt ℝ ∞ f x := by
  obtain ⟨F, hF, hfF⟩ := hf
  exact hF.congr_of_eventuallyEq (nhdsWithin_eq_nhds.2 hs ▸ hfF)

/-- A smooth function is smooth within every set. -/
theorem _root_.ContDiffAt.isSmoothWithin (hf : ContDiffAt ℝ ∞ f x) : IsSmoothWithin f s x :=
  ⟨f, hf, EventuallyEq.rfl⟩

/-- The smoothness depends only on the function on the set. -/
theorem IsSmoothWithin.congr (hf : IsSmoothWithin f s x) (h : g =ᶠ[𝓝[s] x] f) :
    IsSmoothWithin g s x := by
  obtain ⟨F, hF, hfF⟩ := hf
  exact ⟨F, hF, h.trans hfF⟩

/-- The smoothness within a smaller set. -/
theorem IsSmoothWithin.mono {t : Set X} (hf : IsSmoothWithin f t x) (hs : s ⊆ t) :
    IsSmoothWithin f s x := by
  obtain ⟨F, hF, hfF⟩ := hf
  exact ⟨F, hF, nhdsWithin_mono x hs hfF⟩

/-- The value of a smooth function of two functions. -/
theorem IsSmoothWithin.comp₂ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : X → Z}
    {B : Y × Z → W} (hf : IsSmoothWithin f s x) (hk : IsSmoothWithin k s x) (hx : x ∈ s)
    (hB : ContDiffAt ℝ ∞ B (f x, k x)) : IsSmoothWithin (fun y => B (f y, k y)) s x := by
  obtain ⟨F, hF, hfF⟩ := hf
  obtain ⟨K, hK, hkK⟩ := hk
  refine ⟨fun y => B (F y, K y), ?_, by filter_upwards [hfF, hkK] with y h1 h2; rw [h1, h2]⟩
  rw [hfF.self_of_nhdsWithin hx, hkK.self_of_nhdsWithin hx] at hB
  exact hB.comp x (hF.prodMk hK)

/-- The difference of two smooth functions. -/
theorem IsSmoothWithin.sub (hf : IsSmoothWithin f s x) (hg : IsSmoothWithin g s x) :
    IsSmoothWithin (fun y => f y - g y) s x := by
  obtain ⟨F, hF, hfF⟩ := hf
  obtain ⟨G, hG, hgG⟩ := hg
  exact ⟨fun y => F y - G y, hF.sub hG, by filter_upwards [hfF, hgG] with y h1 h2; rw [h1, h2]⟩

/-- The product of two smooth functions. -/
theorem IsSmoothWithin.mul {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] {f g : X → B}
    (hf : IsSmoothWithin f s x) (hg : IsSmoothWithin g s x) :
    IsSmoothWithin (fun y => f y * g y) s x := by
  obtain ⟨F, hF, hfF⟩ := hf
  obtain ⟨G, hG, hgG⟩ := hg
  exact ⟨fun y => F y * G y, hF.mul hG, by filter_upwards [hfF, hgG] with y h1 h2; rw [h1, h2]⟩

/-- The composition with a smooth map that respects the sets. -/
theorem IsSmoothWithin.comp {t : Set Z} {z : Z} {φ : Z → X} (hf : IsSmoothWithin f s (φ z))
    (hφ : ContDiffAt ℝ ∞ φ z) (hs : ∀ᶠ y in 𝓝[t] z, φ y ∈ s) :
    IsSmoothWithin (fun y => f (φ y)) t z := by
  obtain ⟨F, hF, hfF⟩ := hf
  refine ⟨fun y => F (φ y), hF.comp z hφ, ?_⟩
  exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hs).eventually hfF

/-- A function that is smooth within a set is continuous within it. -/
theorem IsSmoothWithin.continuousWithinAt (hf : IsSmoothWithin f s x) (hx : x ∈ s) :
    ContinuousWithinAt f s x := by
  obtain ⟨F, hF, hfF⟩ := hf
  exact hF.continuousAt.continuousWithinAt.congr_of_eventuallyEq hfF (hfF.self_of_nhdsWithin hx)

end Smooth

variable {Γ : Type*} [Group Γ] {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℂ A] {R : Set E} {x₀ : E} {ι : E → Γ →* SL(2, ℝ)}
  {m : Γ → E → ℂ → ℂ} {j : Γ → E → ℂ → A}

namespace IsFactorFamily

/-- A family with additional parameters. -/
theorem prodMk {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (h : IsFactorFamily R x₀ ι m j) (y₀ : E') :
    IsFactorFamily (R ×ˢ univ) (x₀, y₀) (fun p : E × E' => ι p.1) (fun γ p => m γ p.1)
      fun γ p => j γ p.1 where
  mem := ⟨h.mem, mem_univ _⟩
  isProperCocompact := h.isProperCocompact
  continuousWithinAt γ i k := ContinuousWithinAt.comp (x := (x₀, y₀)) (f := Prod.fst)
    (g := fun x => (ι x γ).1 i k) (h.continuousWithinAt γ i k) continuousWithinAt_fst
    fun _ hp => hp.1
  contDiffAt_moebius γ z hz := (h.contDiffAt_moebius γ z hz).comp ((x₀, y₀), z)
    (f := fun p : (E × E') × ℂ => (p.1.1, p.2)) (by fun_prop)
  contDiffAt_factor γ z hz := (h.contDiffAt_factor γ z hz).comp ((x₀, y₀), z)
    (f := fun p : (E × E') × ℂ => (p.1.1, p.2)) (by fun_prop)
  eq_moebius p hp := h.eq_moebius p.1 hp.1
  isFactor p hp := h.isFactor p.1 hp.1
  differentiableOn p hp := h.differentiableOn p.1 hp.1

/-- **Averages are smooth in the family**, also after a function is subtracted that makes the term
of the unit element smooth. -/
theorem isSmoothWithin_average_sub (h : IsFactorFamily R x₀ ι m j) {g : E → ℂ → A} {L : Set ℂ}
    (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet)
    (hgL : ∀ᶠ x in 𝓝[R] x₀, Function.support (g x) ⊆ L) {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hg : ∀ γ ≠ 1, ContDiffAt ℝ ∞ (Function.uncurry g) (x₀, moebius (ι x₀ γ) z)) {P : E × ℂ → A}
    (h1 : ContDiffAt ℝ ∞ (fun p => g p.1 p.2 - P p) (x₀, z)) :
    IsSmoothWithin (fun p => average (ι p.1) (fun γ => j γ p.1) (g p.1) p.2 - P p) (R ×ˢ univ)
      (x₀, z) := by
  classical
  obtain ⟨K, hK, hKn, hKU⟩ := exists_compact_between (isCompact_singleton (x := z))
    isOpen_upperHalfPlaneSet (singleton_subset_iff.2 hz)
  obtain ⟨S, hS⟩ := h.exists_finset hK hKU hL hLU
  refine ⟨fun p => ∑ γ ∈ S.erase 1, j γ p.1 p.2 * g p.1 (m γ p.1 p.2) + (g p.1 p.2 - P p),
    (ContDiffAt.sum fun γ hγ => (h.contDiffAt_factor γ z hz).mul ?_).add h1, ?_⟩
  · refine ContDiffAt.comp (g := Function.uncurry g) (x₀, z)
      (f := fun p : E × ℂ => (p.1, m γ p.1 p.2)) ?_
      (contDiffAt_fst.prodMk (h.contDiffAt_moebius γ z hz))
    rw [h.eq_moebius x₀ h.mem γ z hz]
    exact hg γ (Finset.ne_of_mem_erase hγ)
  · have h2 : ∀ᶠ p : E × ℂ in 𝓝[R ×ˢ univ] (x₀, z), (p.1 ∈ R ∧ Function.support (g p.1) ⊆ L ∧
        ∀ z ∈ K, ∀ γ, moebius (ι p.1 γ) z ∈ L → γ ∈ S) ∧ p.2 ∈ K := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact (eventually_mem_nhdsWithin.and (hgL.and hS)).prod_mk
        (mem_interior_iff_mem_nhds.1 (hKn rfl))
    filter_upwards [h2] with p hp
    obtain ⟨⟨hR, hgL, hS⟩, hK⟩ := hp
    have hU := hKU hK
    have e1 : j 1 p.1 p.2 * g p.1 (moebius (ι p.1 1) p.2) = g p.1 p.2 := by
      rw [(h.isFactor _ hR).one_eq _ hU, one_mul, map_one, moebius_one hU]
    rw [average_eq_sum (S := insert 1 (S.erase 1)) (fun γ hγ => ?_) hgL,
      Finset.sum_insert (Finset.notMem_erase 1 S), e1, add_comm, add_sub_assoc]
    · refine congrArg (· + _) (Finset.sum_congr rfl fun γ _ => ?_)
      rw [h.eq_moebius _ hR γ _ hU]
    · rw [Finset.mem_insert, Finset.mem_erase]
      exact (em (γ = 1)).imp_right fun h1 => ⟨h1, hS _ hK γ hγ⟩

end IsFactorFamily

end FurtherTheory.Faithful

end
