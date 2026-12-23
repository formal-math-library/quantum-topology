/-
Quasiconformal homeomorphisms of the closed disc.
-/
import Canon.Lemmas.Kleinian.Uniformisation.LineWeak
import Canon.Lemmas.Kleinian.Uniformisation.Uniformised.Symmetric
import Canon.Lemmas.MeasurableRiemannMapping.CoefficientLimit
import Canon.Lemmas.RiemannSurface.CayleyDisc

/-!
# Quasiconformal homeomorphisms of the closed disc

A homeomorphism of the plane that preserves the upper half plane is one of the closed disc in the
Cayley coordinate.

## Main definitions

* `FurtherProofs.BorderedCells.IsDiscHomeo`: a homeomorphism of the closed disc and its inverse.
* `FurtherProofs.BorderedCells.IsUpperMap`: homeomorphisms preserving the upper half plane.
* `FurtherProofs.BorderedCells.discMap`: a map of the plane in the Cayley coordinate.

## Main results

* `FurtherProofs.BorderedCells.IsUpperMap.isDiscHomeo`: the homeomorphism of the closed disc.
* `FurtherProofs.BorderedCells.tendsto_discMap`: convergence in the Cayley coordinate.
-/

open Bornology Complex Set Filter Metric Topology
open Canon.Models.CayleyDisc (cayley invCayley centre)
open Kleinian.Uniformisation StableMappingClass.Moduli MeasurableRiemann
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FurtherProofs.BorderedCells

/-- A homeomorphism of the closed unit disc that preserves the open disc, and its inverse. -/
structure IsDiscHomeo (θ η : ℂ → ℂ) : Prop where
  /-- The map is continuous. -/
  continuousOn : ContinuousOn θ (closedBall 0 1)
  /-- So is the inverse. -/
  continuousOn_inv : ContinuousOn η (closedBall 0 1)
  /-- The map preserves the disc. -/
  mapsTo : MapsTo θ (closedBall 0 1) (closedBall 0 1)
  /-- So does the inverse. -/
  mapsTo_inv : MapsTo η (closedBall 0 1) (closedBall 0 1)
  /-- They are inverse to each other. -/
  invOn : InvOn η θ (closedBall 0 1) (closedBall 0 1)
  /-- The open disc is preserved. -/
  mem_ball_iff : ∀ z ∈ closedBall (0 : ℂ) 1, θ z ∈ ball (0 : ℂ) 1 ↔ z ∈ ball (0 : ℂ) 1

/-- The inverse of a homeomorphism of the disc. -/
theorem IsDiscHomeo.symm {θ η : ℂ → ℂ} (h : IsDiscHomeo θ η) : IsDiscHomeo η θ :=
  ⟨h.continuousOn_inv, h.continuousOn, h.mapsTo_inv, h.mapsTo, h.invOn.symm, fun z hz => by
    rw [← h.mem_ball_iff _ (h.mapsTo_inv hz), h.invOn.2 hz]⟩

/-! ### The Cayley coordinate -/

/-- The coordinate is infinite at the centre only. -/
theorem tendsto_cayley_centre : Tendsto (cayley false) (𝓝[≠] (-1)) (cobounded ℂ) := by
  have h : Tendsto (fun z : ℂ => (cayley false z)⁻¹) (𝓝[≠] (-1)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun z : ℂ => (-1 - z) / (I * (-1 + z))) (-1) :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num [I_ne_zero])
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {-1}ᶜ))
      simpa [cayley, centre] using this
    · have h1 : ∀ᶠ z : ℂ in 𝓝[≠] (-1), z ≠ 1 :=
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num))
      filter_upwards [h1, self_mem_nhdsWithin] with z hz1 hz
      have h2 : (-1 : ℂ) + z ≠ 0 := fun h => hz1 (by linear_combination h)
      have h3 : (-1 : ℂ) - z ≠ 0 := fun h => hz (mem_singleton_iff.2 (by linear_combination -h))
      simp [cayley, centre, h2, h3, I_ne_zero]
  have h2 := tendsto_inv₀_nhdsNE_zero.comp h
  simpa [Function.comp_def] using h2

/-- At infinity the inverse coordinate tends to the centre. -/
theorem tendsto_invCayley_cobounded : Tendsto (invCayley false) (cobounded ℂ) (𝓝 (-1)) := by
  have h : Tendsto (fun w : ℂ => -1 + 2 * I * (w + I)⁻¹) (cobounded ℂ) (𝓝 (-1 + 2 * I * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_inv₀_cobounded.comp (tendsto_add_const_cobounded I)))
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  have h1 : ∀ᶠ w : ℂ in cobounded ℂ, w ≠ -I :=
    isBounded_def.1 isBounded_singleton
  filter_upwards [h1] with w hw
  have h2 : w + I ≠ 0 := fun h => hw (eq_neg_of_add_eq_zero_left h)
  simp only [invCayley, centre, Bool.false_eq_true, if_false]
  field_simp
  ring

/-- The coordinate of the closed disc without the centre is in the closed upper half plane. -/
theorem im_cayley_nonneg {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : 0 ≤ (cayley false z).im :=
  Canon.Models.CayleyDisc.im_cayley_nonneg false ⟨z, hz⟩

/-- The coordinate of the open disc is in the open upper half plane. -/
theorem im_cayley_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < (cayley false z).im := by
  rw [mem_ball_zero_iff] at hz
  have h1 : centre false - z ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h, Canon.Models.CayleyDisc.norm_centre] at hz
    exact lt_irrefl _ hz
  rw [Canon.Models.CayleyDisc.im_cayley]
  exact div_pos (by nlinarith [norm_nonneg z]) (by positivity)

/-- The open upper half plane is carried to the open disc. -/
theorem invCayley_mem_ball {w : ℂ} (hw : 0 < w.im) : invCayley false w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Canon.Models.CayleyDisc.norm_invCayley,
    div_lt_one (norm_pos_iff.2 (Canon.Models.CayleyDisc.add_I_ne_zero hw.le)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp only [normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im]
  nlinarith

/-- A map of the plane in the Cayley coordinate on the disc. -/
def discMap (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = -1 then -1 else invCayley false (f (cayley false z))

/-- The value at the centre of the coordinate. -/
@[simp]
theorem discMap_neg_one (f : ℂ → ℂ) : discMap f (-1) = -1 :=
  if_pos rfl

/-- The value at another point. -/
theorem discMap_of_ne {f : ℂ → ℂ} {z : ℂ} (hz : z ≠ -1) :
    discMap f z = invCayley false (f (cayley false z)) :=
  if_neg hz

/-- Maps of the plane that converge, uniformly near each point of the closed upper half plane and
at infinity, do so in the Cayley coordinate. -/
theorem tendsto_discMap {ι : Type*} {l : Filter ι} {f : ι → ℂ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ w, 0 ≤ w.im → 0 ≤ (g w).im)
    (hlim : ∀ w, Tendsto (fun a : ι × ℂ => f a.1 a.2) (l ×ˢ 𝓝 w) (𝓝 (g w)))
    (hinf : Tendsto (fun a : ι × ℂ => f a.1 a.2) (l ×ˢ cobounded ℂ) (cobounded ℂ))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    Tendsto (fun a : ι × ℂ => discMap (f a.1) a.2) (l ×ˢ 𝓝 z) (𝓝 (discMap g z)) := by
  rcases eq_or_ne z (-1) with rfl | h1
  · rw [← nhdsNE_sup_pure, Filter.prod_sup, discMap_neg_one]
    refine Tendsto.sup ?_ ?_
    · have h := tendsto_invCayley_cobounded.comp (hinf.comp
        ((tendsto_id (x := l)).prodMap tendsto_cayley_centre))
      refine h.congr' ?_
      filter_upwards [(tendsto_snd (f := l) (g := 𝓝[≠] (-1 : ℂ))).eventually
        self_mem_nhdsWithin] with a ha
      exact (discMap_of_ne ha).symm
    · have h : ∀ᶠ a in l ×ˢ pure (-1 : ℂ), a.2 = -1 :=
        tendsto_snd.eventually (p := fun b : ℂ => b = -1) (eventually_pure.2 rfl)
      exact tendsto_const_nhds.congr' (h.mono fun a ha => by simp only [ha, discMap_neg_one])
  · have h2 : ∀ᶠ a in l ×ˢ 𝓝 z, a.2 ≠ -1 := tendsto_snd.eventually (isOpen_ne.mem_nhds h1)
    have hc : ContinuousAt (cayley false) z := by
      have h0 : centre false - z ≠ 0 := fun h => h1 (by
        rw [← sub_eq_zero.1 h]; simp [centre])
      exact ContinuousAt.div (by fun_prop) (by fun_prop) h0
    have hi : ContinuousAt (invCayley false) (g (cayley false z)) :=
      ContinuousAt.div (by fun_prop) (by fun_prop)
        (Canon.Models.CayleyDisc.add_I_ne_zero (hg _ (im_cayley_nonneg hz)))
    rw [discMap_of_ne h1]
    exact (hi.tendsto.comp ((hlim _).comp ((tendsto_id (x := l)).prodMap hc))).congr'
      (h2.mono fun a ha => (discMap_of_ne ha).symm)

/-! ### Homeomorphisms that preserve the upper half plane -/

/-- A homeomorphism of the plane that commutes with conjugation and preserves the upper half
plane. -/
structure IsUpperMap (h : ℂ ≃ₜ ℂ) : Prop where
  /-- It commutes with conjugation. -/
  map_conj : ∀ z, h (conj z) = conj (h z)
  /-- It preserves the upper half plane. -/
  im_pos_iff : ∀ z, 0 < (h z).im ↔ 0 < z.im

namespace IsUpperMap

variable {h : ℂ ≃ₜ ℂ}

/-- The inverse is of this kind. -/
protected theorem symm (hh : IsUpperMap h) : IsUpperMap h.symm :=
  ⟨fun z => h.injective (by rw [hh.map_conj, h.apply_symm_apply, h.apply_symm_apply]),
    fun z => by rw [← hh.im_pos_iff, h.apply_symm_apply]⟩

/-- The closed upper half plane is preserved. -/
theorem im_nonneg_iff (hh : IsUpperMap h) (z : ℂ) : 0 ≤ (h z).im ↔ 0 ≤ z.im := by
  have h1 := hh.im_pos_iff (conj z)
  rw [hh.map_conj, conj_im, conj_im, neg_pos, neg_pos] at h1
  rw [← not_lt, ← not_lt, h1]

/-- The homeomorphism in the Cayley coordinate is continuous. -/
theorem continuousOn_discMap (hh : IsUpperMap h) : ContinuousOn (discMap h) (closedBall 0 1) := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  have hc : Tendsto h (cobounded ℂ) (cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact]
    exact h.isClosedEmbedding.tendsto_cocompact
  exact (tendsto_discMap (l := pure ()) (f := fun _ => h) (fun w => (hh.im_nonneg_iff w).2)
    (fun w => (h.continuous.tendsto w).comp tendsto_snd) (hc.comp tendsto_snd) hz).comp
    (tendsto_const_pure.prodMk tendsto_id)

/-- The homeomorphism preserves the closed disc. -/
theorem mapsTo_discMap (hh : IsUpperMap h) :
    MapsTo (discMap h) (closedBall 0 1) (closedBall 0 1) := by
  intro z hz
  rcases eq_or_ne z (-1) with rfl | h1
  · simp
  · rw [discMap_of_ne h1, mem_closedBall_zero_iff]
    exact Canon.Models.CayleyDisc.norm_invCayley_le _ ((hh.im_nonneg_iff _).2 (im_cayley_nonneg hz))

/-- The inverse homeomorphism is the inverse in the Cayley coordinate. -/
theorem leftInvOn_discMap (hh : IsUpperMap h) :
    LeftInvOn (discMap h.symm) (discMap h) (closedBall 0 1) := by
  intro z hz
  rcases eq_or_ne z (-1) with rfl | h1
  · simp
  · obtain ⟨h2, h3⟩ := Canon.Models.CayleyDisc.cayley_invCayley (b := false)
      (Canon.Models.CayleyDisc.add_I_ne_zero ((hh.im_nonneg_iff _).2 (im_cayley_nonneg hz)))
    have hc : centre false = -1 := by simp [centre]
    rw [hc] at h2
    rw [discMap_of_ne h1, discMap_of_ne h2, h3, h.symm_apply_apply,
      Canon.Models.CayleyDisc.invCayley_cayley (by rwa [hc])]

/-- The homeomorphism carries the open disc to itself. -/
theorem discMap_mem_ball (hh : IsUpperMap h) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    discMap h z ∈ ball (0 : ℂ) 1 := by
  have h1 : z ≠ -1 := by rintro rfl; simp at hz
  rw [discMap_of_ne h1]
  exact invCayley_mem_ball ((hh.im_pos_iff _).2 (im_cayley_pos hz))

/-- **A homeomorphism of the plane that preserves the upper half plane is one of the closed
disc** in the Cayley coordinate. -/
theorem isDiscHomeo (hh : IsUpperMap h) : IsDiscHomeo (discMap h) (discMap h.symm) where
  continuousOn := hh.continuousOn_discMap
  continuousOn_inv := hh.symm.continuousOn_discMap
  mapsTo := hh.mapsTo_discMap
  mapsTo_inv := hh.symm.mapsTo_discMap
  invOn := ⟨hh.leftInvOn_discMap, by simpa using hh.symm.leftInvOn_discMap⟩
  mem_ball_iff z hz := by
    refine ⟨fun h1 => ?_, hh.discMap_mem_ball⟩
    rw [← hh.leftInvOn_discMap hz]
    exact hh.symm.discMap_mem_ball h1

end IsUpperMap

end FurtherProofs.BorderedCells
