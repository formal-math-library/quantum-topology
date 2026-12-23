/-
Concordances turned upside down: heights, critical points, level links and slabs.
-/
import Canon.Lemmas.Knot.Concordance.SlabJoined
import Canon.Lemmas.Knot.Concordance.SlabMap
import Canon.Lemmas.Knot.ConcordanceRelation

/-!
# Turning a concordance upside down

A concordance `F` from `K₀` to `K₁` turned upside down, `(t, u) ↦ (x, 1 - h)` with
`(x, h) = F (t, 1 - u)`, is a concordance from `K₁` to `K₀` (`Knot.IsConcordance.symm`).  This
file follows the height, its critical points, the level links and the slabs through this
symmetry, so that a statement about a slab with a minimum gives the mirror statement about a slab
with a maximum.

The reflection `(t, u) ↦ (t, 1 - u)` of the strip reverses the orientation of the plane and the
new height is `1 -` the old one; the two signs cancel in the Hamiltonian field, so the level
links of the concordance turned upside down are the level links of the concordance, with the same
directions.

## Main definitions

* `Knot.flipStrip`: the reflection `(t, u) ↦ (t, 1 - u)` of the parameter plane.
* `Knot.flipHeight g`: the function `(t, u) ↦ 1 - g (t, 1 - u)`.

## Main results

* `Knot.snd_rescale_neg_one`: the height of the concordance turned upside down is `flipHeight` of
  the height.
* `Knot.IsMaxAt.flipHeight`: maxima become minima.
* `Knot.IsSlabMap.rescale_neg_one`: a slab map turned upside down is a slab map over the mirror
  heights.
* `Knot.IsLevelLink.of_rescale_neg_one`: level links of the concordance turned upside down are
  level links of the concordance at the mirror height.
* `Knot.SlabJoined.of_flipHeight`: points joined inside a slab of the height turned upside down.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Knot

/-- The reflection `(t, u) ↦ (t, 1 - u)` of the parameter plane in the middle line of the
strip. -/
def flipStrip (p : ℝ × ℝ) : ℝ × ℝ := (p.1, 1 - p.2)

/-- The reflection of the strip is an involution. -/
theorem flipStrip_flipStrip (p : ℝ × ℝ) : flipStrip (flipStrip p) = p := by
  ext <;> simp [flipStrip]

/-- The reflection of the strip commutes with the deck translations. -/
theorem flipStrip_add_deck (p : ℝ × ℝ) (k : ℤ) : flipStrip (p + deck k) = flipStrip p + deck k := by
  ext <;> simp [flipStrip, deck]

/-- The linear part `(t, u) ↦ (t, -u)` of the reflection of the strip. -/
def flipStripL : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The value of the linear part of the reflection. -/
theorem flipStripL_apply (v : ℝ × ℝ) : flipStripL v = (v.1, -v.2) := rfl

/-- The linear part of the reflection is an involution. -/
theorem flipStripL_flipStripL (v : ℝ × ℝ) : flipStripL (flipStripL v) = v := by
  ext <;> simp [flipStripL_apply]

/-- The derivative of the reflection of the strip is its linear part. -/
theorem hasFDerivAt_flipStrip (p : ℝ × ℝ) : HasFDerivAt flipStrip flipStripL p := by
  have h : flipStrip = fun p => flipStripL p + (0, 1) := by
    funext p
    ext
    · simp [flipStrip, flipStripL_apply]
    · simp only [flipStrip, flipStripL_apply, Prod.snd_add]
      ring
  rw [h]
  exact flipStripL.hasFDerivAt.add_const _

/-- The reflection of the strip is smooth. -/
theorem contDiff_flipStrip : ContDiff ℝ ∞ flipStrip :=
  contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)

/-- The function `g` on the strip turned upside down: `(t, u) ↦ 1 - g (t, 1 - u)`. -/
def flipHeight (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := 1 - g (flipStrip p)

section Derivatives

variable {g : ℝ × ℝ → ℝ}

/-- The derivative of a function turned upside down. -/
theorem fderiv_flipHeight (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    fderiv ℝ (flipHeight g) p = -(fderiv ℝ g (flipStrip p)).comp flipStripL :=
  (((hg (flipStrip p)).hasFDerivAt.comp p (hasFDerivAt_flipStrip p)).const_sub 1).fderiv

/-- The critical points of a function turned upside down are the mirror images of its critical
points. -/
theorem fderiv_flipHeight_eq_zero_iff (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    fderiv ℝ (flipHeight g) p = 0 ↔ fderiv ℝ g (flipStrip p) = 0 := by
  rw [fderiv_flipHeight hg]
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A (flipStripL v)) h
    simpa [flipStripL_flipStripL] using h1
  · intro h
    rw [h]
    simp

/-- The second derivative of a function turned upside down. -/
theorem fderiv_fderiv_flipHeight (hg : ContDiff ℝ ∞ g) (p v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (flipHeight g)) p v w =
      -fderiv ℝ (fderiv ℝ g) (flipStrip p) (flipStripL v) (flipStripL w) := by
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hfd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  let Λ : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ × ℝ →L[ℝ] ℝ :=
    -(ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) ℝ).flip flipStripL
  have h1 : fderiv ℝ (flipHeight g) = fun q => Λ (fderiv ℝ g (flipStrip q)) := by
    funext q
    rw [fderiv_flipHeight hgd]
    rfl
  have h2 : HasFDerivAt (fun q => Λ (fderiv ℝ g (flipStrip q)))
      (Λ.comp ((fderiv ℝ (fderiv ℝ g) (flipStrip p)).comp flipStripL)) p :=
    Λ.hasFDerivAt.comp p ((hfd (flipStrip p)).hasFDerivAt.comp p (hasFDerivAt_flipStrip p))
  rw [h1, h2.fderiv]
  rfl

/-- The Hamiltonian field of a function turned upside down is the mirror image of its
Hamiltonian field: the reflection reverses the orientation of the plane and the function changes
sign. -/
theorem hamiltonian_flipHeight (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    hamiltonian (flipHeight g) p = flipStripL (hamiltonian g (flipStrip p)) := by
  have h1 : fderiv ℝ g (flipStrip p) (0, -1) = -fderiv ℝ g (flipStrip p) (0, 1) := by
    rw [← map_neg]
    simp
  ext
  · simp [hamiltonian, fderiv_flipHeight hg, flipStripL_apply, h1]
  · simp [hamiltonian, fderiv_flipHeight hg, flipStripL_apply]

/-- A nondegenerate maximum of a function is a nondegenerate minimum of the function turned
upside down. -/
theorem IsMaxAt.flipHeight (hg : ContDiff ℝ ∞ g) {c : ℝ × ℝ} (h : IsMaxAt g c) :
    IsMinAt (flipHeight g) (flipStrip c) := by
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  refine ⟨(fderiv_flipHeight_eq_zero_iff hgd _).2 (by rw [flipStrip_flipStrip]; exact h.1),
    fun v hv => ?_⟩
  rw [fderiv_fderiv_flipHeight hg, flipStrip_flipStrip]
  have hv' : flipStripL v ≠ 0 := fun h0 => hv (by rw [← flipStripL_flipStripL v, h0, map_zero])
  linarith [h.2 _ hv']

end Derivatives

/-- Points joined inside a slab of a function turned upside down are mirror images of points
joined inside the mirror slab of the function. -/
theorem SlabJoined.of_flipHeight {g : ℝ × ℝ → ℝ} {a b : ℝ} {p q : ℝ × ℝ}
    (h : SlabJoined (flipHeight g) (1 - b) (1 - a) p q) :
    SlabJoined g a b (flipStrip p) (flipStrip q) := by
  obtain ⟨δ, hδ, hmem, h0, k, hk⟩ := h
  refine ⟨fun r => flipStrip (δ r), contDiff_flipStrip.continuous.comp hδ, fun r hr => ?_, ?_, k,
    ?_⟩
  · have h1 := hmem r hr
    simp only [flipHeight, mem_Icc] at h1
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  · show flipStrip (δ 0) = flipStrip p
    rw [h0]
  · show flipStrip (δ 1) = flipStrip q + deck k
    rw [hk, flipStrip_add_deck]

section Concordance

/-- The value of a concordance turned upside down. -/
theorem rescale_neg_one_apply {M : Type*} (F : ℝ × ℝ → M × ℝ) (p : ℝ × ℝ) :
    Annulus.rescale (-1) 1 (-1) 1 F p = ((F (flipStrip p)).1, 1 - (F (flipStrip p)).2) := by
  have h : ((p.1, -1 * p.2 + 1) : ℝ × ℝ) = flipStrip p := by
    simp only [flipStrip, Prod.mk.injEq, true_and]
    ring
  show ((F (p.1, -1 * p.2 + 1)).1, -1 * (F (p.1, -1 * p.2 + 1)).2 + 1) = _
  rw [h]
  congr 1
  ring

/-- The height of a concordance turned upside down is its height turned upside down. -/
theorem snd_rescale_neg_one {M : Type*} (F : ℝ × ℝ → M × ℝ) :
    (fun p => (Annulus.rescale (-1) 1 (-1) 1 F p).2) = flipHeight fun p => (F p).2 := by
  funext p
  rw [rescale_neg_one_apply]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × ℝ → E × ℝ}

/-- A height function on the periodic strip turned upside down is a height function on the
periodic strip. -/
theorem IsAnnulusHeight.flipHeight {g : ℝ × ℝ → ℝ} (hg : IsAnnulusHeight g) :
    IsAnnulusHeight (flipHeight g) := by
  obtain ⟨h1, h2, ⟨ε₀, hε₀, h3⟩, ⟨ε₁, hε₁, h4⟩, h5⟩ := hg
  refine ⟨contDiff_const.sub (h1.comp contDiff_flipStrip), fun t u => ?_,
    ⟨ε₁, hε₁, fun t u hu => ?_⟩, ⟨ε₀, hε₀, fun t u hu => ?_⟩, fun t u hu0 hu1 => ?_⟩
  · show 1 - g (t + 2 * Real.pi, 1 - u) = 1 - g (t, 1 - u)
    rw [h2]
  · show 1 - g (t, 1 - u) = u
    rw [h4 t _ (by linarith)]
    ring
  · show 1 - g (t, 1 - u) = u
    rw [h3 t _ (by linarith)]
    ring
  · obtain ⟨a, b⟩ := h5 t (1 - u) (by linarith) (by linarith)
    show 0 < 1 - g (t, 1 - u) ∧ 1 - g (t, 1 - u) < 1
    constructor <;> linarith

/-- **A slab map turned upside down** is a slab map over the mirror images of the heights. -/
theorem IsSlabMap.rescale_neg_one {S : Set ℝ} (hF : IsSlabMap F S) :
    IsSlabMap (Annulus.rescale (-1) 1 (-1) 1 F) ((fun h => 1 - h) ⁻¹' S) := by
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ F := by
    rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
      chartedSpaceSelf_prod]
    exact contMDiff_iff_contDiff.2 hF.contDiff
  have hmem : ∀ p, (Annulus.rescale (-1) 1 (-1) 1 F p).2 ∈ (fun h => 1 - h) ⁻¹' S →
      (F (flipStrip p)).2 ∈ S := by
    intro p hp
    rw [rescale_neg_one_apply] at hp
    have h1 : 1 - (1 - (F (flipStrip p)).2) ∈ S := hp
    rwa [sub_sub_cancel] at h1
  refine ⟨?_, fun p k => ?_, ?_, fun {p q} hp h => ?_, fun p hp => ?_⟩
  · have h1 := Annulus.contMDiff_rescale (-1) 1 (-1) 1 hsm
    rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
      chartedSpaceSelf_prod] at h1
    exact contMDiff_iff_contDiff.1 h1
  · rw [rescale_neg_one_apply, rescale_neg_one_apply, flipStrip_add_deck, hF.apply_add_deck]
  · rw [snd_rescale_neg_one]
    exact hF.isAnnulusHeight.flipHeight
  · rw [rescale_neg_one_apply, rescale_neg_one_apply] at h
    have h' : F (flipStrip p) = F (flipStrip q) :=
      Prod.ext (Prod.mk.inj h).1 (by linarith [(Prod.mk.inj h).2])
    obtain ⟨k, hk⟩ := hF.exists_eq_add_deck (hmem p hp) h'
    exact ⟨k, by rw [← flipStrip_flipStrip p, hk, flipStrip_add_deck, flipStrip_flipStrip]⟩
  · have h0 : Annulus.affineDom (-1) 1 p = flipStrip p := by
      ext
      · rfl
      · show -1 * p.2 + 1 = 1 - p.2
        ring
    have h1 := Annulus.injective_mfderiv_rescale (I := 𝓘(ℝ, E)) (c := -1) (c' := -1)
      (by norm_num) (by norm_num) 1 1 hsm p (by
        rw [h0, ← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
          chartedSpaceSelf_prod, mfderiv_eq_fderiv]
        exact hF.injective_fderiv _ (hmem p hp))
    rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
      chartedSpaceSelf_prod, mfderiv_eq_fderiv] at h1
    exact h1

/-- A level link of a concordance turned upside down is, with its lifts reflected, a level link
of the concordance at the mirror height. -/
theorem IsLevelLink.of_rescale_neg_one (hF : Differentiable ℝ fun p => (F p).2) {h : ℝ} {n : ℕ}
    {L : Link 𝓘(ℝ, E) E n} {γ : Fin n → ℝ → ℝ × ℝ}
    (hL : IsLevelLink (Annulus.rescale (-1) 1 (-1) 1 F) h L γ) :
    IsLevelLink F (1 - h) L fun i s => flipStrip (γ i s) := by
  refine ⟨fun i => contDiff_flipStrip.comp (hL.contDiff i), fun i s => ?_, fun p hp => ?_,
    fun i s => ?_⟩
  · have h1 := hL.apply i s
    rw [rescale_neg_one_apply] at h1
    have h2 := (Prod.mk.inj h1).2
    exact Prod.ext (Prod.mk.inj h1).1 (by show (F (flipStrip (γ i s))).2 = 1 - h; linarith)
  · obtain ⟨i, s, k, hk⟩ := hL.surj (flipStrip p) (by
      rw [rescale_neg_one_apply, flipStrip_flipStrip]
      show 1 - (F p).2 = h
      linarith)
    refine ⟨i, s, k, ?_⟩
    rw [← flipStrip_flipStrip p, hk, flipStrip_add_deck]
  · obtain ⟨r, hr, hd⟩ := hL.direction i s
    refine ⟨r, hr, ?_⟩
    have h1 : HasDerivAt (γ i) (deriv (γ i) s) s :=
      ((hL.contDiff i).differentiable (by simp) s).hasDerivAt
    have h2 : HasDerivAt (fun s => flipStrip (γ i s)) (flipStripL (deriv (γ i) s)) s :=
      (hasFDerivAt_flipStrip (γ i s)).comp_hasDerivAt s h1
    rw [h2.deriv, hd, snd_rescale_neg_one, hamiltonian_flipHeight hF, map_smul,
      flipStripL_flipStripL]

end Concordance

end Knot
