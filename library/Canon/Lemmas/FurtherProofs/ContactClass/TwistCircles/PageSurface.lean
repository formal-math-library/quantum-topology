/-
The double of a page of an open book, with a collar.
-/
import Canon.Lemmas.FloerAnalysis.Diag.SmoothDiagram
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Band
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.Monodromy

/-!
# The double of a page

The pages of angle `0` and `π` of an open book form with the binding a closed surface, the double
of a page, that parts the manifold in two halves.  When a twist is removed from the open book
between the pages, the surface stays.

## Main definitions

* `FurtherProofs.ContactClass.IsPageSurface o L ρ oX C`: the map `C` is a collar of the double
  of a page.

## Main results

* `FurtherProofs.ContactClass.IsPageSurface.exists_untwisted`
-/

open Set Function Filter Topology FloerAnalysis
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]

/-- The map `C` is a collar of the *double of a page* of the open book with binding `L` and angle
`ρ`: it embeds the surface `X` at height zero as the union of the pages of angle `0` and `π` and the
binding, with the angles in `[π, 2 π]` on the lower side, and reverses orientation. -/
structure IsPageSurface {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) {n : ℕ} (L : Knot.Link (𝓡 3) M n)
    (ρ : M → ℂ) (oX : Manifold.Orientation (𝓡 2) X) (C : X × ℝ → M) : Prop where
  /-- The collar is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C
  /-- The collar is injective. -/
  injective : Injective C
  /-- The collar reverses orientation. -/
  preserves : (oX.prod Diag.lineOrientation).Preserves (-o) C
  /-- The lower half of the book is on the lower side. -/
  mem_lower_iff : ∀ y t, C (y, t) ∈ {q | q ∈ ⋃ i, range (L i) ∨ (ρ q).im ≤ 0} ↔ t ≤ 0
  /-- The upper half of the book is on the upper side. -/
  mem_upper_iff : ∀ y t, C (y, t) ∈ {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im} ↔ 0 ≤ t
  /-- The surface consists of two pages and the binding. -/
  range_level : range (Diag.level C) = {q | q ∈ (⋃ i, range (L i)) ∨ ρ q = 1 ∨ ρ q = -1}

namespace IsPageSurface

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) N n}
  {o : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube L} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {o' : Manifold.Orientation (𝓡 3) N} {T' : Knot.Tube L'} {ρ' : N → ℂ}
  {H' : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {A : ℂ → M} {ι : M → N}
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → M} (hC : IsPageSurface o L ρ oX C)

include hC

/-- The surface is smooth. -/
theorem contMDiff_level : ContMDiff (𝓡 2) (𝓡 3) ∞ (Diag.level C) :=
  hC.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

/-- The surface is embedded. -/
theorem isEmbedding_level [CompactSpace X] [T2Space M] : IsEmbedding (Diag.level C) :=
  (hC.contMDiff_level.continuous.isClosedEmbedding
    fun _ _ e => congrArg Prod.fst (hC.injective e)).isEmbedding

/-- A map into the surface is smooth if it is smooth as a map to the manifold. -/
theorem contMDiff_of_comp [CompactSpace X] [T2Space M] {E H P : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace P]
    [ChartedSpace H P] {g : P → X} (hg : ContMDiff J (𝓡 3) ∞ (Diag.level C ∘ g)) :
    ContMDiff J (𝓡 2) ∞ g := by
  have hgc : Continuous g := hC.isEmbedding_level.continuous_iff.2 hg.continuous
  have h1 : ContMDiff J ((𝓡 2).prod 𝓘(ℝ)) ∞ fun p => (g p, (0 : ℝ)) :=
    (hC.isLocalDiffeomorph.contMDiff_comp_iff_left (hgc.prodMk continuous_const)).1 hg
  exact contMDiff_fst.comp h1

/-- **The surface stays when a twist is removed.** -/
theorem exists_untwisted [CompactSpace X] [T2Space M] (h : IsTurnedBook o T ρ H)
    (hA : IsTwistAnnulus o L ρ A) (hU : IsUntwisted o T ρ H o' T' ρ' H' A ι) :
    ∃ C' : X × ℝ → N, IsPageSurface o' L' ρ' oX C' ∧ ∀ y, Diag.level C' y = ι (Diag.level C y) := by
  -- near the surface the collar misses the cut
  have hcut : ∀ y, C (y, 0) ∉ cutRing H A := fun y hy => by
    have h1 := h.angle_of_mem_cutRing hA hy
    rcases hC.range_level.le (mem_range_self y) with h2 | h2 | h2
    · exact h.notMem_of_mem_cutRing hA hy h2
    · rw [show ρ (C (y, 0)) = 1 from h2] at h1
      norm_num [Complex.ext_iff] at h1
    · rw [show ρ (C (y, 0)) = -1 from h2] at h1
      norm_num [Complex.ext_iff] at h1
  obtain ⟨U, V, -, hV, hU0, hV0, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := X))
    (isCompact_singleton (x := (0 : ℝ)))
    ((hA.isCompact_cutRing h.contMDiff).isClosed.isOpen_compl.preimage
      hC.isLocalDiffeomorph.contMDiff.continuous)
    (show univ ×ˢ {0} ⊆ C ⁻¹' (cutRing H A)ᶜ by
      rintro ⟨y, t⟩ ⟨-, rfl⟩
      exact hcut y)
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV 0 (hV0 rfl)
  set g : ℝ → ℝ := fun t => r * stripHeight t with hg
  have hgmem : ∀ y t, C (y, g t) ∉ cutRing H A := fun y t =>
    hUV (show (y, g t) ∈ U ×ˢ V from ⟨hU0 (mem_univ y), hrV (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, hg, abs_mul, abs_of_pos hr]
      exact mul_lt_of_lt_one_right hr (abs_stripHeight_lt t))⟩)
  have hg0 : g 0 = 0 := by simp [hg, stripHeight]
  have hgm : StrictMono g := strictMono_stripHeight.const_mul hr
  have hgs : ContDiff ℝ ∞ g := contDiff_const.mul contDiff_stripHeight
  have hgd : ∀ t, ∃ b, 0 < b ∧ HasDerivAt g b t := fun t => by
    obtain ⟨b, hb, hd⟩ := exists_hasDerivAt_stripHeight t
    exact ⟨r * b, mul_pos hr hb, hd.const_mul r⟩
  have hgl : ∀ t, IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ g t := fun t => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hgs.contMDiff y) ?_
    obtain ⟨b, hb, hd⟩ := hgd t
    rw [Manifold.mfderiv_eq_smul_id_of_hasDerivAt hd]
    exact ⟨fun v w e => mul_left_cancel₀ (M₀ := ℝ) hb.ne' e,
      fun v => ⟨(show ℝ from v) / b, mul_div_cancel₀ (G₀ := ℝ) _ hb.ne'⟩⟩
  have hml : ∀ p : X × ℝ, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Prod.map id g) p := fun p =>
    ((Diffeomorph.refl (𝓡 2) X ∞).isLocalDiffeomorph p.1).prodMap (hgl p.2)
  have hι : ∀ p : X × ℝ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι (C (Prod.map id g p)) := fun p =>
    hU.isLocalDiffeomorphAt _ (hgmem _ _)
  have hCl : ∀ p : X × ℝ, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (C ∘ Prod.map id g) p :=
    fun p => (hml p).comp _ _ (hC.isLocalDiffeomorph _)
  refine ⟨ι ∘ C ∘ Prod.map id g, ?_, fun y => congrArg (fun t => ι (C (y, t))) hg0⟩
  have hlow : ∀ y t, ι (C (y, g t)) ∈ {q | q ∈ ⋃ i, range (L' i) ∨ (ρ' q).im ≤ 0} ↔ t ≤ 0 :=
    fun y t => by
      rw [← hgm.le_iff_le, hg0, ← hC.mem_lower_iff y]
      exact or_congr hU.mem_carrier_iff (by rw [hU.angle_apply])
  have hupp : ∀ y t, ι (C (y, g t)) ∈ {q | q ∈ ⋃ i, range (L' i) ∨ 0 ≤ (ρ' q).im} ↔ 0 ≤ t :=
    fun y t => by
      rw [← hgm.le_iff_le, hg0, ← hC.mem_upper_iff y]
      exact or_congr hU.mem_carrier_iff (by rw [hU.angle_apply])
  exact
    { isLocalDiffeomorph := fun p => (hCl p).comp _ _ (hι p)
      injective := hU.bijective.1.comp (hC.injective.comp (injective_id.prodMap hgm.injective))
      preserves := fun p => by
        have h1 : (oX.prod Diag.lineOrientation).PreservesAt (oX.prod Diag.lineOrientation)
            (Prod.map id g) p := by
          obtain ⟨b, hb, hd⟩ := hgd p.2
          exact Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
            (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hd hb _)
            mdifferentiableAt_id hd.differentiableAt.mdifferentiableAt
        have h2 := (hC.preserves (Prod.map id g p)).comp h1
          (hC.isLocalDiffeomorph.mdifferentiable (by simp) _)
          ((hml p).contMDiffAt.mdifferentiableAt (by simp))
        have h3 : (-o).PreservesAt (-o') ι ((C ∘ Prod.map id g) p) :=
          (hU.preservesAt _ (hgmem _ _)).neg_neg
        exact h3.comp h2
          ((hι p).contMDiffAt.mdifferentiableAt (by simp))
          ((hCl p).contMDiffAt.mdifferentiableAt (by simp))
      mem_lower_iff := hlow
      mem_upper_iff := hupp
      range_level := by
        rw [show Diag.level (ι ∘ C ∘ Prod.map id g) = ι ∘ Diag.level C from
          funext fun y => congrArg (fun t => ι (C (y, t))) hg0, range_comp, hC.range_level]
        ext x
        obtain ⟨q, rfl⟩ := hU.bijective.2 x
        rw [hU.bijective.1.mem_set_image]
        exact or_congr hU.mem_carrier_iff.symm (by rw [hU.angle_apply]) }

end IsPageSurface

end FurtherProofs.ContactClass
