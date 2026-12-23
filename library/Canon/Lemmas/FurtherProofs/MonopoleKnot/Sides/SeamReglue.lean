/-
The closed manifold of a closure, cut along its surface and glued again.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.InclT
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.RegluingExists
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.TorusBand

/-!
# Changing the seam of a closure

The closed manifold of a closure may be cut along its surface and glued again by a diffeomorphism of
the surface.  This gives the seams of all diffeomorphisms with the same effect on orientations.

## Main results

* `GaugeAnalysis.Closure.Seam.nonempty_trans`: the seam after a diffeomorphism of the surface.
* `GaugeAnalysis.Closure.Seam.preservesAt_kB`: on the standard surface, the two charts have the same
  sign.
-/

open Set Function Filter Topology Real
open scoped Manifold ContDiff
open Sutured (SuturedManifold)

noncomputable section

namespace GaugeAnalysis.Closure.Seam

open FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli} {K : BoundaryCollar M} {B : Bulk K γ d}
  {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d} {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S}
  (S : Seam B E E' h)

include S

/-- **Another seam.**  The diffeomorphism of a seam may be changed by a diffeomorphism of the
surface that preserves orientation. -/
theorem nonempty_trans [ConnectedSpace E.S] [CompactSpace E.S] (hT : γ.tori = ∅)
    {o₁ : Manifold.Orientation (𝓡 2) E.S} {ψ : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E.S} (hψ : o₁.Preserves o₁ ψ) :
    Nonempty (Seam B E E' (ψ.trans h)) := by
  have := S.compactSpace hT
  -- the band with the whole line as its parameter
  let a : E.S × ℝ → ℝ × E.S := fun p => (arctan p.2, p.1)
  let b : ℝ × E.S → E.S × ℝ := fun u => (u.2, tan u.1)
  have hab : ∀ p, a p ∈ bandOpens E.S := fun p => mem_bandOpens.2 (arctan_mem_Ioo _)
  have hba : ∀ {u}, u ∈ bandOpens E.S → a (b u) = u := fun hu =>
    Prod.ext (arctan_tan (mem_bandOpens.1 hu).1 (mem_bandOpens.1 hu).2) rfl
  have ha : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ a := fun p =>
    (isLocalDiffeomorph_stretch (.refl (𝓡 2) E.S ∞) contDiff_arctan
      (fun t => by rw [Real.deriv_arctan]; positivity) p).comp _ _
        ((Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) E.S ℝ ∞).isLocalDiffeomorph _)
  have hud : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (S.jS ∘ a) := fun p =>
    (ha p).comp _ _ (S.isLocalDiffeomorphAt_jS _ (hab p))
  have hui : Injective (S.jS ∘ a) := fun p q e => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (S.injOn_jS (hab p) (hab q) e)
    exact Prod.ext h2 (arctan_injective h1)
  obtain ⟨oS, hoS⟩ := exists_preserves_left o₁ S.orientation hud
  have hψS : oS.Preserves oS ψ.symm := by
    rcases Manifold.Orientation.eq_or_eq_neg oS o₁ with rfl | rfl
    exacts [hψ.diffeomorph_symm,
      (Manifold.Orientation.preserves_neg_neg_iff.2 hψ).diffeomorph_symm]
  obtain ⟨Z, _, _, _, oZ, v, Ψ, _, _, hv⟩ := exists_isSmoothlyReglued oS S.orientation
    (hud.isLocalHomeomorph.isOpenEmbedding_of_injective hui) hud hoS hψS
  have hn : ∀ u ∈ bandOpens E.S, u.1 ≤ 0 → v (b u) = Ψ (S.jS u) := fun u hu hu0 => by
    rw [← hv.apply_of_nonpos _ _ (tan_nonpos_of_nonpos_of_neg_pi_div_two_le hu0
      (mem_bandOpens.1 hu).1.le)]
    exact congrArg (Ψ ∘ S.jS) (hba hu)
  have hp : ∀ u ∈ bandOpens E.S, 0 < u.1 → v (b u) = Ψ (S.jS (u.1, ψ u.2)) := fun u hu hu0 => by
    have h1 : b u = (ψ.symm (ψ u.2), tan u.1) := Prod.ext (ψ.symm_apply_apply _).symm rfl
    rw [h1]
    exact (hv.apply_of_pos (ψ u.2) _ (tan_pos_of_pos_of_lt_pi_div_two hu0
      (mem_bandOpens.1 hu).2)).symm.trans (congrArg (Ψ ∘ S.jS)
        (hba (u := (u.1, ψ u.2)) (mem_bandOpens.2 (mem_bandOpens.1 hu))))
  have hb : ∀ {s : ℝ} {x : E.S}, -(π / 2) < s → s < π / 2 → (s, x) ∈ bandOpens E.S :=
    fun h1 h2 => mem_bandOpens.2 ⟨h1, h2⟩
  have hpi := Real.pi_pos
  have hW : ∀ w, S.jW w ∉ range fun p => (S.jS ∘ a) (p, 0) := by
    rintro w ⟨p, hp⟩
    exact S.jS_zero_ne p w (by simpa [a] using hp)
  have hWd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Ψ ∘ S.jW) := fun w =>
    (S.isLocalDiffeomorph_jW w).comp _ _ (hv.isLocalDiffeomorphAt _ (hW w))
  exact ⟨{
    Y := Z
    jW := Ψ ∘ S.jW
    jS := v ∘ b
    orientation := oZ
    isOpenEmbedding_jW := hWd.isLocalHomeomorph.isOpenEmbedding_of_injective
      (Ψ.injective.comp S.isOpenEmbedding_jW.injective)
    isLocalDiffeomorph_jW := hWd
    preserves_jW := fun w => (hv.preservesAt _ (hW w)).comp (S.preserves_jW w)
      ((hv.isLocalDiffeomorphAt _ (hW w)).contMDiffAt.mdifferentiableAt (by simp))
      ((S.isLocalDiffeomorph_jW w).contMDiffAt.mdifferentiableAt (by simp))
    isLocalDiffeomorphAt_jS := fun u hu => by
      rw [← hba hu]
      exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (ha _)
        (hv.isLocalDiffeomorph_target _)
        (Eventually.of_forall fun p => congrArg v (Prod.ext rfl (tan_arctan _)))
    injOn_jS := fun u hu u' hu' e => by
      rw [← hba hu, ← hba hu', hv.isOpenEmbedding_target.injective e]
    cover := fun y => by
      obtain ⟨y, rfl⟩ := Ψ.surjective y
      rcases S.cover y with ⟨w, rfl⟩ | ⟨x, rfl⟩
      exacts [Or.inl ⟨w, rfl⟩, Or.inr ⟨x, hn _ (hb (by linarith) (by linarith)) le_rfl⟩]
    jS_neg := fun s hs x => (hn _ (hb (by linarith [hs.2]) (by linarith [hs.1]))
      (neg_nonpos.2 hs.1.le)).trans (congrArg Ψ (S.jS_neg s hs x))
    jS_pos := fun s hs x => (hp _ (hb (by linarith [hs.1]) hs.2) hs.1).trans
      (congrArg Ψ (S.jS_pos s hs _))
    jS_zero_ne := fun x w e => S.jS_zero_ne x w (Ψ.injective
      ((hn _ (hb (by linarith) (by linarith)) le_rfl).symm.trans e)) }⟩

/-- On the standard surface the charts of the two surfaces have the same sign, if the surfaces are
identified by the diffeomorphism of the seam. -/
theorem preservesAt_kB {o₁ : Manifold.Orientation (𝓡 2) E.S}
    (ho : ∀ u ∈ bandOpens E.S, (Manifold.lineOrientation.prod o₁).PreservesAt S.orientation S.jS u)
    {q : Surface.standard g} (hq : q ∈ d.punctured)
    {oS : Manifold.Orientation (𝓡 2) (Surface.standard g)} (hoS : oS.PreservesAt o₁ E.kB q) :
    oS.PreservesAt o₁ (h.symm ∘ E'.kB) q := by
  have hpi := Real.pi_pos
  have hE := E.isLocalDiffeomorphAt_kB q hq
  have hE' : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (h.symm ∘ E'.kB) q :=
    (E'.isLocalDiffeomorphAt_kB q hq).comp _ _ (h.symm.isLocalDiffeomorph _)
  refine (Manifold.Orientation.preservesAt_or_neg oS o₁
    (hE'.bijective_mfderiv (by simp))).resolve_right fun hneg => ?_
  have hid : ∀ s : ℝ, Manifold.lineOrientation.PreservesAt Manifold.lineOrientation id s :=
    Manifold.lineOrientation.preservesAt_id
  have hu₁ : -(π / 4) ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  have hu₂ : π / 4 ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  have hjd : ∀ {u}, u ∈ bandOpens E.S → MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) S.jS u :=
    fun hu => (S.isLocalDiffeomorphAt_jS _ hu).contMDiffAt.mdifferentiableAt (by simp)
  -- the product chart, run through in the direction of the band
  let W : ℝ × Surface.standard g → S.Y := fun u => S.jW (B.jB (u.2, -u.1))
  have hWd : ∀ u ∈ Ioo (-π) 0 ×ˢ {q}, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ W u := by
    rintro ⟨s, x⟩ ⟨hs, rfl : x = q⟩
    let sw : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (ℝ × Surface.standard g) (Surface.standard g × ℝ) ∞ := Diffeomorph.prodComm _ _ _ _ _
    exact (((((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph.isLocalDiffeomorph s).prodMap
      ((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph x)).comp _ _
        (sw.isLocalDiffeomorph _)).comp _ _ (B.isLocalDiffeomorphAt_jB (x, -s)
          ⟨hq, by linarith [hs.2], by linarith [hs.1]⟩)).comp _ _ (S.isLocalDiffeomorph_jW _)
  have h1 : (Manifold.lineOrientation.prod oS).PreservesAt S.orientation W (-(π / 4), q) := by
    refine (Manifold.Orientation.PreservesAt.comp (f := Prod.map id E.kB) (x := (-(π / 4), q))
      (ho _ (mem_bandOpens.2 hu₁)) (Manifold.Orientation.PreservesAt.prodMap (p := (-(π / 4), q))
        (hid _) hoS mdifferentiableAt_id (hE.contMDiffAt.mdifferentiableAt (by simp)))
      (hjd (mem_bandOpens.2 hu₁))
      (mdifferentiableAt_id.prodMap (hE.contMDiffAt.mdifferentiableAt (by simp)))
      ).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioo.prod d.punctured.isOpen).mem_nhds
      (show (-(π / 4), q) ∈ Ioo (-(π / 2)) 0 ×ˢ (d.punctured : Set (Surface.standard g)) from
        ⟨⟨by linarith, by linarith⟩, hq⟩)] with u hu
    have hs : -u.1 ∈ Ioo 0 (π / 2) := ⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩
    have := S.jS_neg _ hs (E.kB u.2)
    rw [neg_neg, endMap_kB B E γ.isSide_rPlus hu.2 hs, angle_one] at this
    exact this
  have hv : (π / 4 - π, q) ∈ Ioo (-π) 0 ×ˢ {q} := ⟨⟨by linarith, by linarith⟩, rfl⟩
  have h2 := h1.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    (isPreconnected_Ioo.prod isPreconnected_singleton) hWd
    (show (-(π / 4), q) ∈ Ioo (-π) 0 ×ˢ {q} from ⟨⟨by linarith, by linarith⟩, rfl⟩) hv
  -- beyond the middle of the band is the product chart moved along the line
  have hτ : HasDerivAt (fun s : ℝ => s - π) 1 (π / 4) := (hasDerivAt_id _).sub_const π
  have h3 : (Manifold.lineOrientation.prod oS).PreservesAt S.orientation
      (fun u => W (u.1 - π, u.2)) (π / 4, q) :=
    Manifold.Orientation.PreservesAt.comp (f := Prod.map (fun s : ℝ => s - π) id) (x := (π / 4, q))
      h2 (Manifold.Orientation.PreservesAt.prodMap (p := (π / 4, q))
        (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hτ one_pos _)
        (oS.preservesAt_id _) hτ.differentiableAt.mdifferentiableAt mdifferentiableAt_id)
      ((hWd _ hv).contMDiffAt.mdifferentiableAt (by simp))
      (hτ.differentiableAt.mdifferentiableAt.prodMap mdifferentiableAt_id)
  have h4 : (Manifold.lineOrientation.prod oS).PreservesAt (-S.orientation)
      (S.jS ∘ Prod.map id (h.symm ∘ E'.kB)) (π / 4, q) := by
    refine Manifold.Orientation.PreservesAt.comp (o' := Manifold.lineOrientation.prod (-o₁)) ?_
      (Manifold.Orientation.PreservesAt.prodMap (p := (π / 4, q)) (hid _) hneg
        mdifferentiableAt_id (hE'.contMDiffAt.mdifferentiableAt (by simp)))
      (hjd (mem_bandOpens.2 hu₂))
      (mdifferentiableAt_id.prodMap (hE'.contMDiffAt.mdifferentiableAt (by simp)))
    rw [Manifold.Orientation.prod_neg]
    exact (ho (π / 4, h.symm (E'.kB q)) (mem_bandOpens.2 hu₂)).neg_neg
  refine (h3.congr_of_eventuallyEq ?_).not_neg h4
  filter_upwards [(isOpen_Ioo.prod d.punctured.isOpen).mem_nhds
    (show (π / 4, q) ∈ Ioo 0 (π / 2) ×ˢ (d.punctured : Set (Surface.standard g)) from
      ⟨⟨by linarith, by linarith⟩, hq⟩)] with u hu
  have := S.jS_pos _ hu.1 (h.symm (E'.kB u.2))
  rw [h.apply_symm_apply, endMap_kB B E' γ.isSide_rMinus hu.2 hu.1] at this
  refine Eq.trans ?_ this.symm
  exact congrArg (fun s => S.jW (B.jB (u.2, s))) (by simp only [angle]; ring)

end GaugeAnalysis.Closure.Seam
