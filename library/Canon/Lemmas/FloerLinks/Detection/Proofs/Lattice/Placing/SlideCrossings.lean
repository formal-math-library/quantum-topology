/-
Lemmas only: the crossings of a sheet with the sutures slide into an open set.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.CarriedSheet
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.CurveSlide
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.SheetMotion
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Shift
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Comap

/-!
# Sliding the crossings along the sutures

A motion of space that keeps the height and the suture function of a piece, read through a
diffeomorphism, and is still far out is a path of diffeomorphisms of the piece.  Sliding along the
sutures it gives a path of sheets that ends with every crossing of rim and sutures in a given open
set that meets each suture, and that changes nothing outside a given neighbourhood of the sutures.

## Main results

* `FloerLinks.Lattice.exists_diffeomorph_family_of_motion`
* `FloerLinks.Lattice.exists_sheetPath_slide`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured
open Canon (SphereThree toSphereThree ofSphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- A group of motions of space, still outside a compact set, is a smooth family of diffeomorphisms
of the sphere. -/
theorem exists_diffeomorph_family_of_motion {θ : ℝ → Space → Space}
    (hθ : ContDiff ℝ ∞ fun p : ℝ × Space => θ p.1 p.2) (h0 : ∀ y, θ 0 y = y)
    (hadd : ∀ r t y, θ (r + t) y = θ r (θ t y)) {C : Set Space} (hC : IsCompact C)
    (hfix : ∀ t, ∀ y ∉ C, θ t y = y) :
    ∃ E : ℝ → (SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree),
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × SphereThree => E p.1 p.2) ∧
      (∀ t y, E t (toSphereThree y) = toSphereThree (θ t y)) ∧
      ∀ t, ∀ q ∉ toSphereThree '' C, E t q = q := by
  have hθt : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (θ t) := fun t =>
    contMDiff_iff_contDiff.2 (hθ.comp (contDiff_const.prodMk contDiff_id))
  let F : ℝ → (Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space) := fun t =>
    { toFun := θ t
      invFun := θ (-t)
      left_inv := fun y => by rw [← hadd, neg_add_cancel, h0]
      right_inv := fun y => by rw [← hadd, add_neg_cancel, h0]
      contMDiff_toFun := hθt t
      contMDiff_invFun := hθt (-t) }
  have hS : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ toSphereThree :=
    fun y => Canon.isLocalDiffeomorphAt_toSphereThree y
  let E := fun t =>
    Canon.Manifold.extendDiffeomorph Canon.toSphereThree_injective hS (F t) hC
      fun y hy => hfix t y hy
  have hE : ∀ t y, E t (toSphereThree y) = toSphereThree (θ t y) := fun t y =>
    Canon.Manifold.extendDiffeomorph_apply _ hS (F t) hC _ y
  have hout : ∀ t, ∀ q ∉ toSphereThree '' C, E t q = q := fun t q hq =>
    Canon.Manifold.extend_comp_id_of_notMem Canon.toSphereThree_injective
      (fun y hy => hfix t y hy) hq
  refine ⟨E, fun p => ?_, hE, hout⟩
  by_cases hp : p.2 = SphereThree.northPole
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((hC.image Canon.continuous_toSphereThree).isClosed.isOpen_compl.mem_nhds
        fun ⟨y, _, hy⟩ => Canon.toSphereThree_ne_northPole y (hy.trans hp))] with q hq
    exact hout _ _ hq
  · refine ContMDiffAt.congr_of_eventuallyEq (f := fun q : ℝ × SphereThree =>
      toSphereThree (θ q.1 (ofSphereThree q.2))) ?_ ?_
    · have hof : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Space) ∞
          (fun q : ℝ × SphereThree => ofSphereThree q.2) p :=
        ContMDiffAt.comp (g := ofSphereThree) (f := Prod.snd) p
          (Canon.contMDiffOn_ofSphereThree.contMDiffAt (isOpen_compl_singleton.mem_nhds hp))
          contMDiffAt_snd
      exact Canon.contMDiff_toSphereThree.contMDiffAt.comp p
        (hθ.contMDiff.contMDiffAt.comp p (contMDiffAt_fst.prodMk_space hof))
    · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds hp)] with q hq
      conv_lhs => rw [← Canon.toSphereThree_ofSphereThree hq]
      exact hE _ _

variable {P : Piece SphereThree} {φ : SphereThree → ℂ}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}

/-- A diffeomorphism that keeps the height and the sign of a piece without filled sutures carries
sheets to sheets. -/
theorem isSheet_comp_of_keeps {D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} (hf : P.filled = ∅)
    (hh : ∀ x, P.height (D x) = P.height x) (hs : ∀ x, P.sign (D x) = P.sign x)
    (hφ : P.IsSheet φ) : P.IsSheet (φ ∘ D) := by
  have h := hφ.comap D
  have eh : (P.comap D).height = P.height := funext hh
  have es : (P.comap D).sign = P.sign := funext hs
  exact ⟨h.contMDiff, fun x hx => h.norm_eq_one x (eh ▸ hx),
    fun x hx hx1 => h.regular x (eh ▸ hx) hx1,
    fun x hx hx1 => by
      have h2 := h.transverse x (eh ▸ hx) hx1
      have e₂ : (fun y => ((P.comap D).height y, ((φ ∘ D) y).im)) =
          fun y => (P.height y, ((φ ∘ D) y).im) := funext fun y => by rw [eh]
      rw [e₂] at h2
      exact h2,
    fun x hx hx0 hx1 => by
      have h3 := h.transverse_sutures x (eh ▸ hx) (es ▸ hx0) hx1
      have e₃ : (fun y => ((P.comap D).height y, (P.comap D).sign y, ((φ ∘ D) y).im)) =
          fun y => (P.height y, P.sign y, ((φ ∘ D) y).im) := funext fun y => by rw [eh, es]
      rw [e₃] at h3
      exact h3,
    fun x hx => absurd hx (by simp [hf])⟩

/-- **Sliding the crossings.**  A path of sheets moves the crossings of the rim with the sutures
into an open set meeting every component of the sutures, and changes nothing outside a given
neighbourhood of them; it is the sheet after diffeomorphisms that keep the height and the sign. -/
theorem exists_sheetPath_slide (hφ : P.IsSheet φ) (hf : P.filled = ∅)
    (hpole : SphereThree.northPole ∉ e '' P.edge) {U W : Set Space} (hU : IsOpen U) (hW : IsOpen W)
    (hZW : {y | readHeight P e y = 0 ∧ readSign P e y = 0} ⊆ W)
    (hmeet : ∀ y, readHeight P e y = 0 → readSign P e y = 0 →
      (connectedComponentIn {z | readHeight P e z = 0 ∧ readSign P e z = 0} y ∩ U).Nonempty) :
    ∃ D : ℝ → (SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree),
      P.IsSheetPath (fun u => φ ∘ D u) ∧ (∀ x, D 0 x = x) ∧
      (∀ u x, P.height (D u x) = P.height x ∧ P.sign (D u x) = P.sign x) ∧
      (∀ u x, (∀ y ∈ W, toSphereThree y ≠ e x) → D u x = x) ∧
      ∀ x ∈ P.sutures, φ (D 1 x) = 1 → ∃ y ∈ U, toSphereThree y = e x := by
  set Z := {y | readHeight P e y = 0 ∧ readSign P e y = 0}
  have hread : ∀ x, e x ≠ SphereThree.northPole →
      ∃ y, x = e.symm (toSphereThree y) := fun x hx =>
    ⟨ofSphereThree (e x), by rw [Canon.toSphereThree_ofSphereThree hx, e.symm_apply_apply]⟩
  have hZ : IsCompact Z := by
    have hsub : Z = toSphereThree ⁻¹' (e '' P.sutures) := Set.ext fun y => by
      rw [mem_preimage, show e '' P.sutures = e.symm ⁻¹' P.sutures from
        e.toEquiv.image_eq_preimage_symm _]
      rfl
    rw [hsub]
    refine Canon.isOpenEmbedding_toSphereThree.isInducing.isCompact_preimage'
      (P.isCompact_sutures.image e.continuous) ?_
    rw [Canon.range_toSphereThree]
    exact fun q ⟨x, hx, hq⟩ (h : q = SphereThree.northPole) => hpole ⟨x, hx.1, hq.trans h⟩
  have hX : (ofSphereThree '' (e '' (P.rim φ ∩ P.sutures))).Finite :=
    (hφ.finite_rim_inter_sutures.image e).image _
  obtain ⟨θ, hθ, h0, hadd, hkeep, ⟨C, hC, hCW, hfix⟩, hin⟩ :=
    Detection.exists_slide_along_zeros contDiff_readHeight contDiff_readSign hZ
      (fun y hy hy' => surjective_fderiv_comp_symm (f := fun u => (P.height u, P.sign u))
        (P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign) e
        (x := e.symm (toSphereThree y)) (by rw [e.apply_symm_apply])
        (P.transverse _ hy (by rw [show P.sign _ = 0 from hy', abs_zero]; exact zero_le_one)))
      hX
      (fun y hy => by
        obtain ⟨q, ⟨x, hx, rfl⟩, rfl⟩ := hy
        have hne : e x ≠ SphereThree.northPole := fun h => hpole ⟨x, hx.1.1, h⟩
        simpa [readHeight, readSign, Z, Piece.sutures, Canon.toSphereThree_ofSphereThree hne]
          using hx.2)
      hU hW hZW fun y hy => hmeet y hy.1 hy.2
  obtain ⟨E, hE, hEy, hEfix⟩ := exists_diffeomorph_family_of_motion hθ h0 hadd hC hfix
  let D : ℝ → (SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) := fun u =>
    (e.trans (E (-u))).trans e.symm
  have hfix' : ∀ u x, e x ∉ toSphereThree '' C → D u x = x := fun u x hx => by
    simp [D, hEfix (-u) _ hx]
  have hval : ∀ u y, D u (e.symm (toSphereThree y)) = e.symm (toSphereThree (θ (-u) y)) :=
    fun u y => by simp [D, hEy]
  have hnC : ∀ x, e x = SphereThree.northPole → e x ∉ toSphereThree '' C :=
    fun x hx ⟨y, _, hy⟩ => Canon.toSphereThree_ne_northPole y (hy.trans hx)
  have hDkeep : ∀ u x, P.height (D u x) = P.height x ∧ P.sign (D u x) = P.sign x := fun u x => by
    by_cases hx : e x = SphereThree.northPole
    · rw [hfix' u x (hnC x hx)]
      exact ⟨rfl, rfl⟩
    · obtain ⟨y, rfl⟩ := hread x hx
      rw [hval]
      exact hkeep _ y
  have hDs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × SphereThree => D p.1 p.2 :=
    e.symm.contMDiff.comp (hE.comp (contMDiff_fst.neg.prodMk (e.contMDiff.comp contMDiff_snd)))
  refine ⟨D, ⟨hφ.contMDiff.comp hDs, fun u _ =>
      isSheet_comp_of_keeps hf (fun x => (hDkeep u x).1) (fun x => (hDkeep u x).2) hφ⟩,
    fun x => ?_, hDkeep, fun u x hx => hfix' u x fun ⟨y, hy, h⟩ => hx y (hCW hy) h,
    fun x hx h1 => ?_⟩
  · by_cases hx : e x = SphereThree.northPole
    · exact hfix' 0 x (hnC x hx)
    · obtain ⟨y, rfl⟩ := hread x hx
      rw [hval, neg_zero, h0]
  · have hne : e x ≠ SphereThree.northPole := fun h => hpole ⟨x, hx.1, h⟩
    obtain ⟨y, rfl⟩ := hread x hne
    rw [hval] at h1
    have hq : θ (-1) y ∈ ofSphereThree '' (e '' (P.rim φ ∩ P.sutures)) := by
      refine ⟨e (e.symm (toSphereThree (θ (-1) y))), mem_image_of_mem e ⟨⟨?_, h1⟩, ?_, ?_⟩, ?_⟩
      · exact (hkeep _ y).1.trans hx.1
      · exact (hkeep _ y).1.trans hx.1
      · exact (hkeep _ y).2.trans hx.2
      · rw [e.apply_symm_apply, Canon.ofSphereThree_toSphereThree]
    have := hin _ hq
    rw [← hadd, add_neg_cancel, h0] at this
    exact ⟨y, this, (e.apply_symm_apply _).symm⟩

end FloerLinks.Lattice

end
