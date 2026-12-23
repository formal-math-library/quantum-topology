/-
Every mapping class of the surface after surgery lifts, with a given dual circle.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ChangeOfCoordinates
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DiffeoLoops

/-!
# Change of coordinates over a mapping class

A diffeomorphism of the surfaces after surgery is isotopic, with the basepoint at rest, to one that
comes from a diffeomorphism of the surfaces before surgery, which may be chosen to carry one given
dual circle to another.

Route: the diffeomorphism is moved until it is the identity near the two new points. Then it lifts,
and the arc of the image of the dual circle is moved back.

## Main results

* `FurtherProofs.FloerNaturality.BasedSurface.Diffeo.exists_eventually_eq`: a diffeomorphism is
  made the identity near a point;
* `FurtherProofs.FloerNaturality.Cut.exists_induces_loops`: circles with dual circles, and the
  action on the loops of the surfaces after surgery.
-/

noncomputable section

open Set Filter Topology Canon
open Homeomorph (fixing IsotopicThrough)
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface} {K : Cut F} {K' : Cut F'}

/-- Isotopies that fix the basepoint do nothing on loops. -/
theorem BasedSurface.Diffeo.loops_of_isotopicThrough {g : Diffeo F F} {P : Set F}
    (hP : F.point ∈ P) (hg : IsotopicThrough (fixing P) g.toDiffeomorph.toHomeomorph 1) :
    g.loops = MonoidHom.id _ := by
  obtain ⟨H, h0, h1, hH⟩ := Homeomorph.isotopicThrough_iff.1 hg
  have hw : ∀ t, H (t, F.point) = F.point := fun t => by
    obtain ⟨k, hk, hkH⟩ := hH t
    exact (hkH _).symm.trans (hk _ hP)
  refine MonoidHom.ext fun x => ?_
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
  erw [loops_mk]
  refine Path.Homotopic.Quotient.eq.2 ⟨⟨⟨⟨fun z => H (z.1, p z.2), by fun_prop⟩,
    fun t => h0 _, fun t => h1 _⟩, fun t x hx => ?_⟩⟩
  rcases hx with rfl | rfl
  · simpa using hw t
  · simpa using hw t

/-- A diffeomorphism is made the identity near the centre of a disc by an isotopy inside a connected
open set that contains the centre and its image. -/
theorem BasedSurface.Diffeo.exists_eventually_eq (q : Diffeo F F) {W : Set F} (hW : IsOpen W)
    (hWc : IsPreconnected W) (hw : F.point ∉ W) {d : EuclideanSpace ℝ (Fin 2) → F}
    (hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d) (h0 : d 0 ∈ W) (hq : q (d 0) ∈ W) :
    ∃ q' : Diffeo F F, q'.loops = q.loops ∧ (∀ᶠ y in 𝓝 (d 0), q' y = y) ∧
      ∀ x ∉ W, (∀ᶠ y in 𝓝 x, q y = y) → ∀ᶠ y in 𝓝 x, q' y = y := by
  obtain ⟨g, hg, hgx⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2) hW hWc hq h0
  obtain ⟨k, rfl, hk⟩ := exists_diffeo_of_isIsotopicToIdIn hg hw
  have hqk : (q.trans k) (d 0) = d 0 := hgx
  -- one of the two orientations of the surface
  obtain ⟨o, hdo, hqo⟩ : ∃ o : ManifoldOrientation (𝓡 2) F,
      PreservesOrientationAt (standardOrientation 2) o d 0 ∧
        PreservesOrientationAt o o (q.trans k) (d 0) := by
    rcases preservesOrientationAt_or_neg (o := standardOrientation 2) (o' := F.surface.orientation)
      (bijective_differential (hd 0) (by simp)) with h | h
    · exact ⟨_, h, (q.trans k).isOrientationPreserving _⟩
    · exact ⟨_, h, preservesOrientationAt_neg_neg_iff.2 ((q.trans k).isOrientationPreserving _)⟩
  have hj : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ ((q.trans k) ∘ d) 0 :=
    (hd 0).comp (g := (q.trans k).toDiffeomorph)
      (hg := (q.trans k).toDiffeomorph.isLocalDiffeomorph _)
  obtain ⟨g', hg', hgg⟩ := exists_isIsotopicToIdIn_germ hj (hd 0)
    (hqo.comp hdo ((q.trans k).toDiffeomorph.contMDiff.mdifferentiable (by simp) _)
      ((hd 0).contMDiffAt.mdifferentiableAt (by simp))) hdo hqk hW
    (show (q.trans k) (d 0) ∈ W from hqk.symm ▸ h0)
  obtain ⟨k', rfl, hk'⟩ := exists_diffeo_of_isIsotopicToIdIn hg' hw
  refine ⟨(q.trans k).trans k', ?_, ?_, fun x hx hqx => ?_⟩
  · rw [loops_trans, loops_trans, loops_of_isTrivial hk, loops_of_isTrivial hk']
    rfl
  · rw [← hd.isLocalHomeomorph.map_nhds_eq 0, eventually_map]
    exact hgg
  · filter_upwards [hqx, hg.eventually_eq_self hx, hg'.eventually_eq_self hx] with y h1 h2 h3
    exact (congrArg (k' ∘ k) h1).trans ((congrArg k' h2).trans h3)

/-- **A diffeomorphism of the surface after surgery** acts on loops as one that is the identity near
the two new points. -/
theorem Cut.exists_eventually_eq (q : Diffeo K.base K.base) : ∃ q' : Diffeo K.base K.base,
    q'.loops = q.loops ∧ ∀ z ∈ K.cap.centres, ∀ᶠ y in 𝓝 z, q' y = y := by
  have hw : ∀ b, K.disc b 0 ≠ K.base.point := fun b h =>
    K.cap.mapsTo_toFun K.notMem (K.range_disc_zero.le ⟨b, h⟩)
  have hO : IsOpen ({K.base.point}ᶜ : Set K.base) := isClosed_singleton.isOpen_compl
  have hc : IsPreconnected ({K.base.point}ᶜ : Set K.base) := by
    rw [compl_eq_univ_sdiff]
    exact BasedSurface.isPreconnected_sdiff_singleton isOpen_univ isPreconnected_univ _
  have hq : ∀ (q : Diffeo K.base K.base) b, q (K.disc b 0) ≠ K.base.point := fun q b h =>
    hw b (q.toDiffeomorph.injective (h.trans q.map_point.symm))
  obtain ⟨q₁, hl₁, h₁, -⟩ := q.exists_eventually_eq hO hc (fun h => h rfl)
    (K.isLocalDiffeomorph_disc true) (hw true) (hq q true)
  have hne : K.disc false 0 ≠ K.disc true 0 := fun h => by simpa using (K.disc_inj h).1
  obtain ⟨q₂, hl₂, h₂, h₂'⟩ := q₁.exists_eventually_eq (hO.sdiff isClosed_singleton)
    (BasedSurface.isPreconnected_sdiff_singleton hO hc (K.disc true 0)) (fun h => h.1 rfl)
    (K.isLocalDiffeomorph_disc false) ⟨hw false, hne⟩ ⟨hq q₁ false, fun h =>
      hne (q₁.toDiffeomorph.injective (h.trans h₁.self_of_nhds.symm))⟩
  refine ⟨q₂, hl₂.trans hl₁, ?_⟩
  rintro z (rfl | rfl)
  · exact h₂' _ (fun h => h.2 rfl) h₁
  · exact h₂

/-- **Change of coordinates over a mapping class.** Two circles with dual circles are carried to
one another by a diffeomorphism that acts after surgery in a given way on loops. -/
theorem Cut.exists_induces_loops (e : K.Dual) (e' : K'.Dual) (k₀ : Diffeo K.base K'.base) :
    ∃ (g : Diffeo F F') (k : Diffeo K.base K'.base), k.loops = k₀.loops ∧ K.Induces K' g k ∧
      g '' e.curve.range = e'.curve.range := by
  obtain ⟨g₁, k₁, hK₁, he₁⟩ := Cut.exists_induces_dual e e' k₀
  obtain ⟨g₂, h₂, e₂, hK₂, -, ht₂, he₂, hs₂⟩ := e'.exists_isStraight
  obtain ⟨q, hq, hqc⟩ := Cut.exists_eventually_eq (k₁.symm.trans k₀)
  obtain ⟨g₃, hK₃, hg₃⟩ := K'.exists_induces_of_eventually_eq q hqc
  obtain ⟨e₃, he₃⟩ := e₂.exists_image fun x hx => (hg₃ x hx).self_of_nhds
  have hs₃ : e₃.IsStraight := by
    obtain ⟨ε, hε, h⟩ := hs₂
    have hc : Tendsto (fun s : ℝ => K'.cap.band (0, s)) (𝓝 0) (𝓝 (K'.curve 0)) :=
      K'.cap.band_core 0 ▸ (K'.cap.isAnnularBand_band.contMDiff.continuous.comp
        (Continuous.prodMk_right 0)).tendsto 0
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (hg₃ _ ⟨0, rfl⟩))
    refine ⟨min ε δ, lt_min hε hδ, fun s hs => ?_⟩
    rw [← he₃, ← hδ' (by simpa using hs.trans_le (min_le_right _ _))]
    exact mem_image_of_mem _ (h s (hs.trans_le (min_le_left _ _)))
  obtain ⟨h₄, hh₄, ha₄, hi₄⟩ := Cut.Dual.exists_image_arc hs₃ hs₂
  obtain ⟨g₄, hK₄, hg₄⟩ := K'.exists_induces_of_eventually_eq h₄ hh₄
  have he₄ := Cut.Dual.image_curve_of_image_arc hs₃ hs₂ hK₄
    (fun x hx => (hg₄ x hx).self_of_nhds) ha₄
  refine ⟨_, _, ?_, (((hK₁.trans hK₂).trans hK₃).trans hK₄).trans hK₂.symm, ?_⟩
  · have hl₂ : h₂.loops = MonoidHom.id _ := Diffeo.loops_of_isTrivial <| by
      obtain ⟨Φ, Ψ, h1, h2, h3, h4, h5, h6⟩ := ht₂
      exact ⟨Φ, Ψ, h1, h2, h3, h4, fun t x hx => h5 t x (.inl hx), h6⟩
    have hl₂' : h₂.symm.loops = MonoidHom.id _ := by simpa [hl₂] using h₂.loops_symm_comp
    simp only [Diffeo.loops_trans, hl₂, hl₂', hq,
      Diffeo.loops_of_isotopicThrough (mem_insert _ _) hi₄, MonoidHom.id_comp,
      MonoidHom.comp_assoc, Diffeo.loops_symm_comp, MonoidHom.comp_id]
  · have h : g₂.symm '' e₂.curve.range = e'.curve.range := by
      rw [← he₂, image_image]
      exact (image_congr fun x _ => g₂.toDiffeomorph.symm_apply_apply x).trans (image_id' _)
    rw [← h, ← he₄, ← he₃, ← he₂, ← he₁, image_image, image_image, image_image, image_image]
    rfl

end FurtherProofs.FloerNaturality

end
