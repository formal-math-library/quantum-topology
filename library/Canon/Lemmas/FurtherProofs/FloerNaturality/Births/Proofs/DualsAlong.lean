/-
A dual circle with a given birth that runs along a circle that bounds.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Fold.Parameter
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.FootMove
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.MovedHandles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.RoundBirths
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.RoundHandle

/-!
# Dual circles along a circle

Let a circle through the second new point bound in the second handlebody. Then every dual circle has
the birth of one whose arc runs along nearly the whole circle, up to a motion near the arc of the
first one.

Route: the circle is the core of a band with a handle on it, whose feet cut the core into a long and
a short piece. The dual circles along the two pieces have one birth. The short one is taken to the
given dual circle by a change of coordinates, and the long one goes along.

## Main results

* `FurtherProofs.FloerNaturality.BendTheory.birth_eq_of_induces`: births that agree on another
  surface;
* `FurtherProofs.FloerNaturality.BendTheory.CommutesUpTo.exists_dual_along`: the dual circle along
  the circle.
-/

noncomputable section

open CategoryTheory Set Topology Canon
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality.BendTheory

open BasedSurface

variable {F : BasedSurface} {K : Cut F}

variable {C : Type u} [Category.{v} C] {T : BendTheory C}
  {ε : ∀ {F : BasedSurface} (P : T.Pair F), T.obj P ≅ T.obj P}

/-- Births agree when their images on another surface do. -/
theorem birth_eq_of_induces {F' : BasedSurface} {K' : Cut F'} {g : Diffeo F F'}
    {h : Diffeo K.base K'.base} (hK : K.Induces K' g h) {e d : K.Dual} {e' d' : K'.Dual}
    (he : g '' e.curve.range = e'.curve.range) (hd : g '' d.curve.range = d'.curve.range)
    {P : T.Pair K.base} (hb : T.birth K' e' (T.move h P) = T.birth K' d' (T.move h P)) :
    T.birth K e P = T.birth K d P := by
  have h1 := birth_map hK he P
  rw [hb, ← birth_map hK hd P] at h1
  exact (cancel_mono _).1 h1

/-- **A dual circle along a circle that bounds.** Some dual circle `y` has the same birth as `e`,
and a map that only moves the points of a given neighbourhood `O` of the arc of `e` carries its arc
to the arc of `ζ` between the parameters `0` and `β`, for some `β` near `1`. -/
theorem CommutesUpTo.exists_dual_along (hT : T.CommutesUpTo ε) (e : K.Dual)
    {ζ : SimpleClosedCurve (𝓡 2) K.base} (h0 : ζ 0 = K.cap.disc₂ 0)
    (hw : K.base.point ∉ ζ.range) {P : T.Pair K.base} (hP : (T.upper P).Bounds ζ)
    {O : Set K.base} (hO : IsOpen O) (hOc : IsPreconnected O) (he : e.arc ⊆ O) {η : ℝ}
    (hη : 0 < η) :
    ∃ (y : K.Dual) (j : Diffeo K.base K.base) (β : ℝ), β ∈ Ioo (1 - η) 1 ∧ (∀ z ∉ O, j z = z) ∧
      j '' y.arc = ζ '' Icc 0 β ∧ j '' K.cap.centres = {ζ 0, ζ β} ∧
        T.birth K e P = T.birth K y P := by
  obtain ⟨b, hb, hbc, hbU⟩ := ζ.exists_band_subset K.base.surface.orientation
    (U := {K.base.point}ᶜ) isClosed_singleton.isOpen_compl fun x hx h => hw (h ▸ hx)
  have hζ : Continuous ζ := ζ.contMDiff_toFun.continuous
  obtain ⟨r, hr, hrO⟩ := Metric.eventually_nhds_iff.1 (hζ.continuousAt.eventually_mem (x := 0)
    (hO.mem_nhds (h0 ▸ he (.inl (.inr rfl)))))
  set δ := min (min (η / 2) (r / 2)) (1 / 4) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min (half_pos hη) (half_pos hr)) (by norm_num)
  have hδη : δ < η := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη)
  have hδr : δ < r := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr)
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨τ, hτ, hτd, hτ1, hτ0, hτ2⟩ := BranchedCover.exists_foldTime hδ0 (by linarith)
  have hmono := strictMono_of_deriv_pos hτd
  have hB : IsAnnularBand (𝓡 2) (b ∘ Prod.map τ id) :=
    Band.isAnnularBand_comp_prod hb hτ hτ1 hτd contDiff_id fun t => by simp
  have hBζ : ∀ x, (b ∘ Prod.map τ id) (x, 0) = ζ (τ x) := fun x => hbc _
  obtain ⟨F₂, K₂, k, a, a', ha⟩ := exists_isRound_of_band K hB fun ⟨q, hq⟩ => hbU ⟨_, rfl⟩ hq
  have himage : ∀ x y : ℝ, (fun q => k ((b ∘ Prod.map τ id) q)) '' (Icc x y ×ˢ {0}) =
      k '' (ζ '' Icc (τ x) (τ y)) := by
    intro x y
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨u, s⟩, ⟨hu, rfl⟩, rfl⟩
      exact ⟨_, ⟨τ u, ⟨hmono.monotone hu.1, hmono.monotone hu.2⟩, rfl⟩, congrArg k (hBζ u).symm⟩
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨u, rfl⟩ : ∃ u, τ u = v := by
        by_cases hxy : x ≤ y
        · obtain ⟨u, -, hu⟩ := intermediate_value_Icc hxy hτ.continuous.continuousOn hv
          exact ⟨u, hu⟩
        · exact absurd (hv.1.trans hv.2) (hmono (not_le.1 hxy)).not_ge
      exact ⟨(u, 0), ⟨⟨hmono.le_iff_le.1 hv.1, hmono.le_iff_le.1 hv.2⟩, rfl⟩, congrArg k (hBζ u)⟩
  have hτ1' : τ 1 = 1 := by simpa [hτ0] using hτ1 0
  have harc : a.arc = k '' (ζ '' Icc 0 (1 - δ)) := by rw [ha.arc, himage, hτ0, hτ2]
  have harc' : a'.arc = k '' (ζ '' Icc (1 - δ) 1) := by rw [ha.arc', himage, hτ2, hτ1']
  have hshort : ζ '' Icc (1 - δ) 1 ⊆ O := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 : ζ t = ζ (t - 1) := by rw [← ζ.periodic (t - 1), sub_add_cancel]
    rw [h1]
    refine hrO ?_
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨g, f, hK, hge, hf⟩ := Cut.exists_induces_isotopic e a' k (O := k '' O)
    (k.toDiffeomorph.toHomeomorph.isOpenMap _ hO)
    (hOc.image _ k.toDiffeomorph.continuous.continuousOn) (image_mono he)
    (harc' ▸ image_mono hshort)
  have hft : f.IsTrivial := by
    obtain ⟨f', hf', ht⟩ := exists_diffeo_of_isIsotopicToIdIn hf fun h => h.2 rfl
    rwa [Diffeo.ext fun x => congrFun hf' x] at ht
  have hfO : ∀ z ∉ O, f (k z) = k z := fun z hz => by
    obtain ⟨Φ, -, -, -, hf1, S, -, hSU, hΦS⟩ := hf
    rw [← hf1]
    exact hΦS 1 _ fun h => hz (k.toDiffeomorph.injective.mem_set_image.1 (hSU h).1)
  obtain ⟨y, hy⟩ := a.exists_image_of_image_curve hK.symm.image_curve
  have hgy : g '' y.curve.range = a.curve.range := by
    rw [← hy, image_image]
    exact (image_congr fun x _ => g.toDiffeomorph.apply_symm_apply x).trans (image_id' _)
  have hk : ∀ A : Set K.base, k.symm '' (k '' A) = A := fun A =>
    (image_image _ _ _).trans
      ((image_congr fun x _ => k.toDiffeomorph.symm_apply_apply x).trans (image_id' _))
  have hj : ∀ A : Set K.base, (k.trans f).trans k.symm '' A = k.symm '' (k.trans f '' A) :=
    fun A => by
      rw [image_image]
      rfl
  have hcentres : k.trans f '' K.cap.centres = K₂.cap.centres := by
    refine Subset.antisymm hK.mapsTo_centres.image_subset fun z hz => ?_
    exact ⟨_, hK.symm.mapsTo_centres hz, (k.trans f).toDiffeomorph.apply_symm_apply z⟩
  refine ⟨y, (k.trans f).trans k.symm, 1 - δ, ⟨by linarith, by linarith⟩, fun z hz => ?_, ?_, ?_,
    ?_⟩
  · exact (congrArg k.symm (hfO z hz)).trans (k.toDiffeomorph.symm_apply_apply z)
  · rw [hj, hK.image_arc hgy, harc, hk]
  · have h1 : K₂.cap.centres = k '' {ζ 0, ζ (1 - δ)} := by
      rw [image_pair]
      refine congrArg₂ (fun x y => ({x, y} : Set K₂.base)) ?_ ?_
      · refine (ha.disc_zero true).trans (congrArg k ?_)
        simpa [hτ0] using hBζ 0
      · refine (ha.disc_zero false).trans (congrArg k ?_)
        exact (congrArg (b ∘ Prod.map τ id) (by simp)).trans
          ((hBζ (1 / 2)).trans (congrArg ζ hτ2))
    exact (hj _).trans ((congrArg (k.symm '' ·) (hcentres.trans h1)).trans (hk _))
  · refine birth_eq_of_induces hK hge hgy (hT.birth_eq_of_isRound ha (ha.near
      (normal_upper _) ?_)).symm
    rw [T.move_trans, T.move_of_isTrivial f hft, T.upper_move]
    refine (Body.bounds_map_iff (normal_upper P) k ?_).2 hP
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      obtain ⟨u, -, hu⟩ := intermediate_value_Icc zero_le_one hτ.continuous.continuousOn
        (show Int.fract v ∈ Icc (τ 0) (τ 1) by
          rw [hτ0, hτ1']
          exact ⟨Int.fract_nonneg v, (Int.fract_lt_one v).le⟩)
      refine ⟨u, congrArg k ((hBζ u).trans ?_)⟩
      rw [hu, Int.fract, ← ζ.periodic.int_mul ⌊v⌋ (v - ⌊v⌋), mul_one, sub_add_cancel]
    · rintro _ ⟨u, rfl⟩
      exact ⟨_, ⟨τ u, rfl⟩, congrArg k (hBζ u).symm⟩

end FurtherProofs.FloerNaturality.BendTheory

end
