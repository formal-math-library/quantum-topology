/-
The index of the linearised equation of a disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.OfficialKinds
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Lines
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ChordIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Fields
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Images

/-!
# The index of discs

In the global frame that is tangent to the cone over the link the linearised equation of a disc has
a real boundary condition, and at its ends it tends to the equations of the cylinders over the
chords, whose indices are the degrees.  So its index is given by the degrees of the chords.

## Main results

* `KnotContact.IsDisc.hasIndex`: the discs on the link, for any target with the same frames.
* `KnotContact.LinkDisc.hasIndex`, `KnotContact.ConeDisc.hasIndex`: the official discs.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {k : ℕ} {x : Fin k → ℝ} {T : FramedTarget} {L : Set Phase} {u : ℂ → Phase} {K : SpaceKnot}
  {p : Space} {J : Phase → Phase →L[ℝ] Phase}
  {top : LinkChord K p} {c : Fin k → LinkChord K p} {b : Fin k → Bool}

/-- **The index of discs.**  The linearised equation of a disc is gauged by the global frame. -/
theorem IsDisc.hasIndex (hT : T.frame = complexFrame T.acs) (hJ : IsCylindrical T.acs)
    (hL : L ⊆ conormalCone K ∪ fibreCone p) (hb : ∀ y ∈ L, T.boundary y = linkFrame K p y)
    (h : HasMorseLinkChords K p)
    (hu : IsDisc L T.acs x u (top.cylinder false) fun i => (c i).cylinder (b i)) :
    (T.problem x u (top.radial T.acs)).HasIndex
      (top.degree + 2 + ∑ i, if b i then ((c i).degree : ℤ) else -(c i).degree) := by
  obtain ⟨V⟩ := nonempty_linkField h.notMem
  have hTc : T.IsComplex := (isComplex_linkTarget (K := K) (p := p) hJ).congr rfl hT
  have hTi : T.IsInvariant := (isInvariant_linkTarget (K := K) (p := p) hJ).congr rfl hT
  have hs0 : top.start.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [top.norm_start])
  have hradial : ∀ y : Phase, y.2 ≠ 0 →
      (T.frame y).inverse (0, y.2) = fun i => -((‖y.2‖⁻¹ * y.2 i : ℝ) * Complex.I) := fun y hy => by
    have h1 := hTc.isInvertible hy
    rw [hT] at h1 ⊢
    exact hJ.inverse_complexFrame_radial hy h1
  have hinv : ∀ z ∈ puncturedHalf x, ∀ᶠ a : ℝ in 𝓝 1, ∀ v,
      T.acs (scaleFibre a (u z)) (scaleFibre a v) = scaleFibre a (T.acs (u z) v) := fun z hz =>
    (eventually_gt_nhds one_pos).mono fun a ha => hJ.apply_scale _ a (hu.fibre_ne_zero z hz) ha
  obtain ⟨Φ, hΦ, -⟩ := hu.exists_isGaugedBy_linkField (r := top.radial T.acs) hT hJ hL hb V
  refine ⟨hu.hasRadial hTc (.of_forall hinv) (fun s hs => ?_) ?_ ?_,
    hu.image_mem_discTargets hTc fun i => .of_forall hinv, Φ, _, fun e => e.elim (top.degree + 2)
      fun i => bif b i then 2 - (c i).degree else (c i).degree + 2, hΦ, fun e => ?_, ?_⟩
  · have h0 := hu.fibre_ne_zero s ⟨by simp, fun i h => hs i (Complex.ofReal_injective h)⟩
    rw [hb _ (hu.boundary s hs), V.range_linkFrame (hL (hu.boundary s hs))]
    refine ⟨‖(u s).2‖⁻¹ • fun i => (u s).2 i, ?_⟩
    rw [map_smul, V.frame_covector h0, inv_smul_smul₀ (norm_ne_zero_iff.2 h0)]
  · intro h1
    rw [LinkChord.radial, ← hT, (hTc.isInvertible hs0).inverse_apply_eq, map_zero] at h1
    exact hs0 (congrArg Prod.snd h1)
  · obtain ⟨R, hR, hus⟩ := hu.exists_contDiffOn_exp 0 one_ne_zero
    have hU := top.isCylinderMap false
    have h1 := isExpDecaying_comp (G := fun y : Phase => (T.frame y).inverse (0, y.2))
      ((hTc.contDiffOn_inverse contDiffOn_id fun _ h => h).clm_apply
        (contDiffOn_const.prodMk contDiffOn_snd)) (fun a y ha hy =>
          hTc.inverse_scaleFibre hTi ha hy (0, y.2)) hU (.inl rfl) hus hu.asymptotic_top
    simp only [Complex.ofReal_zero, zero_add] at h1 hR
    refine h1.congr (R := R) fun w hw hw' => congrArg₂ _ (if_pos (hR w hw hw'.le)) ?_
    have h2 : (top.cylinder false (w.im * Complex.I)).2 = top.start.2 := by
      simp [LinkChord.cylinder, flowCylinder]
    rw [LinkChord.radial, ← hT]
    refine (hradial top.start hs0).trans (Eq.trans ?_ (hradial _ (hU.2.1 _)).symm)
    rw [h2]
  · cases e
    exacts [V.exists_endIndex hJ h top false, V.exists_endIndex hJ h (c _) (b _)]
  · have h1 : ∀ i, (bif b i then 2 - (c i).degree else (c i).degree + 2 : ℤ) =
        2 - if b i then ((c i).degree : ℤ) else -(c i).degree := fun i => by
      cases b i
      · simp [add_comm]
      · simp
    change (top.degree : ℤ) + 2 - ∑ i : Fin k, (bif b i then 2 - (c i).degree else
      (c i).degree + 2 : ℤ) + ((k * 2 : ℕ) : ℤ) = _
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring

theorem LinkDisc.hasIndex (D : LinkDisc K p J) (h : HasMorseLinkChords K p) :
    ((linkTarget K p J).problem D.puncture D.toFun (D.top.radial J)).HasIndex
      (D.dimension + 2) := by
  have h1 := D.isDisc.hasIndex (T := linkTarget K p J) rfl D.cylindrical subset_rfl
    (fun _ _ => rfl) h
  rwa [add_right_comm] at h1

theorem ConeDisc.hasIndex (D : ConeDisc K J) (h : HasMorseChords K) :
    ((knotTarget K J).problem D.puncture D.toFun (radialVector J D.positive)).HasIndex
      (D.positive.degree - ∑ i, ((D.negative i).degree : ℤ) + 2) := by
  obtain ⟨p, hp⟩ := ((ae_forall_ne (K.contDiff 0)).and (ae_footHessian_ne_zero K)).exists
  have hd (c : ReebChord K) : (c.toLinkChord p).degree = c.degree :=
    dif_pos (show (c.toLinkChord p).IsPure from ⟨c.start_mem, c.finish_mem⟩)
  have h1 := IsDisc.hasIndex (T := knotTarget K J) (p := p) (L := conormalCone K)
    (top := D.positive.toLinkChord p) (c := fun i => (D.negative i).toLinkChord p)
    (b := fun _ => false) rfl D.cylindrical subset_union_left (fun y hy => ?_) ⟨hp.1, h, hp.2⟩
    D.isDisc
  · simp only [hd, Bool.false_eq_true, if_false, Finset.sum_neg_distrib] at h1
    rwa [← sub_eq_add_neg, add_sub_right_comm] at h1
  · obtain ⟨-, s, hs, -⟩ := hy
    exact (if_neg fun h => hp.1 s (hs.trans h)).symm

end KnotContact

end
