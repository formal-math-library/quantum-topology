/-
The classes of strips from a chord to itself.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NormalStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StripWindows
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.CylinderWords
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.DiscWord
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Letter
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.PureEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Trails

/-!
# Arcs of leading strips

Cobordisms near the trivial one, which do not move the link, have strips from each chord to itself.
These strips are near the cylinder over the chord.  So their arcs have no classes.

## Main result

* `KnotContact.IsNearTrivial.eventually_classes_eq_zero`
-/

open Filter Set Topology
open Multiplicative (ofAdd toAdd)
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness LinkCoordinates

variable {K : SpaceKnot} {p : Space} {J J' : ℕ → Phase → Phase →L[ℝ] Phase}
  {J₀ : Phase → Phase →L[ℝ] Phase} {C : ∀ n, Cobordism K p (J n) K p (J' n)} {R : ℝ}
  {S : LinkCoordinates K p}

/-- The covectors of strips from a chord to itself are near those of the chord. -/
private theorem IsNearTrivial.eventually_dist_le (h : IsNearTrivial C R J₀)
    (hJ : ∀ n, IsCylindrical (J n)) (hJ' : ∀ n, IsCylindrical (J' n)) (hJ₀ : IsCylindrical J₀)
    (hfin : Finite (LinkChord K p)) {c : LinkChord K p} {f : S.FramedChord}
    (hf : f.IsOver (c.cylinder false)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ D : (C n).Disc, D.IsStrip c c → ∀ i, ∀ z ∈ upperHalf, z ≠ D.puncture i →
      dist (unitCovector (D.toFun z)) (f.curve (z - D.puncture i).arg) ≤ η := by
  by_contra hcon
  obtain ⟨ψ, hψ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  push Not at h1
  choose D hD i z hz hzi hlt using h1
  obtain ⟨N, g, κ, 𝒯, hC⟩ := (h.comp hψ).exists_isLimitFamily_of (K₀ := K) (p₀ := p)
    (fun n => hJ _) (fun n => hJ' _) hJ₀ (φ := fun _ => Diffeomorph.refl 𝓘(ℝ, Space) Space ∞)
    (Rφ := 0) (fun _ _ _ => rfl) (IsSmoothLimit.const isOpen_univ contDiff_id.contDiffOn).tendsto
    (.of_forall fun n => ⟨fun s => rfl, rfl⟩)
  obtain ⟨n, hn⟩ := (((h.comp hψ).comp_add N).eventually_isNearTranslate_cylinder hC S.ne hfin hJ₀
    (c := c) (c₀ := fun _ => c) (c₁ := fun _ => c) tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds (D := fun n => D (n + N)) (fun n => hD _) (half_pos hη)).exists
  have h2 : 0 < ‖z (n + N) - (D (n + N)).puncture (i (n + N))‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (hzi _))
  have h3 := FramedChord.IsOver.dist_le (c := .ofLinkChord c) hf (hn (i (n + N)) _ h2) h2 (hz _)
    le_rfl (by linarith)
  linarith [hlt (n + N)]

/-- Classes put about one letter can be read off. -/
private theorem eq_zero_of_arcWord_eq {k : ℕ} (hk : k = 1) {A : Fin (k + 1) → Fin 3 → ℤ}
    (h : arcWord (wordClass Unit) A (fun _ => (chordLetter (), ofAdd 0)) =
      (chordLetter (), ofAdd 0)) : (∀ j, A j 0 = 0 ∧ A j 1 = 0) ∧ ∑ j, A j 2 = 0 := by
  subst hk
  have h1 := congrArg (fun w => Trail.ofWord (AddMonoidHom.id (ℤ × ℤ)) 0 0 w.1) h
  simp only [Trail.ofWord_arcWord, Trail.ofWord_chordLetter] at h1
  have h2 : A 0 0 = 0 ∧ A 0 1 = 0 := by simpa [Trail.letters_mul] using congrArg Trail.letters h1
  have h3 : A 1 0 = 0 ∧ A 1 1 = 0 := by
    simpa [Trail.finish_mul, h2.1, h2.2] using congrArg Trail.finish h1
  refine ⟨Fin.forall_fin_two.2 ⟨h2, h3⟩, ?_⟩
  rw [arcWord_wordClass] at h
  simpa using congrArg (fun w => toAdd w.2) h

/-- **Strips from a pure chord to itself have no classes.** -/
theorem IsNearTrivial.eventually_classes_eq_zero (h : IsNearTrivial C R J₀)
    (hmap : ∀ n, (C n).map = Diffeomorph.refl 𝓘(ℝ, Space) Space ∞) (hJ : ∀ n, IsCylindrical (J n))
    (hJ' : ∀ n, IsCylindrical (J' n)) (hJ₀ : IsCylindrical J₀) (hfin : Finite (LinkChord K p))
    {e : LinkChord K p → S.FramedChord} (he : ∀ c, (e c).IsOver (c.cylinder false)) :
    ∀ᶠ n in atTop, ∀ c : LinkChord K p, c.IsPure → ∀ D : (C n).Disc, D.IsStrip c c → ∀ A,
      S.HasClasses D.toFun D.puncture (fun i => (D.chord i).elim e fun a => (e a).reverse) (e c) A →
        (∀ j, A j 0 = 0 ∧ A j 1 = 0) ∧ ∑ j, A j 2 = 0 := by
  refine eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => ?_
  obtain ⟨η, hη, H⟩ := (e c).exists_carries
  filter_upwards [h.eventually_dist_le hJ hJ' hJ₀ hfin (he c) hη] with n hn D hD A hA
  obtain ⟨i, hi⟩ := hD.exists_puncture
  have h1 : (fun i => (D.chord i).elim e fun a => (e a).reverse) = fun _ => e c :=
    funext fun i => by rw [hD.2.2 i]; rfl
  rw [h1] at hA
  have h2 : S.IsFramedDisc D.toFun D.puncture (fun _ => e c) (e c) := by
    refine D.isDisc.isFramedDisc (fun w hw => ?_) fun i => ?_
    · have h3 : (C n).upperCylinder D.top false w = c.cylinder false w := by
        rw [Cobordism.upperCylinder, hmap, hD.1]
        exact congrFun cotangentLift_id _
      exact h3 ▸ he c w hw
    · rw [hD.2.2 i]
      exact he c
  have h3 : ((e c).curve 0).1 ≠ p ∧ ((e c).curve Real.pi).1 ≠ p := by
    obtain ⟨⟨s, hs, -⟩, ⟨t, ht, -⟩⟩ := hc
    have h4 := congrArg Prod.fst ((he c).endAt_fst false)
    have h5 := congrArg Prod.fst ((he c).endAt_fst true)
    exact ⟨h4.trans hs.symm ▸ S.ne s, h5.trans ht.symm ▸ S.ne t⟩
  refine eq_zero_of_arcWord_eq hD.2.1 (hA.arcWord_eq (κ := wordClass Unit) (x := D.puncture)
    (e := fun _ => e c) (letter := fun _ => (chordLetter (), ofAdd 0)) D.isDisc.strictMono h2
    (.refl _) (fun _ => rfl) (fun _ => rfl) commute_wordClass (.inr fun t ht => h2.fst_ne
      (fun _ => h3) (fun _ => h3.2) ht) (Eventually.frequently ?_))
  filter_upwards [eventually_gt_atTop |D.puncture i|] with r hr
  exact H (wordClass Unit) D.toFun D.puncture (fun _ => e c) (fun _ => (chordLetter (), ofAdd 0)) i
    0 r rfl (by simpa using hr) (fun j hj => absurd (hi j) hj) D.isDisc.boundary
      fun z hz _ hzi => hn D hD i z hz hzi

end KnotContact

end
