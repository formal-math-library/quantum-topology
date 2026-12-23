/-
The windows round the two contacts of a sweep.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Geometry.Proofs.Contacts
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Shell.Proofs.Windows
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.SweepTwins

/-!
# The windows of a sweep

When the pair runs alike, a fine sweep and the opposite sweep touch themselves at the two contacts
with one upper parallel and short pairs just inside the life of the pair.  So round the first
contact they have the window of a birth and round the second that of a death, the pair being run
through the other way.

## Main result

* `KhovanovStudies.LasagnaBraid.exists_sweepWindows`: **the windows at the contacts.**
-/

noncomputable section

open Set Filter FoamCat Knot Metric Lasagna.CableBraid FurtherProofs.LasagnaBraid
open Diagram (vertProj)
open scoped Manifold Topology

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {m n : ℕ} {W : Winding m} {X : Exchange W n}
  {S : X.Sweep} {η σ γ d : ℝ}

/-- Where the level has absolute value above one the two sweeps order the double points alike. -/
theorem height_lt_sweepLink_opposite (h : S.IsFine η σ γ d) {u : ℝ}
    (hu : 1 < |S.profile.level u|) (i : Fin n) (s : ℝ) (j : Fin n) (t : ℝ)
    (hij : planeProj (sweepLink h u i s) = planeProj (sweepLink h u j t))
    (hlt : sweepLink h u i s 2 < sweepLink h u j t 2) :
    sweepLink (S.isFine_opposite h) u i s 2 < sweepLink (S.isFine_opposite h) u j t 2 := by
  show (S.opposite.winding u).curve i s 2 < (S.opposite.winding u).curve j t 2
  rw [curve_two, curve_two]
  refine height_lt_opposite h hu hij ?_
  rwa [← curve_two, ← curve_two]

/-- A short time round a time has no other event. -/
theorem exists_alone (h : S.IsFine η σ γ d) (u : ℝ) :
    ∃ δ > 0, ∀ v, |v - u| < δ → v ≠ u → v ∉ eventTimes h := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (((eventTimes h).erase u).finite_toSet.isClosed.compl_mem_nhds
      fun hu => Finset.notMem_erase u _ hu)
  exact ⟨δ, hδ, fun v hv hne hmem =>
    hball (by rwa [mem_ball, Real.dist_eq]) (Finset.mem_erase.2 ⟨hne, hmem⟩)⟩

/-- **The windows at the contacts**: round the first that of a birth and round the second that of
a death, with one upper component and the other way through the pair. -/
theorem exists_sweepWindows (hN : 2 ≤ N) (h : S.IsFine η σ γ d)
    (hdir : X.dir X.fst = X.dir X.snd) :
    ∃ (hi lo : Fin n) (forth : Bool), hi ≠ lo ∧ ∀ u : ℝ,
      (S.profile.level u = 1 → ∃ δ > 0, ∀ s t, u - δ < s → s < u → u < t → t < u + δ →
        IsBirthWindow N k
          (Link.Isotopy.alongTo (isLinkFamily_sweepLink h)
            (rfl : sweepLink h s = sweepLink h s) (rfl : sweepLink h t = sweepLink h t))
          (Link.Isotopy.alongTo (isLinkFamily_sweepLink (S.isFine_opposite h))
            (rfl : sweepLink (S.isFine_opposite h) s = sweepLink (S.isFine_opposite h) s)
            (rfl : sweepLink (S.isFine_opposite h) t = sweepLink (S.isFine_opposite h) t))
          (fun e => (X.fst, pairEnd S e t)) hi lo forth) ∧
      (S.profile.level u = -1 → ∃ δ > 0, ∀ s t, u - δ < s → s < u → u < t → t < u + δ →
        IsDeathWindow N k
          (Link.Isotopy.alongTo (isLinkFamily_sweepLink h)
            (rfl : sweepLink h s = sweepLink h s) (rfl : sweepLink h t = sweepLink h t))
          (Link.Isotopy.alongTo (isLinkFamily_sweepLink (S.isFine_opposite h))
            (rfl : sweepLink (S.isFine_opposite h) s = sweepLink (S.isFine_opposite h) s)
            (rfl : sweepLink (S.isFine_opposite h) t = sweepLink (S.isFine_opposite h) t))
          (fun e => (X.fst, pairEnd S e s)) hi lo (!forth)) := by
  obtain ⟨hi, lo, forth, hne, hcontact⟩ := exists_isShortPair_sweepLink h hdir
  obtain ⟨ub, ud, hub, hbd, hud, eb, ed, heq, hin⟩ := S.profile.exists_contacts
  have hanti := S.profile.strictAntiOn_level
  -- on the far sides of the contacts
  have hout : ∀ v ∈ Icc (0 : ℝ) 1, v < ub ∨ ud < v → 1 < |S.profile.level v| := fun v hv hv' => by
    rcases hv' with hv' | hv'
    · have hl := hanti hv ⟨hub.le, (hbd.trans hud).le⟩ hv'
      exact lt_abs.2 (Or.inl (eb ▸ hl))
    · have hl := hanti ⟨(hub.trans hbd).le, hud.le⟩ hv hv'
      rw [ed] at hl
      exact lt_abs.2 (Or.inr (by linarith))
  have hQ := isLinkFamily_sweepLink h
  have hR := isLinkFamily_sweepLink (S.isFine_opposite h)
  have hsh : ∀ u i θ, planeProj (sweepLink (S.isFine_opposite h) u i θ) =
      planeProj (sweepLink h u i θ) := fun u i θ => planeProj_curve_opposite S u i θ
  refine ⟨hi, lo, forth, hne, fun u => ?_⟩
  -- the two sides of a contact
  have key : |S.profile.level u| = 1 → ∃ δ > 0, u - δ ≥ 0 ∧ u + δ ≤ 1 ∧ δ ≤ ud - ub ∧
      ∀ s t, u - δ < s → s < u → u < t → t < u + δ →
        ∃ (c : EuclideanSpace ℝ (Fin 2)) (ρ r : ℝ)
          (K K' : ℝ × ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hK : Link.IsLinkFamily K)
          (hK' : Link.IsLinkFamily K'),
          0 < ρ ∧ (∀ v, (v = s ∨ v = t) → |S.profile.level v| < 1 →
            IsTwinAt (sweepLink h v) (sweepLink (S.isFine_opposite h) v)
                (fun e => (X.fst, pairEnd S e v)) ∧
              IsShortPair (sweepLink h) u v c ρ (if S.profile.level u = 1 then forth else !forth)
                (fun e => (X.fst, pairEnd S e v)) hi lo) ∧
          ∃ hK₀ : IsTwinTangency (sweepLink h) (sweepLink (S.isFine_opposite h)) u s t K K' c ρ r,
            (Link.Isotopy.alongTo hK hK₀.start hK₀.finish).IsIsotopic
                (Link.Isotopy.alongTo hQ (rfl : sweepLink h s = sweepLink h s)
                  (rfl : sweepLink h t = sweepLink h t)) ∧
              (Link.Isotopy.alongTo hK' hK₀.start' hK₀.finish').IsIsotopic
                (Link.Isotopy.alongTo hR
                  (rfl : sweepLink (S.isFine_opposite h) s = sweepLink (S.isFine_opposite h) s)
                  (rfl : sweepLink (S.isFine_opposite h) t = sweepLink (S.isFine_opposite h) t)) :=
    fun hu => by
    obtain ⟨θ, htan, hlt, hpar, hshort⟩ := hcontact u hu
    obtain ⟨ρ, hρ, δ₁, hδ₁, htwin⟩ := exists_twinTangency hQ hR hsh htan hlt hpar
    obtain ⟨δ₂, hδ₂, hshort⟩ := hshort ρ hρ
    obtain ⟨δ₃, hδ₃, halone⟩ := exists_alone h u
    have hu01 := S.profile.mem_Ioo_of_abs_level_le hu.le
    set δ := min (min δ₁ δ₂) (min δ₃ (min (min u (1 - u)) (ud - ub))) with hδ
    have hpos : 0 < δ := lt_min (lt_min hδ₁ hδ₂)
      (lt_min hδ₃ (lt_min (lt_min hu01.1 (by linarith [hu01.2])) (by linarith)))
    have h1 : δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ ∧ δ ≤ u ∧ δ ≤ 1 - u ∧ δ ≤ ud - ub := by
      simp only [hδ, min_le_iff, le_refl, true_or, or_true, and_self]
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := h1
    refine ⟨δ, hpos, by linarith, by linarith, e₆, fun s t hs hsu hut ht => ?_⟩
    have hev : ∀ v ∈ Icc s t, v ≠ u → v ∉ eventTimes h := fun v hv => halone v
      (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    obtain ⟨K, K', hK, hK', r, hT, hiso, hiso'⟩ := htwin s t (by linarith) hsu hut (by linarith)
      fun v hv hne => exists_isProjectionOf_sweepLink h (hev v hv hne)
    refine ⟨_, ρ, r, K, K', hK, hK', hρ, fun v hv hlev => ?_, hT, hiso, hiso'⟩
    have hv' : v ∈ Icc s t ∧ v ≠ u := by
      rcases hv with rfl | rfl
      exacts [⟨⟨le_rfl, by linarith⟩, hsu.ne⟩, ⟨⟨by linarith, le_rfl⟩, hut.ne'⟩]
    refine ⟨isTwinAt_winding h (S.isFine_opposite h) hlev fun j υ hp =>
      hev v hv'.1 hv'.2 (mem_eventTimes.2 (Or.inl ⟨j, υ, hp⟩)), hshort v ?_ hlev⟩
    exact abs_lt.2 ⟨by linarith [hv'.1.1], by linarith [hv'.1.2]⟩
  constructor <;> intro hl
  · obtain ⟨δ, hδ, h0, h1, hw, hwin⟩ := key (by rw [hl, abs_one])
    have hu : u = ub := by
      have := heq.le (show |S.profile.level u| = 1 by rw [hl, abs_one])
      rcases this with e | e
      · exact e
      · rw [e, ed] at hl; norm_num at hl
    refine ⟨δ, hδ, fun s t hs hsu hut ht => ?_⟩
    obtain ⟨c, ρ, r, K, K', hK, hK', hρ, hside, hT, hiso, hiso'⟩ := hwin s t hs hsu hut ht
    obtain ⟨hM, hshort⟩ := hside t (Or.inr rfl) ((hin t).2 ⟨by linarith, by linarith⟩)
    rw [if_pos hl] at hshort
    exact isBirthWindow_of_tangency hN hQ hR hρ hK hK' hT hiso hiso'
      (height_lt_sweepLink_opposite h
        (hout s ⟨by linarith, by linarith⟩ (Or.inl (by linarith)))) hM hshort
  · obtain ⟨δ, hδ, h0, h1, hw, hwin⟩ := key (by rw [hl, abs_neg, abs_one])
    have hu : u = ud := by
      have := heq.le (show |S.profile.level u| = 1 by rw [hl, abs_neg, abs_one])
      rcases this with e | e
      · rw [e, eb] at hl; norm_num at hl
      · exact e
    refine ⟨δ, hδ, fun s t hs hsu hut ht => ?_⟩
    obtain ⟨c, ρ, r, K, K', hK, hK', hρ, hside, hT, hiso, hiso'⟩ := hwin s t hs hsu hut ht
    obtain ⟨hM, hshort⟩ := hside s (Or.inl rfl) ((hin s).2 ⟨by linarith, by linarith⟩)
    rw [if_neg (by rw [hl]; norm_num)] at hshort
    exact isDeathWindow_of_tangency hN hQ hR hρ hK hK' hT hiso hiso'
      (height_lt_sweepLink_opposite h
        (hout t ⟨by linarith, by linarith⟩ (Or.inr (by linarith)))) hM hshort

end KhovanovStudies.LasagnaBraid

end
