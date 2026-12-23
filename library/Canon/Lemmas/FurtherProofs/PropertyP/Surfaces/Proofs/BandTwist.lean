/-
Twists along bands on the classes of maps to the circle.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.BandPairing
import Canon.Lemmas.Topology.BruschlinskyPairing

/-!
# Twists along bands and maps to the circle

The twist along a band in a surface turns the circles of the band, by more and more across it, and
fixes the other points.  It is a diffeomorphism.  It adds to the class of a map to the circle a
multiple of the class of the map across the band.

## Main results

* `FurtherProofs.PropertyP.exists_bandTwist`: the twist.
* `FurtherProofs.PropertyP.exists_diffeomorph_cls_comp_eq`: the classes.
-/

noncomputable section

open Set Function Filter Topology Bruschlinsky
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

open Canon (IsAnnularBand)
open Canon.IsAnnularBand (dualMap)
open Canon.Band (step contDiff_step)

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {e : ℝ × ℝ → S}

/-- A smooth map of a surface from its values along a band and off the middle part of the band. -/
theorem exists_bandExtension {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N]
    [ChartedSpace H N] (he : IsAnnularBand (𝓡 2) e) {g : ℝ × ℝ → N} {h : S → N}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (hh : ContMDiff (𝓡 2) I ∞ h)
    (hper : ∀ x s (k : ℤ), g (x + k, s) = g (x, s))
    (hgh : ∀ x s (j : ℤ), step s = j → g (x, s) = h (e (x, s))) :
    ∃ f : S → N, ContMDiff (𝓡 2) I ∞ f ∧ (∀ q, f (e q) = g q) ∧ ∀ x ∉ range e, f x = h x := by
  have hf : ∀ q, extend e g h (e q) = g q := (show g.FactorsThrough e from fun p q hpq => by
    obtain ⟨h1, k, h2⟩ := he.injective_mod p q hpq
    rw [← q.eta, h2, ← h1, hper]).extend_apply _
  have hf' : ∀ x ∉ range e, extend e g h x = h x := fun x => extend_apply' _ _ _
  refine ⟨extend e g h, fun x => ?_, hf, hf'⟩
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := hx
    rw [← (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall he.contMDiff)
      (he.bijective_mfderiv q)).contMDiffAt_comp_iff, show extend e g h ∘ e = g from funext hf]
    exact hg q
  refine (hh x).congr_of_eventuallyEq ?_
  filter_upwards [((isCompact_Icc.prod isCompact_Icc).image
    he.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
      (mt (image_subset_range e (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2)) ·) hx)] with y hy
  by_cases hye : y ∈ range e
  · obtain ⟨⟨u, s⟩, rfl⟩ := hye
    have hs : s ∉ Icc (-(1 / 2) : ℝ) (1 / 2) := fun hs => hy ⟨(Int.fract u, s),
      ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, hs⟩, by
        conv_rhs => rw [← Int.fract_add_floor u]
        simpa using (Periodic.int_mul (f := fun x => e (x, s)) (fun x => he.periodic x s) ⌊u⌋
          (Int.fract u)).symm⟩
    rw [hf]
    rcases lt_or_ge s (-(1 / 2)) with h1 | h1
    · exact hgh u s 0 ((Real.smoothTransition.zero_of_nonpos (by linarith)).trans
        Int.cast_zero.symm)
    · exact hgh u s 1 ((Real.smoothTransition.one_of_one_le
        (by linarith [lt_of_not_ge fun h2 => hs ⟨h1, h2⟩])).trans Int.cast_one.symm)
  · exact hf' y hye

/-- **The twist along a band.** -/
theorem exists_bandTwist (he : IsAnnularBand (𝓡 2) e) (m : ℤ) : ∃ Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S,
    (∀ q, Φ (e q) = e (q.1 + m * step q.2, q.2)) ∧ ∀ x ∉ range e, Φ x = x := by
  have hper (x s) (k : ℤ) : e (x + k, s) = e (x, s) := by
    simpa using Periodic.int_mul (f := fun x => e (x, s)) (fun x => he.periodic x s) k x
  choose T hT hTe hTe' using fun k : ℤ => exists_bandExtension he
    (g := fun q => e (q.1 + k * step q.2, q.2)) (h := id)
    (he.contMDiff.comp (((contDiff_fst.add (contDiff_const.mul (contDiff_step.comp
      contDiff_snd))).prodMk contDiff_snd).contMDiff)) contMDiff_id
    (fun x s j => by rw [add_right_comm, hper]) fun x s j hj => by
      have := hper x s (k * j)
      push_cast at this
      rw [hj, this]
      rfl
  have hinv (k x) : T (-k) (T k x) = x := by
    by_cases hx : x ∈ range e
    · obtain ⟨q, rfl⟩ := hx
      rw [hTe, hTe]
      simp
    · rw [hTe' _ _ hx, id, hTe' _ _ hx, id]
  exact ⟨⟨⟨T m, T (-m), hinv m, fun x => by simpa using hinv (-m) x⟩, hT m, hT (-m)⟩, hTe m, hTe' m⟩

/-- **The twist along a band on maps to the circle** adds the class of the map across the band,
times the degree along the core. -/
theorem exists_diffeomorph_cls_comp_eq (he : IsAnnularBand (𝓡 2) e) {d : C(S, Circle)}
    (hd : ∀ x, d x = dualMap e x) (m : ℤ) : ∃ Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S, ∀ {b : C(S, Circle)} {n : ℤ},
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (b x : ℂ)) →
      HasDegree (fun x => (b x : ℂ)) (fun t => e (t, 0)) n →
      cls (b.comp (Φ.toHomeomorph : C(S, S))) = cls b + (m * n) • cls d := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_bandTwist he m
  refine ⟨Φ, fun {b n} hb hn => ?_⟩
  obtain ⟨β, hβ, hβb, hβn⟩ := exists_band_angle he hb (fun _ => Circle.norm_coe _) hn
  have hβk (x s) (k : ℤ) : β (x + k, s) = β (x, s) + k * n := by
    have h1 : Periodic (fun x => β (x, s) - x * n) 1 := fun x => by
      simp only [hβn]
      ring
    have h2 := h1.int_mul k x
    simp only [mul_one] at h2
    linarith
  obtain ⟨G, hG, hGe, hGe'⟩ := exists_bandExtension he (I := 𝓘(ℝ, ℝ)) (h := fun _ => 0)
    (g := fun q => 2 * Real.pi * (β (q.1 + m * step q.2, q.2) - β q - m * n * step q.2))
    (by
      have := contDiff_step
      exact ContDiff.contMDiff (by fun_prop)) contMDiff_const
    (fun x s k => by
      simp only [add_right_comm x (k : ℝ), hβk]
      ring)
    fun x s j hj => by
      have := hβk x s (m * j)
      push_cast at this
      simp only [hj, this]
      ring
  rw [← cls_zsmul, ← cls_mul, cls_eq_cls_iff]
  refine ⟨⟨G, hG.continuous⟩, fun x => ?_⟩
  change b (Φ x) / (b x * d x ^ (m * n)) = Circle.exp (G x)
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := hx
    have hb' (q) : b (e q) = Circle.exp (2 * Real.pi * β q) := Circle.ext (by
      rw [hβb, Circle.coe_exp]
      push_cast
      rfl)
    rw [hΦ, hb', hb', hd, he.dualMap_apply, Canon.Band.phase, hGe, ← Circle.exp_intCast_mul,
      ← Circle.exp_add, ← Circle.exp_sub]
    congr 1
    push_cast
    ring
  · rw [hΦ' x hx, hGe' x hx, hd, dualMap, extend_apply' _ _ _ hx, one_zpow, mul_one, div_self',
      Circle.exp_zero]

end FurtherProofs.PropertyP
