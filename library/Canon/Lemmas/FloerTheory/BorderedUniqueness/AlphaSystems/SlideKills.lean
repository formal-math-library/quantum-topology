/-
Systems joined by a move kill each other's circles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.HoleExpansion
import Canon.Lemmas.FloerAnalysis.MOV.StarPotential
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Sutured.Slides.PotentialExtension
import Canon.Lemmas.Sutured.Slides.Systems

/-!
# Circles killed across one move

A local cocycle with potentials on two boundary circles of embedded pants has one on the third:
the pants are a disc with two punctures, about which the potentials of the circles are given.  So
the circles of two systems that differ by an isotopy or a handleslide kill each other.

## Main results

* `Sutured.Slides.killed_pants_boundary`: the third circle.
* `Sutured.Slides.IsSystemStep.isKilledBy`: one move.
-/

open Set Function Filter Topology Metric FloerAnalysis
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Sutured.Slides

variable {X : Type*} [TopologicalSpace X]

/-- **The third circle.**  A cocycle with potentials on all boundary images but one of embedded
pants has one on that one. -/
theorem killed_pants_boundary [T2Space X] [RegularSpace X] {G : Type*} [Group G]
    {φ : X → X → G} (hφ : IsLocalCocycle φ) {U : Set ℂ} {P : ℂ → X} (hU : IsOpen U)
    (hsub : Manifold3.discWithHoles 2 ⊆ U) (hinj : InjOn P U) (hc : ContinuousOn P U)
    (ho : ∀ O ⊆ U, IsOpen O → IsOpen (P '' O)) {C : Set X} (hC : C ∈ BP.boundaryImages P)
    (hA : ∀ A ∈ BP.boundaryImages P, A ≠ C → Killed φ A) : Killed φ C := by
  obtain ⟨U', P', R, a, ρ, hU', hc', hi', -, hρ, hin, hsep, -, hQU, -, hout, hhole, -⟩ :=
    BP.exists_pants_outer hU hc hinj ho hsub hC
  have hR : 0 < R := (hρ 0).trans_le (by linarith [hin 0, norm_nonneg (a 0)])
  obtain ⟨R', e, hRR', hec, -, hemaps, heid, -, henear⟩ :=
    BP.exists_pantsExpansion hU' hρ hin hsep hQU
  have hsphR : ∀ w ∈ sphere (0 : ℂ) R, w ∈ BP.holedDisc a ρ R := fun w hw =>
    ⟨(mem_sphere_zero_iff_norm.1 hw).le,
      fun k => (BP.lt_dist_hole (hin k) (mem_sphere_zero_iff_norm.1 hw).ge).le⟩
  have hsphk : ∀ k, sphere (a k) (ρ k) ⊆ BP.holedDisc a ρ R := fun k w hw => by
    refine ⟨?_, fun l => ?_⟩
    · have := norm_le_norm_add_norm_sub' w (a k)
      rw [← dist_eq_norm, mem_sphere.1 hw] at this
      linarith [hin k]
    · by_cases hkl : k = l
      · exact hkl ▸ (mem_sphere.1 hw).ge
      · have h := dist_triangle_left (a k) (a l) w
        have hs : ρ k + ρ l < dist (a k) (a l) := by
          fin_cases k <;> fin_cases l
          · exact absurd rfl hkl
          · exact hsep
          · simpa [dist_comm, add_comm (ρ 0)] using hsep
          · exact absurd rfl hkl
        rw [mem_sphere.1 hw] at h
        linarith
  -- a potential near each hole
  have hpot : ∀ k, ∃ (r : ℝ) (u : X → G), 0 < r ∧ ∀ w ∈ ball (a k) r, w ≠ a k →
      ∀ᶠ y in 𝓝 (P' (e w)), u (P' (e w)) = φ (P' (e w)) y * u y := fun k => by
    have hne : P' '' sphere (a k) (ρ k) ≠ C := fun h => by
      obtain ⟨w, hw⟩ := (NormedSpace.sphere_nonempty (x := a k)).2 (hρ k).le
      obtain ⟨v, hv, hvw⟩ := (h.trans hout.symm).subset (mem_image_of_mem P' hw)
      obtain rfl := hi' (hQU (hsphR v hv)) (hQU (hsphk k hw)) hvw
      exact (BP.lt_dist_hole (hin k) (mem_sphere_zero_iff_norm.1 hv).ge).ne'
        (mem_sphere.1 hw)
    obtain ⟨N, hN, hsN, u, hu⟩ := (hA _ (hhole k) hne).exists_isOpen hφ
      ((isCompact_sphere _ _).image_of_continuousOn (hc'.mono ((hsphk k).trans hQU)))
    obtain ⟨r, hr, hrw⟩ := Metric.mem_nhdsWithin_iff.1
      (henear k _ (hc'.isOpen_inter_preimage hU' hN) fun w hw =>
        ⟨hQU (hsphk k hw), hsN (mem_image_of_mem P' hw)⟩)
    exact ⟨r, u, hr, fun w hw hwk => hu _ (hrw ⟨hw, hwk⟩).1.2⟩
  choose r u hr hu using hpot
  set d := dist (a 0) (a 1)
  have hd : 0 < d := by linarith [hρ 0, hρ 1, (hsep : ρ 0 + ρ 1 < d)]
  set r' : ℂ → ℝ := fun p => if p = a 0 then min (r 0) (d / 2) else min (r 1) (d / 2)
  set κ : ℂ → ℂ → G := fun p w => if p = a 0 then u 0 (P' (e w)) else u 1 (P' (e w))
  have h10 : a 1 ≠ a 0 := fun h => hd.ne' (by simp [d, h])
  have hgc : ContinuousOn (fun w => P' (e w)) (ball 0 R' \ range a) :=
    hc'.comp (hec.mono fun w hw => hw.2) hemaps
  have hin' : ∀ k, a k ∈ ball (0 : ℂ) R' := fun k =>
    mem_ball_zero_iff.2 (by linarith [hin k, hρ k])
  obtain ⟨ν, hν⟩ := exists_potential_punctured hφ isOpen_ball
    ((convex_ball (0 : ℂ) R').starConvex (mem_ball_self (hR.trans hRR'))) (finite_range a) hgc
    (r := fun p => min (r' p) (R' - ‖p‖))
    (by
      rintro _ ⟨k, rfl⟩
      refine lt_min ?_ (sub_pos.2 (mem_ball_zero_iff.1 (hin' k)))
      fin_cases k <;> simp [r', h10, hr, hd])
    (by
      rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hkl
      refine disjoint_left.2 fun x hx hx' => ?_
      rw [mem_ball, lt_min_iff] at hx hx'
      have := dist_triangle_left (a k) (a l) x
      fin_cases k <;> fin_cases l <;> simp [r', h10, d, dist_comm] at hkl hx hx' this <;> linarith)
    (κ := κ) (by
      rintro _ ⟨k, rfl⟩ w hw hwk
      rw [mem_ball, lt_min_iff] at hw
      have hwO : w ∈ ball (0 : ℂ) R' \ range a := by
        refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
        · have := norm_le_norm_add_norm_sub' w (a k)
          rw [← dist_eq_norm] at this
          linarith [hw.2]
        rintro ⟨l, rfl⟩
        fin_cases k <;> fin_cases l <;> simp [r', h10, d, dist_comm] at hw hwk <;>
          linarith [hw.1.2]
      have hgt := (hgc.continuousAt ((isOpen_ball.sdiff (finite_range a).isClosed).mem_nhds
        hwO)).tendsto
      have hrk : dist w (a k) < r k := by
        fin_cases k <;> simp [r', h10] at hw <;> simp [hw]
      refine (hgt.eventually (hu k w (mem_ball.2 hrk) hwk)).mono fun b hb => ?_
      fin_cases k <;> simpa [κ, h10] using hb)
  have hsR : sphere (0 : ℂ) R ⊆ ball 0 R' \ range a := fun w hw =>
    ⟨mem_ball_zero_iff.2 ((mem_sphere_zero_iff_norm.1 hw).trans_lt hRR'), fun ⟨k, hk⟩ => by
      have := BP.lt_dist_hole (hin k) (mem_sphere_zero_iff_norm.1 hw).ge
      rw [hk, dist_self] at this
      linarith [hρ k]⟩
  have hcont : Continuous fun w : sphere (0 : ℂ) R => P' w :=
    continuousOn_iff_continuous_domRestrict.1 (hc'.mono fun w hw => hQU (hsphR w hw))
  have : CompactSpace (sphere (0 : ℂ) R) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hemb : IsEmbedding fun w : sphere (0 : ℂ) R => P' w :=
    (hcont.isClosedEmbedding fun v w h =>
      Subtype.ext (hi' (hQU (hsphR v v.2)) (hQU (hsphR w w.2)) h)).isEmbedding
  rw [← hout, show P' '' sphere 0 R = range fun w : sphere (0 : ℂ) R => P' w from
    image_eq_range P' _]
  refine killed_range (ν := fun w : sphere (0 : ℂ) R => ν w) hemb fun w => ?_
  filter_upwards [(continuous_subtype_val.tendsto w).eventually (hν w (hsR w.2))] with v hv
  simp only [heid w w.2, heid v v.2] at hv
  exact hv

variable [ChartedSpace ℂ X] {n : ℕ} {γ δ : Fin n → Circle → X}

/-- An injective immersion of an open plane set is open on it. -/
theorem isOpen_image_of_injective_mfderiv [IsManifold 𝓘(ℝ, ℂ) ∞ X] {U : Set ℂ} {P : ℂ → X}
    (hU : IsOpen U) (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hd : ∀ ζ ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ)) {O : Set ℂ} (hOU : O ⊆ U)
    (hO : IsOpen O) : IsOpen (P '' O) :=
  Manifold.isOpen_image_of_isLocalDiffeomorphAt hO fun x hx =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.eventually_of_mem (hU.mem_nhds (hOU hx)) fun y hy =>
        hP.contMDiffAt (hU.mem_nhds hy))
      ⟨hd x (hOU hx), (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P x).toLinearMap) rfl).1
        (hd x (hOU hx))⟩

/-- **One move.**  The circles of two systems that differ by a move kill each other. -/
theorem IsSystemStep.isKilledBy [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X] [RegularSpace X]
    (h : IsSystemStep γ δ) :
    (∀ j, IsKilledBy (fun i => range (γ i)) (range (δ j))) ∧
      ∀ i, IsKilledBy (fun j => range (δ j)) (range (γ i)) := by
  rcases h.2.2 with ⟨F, hF, h0, h1, ht⟩ | ⟨τ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hdiff, -,
    -, hbd⟩
  · have hend : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → ∀ (G : Type) [Group G]
        (φ : X → X → G), IsLocalCocycle φ → ∀ m, Killed φ (range fun u => F m (a, u)) →
          Killed φ (range fun u => F m (b, u)) := by
      intro a b ha hb G _ φ hφ m hk
      refine (show range (fun u => F m (b, u)) =
        range (fun u => F m ((1 - ((1 : I) : ℝ)) * a + ((1 : I) : ℝ) * b, u)) by simp) ▸ ?_
      refine Killed.of_homotopy hφ
        (K := fun q : I × Circle => F m ((1 - (q.1 : ℝ)) * a + (q.1 : ℝ) * b, q.2))
        ((hF m).continuous.comp (by fun_prop)) ?_ (by simpa using hk)
      simpa using ((ht b hb).1 m).1.isEmbedding
    refine ⟨fun j G _ φ hφ hγ => ?_, fun i G _ φ hφ hδ => ?_⟩
    · obtain ⟨m, hm⟩ := h1.symm.subset ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := h0.subset ⟨m, rfl⟩
      simp only [comp_apply] at hm hi
      rw [← hm]
      exact hend 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ G φ hφ m (hi ▸ hγ i)
    · obtain ⟨m, hm⟩ := h0.symm.subset ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := h1.subset ⟨m, rfl⟩
      simp only [comp_apply] at hm hj
      rw [← hm]
      exact hend 1 0 ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ G φ hφ m (hj ▸ hδ j)
  · have ho := fun O hOU hO => isOpen_image_of_injective_mfderiv hU hP hdiff (O := O) hOU hO
    change BP.boundaryImages P = _ at hbd
    have hmem : ∀ {A}, A ∈ BP.boundaryImages P →
        A = range (γ i) ∨ A = range (γ j) ∨ A = range (δ (τ j)) := fun hA => by
      rw [hbd] at hA
      exact hA
    refine ⟨fun l G _ φ hφ hγ => ?_, fun l G _ φ hφ hδ => ?_⟩
    · obtain ⟨l, rfl⟩ := τ.surjective l
      by_cases hlj : l = j
      · subst hlj
        refine killed_pants_boundary hφ hU hsub hinj hP.continuousOn ho (by simp [hbd])
          fun A hA hne => ?_
        rcases hmem hA with rfl | rfl | rfl
        exacts [hγ i, hγ _, absurd rfl hne]
      · rw [hl l hlj]
        exact hγ l
    · by_cases hlj : l = j
      · subst hlj
        refine killed_pants_boundary hφ hU hsub hinj hP.continuousOn ho (by simp [hbd])
          fun A hA hne => ?_
        rcases hmem hA with rfl | rfl | rfl
        exacts [hl i hij ▸ hδ (τ i), absurd rfl hne, hδ _]
      · rw [← hl l hlj]
        exact hδ _

end Sutured.Slides

end
