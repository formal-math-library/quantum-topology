/-
A connected manifold remains connected without a disc.
-/
import Canon.Lemmas.HandleCalculus.Gompf.ConnectedFibre.Glue
import Canon.Lemmas.Topology.LineOrCircle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# A closed manifold without a disc

A connected manifold of dimension at least two, and a circle, remain connected without a disc.

## Main results

* `HandleCalculus.Gompf.isPreconnected_compl_circle`: complements in the circle.
* `HandleCalculus.Gompf.isPreconnected_sdiff_of_arcs`: a compact connected manifold of dimension one
  without a connected part.
-/

open Set Metric Function Topology
open scoped Real

namespace HandleCalculus.Gompf

/-- The complement of a connected subset of the circle is connected. -/
theorem isPreconnected_compl_circle {P : Set Circle} (hP : IsPreconnected P) :
    IsPreconnected Pᶜ := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · rw [compl_empty]
    exact isPreconnected_univ
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective p
  have hlift : ∀ (c : ℝ) (w : Circle), ∃ t ∈ Ico c (c + 2 * π), Circle.exp t = w := fun c w => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    obtain ⟨t', ht', he⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos t c
    exact ⟨t', ht', he.symm⟩
  let I : Set ℝ := {t | t ∈ Ioo φ (φ + 2 * π) ∧ Circle.exp t ∉ P}
  have hI : IsPreconnected I := by
    refine OrdConnected.isPreconnected ⟨fun a ha b hb t ht => ⟨⟨ha.1.1.trans_le ht.1,
      ht.2.trans_lt hb.1.2⟩, fun htP => ?_⟩⟩
    have hopen : ∀ c d : ℝ, IsOpen (Circle.exp '' Ioo c d) := fun c d =>
      isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo
    obtain ⟨w, -, ⟨c, hc, hcw⟩, ⟨d, hd, hdw⟩⟩ := hP _ _ (hopen a b) (hopen b (a + 2 * π))
      (fun w hw => by
        obtain ⟨v, hv, rfl⟩ := hlift a w
        have hv' : a < v := hv.1.lt_of_ne fun h => ha.2 (h ▸ hw)
        rcases lt_trichotomy v b with h | rfl | h
        exacts [.inl ⟨v, ⟨hv', h⟩, rfl⟩, absurd hw hb.2, .inr ⟨v, ⟨h, hv.2⟩, rfl⟩])
      ⟨_, htP, t, ⟨ht.1.lt_of_ne fun h => ha.2 (h ▸ htP), ht.2.lt_of_ne fun h => hb.2 (h ▸ htP)⟩,
        rfl⟩
      ⟨_, hp, φ + 2 * π, ⟨hb.1.2, by linarith [ha.1.1]⟩, Circle.periodic_exp φ⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hdw.trans hcw.symm)
    have h1 : (0 : ℝ) < m := by
      by_contra h
      nlinarith [hc.2, hd.1, Real.two_pi_pos]
    have h2 : (m : ℝ) < 1 := by
      by_contra h
      nlinarith [hc.1, hd.2, Real.two_pi_pos]
    have h1' : 0 < m := by exact_mod_cast h1
    have h2' : m < 1 := by exact_mod_cast h2
    omega
  have heq : Pᶜ = Circle.exp '' I := by
    refine Subset.antisymm (fun w hw => ?_) (image_subset_iff.2 fun t ht => ht.2)
    obtain ⟨t, ht, rfl⟩ := hlift φ w
    exact ⟨t, ⟨⟨ht.1.lt_of_ne fun h => hw (h ▸ hp), ht.2⟩, hw⟩, rfl⟩
  rw [heq]
  exact hI.image _ Circle.exp.continuous.continuousOn

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A compact connected set in which every point lies in an open arc remains connected without a
connected part. -/
theorem isPreconnected_sdiff_of_arcs {B D : Set X} (hB : IsCompact B) (hBc : IsConnected B)
    (harc : ∀ x : B, ∃ g : ℝ → B, IsOpenEmbedding g ∧ x ∈ range g) (hD : IsPreconnected D)
    (hDB : D ⊆ B) : IsPreconnected (B \ D) := by
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB
  have : ConnectedSpace B := Subtype.connectedSpace hBc
  choose g hg hgx using harc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => range (g x))
    (fun x => (hg x).isOpen_range) fun x _ => mem_iUnion.2 ⟨x, hgx x⟩
  have : ∀ x : t, SecondCountableTopology (range (g x)) := fun x =>
    (hg x).isEmbedding.toHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology B :=
    TopologicalSpace.secondCountableTopology_of_countable_cover (U := fun x : t => range (g x))
      (fun x => (hg x).isOpen_range) (univ_subset_iff.1 (ht.trans
        (iUnion₂_subset fun x hx => subset_iUnion (fun x : t => range (g x)) ⟨x, hx⟩)))
  rcases OpenArc.nonempty_homeomorph_real_or_circle fun x => ⟨g x, hg x, hgx x⟩ with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact absurd e.compactSpace (not_compactSpace_iff.2 inferInstance)
  · have h1 : IsPreconnected (((↑) : B → X) ⁻¹' D) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_inter_range,
        Subtype.range_coe, inter_eq_left.2 hDB]
      exact hD
    have h2 : IsPreconnected (((↑) : B → X) ⁻¹' D)ᶜ := by
      have h3 := isPreconnected_compl_circle (h1.image e e.continuous.continuousOn)
      rw [← image_compl_eq e.bijective] at h3
      exact e.isPreconnected_image.1 h3
    have h3 := h2.image ((↑) : B → X) continuous_subtype_val.continuousOn
    rwa [← preimage_compl, image_preimage_eq_inter_range, Subtype.range_coe, inter_comm] at h3

/-- A spherical shell of dimension at least two is connected. -/
theorem isPreconnected_shell {k : ℕ} (hk : 1 < k) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    IsPreconnected {t : EuclideanSpace ℝ (Fin k) | r < ‖t‖ ∧ ‖t‖ < ρ} := by
  have h1 : IsPreconnected (sphere (0 : EuclideanSpace ℝ (Fin k)) 1) := by
    refine isPreconnected_sphere ?_ 0 1
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hk
  have h2 := (isPreconnected_Ioo (a := r) (b := ρ)).prod h1 |>.image
    (fun p : ℝ × EuclideanSpace ℝ (Fin k) => p.1 • p.2) (Continuous.continuousOn (by fun_prop))
  convert h2 using 1
  refine Subset.antisymm (fun t ht => ?_) ?_
  · have ht0 : ‖t‖ ≠ 0 := (hr.trans ht.1).ne'
    refine ⟨(‖t‖, ‖t‖⁻¹ • t), ⟨ht, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ht0]
    · simp [smul_smul, ht0]
  · rintro _ ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
    have h3 : ‖x • s‖ = x := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 hs, mul_one, Real.norm_eq_abs,
        abs_of_pos (hr.trans hx.1)]
    exact ⟨h3.symm ▸ hx.1, h3.symm ▸ hx.2⟩

/-- **A closed manifold without a disc** is connected. -/
theorem isPreconnected_sdiff_disc {k : ℕ} (hk : k ≠ 0) {B O : Set X} (hB : IsCompact B)
    (hBc : IsConnected B) (harc : k = 1 → ∀ x : B, ∃ g : ℝ → B, IsOpenEmbedding g ∧ x ∈ range g)
    {s : EuclideanSpace ℝ (Fin k) → X} {r ρ : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (hs : ContinuousOn s (ball 0 ρ)) (hi : InjOn s (ball 0 ρ)) (hO : IsOpen O)
    (hBO : B ∩ O = s '' ball 0 ρ) : IsPreconnected (B \ s '' closedBall 0 r) := by
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin k)) r ⊆ ball 0 ρ := closedBall_subset_ball hρ
  have hsB : s '' closedBall 0 r ⊆ B ∩ O := hBO ▸ image_mono hsub
  by_cases hk1 : k = 1
  · exact isPreconnected_sdiff_of_arcs hB hBc (harc hk1)
      ((convex_closedBall _ _).isPreconnected.image _ (hs.mono hsub)) (hsB.trans inter_subset_left)
  · have hC : s '' {t | r < ‖t‖ ∧ ‖t‖ < ρ} ⊆ B \ s '' closedBall 0 r := by
      rintro _ ⟨t, ht, rfl⟩
      have ht' : t ∈ ball (0 : EuclideanSpace ℝ (Fin k)) ρ := mem_ball_zero_iff.2 ht.2
      refine ⟨(hBO.symm.subset (mem_image_of_mem s ht')).1, fun ⟨u, hu, hut⟩ => ?_⟩
      rw [hi (hsub hu) ht' hut, mem_closedBall_zero_iff] at hu
      exact ht.1.not_ge hu
    have hcol : (B ∩ O) \ s '' closedBall 0 r ⊆ s '' {t | r < ‖t‖ ∧ ‖t‖ < ρ} := by
      rw [hBO]
      rintro _ ⟨⟨t, ht, rfl⟩, h⟩
      exact ⟨t, ⟨not_le.1 fun h1 => h ⟨t, mem_closedBall_zero_iff.2 h1, rfl⟩,
        mem_ball_zero_iff.1 ht⟩, rfl⟩
    obtain ⟨i⟩ : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
    have hne : (s '' {t | r < ‖t‖ ∧ ‖t‖ < ρ}).Nonempty :=
      ⟨_, EuclideanSpace.single i ((r + ρ) / 2), by
        rw [mem_ofPred_eq, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
        constructor <;> linarith, rfl⟩
    have h := isPreconnected_replace hBc.isPreconnected
      ((isPreconnected_shell (by omega) hr ρ).image s
        (hs.mono fun t ht => mem_ball_zero_iff.2 ht.2)) hne
      ((isCompact_closedBall _ _).image_of_continuousOn (hs.mono hsub)).isClosed hO
      (hsB.trans inter_subset_right)
      (hBO ▸ ⟨s 0, mem_image_of_mem s (mem_ball_self (hr.trans hρ))⟩) hcol
    rwa [union_eq_left.2 hC] at h

end HandleCalculus.Gompf
