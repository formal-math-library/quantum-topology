/-
Lemmas only: a sutured piece follows a family of cuts of space.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.Cuts
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Families.Cut
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Field

/-!
# Pieces along families of cuts

A family of functions on space that is constant off a compact set extends smoothly to the sphere.
So a family of cuts, flattened far away, moves a piece carried to the first cut to one carried to
the last.

## Main results

* `FloerLinks.Detection.IsCutFamily.exists_diffeomorph`
* `FloerLinks.Detection.IsCutFamily.exists_isCarried`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured
open Canon (SphereThree toSphereThree ofSphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Detection

variable {H S : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}

/-- A family that is one off a compact set extends smoothly to the sphere. -/
theorem contMDiff_extend_toSphereThree {F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF : ContDiff ℝ ∞ (uncurry F)) {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C)
    (h1 : ∀ t, ∀ x ∉ C, F t x = 1) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × SphereThree => extend toSphereThree (F p.1) 1 p.2 := by
  rintro ⟨t, z⟩
  by_cases hz : z ∈ toSphereThree '' C
  · have hne : z ≠ SphereThree.northPole := by
      obtain ⟨x, -, rfl⟩ := hz
      exact Canon.toSphereThree_ne_northPole x
    have hop : IsOpen {p : ℝ × SphereThree | p.2 ≠ SphereThree.northPole} :=
      isOpen_compl_singleton.preimage continuous_snd
    refine ContMDiffAt.congr_of_eventuallyEq ?_
      (f := fun p : ℝ × SphereThree => uncurry F (p.1, ofSphereThree p.2)) ?_
    · refine hF.contMDiff.contMDiffAt.comp (t, z) (contMDiffAt_fst.prodMk_space ?_)
      exact ContMDiffAt.comp (g := ofSphereThree) (f := Prod.snd) (t, z)
        (Canon.contMDiffOn_ofSphereThree.contMDiffAt (isOpen_compl_singleton.mem_nhds hne))
        contMDiffAt_snd
    · filter_upwards [hop.mem_nhds (show (t, z).2 ≠ SphereThree.northPole from hne)] with p hp
      conv_lhs => rw [← Canon.toSphereThree_ofSphereThree hp,
        Canon.toSphereThree_injective.extend_apply]
      rfl
  · refine ContMDiffAt.congr_of_eventuallyEq (f := fun _ => (1 : ℝ)) contMDiffAt_const ?_
    have hc : IsClosed (toSphereThree '' C) :=
      (hC.image Canon.isOpenEmbedding_toSphereThree.continuous).isClosed
    filter_upwards [(hc.preimage (continuous_snd (X := ℝ))).isOpen_compl.mem_nhds
      (show (t, z) ∈ (Prod.snd ⁻¹' (toSphereThree '' C))ᶜ from hz)] with p hp
    by_cases hp' : ∃ x, toSphereThree x = p.2
    · obtain ⟨x, hx⟩ := hp'
      rw [← hx, Canon.toSphereThree_injective.extend_apply]
      exact h1 _ x fun h => hp ⟨x, h, hx⟩
    · rw [extend_apply' _ _ _ hp']
      rfl

/-- The differential of a function on the sphere read in space. -/
theorem fderiv_comp_toSphereThree {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : SphereThree → V} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y => g (toSphereThree y)) x =
      (mfderiv (𝓡 3) 𝓘(ℝ, V) g (toSphereThree x)).comp
        (mfderiv (𝓡 3) (𝓡 3) toSphereThree x) := by
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp x (hg.mdifferentiableAt (by simp))
    (Canon.contMDiff_toSphereThree.mdifferentiableAt (by simp))

/-- **A diffeomorphism of the sphere follows a family of cuts**: it keeps the part below the first
height in space and carries it and the signs on its edge to those of the last cut. -/
theorem IsCutFamily.exists_diffeomorph (h : IsCutFamily H S) :
    ∃ E : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
      (∀ x y, E (toSphereThree x) = toSphereThree y → (0 < H 1 y ↔ 0 < H 0 x) ∧
        (H 1 y = 0 ↔ H 0 x = 0) ∧
          (H 0 x = 0 → (0 < S 1 y ↔ 0 < S 0 x) ∧ (S 1 y = 0 ↔ S 0 x = 0))) ∧
      (∀ x, H 0 x ≤ 0 → E (toSphereThree x) ≠ SphereThree.northPole) ∧
      ∀ y, H 1 y ≤ 0 → E.symm (toSphereThree y) ≠ SphereThree.northPole := by
  obtain ⟨C, hC, hpos⟩ := h.exists_compact
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
  set b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hbC : ∀ x ∈ C, b x = 1 := fun x hx => b.one_of_mem_closedBall <|
    Metric.closedBall_subset_closedBall ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))
      (hR hx)
  set F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x => b x * (H t x - 1) + 1
  set T : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x => b x * (S t x - 1) + 1
  have hout : ∀ x, x ∉ tsupport b → b x = 0 := fun x => image_eq_zero_of_notMem_tsupport
  have hb : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => b p.2 :=
    b.contDiff.comp contDiff_snd
  have hFs := contMDiff_extend_toSphereThree (F := F)
    ((hb.mul (h.contDiff_height.sub contDiff_const)).add contDiff_const)
    b.hasCompactSupport.isCompact fun t x hx => by simp [F, hout x hx]
  have hTs := contMDiff_extend_toSphereThree (F := T)
    ((hb.mul (h.contDiff_sign.sub contDiff_const)).add contDiff_const)
    b.hasCompactSupport.isCompact fun t x hx => by simp [T, hout x hx]
  set G : ℝ → SphereThree → ℝ := fun t => extend toSphereThree (F t) 1
  set U : ℝ → SphereThree → ℝ := fun t => extend toSphereThree (T t) 1
  have hpole : ∀ t, G t SphereThree.northPole = 1 := fun t =>
    extend_apply' _ _ _ fun ⟨x, hx⟩ => Canon.toSphereThree_ne_northPole x hx
  -- flattening keeps the signs of the heights and, on the edges, the signs
  have hsgn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (0 < G t (toSphereThree x) ↔ 0 < H t x) ∧
      (G t (toSphereThree x) = 0 ↔ H t x = 0) := fun t ht x => by
    rw [show G t (toSphereThree x) = F t x from Canon.toSphereThree_injective.extend_apply _ _ x]
    by_cases hx : x ∈ C
    · simp [F, hbC x hx]
    · have h0 := hpos t ht x hx
      have h1 : 0 < F t x := by
        rcases (b.nonneg : 0 ≤ b x).eq_or_lt with e | e
        · simp [F, ← e]
        · simp only [F]; nlinarith [mul_pos e h0, (b.le_one : b x ≤ 1)]
      exact ⟨iff_of_true h1 h0, iff_of_false h1.ne' h0.ne'⟩
  have hnear : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 →
      x ∈ C ∧ (fun y => (F t y, T t y)) =ᶠ[𝓝 x] fun y => (H t y, S t y) := fun t ht x hx => by
    have hxC : x ∈ C := by_contra fun hn => (hpos t ht x hn).ne' hx
    refine ⟨hxC, (b.eventuallyEq_one_of_mem_ball (Metric.mem_ball.2 ?_)).mono fun y hy => ?_⟩
    · exact (Metric.mem_closedBall.1 (hR hxC)).trans_lt
        ((le_abs_self R).trans_lt (lt_add_one _))
    · simp [F, T, show b y = 1 from hy]
  have hat : ∀ t : ℝ, ContMDiff (𝓡 3) (𝓘(ℝ).prod (𝓡 3)) ∞ fun y : SphereThree => (t, y) :=
    fun t => contMDiff_const.prodMk contMDiff_id
  have hG : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (G t) := fun t => hFs.comp (hat t)
  have hU : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (U t) := fun t => hTs.comp (hat t)
  have hFG : ∀ t y, F t y = G t (toSphereThree y) ∧ T t y = U t (toSphereThree y) := fun t y =>
    ⟨(Canon.toSphereThree_injective.extend_apply (F t) 1 y).symm,
      (Canon.toSphereThree_injective.extend_apply (T t) 1 y).symm⟩
  have hzero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, G t z = 0 → ∃ x, toSphereThree x = z ∧ H t x = 0 :=
    fun t ht z hz => by
      by_cases hn : z = SphereThree.northPole
      · rw [hn, hpole] at hz
        exact absurd hz one_ne_zero
      obtain ⟨x, rfl⟩ : ∃ x, toSphereThree x = z :=
        ⟨_, Canon.toSphereThree_ofSphereThree hn⟩
      exact ⟨x, rfl, (hsgn t ht x).2.1 hz⟩
  obtain ⟨E, hE⟩ := exists_carriesSide_of_family (H := G) (S := U) hFs hTs
    (fun t ht z hz h0 => by
      obtain ⟨x, rfl, hx⟩ := hzero t ht z hz
      refine h.regular t ht x hx ?_
      rw [show H t = Prod.fst ∘ fun y => (H t y, S t y) from rfl,
        ← ((hnear t ht x hx).2.fun_comp Prod.fst).fderiv_eq (𝕜 := ℝ),
        show (Prod.fst ∘ fun y => (F t y, T t y)) = fun y => G t (toSphereThree y) from
          funext fun y => (hFG t y).1,
        fderiv_comp_toSphereThree (hG t) x, h0]
      exact ContinuousLinearMap.zero_comp _)
    (fun t ht z hz hz' => by
      obtain ⟨x, rfl, hx⟩ := hzero t ht z hz
      have hS0 : S t x = 0 := by
        have := congrArg Prod.snd (hnear t ht x hx).2.eq_of_nhds
        exact this.symm.trans ((Canon.toSphereThree_injective.extend_apply _ _ x).symm.trans hz')
      intro v
      have hsur := h.transverse t ht x hx hS0
      rw [← (hnear t ht x hx).2.fderiv_eq (𝕜 := ℝ),
        show (fun y => (F t y, T t y)) = fun y => (G t (toSphereThree y), U t (toSphereThree y))
          from funext fun y => Prod.ext (hFG t y).1 (hFG t y).2,
        fderiv_comp_toSphereThree ((hG t).prodMk_space (hU t)) x] at hsur
      obtain ⟨w, hw⟩ := hsur v
      exact ⟨_, hw⟩)
  have hfwd : ∀ x, H 0 x ≤ 0 → E (toSphereThree x) ≠ SphereThree.northPole := fun x hx hp => by
    have := (hE (toSphereThree x)).1
    rw [hp, hpole] at this
    exact hx.not_gt ((hsgn 0 (by simp) x).1.1 (this.1 one_pos))
  have hbwd : ∀ y, H 1 y ≤ 0 → E.symm (toSphereThree y) ≠ SphereThree.northPole := fun y hy hp => by
    have := (hE.symm (toSphereThree y)).1
    rw [hp, hpole] at this
    exact hy.not_gt ((hsgn 1 (by simp) y).1.1 (this.1 one_pos))
  refine ⟨E, fun x y hxy => ?_, hfwd, hbwd⟩
  obtain ⟨h₁, h₂, h₃⟩ := hE (toSphereThree x)
  rw [hxy] at h₁ h₂ h₃
  refine ⟨((hsgn 1 (by simp) y).1.symm.trans h₁).trans (hsgn 0 (by simp) x).1,
    ((hsgn 1 (by simp) y).2.symm.trans h₂).trans (hsgn 0 (by simp) x).2, fun hx => ?_⟩
  have hy : H 1 y = 0 := (hsgn 1 (by simp) y).2.1 (h₂.2 ((hsgn 0 (by simp) x).2.2 hx))
  have hU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, H t z = 0 → U t (toSphereThree z) = S t z := fun t ht z hz =>
    (Canon.toSphereThree_injective.extend_apply _ _ z).trans
      (congrArg Prod.snd (hnear t ht z hz).2.eq_of_nhds)
  have h' := h₃ ((hsgn 0 (by simp) x).2.2 hx)
  rw [hU 1 (by simp) y hy, hU 0 (by simp) x hx] at h'
  exact h'

/-- **A piece follows a family of cuts.** -/
theorem IsCutFamily.exists_isCarried (h : IsCutFamily H S) {P : Piece SphereThree}
    {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} (hP : IsCarried P e (H 0) (S 0)) :
    ∃ e', IsCarried P e' (H 1) (S 1) := by
  obtain ⟨E, hE, hfwd, hbwd⟩ := h.exists_diffeomorph
  have key : ∀ y, (0 < P.height (e (E.symm (toSphereThree y))) ↔ 0 < H 1 y) ∧
      (P.height (e (E.symm (toSphereThree y))) = 0 ↔ H 1 y = 0) ∧
      (H 1 y = 0 → (0 < P.sign (e (E.symm (toSphereThree y))) ↔ 0 < S 1 y) ∧
        (P.sign (e (E.symm (toSphereThree y))) = 0 ↔ S 1 y = 0)) := fun y => by
    by_cases hn : E.symm (toSphereThree y) = SphereThree.northPole
    · have hy : 0 < H 1 y := not_le.1 fun h => hbwd y h hn
      rw [hn]
      exact ⟨iff_of_true hP.pole hy, iff_of_false hP.pole.ne' hy.ne', fun h => absurd h hy.ne'⟩
    · set x := ofSphereThree (E.symm (toSphereThree y))
      have hx : toSphereThree x = E.symm (toSphereThree y) := Canon.toSphereThree_ofSphereThree hn
      obtain ⟨h₁, h₂, h₃⟩ := hE x y (by rw [hx, E.apply_symm_apply])
      rw [← hx]
      exact ⟨(hP.height x).1.trans h₁.symm, (hP.height x).2.trans h₂.symm, fun h =>
        ⟨(hP.sign x (h₂.1 h)).1.trans (h₃ (h₂.1 h)).1.symm,
          (hP.sign x (h₂.1 h)).2.trans (h₃ (h₂.1 h)).2.symm⟩⟩
  refine ⟨E.symm.trans e, ⟨fun y => ⟨(key y).1, (key y).2.1⟩, ?_, fun y hy => (key y).2.2 hy⟩⟩
  show 0 < P.height (e (E.symm SphereThree.northPole))
  by_cases hn : E.symm SphereThree.northPole = SphereThree.northPole
  · rw [hn]
    exact hP.pole
  rw [← Canon.toSphereThree_ofSphereThree hn]
  refine (hP.height _).1.2 (not_le.1 fun h => hfwd _ h ?_)
  rw [Canon.toSphereThree_ofSphereThree hn, E.apply_symm_apply]

end FloerLinks.Detection

end
