/-
The push off the left walls.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Ovals
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Invisible
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.RightBall
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Push.Lift
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Push.Profile
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Push.Rim
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Push.Transfer

/-!
# The push

Tubes whose cores avoid the left walls are pushed right of the line at `-1/32` by an isotopy off
those walls: first off the circles over the rim and in the holes, then, in the coordinates of
phase and point, along the rows.  After it each oval crosses the link walls at its row once.

## Main results

* `HandleCalculus.Calculus.exists_push`
-/

noncomputable section

open Set Metric Function Real
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree toSphereThree)
open Kirby (secondCoord firstCoord)
open HandleCalculus.Cerf (IsTubes)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k d : ℕ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4}
  {A : E4 ≃ₗᵢ[ℝ] E4} {ψ : SphereThree → Y.carrier} {σ : Fin (k + k) → ℝ × ℂ → Y.carrier}
  {α β m : ℝ → ℝ}

/-- The rows are evenly spaced. -/
theorem rowHeight_sub (l l' : Fin k) :
    rowHeight k l - rowHeight k l' = ((l : ℝ) - l') * rowGap k := by
  simp only [rowHeight]
  ring

/-- A row after another is a gap higher or more. -/
theorem rowHeight_add_gap_le {l l' : Fin k} (h : (l : ℕ) < l') :
    rowHeight k l + rowGap k ≤ rowHeight k l' := by
  have h1 : (l : ℝ) + 1 ≤ l' := by exact_mod_cast h
  nlinarith [rowHeight_sub l l', (rowGap_mem k).1]

namespace IsColumnLevel

variable (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)

include h

/-- The inverse of the radial change undoes the push in the plane, continuously. -/
theorem holePush_planePush {w : ℂ} (hw : w ∈ planeDomain k) :
    holePush β (pairCentre k) (planePush k α w) = w ∧
      ContinuousAt (holePush β (pairCentre k)) (planePush k α w) := by
  have hq : ∀ i, holeRadius k ^ 2 / 4 < ‖planePush k α w - pairCentre k i‖ ^ 2 := fun i =>
    h.radial.map_zero ▸ h.holes.holePush_mapsTo h.radial.eq_self h.radial.strictMono le_rfl
      h.holes.pos (h.radial.map_zero.symm ▸ (profile k).pos.le)
      (fun i => sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hw.2 i)))) i
  exact ⟨h.holes.holePush_holePush h.radial.eq_self (fun x hx => h.radial.inv_eq_self hx)
    h.radial.strictMono h.radial.leftInverse le_rfl (h.radial.map_zero.symm ▸ (profile k).pos.le)
    fun i => sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hw.2 i))),
    (contDiffAt_holePush h.radial.contDiff_inv fun i => ⟨(profile k).pos.trans (hq i),
      h.radial.inv_map ▸ h.radial.strictMono_inv (hq i)⟩).continuousAt⟩

/-- Where the first coordinate vanishes lie the rim and the cores of the surgery. -/
theorem norm_secondCoord_eq_or_core {y : Y.carrier} (hy : firstCoord (j y) = 0) :
    ‖secondCoord (j y)‖ = 1 / 2 ∨ ∃ i t, y = σ i (t, 0) := by
  by_contra hcon
  simp only [not_or, not_exists] at hcon
  have key : ∀ q : SphereThree, q ∉ (roundFramedLink h.circles).toLink.sphereImage → ψ q ≠ y := by
    rintro q hq rfl
    obtain ⟨a, ha, e⟩ := h.exists_pos_smul_firstCoord hq
    rw [hy, eq_comm, smul_eq_zero, or_iff_right ha.ne'] at e
    have hn := Kirby.Straightening.norm_sq_eq (A.symm q.1)
    rw [A.symm.norm_map, show ‖q.1‖ = 1 from mem_sphere_zero_iff_norm.1 q.2, e, norm_zero] at hn
    have hs : ‖secondCoord (A.symm q.1)‖ = 1 :=
      (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by linarith)
    have hw : ‖(1 / 2 : ℝ) • secondCoord (A.symm q.1)‖ = 1 / 2 := by
      rw [norm_smul, hs]
      norm_num
    refine hcon.1 ?_
    rw [h.apply_eq_self fun i => ?_]
    · rw [show secondCoord ((1 / 2 : ℝ) • A.symm q.1) = (1 / 2 : ℝ) • secondCoord (A.symm q.1) from
        by apply Complex.ext <;> simp [secondCoord]]
      exact hw
    · have h1 := h.cutData.norm_add_lt i
      rw [Real.sqrt_sq (holeRadius_mem k).1.le] at h1
      linarith [norm_sub_norm_le ((1 / 2 : ℝ) • secondCoord (A.symm q.1)) (pairCentre k i)]
  by_cases hP : y = ψ SphereThree.northPole
  · exact key _ h.northPole_notMem hP.symm
  · obtain ⟨x, hx, e⟩ := mem_exteriorImage_of h.gluing hP fun i t => hcon.2 i t
    exact key _ (fun hm => hx (Canon.toSphereThree_injective.mem_set_image.1 hm)) e

/-- On the cores of the surgery the first coordinate vanishes. -/
theorem firstCoord_core (i : Fin (k + k)) (t : ℝ) : firstCoord (j (σ i (t, 0))) = 0 := by
  by_contra hz
  obtain ⟨p, hp, e⟩ := h.exists_planePoint_eq hz
  exact h.gluing.core_notMem i t ⟨_, h.planePoint_notMem hp, e⟩

/-- **Off the axis.** The cores are moved off the circles where the first coordinate vanishes,
off the left walls and fixing given curves off that axis. -/
theorem exists_offAxis {T : Fin d → ℝ × ℂ → Y.carrier} (hT : IsTubes T)
    (hclean : ∀ i s l, T i (s, 0) ∉ leftWall k j l) {B : Set Y.carrier} (hB : IsClosed B)
    (hBaxis : ∀ y ∈ B, firstCoord (j y) ≠ 0) :
    ∃ g : Y.carrier → Y.carrier, Canon.IsIsotopicToIdIn (𝓡 3) (⋃ l, leftWall k j l)ᶜ g ∧
      (∀ y ∈ B, g y = y) ∧
      ∀ i s, firstCoord (j (g (T i (s, 0)))) ≠ 0 ∧ ∀ l, g (T i (s, 0)) ∉ leftWall k j l := by
  obtain ⟨δ, hδ, hδp, hδ0, hrim⟩ := h.exists_rim
  have hsec : Continuous fun y : Y.carrier => secondCoord (j y) :=
    Kirby.Straightening.contDiff_secondCoord.continuous.comp h.isLevelCopy.1.continuous
  have hwall : IsClosed (⋃ l, leftWall k j l) := isClosed_iUnion_of_finite fun l =>
    (isClosed_eq (Complex.continuous_im.comp hsec) continuous_const).inter
      (isClosed_le (Complex.continuous_re.comp hsec) continuous_const)
  let δ' : Option (Fin (k + k)) → ℝ → Y.carrier := fun a =>
    a.elim δ fun i t => σ i (t, 0)
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) ∞ fun t : ℝ => (t, (0 : ℂ)) :=
    ((contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ fun t : ℝ => (t, (0 : ℂ)))).contMDiff
  have haxis : ∀ a t, firstCoord (j (δ' a t)) = 0 := fun a t => by
    cases a with
    | none => exact hδ0 t
    | some i => exact h.firstCoord_core i t
  obtain ⟨g, hg, hne⟩ := exists_isIsotopicToIdIn_avoid (hwall.isOpen_compl.inter hB.isOpen_compl)
    (fun i : Fin d => (hT.contMDiff i).comp
      (contMDiff_id.prodMk contMDiff_const : ContMDiff 𝓘(ℝ, ℝ) _ ∞ fun s : ℝ => (s, (0 : ℂ))))
    (δ := δ') (fun a => by
      cases a with
      | none => exact hδ
      | some i => exact fun t =>
          (h.gluing.solid_localDiffeomorph i (t, 0)).contMDiffAt.comp t (hline t))
    (fun i => ⟨2 * π, two_pi_pos, fun s => hT.periodic i s 0⟩) (fun a => by
      cases a with
      | none => exact ⟨2 * π, two_pi_pos, hδp⟩
      | some i => exact ⟨1, one_pos, fun t => h.gluing.solid_periodic i t 0⟩)
    (fun i s a t e => ⟨fun hm => by
        obtain ⟨l, hl⟩ := mem_iUnion.1 hm
        exact hclean i s l hl, fun hm => hBaxis _ hm (e ▸ haxis a t)⟩)
  refine ⟨g, hg.mono inter_subset_left, fun y hy => hg.apply_of_notMem fun hm => hm.2 hy,
    fun i s => ⟨fun hz => ?_, fun l hl => ?_⟩⟩
  · rcases h.norm_secondCoord_eq_or_core hz with hr | ⟨a, t, e⟩
    · obtain ⟨t, e⟩ := hrim _ hr
      exact hne i s none t e
    · exact hne i s (some a) t e
  · exact (hg.mono (V := (⋃ l, leftWall k j l)ᶜ) inter_subset_left).mapsTo (fun hm => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      exact hclean i s l hl) (mem_iUnion.2 ⟨l, hl⟩)

/-- The points of curves off the axis have coordinates in a compact part of the domain. -/
theorem exists_compact_shadow {γ : Fin d → ℝ → Y.carrier} (hγ : ∀ i, Continuous (γ i))
    (hper : ∀ i, Periodic (γ i) (2 * π)) (hax : ∀ i s, firstCoord (j (γ i s)) ≠ 0) :
    ∃ W : Set ℂ, IsCompact W ∧ W ⊆ planeDomain k ∧
      (∀ w ∈ W, ∃ φ i s, ψ (planePoint A (φ, w)) = γ i s) ∧
      ∀ i s, ∃ p : ℝ × ℂ, p.2 ∈ W ∧ ψ (planePoint A p) = γ i s := by
  have hsec : Continuous fun y : Y.carrier => secondCoord (j y) :=
    Kirby.Straightening.contDiff_secondCoord.continuous.comp h.isLevelCopy.1.continuous
  set W : Fin d → ℝ → ℂ := fun i s => holePush β (pairCentre k) (secondCoord (j (γ i s)))
  have hW : ∀ i s, ContinuousAt (W i) s ∧
      ∃ p : ℝ × ℂ, p.2 ∈ planeDomain k ∧ ψ (planePoint A p) = γ i s ∧ W i s = p.2 := fun i s => by
    obtain ⟨p, hp, e⟩ := h.exists_planePoint_eq (hax i s)
    have e' : secondCoord (j (γ i s)) = planePush k α p.2 := e ▸ h.secondCoord_planePoint hp
    obtain ⟨h1, h2⟩ := h.holePush_planePush hp
    have hc : ContinuousAt (holePush β (pairCentre k)) (secondCoord (j (γ i s))) := e'.symm ▸ h2
    exact ⟨hc.comp (f := fun s => secondCoord (j (γ i s))) (hsec.comp (hγ i)).continuousAt,
      p, hp, e, by simp only [W, e', h1]⟩
  refine ⟨⋃ i, W i '' Icc 0 (2 * π), isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
    fun s _ => (hW i s).1.continuousWithinAt, ?_, ?_, fun i s => ?_⟩
  · refine iUnion_subset fun i => image_subset_iff.2 fun s _ => ?_
    obtain ⟨-, p, hp, -, e⟩ := hW i s
    show W i s ∈ planeDomain k
    rw [e]
    exact hp
  · intro w hw
    obtain ⟨i, hw⟩ := mem_iUnion.1 hw
    obtain ⟨s, -, rfl⟩ := hw
    obtain ⟨-, p, hp, e, e'⟩ := hW i s
    exact ⟨p.1, i, s, by rw [e']; exact e⟩
  · obtain ⟨s', hs', he⟩ := (hper i).exists_mem_Ico₀ two_pi_pos s
    obtain ⟨-, p, hp, e, e'⟩ := hW i s'
    exact ⟨p, mem_iUnion.2 ⟨i, s', Ico_subset_Icc_self hs', e'⟩, e.trans he.symm⟩

end IsColumnLevel

/-- Compact sets of the domain off the left segments keep off them by a margin. -/
theorem exists_rowMargin {W : Set ℂ} (hW : IsCompact W)
    (hoff : ∀ w ∈ W, ∀ l : Fin k, w.im = rowHeight k l → -(1 / 8) < w.re) :
    ∃ δ ∈ Ioc (0 : ℝ) (1 / 16), δ ≤ rowGap k / 4 ∧
      ∀ w ∈ W, ∀ l : Fin k, |w.im - rowHeight k l| < δ → -(1 / 8) + δ < w.re := by
  have hc : Continuous fun q : ℂ × Fin k => max |q.1.im - rowHeight k q.2| (q.1.re + 1 / 8) :=
    continuous_prod_of_discrete_right.2 fun l => by fun_prop
  obtain ⟨δ₀, hδ₀, hle⟩ := (hW.prod (isCompact_univ (X := Fin k))).exists_forall_le'
    hc.continuousOn (a := 0) fun q hq => by
      rcases eq_or_ne q.1.im (rowHeight k q.2) with e | e
      · exact lt_max_of_lt_right (by linarith [hoff _ hq.1 _ e])
      · exact lt_max_of_lt_left (abs_pos.2 (sub_ne_zero.2 e))
  have hg := (rowGap_mem k).1
  refine ⟨min (δ₀ / 2) (min (1 / 16) (rowGap k / 4)), ⟨lt_min (half_pos hδ₀) (lt_min (by norm_num)
    (by linarith)), (min_le_right _ _).trans (min_le_left _ _)⟩,
    (min_le_right _ _).trans (min_le_right _ _), fun w hw l hl => ?_⟩
  have h1 := min_le_left (δ₀ / 2) (min (1 / 16) (rowGap k / 4))
  rcases le_max_iff.1 (hle (w, l) ⟨hw, mem_univ _⟩) with h2 | h2 <;> simp only at h2 <;> linarith

variable {Y₂ : ClosedOrientedManifold 3} {j₂ : Y₂.carrier → E4} {ψ₂ : SphereThree → Y₂.carrier}
  {σ₂ : Fin (k + k) → ℝ × ℂ → Y₂.carrier}

/-- **The push.** -/
theorem exists_push (h₂ : IsColumnLevel k (pairCentre k) Y₂ j₂ A ψ₂ σ₂ α β m)
    {b : Fin k → ℝ × ℂ → Y₂.carrier} (hb : IsOvalSystem k A ψ₂ b)
    {T : Fin d → ℝ × ℂ → Y₂.carrier} (hT : IsTubes T)
    (hclean : ∀ i s l, T i (s, 0) ∉ leftWall k j₂ l) :
    ∃ g : Y₂.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y₂.carrier,
      Canon.IsIsotopicToIdIn (𝓡 3) (⋃ l, leftWall k j₂ l)ᶜ g ∧
      (∀ i s, -(1 / 32) < planeAbscissa j₂ (g (T i (s, 0))) ∧
        g (T i (s, 0)) ∈ exteriorImage (roundFramedLink h₂.circles) ψ₂) ∧
      ∀ i i' : Fin k, (i' : ℕ) = i + 1 → ∀ l, ((l = i ∨ l = i') →
          CrossesOnceAt (planeAbscissa j₂) (linkWall k j₂ i i') fun t => g (b l (t, 0))) ∧
        (l ≠ i → l ≠ i' → ∀ t, g (b l (t, 0)) ∉ linkWall k j₂ i i') := by
  obtain ⟨ε, hε, hcore⟩ := hb.exists_core
  set o : Fin k → ℝ → ℂ := fun l t => ovalPoint k ε l (Circle.exp t)
  have ho : ∀ l t, o l t ∈ planeDomain k := ovalPoint_circleExp_mem_planeDomain hε
  have hos : ∀ l, ContDiff ℝ ∞ (o l) := fun l =>
    (contDiff_ovalPoint ε l).comp Cerf.contDiff_circleExp
  have hop : ∀ l, Periodic (o l) (2 * π) := fun l t => by
    simp only [o, Circle.exp_add, Circle.exp_two_pi, mul_one]
  -- off the axis
  set B : Set Y₂.carrier := ⋃ l, range fun t => ψ₂ (planePoint A (0, o l t))
  have hBc : IsCompact B := isCompact_iUnion fun l => by
    refine Periodic.compact_of_continuous (fun t => congrArg (fun w => ψ₂ (planePoint A (0, w)))
      (hop l t)) two_pi_pos.ne' ?_
    exact h₂.contMDiffOn_planePoint.continuousOn.comp_continuous
      (continuous_const.prodMk (hos l).continuous) fun t => ⟨mem_univ _, ho l t⟩
  obtain ⟨g₁, hg₁, hfix, hg₁T⟩ := h₂.exists_offAxis hT hclean
    hBc.isClosed fun y hy => by
      obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hy
      exact h₂.firstCoord_planePoint_ne_zero (p := (0, _)) (ho l t)
  obtain ⟨g₁', rfl⟩ := hg₁.exists_diffeomorph
  obtain ⟨W, hWc, hWD, hWw, hWp⟩ := h₂.exists_compact_shadow
    (γ := fun i s => g₁' (T i (s, 0)))
    (fun i => g₁'.continuous.comp ((hT.contMDiff i).continuous.comp (by fun_prop)))
    (fun i s => congrArg g₁' (hT.periodic i s 0)) (fun i s => (hg₁T i s).1)
  -- the constants
  have hcmp : IsCompact (insert (0 : ℂ) (W ∪ ⋃ l, range (o l))) :=
    (hWc.union (isCompact_iUnion fun l =>
      (hop l).compact_of_continuous two_pi_pos.ne' (hos l).continuous)).insert _
  obtain ⟨w₀, hw₀, hmax⟩ := hcmp.exists_isMaxOn (insert_nonempty _ _) continuous_norm.continuousOn
  set ρ := ‖w₀‖
  have hρ : ρ ∈ Ico (0 : ℝ) (1 / 2) := ⟨norm_nonneg _, by
    rcases hw₀ with rfl | hw | hw
    · simp [ρ]
    · exact (hWD hw).1
    · obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hw
      exact (ho l t).1⟩
  have hρW : ∀ w ∈ W, ‖w‖ ≤ ρ := fun w hw => hmax (Or.inr (Or.inl hw))
  have hρo : ∀ l t, ‖o l t‖ ≤ ρ := fun l t => hmax (Or.inr (Or.inr (mem_iUnion.2 ⟨l, t, rfl⟩)))
  obtain ⟨δ, hδ, hδg, hWoff⟩ := exists_rowMargin hWc fun w hw l hl => by
    obtain ⟨φ, i, s, e⟩ := hWw w hw
    have hm : ψ₂ (planePoint A (φ, w)) ∉ leftWall k j₂ l := e ▸ (hg₁T i s).2 l
    rw [h₂.mem_leftWall_planePoint_iff (p := (φ, w)) (hWD hw)] at hm
    refine lt_of_le_of_ne (not_lt.1 fun hlt => hm ⟨hl, hlt⟩) fun e' => (hWD hw).2
      (Fin.castAdd k l) ?_
    rw [pairCentre, Fin.append_left]
    exact Complex.ext e'.symm hl
  -- the squashing of the plane
  obtain ⟨f, hf, hfe⟩ := exists_axisContraction (contDiff_pushWeight (k := k) (ρ := ρ) (δ := δ))
    (pushWeight_mem hδ hδg) isCompact_pushSupport (fun w hw => pushWeight_eq_zero hρ hδ hδg hw)
    Complex.reCLM (v := 1) (by simp) (c := 0) (κ := 31 / 32) ⟨by norm_num, by norm_num⟩
    fun w s hs => by
      simp only [Complex.reCLM_apply]
      refine ⟨fun hw => pushWeight_anti hρ hδ hδg (by simp) ?_,
        fun hw => pushWeight_anti hρ hδ hδg (by simp) ?_⟩
      · simp only [Complex.add_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
        rw [abs_of_pos hw, abs_of_nonneg (by linarith)]
        linarith
      · simp only [Complex.sub_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
        rw [abs_of_neg hw, abs_of_nonpos (by linarith)]
        linarith
  have hfre : ∀ w, (f w).re = pushedRe k ρ δ w := fun w => by
    simp [hfe, pushedRe]
    ring
  have hfim : ∀ w, (f w).im = w.im := fun w => by simp [hfe]
  have hKD : pushSupport k ρ δ ⊆ planeDomain k := fun w hw => by
    refine ⟨by linarith [hw.1, hρ.2], fun i e => ?_⟩
    obtain ⟨x, l, hx, hc⟩ := pairCentre_eq i
    rcases hw.2 l with h' | h'
    · rw [e, hc, sub_self, abs_zero] at h'
      linarith [hδ.1]
    · rw [e, hc] at h'
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num at h' <;> linarith [hδ.1]
  have hfD : MapsTo f (planeDomain k) (planeDomain k) := (hf.mono hKD).mapsTo
  have hfd : ContDiff ℝ ∞ f := hf.contMDiff.contDiff
  obtain ⟨Φ, hΦ, hΦ', hΦ0, rfl, K, hK, hKS, hΦK⟩ := hf
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at hΦ hΦ'
  -- the lift
  obtain ⟨H, hH, hHP⟩ := exists_isIsotopicToIdIn_lift (isOpen_planeDomain k)
    h₂.contMDiffOn_planePoint (fun p hp => h₂.bijective_mfderiv_planePoint hp)
    (fun w s => congrArg ψ₂ (planePoint_periodic s w))
    (fun p p' => h₂.planePoint_injective (p := p) (p' := p'))
    (G := fun t w => Φ t w) (G' := fun t w => (Φ t).symm w) hΦ hΦ'
    (fun t => (Φ t).symm_apply_apply) (fun t => (Φ t).apply_symm_apply) hΦ0 hK
    (hKS.trans hKD) hΦK
  have hH' : Canon.IsIsotopicToIdIn (𝓡 3) (⋃ l, leftWall k j₂ l)ᶜ H := hH.mono (by
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩ hm
    obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    obtain ⟨h1, h2⟩ := (h₂.mem_leftWall_planePoint_iff (hKD (hKS hp)) l).1 hl
    rcases (hKS hp).2 l with h' | h'
    · rw [h1, sub_self, abs_zero] at h'
      linarith [hδ.1]
    · linarith [(abs_le.1 h').1, hδ.1])
  obtain ⟨H', rfl⟩ := hH'.exists_diffeomorph
  refine ⟨g₁'.trans H', hH'.comp hg₁, fun i s => ?_, fun i i' hii l => ?_⟩
  · obtain ⟨⟨φ, w⟩, hw, e⟩ := hWp i s
    have e' : (g₁'.trans H') (T i (s, 0)) = ψ₂ (planePoint A (φ, Φ 1 w)) :=
      (congrArg H' e.symm).trans (hHP (φ, w) (hWD hw))
    rw [e']
    refine ⟨?_, h₂.mem_exteriorImage (h₂.firstCoord_planePoint_ne_zero (p := (φ, _))
      (hfD (hWD hw)))⟩
    rw [planeAbscissa, h₂.secondCoord_planePoint (p := (φ, _)) (hfD (hWD hw))]
    refine h₂.lt_re_planePush (hfD (hWD hw)) ?_
    rw [hfre]
    exact pushWeight_target hρ hδ hδg (hρW w hw) (hWoff w hw)
  have hγ : ∀ t, (g₁'.trans H') (b l (t, 0)) = ψ₂ (planePoint A (0, Φ 1 (o l t))) := fun t => by
    show H' (g₁' (b l (t, 0))) = _
    rw [hcore, hfix _ (mem_iUnion.2 ⟨l, mem_range_self t⟩)]
    exact hHP (0, o l t) (ho l t)
  have hmem : ∀ t, (g₁'.trans H') (b l (t, 0)) ∈ linkWall k j₂ i i' ↔
      pushedRe k ρ δ (o l t) = -(1 / 8) ∧
        (o l t).im ∈ Icc (rowHeight k i) (rowHeight k i') := fun t => by
    rw [hγ, h₂.mem_linkWall_planePoint_iff (p := (0, _)) (hfD (ho l t)) hii, hfre, hfim]
  have hband : ∀ t, |(o l t).im - rowHeight k l| ≤ rowGap k / 4 := fun t =>
    (abs_im_ovalPoint_sub_le hε l _).trans (mul_le_of_le_one_left
      (by linarith [(rowGap_mem k).1]) hε.2)
  have hgap := (rowGap_mem k).1
  constructor
  · intro hl
    have hii' : rowHeight k i + rowGap k = rowHeight k i' := by
      have := rowHeight_sub i' i
      rw [hii] at this
      push_cast at this
      linarith
    obtain ⟨e, he, hside⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ t,
        ((o l t).im ∈ Icc (rowHeight k i) (rowHeight k i') ↔ 0 ≤ e * cos t) := by
      have him : ∀ t, (o l t).im = rowHeight k l + ε * (rowGap k / 4) * squashReal (cos t) :=
        fun t => by simp [o, ovalPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      have ha : 0 < ε * (rowGap k / 4) := mul_pos hε.1 (by linarith)
      have hs : ∀ x, 0 ≤ squashReal x ↔ 0 ≤ x := fun x => by
        rw [← strictMono_squashReal.le_iff_le (a := 0) (b := x)]
        simp [squashReal]
      have hs' : ∀ x, squashReal x ≤ 0 ↔ x ≤ 0 := fun x => by
        rw [← strictMono_squashReal.le_iff_le (a := x) (b := 0)]
        simp [squashReal]
      rcases hl with rfl | rfl
      · refine ⟨1, Or.inl rfl, fun t => ?_⟩
        have h1 := abs_le.1 (hband t)
        have h2 := him t
        rw [one_mul, ← hs, ← mul_nonneg_iff_of_pos_left ha]
        exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith [h1.2]⟩⟩
      · refine ⟨-1, Or.inr rfl, fun t => ?_⟩
        have h1 := abs_le.1 (hband t)
        have h2 := him t
        rw [neg_one_mul, neg_nonneg, ← hs']
        refine ⟨fun h => ?_, fun h => ⟨by linarith [h1.1], ?_⟩⟩
        · by_contra hn
          linarith [h.2, mul_pos ha (not_le.1 hn)]
        · linarith [mul_nonpos_of_nonneg_of_nonpos ha.le h]
    obtain ⟨t₀, hiff, hder⟩ := exists_oval_crossing hρ hδ hδg hε l he (hρo l)
    have hmem' : ∀ t, (g₁'.trans H') (b l (t, 0)) ∈ linkWall k j₂ i i' ↔
        ∃ z : ℤ, t = t₀ + z * (2 * π) := fun t =>
      ((hmem t).trans (and_congr_right' (hside t))).trans (hiff t)
    refine ⟨t₀, (hmem' t₀).2 ⟨0, by simp⟩, fun t => (hmem' t).1, ?_⟩
    rw [show (planeAbscissa j₂ ∘ fun t => (g₁'.trans H') (b l (t, 0))) =
        fun t => (planePush k α (Φ 1 (o l t))).re from funext fun t => by
      show planeAbscissa j₂ ((g₁'.trans H') (b l (t, 0))) = _
      rw [hγ, planeAbscissa, h₂.secondCoord_planePoint (p := (0, _)) (hfD (ho l t))]]
    refine h₂.deriv_re_planePush_ne_zero ((hfd.comp (hos l)).differentiable (by simp) t₀)
      (hfD (ho l t₀)) ?_ ?_
    · show (Φ 1 (o l t₀)).re = _
      rw [hfre]
      exact ((hmem t₀).1 ((hmem' t₀).2 ⟨0, by simp⟩)).1
    · rw [show (fun t => (Φ 1 (o l t)).re) = fun t => pushedRe k ρ δ (o l t) from
        funext fun t => hfre _]
      exact hder
  · intro hl hl' t ht
    obtain ⟨-, h1, h2⟩ := (hmem t).1 ht
    have h3 := abs_le.1 (hband t)
    rcases lt_trichotomy (l : ℕ) i with hlt | heq | hgt
    · linarith [rowHeight_add_gap_le hlt]
    · exact hl (Fin.ext heq)
    · rcases eq_or_lt_of_le (show (i' : ℕ) ≤ l by omega) with heq | hlt
      · exact hl' (Fin.ext heq.symm)
      · linarith [rowHeight_add_gap_le hlt]

end HandleCalculus.Calculus

end
