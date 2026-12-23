/-
Deformations of ribbon diagrams over a surface can be made to stand still near the free ends.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.EndFamily
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.RibbonMotion

/-!
# Deformations that stand still near the free ends

In a diagram over a surface the ribbons are vertical near their free ends. Along a deformation
through diagrams the length of these vertical pieces can shrink to zero. Up to isotopies of the
first and the last diagram one can avoid this: the ribbons stand still near all free ends.

## Main statements

* `FurtherNotions.SurfaceDeformation.exists_still_free_ends`.
-/

open FurtherNotions
open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace RibbonGraphB
  RibbonGraphB.SurfaceDiagram
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace FurtherNotions.SurfaceDeformation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {Γ : RibbonGraphB} {x : Γ.Colouring C}

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] in
/-- Data with the same curves, framings and squares are equal. -/
theorem data_congr {γ γ' : Fin Γ.ribbons → ℝ → M × ℝ} {ν ν' : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ}
    {κ κ' : Fin Γ.coupons → ℝ × ℝ → M × ℝ} (hγ : ∀ r s, γ r s = γ' r s)
    (hν : ∀ r s, ν r s = ν' r s) (hκ : ∀ c q, κ c q = κ' c q) :
    (⟨Γ, x, γ, ν, κ⟩ : Data C M) = ⟨Γ, x, γ', ν', κ'⟩ := by
  rw [funext fun r => funext (hγ r), funext fun r => funext (hν r), funext fun c => funext (hκ c)]

/-- A diagram whose ribbons pass through all points of those of another diagram, in the same
directions and with the same framings, contains the ribbons of its figure. -/
theorem figure_fst_subset_of_retrace {γ γ' : Fin Γ.ribbons → ℝ → M × ℝ}
    {ν ν' : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ} {κ κ' : Fin Γ.coupons → ℝ × ℝ → M × ℝ}
    (hS : ∃ S : SurfaceDiagram U A B, S.data = ⟨Γ, x, γ, ν, κ⟩)
    (hS' : ∃ S : SurfaceDiagram U A B, S.data = ⟨Γ, x, γ', ν', κ'⟩)
    (h : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1, ∃ k > (0 : ℝ), γ r s = γ' r s' ∧
      spaceDeriv (γ r) s 1 = k • spaceDeriv (γ' r) s' 1 ∧ ν r s = ν' r s') :
    (ofData _ hS).figure.1 ⊆ (ofData _ hS').figure.1 := by
  rintro _ ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
  obtain ⟨s', hs', k, hk, h1, h2, h3⟩ := h r s hs
  refine ⟨r, s', hs', a * k, mul_pos ha hk, b, hb, c * k, ?_⟩
  show (γ r s, (a * outward (Γ.dir r)) • spaceDeriv (γ r) s 1,
      b • ν r s + c • spaceDeriv (γ r) s 1, x.ribbon r) =
    (γ' r s', (a * k * outward (Γ.dir r)) • spaceDeriv (γ' r) s' 1,
      b • ν' r s' + (c * k) • spaceDeriv (γ' r) s' 1, x.ribbon r)
  rw [h1, h2, h3, smul_smul, smul_smul, mul_right_comm]

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- The velocity of a curve over one point of the surface. -/
theorem spaceDeriv_of_vertical {γ : ℝ → M × ℝ} {p : M} {s : ℝ} (h : ∀ᶠ y in 𝓝 s, (γ y).1 = p) :
    spaceDeriv γ s 1 = (0, 0, deriv (fun y => (γ y).2) s) := by
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (γ y).1) s =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun _ : ℝ => p) s := Filter.EventuallyEq.mfderiv_eq h
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun _ : ℝ => p) s = 0 := mfderiv_const
  refine Prod.ext ?_ (Prod.ext ?_ fderiv_apply_one_eq_deriv)
  · exact congrArg (fun L => (L (1 : ℝ) : ℝ × ℝ).1) (h1.trans h2)
  · exact congrArg (fun L => (L (1 : ℝ) : ℝ × ℝ).2) (h1.trans h2)

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- Two curves that differ near a vertical end only, in the pace of their heights, run through the
same points in the same direction. -/
theorem exists_retrace {γ γ' : ℝ → M × ℝ} {e : Bool} {w w' m : ℝ} (hw' : 0 < w') (hw : w' < w)
    (hw1 : w < 1) {p : M} (hm : m ≠ 0) (hγ : ∀ s, w' ≤ |s - level e| → γ s = γ' s)
    (hp : ∀ s, |s - level e| < w → (γ s).1 = p ∧ (γ' s).1 = p)
    (hz : Differentiable ℝ fun s => (γ s).2) (hz' : Differentiable ℝ fun s => (γ' s).2)
    (hd : ∀ s, |s - level e| < w → m ^ 2 ≤ m * deriv (fun y => (γ y).2) s ∧
      m ^ 2 ≤ m * deriv (fun y => (γ' y).2) s)
    (he : (γ (level e)).2 = (γ' (level e)).2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ s' ∈ Icc (0 : ℝ) 1, ∃ k > (0 : ℝ), γ s = γ' s' ∧
      spaceDeriv γ s 1 = k • spaceDeriv γ' s' 1 ∧
        (s' = s ∨ |s - level e| < w ∧ |s' - level e| < w) := by
  have hm2 : 0 < m ^ 2 := by positivity
  by_cases hsw : w' < |s - level e|
  · refine ⟨s, hs, 1, one_pos, hγ s hsw.le, ?_, Or.inl rfl⟩
    rw [one_smul]
    exact spaceDeriv_congr (((continuous_abs.comp (continuous_sub_right (level e))).tendsto
      s).eventually (lt_mem_nhds hsw) |>.mono fun y hy => hγ y (le_of_lt hy)) 1
  rw [not_lt] at hsw
  -- the inner end of the interval where the heights may differ
  set e' : ℝ := level e - outward e * w' with he'
  have he'w : |e' - level e| = w' := by
    rw [he']
    cases e <;> simp [outward, abs_of_pos hw']
  have hsub (y : ℝ) : y ∈ uIcc (level e) e' ↔ y ∈ Icc (0 : ℝ) 1 ∧ |y - level e| ≤ w' := by
    rw [he', mem_uIcc, mem_Icc, abs_le]
    cases e
    · simp only [level, outward, Bool.false_eq_true, if_false]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact Or.inl ⟨by linarith, by linarith⟩
    · simp only [level, outward, if_true]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact Or.inr ⟨by linarith, by linarith⟩
  have hmaps : (γ s).2 ∈ uIcc (γ (level e)).2 (γ e').2 := by
    have hin : ∀ y ∈ interior (uIcc (level e) e'), m ^ 2 ≤ m * deriv (fun y => (γ y).2) y :=
      fun y hy => (hd y (((hsub y).1 (interior_subset hy)).2.trans_lt hw)).1
    have hs2 : s ∈ uIcc (level e) e' := (hsub s).2 ⟨hs, hsw⟩
    rcases lt_or_gt_of_ne hm with h | h
    · exact (antitoneOn_of_deriv_nonpos (convex_uIcc _ _) hz.continuous.continuousOn
        hz.differentiableOn fun y hy => by nlinarith [hin y hy]).mapsTo_uIcc hs2
    · exact (monotoneOn_of_deriv_nonneg (convex_uIcc _ _) hz.continuous.continuousOn
        hz.differentiableOn fun y hy => by nlinarith [hin y hy]).mapsTo_uIcc hs2
  rw [he, hγ e' he'w.ge] at hmaps
  obtain ⟨s', hs', hs''⟩ := intermediate_value_uIcc (f := fun y => (γ' y).2)
    hz'.continuous.continuousOn hmaps
  obtain ⟨h1, h2⟩ := (hsub s').1 hs'
  have hsw2 : |s - level e| < w := hsw.trans_lt hw
  have hsw3 : |s' - level e| < w := h2.trans_lt hw
  have hev {y : ℝ} (hy : |y - level e| < w) : ∀ᶠ y' in 𝓝 y, |y' - level e| < w :=
    ((continuous_abs.comp (continuous_sub_right (level e))).tendsto y).eventually (gt_mem_nhds hy)
  have h3 := (hd s hsw2).1
  have h4 := (hd s' hsw3).2
  refine ⟨s', h1, deriv (fun y => (γ y).2) s / deriv (fun y => (γ' y).2) s', ?_,
    Prod.ext ((hp s hsw2).1.trans (hp s' hsw3).2.symm) hs''.symm, ?_, Or.inr ⟨hsw2, hsw3⟩⟩
  · have h5 : m * deriv (fun y => (γ y).2) s / (m * deriv (fun y => (γ' y).2) s') =
        deriv (fun y => (γ y).2) s / deriv (fun y => (γ' y).2) s' := mul_div_mul_left _ _ hm
    rw [← h5]
    exact div_pos (by linarith) (by linarith)
  · rw [spaceDeriv_of_vertical ((hev hsw2).mono fun y hy => (hp y hy).1),
      spaceDeriv_of_vertical ((hev hsw3).mono fun y hy => (hp y hy).2)]
    have h5 : deriv (fun y => (γ' y).2) s' ≠ 0 := fun h => by
      rw [h, mul_zero] at h4
      linarith
    simp [div_mul_cancel₀ _ h5]

/-- Two diagrams over a surface that differ in the heights of one ribbon near a vertical free end
only are isomorphic. -/
theorem isomorphic_of_vertical_end [T2Space M] {γ γ' : Fin Γ.ribbons → ℝ → M × ℝ}
    {ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ} {κ : Fin Γ.coupons → ℝ × ℝ → M × ℝ}
    (hS : ∃ S : SurfaceDiagram U A B, S.data = ⟨Γ, x, γ, ν, κ⟩)
    (hS' : ∃ S : SurfaceDiagram U A B, S.data = ⟨Γ, x, γ', ν, κ⟩) {r₀ : Fin Γ.ribbons} {e : Bool}
    {w w' m : ℝ} (hw' : 0 < w') (hw : w' < w) (hw1 : w < 1) {p : M} {v : ℝ × ℝ × ℝ} (hm : m ≠ 0)
    (hγ : ∀ r s, (r = r₀ → w' ≤ |s - level e|) → γ r s = γ' r s)
    (hp : ∀ s, |s - level e| < w → (γ r₀ s).1 = p ∧ (γ' r₀ s).1 = p ∧ ν r₀ s = v)
    (hd : ∀ s, |s - level e| < w → m ^ 2 ≤ m * deriv (fun y => (γ r₀ y).2) s ∧
      m ^ 2 ≤ m * deriv (fun y => (γ' r₀ y).2) s)
    (he : (γ r₀ (level e)).2 = (γ' r₀ (level e)).2) :
    (ofData _ hS).SpaceIsotopic (ofData _ hS') := by
  have hz (r) : Differentiable ℝ fun s => (γ r s).2 :=
    ((ofData _ hS).strand_contMDiff r).2.differentiable (by simp)
  have hz' (r) : Differentiable ℝ fun s => (γ' r s).2 :=
    ((ofData _ hS').strand_contMDiff r).2.differentiable (by simp)
  have hν {s s' : ℝ} (h : s' = s ∨ |s - level e| < w ∧ |s' - level e| < w) : ν r₀ s = ν r₀ s' := by
    rcases h with rfl | ⟨h1, h2⟩
    exacts [rfl, (hp s h1).2.2.trans (hp s' h2).2.2.symm]
  have hsub : (ofData _ hS).figure.1 ⊆ (ofData _ hS').figure.1 := by
    refine figure_fst_subset_of_retrace hS hS' fun r s hs => ?_
    by_cases hr : r = r₀
    · subst hr
      obtain ⟨s', hs', k, hk, h1, h2, h3⟩ := exists_retrace hw' hw hw1 hm
        (fun s h => hγ r s fun _ => h) (fun s h => ⟨(hp s h).1, (hp s h).2.1⟩) (hz r) (hz' r) hd he
        hs
      exact ⟨s', hs', k, hk, h1, h2, hν h3⟩
    · have h1 : γ r = γ' r := funext fun s => hγ r s fun h => absurd h hr
      exact ⟨s, hs, 1, one_pos, by rw [h1], by rw [h1, one_smul], rfl⟩
  have hsub' : (ofData _ hS').figure.1 ⊆ (ofData _ hS).figure.1 := by
    refine figure_fst_subset_of_retrace hS' hS fun r s hs => ?_
    by_cases hr : r = r₀
    · subst hr
      obtain ⟨s', hs', k, hk, h1, h2, h3⟩ := exists_retrace hw' hw hw1 hm
        (fun s h => (hγ r s fun _ => h).symm) (fun s h => ⟨(hp s h).2.1, (hp s h).1⟩) (hz' r) (hz r)
        (fun s h => (hd s h).symm) he.symm hs
      exact ⟨s', hs', k, hk, h1, h2, hν h3⟩
    · have h1 : γ r = γ' r := funext fun s => hγ r s fun h => absurd h hr
      exact ⟨s, hs, 1, one_pos, by rw [h1], by rw [h1, one_smul], rfl⟩
  exact Relation.EqvGen.rel _ _ (isotopicB_of_figure_eq
    (Prod.ext (hsub'.antisymm hsub) rfl) ((ofData _ hS).strand_fst_mem r₀ (level_mem_Icc e)))

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- The velocity of a curve that runs through its points over the surface at the pace `l` and
through the heights `h`. -/
theorem spaceDeriv_bent {γ : ℝ → M × ℝ} {l h : ℝ → ℝ} {s : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (γ y).1) (l s))
    (hl : DifferentiableAt ℝ l s) :
    spaceDeriv (fun y => ((γ (l y)).1, h y)) s 1 = (deriv l s * (spaceDeriv γ (l s) 1).1,
      deriv l s * (spaceDeriv γ (l s) 1).2.1, deriv h s) := by
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (γ (l y)).1) s (1 : ℝ) =
      deriv l s • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (γ y).1) (l s) (1 : ℝ) := by
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) l s (1 : ℝ) = (deriv l s • (1 : ℝ) : ℝ) := by
      have h3 : fderiv ℝ l s 1 = deriv l s • (1 : ℝ) := by
        rw [fderiv_apply_one_eq_deriv, smul_eq_mul, mul_one]
      exact mfderiv_eq_fderiv (𝕜 := ℝ) (f := l) ▸ h3
    exact (mfderiv_comp_apply (f := l) (g := fun y => (γ y).1) s hγ
      hl.hasFDerivAt.hasMFDerivAt.mdifferentiableAt (1 : ℝ)).trans ((congrArg _ h2).trans
        (map_smul (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (γ y).1) (l s)) (deriv l s) (1 : ℝ)))
  refine Prod.ext ?_ (Prod.ext ?_ fderiv_apply_one_eq_deriv)
  · exact congrArg (fun v : ℝ × ℝ => v.1) h1
  · exact congrArg (fun v : ℝ × ℝ => v.2) h1

variable {γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ} {ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
  {κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ}

omit [IsOrientedAtlas M] in
/-- A smooth family remains smooth when its times and parameters are changed smoothly. -/
theorem isSmoothFamily_comp (hs : IsSmoothFamily univ γ ν κ) {k : ℝ × ℝ → ℝ × ℝ}
    (hk : ContDiff ℝ ∞ k) {j : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hj : ContDiff ℝ ∞ j) :
    IsSmoothFamily univ (fun r p => γ r (k p)) (fun r p => ν r (k p)) fun c q => κ c (j q) := by
  have hk' : MapsTo k (univ ×ˢ univ) (univ ×ˢ univ) := by simp
  have hj' : MapsTo j (univ ×ˢ univ) (univ ×ˢ univ) := by simp
  exact ⟨fun r => ⟨(hs.strand r).1.comp hk.contMDiff.contMDiffOn hk',
      (hs.strand r).2.comp hk.contDiffOn hk'⟩,
    fun r => ⟨(hs.framing r).1.comp hk.contMDiff.contMDiffOn hk',
      (hs.framing r).2.comp hk.contDiffOn hk'⟩,
    fun c => ⟨(hs.plaque c).1.comp hj.contMDiff.contMDiffOn hj',
      (hs.plaque c).2.comp hj.contDiffOn hj'⟩⟩

omit [IsOrientedAtlas M] in
/-- A smooth family remains smooth when its times and parameters are changed smoothly and one
ribbon is given other heights. -/
theorem isSmoothFamily_bent (hs : IsSmoothFamily univ γ ν κ) {k k' : ℝ × ℝ → ℝ × ℝ}
    (hk : ContDiff ℝ ∞ k) (hk' : ContDiff ℝ ∞ k') {j : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hj : ContDiff ℝ ∞ j) (r₀ : Fin Γ.ribbons) {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) :
    IsSmoothFamily univ (update (fun r p => γ r (k' p)) r₀ fun p => ((γ r₀ (k p)).1, ζ p))
      (update (fun r p => ν r (k' p)) r₀ fun p => ν r₀ (k p)) fun c q => κ c (j q) := by
  have h1 := isSmoothFamily_comp hs hk hj
  have h2 := isSmoothFamily_comp hs hk' hj
  refine ⟨fun r => ?_, fun r => ?_, h2.plaque⟩
  · by_cases hr : r = r₀
    · subst hr
      rw [update_self]
      exact ⟨(h1.strand r).1, hζ.contDiffOn⟩
    · rw [update_of_ne hr]
      exact h2.strand r
  · by_cases hr : r = r₀
    · subst hr
      rw [update_self, update_self]
      exact h1.framing r
    · rw [update_of_ne hr, update_of_ne hr]
      exact h2.framing r

/-- A deformation of ribbon diagrams over a surface can be changed by isotopies of the diagrams so
that it stands still near one free end. -/
theorem exists_still_end [T2Space M] (hs : IsSmoothFamily univ γ ν κ)
    (hS : ∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt x γ ν κ t) {r₀ : Fin Γ.ribbons}
    {e : Bool} (hb : Γ.IsFree (r₀, e)) :
    ∃ (γ' : Fin Γ.ribbons → ℝ × ℝ → M × ℝ) (ν' : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ),
      IsSmoothFamily univ γ' ν' κ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ S' : SurfaceDiagram U A B, S'.data = dataAt x γ' ν' κ t ∧
        (ofData _ (hS t)).SpaceIsotopic S') ∧
      (∃ w > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, |s - level e| < w →
        γ' r₀ (t, s) = γ' r₀ (0, s) ∧ ν' r₀ (t, s) = ν' r₀ (0, s)) ∧
      ∀ r s, (r = r₀ → 1 / 2 ≤ |s - level e|) → ∀ t,
        γ' r (t, s) = γ r (t, s) ∧ ν' r (t, s) = ν r (t, s) := by
  obtain ⟨top, a, ha, hend⟩ := exists_verticalEnd_of_family hs hS hb
  obtain ⟨m, hm, hslope⟩ := exists_slope_of_family hs hS fun t _ => hend t
  obtain ⟨L, hL⟩ := exists_pace
  have hξ : a.1.snd ≠ 0 := SurfaceBoundary.framing_ne_zero _ a ha
  have hind := eventually_linearIndependent_end hs hξ isCompact_Icc
    (fun t (_ : t ∈ Icc (0 : ℝ) 1) => hend t) (L / |m|)
  have h1 (r) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p => (γ r p).1 := by
    have h := (hs.strand r).1
    rwa [univ_prod_univ, contMDiffOn_univ] at h
  have h2 (r) : ContDiff ℝ ∞ fun p => (γ r p).2 := by
    have h := (hs.strand r).2
    rwa [univ_prod_univ, contDiffOn_univ] at h
  have h3 (r) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun p =>
      (⟨(γ r p).1, ((ν r p).1, (ν r p).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) := by
    have h := (hs.framing r).1
    rwa [univ_prod_univ, contMDiffOn_univ] at h
  have h4 (r) : ContDiff ℝ ∞ fun p => (ν r p).2.2 := by
    have h := (hs.framing r).2
    rwa [univ_prod_univ, contDiffOn_univ] at h
  -- the parameters at which the heights change steadily
  obtain ⟨ε₀, hε₀, hslope⟩ := Metric.eventually_nhds_iff.1 hslope
  simp only [Real.dist_eq] at hslope
  set w₀ := min (ε₀ / 2) (1 / 4) with hw₀
  have hw₀0 : 0 < w₀ := lt_min (half_pos hε₀) (by norm_num)
  have hw₀ε : w₀ < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hw₀1 : w₀ ≤ 1 / 4 := min_le_right _ _
  -- a neighbourhood of the end point that meets the diagrams only there
  obtain ⟨N, hNo, hyN, hN⟩ := exists_end_neighbourhood hs hS hb
    (y := (a.1.proj, level top)) rfl (fun t _ => (hend t).1) hw₀0
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 (hNo.mem_nhds hyN)
  obtain ⟨η, hη, hηW⟩ := Metric.mem_nhds_iff.1 hW
  have hnear := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
    (x₀ := level e) (P := fun s t => (γ r₀ (t, s)).1 ∈ V ∧
      (γ r₀ (t, s)).2 ∈ Metric.ball (level top) η) fun t _ => by
    have hc : Filter.Tendsto (fun z : ℝ × ℝ => γ r₀ (z.2, z.1)) (𝓝 (level e, t))
        (𝓝 (a.1.proj, level top)) := by
      rw [← (hend t).1]
      exact ((continuous_strand_of_family hs r₀).comp
        (continuous_snd.prodMk continuous_fst)).tendsto (level e, t)
    exact hc.eventually (prod_mem_nhds hV (Metric.ball_mem_nhds _ hη))
  obtain ⟨ε₁, hε₁, hgood⟩ := Metric.eventually_nhds_iff.1 (hind.and hnear)
  simp only [Real.dist_eq] at hgood
  set w₁ := min (w₀ / 2) (ε₁ / 2) with hw₁
  have hw₁0 : 0 < w₁ := lt_min (half_pos hw₀0) (half_pos hε₁)
  have hw₁w : w₁ < w₀ := (min_le_left _ _).trans_lt (half_lt_self hw₀0)
  have hw₁ε : w₁ < ε₁ := (min_le_right _ _).trans_lt (half_lt_self hε₁)
  -- the new pace and the new heights
  obtain ⟨l, hl, hl0, hl1, hlw, hl2⟩ := hL (level e) (w₁ / 2) (half_pos hw₁0)
  have hlw' (u s : ℝ) (h : w₁ ≤ |s - level e|) : l (u, s) = s := hlw u s (by linarith)
  obtain ⟨ζ, hζ, hζ1, hζw, hζ2⟩ := exists_even_height (h2 r₀) (a := level e) (v := level top)
    (w := w₁ / 8) (w₀ := w₀) hm (by linarith) (T := Icc (0 : ℝ) 1)
    (fun t _ => congrArg Prod.snd (hend t).1)
    fun t ht s h => hslope (h.trans_lt hw₀ε) t ht
  have hm2 : 0 < m ^ 2 := by positivity
  -- the diagrams with one ribbon bent near its end
  have hbent (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (h : ℝ → ℝ)
      (hh : ContDiff ℝ ∞ h) (hhw : ∀ s, w₁ ≤ |s - level e| → h s = (γ r₀ (t, s)).2)
      (hh2 : ∀ s, |s - level e| ≤ w₀ → h s ∈ uIcc (level top) (γ r₀ (t, s)).2 ∧
        m ^ 2 ≤ m * deriv h s) :
      ∃ S' : SurfaceDiagram U A B, S'.data = ⟨Γ, x,
        update (fun r s => γ r (t, s)) r₀ fun s => ((γ r₀ (t, l (u, s))).1, h s),
        update (fun r s => ν r (t, s)) r₀ fun s => ν r₀ (t, l (u, s)),
        fun c q => κ c (t, q)⟩ := by
    have hlu : ContDiff ℝ ∞ fun s => l (u, s) := hl.comp (contDiff_prodMk_right u)
    have hz0 : (γ r₀ (t, level e)).2 = level top := congrArg Prod.snd (hend t).1
    have hle : l (u, level e) = level e := by
      have := (hl2 u hu (level e)).1
      rwa [uIcc_self, mem_singleton_iff] at this
    have hnear (s : ℝ) (hsw : |s - level e| ≤ w₁) : |l (u, s) - level e| < ε₁ :=
      (abs_sub_left_of_mem_uIcc (hl2 u hu s).1).trans_lt (hsw.trans_lt hw₁ε)
    have hhe : h (level e) = level top := by
      have := (hh2 (level e) (by simp [hw₀0.le])).1
      rwa [hz0, uIcc_self, mem_singleton_iff] at this
    have hinj : InjOn h (Metric.ball (level e) w₀) := by
      have hmono : StrictMonoOn (fun s => m * h s) (Metric.ball (level e) w₀) := by
        refine strictMonoOn_of_deriv_pos (convex_ball _ _)
          (continuous_const.mul hh.continuous).continuousOn fun s hs' => ?_
        have hs'' := interior_subset hs'
        rw [Metric.mem_ball, Real.dist_eq] at hs''
        rw [deriv_const_mul_field]
        exact hm2.trans_le (hh2 s hs''.le).2
      exact fun s hs' s' hs'' heq => hmono.injOn hs' hs'' (congrArg (m * ·) heq)
    refine exists_data_eq_bent (ofData _ (hS t)) hb hlu hh hw₁w (hw₀1.trans_lt (by norm_num))
      (hN t ht).1 (hN t ht).2 hle (hhe.trans hz0.symm) (hlw' u) hhw (fun s hs' => ?_)
      (hinj.mono fun s hs' => hs'.2) (fun s hs' hsw => ?_) (fun s hs' hsw hse => ?_)
      fun s hs' hsw => ?_
    · exact ordConnected_Icc.uIcc_subset (level_mem_Icc e) hs' (hl2 u hu s).1
    · have h5 := ((hgood (hnear s hsw)).2 t ht).1
      have h6 := ((hgood (hsw.trans_lt hw₁ε)).2 t ht).2
      exact hVW ⟨h5, hηW ((convex_ball (level top) η).ordConnected.uIcc_subset
        (Metric.mem_ball_self hη) h6 (hh2 s (hsw.trans hw₁w.le)).1)⟩
    · have h5 := ((ofData _ (hS t)).strand_mem r₀ s hs' fun e' _ he' => ?_).2
      · have h6 := (hh2 s (hsw.trans hw₁w.le)).1
        have h8 : h s ≠ level top := fun h8 => hse (hinj (hsw.trans_lt hw₁w : dist s (level e) < w₀)
          (Metric.mem_ball_self hw₀0) (h8.trans hhe.symm))
        have h9 : (γ r₀ (t, s)).2 ∈ Ioo (0 : ℝ) 1 := h5
        rw [mem_uIcc] at h6
        cases top
        · simp only [level, Bool.false_eq_true, if_false] at h6 h8
          rcases h6 with h6 | h6
          · exact ⟨lt_of_le_of_ne h6.1 (Ne.symm h8), h6.2.trans_lt h9.2⟩
          · exact absurd (h6.1.trans h6.2) (not_le.2 h9.1)
        · simp only [level, if_true] at h6 h8
          rcases h6 with h6 | h6
          · exact absurd (h6.1.trans h6.2) (not_le.2 h9.2)
          · exact ⟨h9.1.trans_le h6.1, lt_of_le_of_ne h6.2 h8⟩
      · have h5 : e' ≠ e := fun h5 => hse (h5 ▸ he')
        have h6 : |s - level e| = 1 := by
          rw [he']
          cases e <;> cases e' <;> simp [level] at h5 ⊢
        linarith
    · have h5 := (hh2 s (hsw.trans hw₁w.le)).2
      have h6 : |m| ≤ |deriv h s| := by
        have h7 : |m| * |m| ≤ |m| * |deriv h s| := by
          rw [← abs_mul, ← abs_mul, ← sq, abs_of_pos hm2]
          exact h5.trans (le_abs_self _)
        exact le_of_mul_le_mul_left h7 (abs_pos.2 hm)
      have h7 := (hgood (hnear s hsw)).1 t ht (deriv (fun s => l (u, s)) s) (deriv h s)
        (abs_pos.1 ((abs_pos.2 hm).trans_le h6)) ((hl2 u hu s).2.trans ?_)
      · have h8 := spaceDeriv_bent (γ := fun y => γ r₀ (t, y)) (h := h) (s := s)
          (((h1 r₀).comp (contDiff_prodMk_right t).contMDiff).mdifferentiableAt (by simp))
          (hlu.differentiable (by simp) s)
        rw [← h8] at h7
        exact h7
      · have hL0 : 0 ≤ L := (abs_nonneg _).trans (hl2 u hu s).2
        rw [div_mul_eq_mul_div, le_div_iff₀ (abs_pos.2 hm)]
        exact mul_le_mul_of_nonneg_left h6 hL0
  have hpace : ContDiff ℝ ∞ fun p : ℝ × ℝ => l (1, p.2) :=
    hl.comp (contDiff_const.prodMk contDiff_snd)
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨update γ r₀ fun p => ((γ r₀ (p.1, l (1, p.2))).1, ζ p),
    update ν r₀ fun p => ν r₀ (p.1, l (1, p.2)),
    isSmoothFamily_bent hs (contDiff_fst.prodMk hpace) contDiff_id contDiff_id r₀ hζ,
    fun t ht => ?_, ⟨w₁ / 8, by linarith, fun t ht s hsw => ?_⟩, fun r s hrs t => ?_⟩
  · -- bend the ribbon, keeping its heights
    have hzs : ContDiff ℝ ∞ fun s => (γ r₀ (t, s)).2 := (h2 r₀).comp (contDiff_prodMk_right t)
    have hz2 (s : ℝ) (h : |s - level e| ≤ w₀) :
        (γ r₀ (t, s)).2 ∈ uIcc (level top) (γ r₀ (t, s)).2 ∧
          m ^ 2 ≤ m * deriv (fun y => (γ r₀ (t, y)).2) s :=
      ⟨right_mem_uIcc, hslope (h.trans_lt hw₀ε) t ht⟩
    set σ : ℝ → ℝ := Real.smoothTransition with hσ
    have hσI (τ : ℝ) : σ τ ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
    have hσs : ContDiff ℝ ∞ fun p : ℝ × ℝ => l (σ p.1, p.2) :=
      hl.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
    set γ₁ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ := update (fun r p => γ r (t, p.2)) r₀
      fun p => ((γ r₀ (t, l (σ p.1, p.2))).1, (γ r₀ (t, p.2)).2) with hγ₁
    set ν₁ : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ := update (fun r p => ν r (t, p.2)) r₀
      fun p => ν r₀ (t, l (σ p.1, p.2)) with hν₁
    have hs₁ : IsSmoothFamily univ γ₁ ν₁ fun c q => κ c (t, q.2) :=
      isSmoothFamily_bent hs (contDiff_const.prodMk hσs) (contDiff_const.prodMk contDiff_snd)
        (contDiff_const.prodMk contDiff_snd) r₀
        ((h2 r₀).comp (contDiff_const.prodMk contDiff_snd))
    have hV (τ : ℝ) : ∃ S : SurfaceDiagram U A B,
        S.data = dataAt x γ₁ ν₁ (fun c q => κ c (t, q.2)) τ := by
      obtain ⟨S, hS⟩ := hbent t ht (σ τ) (hσI τ) _ hzs (fun _ _ => rfl) hz2
      refine ⟨S, hS.trans ?_⟩
      have e1 : (fun r s => γ₁ r (τ, s)) = update (fun r s => γ r (t, s)) r₀
          fun s => ((γ r₀ (t, l (σ τ, s))).1, (γ r₀ (t, s)).2) :=
        funext fun r => apply_update (fun _ (k : ℝ × ℝ → M × ℝ) s => k (τ, s)) _ r₀ _ r
      have e2 : (fun r s => ν₁ r (τ, s)) = update (fun r s => ν r (t, s)) r₀
          fun s => ν r₀ (t, l (σ τ, s)) :=
        funext fun r => apply_update (fun _ (k : ℝ × ℝ → ℝ × ℝ × ℝ) s => k (τ, s)) _ r₀ _ r
      unfold dataAt
      rw [e1, e2]
    have hmove : (ofData _ (hV 0)).SpaceIsotopic (ofData _ (hV 1)) := by
      refine isomorphic_of_ribbon_motion hs₁ (S := fun τ => ofData _ (hV τ)) (fun _ => rfl)
        (fun _ _ _ => rfl) (fun r _ e' => ?_) 0 1
      by_cases hr : r = r₀
      swap
      · simp only [hγ₁, hν₁, update_of_ne hr, and_self, implies_true, Filter.eventually_true]
      subst hr
      by_cases he : e' = e
      · subst he
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hend t).2.2
        filter_upwards [Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hε))
          self_mem_nhdsWithin] with s hs' τ
        have key (τ : ℝ) : (γ r (t, l (σ τ, s))).1 = a.1.proj ∧
            ν r (t, l (σ τ, s)) = ν r (t, level e') := by
          have h5 := (hl2 (σ τ) (hσI τ) s).1
          exact hball ⟨(abs_sub_left_of_mem_uIcc h5).trans_lt hs'.1,
            ordConnected_Icc.uIcc_subset (level_mem_Icc e') hs'.2 h5⟩
        simp only [hγ₁, hν₁, update_self, (key _).1, (key _).2, and_self]
      · have h5 : w₁ < |level e' - level e| := by
          have : |level e' - level e| = 1 := by
            cases e <;> cases e' <;> simp [level] at he ⊢
          linarith
        have h6 : ∀ᶠ s in 𝓝 (level e'), w₁ < |s - level e| :=
          ((continuous_abs.comp (continuous_sub_right (level e))).tendsto _).eventually
            (lt_mem_nhds h5)
        filter_upwards [h6.filter_mono nhdsWithin_le_nhds] with s hs' τ
        simp only [hγ₁, hν₁, update_self, hlw' _ s hs'.le, and_self]
    have hA := hbent t ht 1 hone _ hzs (fun _ _ => rfl) hz2
    have hB := hbent t ht 1 hone (fun s => ζ (t, s)) (hζ.comp (contDiff_prodMk_right t))
      (fun s h => hζw t s (by linarith)) (hζ2 t ht)
    have hAB : (ofData _ hA).SpaceIsotopic (ofData _ hB) := by
      refine isomorphic_of_vertical_end hA hB (r₀ := r₀) (e := e) (w := w₁ / 2) (w' := w₁ / 4)
        (p := a.1.proj) (v := ν r₀ (t, level e)) (by linarith) (by linarith) (by linarith) hm
        (fun r s h => ?_) (fun s h => ?_) (fun s h => ?_) ?_
      · by_cases hr : r = r₀
        · subst hr
          have h5 := h rfl
          simp only [update_self, hζw t s (by linarith)]
        · simp only [update_of_ne hr]
      · have e1 : l (1, s) = level e := hl1 s h.le
        simp only [update_self, e1, (hend t).1, and_self]
      · simp only [update_self]
        have h5 : |s - level e| ≤ w₀ := by linarith
        exact ⟨(hz2 s h5).2, (hζ2 t ht s h5).2⟩
      · have e1 : |level e - level e| ≤ w₁ / 8 := by
          rw [sub_self, abs_zero]
          linarith
        simp only [update_self, hζ1 t _ e1, (hend t).1, sub_self, mul_zero, add_zero]
    have f0 (r s) : γ r (t, s) = γ₁ r (0, s) ∧ ν r (t, s) = ν₁ r (0, s) := by
      by_cases hr : r = r₀
      · subst hr
        simp only [hγ₁, hν₁, hσ, update_self, Real.smoothTransition.zero, hl0, and_self]
      · simp only [hγ₁, hν₁, update_of_ne hr, and_self]
    have f1 (r s) : γ₁ r (1, s) = update (fun r s => γ r (t, s)) r₀
          (fun s => ((γ r₀ (t, l (1, s))).1, (γ r₀ (t, s)).2)) r s ∧
        ν₁ r (1, s) = update (fun r s => ν r (t, s)) r₀ (fun s => ν r₀ (t, l (1, s))) r s := by
      by_cases hr : r = r₀
      · subst hr
        simp only [hγ₁, hν₁, hσ, update_self, Real.smoothTransition.one, and_self]
      · simp only [hγ₁, hν₁, update_of_ne hr, and_self]
    have f2 (r s) : update (fun r s => γ r (t, s)) r₀
          (fun s => ((γ r₀ (t, l (1, s))).1, ζ (t, s))) r s =
            update γ r₀ (fun p => ((γ r₀ (p.1, l (1, p.2))).1, ζ p)) r (t, s) ∧
        update (fun r s => ν r (t, s)) r₀ (fun s => ν r₀ (t, l (1, s))) r s =
          update ν r₀ (fun p => ν r₀ (p.1, l (1, p.2))) r (t, s) := by
      by_cases hr : r = r₀
      · subst hr
        simp only [update_self, and_self]
      · simp only [update_of_ne hr, and_self]
    have e0 : ofData _ (hS t) = ofData _ (hV 0) := data_injective
      (data_congr (fun r s => (f0 r s).1) (fun r s => (f0 r s).2) fun _ _ => rfl)
    have e1 : ofData _ (hV 1) = ofData _ hA := data_injective
      (data_congr (fun r s => (f1 r s).1) (fun r s => (f1 r s).2) fun _ _ => rfl)
    exact ⟨ofData _ hB, data_congr (fun r s => (f2 r s).1) (fun r s => (f2 r s).2) fun _ _ => rfl,
      e0 ▸ hmove.trans _ _ _ (e1 ▸ hAB)⟩
  · have e1 : l (1, s) = level e := hl1 s (by linarith)
    simp only [update_self, e1, (hend _).1, (hend _).2.1, hζ1 _ s hsw.le, and_self]
  · by_cases hr : r = r₀
    · subst hr
      have h5 := hrs rfl
      simp only [update_self, hlw' 1 s (by linarith), hζw t s (by linarith), and_self]
    · simp only [update_of_ne hr, and_self]

/-- A deformation of ribbon diagrams over a surface can be changed by isotopies of the first and
the last diagram so that it stands still near given free ends. -/
theorem exists_still_of_finset [T2Space M] (hs : IsSmoothFamily univ γ ν κ)
    (hS : ∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt x γ ν κ t)
    (F : Finset (Fin Γ.ribbons × Bool)) (hF : ∀ b ∈ F, Γ.IsFree b) :
    ∃ (γ' : Fin Γ.ribbons → ℝ × ℝ → M × ℝ) (ν' : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ)
      (κ' : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ), IsSmoothFamily univ γ' ν' κ' ∧
      ∃ hS' : ∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt x γ' ν' κ' t,
        (ofData _ (hS 0)).SpaceIsotopic (ofData _ (hS' 0)) ∧
        (ofData _ (hS 1)).SpaceIsotopic (ofData _ (hS' 1)) ∧
        ∀ b ∈ F, ∃ w > 0, ∀ t s, |s - level b.2| < w →
          γ' b.1 (t, s) = γ' b.1 (0, s) ∧ ν' b.1 (t, s) = ν' b.1 (0, s) := by
  induction F using Finset.induction_on with
  | empty => exact ⟨γ, ν, κ, hs, hS, Relation.EqvGen.refl _, Relation.EqvGen.refl _, by simp⟩
  | insert b F hbF ih =>
    obtain ⟨γ₁, ν₁, κ₁, hs₁, hS₁, h0, h1, hstill⟩ :=
      ih fun b hb => hF b (Finset.mem_insert_of_mem hb)
    obtain ⟨γ₂, ν₂, hs₂, hS₂, ⟨w, hw, hb⟩, hold⟩ :=
      exists_still_end hs₁ hS₁ (hF b (Finset.mem_insert_self b F))
    set σ : ℝ → ℝ := Real.smoothTransition with hσ
    have hσI (τ : ℝ) : σ τ ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
    have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
    have hS₃ (t : ℝ) : ∃ S : SurfaceDiagram U A B, S.data = dataAt x (fun r p => γ₂ r (σ p.1, p.2))
        (fun r p => ν₂ r (σ p.1, p.2)) (fun c q => κ₁ c (σ q.1, q.2)) t := by
      obtain ⟨S, hS, -⟩ := hS₂ (σ t) (hσI t)
      exact ⟨S, hS⟩
    have hiso (t : ℝ) (ht : σ t = t) : (ofData _ (hS₁ t)).SpaceIsotopic (ofData _ (hS₃ t)) := by
      obtain ⟨S, hd, hiso⟩ := hS₂ t (ht ▸ hσI t)
      have e : S = ofData _ (hS₃ t) := data_injective (hd.trans (by
        show _ = dataAt x γ₂ ν₂ κ₁ (σ t)
        rw [ht]))
      exact e ▸ hiso
    refine ⟨_, _, _, isSmoothFamily_comp hs₂ ((hσs.comp contDiff_fst).prodMk contDiff_snd)
      ((hσs.comp contDiff_fst).prodMk contDiff_snd), hS₃,
      h0.trans _ _ _ (hiso 0 Real.smoothTransition.zero),
      h1.trans _ _ _ (hiso 1 Real.smoothTransition.one), fun b' hb' => ?_⟩
    rcases Finset.mem_insert.1 hb' with rfl | hb'
    · refine ⟨w, hw, fun t s h => ?_⟩
      obtain ⟨h2, h3⟩ := hb (σ t) (hσI t) s h
      obtain ⟨h4, h5⟩ := hb (σ 0) (hσI 0) s h
      exact ⟨h2.trans h4.symm, h3.trans h5.symm⟩
    · obtain ⟨w', hw', h'⟩ := hstill b' hb'
      refine ⟨min w' (1 / 2), lt_min hw' (by norm_num), fun t s h => ?_⟩
      have hfar : b'.1 = b.1 → 1 / 2 ≤ |s - level b.2| := by
        intro h2
        have h3 : b'.2 ≠ b.2 := fun h3 => hbF (Prod.ext h2 h3 ▸ hb')
        have h4 : |level b'.2 - level b.2| = 1 := by
          cases h5 : b'.2 <;> cases h6 : b.2 <;> simp [h5, h6, level] at h3 ⊢
        have h5 := abs_sub_le (level b'.2) s (level b.2)
        rw [abs_sub_comm (level b'.2) s] at h5
        linarith [h.trans_le (min_le_right _ _)]
      obtain ⟨h2, h3⟩ := h' (σ t) s (h.trans_le (min_le_left _ _))
      obtain ⟨h4, h5⟩ := h' (σ 0) s (h.trans_le (min_le_left _ _))
      exact ⟨(hold b'.1 s hfar _).1.trans (h2.trans (h4.symm.trans (hold b'.1 s hfar _).1.symm)),
        (hold b'.1 s hfar _).2.trans (h3.trans (h5.symm.trans (hold b'.1 s hfar _).2.symm))⟩

/-- **Free ends stand still.** Let the diagram `E'` over a surface be reached from the diagram `E`
by a smooth deformation through ribbon diagrams. Up to isotopies of `E` and `E'` the deformation
can be chosen, with the real line as its time, so that all ribbons stand still near their free
ends. -/
theorem exists_still_free_ends [T2Space M] {E E' : SurfaceDiagram U A B}
    (h : E.IsDeformationStep E') :
    ∃ (F F' : SurfaceDiagram U A B) (γ : Fin E.graph.ribbons → ℝ × ℝ → M × ℝ)
      (ν : Fin E.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ)
      (κ : Fin E.graph.coupons → ℝ × ℝ × ℝ → M × ℝ) (w : ℝ),
      E.SpaceIsotopic F ∧ E'.SpaceIsotopic F' ∧ IsSmoothFamily univ γ ν κ ∧
      (∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt E.colouring γ ν κ t) ∧
      F.data = dataAt E.colouring γ ν κ 0 ∧ F'.data = dataAt E.colouring γ ν κ 1 ∧ 0 < w ∧
      ∀ r e, E.graph.IsFree (r, e) → ∀ t s, |s - level e| < w →
        γ r (t, s) = γ r (0, s) ∧ ν r (t, s) = ν r (0, s) := by
  classical
  obtain ⟨γ, ν, κ, hs, hS, h0, h1⟩ := h.exists_family
  obtain ⟨γ', ν', κ', hs', hS', h2, h3, h4⟩ := exists_still_of_finset hs hS
    (Finset.univ.filter fun b => E.graph.IsFree b) (by simp)
  have e0 : ofData _ (hS 0) = E := (data_injective h0).symm
  have e1 : ofData _ (hS 1) = E' := (data_injective h1).symm
  have hev : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ b : Fin E.graph.ribbons × Bool, E.graph.IsFree b →
      ∀ t s, |s - level b.2| < w → γ' b.1 (t, s) = γ' b.1 (0, s) ∧
        ν' b.1 (t, s) = ν' b.1 (0, s) := by
    refine Filter.eventually_all.2 fun b => ?_
    by_cases hb : E.graph.IsFree b
    · obtain ⟨w, hw, h5⟩ := h4 b (by simpa using hb)
      filter_upwards [Ioo_mem_nhdsGT hw] with w' hw' _ t s hs'
      exact h5 t s (hs'.trans hw'.2)
    · exact Filter.Eventually.of_forall fun _ hb' => absurd hb' hb
  obtain ⟨w, hw, hw0⟩ := (hev.and self_mem_nhdsWithin).exists
  rw [e0] at h2
  rw [e1] at h3
  exact ⟨ofData _ (hS' 0), ofData _ (hS' 1), γ', ν', κ', w, h2, h3, hs', hS', rfl, rfl, hw0,
    fun r e hb => hw (r, e) hb⟩

end FurtherNotions.SurfaceDeformation

end
