/-
Products of a disc with holes and an interval with rounded edges are handlebodies.
-/
import Canon.Lemmas.Bordism.CompactSurfaceDiffeomorph
import Canon.Lemmas.Checks.Handlebody
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.RegularEnd
import Canon.Lemmas.Manifold.RegularLevelTopology
import Canon.Lemmas.Manifold.SuperlevelPush
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.EulerType

/-!
# Rounded handlebodies

The product of the surface `ρ ≥ 0` and an interval, with its edges rounded, is the set
`{(x, t) | t² ≤ ρ x}`.  It is homeomorphic to the product, and a handlebody if the surface is a disc
with holes.

## Main results

* `Surface.isOfType_of_isOfType_interior`: the type of a compact surface, from its interior.
* `FurtherTheorems.GraphLikeBasis.nonempty_homeomorph_rounded`: rounding the edges.
* `FurtherTheorems.GraphLikeBasis.nonempty_homeomorph_discWithHoles`: the surface.
* `FurtherTheorems.GraphLikeBasis.nonempty_homeomorph_roundedHandlebody`: the handlebody.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology

noncomputable section

/-- A compact oriented surface whose interior has genus `g` and `n` punctures has genus `g` and `n`
boundary circles. -/
theorem Surface.isOfType_of_isOfType_interior {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 2) M) {g n : ℕ}
    (h : Surface.IsOfType ((𝓡∂ 2).interior M) g 0 n) : Surface.IsOfType M g n 0 := by
  obtain ⟨L, W, e, -⟩ := BordismB.exists_bordism_diffeomorph_of_compact o
  have hW : Surface.IsOfType ((𝓡∂ 2).interior W.carrier) g 0 n :=
    h.of_homeomorph (e.toHomeomorph.subtype fun w =>
      (e.isLocalDiffeomorph w).isInteriorPoint_iff (by simp)).symm
  obtain ⟨_, hg, hn⟩ := BordismB.connectedSpace_and_genus_eq_and_card_eq_of_homeomorph_interior W hW
    (Homeomorph.refl _)
  obtain ⟨w⟩ : Nonempty W.carrier := inferInstance
  have h1 := BordismB.isOfType_carrier_of_connectedSpace W (ConnectedComponents.mk w)
  rw [hg, hn] at h1
  exact h1.of_homeomorph e.toHomeomorph

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {ρ : F → ℝ}

/-- **Rounding the edges of a product with an interval.** -/
theorem nonempty_homeomorph_rounded (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hc : ∀ c, IsCompact {x | c ≤ ρ x})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) :
    Nonempty ({q : F × ℝ | q.2 ^ 2 ≤ ρ q.1} ≃ₜ {x | 0 ≤ ρ x} × unitInterval) := by
  obtain ⟨c, hc0, hreg⟩ := Manifold.exists_pos_forall_le_mfderiv_ne_zero hρ (hc 0) h0
  obtain ⟨Θ, hΘ, hΘ0, hΘt, hΘρ⟩ := Manifold.exists_flow_of_regular_end hρ hc (half_lt_self hc0) hreg
  set b := c / 2 with hb
  have hb0 : 0 < b := half_pos hc0
  obtain ⟨a, ha0, hab⟩ : ∃ a, 0 < a ∧ a < b := exists_between hb0
  -- the level `u` is pushed down to the level zero
  let d : ℝ → ℝ → ℝ := fun u s => -(u * max (b - s) 0 / (b - u))
  let e : ℝ → ℝ → ℝ := fun u s => u * max (b - s) 0 / b
  have hd : ∀ u, 0 ≤ u → u ≤ a → ∀ s, (b ≤ s ∧ d u s = 0 ∧ e u s = 0) ∨
      s ≤ b ∧ s + d u s = b * (s - u) / (b - u) ∧ s + e u s = u + (b - u) * s / b :=
    fun u h1 h2 s => by
    have h3 : b - u ≠ 0 := by linarith
    rcases le_total b s with h | h
    · exact Or.inl ⟨h, by simp [d, max_eq_right (sub_nonpos.2 h)], by
        simp [e, max_eq_right (sub_nonpos.2 h)]⟩
    · refine Or.inr ⟨h, ?_, ?_⟩
      · simp only [d, max_eq_left (sub_nonneg.2 h)]
        field_simp
        ring
      · simp only [e, max_eq_left (sub_nonneg.2 h)]
        field_simp
        ring
  have hsum : ∀ u, 0 ≤ u → u ≤ a → ∀ s, e u (s + d u s) + d u s = 0 ∧ d u (s + e u s) + e u s = 0 :=
    fun u h1 h2 s => by
    have h3 : 0 < b - u := by linarith
    rcases hd u h1 h2 s with ⟨-, h4, h5⟩ | ⟨h4, h5, h6⟩
    · simp only [h4, h5, add_zero, and_self]
    · constructor
      · have h7 : s + d u s ≤ b := by
          rw [h5, div_le_iff₀ h3]
          nlinarith
        rcases hd u h1 h2 (s + d u s) with ⟨h8, -, h9⟩ | ⟨-, -, h9⟩
        · have h10 : s + d u s = b := le_antisymm h7 h8
          have h11 : b * (s - u) = b * (b - u) := by
            rw [h5, div_eq_iff h3.ne'] at h10
            exact h10
          have h12 : s = b := by linarith [mul_left_cancel₀ hb0.ne' h11]
          rw [h9]
          linarith
        · have h10 : u + (b - u) * (s + d u s) / b = s := by
            rw [h5]
            field_simp
            ring
          linarith
      · have h7 : s + e u s ≤ b := by
          rw [h6, ← le_sub_iff_add_le', div_le_iff₀ hb0]
          exact mul_le_mul_of_nonneg_left h4 h3.le
        rcases hd u h1 h2 (s + e u s) with ⟨h8, h9, -⟩ | ⟨-, h9, -⟩
        · have h10 : (b - u) * s = (b - u) * b := by
            have h11 : u + (b - u) * s / b = b := h6.symm.trans (le_antisymm h7 h8)
            rw [← eq_sub_iff_add_eq', div_eq_iff hb0.ne'] at h11
            exact h11
          have h12 : s = b := mul_left_cancel₀ h3.ne' h10
          rw [h9]
          linarith
        · have h10 : b * (s + e u s - u) / (b - u) = s := by
            rw [h6]
            field_simp
            ring
          linarith
  have hρd : ∀ u, 0 ≤ u → u ≤ a → ∀ x, ρ (Θ (d u (ρ x)) x) = ρ x + d u (ρ x) ∧
      ρ (Θ (e u (ρ x)) x) = ρ x + e u (ρ x) := fun u h1 h2 x => by
    have h3 : 0 < b - u := by linarith
    rcases hd u h1 h2 (ρ x) with ⟨-, h4, h5⟩ | ⟨h4, h5, h6⟩
    · rw [h4, h5, hΘ0, add_zero]
      exact ⟨rfl, rfl⟩
    · refine ⟨hΘρ x _ h4 ?_, hΘρ x _ h4 ?_⟩
      · rw [h5, div_le_iff₀ h3]
        nlinarith
      · rw [h6, ← le_sub_iff_add_le', div_le_iff₀ hb0]
        exact mul_le_mul_of_nonneg_left h4 h3.le
  -- the intervals over the inside are shrunk
  let w : F → ℝ := fun x => √(a / max (ρ x) a)
  have hm : ∀ x, 0 < max (ρ x) a := fun x => ha0.trans_le (le_max_right _ _)
  have hw : ∀ x, 0 < w x := fun x => Real.sqrt_pos.2 (div_pos ha0 (hm x))
  have hw2 : ∀ x t, (t * w x) ^ 2 = t ^ 2 * (a / max (ρ x) a) := fun x t => by
    rw [mul_pow, Real.sq_sqrt (div_pos ha0 (hm x)).le]
  have hin : ∀ x t, t ^ 2 ≤ ρ x → (t * w x) ^ 2 ≤ a ∧ (t * w x) ^ 2 ≤ ρ x := fun x t h => by
    have h1 : 0 ≤ ρ x := (sq_nonneg t).trans h
    rw [hw2, ← mul_div_assoc]
    constructor <;> rw [div_le_iff₀ (hm x)]
    · nlinarith [le_max_left (ρ x) a]
    · nlinarith [le_max_right (ρ x) a]
  have hout : ∀ x t, t ^ 2 ≤ a → t ^ 2 ≤ ρ x → (t / w x) ^ 2 ≤ ρ x := fun x t h h' => by
    rw [div_pow, Real.sq_sqrt (div_pos ha0 (hm x)).le, div_div_eq_mul_div, div_le_iff₀ ha0]
    rcases max_cases (ρ x) a with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    · nlinarith [(sq_nonneg t).trans h']
    · exact mul_le_mul_of_nonneg_right h' ha0.le
  have hI : ∀ t : ℝ, t ∈ Icc (-√a) √a ↔ t ^ 2 ≤ a := fun t => by
    rw [mem_Icc, ← abs_le, Real.le_sqrt (abs_nonneg t), sq_abs]
    exact ha0.le
  have hD : ∀ x u, 0 ≤ u → u ≤ a → u ≤ ρ x → 0 ≤ ρ (Θ (d u (ρ x)) x) := fun x u h1 h2 h3 => by
    rw [(hρd u h1 h2 x).1]
    rcases hd u h1 h2 (ρ x) with ⟨-, h4, -⟩ | ⟨-, h4, -⟩
    · rw [h4, add_zero]
      exact h1.trans h3
    · rw [h4]
      exact div_nonneg (mul_nonneg hb0.le (sub_nonneg.2 h3)) (by linarith)
  have hE : ∀ x u, 0 ≤ u → u ≤ a → 0 ≤ ρ x → u ≤ ρ (Θ (e u (ρ x)) x) := fun x u h1 h2 h3 => by
    rw [(hρd u h1 h2 x).2]
    rcases hd u h1 h2 (ρ x) with ⟨h4, -, h5⟩ | ⟨-, -, h4⟩
    · rw [h5, add_zero]
      linarith
    · rw [h4, le_add_iff_nonneg_right]
      exact div_nonneg (mul_nonneg (by linarith) h3) hb0.le
  have hwc : Continuous w := (continuous_const.div (hρ.continuous.max continuous_const)
    fun x => (hm x).ne').sqrt
  let H : {q : F × ℝ | q.2 ^ 2 ≤ ρ q.1} ≃ₜ {x | 0 ≤ ρ x} × Icc (-√a) √a :=
    { toFun := fun q => (⟨Θ (d ((q.1.2 * w q.1.1) ^ 2) (ρ q.1.1)) q.1.1,
        hD _ _ (sq_nonneg _) (hin _ _ q.2).1 (hin _ _ q.2).2⟩,
          ⟨q.1.2 * w q.1.1, (hI _).2 (hin _ _ q.2).1⟩)
      invFun := fun p => ⟨(Θ (e (p.2.1 ^ 2) (ρ p.1.1)) p.1.1,
        p.2.1 / w (Θ (e (p.2.1 ^ 2) (ρ p.1.1)) p.1.1)), hout _ _ ((hI _).1 p.2.2)
          (hE _ _ (sq_nonneg _) ((hI _).1 p.2.2) p.1.2)⟩
      left_inv := fun q => by
        have h1 := (hin _ _ q.2).1
        have h2 : Θ (e ((q.1.2 * w q.1.1) ^ 2) (ρ (Θ (d ((q.1.2 * w q.1.1) ^ 2) (ρ q.1.1)) q.1.1)))
            (Θ (d ((q.1.2 * w q.1.1) ^ 2) (ρ q.1.1)) q.1.1) = q.1.1 := by
          rw [← hΘt, (hρd _ (sq_nonneg _) h1 _).1, (hsum _ (sq_nonneg _) h1 _).1, hΘ0]
        exact Subtype.ext (Prod.ext h2 (by
          show q.1.2 * w q.1.1 / w (Θ _ _) = q.1.2
          rw [h2, mul_div_cancel_right₀ _ (hw _).ne']))
      right_inv := fun p => by
        have h1 := (hI _).1 p.2.2
        have h3 : p.2.1 / w (Θ (e (p.2.1 ^ 2) (ρ p.1.1)) p.1.1) *
            w (Θ (e (p.2.1 ^ 2) (ρ p.1.1)) p.1.1) = p.2.1 := div_mul_cancel₀ _ (hw _).ne'
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext h3)
        show Θ (d ((p.2.1 / w (Θ (e (p.2.1 ^ 2) (ρ p.1.1)) p.1.1) *
            w (Θ (e (p.2.1 ^ 2) (ρ p.1.1)) p.1.1)) ^ 2) (ρ (Θ (e (p.2.1 ^ 2) (ρ p.1.1)) p.1.1)))
              (Θ (e (p.2.1 ^ 2) (ρ p.1.1)) p.1.1) = p.1.1
        rw [h3, ← hΘt, (hρd _ (sq_nonneg _) h1 _).2, (hsum _ (sq_nonneg _) h1 _).2, hΘ0]
      continuous_toFun := by
        have h1 : Continuous fun q : {q : F × ℝ | q.2 ^ 2 ≤ ρ q.1} => q.1.1 :=
          continuous_fst.comp continuous_subtype_val
        have h2 : Continuous fun q : {q : F × ℝ | q.2 ^ 2 ≤ ρ q.1} => q.1.2 * w q.1.1 :=
          (continuous_snd.comp continuous_subtype_val).mul (hwc.comp h1)
        have h3 : Continuous fun q : {q : F × ℝ | q.2 ^ 2 ≤ ρ q.1} =>
            d ((q.1.2 * w q.1.1) ^ 2) (ρ q.1.1) :=
          (((h2.pow 2).mul ((continuous_const.sub (hρ.continuous.comp h1)).max
            continuous_const)).div (continuous_const.sub (h2.pow 2)) fun q =>
              (sub_pos.2 ((hin _ _ q.2).1.trans_lt hab)).ne').neg
        exact ((hΘ.continuous.comp (h3.prodMk h1)).subtype_mk _).prodMk (h2.subtype_mk _)
      continuous_invFun := by
        have h1 : Continuous fun p : {x | 0 ≤ ρ x} × Icc (-√a) √a => p.1.1 :=
          continuous_subtype_val.comp continuous_fst
        have h2 : Continuous fun p : {x | 0 ≤ ρ x} × Icc (-√a) √a => p.2.1 :=
          continuous_subtype_val.comp continuous_snd
        have h3 : Continuous fun p : {x | 0 ≤ ρ x} × Icc (-√a) √a =>
            Θ (e (p.2.1 ^ 2) (ρ p.1.1)) p.1.1 :=
          hΘ.continuous.comp ((((h2.pow 2).mul ((continuous_const.sub (hρ.continuous.comp h1)).max
            continuous_const)).div_const b).prodMk h1)
        exact (h3.prodMk (h2.div (hwc.comp h3) fun _ => (hw _).ne')).subtype_mk _ }
  have hlt : -√a < √a := neg_lt_self (Real.sqrt_pos.2 ha0)
  exact ⟨H.trans ((Homeomorph.refl _).prodCongr (iccHomeoI _ _ hlt))⟩

/-- If the surface is an open disc with `g` holes, its part `ρ ≥ 0` is a disc with `g` holes. -/
theorem nonempty_homeomorph_discWithHoles (o : Manifold.Orientation (𝓡 2) F) {g : ℕ}
    (hF : Surface.IsOfType F 0 0 (g + 1)) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hc : ∀ c, IsCompact {x | c ≤ ρ x})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) :
    Nonempty ({x | 0 ≤ ρ x} ≃ₜ Manifold3.discWithHoles g) := by
  set M : Set F := {x | 0 ≤ ρ x}
  have hs : ∀ x, ρ x = 0 → Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x) := fun x hx =>
    Manifold.surjective_mfderiv_of_ne_zero (h0 x hx.le)
  obtain ⟨_, _, hv, hvb, hb, -⟩ :=
    Manifold.exists_manifold_superlevel (K := M) hρ (fun _ => Iff.rfl) hs
  have : CompactSpace M := isCompact_iff_compactSpace.1 (hc 0)
  obtain ⟨Θ, hΘ, -, hΘb, hΘi, hΘr⟩ := Manifold.exists_push_onto_pos hρ hc h0
  refine Surface.nonempty_homeomorph_of_isOfType (Surface.isOfType_of_isOfType_interior
    (o.comap (Subtype.val : M → F) (hv.of_le (by simp)) hvb) (hF.of_homeomorph ?_))
      (Checks.Handlebody.isOfType_discWithHoles g)
  have hΘ1 : ContMDiff (𝓡 2) (𝓡 2) ∞ (Θ 1) := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  have hint : ∀ x : M, x ∈ (𝓡∂ 2).interior M ↔ 0 < ρ x := fun x => by
    rw [← ModelWithCorners.compl_boundary, hb]
    exact ⟨fun h => lt_of_le_of_ne x.2 (Ne.symm h), fun h => h.ne'⟩
  have hemb : IsOpenEmbedding (Θ 1) := .of_continuous_injective_isOpenMap hΘ1.continuous (hΘi 1)
    (IsLocalDiffeomorph.isOpenMap fun x => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
      (by simp) BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hΘ1 y)
      (hΘb 1 x))
  refine (hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hΘr)).trans
    { toFun := fun x => ⟨⟨x.1, (le_of_lt x.2 : 0 ≤ ρ x.1)⟩, (hint _).2 x.2⟩
      invFun := fun x => ⟨x, (hint _).1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- A compact space embedded as a rounded product over a disc with `g` holes is a handlebody of
genus `g`. -/
theorem nonempty_homeomorph_roundedHandlebody (o : Manifold.Orientation (𝓡 2) F) {g : ℕ}
    (hF : Surface.IsOfType F 0 0 (g + 1)) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hc : ∀ c, IsCompact {x | c ≤ ρ x})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {κ : X → F × ℝ} (hκ : Continuous κ) (hi : Injective κ)
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1}) : Nonempty (X ≃ₜ Manifold3.handlebody g) := by
  obtain ⟨e⟩ := nonempty_homeomorph_rounded hρ hc h0
  obtain ⟨f⟩ := nonempty_homeomorph_discWithHoles o hF hρ hc h0
  have e₁ : X ≃ₜ range κ := (hκ.isClosedEmbedding hi).isEmbedding.toHomeomorph
  exact ⟨(e₁.trans (Homeomorph.setCongr hr)).trans (e.trans
    ((f.prodCongr (Homeomorph.refl _)).trans (Manifold3.handlebodyProd g).symm))⟩

end FurtherTheorems.GraphLikeBasis
