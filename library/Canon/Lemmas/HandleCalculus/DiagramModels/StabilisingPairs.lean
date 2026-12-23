/-
The stabilising diagram of a pair of colours as a Heegaard diagram.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.StabilisingSurface

/-!
# The pairs of colours of the stabilising diagram

For two successive colours the hole of the block with both chords becomes the hole of a solid
torus, and the other two blocks its tunnels, one of them after exchanging the boundary circle of
the hole with a chord.  So the curves of the two colours form a Heegaard diagram of genus three of
the boundary of the model with one handle.

## Main results

* `HandleCalculus.DiagramModels.exists_isHeegaardDiagram_blocks`: the Heegaard diagram of two
  systems of such curves in three blocks.
* `HandleCalculus.DiagramModels.exists_isHeegaardDiagram_stabilising`.
-/

open Set Metric Function Topology Surface.StandardModel
open Manifold3 (smoothHandlebody)
open Surface (holeRadius holeRadius_pos holeLoop standard)

noncomputable section

namespace HandleCalculus.DiagramModels

variable {g : ℕ}

/-- A hole circle and a chord double at a hole are exchanged by a homeomorphism fixing the points
over places more than two radii away from the centre. -/
theorem exists_homeomorph_local_swap (k : Fin g) {d : ℝ} (hd : |d| < holeRadius g) :
    ∃ σ : carrier g ≃ₜ carrier g, σ '' holeCircle g k = riseCircle g k d ∧
      σ '' riseCircle g k d = holeCircle g k ∧
      ∀ x : carrier g, 2 * holeRadius g < |x.1 0 - Surface.holeCentre g k| → σ x = x := by
  have hr := holeRadius_pos k
  have hr1 : holeRadius g ≤ 1 := by
    linarith [abs_centre_le k, abs_nonneg (Surface.holeCentre g k)]
  obtain ⟨σ, h1, h2, h3⟩ := exists_homeomorph_hole_swap k hd (pow_pos hr 2)
  refine ⟨σ, h1, h2, fun x hx => h3 x ?_ (.inr ?_)⟩
  · show _ ≤ (x.1 0 - Surface.holeCentre g k) ^ 2 + x.1 1 ^ 2 - holeRadius g ^ 2
    nlinarith [sq_abs (x.1 0 - Surface.holeCentre g k), sq_nonneg (x.1 1),
      mul_self_le_mul_self (by linarith) hx.le]
  · have h := abs_sub (x.1 0 - (Surface.holeCentre g k + d)) (-d)
    rw [abs_neg, show x.1 0 - (Surface.holeCentre g k + d) - -d = x.1 0 - Surface.holeCentre g k
      by ring] at h
    nlinarith

/-- A set over the diameter of one hole is kept by a homeomorphism fixing what is away from
another. -/
theorem image_eq_of_fixed_far {i k : Fin g} (hne : i ≠ k) {σ : carrier g ≃ₜ carrier g}
    (hσ : ∀ x : carrier g, 2 * holeRadius g < |x.1 0 - Surface.holeCentre g k| → σ x = x)
    {S : Set (carrier g)} (hS : ∀ x ∈ S, |x.1 0 - Surface.holeCentre g i| ≤ holeRadius g) :
    σ '' S = S := by
  have h : ∀ x ∈ S, σ x = x := fun x hx => hσ x (two_radius_lt_abs_sub hne (hS x hx))
  rw [EqOn.image_eq h, image_id']

/-- The boundary circle of a hole lies over its diameter. -/
theorem abs_sub_le_of_mem_holeCircle {i : Fin g} {x : carrier g} (hx : x ∈ holeCircle g i) :
    |x.1 0 - Surface.holeCentre g i| ≤ holeRadius g := by
  refine abs_le_of_sq_le_sq ?_ (holeRadius_pos i).le
  have h : (x.1 0 - Surface.holeCentre g i) ^ 2 + x.1 1 ^ 2 - holeRadius g ^ 2 = 0 := hx
  linarith [sq_nonneg (x.1 1)]

/-- The double of a chord lies over the diameter of its hole. -/
theorem abs_sub_le_of_mem_riseCircle {i : Fin g} {d : ℝ} (hd : |d| < holeRadius g) {x : carrier g}
    (hx : x ∈ riseCircle g i d) : |x.1 0 - Surface.holeCentre g i| ≤ holeRadius g := by
  rw [hx.1, add_sub_cancel_left]
  exact hd.le

/-- A system that a homeomorphism carries to doubles of chords, one for each hole, leaves the
surface connected. -/
theorem isConnected_compl_of_image_eq_riseCircle {δ : Fin g → ℝ} (hδ : ∀ i, |δ i| < holeRadius g)
    (ρ : carrier g ≃ₜ carrier g) {C : Fin g → Set (carrier g)}
    (hC : ∀ i, ρ '' C i = riseCircle g i (δ i)) : IsConnected (⋃ i, C i)ᶜ := by
  have h : IsPathConnected (⋃ i, riseCircle g i (δ i))ᶜ := by
    rw [IsInducing.subtypeVal.isPathConnected_iff, compl_eq_univ_sdiff,
      image_sdiff Subtype.val_injective, image_univ, Subtype.range_coe, image_iUnion]
    simp only [image_riseCircle (hδ _)]
    exact isPathConnected_sdiff_holeChords hδ
  have h' := h.isConnected.image ρ.symm ρ.symm.continuous.continuousOn
  rwa [ρ.symm.image_compl, image_iUnion, iUnion_congr fun i => ?_] at h'
  rw [← hC i, ← image_comp, ρ.symm_comp_self, image_id]

/-- The closed curve `S` bounds a disc in the handlebody of genus three over the diameter of the
hole `k`, and a homeomorphism that fixes what is away from this hole makes it the double of a
vertical chord there. -/
structure IsChordDouble (k : Fin 3) (S : Set (carrier 3)) : Prop where
  exists_lens : ∃ L : closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3), Continuous L ∧ Injective L ∧
    (∀ z, L z ∈ smoothHandlebody 3) ∧
    (∀ z, |L z 0 - Surface.holeCentre 3 k| ≤ holeRadius 3) ∧
    (∀ z, L z ∈ carrier 3 ↔ ‖(z : ℂ)‖ = 1) ∧ L '' {z | ‖(z : ℂ)‖ = 1} = (↑) '' S
  exists_homeomorph : ∃ (τ : carrier 3 ≃ₜ carrier 3) (d : ℝ), |d| < holeRadius 3 ∧
    τ '' S = riseCircle 3 k d ∧
    ∀ x : carrier 3, 2 * holeRadius 3 < |x.1 0 - Surface.holeCentre 3 k| → τ x = x

/-- The double of a vertical chord. -/
theorem isChordDouble_riseCircle (k : Fin 3) {d : ℝ} (hd : |d| < holeRadius 3) :
    IsChordDouble k (riseCircle 3 k d) where
  exists_lens := by
    obtain ⟨L, hLc, hLi, hLmem, hL0, hLfr, hLimg⟩ := exists_chordLens (k := k) hd
    exact ⟨L, hLc, hLi, hLmem, fun z => by rw [hL0, add_sub_cancel_left]; exact hd.le, hLfr, hLimg⟩
  exists_homeomorph := ⟨Homeomorph.refl _, d, hd, image_id _, fun _ _ => rfl⟩

/-- It lies over the diameter of its hole. -/
theorem IsChordDouble.abs_sub_le {k : Fin 3} {S : Set (carrier 3)} (h : IsChordDouble k S)
    {x : carrier 3} (hx : x ∈ S) : |x.1 0 - Surface.holeCentre 3 k| ≤ holeRadius 3 := by
  obtain ⟨L, -, -, -, hL0, -, hLimg⟩ := h.exists_lens
  obtain ⟨z, -, hz⟩ := hLimg.ge (mem_image_of_mem _ hx)
  exact hz ▸ hL0 z

/-- **The Heegaard diagram of two systems in three blocks.** The first system has the boundary
circle of the hole `c` and doubles of chords at the other two holes.  The second has the double of
a chord at the holes `c` and `c + 2` and the boundary circle of the hole `c + 1`.  They form a
Heegaard diagram of the boundary of the model with one handle. -/
theorem exists_isHeegaardDiagram_blocks (c : Fin 3) {γ δ : Fin 3 → Circle → carrier 3}
    (hγe : ∀ i, IsEmbedding (γ i)) (hδe : ∀ i, IsEmbedding (δ i))
    (hγc : range (γ c) = holeCircle 3 c) (hγ : ∀ i, i ≠ c → IsChordDouble i (range (γ i)))
    {d : ℝ} (hd : |d| < holeRadius 3) (hδc : range (δ c) = riseCircle 3 c d)
    (hδ₁ : range (δ (c + 1)) = holeCircle 3 (c + 1))
    (hδ₂ : IsChordDouble (c + 2) (range (δ (c + 2)))) :
    ∃ (j : carrier 3 → frontier (Trisection.model 1))
      (H₁ H₂ : Set (frontier (Trisection.model 1))),
      IsEmbedding j ∧ range j = H₁ ∩ H₂ ∧
        Manifold3.IsHeegaardDiagram 3 H₁ H₂ (fun i => j ∘ γ i) (fun i => j ∘ δ i) := by
  have e1 : c + 1 ≠ c := by omega
  have e2 : c + 2 ≠ c := by omega
  have e12 : c + 1 ≠ c + 2 := by omega
  have hcases : ∀ i, i = c ∨ i = c + 1 ∨ i = c + 2 := fun i => by omega
  obtain ⟨Ψ, p, n, hp, hn, hpn, hΨc, hΨ, hΨfr, hΨfar, hΨp, hΨn⟩ := exists_tunnelChart (c + 2)
  obtain ⟨J, H₂, hJ, hsplit, hJfr, hmirror, hequator⟩ := exists_tunnelSplitting
  obtain ⟨σ, hσ1, hσ2, hσfix⟩ := exists_homeomorph_local_swap c hd
  obtain ⟨ρ, hρ1, -, hρfix⟩ := exists_homeomorph_local_swap (c + 1) hd
  have hin : ∀ x : carrier 3, x.1 ∈ smoothHandlebody 3 := fun x => (x.2 : _ = _).le
  -- the surface in the boundary of the model
  let T : carrier 3 → tunnelBody := fun x => ⟨Ψ x, hΨ.mapsTo (hin x)⟩
  have hTc : Continuous T :=
    (hΨc.comp_continuous continuous_subtype_val hin).subtype_mk _
  have hTi : Injective T := fun x y h =>
    Subtype.ext (hΨ.injOn (hin x) (hin y) (congrArg Subtype.val h))
  have hTfr : ∀ x, (T x : ℂ × ℝ) ∈ frontier tunnelBody := fun x => (hΨfr _ (hin x)).2 x.2
  have hTsurj : ∀ y : tunnelBody, (y : ℂ × ℝ) ∈ frontier tunnelBody → ∃ x, T x = y :=
    fun y hy => by
      obtain ⟨q, hq, hqy⟩ := hΨ.surjOn y.2
      exact ⟨⟨q, (hΨfr q hq).1 (hqy ▸ hy)⟩, Subtype.ext hqy⟩
  have : CompactSpace (carrier 3) := isCompact_iff_compactSpace.1 (isCompact_carrier 3)
  set j : carrier 3 → frontier (Trisection.model 1) := J ∘ T ∘ σ with hjdef
  have hj : IsEmbedding j :=
    hJ.comp ((hTc.isClosedEmbedding hTi).isEmbedding.comp σ.isEmbedding)
  have hrange : range j = range J ∩ H₂ := by
    refine Subset.antisymm ?_ fun y ⟨⟨z, hz⟩, hy⟩ => ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨mem_range_self _, (hJfr _).2 (hTfr _)⟩
    · subst hz
      obtain ⟨x, rfl⟩ := hTsurj z ((hJfr _).1 hy)
      exact ⟨σ.symm x, by simp [hjdef]⟩
  have hjimg : ∀ S : Set (carrier 3), j '' S = J '' (T '' (σ '' S)) := fun S => by
    simp only [hjdef, image_comp]
  -- the discs over chords
  have hlens : ∀ {k : Fin 3} {S : Set (carrier 3)}, IsChordDouble k S →
      BoundsDiscIn (range J) H₂ (J '' (T '' S)) ∧
      (k = c + 2 → BoundsDiscIn H₂ (range J) (J '' (T '' S))) := fun {k S} hS => by
    obtain ⟨L, hLc, hLi, hLmem, hL0, hLfr, hLimg⟩ := hS.exists_lens
    let G : closedBall (0 : ℂ) 1 → tunnelBody := fun z => ⟨Ψ (L z), hΨ.mapsTo (hLmem z)⟩
    have hGc : Continuous G := (hΨc.comp_continuous hLc hLmem).subtype_mk _
    have hGi : Injective G := fun z w h =>
      hLi (hΨ.injOn (hLmem z) (hLmem w) (congrArg Subtype.val h))
    have hGfr : ∀ z : closedBall (0 : ℂ) 1,
        (G z : ℂ × ℝ) ∈ frontier tunnelBody ↔ ‖(z : ℂ)‖ = 1 :=
      fun z => (hΨfr _ (hLmem z)).trans (hLfr z)
    have hGimg : G '' {z | ‖(z : ℂ)‖ = 1} = T '' S := by
      refine Subtype.val_injective.image_injective ?_
      rw [image_image, image_image]
      show (fun z => Ψ (L z)) '' _ = (fun x : carrier 3 => Ψ x) '' _
      rw [← image_image Ψ L, hLimg, image_image]
    refine ⟨⟨J ∘ G, hJ.comp (hGc.isClosedEmbedding hGi).isEmbedding, range_comp_subset_range _ _,
      fun z => (hJfr _).trans (hGfr z), (image_comp J G _).trans (congrArg (J '' ·) hGimg)⟩,
      fun hk => ?_⟩
    obtain ⟨F, hF, hFH, hFJ, hFG⟩ := hmirror G hGc hGi hGfr fun z =>
      hΨfar _ (hLmem z) fun i hi =>
        (two_radius_lt_abs_sub (hk.trans_ne hi.symm) (hL0 z)).le
    refine ⟨F, hF, hFH, hFJ, ?_⟩
    rw [EqOn.image_eq (fun z hz => hFG z hz : EqOn F (fun z => J (G z)) {z | ‖(z : ℂ)‖ = 1}),
      ← image_image J G, hGimg]
  -- the discs of the tunnels
  have hhole : ∀ k, k ≠ c + 2 → BoundsDiscIn H₂ (range J) (J '' (T '' holeCircle 3 k)) := by
    intro k hk
    obtain ⟨s, hs, hΨk⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∀ x : carrier 3, Ψ x ∈ tunnelHole s ×ˢ {0} ↔ x ∈ holeCircle 3 k := by
      rcases (by omega : k = p ∨ k = n) with rfl | rfl
      exacts [⟨1, .inl rfl, hΨp⟩, ⟨-1, .inr rfl, hΨn⟩]
    have he : tunnelEquator s = T '' holeCircle 3 k := by
      refine Subset.antisymm (fun y ⟨hy, hy'⟩ => ?_) ?_
      · obtain ⟨x, rfl⟩ := hTsurj y hy'
        exact ⟨x, (hΨk x).1 hy, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨(hΨk x).2 hx, hTfr x⟩
    exact he ▸ hequator s hs
  -- the position of the curves
  have hγx : ∀ i, ∀ x ∈ range (γ i), |x.1 0 - Surface.holeCentre 3 i| ≤ holeRadius 3 := fun i => by
    rcases eq_or_ne i c with rfl | hi
    · exact fun x hx => abs_sub_le_of_mem_holeCircle (hγc ▸ hx)
    · exact fun x => (hγ i hi).abs_sub_le
  have hδx : ∀ i, ∀ x ∈ range (δ i), |x.1 0 - Surface.holeCentre 3 i| ≤ holeRadius 3 := fun i => by
    rcases hcases i with rfl | rfl | rfl
    · exact fun x hx => abs_sub_le_of_mem_riseCircle hd (hδc ▸ hx)
    · exact fun x hx => abs_sub_le_of_mem_holeCircle (hδ₁ ▸ hx)
    · exact fun x => hδ₂.abs_sub_le
  have hdisj : ∀ {C : Fin 3 → Circle → carrier 3},
      (∀ i, ∀ x ∈ range (C i), |x.1 0 - Surface.holeCentre 3 i| ≤ holeRadius 3) →
      Pairwise fun i i' => Disjoint (range (j ∘ C i)) (range (j ∘ C i')) :=
    fun {C} hC i i' hne => by
      refine disjoint_left.2 ?_
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      have h1 := two_radius_lt_abs_sub hne (hC i _ (mem_range_self u))
      rw [← hj.injective hv] at h1
      linarith [hC i' _ (mem_range_self v), holeRadius_pos c]
  -- the complements of the systems
  have hconn : ∀ {C : Fin 3 → Circle → carrier 3},
      (∀ i, ∃ (τ : carrier 3 ≃ₜ carrier 3) (ε : ℝ), |ε| < holeRadius 3 ∧
        τ '' range (C i) = riseCircle 3 i ε ∧
        ∀ x : carrier 3, 2 * holeRadius 3 < |x.1 0 - Surface.holeCentre 3 i| → τ x = x) →
      (∀ i, ∀ x ∈ range (C i), |x.1 0 - Surface.holeCentre 3 i| ≤ holeRadius 3) →
      IsConnected ((range J ∩ H₂) \ ⋃ i, range (j ∘ C i)) := fun {C} hτ hC => by
    choose τ ε hε hτ hfix using hτ
    have hfar : ∀ {i k : Fin 3} {S : Set (carrier 3)}, i ≠ k →
        (∀ x ∈ S, |x.1 0 - Surface.holeCentre 3 i| ≤ holeRadius 3) → τ k '' S = S :=
      fun hik hS => image_eq_of_fixed_far hik (hfix _) hS
    have hrise : ∀ i, ∀ x ∈ riseCircle 3 i (ε i), |x.1 0 - Surface.holeCentre 3 i| ≤ holeRadius 3 :=
      fun i x => abs_sub_le_of_mem_riseCircle (hε i)
    have h := isConnected_compl_of_image_eq_riseCircle hε ((τ 0).trans ((τ 1).trans (τ 2)))
      (C := fun i => range (C i)) fun i => by
        have e : ∀ S : Set (carrier 3), ((τ 0).trans ((τ 1).trans (τ 2))) '' S =
            τ 2 '' (τ 1 '' (τ 0 '' S)) := fun S => by
          rw [← image_comp, ← image_comp]
          rfl
        rw [e]
        fin_cases i
        · show τ 2 '' (τ 1 '' (τ 0 '' range (C 0))) = riseCircle 3 0 (ε 0)
          rw [hτ 0, hfar (by decide : (0 : Fin 3) ≠ 1) (hrise 0),
            hfar (by decide : (0 : Fin 3) ≠ 2) (hrise 0)]
        · show τ 2 '' (τ 1 '' (τ 0 '' range (C 1))) = riseCircle 3 1 (ε 1)
          rw [hfar (by decide : (1 : Fin 3) ≠ 0) (hC 1), hτ 1,
            hfar (by decide : (1 : Fin 3) ≠ 2) (hrise 1)]
        · show τ 2 '' (τ 1 '' (τ 0 '' range (C 2))) = riseCircle 3 2 (ε 2)
          rw [hfar (by decide : (2 : Fin 3) ≠ 0) (hC 2), hfar (by decide : (2 : Fin 3) ≠ 1) (hC 2),
            hτ 2]
    have he : range j \ ⋃ i, range (j ∘ C i) = j '' (⋃ i, range (C i))ᶜ := by
      rw [compl_eq_univ_sdiff, image_sdiff hj.injective, image_univ, image_iUnion]
      simp only [range_comp]
    rw [← hrange, he]
    exact h.image _ hj.continuous.continuousOn
  have hrj : ∀ C : Circle → carrier 3, range (j ∘ C) = J '' (T '' (σ '' range C)) := fun C => by
    rw [range_comp, hjimg]
  have hlow : ∀ i, BoundsDiscIn (range J) H₂ (J '' (T '' (σ '' range (γ i)))) := fun i => by
    rcases eq_or_ne i c with rfl | hi
    · rw [hγc, hσ1]
      exact (hlens (isChordDouble_riseCircle _ hd)).1
    · rw [image_eq_of_fixed_far hi hσfix (hγx i)]
      exact (hlens (hγ i hi)).1
  have hupp : ∀ i, BoundsDiscIn H₂ (range J) (J '' (T '' (σ '' range (δ i)))) := fun i => by
    rcases hcases i with rfl | rfl | rfl
    · rw [hδc, hσ2]
      exact hhole _ e2.symm
    · rw [image_eq_of_fixed_far e1 hσfix (hδx _), hδ₁]
      exact hhole _ e12
    · rw [image_eq_of_fixed_far e2 hσfix (hδx _)]
      exact (hlens hδ₂).2 rfl
  have hsub : ∀ C : Circle → carrier 3, range (j ∘ C) ⊆ range J ∩ H₂ := fun C =>
    hrange ▸ range_comp_subset_range _ _
  exact ⟨j, range J, H₂, hj, hrange,
    { isHeegaardSplitting := hsplit
      lower_isEmbedding := fun i => hj.comp (hγe i)
      upper_isEmbedding := fun i => hj.comp (hδe i)
      lower_subset := fun i => hsub _
      upper_subset := fun i => hsub _
      lower_disjoint := hdisj hγx
      upper_disjoint := hdisj hδx
      lower_bounds := fun i => (hlow i).exists_param (hj.comp (hγe i)) (hrj _)
      upper_bounds := fun i => (hupp i).exists_param (hj.comp (hδe i)) (hrj _)
      lower_connected := hconn (fun i => by
        rcases eq_or_ne i c with rfl | hi
        exacts [⟨σ, d, hd, hγc ▸ hσ1, hσfix⟩, (hγ i hi).exists_homeomorph]) hγx
      upper_connected := hconn (fun i => by
        rcases hcases i with rfl | rfl | rfl
        exacts [⟨Homeomorph.refl _, d, hd, hδc ▸ image_id _, fun _ _ => rfl⟩,
          ⟨ρ, d, hd, hδ₁ ▸ hρ1, hρfix⟩, hδ₂.exists_homeomorph]) hδx }⟩

/-- The curve of colour `c` in the block `c`. -/
theorem range_curve_self (c : Fin 3) :
    (range (stabilisingCurve c c) : Set (carrier 3)) = holeCircle 3 c := by
  rw [show stabilisingCurve c c = holeLoop 3 c by simp [stabilisingCurve]]
  exact range_holeLoop c

/-- The curve of colour `c + 1` in the block `c`. -/
theorem range_curve_succ (c : Fin 3) :
    (range (stabilisingCurve (c + 1) c) : Set (carrier 3)) =
      riseCircle 3 c (chordOffset (-1)) := by
  rw [show stabilisingCurve (c + 1) c = chordLoop c (-1) by
    simp [stabilisingCurve, show c + 1 ≠ c by omega]]
  exact range_chordLoop c (-1)

/-- The curves of the other two colours in a block are doubles of chords. -/
theorem isChordDouble_stabilisingCurve {c b : Fin 3} (h : b ≠ c) :
    IsChordDouble b (range (stabilisingCurve c b)) := by
  obtain ⟨t, ht⟩ : ∃ t, stabilisingCurve c b = chordLoop b t := by
    rw [stabilisingCurve, if_neg h.symm]
    split_ifs
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  rw [ht, show (range (chordLoop b t) : Set (carrier 3)) = _ from range_chordLoop b t]
  exact isChordDouble_riseCircle b (abs_chordOffset_lt t)

/-- **Two successive colours of the stabilising diagram form a Heegaard diagram of the boundary
of the model with one handle.** -/
theorem exists_isHeegaardDiagram_stabilising (c : Fin 3) :
    ∃ (j : standard 3 → frontier (Trisection.model 1))
      (H₁ H₂ : Set (frontier (Trisection.model 1))),
      IsEmbedding j ∧ range j = H₁ ∩ H₂ ∧
        Manifold3.IsHeegaardDiagram 3 H₁ H₂ (fun i => j ∘ stabilisingCurve c i)
          (fun i => j ∘ stabilisingCurve (c + 1) i) :=
  exists_isHeegaardDiagram_blocks c
    (fun i => (isSmoothEmbedding_stabilisingCurve c i).isEmbedding)
    (fun i => (isSmoothEmbedding_stabilisingCurve (c + 1) i).isEmbedding)
    (range_curve_self c) (fun _ hi => isChordDouble_stabilisingCurve hi) (abs_chordOffset_lt _)
    (range_curve_succ c) (range_curve_self _) (isChordDouble_stabilisingCurve (by omega))

end HandleCalculus.DiagramModels

end
