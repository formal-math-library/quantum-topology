/-
The frame of a surface which is visible in a disc with holes may be turned.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.DiscAngle
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NormalTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.BandHoles
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SmallDisc

/-!
# Surfaces with a turned frame

If a surface is visible in a disc with holes then so is the surface with its stable frame turned
about the normal by the map across a band on which the second label is odd.

The map to the circle extends from the covering in a smaller disc to the space less some odd tori,
and there the frame is turned.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsDiscVisible.turned`
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Function Manifold Module TopologicalSpace
open Canon (IsAnnularBand)
open Canon.IsAnnularBand (dualMap)

noncomputable section

namespace FurtherProofs.PropertyP.SurfaceNeck

variable {K : SurfaceNeck} {m : ℕ} {c : Fin m → ℝ}

/-- **The frame may be turned by the map across a band** on which the second label is odd. -/
theorem IsDiscVisible.turned {n : Counting} (hn : IsInvariant n) (hH : HasBandHoles n)
    (hm : Odd m) (hc : Injective c) (hc1 : ∀ i, |c i| < 1) {e : ℝ × ℝ → K}
    (he : IsAnnularBand (𝓡 2) e) {d : ℤ} (hd : Odd d)
    (hed : HasDegree K.right (fun t => e (t, 0)) d) {α : ℝ} (h : K.IsDiscVisible c n α) :
    (K.reframe (K.isStableFrame.turned he.contMDiff_dualMap fun _ => Circle.norm_coe _)
      ).IsDiscVisible c n α := by
  obtain ⟨X, j, hj, l, hX, hl, hlj, hg⟩ := h
  have hjp := hj.isPart
  have hψ := he.contMDiff_dualMap
  have hψ1 : ∀ s, ‖(dualMap e s : ℂ)‖ = 1 := fun _ => Circle.norm_coe _
  have hψe : ∀ s, (dualMap e s : ℂ) = -1 → ∃ t, e (t, 0) = s := fun s hs => by
    refine he.dualMap_eq_exp_pi_iff.1 (Circle.ext ?_)
    rw [hs, Circle.coe_exp, Complex.exp_pi_mul_I]
  obtain ⟨γ, ε, σ, hε, hcε, hcε', hγ', hσ, hσf, hσb⟩ := exists_shrunkDisc (K := K) hc hc1
  obtain ⟨κ, hκ, hκb, hκd, hκs, hκm⟩ := exists_discNecks (K := K) hm hε hcε hcε'
  obtain ⟨τ, hτ, hτb, hτe⟩ := K.exists_normalTurn c hψ hψ1
  have hσγ : ∀ x, ‖(K.discBase c (σ x)).1‖ < 1 - ε ∧ ∀ i, ε < ‖(K.discBase c (σ x)).1 - c i‖ :=
    fun x => by
      obtain ⟨h1, h2⟩ := IsLabelling.base_mem x
      obtain ⟨-, -, h3, h4, -⟩ := hγ' _ h1 h2
      rw [hσb]
      exact ⟨h3, h4⟩
  -- the tori are removed
  have hk : ∀ i, K.IsIn X (j ∘ κ i) := fun i =>
    ⟨hjp.comp (hκ i).1, hj.carriesField.comp (hκ i).2 hjp (hκ i).1⟩
  obtain ⟨Y, f, hY, hfh, hfr⟩ := hH.exists_isHoled hn hX he hd hed
    (List.forall_mem_ofFn_iff.2 hk) (List.pairwise_ofFn.2 fun i i' hi => by
      rw [range_comp, range_comp]
      exact (disjoint_image_iff hjp.injective).2 (hκd i i' hi.ne))
  simp only [List.forall_mem_ofFn_iff] at hfr
  have hf := hfh.isPart
  -- the map to the circle
  obtain ⟨θ, hθG, hθ, hθj⟩ := exists_discAngle hε hcε hcε' hjp hψ hψ1
  have hθf : ∀ y, ‖θ (f y)‖ = 1 ∧ ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ θ (f y) := fun y => by
    refine hθ _ fun x hx hx1 => ?_
    by_contra h1
    rw [not_and_or, not_forall_not, not_ne_iff] at h1
    obtain ⟨i, y', hy', rfl⟩ := hκm x h1
    obtain ⟨t, ht⟩ := hψe _ hx1
    exact (hfr (f y)).1 ⟨y, rfl⟩ i y' t hy' ((hκb i y').symm.trans ht.symm) hx
  -- the covering in the space with the holes
  have hσr : ∀ x, (‖(K.discBase c x).1‖ ≤ 1 - ε ∧ ∀ i, ε ≤ ‖(K.discBase c x).1 - c i‖) →
      j x ∈ range f := fun x hx => (hfr _).2 fun i y t _ _ h => by
    rw [← hjp.injective h] at hx
    obtain ⟨k, hk⟩ := hκs i y hx.1
    exact (hx.2 k).not_gt hk
  obtain ⟨k₀, hk₀, hk₀p, hk₀f⟩ := hf.exists_lift hfh.carriesField (hjp.comp hσ)
    (hj.carriesField.comp hσf hjp hσ) (range_subset_iff.2 fun x =>
      hσr _ ⟨(hσγ x).1.le, fun i => ((hσγ x).2 i).le⟩)
  obtain ⟨r, hr⟩ : ∃ r, ∀ x, Y.time (k₀ x) < r := by
    have h2 := hf.isOpenEmbedding.isInducing.isCompact_preimage'
      ((isCompact_smallDisc (K := K) (c := c) hε).image hjp.contMDiff.continuous) (by
        rintro _ ⟨x, hx, rfl⟩
        exact hσr x hx)
    obtain ⟨b, hb⟩ := (h2.image Y.isEndSystem.contMDiff.continuous).bddAbove
    refine ⟨b + 1, fun x => (hb (mem_image_of_mem _ ?_)).trans_lt (lt_add_one b)⟩
    exact ⟨σ x, ⟨(hσγ x).1.le, fun i => ((hσγ x).2 i).le⟩, (hk₀ x).symm⟩
  -- the frame is turned
  obtain ⟨Z, f', D, hZ, hf', hf's, hD, hDr⟩ := Y.exists_turned_plane (θ := θ ∘ f)
    (fun y => (hθf y).2.comp y (hf.contMDiff y)) (fun y => (hθf y).1)
    (fun g x => (congrArg θ (hf.map_smul g x)).trans (hθG g _)) r
  have hθk : ∀ x, θ (f (k₀ (τ x))) = (dualMap e (K.discBase c (τ x)).2 : ℂ) := fun x => by
    have h1 := hθj _ (hσγ (τ x)).1 (hσγ (τ x)).2
    rw [hσb] at h1
    exact (congrArg θ (hk₀ _)).trans h1
  have hkf : Piece.CarriesField (f' ∘ k₀ ∘ τ) (fun x => normalField K.normal (K.discBase c (τ x)).2)
      Z.complexField := by
    have hs : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => normalField K.normal (K.discBase c x).2 :=
      K.isStableFrame.contMDiff_normalField.comp
        (contMDiff_snd.comp IsLabelling.contMDiff_base)
    have hb : ContMDiff (𝓡 4) (𝓡 2) ∞ fun x => (K.discBase c (τ x)).2 :=
      (contMDiff_snd.comp IsLabelling.contMDiff_base).comp hτ.contMDiff
    have hbG : ∀ (g : Fin 2 → ℤˣ) x, K.discBase c (g • x) = K.discBase c x :=
      IsLabelling.base_smul
    refine hk₀f.turned hτ hk₀p hf' hs (fun x => K.isStableFrame.normal_mul_self _)
      (fun g x => by rw [hbG]) (hψ.comp hb) (fun x => hψ1 _)
      (fun g x => by rw [Function.comp_apply, Function.comp_apply, hτ.map_smul, hbG]) hτe
      (fun i x => ?_) fun x => (hDr _ (hr _)).1
    have h1 : D (k₀ (τ x)) = planeMatrix (Y.complexField (k₀ (τ x)))
        (complexMatrix (dualMap e (K.discBase c (τ x)).2)) :=
      (hDr _ (hr _)).2.trans (congrArg (fun z => planeMatrix _ (complexMatrix z)) (hθk x))
    have h2 := (hD (k₀ (τ x))).2 i
    rw [h1] at h2
    exact h2
  have hkp : Piece.IsPart (f' ∘ k₀ ∘ τ) := hf'.comp (hk₀p.comp hτ)
  -- the numbers
  have hN : ∀ {p : Place X.toPiece}, (∀ i, Disjoint p.zeros (range (j ∘ κ i))) →
      ∀ k ∈ (List.ofFn fun i => j ∘ κ i).map
        (Sigma.mk (β := fun K : SurfaceNeck => K.piece → X.toPiece) K),
        Disjoint p.zeros (range k.2) := fun h =>
    List.forall_mem_map.2 (List.forall_mem_ofFn_iff.2 h)
  obtain ⟨ε₁, l', hl', hll'⟩ := hfh.exists_places hn hX (l := l) fun p hp =>
    hN fun i => (hlj p hp).mono_right (range_comp_subset_range _ _)
  obtain ⟨ε₂, hε₂⟩ := hn.part hY hf' hf's ⟨∅, isCompact_empty, fun x _ => ⟨D x, hD x⟩⟩
  have hστ : ∀ x, f ((k₀ ∘ τ) x) = (j ∘ σ ∘ τ) x := fun x => hk₀ (τ x)
  have hsep : ∀ k, IsSeparated (discPlaces (hjp.comp (hσ.comp hτ)) k ++ l) := fun k =>
    List.pairwise_append.2 ⟨isSeparated_discPlaces _ k, hl, fun p hp p' hp' =>
      (hlj p' hp').symm.mono_left ((zeros_subset_of_mem_discPlaces _ hp).trans
        (range_comp_subset_range _ _))⟩
  have hmN : ∀ k, ∀ p ∈ discPlaces (hjp.comp (hσ.comp hτ)) k, ∀ i,
      Disjoint p.zeros (range (j ∘ κ i)) := fun k p hp i => by
    refine Disjoint.mono_left (zeros_subset_of_mem_discPlaces _ hp)
      (disjoint_range_iff.2 fun x y h => ?_)
    have h0 : σ (τ x) = κ i y := hjp.injective h
    obtain ⟨h1, h2⟩ := hσγ (τ x)
    rw [h0] at h1 h2
    obtain ⟨k, hk⟩ := hκs i y h1.le
    exact lt_asymm hk (h2 k)
  have hl'' : List.Forall₂ (Place.IsImage f') l' (l'.map (Place.map hf')) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => p.isImage_map _)
  have hnum : ∀ k, IsSeparated (discPlaces (hk₀p.comp hτ) k ++ l') ∧
      n Z (discPlaces hkp k ++ l'.map (Place.map hf')) =
        (ε₂ * ε₁ : ℤˣ) * n X (discPlaces hjp k ++ l) := fun k => by
    obtain ⟨h1, h2⟩ := hll' _ _ (forall₂_isImage_discPlaces (hk₀p.comp hτ)
      (hjp.comp (hσ.comp hτ)) hστ k) (hsep k) fun p hp => hN (hmN k p hp)
    refine ⟨h1, ?_⟩
    rw [hε₂ _ _ h1 (List.rel_append (forall₂_isImage_discPlaces (hk₀p.comp hτ) hkp (fun _ => rfl) k)
      hl''),
      number_subDisc hn hX hjp (K.isStableFrame.turned hψ hψ1) (hσ.comp hτ) (γ := γ)
        (fun z hz hz' => ?_) (fun x => ?_) hl hlj k, h2, Units.val_mul, ← mul_assoc,
      mul_assoc (ε₂ : ℤ), ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]
    · obtain ⟨h3, h4, -, -, h5⟩ := hγ' z hz fun i hi => by simp [hi] at hz'
      exact ⟨h3, h4, h5 hz'⟩
    · refine (hσb _).trans ?_
      rw [hτb]
      rfl
  refine ⟨Z, f' ∘ k₀ ∘ τ, ⟨hkp, ?_⟩, l'.map (Place.map hf'), hZ hY,
    (IsSeparated.of_isImage hf' hl'').1 (List.pairwise_append.1 (hnum 0).1).2.1,
    List.forall_mem_map.2 fun p hp => ?_, ?_⟩
  · simp only [hτb] at hkf
    exact hkf
  · rw [(p.isImage_map hf').zeros_eq, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy⟩
    refine hl' (· ∉ range j) (fun p hp x hx => disjoint_left.1 (hlj p hp) hx) p hp x hx ?_
    rw [← hf'.injective hy]
    exact ⟨σ (τ y), (hk₀ _).symm⟩
  · have h1 := hg.const_mul (c := ((ε₂ * ε₁ : ℤˣ) : ℤ)) (by simp)
    refine Eq.mp (congrArg (HasGrowth _) (funext fun k => ?_)) h1
    rw [(hnum k).2, Int.cast_mul]

end FurtherProofs.PropertyP.SurfaceNeck
