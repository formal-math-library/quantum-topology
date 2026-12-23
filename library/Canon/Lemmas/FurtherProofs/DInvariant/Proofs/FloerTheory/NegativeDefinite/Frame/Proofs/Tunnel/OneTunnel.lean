import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TunnelFrame
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.TunnelOne

/-!
# At least one tunnel

When the exterior of a tube is a solid torus, a diffeomorphism from a neighbourhood of a solid
torus of the three-sphere carries the great circle with one unknotted tunnel to the tube with one
tunnel.  So every tube has a positive number of tunnels whose exterior is a handlebody.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_partialDiffeomorph_of_isSmoothHandlebody`:
  handlebodies of equal genus are diffeomorphic near them.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_tunnelCharts_pos`: a positive number
  of tunnels. -/

open scoped Manifold ContDiff Topology

open Set Function Manifold3 Manifold3.TunnelFilling FurtherProofs.DInvariant.Manifold3.TunnelOne
  FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

/-- An embedding of a smooth handlebody is injective on an open set around it. -/
theorem exists_isOpen_injOn {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] {g : ℕ} {f : E3 → M}
    (hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f (smoothHandlebody g))
    (hfi : InjOn f (smoothHandlebody g)) :
    ∃ O, IsOpen O ∧ smoothHandlebody g ⊆ O ∧ InjOn f O := by
  obtain ⟨t, ht, hti⟩ := hfi.exists_mem_nhdsSet (isCompact_smoothHandlebody g)
    (fun q hq => (hf ⟨q, hq⟩).contMDiffAt.continuousAt) fun q hq => by
      obtain ⟨Φ, hqΦ, he⟩ := hf ⟨q, hq⟩
      exact ⟨Φ.source, Φ.open_source.mem_nhds hqΦ, Φ.toPartialEquiv.injOn.congr he.symm⟩
  obtain ⟨O, hO, hsO, hOt⟩ := mem_nhdsSet_iff_exists.1 ht
  exact ⟨O, hO, hsO, hti.mono hOt⟩

/-- Two smooth handlebodies of one genus are carried to each other, frontier to frontier, by a
diffeomorphism of open sets around them. -/
theorem exists_partialDiffeomorph_of_isSmoothHandlebody {M N : Type*} [TopologicalSpace M]
    [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [Nonempty M] [TopologicalSpace N]
    [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] [T2Space N] {g : ℕ} {H : Set M} {H' : Set N}
    (h : IsSmoothHandlebody g H) (h' : IsSmoothHandlebody g H') :
    ∃ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) M N ∞,
      H ⊆ Φ.source ∧ Φ '' H = H' ∧ Φ '' frontier H = frontier H' := by
  obtain ⟨f, hf, hfi, rfl⟩ := h
  obtain ⟨f', hf', hfi', rfl⟩ := h'
  set W := {q | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f q ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f' q}
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun q ⟨⟨Φ, hq, he⟩, Ψ, hq', he'⟩ =>
    Filter.mem_of_superset
      ((Φ.open_source.inter Ψ.open_source).mem_nhds ⟨hq, hq'⟩)
      fun p hp => ⟨⟨Φ, hp.1, he⟩, Ψ, hp.2, he'⟩
  have hKW : smoothHandlebody g ⊆ W := fun q hq => ⟨hf ⟨q, hq⟩, hf' ⟨q, hq⟩⟩
  obtain ⟨O, hO, hKO, hOi⟩ := exists_isOpen_injOn hf hfi
  obtain ⟨O', hO', hKO', hOi'⟩ := exists_isOpen_injOn hf' hfi'
  have hV : IsOpen (W ∩ (O ∩ O')) := hW.inter (hO.inter hO')
  have hKV : smoothHandlebody g ⊆ W ∩ (O ∩ O') := fun q hq => ⟨hKW hq, hKO hq, hKO' hq⟩
  obtain ⟨Φ, hΦs, hΦt, hΦf⟩ := Manifold.exists_partialDiffeomorph_of_injOn
    (f := f) (fun q (hq : q ∈ W ∩ (O ∩ O')) => hq.1.1) (hOi.mono fun q hq => hq.2.1) hV
  obtain ⟨Ψ, hΨs, hΨt, hΨf⟩ := Manifold.exists_partialDiffeomorph_of_injOn
    (f := f') (fun q (hq : q ∈ W ∩ (O ∩ O')) => hq.1.2) (hOi'.mono fun q hq => hq.2.2) hV
  have hinv : ∀ q ∈ W ∩ (O ∩ O'), Φ.symm (f q) = q := fun q hq => by
    rw [← hΦf]
    exact Φ.left_inv' (hΦs ▸ hq)
  obtain ⟨Θ, hΘs, -, hΘf⟩ := Manifold.exists_partialDiffeomorph_of_injOn
    (f := Ψ ∘ Φ.symm) (U := f '' (W ∩ (O ∩ O')))
    (fun x hx => by
      have hx' : x ∈ Φ.target := hΦt.symm ▸ hx
      obtain ⟨q, hq, rfl⟩ := hx
      exact IsLocalDiffeomorphAt.comp (𝓡 3) N ⟨Φ.symm, hx', fun _ _ => rfl⟩
        ((hinv q hq).symm ▸ ⟨Ψ, hΨs ▸ hq, fun _ _ => rfl⟩))
    (by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e
      simp only [comp_apply, hinv p hp, hinv q hq] at e
      rw [Ψ.toPartialEquiv.injOn (hΨs ▸ hp) (hΨs ▸ hq) e])
    (hΦt ▸ Φ.open_target)
  have himg : ∀ A ⊆ smoothHandlebody g, Θ '' (f '' A) = f' '' A := fun A hA => by
    rw [image_image]
    refine image_congr fun q hq => ?_
    rw [hΘf, comp_apply, hinv q (hKV (hA hq)), hΨf]
  refine ⟨Θ, hΘs ▸ image_mono hKV, himg _ Subset.rfl, ?_⟩
  rw [IsSmoothHandlebody.frontier_eq hf hfi, IsSmoothHandlebody.frontier_eq hf' hfi', himg]
  rw [← frontier_smoothHandlebody]
  exact (isClosed_smoothHandlebody g).frontier_subset

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y] {K : Knot.Link (𝓡 3) Y 1}

omit [CompactSpace Y] [ConnectedSpace Y] in
/-- A tube whose exterior is a solid torus has one tunnel whose exterior is a handlebody of genus
two. -/
theorem exists_tunnelChart_of_solidTorus (T : Knot.Tube K)
    (hE : IsSmoothHandlebody 1 T.exterior) :
    ∃ φ : Fin 1 → E3 → Y, IsTunnelCharts T.closedTube φ ∧
      IsSmoothHandlebody 2 (tunnelExterior T φ) := by
  set T₀ := {y : Knot.SphereTunnel.S3 | y.1 2 ^ 2 + y.1 3 ^ 2 ≤ 1 / 2} with hT₀
  set E₀ := {y : Knot.SphereTunnel.S3 | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} with hE₀
  have hsum : ∀ y : Knot.SphereTunnel.S3,
      y.1 0 ^ 2 + y.1 1 ^ 2 + (y.1 2 ^ 2 + y.1 3 ^ 2) = 1 := fun y => by
    have h := mem_sphere_zero_iff_norm.1 y.2
    have := EuclideanSpace.real_norm_sq_eq y.1
    rw [h, Fin.sum_univ_four] at this
    linarith
  have : Nonempty Knot.SphereTunnel.S3 := ⟨oneTunnelChart 0⟩
  have hcl := isSmoothHeegaardSplitting_clifford
  have h₀ : IsSmoothHandlebody 1 E₀ := by
    convert hcl.isSmoothHandlebody_snd using 1
    ext y
    simp only [hE₀, mem_ofPred_eq]
    constructor <;> intro h <;> linarith [hsum y]
  have hfr₀ : T₀ ∩ E₀ = frontier E₀ := by
    convert hcl.inter_eq_frontier_snd using 2 <;>
      · ext y
        simp only [hE₀, hT₀, mem_ofPred_eq]
        constructor <;> intro h <;> linarith [hsum y]
  obtain ⟨Φ, hE₀s, hΦE, hΦfr⟩ := exists_partialDiffeomorph_of_isSmoothHandlebody h₀ hE
  -- the side of the tube, carried along
  have hside : ∀ y ∈ Φ.source, Φ y ∈ T.closedTube ↔ y ∈ T₀ := fun y hy => by
    by_cases hyE : y ∈ E₀
    · have hm : Φ y ∈ T.exterior := hΦE ▸ mem_image_of_mem Φ hyE
      rw [show y ∈ T₀ ↔ y ∈ frontier E₀ by rw [← hfr₀]; exact ⟨fun h => ⟨h, hyE⟩, And.left⟩,
        show Φ y ∈ T.closedTube ↔ Φ y ∈ Φ '' frontier E₀ by
          rw [hΦfr, T.frontier_exterior, ← T.exterior_inter_closedTube]
          exact ⟨fun h => ⟨hm, h⟩, And.right⟩]
      exact ⟨fun ⟨z, hz, e⟩ => Φ.toPartialEquiv.injOn
        (hE₀s (h₀.isCompact.isClosed.frontier_subset hz)) hy e ▸ hz, mem_image_of_mem Φ⟩
    · refine iff_of_true ?_ (not_le.1 (show ¬1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2 from hyE)).le
      by_contra hc
      have hm : Φ y ∈ T.exterior := T.closure_compl_closedTube ▸ subset_closure hc
      obtain ⟨z, hz, e⟩ := hΦE.symm ▸ hm
      exact hyE (Φ.toPartialEquiv.injOn (hE₀s hz) hy e ▸ hz)
  -- the chart, compressed into the neighbourhood
  have hc : Continuous oneTunnelChart := isLocalDiffeomorph_oneTunnelChart.contMDiff.continuous
  have hbox : ∀ q : E3, |q 2| ≤ 1 → oneTunnelChart q ∈ E₀ := fun q hq => by
    refine h₀.isCompact.isClosed.mem_of_tendsto (b := 𝓝[<] (1 : ℝ))
      ((hc.comp (continuous_id.smul continuous_const)).tendsto' 1 _
        (congrArg oneTunnelChart (one_smul ℝ q)) |>.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
    have h : ¬1 ≤ |(s • q) 2| := by
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs.1]
      linarith [mul_le_mul_of_nonneg_left hq hs.1.le, hs.2]
    exact (not_le.1 fun h' => h ((oneTunnelChart_mem_tube _).1 h')).le
  obtain ⟨β, hβ, hβi, hβU, hβid, hβ2⟩ := exists_compression
    (Φ.open_source.preimage hc) fun q hq => hE₀s (hbox q (hq 2))
  set ψ : E3 → Y := fun q => Φ (oneTunnelChart (β q))
  have hψ : IsTunnelCharts T.closedTube fun _ : Fin 1 => ψ := by
    refine ⟨fun _ => ⟨fun q => ?_, fun p q e => ?_⟩,
      fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => ?_⟩
    · exact IsLocalDiffeomorphAt.comp (𝓡 3) Y
        (IsLocalDiffeomorphAt.comp (𝓡 3) Knot.SphereTunnel.S3 (hβ q)
          (isLocalDiffeomorph_oneTunnelChart _))
        ⟨Φ, hβU q, fun _ _ => rfl⟩
    · exact hβi (injective_oneTunnelChart (Φ.toPartialEquiv.injOn (hβU p) (hβU q) e))
    · ext q
      rw [mem_preimage, hside _ (hβU q)]
      exact (oneTunnelChart_mem_tube _).trans (hβ2 q)
  -- the exterior is the image of the model exterior
  set A := (T₀ ∪ oneTunnelChart '' tunnelModel)ᶜ
  have hA : A = (T₀ ∪ oneTunnelChart '' tunnelPiece)ᶜ := by
    have h := union_tunnelModel_eq (φ := fun _ : Unit => oneTunnelChart) (S := T₀) fun _ => by
      ext q
      exact oneTunnelChart_mem_tube q
    rw [iUnion_const, iUnion_const] at h
    exact congrArg compl h
  have hAE : A ⊆ E₀ := fun y hy =>
    (not_le.1 (show ¬y.1 2 ^ 2 + y.1 3 ^ 2 ≤ 1 / 2 from fun h => hy (Or.inl h))).le
  have hclE : closure A ⊆ E₀ := closure_minimal hAE h₀.isCompact.isClosed
  have hbody : (tunnelBody T fun _ : Fin 1 => ψ)ᶜ = Φ '' A := by
    have hpiece : ψ '' tunnelPiece = Φ '' (oneTunnelChart '' tunnelPiece) := by
      rw [image_image]
      exact image_congr fun q hq => congrArg (fun p => Φ (oneTunnelChart p)) (hβid hq)
    have hpE : oneTunnelChart '' tunnelPiece ⊆ E₀ := by
      rintro _ ⟨q, hq, rfl⟩
      exact hbox q hq.2.le
    rw [tunnelBody_eq hψ, iUnion_const, hpiece]
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ : y ∈ Φ '' E₀ := hΦE ▸
        (T.closure_compl_closedTube ▸ subset_closure fun h => hy (Or.inl h))
      refine mem_image_of_mem Φ (hA ▸ ?_)
      rintro (h | h)
      · exact hy (Or.inl ((hside x (hE₀s hx)).2 h))
      · exact hy (Or.inr (mem_image_of_mem Φ h))
    · rintro ⟨x, hx, rfl⟩ (h | ⟨z, hz, e⟩)
      · exact hx (Or.inl ((hside x (hE₀s (hAE hx))).1 h))
      · rw [hA] at hx
        exact hx (Or.inr (Φ.toPartialEquiv.injOn (hE₀s (hpE hz))
          (hE₀s (hclE (subset_closure (hA ▸ hx)))) e ▸ hz))
  obtain ⟨f₂, hf₂, hf₂i, hf₂H⟩ := isSmoothHandlebody_closure_compl
  have hmaps : MapsTo f₂ (smoothHandlebody 2) Φ.source := fun q hq =>
    hE₀s (hclE (hf₂H ▸ mem_image_of_mem f₂ hq))
  refine ⟨fun _ => ψ, hψ, Φ ∘ f₂, fun q => IsLocalDiffeomorphAt.comp (𝓡 3) Y (hf₂ q)
    ⟨Φ, hmaps q.2, fun _ _ => rfl⟩, fun p hp q hq e => hf₂i hp hq
      (Φ.toPartialEquiv.injOn (hmaps hp) (hmaps hq) e), ?_⟩
  have hcont : ContinuousOn Φ (closure A) :=
    Φ.contMDiffOn.continuousOn.mono (hclE.trans hE₀s)
  rw [image_comp, hf₂H, tunnelExterior, hbody]
  refine subset_antisymm hcont.image_closure
    (closure_minimal (image_mono subset_closure) ?_)
  exact ((h₀.isCompact.of_isClosed_subset isClosed_closure hclE).image_of_continuousOn
    hcont).isClosed

/-- Every tube of a knot in a closed connected oriented three-manifold has a positive number of
tunnels whose exterior is a handlebody. -/
theorem exists_tunnelCharts_pos (oY : Manifold.Orientation (𝓡 3) Y) (T : Knot.Tube K) :
    ∃ (t : ℕ) (φ : Fin t → E3 → Y), 0 < t ∧ IsTunnelCharts T.closedTube φ ∧
      IsSmoothHandlebody (t + 1) (tunnelExterior T φ) := by
  obtain ⟨t, φ, hφ, hH⟩ := exists_tunnelCharts oY T
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [tunnelExterior, tunnelBody, iUnion_of_empty, union_empty,
      T.closure_compl_closedTube] at hH
    obtain ⟨ψ, hψ⟩ := exists_tunnelChart_of_solidTorus T hH
    exact ⟨1, ψ, one_pos, hψ⟩
  · exact ⟨t, φ, ht, hφ, hH⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
