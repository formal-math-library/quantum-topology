/-
Levels in a fibred class that are no more complex than the fibre bound products.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.BandGeometry.Cover
import Canon.Manifold3.ThurstonNorm.Proofs.CleanLevels.Levels
import Canon.Manifold3.ThurstonNorm.Proofs.CoverIrreducible
import Canon.Manifold3.ThurstonNorm.Proofs.LiftedFibre
import Canon.Manifold3.ThurstonNorm.Proofs.PositivePiece.LevelSurface

/-!
# Bands between least levels of a fibred class

Let a map `F` of a closed oriented 3-manifold to the circle be homotopic to a map without critical
points, and let the levels of `F` over the ends of an arc be regular and connected, with at most the
norm of the class as complexity, but not of complexity zero. Then the levels of the lifts of `F` to
the universal cover retract, so the part of the manifold over the arc is a product.

## Main results

* `IsCoveringMap.exists_band_prod`
* `Manifold3.exists_band_prod_of_forward`
-/

noncomputable section

open Set Function Topology Real
open scoped unitInterval Manifold ContDiff

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

/-- **A band with retracting levels in the universal cover is a product**, for a closed
3-manifold covered by the product of a non-compact space and the line. -/
theorem IsCoveringMap.exists_band_prod {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    {π' : X → N} (hπ : IsCoveringMap π') (hsurj : Surjective π') (o : Manifold.Orientation (𝓡∂ 3) N)
    (hN : Manifold3.IsIrreducible N) (hbe : (𝓡∂ 3).boundary N = ∅) {F : C(N, Circle)}
    (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (F y : ℂ)) {a b : ℝ} (hab : a < b) (hb : b < a + 1)
    (hreg : ∀ c, c = a ∨ c = b → ∀ x, F x = Circle.exp (2 * π * c) →
      ∃ Y : EuclideanSpace ℝ (Fin 3), Circle.angularSpeed (𝓡∂ 3) F x Y ≠ 0)
    (L : C(X, ℝ)) (hL : ∀ x, Circle.exp (2 * π * L x) = F (π' x))
    (ha : ∀ c, c = a ∨ c = b → ∀ m : ℤ, (L ⁻¹' {c + m}).IsRetractOf univ)
    {P : Type*} [TopologicalSpace P] [ConnectedSpace P] [NoncompactSpace P] (e : X ≃ₜ P × ℝ) :
    ∃ H : C(↥(F ⁻¹' {Circle.exp (2 * π * a)}) × I, N), Injective H ∧
      range H = F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b) ∧
      (∀ x, H (x, 0) = x) ∧
      range (fun x => H (x, 1)) = F ⁻¹' {Circle.exp (2 * π * b)} := by
  have hbd : ∀ x, ¬ (𝓡∂ 3).IsBoundaryPoint x := fun x hx => (hbe ▸ hx : x ∈ (∅ : Set N))
  have hreg' : ∀ c, c = a ∨ c = b → ∀ x, F x = Circle.exp (2 * π * c) →
      ∃ Y : EuclideanSpace ℝ (Fin 3),
        ((𝓡∂ 3).IsBoundaryPoint x → Y 0 = 0) ∧ Circle.angularSpeed (𝓡∂ 3) F x Y ≠ 0 :=
    fun c hc x hx => (hreg c hc x hx).imp fun _ hY => ⟨fun h => absurd h (hbd x), hY⟩
  obtain ⟨side, hsi, hsr, hs0, hs1⟩ := Circle.exists_side_of_annuli hF hab (hreg' a (.inl rfl))
    fun y hy => absurd hy.1 (hbd y)
  have hband := fun y (hy : y ∈ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) =>
    hπ.exists_band_eq_connectedComponentIn L.continuous hL hab.le hb (ha a (.inl rfl))
      (ha b (.inr rfl)) hsurj hy
  choose m hm using hband
  refine Circle.exists_band_prod hF hab hb hreg' o hN side hsi hsr hs0 hs1
    (fun y hy c hc => ?_) (fun y hy c hc => ?_) (fun y hy c hc => ?_) (fun y hy => ?_)
  · rw [(hm y hy c hc).2.1]
    exact (hm y hy c hc).2.2
  · have hsub : connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
        F ⁻¹' {Circle.exp (2 * π * c)} ⊆ connectedComponentIn
          (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y := inter_subset_left
    show ∀ x, Bijective (FundamentalGroup.map (ContinuousMap.inclusion hsub) x)
    revert hsub
    rw [(hm y hy c hc).2.1, (hm y hy c hc).1]
    exact fun hsub => hπ.bijective_map_inclusion_band L.continuous hL hab.le hb (ha a (.inl rfl))
      (ha b (.inr rfl)) (m y hy) hc hsub
  · rw [(hm y hy c hc).2.1]
    exact hπ.injective_map_val_level L.continuous hL (ha c hc _)
  · rw [(hm y hy a (.inl rfl)).2.1]
    have hcl : IsClosed (π' '' (L ⁻¹' {a + (m y hy : ℝ)})) := by
      rw [← (hm y hy a (.inl rfl)).2.1]
      exact (Circle.isClosed_component hy).inter (isClosed_singleton.preimage F.continuous)
    refine hπ.nontrivial_fundamentalGroup_image_level L.continuous hL e (ha a (.inl rfl) _)
      (fun k => ?_) hcl.isCompact
    obtain ⟨x, hx⟩ := (ha a (.inl rfl) (m y hy + k)).isSimplyConnected.nonempty
    exact ⟨x, (show L x = a + ((m y hy + k : ℤ) : ℝ) from hx).trans (by push_cast; ring)⟩

namespace Manifold3

variable [ConnectedSpace N] {x₀ : N}

/-- **Least levels in a fibred class bound products.**  Let `f` be forward, and let the levels over
the ends of an arc of a map that differs from `f` by the exponential of a function be regular,
connected, of complexity not zero and at most the norm of the class.  Then the part of the closed
manifold over the arc is a product. -/
theorem exists_band_prod_of_forward (o : Manifold.Orientation (𝓡∂ 3) N)
    (hbe : (𝓡∂ 3).boundary N = ∅) {f F : C(N, Circle)}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ))
    (hpos : ∀ x, ∃ Y : EuclideanSpace ℝ (Fin 3), 0 < Circle.angularSpeed (𝓡∂ 3) f x Y)
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : ∀ γ, Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ)
    (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (F y : ℂ)) {L : C(N, ℝ)}
    (hL : ∀ x, F x = f x * Circle.exp (L x)) {a b : ℝ} (hab : a < b) (hb : b < a + 1)
    (hreg : ∀ c, c = a ∨ c = b → ∀ x, F x = Circle.exp (2 * π * c) →
      ∃ Y : EuclideanSpace ℝ (Fin 3), Circle.angularSpeed (𝓡∂ 3) F x Y ≠ 0)
    (hlev : ∀ c, c = a ∨ c = b → ∃ g n, Surface.IsOfType ↥(F ⁻¹' {Circle.exp (2 * π * c)}) g n 0 ∧
      Surface.chiMinusOfType g n ≠ 0 ∧ (Surface.chiMinusOfType g n : ℕ∞) ≤ thurstonNormOfHom φ) :
    ∃ H : C(↥(F ⁻¹' {Circle.exp (2 * π * a)}) × I, N), Injective H ∧
      range H = F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b) ∧
      (∀ x, H (x, 0) = x) ∧
      range (fun x => H (x, 1)) = F ⁻¹' {Circle.exp (2 * π * b)} := by
  have hbd : ∀ x, ¬ (𝓡∂ 3).IsBoundaryPoint x := fun x hx => (hbe ▸ hx : x ∈ (∅ : Set N))
  obtain ⟨v, hv, htan, hfv⟩ := Circle.exists_field_angularSpeed_pos hf fun x =>
    (hpos x).imp fun _ hY => ⟨fun h => absurd h (hbd x), hY⟩
  have hne : thurstonNormOfHom φ ≠ 0 := fun h0 => by
    obtain ⟨g, n, -, hgn, hle⟩ := hlev a (.inl rfl)
    rw [h0, nonpos_iff_eq_zero, Nat.cast_eq_zero] at hle
    exact hgn hle
  -- the universal cover
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    (𝓡∂ 3).isClosedEmbedding.isEmbedding.secondCountableTopology
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  obtain ⟨X, _, π', hπ, hπs, _, _, _, _⟩ := exists_universalCover (N := N)
  obtain ⟨Lf, hLf⟩ := Circle.exists_lift_of_simplyConnected (f.comp ⟨π', hπ.continuous⟩)
  obtain ⟨LF, hLF⟩ := Circle.exists_lift_of_simplyConnected (F.comp ⟨π', hπ.continuous⟩)
  have : T2Space X := Canon.t2Space_of_isCoveringMap hπ
  obtain ⟨_, ⟨e⟩⟩ :=
    Circle.exists_homeomorph_prod_liftedLevel hf hv htan hfv hπ Lf hLf ((0 : ℤ) : ℝ)
  have : NoncompactSpace ↥(Lf ⁻¹' {((0 : ℤ) : ℝ)}) := not_compactSpace_iff.1 fun h =>
    not_isCompact_liftedLevel o hf hv htan hfv hφ hne hπ Lf hLf 0 (isCompact_iff_compactSpace.2 h)
  have hirr : IsIrreducible N := by
    have : SimplyConnectedSpace ↥(Lf ⁻¹' {((0 : ℤ) : ℝ)}) :=
      (Circle.isSimplyConnected_liftedLevel hf hv htan hfv hπ Lf hLf
        ((0 : ℤ) : ℝ)).simplyConnectedSpace
    have h1 : (-1 : Circle) ≠ 1 := fun h => by
      have := congrArg (fun z : Circle => (z : ℂ).re) h
      norm_num at this
    have hpair : Circle.IsTransversePair f (ContinuousMap.const N (-1)) :=
      ⟨hf, contMDiff_const, fun x _ => ⟨v x, htan x, hfv x, fun h => absurd h h1⟩,
        fun x h => absurd h h1⟩
    exact isIrreducible_of_homeomorph_prod hπ hπs
      (hpair.isManifold_liftedLevel hπ.isLocalHomeomorph hLf 0).1 e
  -- the levels retract
  obtain ⟨q, hq, hqf, -, hqi, hqs⟩ := Topology.CircleBundle.exists_cover_of_bundle f
    (Circle.exists_trivialization_of_angularSpeed_pos hf hv htan hfv) (f x₀)
  obtain ⟨d, G, n₀, C, hCo, hCd, hCu, hCt, -, hd⟩ := exists_fibre_pieces o hf hv htan hfv hφ
  refine hπ.exists_band_prod hπs o hirr hbe hF hab hb hreg LF hLF (fun c hc m => ?_) e
  obtain ⟨g, n, hgn, hg0, hle⟩ := hlev c hc
  obtain ⟨U, j, hU, hcU, hj⟩ := Circle.exists_homeomorph_prod_of_regular hF _ fun x hx =>
    (hreg c hc x hx).imp fun _ hY => ⟨fun h => absurd h (hbd x), hY⟩
  let Λ : C(X, ℝ) := ⟨fun x => 2 * π * (LF x - (c + m)), by fun_prop⟩
  have hlevel : LF ⁻¹' {c + m} = {x | Λ x = 0} := by
    ext x
    show LF x = c + m ↔ 2 * π * (LF x - (c + m)) = 0
    rw [mul_eq_zero, sub_eq_zero, or_iff_right two_pi_pos.ne']
  have hΛ : ∀ x, F (π' x) = Circle.exp (2 * π * c) * Circle.exp (Λ x) := fun x => by
    rw [← Circle.exp_add, show 2 * π * c + Λ x = 2 * π * LF x - m * (2 * π) by
      show 2 * π * c + 2 * π * (LF x - (c + m)) = _
      ring, Circle.exp_sub, Circle.exp_eq_one.2 ⟨m, rfl⟩, div_one]
    exact (hLF x).symm
  rw [hd] at hle
  have hle' : Surface.chiMinusOfType g n ≤ d * Surface.chiMinusOfType G n₀ := by exact_mod_cast hle
  have hG : Surface.chiMinusOfType G n₀ ≠ 0 := fun h => hg0 (by simpa [h] using hle')
  rw [hlevel]
  exact (CleanLevels.isRetractOf_liftLevel hq hqf hqi hqs hCo hCd hCu hCt hL hU hcU hj
    (k := 1) (C := fun _ => univ) (g' := fun _ => g) (n' := fun _ => n) (fun _ => isOpen_univ)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (iUnion_const univ)
    (fun _ => hgn.of_homeomorph (Homeomorph.Set.univ _).symm) (by simpa using hle')
    (by unfold Surface.chiMinusOfType at hG; omega) (fun _ => hg0) hπ hΛ Circle.exp_zero).2

end Manifold3

end
