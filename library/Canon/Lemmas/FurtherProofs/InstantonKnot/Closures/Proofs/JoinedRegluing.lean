/-
Closed 3-manifolds that are cut along an odd surface and glued again are joined by moves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.AdaptedCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.OddSurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.CollarChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.KeepsSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SmoothDual
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ReglueJoined

/-!
# Regluing along an odd surface

A closed 3-manifold with an odd surface is joined to every manifold that is made of it by cutting
along the surface and gluing again, with some curve.  In one manifold two curves with the same
values on the double covers that are trivial on the surface are joined.

## Main results

* `InstantonKnot.IsOddSurface.joined`: two curves on one surface.
* `InstantonKnot.AreReglued.exists_joined`: regluing along an odd surface.
-/

open scoped Manifold ContDiff
open Set Topology Filter
open InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y Z : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {oY : Manifold.Orientation (𝓡 3) Y}
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  [T2Space Z] [CompactSpace Z] {oZ : Manifold.Orientation (𝓡 3) Z} {θ : Y → ℂ} {η : Z → ℂ}
  {w : Set Y} {g : ℕ}

/-- The collar of an odd surface in which the curve is made of straight lines. -/
theorem IsOddSurface.exists_adaptedCollar (oY : Manifold.Orientation (𝓡 3) Y)
    (h : IsOddSurface w θ g) {K : Set Y} (hK : IsClosed K) (hKθ : ∀ y ∈ K, θ y ≠ 1) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
      (_ : IsManifold (𝓡 2) ∞ S) (s : Surface.ClosedOriented S g) (u : S × ℝ → Y) (P : Set S),
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u ∧ IsOpenEmbedding u ∧ IsDual θ u ∧
        (s.orientation.prod Manifold3.realLine).Preserves oY u ∧ u ⁻¹' w = P ×ˢ univ ∧
          Disjoint (range u) K := by
  obtain ⟨S, _, _, _, _, _, _, o, u, P, hs, hu, hd, ho, hP, huK⟩ :=
    InstantonKnot.exists_adaptedCollar oY h.toIsCircleMap
      (fun y hy => h.toIsCircleMap.angularForm_ne_zero (h.mfderiv_ne_zero y hy))
      (isConnected_iff_connectedSpace.2 h.isOfType.connectedSpace) h.isTransverseCurve hK hKθ
  have hS : Surface.IsOfType S g 0 0 := h.isOfType.of_homeomorph
    ((Homeomorph.setCongr (ext fun y => hd.eq_one_iff y)).trans
      (hu.isEmbedding.comp (isEmbedding_prodMkLeft 0)).toHomeomorph.symm)
  exact ⟨S, inferInstance, inferInstance, inferInstance, ⟨o, hS⟩, u, P, hs, hu, hd, ho, hP, huK⟩

/-- **Two curves on one odd surface.**  The manifolds are joined if no double cover that is trivial
on the surface tells the curves apart. -/
theorem IsOddSurface.joined [ConnectedSpace Y] (hg : 0 < g) (h : IsOddSurface w θ g) {θ' : Y → ℂ}
    {w' : Set Y} (h' : IsOddSurface w' θ' g) (hθ : SameClassOn univ θ' θ)
    (hχ : ∀ ρ : PathTransport Y ℤˣ, (∀ c : C(Circle, Y), (∀ z, θ (c z) = 1) →
      ρ.toFun (FundamentalGroup.circleLoop c) = 1) → ∀ ε, HasSign ρ w ε → HasSign ρ w' ε) :
    (h.ungraded oY).Joined (h'.ungraded oY) := by
  obtain ⟨S, _, _, _, s, u, P, hs, hu, hd, ho, hP, -⟩ :=
    h.exists_adaptedCollar oY isClosed_empty fun _ h => h.elim
  have := s.isOfType.t2Space
  have := s.isOfType.compactSpace
  have := s.isOfType.connectedSpace
  have hw : Equiv.refl Y '' w = w := by simp
  refine (IsSmoothlyReglued.refl oY hu hs).joined (A := h.ungraded oY) (B := h'.ungraded oY)
    (e := fun _ => -1) s.isOfType hg rfl rfl ho (.id _) hd hd hθ hP (fun _ _ => rfl) contMDiff_const
    (fun _ => rfl) (fun _ _ => rfl) (.refl _ _) (fun _ => by norm_num)
    (j := ⟨fun p => u (p, 0), hu.continuous.comp (by fun_prop)⟩) (fun _ => rfl)
    fun ρ hρ ε hε => hχ ρ (fun c hc => ?_) ε ((congrArg (HasSign ρ · ε) hw).mp hε)
  choose b hb using fun z => (hd.eq_one_iff _).1 (hc z)
  have hb' : Continuous b := (hu.isEmbedding.comp (isEmbedding_prodMkLeft 0)).continuous_iff.2
    (c.continuous.congr fun z => (hb z).symm)
  obtain rfl : ContinuousMap.comp ⟨fun p => u (p, 0), hu.continuous.comp (by fun_prop)⟩ ⟨b, hb'⟩ =
      c := ContinuousMap.ext hb
  exact hρ _

variable [ConnectedSpace Y] [ConnectedSpace Z]

/-- **Regluing along an odd surface.**  The new manifold has a curve for which it is joined to the
old one, and its surface is isotopic to the given one.  The curves correspond on a given closed set
off the surface. -/
theorem AreReglued.exists_joined (hg : 0 < g) {Ψ : Y ≃ Z} (h : AreReglued oY oZ g θ η Ψ)
    (hw : IsOddSurface w θ g) {K : Set Y} (hK : IsClosed K) (hKθ : ∀ y ∈ K, θ y ≠ 1) :
    ∃ (η' : Z → ℂ) (w' : Set Z) (hw' : IsOddSurface w' η' g) (G : Z ≃ₜ Z), SameClassOn univ η η' ∧
      (G : C(Z, Z)).Homotopic (.id Z) ∧ (∀ z, η z = 1 → η' (G z) = 1) ∧
        (∀ y ∈ K, η' (Ψ y) ≠ 1 ∧ (Ψ y ∈ w' ↔ y ∈ w)) ∧
          (hw.ungraded oY).Joined (hw'.ungraded oZ) := by
  obtain ⟨S, _, _, _, s, u, P, hs, hu, hd, ho, hP, huK⟩ := hw.exists_adaptedCollar oY hK hKθ
  have := s.isOfType.t2Space
  have := s.isOfType.compactSpace
  have := s.isOfType.connectedSpace
  have hPf : P.Finite := finite_of_preimage_curve (A := hw.ungraded oY) hd hu.injective hP
  obtain ⟨S₀, _, _, _, s₀, u₀, v₀, f₀, -, -, h₀, hd₀, hη₀⟩ := h
  have := s₀.isOfType.compactSpace
  obtain ⟨v, φ, h1, hη⟩ := h₀.exists_isReglued_of_isDual hd₀ hη₀ hu hd
  have hoff : ∀ y, θ y ≠ 1 → y ∉ range fun p => u₀ (p, 0) := fun y hy hy' =>
    hy ((hd₀.eq_one_iff y).2 hy')
  have hside : ∀ p, ∀ t ≠ 0, θ (u (p, t)) ≠ 1 := fun p t ht h2 => by
    obtain ⟨q, hq⟩ := (hd.eq_one_iff _).1 h2
    exact ht (congrArg Prod.snd (hu.injective hq)).symm
  have hθ : IsOpen {y | θ y ≠ 1} := isOpen_ne_fun hd.continuous continuous_const
  have hkeep : ∀ y, θ y ≠ 1 → KeepsSignAt oY oZ Ψ y := fun y hy =>
    keepsSignAt_of_preservesAt BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hθ.mem_nhds hy) fun y' hy' => h₀.continuousAt y' (hoff y' hy'))
      ((h₀.isLocalDiffeomorphAt y (hoff y hy)).mdifferentiableAt (by simp))
      (h₀.preservesAt y (hoff y hy))
  obtain ⟨p₀⟩ : Nonempty S := inferInstance
  have hφ := h1.homeomorphPreserves s.orientation
    ⟨p₀, -1, by norm_num, hkeep _ (hside _ _ (by norm_num))⟩
    ⟨p₀, 1, by norm_num, hkeep _ (hside _ _ (by norm_num))⟩
  obtain ⟨f, hf, hfP, H, hH0, hH1, hH⟩ := exists_diffeomorph_isotopic s hφ hPf
  have hcl : IsClosed (u '' (univ ×ˢ Icc 0 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image hu.continuous).isClosed
  have hU : ∀ y ∈ {y | θ y ≠ 1} \ u '' (univ ×ˢ Icc 0 1), y ∉ range fun p => u₀ (p, 0) :=
    fun y hy => hoff y hy.1
  obtain ⟨v', Ψ', G, h2, hG, hv0, hvq, -, hΨK⟩ := h1.exists_isSmoothlyReglued hs ho hf hH0 hH1 hH
    (hθ.sdiff hcl) ⟨u (p₀, -1), hside _ _ (by norm_num), fun ⟨q, hq, h⟩ => by
      have := congrArg Prod.snd (hu.injective h)
      have := hq.2.1
      grind⟩ disjoint_sdiff_left
    (fun y hy => (h₀.isLocalDiffeomorphAt y (hU y hy)).contMDiffAt.contMDiffWithinAt)
    (fun y hy => h₀.preservesAt y (hU y hy)) hK
    fun y hy => ⟨hKθ y hy, fun h => disjoint_right.1 huK hy (image_subset_range _ _ h)⟩
  have hv' := hη.comp_symm h1.isOpenEmbedding_target hv0 fun p t => by
    obtain ⟨q, rfl⟩ := (hH (projIcc 0 1 zero_le_one t)).2 p
    exact ⟨_, hvq q t⟩
  obtain ⟨η', h3, h4, h5, -⟩ := exists_isDual h2.isOpenEmbedding_target h2.isLocalDiffeomorph_target
    one_pos
  obtain ⟨h6, -, h7⟩ := h2.isTransverseCurve h4 h5 hd h3 hw.isTransverseCurve hP hfP
  have hw' : IsOddSurface (Ψ' '' w) η' g := ⟨h4, fun z hz => mfderiv_ne_zero hz (h5 z hz),
    s.isOfType.of_homeomorph
      ((h2.isOpenEmbedding_target.isEmbedding.comp (isEmbedding_prodMkLeft 0)).toHomeomorph.trans
        (.setCongr (ext fun z => (h3.eq_one_iff z).symm))), h6, h7 ▸ hw.odd_ncard⟩
  refine ⟨η', _, hw', G, (SameClassOn.comp_symm_of_homotopic hη.continuous hη.norm_eq_one hG).trans
    (hv'.sameClassOn h2.isOpenEmbedding_target h3), hG, fun z hz => ?_, fun y hy => ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := (hη.eq_one_iff z).1 hz
    exact (h3.eq_one_iff _).2 ⟨p, hv0 p 0 le_rfl⟩
  · rw [← hΨK hy, Ψ'.injective.mem_set_image]
    exact ⟨fun h => hKθ y hy ((hd.eq_one_iff y).2 ((h2.apply_mem_iff y).1 ((h3.eq_one_iff _).1 h))),
      .rfl⟩
  · exact h2.joined (A := hw.ungraded oY) (B := hw'.ungraded oZ) (e := fun _ => -1) s.isOfType hg
      rfl rfl ho hf hd h3 (.refl _ _) hP hfP contMDiff_const (fun _ => rfl) (fun _ _ => rfl)
      (.refl _ _) (fun _ => by norm_num)
      (j := ⟨fun p => v' (p, 0), h2.isOpenEmbedding_target.continuous.comp (by fun_prop)⟩)
      (fun _ => rfl) fun ρ _ ε hε => hε

end FurtherProofs.InstantonKnot
