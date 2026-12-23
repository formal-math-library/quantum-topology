/-
Monopole homology of closed 3-manifolds that differ by regluing along a surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.MappingTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ReglueExcision
import Canon.Lemmas.FurtherProofs.MonopoleKnot.ChernValue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Laws
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.ChernValueExists
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.TorusBundle.Existence

/-!
# Monopole homology and regluing

A closed 3-manifold is cut along a surface of genus at least two and glued again.  By excision with
a mapping torus the monopole groups of both manifolds in the top degree of the surface are
isomorphic.

## Main results

* `MonopoleKnot.Laws.exists_isHomologySum`: the groups exist.
* `MonopoleKnot.Laws.exists_isMonopoleHomology`: so does the homology of a closure.
* `MonopoleKnot.Laws.exists_isHomologySum_mappingTorus`: that of a mapping torus is `ℤ`.
* `MonopoleKnot.Laws.nonempty_equiv_of_isSmoothlyReglued`: the isomorphism.
-/

open scoped Manifold ContDiff Polynomial DirectSum TensorProduct
open Set Topology MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot (IsSmoothlyReglued IsDual)
open PropertyP (IsCircleMap)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]

/-- The groups exist in each degree that is not zero. -/
theorem Laws.exists_isHomologySum (L : Laws) (o : Manifold.Orientation (𝓡 3) Y) {θ : Y → ℂ}
    {k : ℤ} (hk : k ≠ 0) {A : Set (Manifold.VectorFieldClass (𝓡 3) Y)}
    (hA : ∀ s ∈ A, HasChernValue o s θ k) : ∃ V : ModuleCat.{0} ℤ, IsHomologySum o A V := by
  choose V hV using fun s : A => L.exists_isCheckHomology o hk (hA s s.2)
  exact ⟨.of ℤ (⨁ s : A, V s), V, hV, ⟨.refl ℤ _⟩⟩

/-- The homology of a closure with a connected surface exists. -/
theorem Laws.exists_isMonopoleHomology (L : Laws) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {oM : Manifold.Orientation (𝓡∂ 3) M} {γ : Sutured.SuturedManifold oM}
    {o : Manifold.Orientation (𝓡 3) Y} (C : γ.Closure o) (hC : 2 ≤ C.genus)
    (hR : IsConnected C.surface) : ∃ V : ModuleCat.{0} ℤ, C.IsMonopoleHomology V := by
  simp only [C.isMonopoleHomology_iff, exists_and_left]
  exact ⟨hR, hC, L.exists_isHomologySum o (k := 2 * C.genus - 2) (by omega) fun _ h => h⟩

/-- Nothing is asked of a surface that is empty. -/
theorem structuresWith_one (o : Manifold.Orientation (𝓡 3) Y) (θ : Y → ℂ) (k : ℤ) :
    structuresWith o θ (fun _ => 1) k 0 = {s | HasChernValue o s θ k} := by
  refine inter_eq_left.2 fun s _ => ?_
  simpa using hasChernValue_exp o s (F := fun _ => 0) contMDiff_const

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {oS : Manifold.Orientation (𝓡 2) S} {g : ℕ}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] [T2Space P] [CompactSpace P] [ConnectedSpace P]
  {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
  {oY : Manifold.Orientation (𝓡 3) Y} {oP : Manifold.Orientation (𝓡 3) P}
  {oZ : Manifold.Orientation (𝓡 3) Z}

/-- Excision in the top degree of the surface, without a second surface. -/
theorem Laws.excision_top (L : Laws) (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    {u : S × ℝ → Y} {q : S × ℝ → P} {v v' : S × ℝ → Z} {Φ : Y ⊕ P ≃ Z}
    (h : InstantonKnot.IsCrossGluing oY oP oZ u q v v' Φ) {η : Y → ℂ} {ζ : P → ℂ} {θ : Z → ℂ}
    (hη : IsCircleMap η) (hηu : IsDual η u) (hζ : IsCircleMap ζ) (hζq : IsDual ζ q)
    (hθ : IsCircleMap θ) (hθv : IsDual θ v) {V W U : ModuleCat.{0} ℤ}
    (hV : IsHomologySum oY {s | HasChernValue oY s η (2 * g - 2)} V)
    (hW : IsHomologySum oP {s | HasChernValue oP s ζ (2 * g - 2)} W)
    (hU : IsHomologySum oZ {s | HasChernValue oZ s θ (2 * g - 2)} U) :
    (Nonempty (W ≃ₗ[ℤ] ℤ) → Nonempty (U ≃ₗ[ℤ] V)) ∧
      (Nonempty (U ≃ₗ[ℤ] ℤ) → Nonempty (V ≃ₗ[ℤ] ℤ)) ∧
      (Nontrivial (ℂ ⊗[ℤ] U) → Nontrivial (ℂ ⊗[ℤ] V)) := by
  have h1 : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], IsCircleMap fun _ : N => (1 : ℂ) :=
    ⟨contMDiff_const, fun _ => by simp⟩
  rw [← structuresWith_one] at hV hW hU
  refine L.excision hS hg h hηu hζq hθv hη hζ hθ h1 h1 h1 (fun _ _ => rfl) (fun _ _ => rfl)
    (a := 0) (b := 0) (fun a ha s hs => ?_) (fun a ha s hs => ?_) hV hW (by simpa using hU)
  · have := hasChernValue_exp oY s (F := fun _ => 0) contMDiff_const
    exact absurd (hasChernValue_unique hs.2 (by simpa using this)) ha.ne'
  · have := hasChernValue_exp oP s (F := fun _ => 0) contMDiff_const
    exact absurd (hasChernValue_unique hs.2 (by simpa using this)) ha.ne'

/-- In the top degree of the fibre the group of a mapping torus is `ℤ`. -/
theorem Laws.exists_isHomologySum_mappingTorus (L : Laws) (hS : Surface.IsOfType S g 0 0)
    (hg : 2 ≤ g) {f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} {q : S × ℝ → P}
    (hq : Manifold3.IsMappingTorusMap oS f oP q) {ζ : P → ℂ} (hζ : IsCircleMap ζ)
    (h : ∀ p t, ζ (q (p, t)) = Complex.exp (2 * Real.pi * t * .I)) :
    ∃ W, IsHomologySum oP {s | HasChernValue oP s ζ (2 * g - 2)} W ∧
      Nonempty (W ≃ₗ[ℤ] ℤ) := by
  have : CompactSpace S := hS.compactSpace
  have : T2Space S := hS.t2Space
  have : ConnectedSpace S := hS.connectedSpace
  have hg0 : (2 * g - 2 : ℤ) ≠ 0 := by omega
  have hid : oS.Preserves oS (Diffeomorph.refl (𝓡 2) S ∞) := .id oS
  obtain ⟨N, r, hr⟩ := Manifold3.exists_closedOrientedManifold_isMappingTorus (d := 2) (by simp)
    oS hid
  obtain ⟨a, Ψ, ha, ha', ha0, has, h1, -⟩ :=
    InstantonKnot.exists_isSmoothlyReglued_of_isMappingTorusMap hq hr
  have hf : oS.Preserves oS (f.symm.trans (Diffeomorph.refl (𝓡 2) S ∞)) :=
    hq.preserves_self.diffeomorph_symm
  obtain ⟨N', q', hq'⟩ := Manifold3.exists_closedOrientedManifold_isMappingTorus (d := 2) (by simp)
    oS hf
  have : ConnectedSpace N.carrier :=
    hr.surjective.connectedSpace hr.isLocalDiffeomorph.contMDiff.continuous
  have : ConnectedSpace N'.carrier :=
    hq'.surjective.connectedSpace hq'.isLocalDiffeomorph.contMDiff.continuous
  have hu : (oS.prod Manifold3.realLine).Preserves oP fun p => q (p.1, a p.2) := fun p =>
    (hq.preserves _).comp (InstantonKnot.preserves_stretch hid ha ha' p) (hq.mdifferentiableAt _)
      ((InstantonKnot.isLocalDiffeomorph_stretch (.refl _ _ _) ha ha' p).mdifferentiableAt
        (by simp))
  obtain ⟨b, Φ, hb, hb', hb0, -, hΦ, -⟩ := h1.exists_isCrossGluing hu hq'
  have hm := strictMono_of_deriv_pos ha'
  have hm' := strictMono_of_deriv_pos hb'
  obtain ⟨ζ', hζ', h2⟩ := InstantonKnot.exists_height hq'
  obtain ⟨ρ, hρ, h3⟩ := InstantonKnot.exists_height hr
  have d1 := InstantonKnot.isDual_of_height hq hζ.contMDiff.continuous h
  have d2 := InstantonKnot.isDual_of_height hq' hζ'.continuous h2
  have d3 := InstantonKnot.isDual_of_height hr hρ.continuous h3
  obtain ⟨V, hV⟩ := L.exists_isHomologySum oP hg0 (A := {s | HasChernValue oP s ζ (2 * g - 2)})
    fun _ => id
  obtain ⟨W, hW⟩ := L.exists_isHomologySum N'.orientation hg0
    (A := {s | HasChernValue N'.orientation s ζ' (2 * g - 2)}) fun _ => id
  obtain ⟨U, hU⟩ := L.exists_isHomologySum N.orientation hg0
    (A := {s | HasChernValue N.orientation s ρ (2 * g - 2)}) fun _ => id
  refine ⟨V, hV, (L.excision_top hS hg hΦ hζ
    ((d1.stretch ha.continuous hm ha0).stretch hb.continuous hm' hb0) ⟨hζ', d2.norm_eq_one⟩
    (d2.stretch hb.continuous hm' hb0) ⟨hρ, d3.norm_eq_one⟩
    ((d3.stretch ha.continuous hm ha0).stretch hb.continuous hm' hb0) hV hW hU).2.1 ?_⟩
  refine L.nonempty_equiv_int_of_product N.orientation hS hg ⟨hρ, d3.norm_eq_one⟩
    hr.isLocalDiffeomorph (fun p t => hr.apply_apply_add_one p t) ?_ h3 (V := U) ?_
  · have h4 : (univ ×ˢ Ico (0 : ℝ) 1 : Set (S × ℝ)) = {p | p.2 ∈ Ico (0 : ℝ) (0 + 1)} := by
      ext
      simp
    rw [h4]
    exact ⟨fun _ _ => trivial, hr.isPresentation.injOn_Ico 0,
      (hr.isPresentation.image_Ico 0).superset⟩
  · rwa [structuresWith, inter_self]

/-- **Regluing keeps the monopole groups in the top degree.** -/
theorem Laws.nonempty_equiv_of_isSmoothlyReglued (L : Laws) (hS : Surface.IsOfType S g 0 0)
    (hg : 2 ≤ g) {u : S × ℝ → Y} {v : S × ℝ → Z} {f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} {Ψ : Y ≃ Z}
    (h : IsSmoothlyReglued oY oZ u v f Ψ) (hu : (oS.prod Manifold3.realLine).Preserves oY u)
    (hf : oS.Preserves oS f) {η : Y → ℂ} {θ : Z → ℂ} (hη : IsCircleMap η) (hηu : IsDual η u)
    (hθ : IsCircleMap θ) (hθv : IsDual θ v) {V W : ModuleCat.{0} ℤ}
    (hV : IsHomologySum oY {s | HasChernValue oY s η (2 * g - 2)} V)
    (hW : IsHomologySum oZ {s | HasChernValue oZ s θ (2 * g - 2)} W) :
    Nonempty (V ≃ₗ[ℤ] W) := by
  have : CompactSpace S := hS.compactSpace
  have : T2Space S := hS.t2Space
  have : ConnectedSpace S := hS.connectedSpace
  obtain ⟨M, q, hq⟩ := Manifold3.exists_closedOrientedManifold_isMappingTorus (d := 2) (by simp)
    oS hf
  have : ConnectedSpace M.carrier :=
    hq.surjective.connectedSpace hq.isLocalDiffeomorph.contMDiff.continuous
  obtain ⟨a, Φ, ha, ha', ha0, -, hΦ, -⟩ := h.exists_isCrossGluing hu hq
  have hm := strictMono_of_deriv_pos ha'
  obtain ⟨ζ, hζ, h1⟩ := InstantonKnot.exists_height hq
  have h2 := InstantonKnot.isDual_of_height hq hζ.continuous h1
  obtain ⟨U, h3, h4⟩ := L.exists_isHomologySum_mappingTorus hS hg hq ⟨hζ, h2.norm_eq_one⟩ h1
  exact ((L.excision_top hS hg hΦ hη (hηu.stretch ha.continuous hm ha0) ⟨hζ, h2.norm_eq_one⟩
    (h2.stretch ha.continuous hm ha0) hθ (hθv.stretch ha.continuous hm ha0) hV h3 hW).1 h4).map
      LinearEquiv.symm

end FurtherProofs.MonopoleKnot
