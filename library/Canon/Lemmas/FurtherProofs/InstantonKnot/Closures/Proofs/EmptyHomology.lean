/-
Sutured instanton homology of the empty sutured manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.MarkedTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.EmptyClosure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.JoinedClosures
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Moves

/-!
# The empty sutured manifold

The closures of the empty sutured manifold are mapping tori of surfaces.  They have odd curves, and
by regluing their top summand is that of a product, a line.

## Main results

* `InstantonKnot.exists_meetsOddly_of_isEmpty`: odd curves exist.
* `InstantonKnot.finrank_suturedHomology_of_isEmpty`: the homology is a line.
-/

open scoped Manifold ContDiff
open Set Module Sutured
open InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The grading by the empty surface is trivial. -/
theorem doubledEigenPart_mu_neg_one_eq (L : Laws) {A : Marked}
    {a : FloerData A.orientation A.curve} (d : OrientationData a) (V : Submodule ℂ d.homology) :
    doubledEigenPart V (d.muOfMap fun _ => -1) 0 = V := by
  have h : d.muOfMap (fun _ => -1) = 0 := by
    have h1 := (L.isAdditive_mu d).exp (f := fun _ => Real.pi) contMDiff_const
    simpa only [Complex.exp_pi_mul_I] using h1
  rw [doubledEigenPart, h, inf_eq_left]
  exact fun x _ => (End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp⟩

section Product

variable {S N Y : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oS : Manifold.Orientation (𝓡 2) S} {oN : Manifold.Orientation (𝓡 3) N}
  {oY : Manifold.Orientation (𝓡 3) Y} {ζ : N → ℂ} {η : Y → ℂ}

/-- The mapping torus of the identity is a product. -/
theorem isProduct_of_isMappingTorusMap {r : S × ℝ → N}
    (hr : Manifold3.IsMappingTorusMap oS (.refl (𝓡 2) S ∞) oN r)
    (h : ∀ p t, ζ (r (p, t)) = Complex.exp (2 * Real.pi * t * .I)) : IsProduct S ζ := by
  refine ⟨r, hr.isLocalDiffeomorph, fun p t => hr.apply_apply_add_one p t, ?_, h⟩
  convert hr.isPresentation.bijOn_Ico 0 using 1
  ext p
  simp

/-- Mapping tori of one surface differ by regluing. -/
theorem exists_areReglued_of_isMappingTorusMap {g : ℕ} (s : Surface.ClosedOriented S g)
    {f f' : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} {q : S × ℝ → Y} {r : S × ℝ → N}
    (hq : Manifold3.IsMappingTorusMap s.orientation f oY q)
    (hr : Manifold3.IsMappingTorusMap s.orientation f' oN r) (hη : Continuous η)
    (hηq : ∀ p t, η (q (p, t)) = Complex.exp (2 * Real.pi * t * .I)) (hζ : Continuous ζ)
    (hζr : ∀ p t, ζ (r (p, t)) = Complex.exp (2 * Real.pi * t * .I)) :
    ∃ Ψ : Y ≃ N, AreReglued oY oN g η ζ Ψ := by
  have := s.isOfType.compactSpace
  obtain ⟨a, Ψ, ha, ha', ha0, -, h1, -⟩ := exists_isSmoothlyReglued_of_isMappingTorusMap hq hr
  have hm := strictMono_of_deriv_pos ha'
  have hu : (s.orientation.prod Manifold3.realLine).Preserves oY fun p => q (p.1, a p.2) :=
    fun p => (hq.preserves _).comp
      (preserves_stretch (.id s.orientation) (f := .refl _ _ _) ha ha' p) (hq.mdifferentiableAt _)
      ((isLocalDiffeomorph_stretch (.refl _ _ _) ha ha' p).mdifferentiableAt (by simp))
  have hf : s.orientation.Preserves s.orientation (f.symm.trans f') := fun p =>
    (hr.preserves_self _).comp (hq.preserves_self.diffeomorph_symm p)
      (f'.mdifferentiable (by simp) _) (f.symm.mdifferentiable (by simp) p)
  exact ⟨Ψ, S, inferInstance, inferInstance, inferInstance, s, _, _, _, hu, hf, h1,
    (isDual_of_height hq hη hηq).stretch ha.continuous hm ha0,
    (isDual_of_height hr hζ hζr).stretch ha.continuous hm ha0⟩

end Product

variable {M Y : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {oY : Manifold.Orientation (𝓡 3) Y}
  [IsEmpty M]

/-- **Odd curves exist** in the closures of the empty manifold. -/
theorem exists_meetsOddly_of_isEmpty (hγ : γ.IsBalanced) (C : γ.Closure oY) :
    ∃ w, MeetsOddly C.fibreSurface w := by
  obtain ⟨S, _, _, _, g, s, f, p₀, q, ζ, hg, hp₀, hq, hζ, hζq, hs⟩ :=
    exists_isMappingTorusMap_closure C
  exact exists_meetsOddly_of_isOddSurface hγ C (isOddSurface_of_isMappingTorusMap (e := fun _ => 1)
    (P := {p₀}) s.isOfType hq (finite_singleton p₀) (by simp) (by simpa) (.inl rfl) hζ.contMDiff
    hζq) hg hs

/-- **The homology of the empty manifold is a line.** -/
theorem finrank_suturedHomology_of_isEmpty (L : Laws) (hγ : γ.IsBalanced) (C : γ.Closure oY)
    (hg : 0 < C.genus) {w : Set Y} (hw : MeetsOddly C.fibreSurface w) {a : FloerData oY w}
    (d : OrientationData a) : finrank ℂ ↥(d.suturedHomology C.fibreSurface) = 1 := by
  have := connectedSpace_of_isBalanced C hγ
  obtain ⟨S, _, _, _, g, s, f, p₀, q, ζ, hgC, hp₀, hq, hζ, hζq, hs⟩ :=
    exists_isMappingTorusMap_closure C
  have := s.isOfType.t2Space
  have := s.isOfType.compactSpace
  have := s.isOfType.connectedSpace
  have hg0 : 0 < g := by omega
  have h1 := isOddSurface_of_isMappingTorusMap (e := fun _ => 1) (P := {p₀}) s.isOfType hq
    (finite_singleton p₀) (by simp) (by simpa) (.inl rfl) hζ.contMDiff hζq
  obtain ⟨g', hg', ht⟩ := exists_isOfType_dual hγ C
  obtain rfl : g = g' := by exact_mod_cast hgC.trans hg'.symm
  obtain ⟨h2, he⟩ := exists_isOddSurface_closure C hw hgC ht
  obtain ⟨κ, h3, hj⟩ := h2.exists_joined_of_sameClassOn oY hζ h1.mfderiv_ne_zero h1.isOfType hs.symm
  -- the product
  have hid : s.orientation.Preserves s.orientation (Diffeomorph.refl (𝓡 2) S ∞) := .id _
  obtain ⟨N, r, hr⟩ := Manifold3.exists_closedOrientedManifold_isMappingTorus (d := 2) (by simp)
    s.orientation hid
  obtain ⟨ρ, hρ, hρr⟩ := exists_height hr
  have : ConnectedSpace N.carrier :=
    hr.surjective.connectedSpace hr.isLocalDiffeomorph.contMDiff.continuous
  have h4 := isOddSurface_of_isMappingTorusMap (e := fun _ => 1) (P := {p₀}) s.isOfType hr
    (finite_singleton p₀) (by simp) (by simp) (.inl rfl) hρ hρr
  obtain ⟨Ψ, h5⟩ := exists_areReglued_of_isMappingTorusMap s hq hr hζ.contMDiff.continuous hζq
    hρ.continuous hρr
  obtain ⟨ρ', κ', h6, -, hρ', -, -, -, hj'⟩ :=
    h5.exists_joined hg0 h3 isClosed_empty fun _ h => h.elim
  obtain ⟨κ'', h7, hj''⟩ := h6.exists_joined_of_sameClassOn N.orientation h4.toIsCircleMap
    h4.mfderiv_ne_zero h4.isOfType hρ'
  have h8 : (Marked.ofClosure C hw isCircleMap_neg_one).HasSameSummands
      (h7.ungraded N.orientation) L :=
    Marked.Joined.hasSameSummands L (he ▸ (hj.trans _ _ _ hj').trans _ _ _ hj'')
  obtain ⟨b, ⟨d'⟩⟩ := L.exists_data (h7.ungraded N.orientation)
  obtain ⟨e⟩ := h8.nonempty_equiv d d' 0
  have h9 := L.finrank_topEigenspace (A := h7.ungraded N.orientation) hg0 h7
    (isProduct_of_isMappingTorusMap hr hρr) d'
  have h10 := e.finrank_eq
  have h11 := doubledEigenPart_mu_neg_one_eq L d' (topEigenspace (d'.muOfMap ρ) d'.muPoint g)
  rw [← doubledEigenPart_mu_neg_one hw L d, d.suturedHomology_closure hw, ← h9, ← h11]
  exact h10

end FurtherProofs.InstantonKnot
