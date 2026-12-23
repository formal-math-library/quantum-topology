/-
The states span the values of the invariants at the graphs in the core.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.CappedStates
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Content

/-!
# The states span

Every graph in the core of a thickened graph has values, for all invariants, that are one
combination of their values at the states: it is fused to one lane along every edge, its coupons
are set upright in the boxes of the vertices, the middle of the lanes is exchanged for caps, and
the capped contents are spanned by the states.

## Main results

* `LatticeConjectures.Skein.exists_coef_stateValue`: the coefficients.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB FusionTheory RibbonGraphB RibbonDiagramB
  RibbonSkein Set
open scoped ContDiff Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

variable {M D : Type u} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D] {V E F : Type*}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} {b : {dir : E → D // Γ.IsBranching dir}}
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {P : Type*}

/-- **The states span the values at the graphs in the core.** -/
theorem exists_coef_stateValue (hC : TensorCat.IsPremodular ℂ θ)
    (hsurj : ∀ X : C, Simple X → ∃ a, Nonempty (X ≅ S a)) (G : ThickGraph Γ)
    (L : PlaquetteCurves Γ P) (σ : Splittings B θ S)
    (K : InManifold C spaceManifoldOrientation) (hK : K.support ⊆ G.core) :
    ∃ coef : ((x : E ⊕ V) → T.SiteBasis Γ x) → ℂ,
      ∀ f : InManifold C spaceManifoldOrientation → ℂ, IsRegionInvariant ℂ θ G.core f →
        f K = ∑ c, coef c • stateValue T b (spaceState G b L σ) f c := by
  classical
  refine exists_coef_of_mem_span ((Submodule.span_le.2 ?_)
    (invariantValue_mem_span_singleLanes G hC hsurj (G.alongBranching b.1) hK))
  rintro x ⟨T₀, S₀, m, hshape₀, hlanes₀, hlow, rfl⟩
  obtain ⟨W, T₁, S₁, hiso, hshape, hW, hlanes, hsub, hupr⟩ := exists_upright hshape₀ hlanes₀ hlow
  obtain ⟨Q, hQ, hQ'⟩ := exists_bandProfile
    [(-1 / 24, 25 / 512), (1 / 6, 7 / 128), (11 / 12, 121 / 128), (25 / 24, 487 / 512)]
    (by norm_num) (by simp; norm_num) (n := 1) (u := fun _ => 0) (Subsingleton.strictAnti _)
    fun _ => by norm_num
  have hQ0 : Q.across (1 / 2) = 0 := by simpa [laneY] using hQ' 0
  have hmaps : MapsTo Q.along (Icc (-(1 / 24)) (1 + 1 / 24)) (Ioo (3 / 64) (61 / 64)) := by
    intro h hh
    have hmono := (strictMono_of_deriv_pos Q.deriv_along_pos).monotone
    have h1 := hmono (show (-1 / 24 : ℝ) ≤ h by linarith [hh.1])
    have h2 := hmono (show h ≤ (25 / 24 : ℝ) by linarith [hh.2])
    rw [hQ (-1 / 24, 25 / 512) (by simp)] at h1
    rw [hQ (25 / 24, 487 / 512) (by simp)] at h2
    dsimp only at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hlo : Q.along (1 / 6) = 7 / 128 := hQ (1 / 6, 7 / 128) (by simp)
  have hhi : Q.along (11 / 12) = 121 / 128 := hQ (11 / 12, 121 / 128) (by simp)
  obtain ⟨T₂, S₂, hS₂, hfig₂, hval⟩ := exists_capExchange G (θ := θ) hC.2
    (c := fun e => (S (m e), G.alongBranching b.1 e)) hQ0 hlo hhi (η := 1 / 24) (by norm_num)
    hshape fun e => hlanes.straight e Q _ hQ0 (hmaps.mono Subset.rfl Ioo_subset_Icc_self)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ∀ v, Diagram (Boundary.empty : Boundary C)
      (boundary (G.vertexRow (G.alongBranching b.1) (fun e => S (m e)) v)),
      ⨆ v, (Λ v).figure.map ((W v).contentBox G v) = outerFigure G S₁ :=
    exists_contentDiagrams L.trivalent hlanes hW hsub hupr
  have hT₁ : invariantValue θ G.core T₀ = invariantValue θ G.core T₂ := by
    rw [hval]
    funext f
    exact f.2.map_isotopic hiso
  rw [SetLike.mem_coe, hT₁]
  refine invariantValue_cappedFigure_mem_span hC.2 G L σ m (W := W) (Q := Q)
    ⟨fun v => (hW v).1, fun v => (hW v).2.1, fun v => (hW v).2.2.1, fun v => (hW v).2.2.2,
      hQ0, hlo, hhi⟩ (η := 1 / 24) (by norm_num) hmaps Λ ?_
  rw [hS₂.figure_eq, hfig₂, ← hΛ]
  rfl

end LatticeConjectures.Skein
