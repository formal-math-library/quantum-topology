/-
The states span the values at graphs of coupons.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.Assembly
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Fused

/-!
# The graphs of coupons as combinations of states

If the values of the invariants at the graphs of coupons with given labels of the edges are
multilinear in the coupons, they are combinations of the values at the states: each coupon is a
combination of the vectors of the basis of its vertex, and every family of these vectors is the
family of coupons of an admissible configuration.

## Main results

* `LatticeConjectures.Skein.exists_config_vertexState`: a configuration with given vectors at the
  vertices.
* `LatticeConjectures.Skein.invariantValue_couponGraph_mem_span`: graphs of coupons are spanned by
  the states.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB FusionTheory RibbonGraphB RibbonSkein Set
open scoped ContDiff Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

variable {M D : Type u} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M}

/-- Every family of vectors at the vertices, with labels of the edges, comes from a configuration
with these labels. -/
theorem exists_config_vertexState {dir : E → D} (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent)
    (m : E → M) (x : ∀ v, ThickGraph.VertexVector T hb hΓ m v) :
    ∃ c : (x : E ⊕ V) → T.SiteBasis Γ x, ThickGraph.configLabel dir c = m ∧
      ∀ v, localConfig Γ dir c v =
        stateConfig Γ dir v (ThickGraph.vertexState T hb hΓ m v (x v)) := by
  have key : ∀ d v, Γ.vert d = v →
      stateLabel Γ dir (ThickGraph.vertexState T hb hΓ m v (x v)) d = m (Γ.edge d) := by
    intro d v hd
    obtain ⟨hrv, hr⟩ := ThickGraph.rootDart_spec hb hΓ v
    obtain ⟨e0, e1, e2⟩ := stateLabel_root hb hΓ hr (ThickGraph.vertexState T hb hΓ m v (x v))
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq (hd.trans hrv.symm) with rfl | rfl | rfl
    · exact e0
    · by_cases ho : dir (Γ.edge (ThickGraph.rootDart hb hΓ v)) = ThickGraph.rootDart hb hΓ v
      · rw [show Γ.rot (ThickGraph.rootDart hb hΓ v) = Γ.firstLeg dir (ThickGraph.rootDart hb hΓ v)
          from (if_pos ho).symm]
        exact e1
      · rw [show Γ.rot (ThickGraph.rootDart hb hΓ v) = Γ.secondLeg dir (ThickGraph.rootDart hb hΓ v)
          from (if_neg ho).symm]
        exact e2
    · by_cases ho : dir (Γ.edge (ThickGraph.rootDart hb hΓ v)) = ThickGraph.rootDart hb hΓ v
      · rw [show Γ.rot (Γ.rot (ThickGraph.rootDart hb hΓ v)) =
          Γ.secondLeg dir (ThickGraph.rootDart hb hΓ v) from (if_pos ho).symm]
        exact e2
      · rw [show Γ.rot (Γ.rot (ThickGraph.rootDart hb hΓ v)) =
          Γ.firstLeg dir (ThickGraph.rootDart hb hΓ v) from (if_neg ho).symm]
        exact e1
  obtain ⟨c, hc⟩ := exists_localConfig_eq hb T.dual_dual
    (fun v => stateConfig Γ dir v (ThickGraph.vertexState T hb hΓ m v (x v))) fun d => by
      simp only [stateConfig, key _ _ rfl, hb.1]
  exact ⟨c, configLabel_eq_of_localConfig hb fun d => by rw [hc]; exact key d _ rfl, hc⟩

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {b : {dir : E → D // Γ.IsBranching dir}}
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {P : Type*}

/-- **Graphs of coupons are spanned by the states** where the values at them are multilinear. -/
theorem invariantValue_couponGraph_mem_span (G : ThickGraph Γ) (L : PlaquetteCurves Γ P)
    (σ : Splittings B θ S) {U : Set (ℝ × ℝ × ℝ)} (m : E → M)
    (hmulti : ∀ f : InManifold C spaceManifoldOrientation → ℂ, IsRegionInvariant ℂ θ U f →
      ∃ Φ : MultilinearMap ℂ
        (fun v => 𝟙_ C ⟶ G.coupColour (G.alongBranching b.1) (fun e => S (m e)) v) ℂ,
        ∀ φ, f (G.couponGraph L.trivalent isSpaceChart_id (subset_univ _) _ _ φ) = Φ φ)
    (φ : ∀ v, 𝟙_ C ⟶ G.coupColour (G.alongBranching b.1) (fun e => S (m e)) v) :
    invariantValue θ U (G.couponGraph L.trivalent isSpaceChart_id (subset_univ _)
        (G.alongBranching b.1) (fun e => S (m e)) φ) ∈
      Submodule.span ℂ (range fun c f => stateValue T b (spaceState G b L σ)
        (Subtype.val f : InManifold C spaceManifoldOrientation → ℂ) c) := by
  classical
  set bas := fun v => G.vertexBasis b.2 L.trivalent σ m v
  have hval : invariantValue θ U (G.couponGraph L.trivalent isSpaceChart_id (subset_univ _) _ _ φ)
      = ∑ x : ∀ v, ThickGraph.VertexVector T b.2 L.trivalent m v,
        (∏ v, (bas v).repr (φ v) (x v)) • invariantValue θ U
          (G.couponGraph L.trivalent isSpaceChart_id (subset_univ _) _ _ fun v => bas v (x v)) := by
    funext f
    obtain ⟨Φ, hΦ⟩ := hmulti f.1 f.2
    simp only [invariantValue, Finset.sum_apply, Pi.smul_apply, hΦ]
    conv_lhs => rw [show φ = fun v => ∑ i, (bas v).repr (φ v) i • bas v i from
      funext fun v => ((bas v).sum_repr (φ v)).symm]
    rw [Φ.map_sum]
    simp only [Φ.map_smul_univ]
  rw [hval]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  obtain ⟨c, hlab, hc⟩ := exists_config_vertexState b.2 L.trivalent m x
  refine ⟨c, funext fun f => ?_⟩
  have hadm : ∀ v, T.IsAdmissibleAt Γ b.1 c v := fun v =>
    (isAdmissibleAt_iff_exists_stateConfig b.2 L.trivalent c v).2 ⟨_, hc v⟩
  simp only [stateValue, if_pos hadm, invariantValue, spaceState,
    ← G.couponGraph_vertexCoupon b.2 L.trivalent σ isSpaceChart_id (subset_univ _) hlab, hc,
    G.vertexCoupon_stateConfig, bas]

/-- Membership of the span of the states gives coefficients independent of the invariant. -/
theorem exists_coef_of_mem_span {G : ThickGraph Γ} {L : PlaquetteCurves Γ P}
    {σ : Splittings B θ S} {U : Set (ℝ × ℝ × ℝ)} {K : InManifold C spaceManifoldOrientation}
    (h : invariantValue θ U K ∈ Submodule.span ℂ (range fun c f =>
      stateValue T b (spaceState G b L σ)
        (Subtype.val f : InManifold C spaceManifoldOrientation → ℂ) c)) :
    ∃ coef : ((x : E ⊕ V) → T.SiteBasis Γ x) → ℂ,
      ∀ f : InManifold C spaceManifoldOrientation → ℂ, IsRegionInvariant ℂ θ U f →
        f K = ∑ c, coef c • stateValue T b (spaceState G b L σ) f c := by
  obtain ⟨coef, hcoef⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h
  refine ⟨coef, fun f hf => ?_⟩
  have := congrFun hcoef ⟨f, hf⟩
  simp only [Finset.sum_apply, Pi.smul_apply, invariantValue] at this
  exact this.symm

end LatticeConjectures.Skein
