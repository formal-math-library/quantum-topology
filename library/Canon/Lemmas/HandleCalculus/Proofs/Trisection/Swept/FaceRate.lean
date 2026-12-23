/-
Rates at the faces of a trisection read in the models of the pieces.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Glued.PieceHeight
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Patching.Walls

/-!
# Rates at the faces

At a point of a face off the surface a function which is not positive on one of the two pieces and
vanishes regularly at the point has the rate of the height of the model of that piece, up to a
positive factor; so the side to which a vector crosses a face can be read in either model.  At a
point of the surface the height reads in a corner chart as a negative multiple of the coordinate
normal to the boundary.

## Main results

* `HandleCalculus.Trisect.exists_pos_rate`: rates at a face.
* `HandleCalculus.Trisect.exists_corner_rate`: the rate of the height at the surface.
* `HandleCalculus.Trisect.finite_critical_of_injective`: finitely many non-degenerate points.
* `HandleCalculus.Trisect.exists_field_of_disjoint`: a field given on disjoint open sets.
-/

noncomputable section

open Set Filter Function Topology Canon
open scoped Manifold ContDiff

namespace HandleCalculus.Trisect

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A compact set has only finitely many points at which a smooth function is critical and
non-degenerate, if all its critical points there are. -/
theorem finite_critical_of_injective {h : E4 → ℝ} (hh : ContDiff ℝ ∞ h) {K : Set E4}
    (hK : IsCompact K)
    (hnd : ∀ q ∈ K, fderiv ℝ h q = 0 → Injective (fderiv ℝ (fderiv ℝ h) q)) :
    {q | q ∈ K ∧ fderiv ℝ h q = 0}.Finite := by
  have hd : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by simp)
  set S := {q | q ∈ K ∧ fderiv ℝ h q = 0}
  have hS : IsCompact S := hK.inter_right (isClosed_eq hd continuous_const)
  have key : ∀ q ∈ S, ∀ᶠ z in 𝓝 q, z ∈ S → z = q := fun q hq => by
    obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith
      (fderiv ℝ (fderiv ℝ h) q).toLinearMap (LinearMap.ker_eq_bot.2 (hnd q hq.1 hq.2))
    have := ((hh.fderiv_right (m := ∞) (by simp)).differentiable (by simp) q).hasFDerivAt
      |>.eventually_ne (c := (0 : E4 →L[ℝ] ℝ)) ⟨C, hC⟩
    rw [eventually_nhdsWithin_iff] at this
    exact this.mono fun z hz hzS => by_contra fun hne => hz hne hzS.2
  obtain ⟨t, ht, hcov⟩ := hS.elim_nhds_subcover (fun q => {z | z ∈ S → z = q}) key
  refine t.finite_toSet.subset fun q hq => ?_
  obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (hcov hq)
  exact hqx hq ▸ hx

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]

omit [T2Space M] in
/-- Fields given on disjoint open sets make one field on their union. -/
theorem exists_field_of_disjoint {ι : Type*} {O : ι → Set M} (hO : ∀ j, IsOpen (O j))
    (hdis : Pairwise fun i j => Disjoint (O i) (O j)) {V : ι → (y : M) → TangentSpace (𝓡 4) y}
    (hV : ∀ j, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y, V j y⟩ : TangentBundle (𝓡 4) M)) (O j)) :
    ∃ X : (y : M) → TangentSpace (𝓡 4) y, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun y => (⟨y, X y⟩ : TangentBundle (𝓡 4) M)) (⋃ j, O j) ∧
      ∀ j, ∀ y ∈ O j, X y = V j y := by
  classical
  refine ⟨fun y => if h : ∃ j, y ∈ O j then V h.choose y else 0, fun y hy => ?_, fun j y hy => ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    refine ((((hV j) y hj).contMDiffAt ((hO j).mem_nhds hj)).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [(hO j).mem_nhds hj] with z hz
    have hex : ∃ i, z ∈ O i := ⟨j, hz⟩
    have e : hex.choose = j := by_contra fun hne => disjoint_left.1 (hdis hne) hex.choose_spec hz
    simp only [dif_pos hex, e]
  · have hex : ∃ i, y ∈ O i := ⟨j, hy⟩
    have e : hex.choose = j := by_contra fun hne => disjoint_left.1 (hdis hne) hex.choose_spec hy
    simp only [dif_pos hex, e]

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- A function not positive on the model near a boundary point at which it vanishes has there the
rate of the height, up to a positive factor, read through a map which is regular there. -/
theorem exists_pos_rate {k : ℕ} {f : E4 → M} {G : M → ℝ} (hG : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G)
    {q : E4} (hq : Model.height k q = 0) (hl : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f q)
    (hle : ∀ z ∈ Trisection.model k, G (f z) ≤ 0) (h0 : G (f q) = 0)
    (hne : differential (𝓡 4) 𝓘(ℝ, ℝ) G (f q) ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ w, differential (𝓡 4) 𝓘(ℝ, ℝ) G (f q) (mfderiv (𝓡 4) (𝓡 4) f q w) =
      μ * fderiv ℝ (Model.height k) q w := by
  have hf := hl.contMDiffAt.mdifferentiableAt (by simp)
  have hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) G (f q) := hG.mdifferentiableAt (by simp)
  have hd : ∀ w, fderiv ℝ (G ∘ f) q w =
      differential (𝓡 4) 𝓘(ℝ, ℝ) G (f q) (mfderiv (𝓡 4) (𝓡 4) f q w) := fun w =>
    fderiv_comp_apply_differential hg hf w
  obtain ⟨μ, hμ, h⟩ := exists_pos_smul_fderiv_height hq (G := G ∘ f)
    (mdifferentiableAt_iff_differentiableAt.1 (hg.comp q hf)) h0
    (Eventually.of_forall fun z hz => hle z hz) fun e => hne (ContinuousLinearMap.ext fun v => by
      obtain ⟨w, hw⟩ := (hl.mfderivToContinuousLinearEquiv (by simp)).surjective v
      have hw' : mfderiv (𝓡 4) (𝓡 4) f q w = v := hw
      have := hd w
      rw [e, hw'] at this
      exact this.symm)
  exact ⟨μ, hμ, fun w => (hd w).symm.trans (h w)⟩

omit [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- In a chart of the model at a boundary point in which it is a half space the height is a
negative multiple of the normal coordinate, to first order. -/
theorem exists_corner_rate {k : ℕ} {a : E4 → E4} (ha : IsOpenEmbedding a)
    (hal : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a)
    (hpre : a ⁻¹' Trisection.model k = {x : E4 | 0 ≤ x 3}) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ v, fderiv ℝ (Model.height k ∘ a) 0 v = -(μ * v 3) := by
  set G := Model.height k ∘ a
  have hs : ContDiff ℝ ∞ G := (Model.contDiff_height k).comp hal.contMDiff.contDiff
  have hGd : DifferentiableAt ℝ G 0 := hs.differentiable (by simp) 0
  have hzero : ∀ x : E4, x 3 = 0 → G x = 0 := fun x hx => by
    have hfr : a x ∈ frontier (Trisection.model k) := by
      rw [← mem_preimage, ha.isOpenMap.preimage_frontier_eq_frontier_preimage ha.continuous, hpre,
        (show IsClosed {x : E4 | 0 ≤ x 3} from
          isClosed_le continuous_const (EuclideanSpace.proj (3 : Fin 4)).continuous).frontier_eq]
      refine ⟨hx.ge, fun hi => ?_⟩
      rw [mem_interior_iff_mem_nhds] at hi
      have ht : Tendsto (fun t : ℝ => x + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) (𝓝[<] 0)
          (𝓝 x) :=
        ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 x
          (by simp)).mono_left nhdsWithin_le_nhds
      obtain ⟨t, htm, ht0⟩ := ((ht.eventually hi).and self_mem_nhdsWithin).exists
      have : 0 ≤ t := by simpa [hx] using htm
      exact absurd ht0 (not_lt.2 this)
    rwa [Model.frontier_model] at hfr
  have hline : ∀ v : E4, v 3 = 0 → fderiv ℝ G 0 v = 0 := fun v hv =>
    (hGd.hasFDerivAt.hasLineDerivAt v).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun t => hzero _ (by simp [hv])))
  set e₃ : E4 := EuclideanSpace.single 3 1
  have hle : fderiv ℝ G 0 e₃ ≤ 0 := by
    have := nonneg_of_eventually_nonneg_line hGd.neg (show -G 0 = 0 by rw [hzero 0 rfl, neg_zero])
      (v := e₃) <|
      eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => by
        have h3 : a (0 + t • e₃) ∈ Trisection.model k := by
          rw [← mem_preimage, hpre]
          simp [e₃, ht.le]
        simpa [G] using Model.mem_model_iff.1 h3
    rw [fderiv_neg] at this
    simpa using this
  have hdec : ∀ v, fderiv ℝ G 0 v = v 3 * fderiv ℝ G 0 e₃ := fun v => by
    conv_lhs => rw [show v = (v - v 3 • e₃) + v 3 • e₃ by abel]
    rw [map_add, map_smul, hline _ (by simp [e₃]), zero_add, smul_eq_mul]
  refine ⟨-fderiv ℝ G 0 e₃, neg_pos.2 (hle.lt_of_ne fun h0 => ?_), fun v => by rw [hdec v]; ring⟩
  refine Model.fderiv_height_ne_zero (k := k) (hzero 0 rfl) (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨w, rfl⟩ := (hal 0).mfderivToContinuousLinearEquiv (by simp)
    |>.surjective v
  have hc := fderiv_comp (0 : E4) ((Model.contDiff_height k).differentiable (by simp) (a 0))
    (hal.contMDiff.contDiff.differentiable (by simp) 0)
  have := hdec w
  rw [h0, mul_zero, show G = Model.height k ∘ a from rfl, hc] at this
  show fderiv ℝ (Model.height k) (a 0) (mfderiv (𝓡 4) (𝓡 4) a 0 w) = 0
  rw [mfderiv_eq_fderiv]
  exact this

end HandleCalculus.Trisect

end
