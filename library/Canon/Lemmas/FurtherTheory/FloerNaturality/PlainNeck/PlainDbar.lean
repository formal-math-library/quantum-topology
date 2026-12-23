/-
The sum in the torus is nearly holomorphic for the split path of a long neck.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathDbar

/-!
# The sum in the torus for the split path

The split path of a long neck is the complex structure where a point is in the fixed disc and a
product with that of the torus elsewhere.  So the sum in the torus fails to be holomorphic only by
the derivative of the pinch in the annulus of the cut-off, which is of the order of `l / r ^ 2` for
a cut-off of any radius `r`, and the square of its `∂̄` is a small multiple of the area.

## Main results

* `FurtherTheory.FloerNaturality.le_metricSize_of_annulus`: the size of the metric in the annulus.
* `FurtherTheory.FloerNaturality.neckBasePath_dbar_le`: the bound.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {c c₀ : BoundaryCoordinates X 1} {l r B : ℝ} {β : ℂ → ℝ}

/-- A metric of the model that is that of the surface outside the shrunk disc of radius two is
bounded below by the coordinate between the radii `4 l` and two. -/
theorem le_metricSize_of_annulus (hc : IsShrunkCoordinate c c₀ l)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : X => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g)
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
    (hold : ∀ x ∉ (c.coord 0).symm '' ball 0 2, ∀ v w : ℂ,
      g'.inner (oldMap c x) (planeDeriv (oldMap c) x v) (planeDeriv (oldMap c) x w) =
        g.inner x v w)
    {μ : ℝ} (hμ : ∀ ζ ∈ closedBall (0 : ℂ) 2, μ ≤
      g.inner ((c₀.coord 0).symm ζ) (planeDeriv (c₀.coord 0).symm ζ 1)
        (planeDeriv (c₀.coord 0).symm ζ 1))
    {x : X} (hx₀ : x ∈ (c₀.coord 0).source) (hlx : 4 * l ≤ ‖c₀.coord 0 x‖)
    (hx2 : ‖c₀.coord 0 x‖ ≤ 2) (v : ℂ) :
    μ * ‖planeDeriv (c₀.coord 0) x v‖ ^ 2 ≤
      g'.inner (oldMap c x) (planeDeriv (oldMap c) x v) (planeDeriv (oldMap c) x v) := by
  have hx : x ∉ (c.coord 0).symm '' ball 0 2 := by
    rintro ⟨w, hw, rfl⟩
    have hwt : w ∈ (c.coord 0).target := hc.target ▸ ball_subset_ball (by norm_num) hw
    rw [hc.coord_eq _ ((c.coord 0).map_target hwt), (c.coord 0).right_inv hwt, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hc.pos.le] at hlx
    nlinarith [mem_ball_zero_iff.1 hw, hc.pos]
  have hζt : c₀.coord 0 x ∈ (c₀.coord 0).target := (c₀.coord 0).map_source hx₀
  obtain ⟨-, hD, hinv⟩ := biholomorphism_derivative (c₀.coord 0)
    (contMDiffOn_of_mem_maximalAtlas (c₀.coord_mem 0))
    (contMDiffOn_symm_of_mem_maximalAtlas (c₀.coord_mem 0))
  set a := planeDeriv (c₀.coord 0) x v
  set D := planeDeriv (c₀.coord 0).symm (c₀.coord 0 x)
  have hD11 := hμ _ (mem_closedBall_zero_iff.2 hx2)
  rw [(c₀.coord 0).left_inv hx₀] at hD11
  rw [hold x hx, show v = D a from (hinv x hx₀ v).symm]
  let G : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := g.inner x
  have hval := invariantForm_apply (B := G.bilinearComp D D) (fun a b => g.symm _ _ _)
    (fun a b => (congrArg₂ (fun z z' => G z z') ((hD _ hζt).2 a) ((hD _ hζt).2 b)).trans
      (hg _ _ _)) a a
  rw [real_inner_self_eq_norm_sq] at hval
  exact (mul_le_mul_of_nonneg_right hD11 (sq_nonneg _)).trans_eq hval.symm

variable [Nonempty X] {d : ℕ}

/-- **The sum in the torus is nearly holomorphic** for the split path: the square of its `∂̄` on a
lift of the path is at most a multiple of `(l / r ^ 2) ^ 2` times the area. -/
theorem neckBasePath_dbar_le (hc : IsShrunkCoordinate c c₀ l) (hβ : IsNeckCutoff β B r)
    (hlr : 4 * l ≤ r) {χ : AngleTorus → ℝ}
    {J : ℝ → ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace X d,
      (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → ∀ v : Fin d → ℂ, J s x v = Complex.I • v)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g) {μ : ℝ} (hμ : 0 < μ)
    (hneck : ∀ x ∈ (oldMap c).source, x ∈ (c₀.coord 0).source → r ≤ ‖c₀.coord 0 x‖ →
      ‖c₀.coord 0 x‖ ≤ 2 * r → ∀ v : ℂ, μ * ‖planeDeriv (c₀.coord 0) x v‖ ^ 2 ≤
        g.inner (oldMap c x) (planeDeriv (oldMap c) x v) (planeDeriv (oldMap c) x v))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : Fin (d + 1) → ModelSurface c}
    {v w : Fin (d + 1) → ℂ} (hp : Function.Injective p)
    (hw : neckBasePath c χ J s (SymmetricProductSpace.mk p) (mkDeriv p v) = mkDeriv p w)
    (harea : 0 ≤ factorArea g p v w) :
    ‖∑ k, torusDeriv (pinchMap c (neckFunction c₀ β l)) (p k) (v k) +
        Complex.I * ∑ k, torusDeriv (pinchMap c (neckFunction c₀ β l)) (p k) (w k)‖ ^ 2 ≤
      (d + 1) * (4 * ((B + 1) * (l / r ^ 2)) ^ 2 / μ) * factorArea g p v w := by
  set π' := pinchMap c (neckFunction c₀ β l) with hπ'
  set η := (B + 1) * (l / r ^ 2) with hη
  let G : ModelSurface c → (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := fun x => g.inner x
  let T : ModelSurface c → ℂ → ℂ → ℂ := fun x a b =>
    torusDeriv π' x a + Complex.I * torusDeriv π' x b
  have hnn : ∀ x (a : ℂ), 0 ≤ G x a a := fun x a => inner_self_nonneg_of_metric g x a
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  show ‖∑ k, T (p k) (v k) (w k)‖ ^ 2 ≤ _
  have hT0 : ∀ {x : X}, x ∈ (oldMap c).source → (x ∈ (c₀.coord 0).source →
      2 * r < ‖c₀.coord 0 x‖) → ∀ a b, T (oldMap c x) a b = 0 := fun hx hx' a b => by
    simp [T, hπ', hc.torusDeriv_pinchMap_oldMap_eq_zero hβ hlr hx hx']
  have hTI : ∀ {z : ModelSurface c}, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) π' z →
      ∀ a, T z a (Complex.I * a) = 0 := fun hz a => by
    simp only [T, torusDeriv_mul_I hz, ← mul_assoc, Complex.I_mul_I]
    ring
  have hTold : ∀ {x : X}, x ∈ (oldMap c).source → x ∈ (c₀.coord 0).source →
      r ≤ ‖c₀.coord 0 x‖ → ∀ a b, ‖T (oldMap c x) (planeDeriv (oldMap c) x a)
        (planeDeriv (oldMap c) x b)‖ ≤
        η * (‖planeDeriv (c₀.coord 0) x a‖ + ‖planeDeriv (c₀.coord 0) x b‖) := by
    intro x hx hx₀ hrx a b
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, mul_add]
    exact add_le_add
      (hc.norm_torusDeriv_pinchMap_oldMap_le hβ hlr hx hx₀ hrx a)
      (hc.norm_torusDeriv_pinchMap_oldMap_le hβ hlr hx hx₀ hrx b)
  obtain ⟨hf, hf'⟩ := contMDiffOn_oldPiece c
  -- where the path is `i`
  have hI : neckBasePath c χ J s (SymmetricProductSpace.mk p) (mkDeriv p v) =
      Complex.I • mkDeriv p v → ‖∑ k, T (p k) (v k) (w k)‖ ^ 2 ≤
        (d + 1) * (4 * η ^ 2 / μ) * factorArea g p v w := by
    intro hI
    rw [hI, ← mkDeriv_smul_I] at hw
    obtain rfl := (bijective_mkDeriv hp).1 hw
    have hk : ∀ k, ‖T (p k) (v k) (Complex.I * v k)‖ ^ 2 ≤
        4 * η ^ 2 / μ * G (p k) (v k) (v k) := by
      intro k
      by_cases hann : ∃ a ∈ (oldMap c).source, oldMap c a = p k ∧ a ∈ (c₀.coord 0).source ∧
          r ≤ ‖c₀.coord 0 a‖ ∧ ‖c₀.coord 0 a‖ ≤ 2 * r
      swap
      · rw [hTI (hc.eventually_mdifferentiableAt_pinchMap hβ hlr
          fun a ha hak ha₀ => ?_).self_of_nhds, norm_zero, zero_pow two_ne_zero]
        · exact mul_nonneg (by positivity) (hnn _ _)
        · by_contra hcon
          push Not at hcon
          exact hann ⟨a, ha, hak, ha₀, hcon⟩
      obtain ⟨a, ha, hak, ha₀, hra, har⟩ := hann
      have hid : ∀ z : ℂ, planeDeriv (oldMap c) a z = z := fun z => by
        rw [planeDeriv_oldMap c ha]; rfl
      have hcI : planeDeriv (c₀.coord 0) a (Complex.I * v k) =
          Complex.I * planeDeriv (c₀.coord 0) a (v k) :=
        mfderiv_mul_I (c₀.coord 0) (contMDiffOn_of_mem_maximalAtlas (c₀.coord_mem 0)) ha₀ _
      have h2 := hTold ha ha₀ hra (v k) (Complex.I * v k)
      rw [hid, hid, hcI, norm_mul, Complex.norm_I, one_mul] at h2
      have h3 := hneck a ha ha₀ hra har (v k)
      rw [hid] at h3
      rw [← hak]
      refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h3 (by positivity))
      field_simp
      ring
    have hsum : (∑ k, ‖T (p k) (v k) (Complex.I * v k)‖) ^ 2 ≤
        (d + 1) * (4 * η ^ 2 / μ * ∑ k, G (p k) (v k) (v k)) := by
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      rw [Finset.card_univ, Fintype.card_fin, Finset.mul_sum (Finset.univ) _ (4 * η ^ 2 / μ)]
      push_cast
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hk k) (by positivity)
    have harea' : ∑ k, G (p k) (v k) (v k) = factorArea g p v (Complex.I • v) :=
      Finset.sum_congr rfl fun k _ => (hg _ _ _).symm
    rw [← harea', mul_assoc]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hsum
  set Φ := splitChart (d := d) (oldPiece c) (isOpen_torusBand c)
    (disjoint_oldPiece_torusBand c)
  by_cases hy : SymmetricProductSpace.mk p ∈ Φ.target
  swap
  · exact hI (splitPath_apply_of_eq _ _ _ hf hf' (fun hy' => absurd hy' hy) _)
  obtain ⟨⟨x, b⟩, hxb, hxp⟩ :
      ∃ z ∈ Φ.source, Φ z = SymmetricProductSpace.mk p :=
    ⟨_, Φ.map_target hy, Φ.right_inv hy⟩
  obtain ⟨ρ, rfl⟩ := mk_surjective x
  obtain ⟨hρs, hb⟩ := (mem_splitChart_source _ _ _).1 hxb
  have hρk : ∀ k, ρ k ∈ (oldPiece c).source := fun k => hρs _ (mem_points_mk.2 ⟨k, rfl⟩)
  set p' : Fin (d + 1) → ModelSurface c := Fin.cons b fun k => oldPiece c (ρ k) with hp'
  have hpp : SymmetricProductSpace.mk p' =
      (SymmetricProductSpace.mk p : SymmetricProductSpace (ModelSurface c) (d + 1)) := by
    rw [← hxp]
    show _ = appendPoint (SymmetricProductSpace.map (oldPiece c) (SymmetricProductSpace.mk ρ), b)
    rw [map_mk, appendPoint_mk]
    rfl
  by_cases hin : ∃ k, ρ k ∈ (c₀.coord 0).source
  · obtain ⟨k, hk⟩ := hin
    refine hI (neckBasePath_eq_I hJI hs (oldPiece_source_subset c (hρk k)) hk ?_
      (disjoint_left.1 (disjoint_oldPiece_torusBand c) ((oldPiece c).map_source (hρk k))) _)
    rw [← hpp]
    exact mem_points_mk.2 ⟨k.succ, rfl⟩
  push Not at hin
  -- the others are outside the disc: only the point of the torus counts
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff p' p).1 hpp
  have hp'inj : Function.Injective p' := fun i j hij =>
    σ.symm.injective (hp (by simpa using hij))
  have hρinj : Function.Injective ρ := fun i j hij =>
    Fin.succ_injective _ (hp'inj (by simp [hp', hij]))
  have hperm : ∀ z : Fin (d + 1) → ℂ, mkDeriv (p' ∘ σ) z = mkDeriv p' (z ∘ σ.symm) :=
    fun z => by
      conv_lhs => rw [show z = (z ∘ σ.symm) ∘ σ from funext fun k => by simp]
      exact mkDeriv_comp_perm σ p' _
  obtain ⟨⟨a, τ⟩, haτ⟩ : ∃ u, splitDeriv (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c) (SymmetricProductSpace.mk ρ, b) u =
        mkDeriv p' (v ∘ σ.symm) :=
    ⟨_, (splitDeriv_inverse _ _ _ hf hf' hxb).2 _⟩
  rw [hperm, hperm, ← haτ, ← hxp] at hw
  erw [splitPath_apply _ _ _ hf hf' s hxb a τ] at hw
  obtain ⟨a₀, rfl⟩ := (bijective_mkDeriv hρinj).2 a
  obtain ⟨a₁, ha₁⟩ := (bijective_mkDeriv hρinj).2 (Scaling.scaleToI (torusFunction c χ b)
    (Scaling.modelMap (J s (SymmetricProductSpace.mk ρ))) (mkDeriv ρ a₀))
  rw [← ha₁, ← mkDeriv_cons _ _ _ hf hf' hxb a₁ (Complex.I * τ)] at hw
  rw [← mkDeriv_cons _ _ _ hf hf' hxb a₀ τ] at haτ
  have hv0 := (bijective_mkDeriv hp'inj).1 haτ
  have hw0 := (bijective_mkDeriv hp'inj).1 hw
  have hzero : ∑ k, T ((p' ∘ σ) k) (v k) (w k) = 0 := by
    refine (Equiv.sum_comp σ.symm _).symm.trans (Finset.sum_eq_zero fun k _ => ?_)
    show T (p' (σ (σ.symm k))) ((v ∘ σ.symm) k) ((w ∘ σ.symm) k) = 0
    rw [σ.apply_symm_apply, ← hv0, ← hw0]
    refine Fin.cases ?_ (fun j => ?_) k
    · exact hTI (mdifferentiableAt_pinchMap_of_mem _ (torusBand_subset_target hb)) τ
    · exact hT0 (oldPiece_source_subset c (hρk j)) (fun hj => absurd hj (hin j)) _ _
  rw [hzero, norm_zero, zero_pow two_ne_zero]
  exact mul_nonneg (by positivity) harea

end FurtherTheory.FloerNaturality

end
