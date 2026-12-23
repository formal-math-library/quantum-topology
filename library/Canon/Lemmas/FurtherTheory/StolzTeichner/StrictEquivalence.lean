import Canon.Lemmas.FurtherTheory.StolzTeichner.InvertibleTheory
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Algebras of nuclear maps have finite dimension

A module over a topological algebra is paired with a second family, and the tensor product of the
two is the algebra, as maps of finite rank.  If the algebra has a unit, then the module has finite
dimension.  So a twist that is strictly equivalent to the constant one has algebras of finite
dimension over points.

## Main results

* `FurtherTheory.ModuleSheaf.Bilinear.IsTensor.dense_span`: products are dense in a tensor product.
* `FurtherTheory.ModuleSheaf.finiteDimensional_of_isTensor`: the module has finite dimension.
-/

open TopologicalSpace Set Module
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherTheory

open CSManifold ModuleSheaf

namespace ModuleSheaf

variable {S : CSManifold.{0}} {V V' W A N : ModuleSheaf S}

/-- Over a point a continuous linear form on a tensor product is zero if it vanishes on products. -/
theorem Bilinear.IsTensor.eq_zero (hS : S.IsPoint) {m : Bilinear V V' W} (hm : m.IsTensor)
    {g : W.sections ⊤ →L[ℂ] ℂ} (hg : ∀ x y, g (m.app ⊤ x y) = 0) : g = 0 := by
  obtain ⟨s⟩ := hS.2.2
  have hS' (U : Opens S.space) (x) (hx : x ∈ U) : U = ⊤ :=
    top_unique fun y _ => Subsingleton.elim x y ▸ hx
  let P : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ := (LinearMap.snd ℂ ℂ ℂ).prod (LinearMap.fst ℂ ℂ ℂ)
  obtain ⟨N, i, hi⟩ := exists_pointModule hS
    (show Continuous P from continuous_snd.prodMk continuous_fst) fun x => rfl
  let F : W.sections ⊤ →ₗ[ℂ] N.sections ⊤ :=
    i.toLinearMap ∘ₗ g.toLinearMap.prod (g.toLinearMap ∘ₗ W.parity ⊤)
  have hF (x) : F (W.parity ⊤ x) = N.parity ⊤ (F x) :=
    (congrArg (fun y => i (g (W.parity ⊤ x), g y)) (W.parity_parity ⊤ x)).trans
      (hi (g x, g (W.parity ⊤ x))).symm
  obtain ⟨L, hL, -⟩ := existsUnique_hom_point hS' hS.exists_eq_algebraMap
    (i.continuous.comp (g.continuous.prodMk (g.continuous.comp (W.continuous_parity ⊤)))) hF
  obtain ⟨L₀, hL₀, -⟩ := existsUnique_hom_point hS' hS.exists_eq_algebraMap
    (F := (0 : W.sections ⊤ →ₗ[ℂ] N.sections ⊤)) continuous_const fun _ => (map_zero _).symm
  have h : L = L₀ := (hm N (m.postcomp L)).unique (fun _ _ _ => rfl) fun U x y => by
    by_cases hU : ∃ x, x ∈ U
    · obtain ⟨z, hz⟩ := hU
      obtain rfl := hS' U z hz
      refine (hL₀ _).trans (Eq.trans ?_ (hL _).symm)
      change (0 : N.sections ⊤) = i (g (m.app ⊤ x y), g (W.parity ⊤ (m.app ⊤ x y)))
      rw [m.app_parity, hg, hg]
      exact (map_zero i).symm
    · exact N.eq_of_isEmpty (not_exists.1 hU) _ _
  refine ContinuousLinearMap.ext fun x => ?_
  have h' := i.injective ((hL x).symm.trans ((h ▸ hL₀ x).trans (map_zero i).symm))
  exact congrArg Prod.fst h'

/-- Over a point the products span a dense subspace of a tensor product. -/
theorem Bilinear.IsTensor.dense_span (hS : S.IsPoint) {m : Bilinear V V' W} (hm : m.IsTensor) :
    Dense (Submodule.span ℂ {w | ∃ x y, m.app ⊤ x y = w} : Set (W.sections ⊤)) := by
  let P := Submodule.span ℂ {w | ∃ x y, m.app ⊤ x y = w}
  by_contra h
  obtain ⟨w, hw⟩ := not_forall.1 h
  have := IsScalarTower.continuousSMul (M := ℝ) (N := ℂ) (α := W.sections ⊤)
  obtain ⟨g, u, hg, hu⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (P.topologicalClosure.restrictScalars ℝ).convex P.isClosed_topologicalClosure hw
  have key (a) (ha : a ∈ P) : g a = 0 := by
    by_contra h0
    have := hg ((((|u| + 1 : ℝ) : ℂ) / g a) • a)
      (P.topologicalClosure.smul_mem _ (P.le_topologicalClosure ha))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h0] at this
    exact (this.trans_le (le_abs_self u)).not_ge (by simp)
  rw [hm.eq_zero hS fun x y => key _ (Submodule.subset_span ⟨x, y, rfl⟩)] at hg hu
  have := hg 0 P.topologicalClosure.zero_mem
  simp at this hu
  linarith

/-- Over a point the products of sections with a nonzero even section are determined by the
former. -/
theorem Bilinear.IsTensor.injective_app (hS : S.IsPoint) {m : Bilinear V V' W} (hm : m.IsTensor)
    {x : V.sections ⊤} (hx : x ≠ 0) (hp : V.parity ⊤ x = x) : Function.Injective (m.app ⊤ x) := by
  have := LocallyConvexSpace.separatingDual (V.sections ⊤)
  obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hx
  let g : V.sections ⊤ →ₗ[ℂ] ℂ := f.toLinearMap + f.toLinearMap ∘ₗ V.parity ⊤
  have hg : Continuous g := f.continuous.add (f.continuous.comp (V.continuous_parity ⊤))
  obtain ⟨b, hb⟩ := exists_bilinear_point hS (V := V) (V' := V') (W := V')
    (F := g.smulRight LinearMap.id) ((hg.comp continuous_fst).smul continuous_snd) fun x y => by
      change V'.parity ⊤ ((f x + f (V.parity ⊤ x)) • y) =
        (f (V.parity ⊤ x) + f (V.parity ⊤ (V.parity ⊤ x))) • V'.parity ⊤ y
      rw [map_smul, V.parity_parity, add_comm]
  obtain ⟨L, hL, -⟩ := hm V' b
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  have h := ((congrArg (L.app ⊤) hy).trans (map_zero _)).symm.trans (hL ⊤ x y)
  rw [hb] at h
  change 0 = (f x + f (V.parity ⊤ x)) • y at h
  rw [hp, ← two_mul] at h
  exact (smul_eq_zero.1 h.symm).resolve_left (mul_ne_zero two_ne_zero hf)

/-- A bilinear map to a normed space is continuous if it is bounded by a product of continuous
seminorms. -/
theorem continuous_of_norm_le {E F G : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [NormedAddCommGroup G] [NormedSpace ℂ G] (b : E →ₗ[ℂ] F →ₗ[ℂ] G)
    {p : Seminorm ℂ E} {q : Seminorm ℂ F} (hp : Continuous p) (hq : Continuous q)
    (h : ∀ x y, ‖b x y‖ ≤ p x * q y) : Continuous fun z : E × F => b z.1 z.2 := by
  refine continuous_iff_continuousAt.2 fun z => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hc : Continuous fun w : E × F => p (w.1 - z.1) * q w.2 + p z.1 * q (w.2 - z.2) :=
    ((hp.comp (continuous_fst.sub continuous_const)).mul (hq.comp continuous_snd)).add
      (continuous_const.mul (hq.comp (continuous_snd.sub continuous_const)))
  refine squeeze_zero (fun _ => norm_nonneg _) (fun w => ?_) (hc.tendsto' z 0 (by simp))
  have e : b w.1 w.2 - b z.1 z.2 = b (w.1 - z.1) w.2 + b z.1 (w.2 - z.2) := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  exact e ▸ (norm_add_le _ _).trans (add_le_add (h _ _) (h _ _))

/-- Over a point the algebra `A` with the unit `e` acts on `V`, and it is the tensor product of `V`
with a family `N`, whose elements act as maps of finite rank by a pairing of `N` and `V`.  Then `V`
has finite dimension. -/
theorem finiteDimensional_of_isTensor (hS : S.IsPoint) {l : Bilinear V N A} (hl : l.IsTensor)
    {m : Bilinear N V (functionsSheaf S)} {act : Bilinear A V V}
    (h : ∀ x n y, act.app ⊤ (l.app ⊤ x n) y = (show S.functions ⊤ from m.app ⊤ n y) • x)
    {e : A.sections ⊤} (he : ∀ x, act.app ⊤ e x = x) : FiniteDimensional ℂ (V.sections ⊤) := by
  have hPN := LocallyConvexSpace.polynormableSpace (N.sections ⊤)
  have hPV := LocallyConvexSpace.polynormableSpace (V.sections ⊤)
  obtain ⟨s⟩ := hS.2.2
  obtain ⟨t, ht⟩ := S.locallyTrivial s.default
  let χ : S.functions ⊤ →ₗ[ℂ] ℂ :=
    (ExteriorAlgebra.algebraMapInv.comp (t.eval (U := ⊤) ht trivial)).toLinearMap
  have hχ (a : S.functions ⊤) : a = algebraMap ℂ _ (χ a) := by
    obtain ⟨c, rfl⟩ := hS.exists_eq_algebraMap a
    exact congrArg _ (AlgHom.commutes (ExteriorAlgebra.algebraMapInv.comp
      (t.eval (U := ⊤) ht trivial)) c).symm
  let μ : N.sections ⊤ →ₗ[ℂ] V.sections ⊤ →ₗ[ℂ] ℂ := (m.app ⊤).compr₂ χ
  have hμc : Continuous fun z : N.sections ⊤ × V.sections ⊤ => μ z.1 z.2 := by
    let := S.functionsTopology ⊤
    exact (continuous_algebraMapInv_eval (U := ⊤) t ht trivial).comp (m.continuous ⊤)
  have hμ (n y) : μ (N.parity ⊤ n) (V.parity ⊤ y) = μ n y := by
    change χ (m.app ⊤ (N.parity ⊤ n) (V.parity ⊤ y)) = χ (m.app ⊤ n y)
    rw [← m.app_parity]
    obtain ⟨c, hc⟩ := hS.exists_eq_algebraMap (m.app ⊤ n y)
    exact congrArg χ ((congrArg (S.functions ⊤).parity hc).trans
      (((S.functions ⊤).parity_algebraMap c).trans hc.symm))
  have hact (x n y) : act.app ⊤ (l.app ⊤ x n) y = μ n y • x :=
    (h x n y).trans ((congrArg (· • x) (hχ _)).trans (algebraMap_smul _ _ _))
  obtain ⟨q, p₀, hq, hp₀, hqp⟩ := ProjectiveTensorProduct.exists_seminorm_bound μ hμc.continuousAt
    (r := normSeminorm ℂ ℂ) continuous_norm
  let p : Seminorm ℂ (V.sections ⊤) := p₀ + p₀.comp (V.parity ⊤)
  have hp : Continuous p := hp₀.add (hp₀.comp (V.continuous_parity ⊤))
  have hpp (y) : p (V.parity ⊤ y) = p y := by
    change p₀ _ + p₀ (V.parity ⊤ (V.parity ⊤ y)) = p₀ y + p₀ _
    rw [V.parity_parity, add_comm]
  let I := {y : V.sections ⊤ // p y ≤ 1} × {φ : Module.Dual ℂ (V.sections ⊤) // ∀ z, ‖φ z‖ ≤ p z}
  let σ (i : I) : I := (⟨V.parity ⊤ i.1.1, (hpp _).le.trans i.1.2⟩,
    ⟨i.2.1 ∘ₗ V.parity ⊤, fun z => (i.2.2 _).trans (hpp z).le⟩)
  have hσ (i) : σ (σ i) = i := Prod.ext (Subtype.ext (V.parity_parity ⊤ _))
    (Subtype.ext (LinearMap.ext fun z => congrArg i.2.1 (V.parity_parity ⊤ z)))
  let P : lp (fun _ : I => ℂ) ∞ →ₗ[ℂ] lp (fun _ : I => ℂ) ∞ :=
    { toFun := fun f => ⟨fun i => f (σ i), memℓp_infty ⟨‖f‖, by
        rintro _ ⟨i, rfl⟩
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero f (σ i)⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hP : Continuous P := AddMonoidHomClass.continuous_of_bound P 1 fun f =>
    lp.norm_le_of_forall_le (by positivity) fun i =>
      (lp.norm_apply_le_norm ENNReal.top_ne_zero f (σ i)).trans (one_mul _).ge
  have : @LocallyConvexSpace ℝ (lp (fun _ : I => ℂ) ∞) _ _ _ (Module.complexToReal _) _ :=
    NormedSpace.toLocallyConvexSpace' ℂ
  obtain ⟨W, j, hj⟩ := exists_pointModule hS hP fun f => lp.ext (funext fun i => congrArg f (hσ i))
  have hb (x n) (i : I) : ‖μ n i.1.1 * i.2.1 x‖ ≤ p x * q n := by
    rw [norm_mul, mul_comm]
    refine mul_le_mul (i.2.2 x) ((hqp _ _).trans (mul_le_of_le_one_right (apply_nonneg q n) ?_))
      (norm_nonneg _) (apply_nonneg p x)
    exact (le_add_of_nonneg_right (apply_nonneg p₀ (V.parity ⊤ i.1.1))).trans i.1.2
  let b₀ : V.sections ⊤ →ₗ[ℂ] N.sections ⊤ →ₗ[ℂ] lp (fun _ : I => ℂ) ∞ := LinearMap.mk₂ ℂ
    (fun x n => ⟨fun i => μ n i.1.1 * i.2.1 x, memℓp_infty ⟨p x * q n, by
      rintro _ ⟨i, rfl⟩
      exact hb x n i⟩⟩)
    (fun x x' n => lp.ext (funext fun i => by
      change μ n i.1.1 * i.2.1 (x + x') = _ * _ + _ * _
      rw [map_add, mul_add]))
    (fun c x n => lp.ext (funext fun i => by
      change μ n i.1.1 * i.2.1 (c • x) = c * (_ * _)
      rw [map_smul, smul_eq_mul, mul_left_comm]))
    (fun x n n' => lp.ext (funext fun i => by
      change μ (n + n') i.1.1 * i.2.1 x = _ * _ + _ * _
      rw [map_add, LinearMap.add_apply, add_mul]))
    (fun c x n => lp.ext (funext fun i => by
      change μ (c • n) i.1.1 * i.2.1 x = c * (_ * _)
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc]))
  obtain ⟨b, hb'⟩ := exists_bilinear_point hS (F := b₀.compr₂ j.toLinearMap)
    (j.continuous.comp (continuous_of_norm_le b₀ hp hq fun x n =>
      lp.norm_le_of_forall_le (mul_nonneg (apply_nonneg p x) (apply_nonneg q n)) (hb x n)))
    fun x n => (hj _).trans (congrArg j (lp.ext (funext fun i => by
      change μ n (V.parity ⊤ i.1.1) * i.2.1 (V.parity ⊤ x) =
        μ (N.parity ⊤ n) i.1.1 * i.2.1 (V.parity ⊤ x)
      rw [← hμ, V.parity_parity])))
  obtain ⟨L, hL, -⟩ := hl W b
  let K : A.sections ⊤ →ₗ[ℂ] lp (fun _ : I => ℂ) ∞ :=
    j.symm.toLinearMap ∘ₗ (L.linearMap ⊤).restrictScalars ℂ
  have hK : Continuous K := j.symm.continuous.comp (L.continuous ⊤)
  have hKl (x n) : K (l.app ⊤ x n) = b₀ x n := by
    refine (congrArg j.symm ((hL ⊤ x n).trans ?_)).trans (j.symm_apply_apply _)
    rw [hb']
    rfl
  have hφ {φ : Module.Dual ℂ (V.sections ⊤)} (h : ∀ z, ‖φ z‖ ≤ p z) : Continuous φ := by
    refine continuous_of_continuousAt_zero φ ?_
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) h (hp.tendsto' 0 0 (map_zero p))
  have hc (y) : Continuous fun a => act.app ⊤ a y :=
    (act.continuous ⊤).comp (continuous_id.prodMk continuous_const)
  have hKi (a) (i : I) : K a i = i.2.1 (act.app ⊤ a i.1.1) := by
    let g : A.sections ⊤ →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : I => ℂ) ∞ i ∘L ⟨K, hK⟩ -
      ⟨i.2.1 ∘ₗ (act.app ⊤).flip i.1.1, (hφ i.2.2).comp (hc _)⟩
    have hg : g = 0 := hl.eq_zero hS fun x n => by
      change K (l.app ⊤ x n) i - i.2.1 (act.app ⊤ (l.app ⊤ x n) i.1.1) = 0
      rw [hKl, hact, map_smul]
      exact sub_self _
    exact sub_eq_zero.1 (DFunLike.congr_fun hg a)
  obtain ⟨a, ha, haS⟩ := (hl.dense_span hS).inter_open_nonempty {a | ‖K (e - a)‖ < 2⁻¹}
    (isOpen_lt (hK.comp (continuous_const.sub continuous_id)).norm continuous_const)
    ⟨e, by simp⟩
  have hF : FiniteDimensional ℂ (LinearMap.range (act.app ⊤ a)) := by
    refine Submodule.span_induction ?_ ?_ (fun a a' _ _ h h' => ?_) (fun c a _ h => ?_) haS
    · rintro _ ⟨x, n, rfl⟩
      refine Submodule.finiteDimensional_of_le (S₂ := ℂ ∙ x) ?_
      rintro _ ⟨y, rfl⟩
      exact Submodule.mem_span_singleton.2 ⟨μ n y, (hact x n y).symm⟩
    · rw [map_zero, LinearMap.range_zero]
      infer_instance
    · rw [map_add]
      exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le _ _)
    · rw [map_smul]
      exact Submodule.finiteDimensional_of_le (LinearMap.range_smul_le_range _ _)
  refine FiniteDimensional.of_injective (act.app ⊤ a).rangeRestrict
    ((injective_iff_map_eq_zero _).2 fun y hy => ?_)
  have hy : act.app ⊤ a y = 0 := congrArg Subtype.val hy
  have hpy : p y = 0 := by
    by_contra h0
    obtain ⟨φ, hφy, hφ⟩ := p.exists_dual_apply_eq y
    have h1 : p ((p y : ℂ)⁻¹ • y) = 1 := by
      rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (apply_nonneg p y),
        inv_mul_cancel₀ h0]
    have h2 := (lp.norm_apply_le_norm ENNReal.top_ne_zero (K (e - a))
      (⟨_, h1.le⟩, ⟨φ, hφ⟩)).trans_lt ha
    rw [hKi] at h2
    change ‖φ (act.app ⊤ (e - a) ((p y : ℂ)⁻¹ • y))‖ < 2⁻¹ at h2
    rw [map_smul, map_sub, LinearMap.sub_apply, he, hy, sub_zero, map_smul, hφy, smul_eq_mul] at h2
    change ‖(p y : ℂ)⁻¹ * (p y : ℂ)‖ < 2⁻¹ at h2
    rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 h0), norm_one] at h2
    norm_num at h2
  have := LocallyConvexSpace.separatingDual (V.sections ⊤)
  by_contra h0
  obtain ⟨φ, hφy⟩ := SeparatingDual.exists_ne_zero (R := ℂ) h0
  have hg : φ ∘L ⟨(act.app ⊤).flip y, hc y⟩ = 0 := hl.eq_zero hS fun x n => by
    have hn : μ n y = 0 := norm_le_zero_iff.1 ((hqp n y).trans (by
      rw [le_antisymm ((le_add_of_nonneg_right (apply_nonneg p₀ (V.parity ⊤ y))).trans hpy.le)
        (apply_nonneg p₀ y), mul_zero]))
    change φ (act.app ⊤ (l.app ⊤ x n) y) = 0
    rw [hact, hn, zero_smul, map_zero]
  exact hφy ((congrArg φ (he y)).symm.trans (DFunLike.congr_fun hg e))

end ModuleSheaf

end FurtherTheory

end
