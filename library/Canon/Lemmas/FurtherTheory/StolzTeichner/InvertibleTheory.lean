import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedSubfamily
import Canon.Lemmas.FurtherTheory.StolzTeichner.ConstantTheory
import Canon.Lemmas.FurtherTheory.StolzTeichner.DualLines
import Canon.Lemmas.FurtherTheory.StolzTeichner.PointModule
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Invertible field theories over a point

An equivalence from the constant twist to a twist `T` makes `T(B)` dense in all continuous linear
maps from the module of the first collar to that of the second one.  So it makes them equal if
`T(B)` has finite dimension, and the module of a collar is irreducible.

## Main results

* `FurtherTheory.FermionicPowers.IsEquivalence.mem_closure`: all linear maps are limits.
* `FurtherTheory.FermionicPowers.IsEquivalence.exists_act_eq`: the case of finite dimension.
* `FurtherTheory.FermionicPowers.IsEquivalence.eq_top`: the modules are irreducible.
-/

open TopologicalSpace Set Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

open CSManifold ModuleSheaf Bordism.Over

/-- Continuous linear forms separate the points of a complex locally convex space. -/
theorem LocallyConvexSpace.separatingDual (E : Type*) [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    [T1Space E] : SeparatingDual ℂ E := by
  have := IsScalarTower.continuousSMul (M := ℝ) (N := ℂ) (α := E)
  refine ⟨fun x hx => ?_⟩
  obtain ⟨f, hf⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := ℂ) hx.symm
  exact ⟨f, fun h => by simp [h] at hf⟩

namespace ModuleSheaf

variable {S : CSManifold.{0}} {V W : ModuleSheaf S}

/-- Over a point a continuous linear map of global sections is a value of a bilinear map of
families. -/
theorem exists_bilinear_eq (hS : S.IsPoint) (f : V.sections ⊤ →L[ℂ] W.sections ⊤) :
    ∃ (N : ModuleSheaf S) (b : Bilinear N V W) (v : N.sections ⊤), ∀ x, b.app ⊤ v x = f x := by
  let P : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ := (LinearMap.fst ℂ ℂ ℂ).prod (-LinearMap.snd ℂ ℂ ℂ)
  have hPc : Continuous P := continuous_fst.prodMk continuous_snd.neg
  obtain ⟨N, i, hi⟩ := exists_pointModule hS hPc fun x => Prod.ext rfl (neg_neg _)
  let g : V.sections ⊤ →ₗ[ℂ] W.sections ⊤ := W.parity ⊤ ∘ₗ f.toLinearMap ∘ₗ V.parity ⊤
  have hg : Continuous g := (W.continuous_parity ⊤).comp (f.continuous.comp (V.continuous_parity ⊤))
  have hWg (x) : W.parity ⊤ (g x) = f (V.parity ⊤ x) := W.parity_parity ⊤ _
  have hWf (x) : W.parity ⊤ (f x) = g (V.parity ⊤ x) :=
    congrArg (fun y => W.parity ⊤ (f y)) (V.parity_parity ⊤ x).symm
  let f₀ : V.sections ⊤ →ₗ[ℂ] W.sections ⊤ := (2⁻¹ : ℂ) • (f.toLinearMap + g)
  let f₁ : V.sections ⊤ →ₗ[ℂ] W.sections ⊤ := (2⁻¹ : ℂ) • (f.toLinearMap - g)
  have hf₀ : Continuous f₀ := (f.continuous.add hg).const_smul _
  have hf₁ : Continuous f₁ := (f.continuous.sub hg).const_smul _
  have h₀ (x) : W.parity ⊤ (f₀ x) = f₀ (V.parity ⊤ x) :=
    (map_smul _ _ _).trans (congrArg _ ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) (hWf x) (hWg x)).trans (add_comm _ _))))
  have h₁ (x) : W.parity ⊤ (f₁ x) = -f₁ (V.parity ⊤ x) :=
    (map_smul _ _ _).trans ((congrArg _ ((map_sub _ _ _).trans
      ((congrArg₂ (· - ·) (hWf x) (hWg x)).trans (neg_sub _ _).symm))).trans (smul_neg _ _))
  let F : N.sections ⊤ →ₗ[ℂ] V.sections ⊤ →ₗ[ℂ] W.sections ⊤ :=
    (LinearMap.fst ℂ ℂ ℂ ∘ₗ i.symm.toLinearMap).smulRight f₀ +
      (LinearMap.snd ℂ ℂ ℂ ∘ₗ i.symm.toLinearMap).smulRight f₁
  have hF : Continuous fun p : N.sections ⊤ × V.sections ⊤ => F p.1 p.2 :=
    have h : Continuous fun p : N.sections ⊤ × V.sections ⊤ => i.symm p.1 :=
      i.symm.continuous.comp continuous_fst
    (h.fst.smul (hf₀.comp continuous_snd)).add (h.snd.smul (hf₁.comp continuous_snd))
  obtain ⟨b, hb⟩ := exists_bilinear_point hS hF fun v x => by
    have e : i.symm (N.parity ⊤ v) = P (i.symm v) := by
      rw [← i.symm_apply_apply (P (i.symm v)), ← hi, i.apply_symm_apply]
    change W.parity ⊤ ((i.symm v).1 • f₀ x + (i.symm v).2 • f₁ x) =
      (i.symm (N.parity ⊤ v)).1 • f₀ (V.parity ⊤ x) + (i.symm (N.parity ⊤ v)).2 • f₁ (V.parity ⊤ x)
    rw [e, map_add, map_smul, map_smul, h₀, h₁, smul_neg, ← neg_smul]
    rfl
  refine ⟨N, b, i (1, 1), fun x => ?_⟩
  rw [hb]
  change (i.symm (i (1, 1))).1 • f₀ x + (i.symm (i (1, 1))).2 • f₁ x = f x
  rw [i.symm_apply_apply, one_smul, one_smul]
  change (2⁻¹ : ℂ) • (f x + g x) + (2⁻¹ : ℂ) • (f x - g x) = f x
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ (f x), smul_smul, inv_mul_cancel₀ two_ne_zero,
    one_smul]

end ModuleSheaf

namespace FermionicPowers.IsEquivalence

variable {T : Twist.{0} 𝓘(ℝ, Unit) Unit} {S : CSManifold.{0}} {A A₀ A₁ : Collar.OverPoint S}
  {Φ : FieldTheory T 𝓘(ℝ, Unit) Unit} (h : IsEquivalence Φ) (hS : S.IsPoint)

include h hS

/-- Every continuous linear map between the modules of two collars is a limit of actions. -/
theorem mem_closure (B : Bordism.Over A₀ A₁)
    (f : (Φ.obj A₀).sections ⊤ →L[ℂ] (Φ.obj A₁).sections ⊤) :
    ⇑f ∈ closure (range fun x => ⇑((Φ.act B).app ⊤ x)) := by
  obtain ⟨N, b, v, hb⟩ := exists_bilinear_eq hS f
  exact (funext hb : ⇑(b.app ⊤ v) = f) ▸ (h.2 B ⊤).2 b v

/-- If the sections of the twist have finite dimension, then their actions are all continuous linear
maps. -/
theorem exists_act_eq (B : Bordism.Over A₀ A₁) [FiniteDimensional ℂ ((T.obj B).sections ⊤)]
    (f : (Φ.obj A₀).sections ⊤ →L[ℂ] (Φ.obj A₁).sections ⊤) :
    ∃! x, ∀ y, (Φ.act B).app ⊤ x y = f y := by
  let L : (T.obj B).sections ⊤ →ₗ[ℂ] (Φ.obj A₀).sections ⊤ → (Φ.obj A₁).sections ⊤ :=
    LinearMap.pi fun y => ((Φ.act B).app ⊤).flip y
  have hL : range (fun x => ⇑((Φ.act B).app ⊤ x)) = LinearMap.range L := rfl
  have hf := h.mem_closure hS B f
  rw [hL, (Submodule.closed_of_finiteDimensional (LinearMap.range L)).closure_eq] at hf
  obtain ⟨x, hx⟩ := hf
  exact ⟨x, congrFun hx, fun x' hx' => (h.2 B ⊤).1 (LinearMap.ext fun y =>
    (hx' y).trans (congrFun hx y).symm)⟩

/-- The module of a collar is irreducible. -/
theorem eq_top {W : Submodule ℂ ((Φ.obj A).sections ⊤)}
    (hW : IsClosed (W : Set ((Φ.obj A).sections ⊤)))
    (hm : ∀ a, ∀ x ∈ W, (Φ.act (refl A)).app ⊤ a x ∈ W) (h0 : W ≠ ⊥) : W = ⊤ := by
  obtain ⟨x, hx, hx0⟩ := W.ne_bot_iff.1 h0
  have := LocallyConvexSpace.separatingDual ((Φ.obj A).sections ⊤)
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hx0
  refine eq_top_iff.2 fun y _ => ?_
  have hy := map_mem_closure (continuous_apply x) (h.mem_closure hS (refl A)
    (g.smulRight ((g x)⁻¹ • y))) (t := W) (by rintro _ ⟨a, rfl⟩; exact hm a x hx)
  rw [hW.closure_eq] at hy
  change g x • (g x)⁻¹ • y ∈ W at hy
  rwa [smul_smul, mul_inv_cancel₀ hg, one_smul] at hy

/-- The module of a collar is not zero. -/
theorem nontrivial (A : Collar.OverPoint S) : Nontrivial ((Φ.obj A).sections ⊤) := by
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  obtain ⟨N, L, r, m, e, -, ⟨hm, hu⟩, -, he⟩ := h.1 A
  obtain ⟨s⟩ := hS.2.2
  have hz (U) (x : N.sections U) (y : (Φ.obj A).sections U) : m.app U x y = 0 := by
    by_cases hU : ∃ z, z ∈ U
    · obtain ⟨z, hz⟩ := hU
      obtain rfl : U = ⊤ := top_unique fun y _ => Subsingleton.elim z y ▸ hz
      rw [Subsingleton.elim y 0, map_zero]
    · exact L.eq_of_isEmpty (not_exists.1 hU) _ _
  have hL := (hu L m hm).unique (y₁ := .id L)
    (y₂ := .ofLinear (fun _ => 0) (fun _ => continuous_const) (fun h _ => (map_zero _).symm)
      fun U _ => (map_zero _).symm) (fun _ _ _ => rfl) fun U x y => (hz U x y).symm
  have h₀ (x : L.sections ⊤) : x = 0 := congrArg (fun K : Hom (.id S) L L => K.app ⊤ x) hL
  have := nontrivial_functions (S := S) (U := ⊤) (x := s.default) trivial
  let := S.functionsTopology ⊤
  exact one_ne_zero ((he ⊤).injective ((h₀ _).trans (h₀ _).symm) : (1 : S.functions ⊤) = 0)

/-- If the twist is constant, then the module of a collar has dimension one. -/
theorem finrank_eq_one (hT : IsConstant T) (A : Collar.OverPoint S) :
    finrank ℂ ((Φ.obj A).sections ⊤) = 1 := by
  obtain ⟨e, he, -⟩ := hT
  have hc (a : (T.obj (refl A)).sections ⊤) : ∃ c : ℂ, c • e (refl A) = a := by
    let := S.functionsTopology ⊤
    obtain ⟨r, hr⟩ := ((he (refl A)).2 ⊤).surjective a
    obtain ⟨c, rfl⟩ := hS.exists_eq_algebraMap r
    exact ⟨c, by simpa [(T.obj (refl A)).restrict_refl] using hr⟩
  have : FiniteDimensional ℂ ((T.obj (refl A)).sections ⊤) :=
    .of_surjective (LinearMap.toSpanSingleton ℂ _ (e (refl A))) hc
  have := h.nontrivial hS A
  have := LocallyConvexSpace.separatingDual ((Φ.obj A).sections ⊤)
  obtain ⟨x, hx⟩ := exists_ne (0 : (Φ.obj A).sections ⊤)
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hx
  obtain ⟨c, hc₁⟩ := hc (T.one A)
  have h₁ : c • (Φ.act (refl A)).app ⊤ (e (refl A)) x = x := by
    refine Eq.trans ?_ (Φ.one_act A ⊤ x)
    refine Eq.trans ?_ (congrArg (fun a => (Φ.act (refl A)).app ⊤ a x)
      (hc₁.trans ((T.obj (refl A)).restrict_refl ⊤ _).symm))
    exact (LinearMap.map_smul₂ ((Φ.act (refl A)).app ⊤) c _ x).symm
  refine _root_.finrank_eq_one x hx fun y => ?_
  obtain ⟨a, ha, -⟩ := h.exists_act_eq hS (refl A) (g.smulRight y)
  obtain ⟨d, rfl⟩ := hc a
  have h₂ : d • (Φ.act (refl A)).app ⊤ (e (refl A)) x = g x • y :=
    (LinearMap.map_smul₂ ((Φ.act (refl A)).app ⊤) d _ x).symm.trans (ha x)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hx (h₁.symm.trans (zero_smul ℂ _))
  refine ⟨(g x)⁻¹ * (d * c⁻¹), ?_⟩
  rw [mul_smul, mul_smul, inv_smul_eq_iff₀ hg, ← h₂, ← (inv_smul_eq_iff₀ hc0).2 h₁.symm]

end FermionicPowers.IsEquivalence

end FurtherTheory

end
