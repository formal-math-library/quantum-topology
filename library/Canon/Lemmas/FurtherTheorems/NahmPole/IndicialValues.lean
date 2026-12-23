/-
Values and symmetries of the indicial roots at a Nahm pole.
-/
import Canon.Lemmas.FurtherTheorems.NahmPole.IndicialRoot

/-!
# Values of the indicial roots at a Nahm pole

At a Nahm pole every oriented chart around a boundary point, in every trivialisation, gives the same
indicial roots.  They lie symmetrically about zero, and besides `1` and `-1` also `2` and `-2` are
among them if the triple is not zero.

## Main results

* `FurtherTheorems.NahmPole.isIndicialRoot_iff_of_isNormalOperator`: the choice of chart is harmless.
* `FurtherTheorems.NahmPole.isIndicialRoot_neg_iff`: the symmetry.
* `FurtherTheorems.NahmPole.isIndicialRoot_two`: the roots `2` and `-2`.
-/

open Set KapustinWitten NahmPole
open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace FurtherTheorems.NahmPole

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → 𝔸} {F : Fields P}

/-- The Lie algebra with the operators of a triple in it, on a Euclidean space. -/
theorem exists_adjointModel (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) :
    ∃ (d : ℕ) (inc : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] 𝔸) (proj : 𝔸 →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
      (cl : Fin 3 → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)),
      LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G) ∧ (∀ X, proj (inc X) = X) ∧
        ∀ a X, inc (cl a X) = t a * inc X - inc X * t a := by
  set L := Submodule.span ℝ (Gauge.lieAlgebra G)
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ L)) ≃ₗ[ℝ] L :=
    LinearEquiv.ofFinrankEq _ _ (by simp)
  let inc := L.subtype ∘ₗ e.toLinearMap
  have hinc : LinearMap.range inc = L := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  obtain ⟨proj, hproj⟩ := inc.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp e.injective))
  have hproj' : ∀ X, proj (inc X) = X := fun X => LinearMap.congr_fun hproj X
  refine ⟨_, inc, proj, fun a => proj ∘ₗ
    (LinearMap.mulLeft ℝ (t a) - LinearMap.mulRight ℝ (t a)) ∘ₗ inc, hinc, hproj', fun a X => ?_⟩
  obtain ⟨Y, hY⟩ : t a * inc X - inc X * t a ∈ LinearMap.range inc := by
    rw [hinc]
    exact hlie _ (ht a) _ (e X).2
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  rw [← hY, hproj']

/-- **The choice of the chart is harmless**: at a Nahm pole the normal operator in any oriented
chart around the boundary point and any trivialisation over it gives the same indicial roots. -/
theorem isIndicialRoot_iff_of_isNormalOperator (hpole : IsNahmPole g o t F)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {x : W} (hx : x ∈ (𝓡∂ 4).boundary W) {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    {i : P.ι} {a : Fin 4 → fieldValues G →L[ℝ] Target 𝔸} {b : fieldValues G →L[ℝ] Target 𝔸}
    (hφ : IsOrientedChart o φ) (hi : φ.source ⊆ P.baseSet i)
    (hab : IsNormalOperator φ (scaledLinearization g F φ i) (coords φ x) a b) {lam : ℝ} :
    IsIndicialRoot P o (scaledLinearization g F) x lam ↔ ∃ p, p ≠ 0 ∧ lam • a 3 p + b p = 0 := by
  obtain ⟨d, inc, proj, cl, hinc, hproj, hcl⟩ :=
    exists_adjointModel (G := G) (fun a => hpole.1.1 a) hlie
  obtain ⟨M, hM⟩ := exists_equiv_smul_add_eq_zero_iff hpole hinc hproj hlie hcl hφ hi hab
  rw [isIndicialRoot_iff hpole hinc hproj hlie hcl hx]
  exact ⟨fun ⟨p, hp, h⟩ => ⟨M p, by simpa using hp, (hM lam p).2 h⟩,
    fun ⟨p, hp, h⟩ => ⟨M.symm p, by simpa using hp, (hM lam _).1 (by simpa using h)⟩⟩

/-- **The indicial roots at a Nahm pole lie symmetrically** about zero. -/
theorem isIndicialRoot_neg_iff (hpole : IsNahmPole g o t F)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {x : W} (hx : x ∈ (𝓡∂ 4).boundary W) {lam : ℝ} :
    IsIndicialRoot P o (scaledLinearization g F) x (-lam) ↔
      IsIndicialRoot P o (scaledLinearization g F) x lam := by
  obtain ⟨d, inc, proj, cl, hinc, hproj, hcl⟩ :=
    exists_adjointModel (G := G) (fun a => hpole.1.1 a) hlie
  have key : ∀ r : ℝ, IsIndicialRoot P o (scaledLinearization g F) x r →
      IsIndicialRoot P o (scaledLinearization g F) x (-r) := by
    intro r h
    rw [isIndicialRoot_iff hpole hinc hproj hlie hcl hx] at h ⊢
    obtain ⟨p, hp, h⟩ := h
    have h1 := congrArg (blockEquiv _) h
    rw [map_add, map_smul, blockEquiv_poleMap, map_zero] at h1
    have h2 : r • (blockEquiv _ p).1 - blockPole cl (blockEquiv _ p).1 = 0 := by
      simpa [modelPole, sub_eq_add_neg] using congrArg Prod.fst h1
    have h3 : r • (blockEquiv _ p).2 + blockPole cl (blockEquiv _ p).2 = 0 := by
      simpa [modelPole] using congrArg Prod.snd h1
    refine ⟨(blockEquiv _).symm (blockEquiv _ p).swap, fun h0 => hp ?_, (blockEquiv _).injective ?_⟩
    · have h4 := congrArg Prod.swap ((LinearEquiv.map_eq_zero_iff _).1 h0)
      rwa [Prod.swap_swap, Prod.swap_zero, LinearEquiv.map_eq_zero_iff] at h4
    · rw [map_add, map_smul, blockEquiv_poleMap, map_zero, LinearEquiv.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · change -r • (blockEquiv _ p).2 + -blockPole cl (blockEquiv _ p).2 = 0
        rw [neg_smul, ← neg_add, h3, neg_zero]
      · change -r • (blockEquiv _ p).1 + blockPole cl (blockEquiv _ p).1 = 0
        rw [neg_smul, neg_add_eq_sub, ← neg_sub, h2, neg_zero]
  exact ⟨fun h => neg_neg lam ▸ key _ h, key lam⟩

/-- **The indicial roots `2` and `-2`** at a Nahm pole that is not zero, with the solutions
`a = s² ∑ tₐ dxᵃ` and `ϕ = s⁻² ∑ tₐ dxᵃ` in an adapted frame. -/
theorem isIndicialRoot_two (hpole : IsNahmPole g o t F) (ht : t ≠ 0)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {x : W} (hx : x ∈ (𝓡∂ 4).boundary W) :
    IsIndicialRoot P o (scaledLinearization g F) x 2 ∧
      IsIndicialRoot P o (scaledLinearization g F) x (-2) := by
  rw [isIndicialRoot_neg_iff hpole hlie hx, and_self]
  obtain ⟨d, inc, proj, cl, hinc, hproj, hcl⟩ :=
    exists_adjointModel (G := G) (fun a => hpole.1.1 a) hlie
  rw [isIndicialRoot_iff hpole hinc hproj hlie hcl hx]
  have hT : ∀ a, inc (proj (t a)) = t a := fun a => by
    obtain ⟨X, hX⟩ := hinc ▸ hpole.1.1 a
    rw [← hX, hproj]
  have hinj : Function.Injective inc := Function.LeftInverse.injective hproj
  have h01 : cl 0 (proj (t 1)) = proj (t 2) := hinj (by simp [hcl, hT, hpole.1.2.1])
  have h12 : cl 1 (proj (t 2)) = proj (t 0) := hinj (by simp [hcl, hT, hpole.1.2.2.1])
  have h20 : cl 2 (proj (t 0)) = proj (t 1) := hinj (by simp [hcl, hT, hpole.1.2.2.2])
  have h' : ∀ a b, cl b (proj (t a)) = -cl a (proj (t b)) := fun a b => hinj (by simp [hcl, hT])
  have h0 : ∀ a, cl a (proj (t a)) = 0 := fun a => hinj (by simp [hcl, hT])
  set u : Fin 4 → EuclideanSpace ℝ (Fin d) := ![proj (t 0), proj (t 1), proj (t 2), 0]
  have hu : blockPole cl u = (2 : ℝ) • u := by
    funext i
    fin_cases i <;> simp [blockPole, u, h0, h01, h12, h20, h' 0 1, h' 1 2, h' 2 0] <;> module
  have hz : blockPole cl 0 = 0 := by funext i; fin_cases i <;> simp [blockPole]
  refine ⟨(blockEquiv _).symm (u, 0), fun h => ht (funext fun a => ?_),
    (blockEquiv _).injective ?_⟩
  · have h1 : u = 0 := congrArg Prod.fst ((LinearEquiv.map_eq_zero_iff _).1 h)
    have h2 : proj (t a) = u a.castSucc := by fin_cases a <;> rfl
    rw [← hT a, h2, h1, Pi.zero_apply, map_zero, Pi.zero_apply]
  · rw [map_add, map_smul, blockEquiv_poleMap, map_zero, LinearEquiv.apply_symm_apply]
    simp [modelPole, hu, hz]

end FurtherTheorems.NahmPole
