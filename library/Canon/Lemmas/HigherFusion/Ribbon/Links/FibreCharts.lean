import Canon.Lemmas.Analysis.FaceExtension
import Canon.Lemmas.Analysis.ParametricInverse
import Canon.Lemmas.HigherFusion.Ribbon.Links.Edges
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Coordinates along the fibres of the first two coordinates

If the derivatives of the first two coordinates of a map and a height are independent, these three
functions are coordinates of the source, also where the map is only defined on one side of a level
set of the height.

## Main results

* `HigherFusion.Region.exists_isFibreChart`
-/

open Filter Set Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Region

/-- **The first two coordinates of a map are coordinates** together with a height in which the map
is regular. -/
theorem exists_isFibreChart {ι : Type} [Fintype ι] {X S : Set ((Fin 3 → ℝ) × (ι → ℝ))}
    {B : Set (ι → ℝ)} {I : Set ι} {f : (Fin 3 → ℝ) × (ι → ℝ) → Fin 3 → ℝ}
    {x : (Fin 3 → ℝ) × (ι → ℝ)} {n : Fin 3 → ℝ} {m : Set ℝ}
    (hm : m ∈ ({univ, Ici 0, Iic 0, {0}} : Set (Set ℝ))) {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hn : (F.updateRow 2 n).det ≠ 0) (hf : ContDiffOn ℝ ∞ f S) (hx : x ∈ X)
    (hXB : ∀ y ∈ X, y.2 ∈ B) (hB : ∀ u ∈ B, (∀ k, u k ∈ Icc 0 1) ∧ ∀ k ∈ I, u k = 0)
    (hS : ∀ᶠ y in 𝓝 x, n ⬝ᵥ (y.1 - x.1) ∈ m → (∀ k, y.2 k ∈ Icc 0 1) → (∀ k ∈ I, y.2 k = 0) →
      y ∈ S)
    (hX : ∀ᶠ y in 𝓝 x, y.2 ∈ B → (y ∈ X ↔ n ⬝ᵥ (y.1 - x.1) ∈ m))
    (hd : HasFDerivWithinAt (fun z => f (z, x.2)) (Matrix.toLin' F).toContinuousLinearMap
      {z | (z, x.2) ∈ X} x.1) :
    ∃ κ, IsFibreChart X B f x n m κ := by
  let l : (Fin 3 → ℝ) →L[ℝ] ℝ := (dotProductBilin ℝ ℝ n).toContinuousLinearMap
  have hn0 : n ⬝ᵥ n ≠ 0 := fun h => hn (by
    rw [dotProduct_self_eq_zero.1 h]
    exact Matrix.det_eq_zero_of_row_eq_zero 2 fun j => by simp)
  have hlc : l ((n ⬝ᵥ n)⁻¹ • n) = 1 := (map_smul l _ _).trans (inv_mul_cancel₀ hn0)
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_extension_face hf l hlc hm I hS (hB _ (hXB x hx)).2
  have hgX : ∀ᶠ y in 𝓝 x, y ∈ X → g y = f y := by
    filter_upwards [hgf, hX] with y h1 h2 hy
    have h3 := hB _ (hXB y hy)
    exact h1 ((h2 (hXB y hy)).1 hy) h3.1 h3.2
  -- the map with the height as the third coordinate
  let G : (Fin 3 → ℝ) × (ι → ℝ) → Fin 3 → ℝ := fun y => ![g y 0, g y 1, l (y.1 - x.1)]
  have hG : ContDiff ℝ ∞ G := by
    refine contDiff_pi.2 fun i => ?_
    have := contDiff_pi.1 hg
    fin_cases i
    exacts [this 0, this 1, l.contDiff.comp (contDiff_fst.sub contDiff_const)]
  have hGx : G x = ![f x 0, f x 1, 0] := by
    simp only [G, hgX.self_of_nhds hx, sub_self, map_zero]
  have hGd := (hG.contDiffAt.differentiableAt (x := x) (by simp)).hasFDerivAt
  have hgd := (hg.contDiffAt.differentiableAt (x := x) (by simp)).hasFDerivAt
  have h01 : ∀ a i, i ≠ 2 → fderiv ℝ G x (a, 0) i = fderiv ℝ g x (a, 0) i := fun a i hi => by
    have h := (hasFDerivAt_pi'.1 hGd i).unique ((hasFDerivAt_pi'.1 hgd i).congr_of_eventuallyEq
      (.of_forall fun y => by fin_cases i; exacts [rfl, rfl, (hi rfl).elim]))
    exact DFunLike.congr_fun h (a, 0)
  have h2 : ∀ a, fderiv ℝ G x (a, 0) 2 = l a := fun a => by
    have h := (hasFDerivAt_pi'.1 hGd 2).unique
      (l.hasFDerivAt.comp x ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub_const x.1))
    exact DFunLike.congr_fun h (a, 0)
  -- on the level sets of the height the derivatives of both maps agree
  have hFg : ∀ a, l a = 0 → F *ᵥ a = fderiv ℝ g x (a, 0) := fun a ha => by
    have hline : Tendsto (fun s : ℝ => (x.1 + s • a, x.2)) (𝓝 0) (𝓝 x) :=
      (by fun_prop : Continuous fun s : ℝ => (x.1 + s • a, x.2)).tendsto' 0 x (by simp)
    have h0 : n ⬝ᵥ (x.1 - x.1) ∈ m := (hX.self_of_nhds (hXB x hx)).1 hx
    have hmem : ∀ᶠ s : ℝ in 𝓝 0, (x.1 + s • a, x.2) ∈ X := (hline.eventually hX).mono fun s hs =>
      (hs (hXB x hx)).2 (by
        rw [sub_self, dotProduct_zero] at h0
        rwa [add_sub_cancel_left, dotProduct_smul, show n ⬝ᵥ a = 0 from ha, smul_zero])
    have ha' : HasDerivAt (fun s : ℝ => x.1 + s • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x.1
    have hx0 : x.1 + (0 : ℝ) • a = x.1 := by simp
    have h1 := (hx0.symm ▸ hd).comp_hasDerivWithinAt (s := {s : ℝ | (x.1 + s • a, x.2) ∈ X}) 0
      ha'.hasDerivWithinAt fun s hs => hs
    have h2 := (show HasFDerivAt g (fderiv ℝ g x) (x.1 + (0 : ℝ) • a, x.2) from
      hx0.symm ▸ hgd).comp_hasDerivAt 0 (ha'.prodMk (hasDerivAt_const 0 x.2))
    exact (h1.hasDerivAt hmem).unique (h2.congr_of_eventuallyEq
      ((hline.eventually hgX).mp (hmem.mono fun s hs h => (h hs).symm)))
  have hinj : Function.Injective ((fderiv ℝ G x).toLinearMap ∘ₗ .inl ℝ (Fin 3 → ℝ) (ι → ℝ)) := by
    refine (injective_iff_map_eq_zero _).2 fun a (ha : fderiv ℝ G x (a, 0) = 0) => ?_
    have hF := hFg a ((h2 a).symm.trans (congrFun ha 2))
    refine Matrix.eq_zero_of_mulVec_eq_zero hn (funext fun i => ?_)
    change F.updateRow 2 n i ⬝ᵥ a = 0
    by_cases hi : i = 2
    · rw [hi, Matrix.updateRow_self]
      exact (h2 a).symm.trans (congrFun ha 2)
    · rw [Matrix.updateRow_ne hi]
      exact (congrFun hF i).trans ((h01 a i hi).symm.trans (congrFun ha i))
  obtain ⟨κ, hκ, hκ', hκ''⟩ := exists_contDiffAt_inverse_fst (Φ := G) (x := x)
    (.of_forall fun _ => hG.contDiffAt) ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  rw [hGx] at hκ hκ'
  have hκx : Tendsto (fun b => (κ b, b.2)) (𝓝 (![f x 0, f x 1, 0], x.2)) (𝓝 x) := by
    have h := hκ.self_of_nhds.continuousAt.tendsto
    rw [← hGx, hκ''.self_of_nhds, hGx] at h
    exact h.prodMk_nhds (continuous_snd.tendsto _)
  refine ⟨κ, hx, hXB, hX, hκ.mono fun b hb => hb.differentiableAt (by simp), ?_, ?_⟩
  · filter_upwards [nhdsWithin_le_nhds hκ'', nhdsWithin_le_nhds hgX, self_mem_nhdsWithin]
      with y h1 h2 hy
    rw [← h2 hy]
    exact h1
  · filter_upwards [hκ', hκx.eventually hgX] with b h1 h2
    refine ⟨congrFun h1 2, fun hb => ?_⟩
    rw [← h2 hb]
    exact ⟨congrFun h1 0, congrFun h1 1⟩

end HigherFusion.Region

end
