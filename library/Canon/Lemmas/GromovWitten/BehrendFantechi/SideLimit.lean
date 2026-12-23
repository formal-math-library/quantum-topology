/-
The derivatives of maps of the vectors at all vertices of a fixed map.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.SideFibres
import Canon.Lemmas.GromovWitten.CurveBundle.SideAction
import Canon.Lemmas.GromovWitten.Orbibundle.Unweighted

/-!
# Derivatives at the zero vectors

Maps of the fibres of curve bundles at the vertices of a fixed map give a map of the orbibundles of
the families of vectors.  Its derivative at the zero vectors is that of the maps of the fibres.

## Main results

* `GromovWitten.CurveBundle.tendsto_mk_of_dual`: vectors of one fibre converge in the total space if
  the values of all linear forms do so.
* `GromovWitten.CurveBundle.tendsto_scale_sidesMap`: the derivative.
-/

open Filter Set Topology StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten.CurveBundle

/-- **Vectors of one fibre converge** in the total space if the values of all linear forms do so. -/
theorem tendsto_mk_of_dual {g n : ℕ} {ι : Type} [Finite ι] {w : ι → ℕ} {V : CurveBundle g n w}
    {C : StableNodalCurve g n} {α : Type*} {l : Filter α} {y : α → V.fibre C} {y₀ : V.fibre C}
    (h : ∀ ψ : Module.Dual ℂ (V.fibre C), Tendsto (fun a => ψ (y a)) l (𝓝 (ψ y₀))) :
    Tendsto (fun a => Total.mk (y a)) l (𝓝 (Total.mk y₀)) := by
  obtain ⟨F, q, P, r, hN, -⟩ := exists_coverDiscs C 0
  obtain ⟨e, he, -⟩ := F.exists_iso_curveFamily_zero ⟨q, P, r, hN⟩
  have h1 (y : V.fibre C) : Total.ofFrame V F ⟨q, P, r, hN⟩
      (0, V.frame F ⟨q, P, r, hN⟩ 0 (V.map e he y)) = Total.mk y :=
    Total.mk_eq_mk_iff.2 ⟨_, he.symm, by rw [LinearEquiv.symm_apply_apply, V.map_symm_map]⟩
  simp only [← h1]
  have h0 : (0 : Fin F.paramDim → ℂ) ∈ V.base F ⟨q, P, r, hN⟩ :=
    ⟨V.zero_mem_domain F _, by simp⟩
  refine ((Total.continuousOn_ofFrame F ⟨q, P, r, hN⟩).continuousWithinAt
    ⟨h0, mem_univ _⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun _ =>
      ⟨h0, mem_univ _⟩⟩)
  exact tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 fun i =>
    h (LinearMap.proj i ∘ₗ (V.frame F ⟨q, P, r, hN⟩ 0).toLinearMap ∘ₗ (V.map e he).toLinearMap))

variable {a b : ℕ} {g n : Fin a ⊕ Fin b → ℕ} {ι ι' : Fin a ⊕ Fin b → Type} [∀ v, Fintype (ι v)]
  [∀ v, Fintype (ι' v)] {w : ∀ v, ι v → ℕ} {w' : ∀ v, ι' v → ℕ}
  {V : ∀ v, CurveBundle (g v) (n v) (w v)} {V' : ∀ v, CurveBundle (g v) (n v) (w' v)}
  (hw : ∀ v i, 0 < w v i) (hw' : ∀ v i, 0 < w' v i) (hg : ∀ v, 2 < 2 * g v + n v)
  {C : ∀ v, StableNodalCurve (g v) (n v)}

/-- The multiples of a family of vectors. -/
theorem unweighted_scale_sidesTotal (t : ℂ) (x : ∀ v, (V v).fibre (C v)) :
    (sides V hw hg).unweighted.scale t (sidesTotal V hw hg fun v => .mk (x v)) =
      sidesTotal V hw hg fun v => .mk (t • x v) := by
  obtain ⟨L, hL⟩ := exists_toFun_sides (V := V) hw hg C
  rw [← hL, (sides V hw hg).unweighted_scale_toFun ((sides V hw hg).chartAt _).zero_mem, ← map_smul]
  exact hL (t • x)

/-- **The derivative** of a map of the families of vectors that comes from maps of the fibres. -/
theorem tendsto_scale_sidesMap (f : ∀ v, (V v).FibreMap (V' v)) {x : ∀ v, (V v).fibre (C v)}
    {y : ∀ v, (V' v).fibre (C v)} (h : ∀ v (ψ : Module.Dual ℂ ((V' v).fibre (C v))),
      Tendsto (fun z : ℂ => z⁻¹ * ψ ((f v).toFun (C v) (z • x v))) (𝓝[≠] 0) (𝓝 (ψ (y v)))) :
    Tendsto (fun z : ℂ => (sides V' hw' hg).unweighted.scale z⁻¹ (sidesMap hw hw' hg
      (fun v => (f v).total (hg v)) (sidesTotal V hw hg fun v => .mk (z • x v)))) (𝓝[≠] 0)
        (𝓝 (sidesTotal V' hw' hg fun v => .mk (y v))) := by
  have h1 (z : ℂ) : (sides V' hw' hg).unweighted.scale z⁻¹ (sidesMap hw hw' hg
      (fun v => (f v).total (hg v)) (sidesTotal V hw hg fun v => .mk (z • x v))) =
        sidesTotal V' hw' hg fun v => .mk (z⁻¹ • (f v).toFun (C v) (z • x v)) := by
    rw [sidesMap_sidesTotal]
    exact unweighted_scale_sidesTotal hw' hg z⁻¹ fun v => (f v).toFun (C v) (z • x v)
  simp only [h1]
  refine ((sidesTotal V' hw' hg).continuous.tendsto _).comp (tendsto_pi_nhds.2 fun v =>
    tendsto_mk_of_dual fun ψ => ?_)
  simp only [map_smul, smul_eq_mul]
  exact h v ψ

end GromovWitten.CurveBundle
