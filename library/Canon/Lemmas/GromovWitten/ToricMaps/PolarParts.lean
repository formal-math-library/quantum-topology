/-
Sections of the tangent bundle of a toric threefold with given polar parts.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.TangentFrames
import Canon.Lemmas.GromovWitten.ToricMaps.TangentPoles
import Canon.Lemmas.GromovWitten.ToricSpace.PolarTangents

/-!
# Sections with given polar parts

Let `f` be a map of a compact nodal curve to the toric threefold `X` of a triangulation.  There is a
section of `f^*TX` with given polar parts at finitely many points if and only if these are
orthogonal to the regular differentials of the curve with values in `f^*T^*X`, for the sum of the
residues.

## Main definitions

* `GromovWitten.ToricTriangulation.tangentGerms`: germs of sections, in one frame.

## Main results

* `GromovWitten.ToricTriangulation.exists_mem_polarTangents_of_germs`: a section by its coefficients
  in one frame.
* `GromovWitten.ToricTriangulation.exists_polarTangent`: sections with given polar parts.
-/

open Filter Set Topology Module RiemannSurface StableMappingClass.Moduli TopologicalRecursion
open scoped Manifold

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation} {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  {node : κ → Y × Y} {f : Y → X.ComplexPoints} {σ : Y → Fin X.numTriangles} {A R : Finset Y}

/-- The **germs of the sections** of `f^*TX` over a nodal curve next to the points of `A`, with
coefficients in the frames of the triangles `σ`. -/
def tangentGerms (node : κ → Y × Y) (f : Y → X.ComplexPoints) (σ : Y → Fin X.numTriangles)
    (A : Finset Y) : Submodule ℂ (Fin 3 → meromorphicGerms A) where
  carrier := {w | ∃ L : Y → Fin 3 → ℂ,
    (∀ x ∈ A, ∀ i, Tendsto (changeNear f (σ x) (triangleAt (f x)) x (fun l => (w l).1 x) i)
      (𝓝[≠] chartAt ℂ x x) (𝓝 (L x i))) ∧ ∀ k, L (node k).1 = L (node k).2}
  zero_mem' := ⟨0, fun x _ i => tendsto_const_nhds.congr fun z =>
    (congrFun₂ (map_zero (changeNear f (σ x) (triangleAt (f x)) x)) i z).symm, fun _ => rfl⟩
  add_mem' := by
    rintro w w' ⟨L, hL, hLn⟩ ⟨L', hL', hLn'⟩
    exact ⟨L + L', fun x hx i => ((hL x hx i).add (hL' x hx i)).congr fun z =>
      (congrFun₂ (map_add (changeNear f (σ x) (triangleAt (f x)) x) _ _) i z).symm,
        fun k => congrArg₂ (· + ·) (hLn k) (hLn' k)⟩
  smul_mem' := by
    rintro c w ⟨L, hL, hLn⟩
    exact ⟨c • L, fun x hx i => ((hL x hx i).const_mul c).congr fun z =>
      (congrFun₂ (map_smul (changeNear f (σ x) (triangleAt (f x)) x) c _) i z).symm,
        fun k => congrArg (c • ·) (hLn k)⟩

/-- Germs with zeros of high order are germs of sections. -/
theorem mem_tangentGerms_of_eventuallyEq {N : ℕ} (hN : ∀ x ∈ A, ∀ i l, Tendsto
      (fun z => (z - chartAt ℂ x x) ^ N * changeOfFrame (σ x) (triangleAt (f x))
        (f ((chartAt ℂ x).symm z)) (Pi.single i 1) l) (𝓝[≠] chartAt ℂ x x) (𝓝 0))
    {w : Fin 3 → meromorphicGerms A} (hw : ∀ i, ∀ x ∈ A, ∃ H : ℂ → ℂ,
      AnalyticAt ℂ H (chartAt ℂ x x) ∧ (w i).1 x =ᶠ[𝓝[≠] chartAt ℂ x x]
        fun z => (z - chartAt ℂ x x) ^ N * H z) : w ∈ tangentGerms node f σ A := by
  choose! H hH hHw using hw
  refine ⟨0, fun x hxA i => ?_, fun _ => rfl⟩
  have h1 := tendsto_finsetSum Finset.univ fun l _ => (hN x hxA l i).mul
    ((hH l x hxA).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [zero_mul, Finset.sum_const_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_all.2 fun l => hHw l x hxA] with z hz
  rw [changeNear_apply, ← sum_apply_single_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [hz l]; ring

variable [RiemannSurface Y] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
  (hn : ∀ k, f (node k).1 = f (node k).2)

include hf hn

/-- **A section with poles, by its coefficients in one frame.** -/
theorem exists_mem_polarTangents_of_germs (hσ : IsGenericTriangle f σ)
    (hA : {y | f y ∉ (chart (σ y)).source} ⊆ A) (hnA : branches node ⊆ A) (hRA : R ⊆ A)
    {F : Fin 3 → Y → ℂ} (hF : ∀ i, ∀ y ∉ A, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F i) y)
    {g w : Fin 3 → meromorphicGerms A} (hg : ∀ i, ∀ x ∉ R, (g i).1 x = 0)
    (hw : w ∈ tangentGerms node f σ A) (h : ∀ i, ∀ x ∈ A,
      F i ∘ (chartAt ℂ x).symm =ᶠ[𝓝[≠] chartAt ℂ x x] fun z => (g i).1 x z + (w i).1 x z) :
    ∃ v ∈ polarTangents node f R, ∀ x ∈ R, ∀ i, ∃ c, Tendsto (fun z =>
      v (triangleAt (f x)) i ((chartAt ℂ x).symm z) -
        changeNear f (σ x) (triangleAt (f x)) x (fun l => (g l).1 x) i z)
          (𝓝[≠] chartAt ℂ x x) (𝓝 c) := by
  classical
  obtain ⟨L, hL, hLn⟩ := hw
  let v : Fin X.numTriangles → Fin 3 → Y → ℂ := fun ρ i y =>
    if y ∈ A then 0 else changeOfFrame (σ y) ρ (f y) (F · y) i
  have hsv : ∀ {y}, y ∉ A → f y ∈ (chart (σ y)).source := fun hy => not_not.1 fun h => hy (hA h)
  have hvg : ∀ x ∈ A, ∀ i, (fun z => v (triangleAt (f x)) i ((chartAt ℂ x).symm z))
      =ᶠ[𝓝[≠] chartAt ℂ x x] fun z =>
        changeNear f (σ x) (triangleAt (f x)) x (fun l => (g l).1 x) i z +
          changeNear f (σ x) (triangleAt (f x)) x (fun l => (w l).1 x) i z := fun x hxA i => by
    filter_upwards [eventually_chartAt_symm_notMem A.finite_toSet x,
      ((tendsto_chartAt_symm_punctured x).mono_right nhdsWithin_le_nhds).eventually
        (hσ.eventually_eq x), eventually_all.2 fun i => h i x hxA] with z h1 h2 h3
    refine (if_neg h1).trans ?_
    rw [h2]
    exact (congrFun (congrArg (changeOfFrame (σ x) (triangleAt (f x)) _) (funext h3)) i).trans
      (congrFun (map_add (changeOfFrame (σ x) (triangleAt (f x)) _) _ _) i)
  obtain ⟨v', hv', hvv'⟩ : ∃ v' ∈ polarTangents node f R, ∀ ρ i, ∀ y ∉ A,
      f y ∈ (chart ρ).source → v' ρ i y = v ρ i y := by
    refine exists_mem_polarTangents hf hn A.finite_toSet R.finite_toSet (v := v)
      (L := fun y => if y ∈ A then L y else (v (triangleAt (f y)) · y))
      (fun ρ i y hy hρ => ?_) (fun ρ ρ' y h1 h2 => ?_) (fun x hxR i => ?_) (fun x hx i => ?_)
      (fun y hy => if_neg hy) fun k => ?_
    · rw [mem_union, not_or] at hy
      have h1 := hsv hy.1
      refine (MDifferentiableAt.sum (t := Finset.univ) fun l _ =>
        (mdifferentiableAt_changeOfFrame hf h1 hρ (Pi.single l 1) i).mul
          (hF l y hy.1)).congr_of_eventuallyEq ?_
      filter_upwards [A.finite_toSet.isClosed.isOpen_compl.mem_nhds hy.1, hσ.eventually_eq y]
        with x h2 h3
      refine (if_neg h2).trans ?_
      rw [h3, ← sum_apply_single_mul, Finset.sum_apply]
      rfl
    · by_cases hy : y ∈ A
      · simp only [v, if_pos hy]
        exact (map_zero _).symm
      · simp only [v, if_neg hy]
        exact (changeOfFrame_changeOfFrame (hsv hy) h1 h2 _).symm
    · have hxA := hRA hxR
      exact ((meromorphicAt_changeNear_symm hf hσ (fun i => (g i).2 x hxA) i).add
        (meromorphicAt_changeNear_symm hf hσ (fun i => (w i).2 x hxA) i)).congr (hvg x hxA i).symm
    · have h0 : (fun l => (g l).1 x) = 0 := funext fun l => hg l x hx.2
      have h1 := (hL x hx.1 i).congr'
          (f₂ := fun z => v (triangleAt (f x)) i ((chartAt ℂ x).symm z)) (by
        filter_upwards [hvg x hx.1 i] with z hz
        rw [hz, h0, map_zero, Pi.zero_apply, Pi.zero_apply, zero_add])
      rw [if_pos (Finset.mem_coe.1 hx.1)]
      refine (h1.comp (tendsto_chartAt_punctured x)).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_source.mem_nhds
        (mem_chart_source ℂ x))] with y hy
      simp only [Function.comp_apply, (chartAt ℂ x).left_inv hy]
    · have h1 : (node k).1 ∈ A := hnA (.inl ⟨k, rfl⟩)
      have h2 : (node k).2 ∈ A := hnA (.inr ⟨k, rfl⟩)
      rw [if_pos h1, if_pos h2, hLn k]
  refine ⟨v', hv', fun x hxR i => ⟨L x i, (hL x (hRA hxR) i).congr' ?_⟩⟩
  filter_upwards [hvg x (hRA hxR) i, eventually_mem_source_inter hf hσ x,
    eventually_chartAt_symm_notMem A.finite_toSet x] with z h1 h2 h3
  rw [hvv' _ _ _ h3 h2.1, h1, add_sub_cancel_left]

/-- **Sections with given polar parts**: those that are orthogonal to the regular differentials. -/
theorem exists_polarTangent [CompactSpace Y] [Finite κ]
    (hinj : Function.Injective fun p : κ × Bool => if p.2 then (node p.1).2 else (node p.1).1)
    {u : Y → Fin 3 → ℂ → ℂ}
    (hu : ∀ x ∈ R, ∀ i, _root_.MeromorphicAt (u x i) (chartAt ℂ x x))
    (h : ∀ θ ∈ tangentForms node f, ∑ x ∈ R, residue (fun z => ∑ i, u x i z *
      θ (triangleAt (f x)) i (chartMem x) z) (chartAt ℂ x x) = 0) :
    ∃ v ∈ polarTangents node f R, ∀ x ∈ R, ∀ i, ∃ c, Tendsto (fun z =>
      v (triangleAt (f x)) i ((chartAt ℂ x).symm z) - u x i z) (𝓝[≠] chartAt ℂ x x) (𝓝 c) := by
  classical
  obtain ⟨σ, hσ, A, hA, hSA⟩ := exists_isGenericTriangle_finset hf
    (((finite_range _).union (finite_range _) : (branches node).Finite).union R.finite_toSet)
  have hnA := subset_union_left.trans hSA
  have hRA : R ⊆ A := Finset.coe_subset.1 (subset_union_right.trans hSA)
  -- from the frame at the point to that of `σ`, and back
  have hCD : ∀ x w i, changeNear f (σ x) (triangleAt (f x)) x
      (changeNear f (triangleAt (f x)) (σ x) x w) i =ᶠ[𝓝[≠] chartAt ℂ x x] w i := fun x w i => by
    filter_upwards [eventually_mem_source_inter hf hσ x] with z h1
    have h3 := changeOfFrame_changeOfFrame h1.1 h1.2 h1.1 (w · z)
    rw [changeOfFrame_self] at h3
    exact congrFun h3 i
  let g : Fin 3 → meromorphicGerms A := fun i =>
    ⟨fun x => if x ∈ R then changeNear f (triangleAt (f x)) (σ x) x (u x) i else 0, fun x _ => by
      by_cases hxR : x ∈ R
      · simp only [if_pos hxR]
        exact meromorphicAt_changeNear hf hσ (hu x hxR) i
      · simp only [if_neg hxR]
        exact MeromorphicAt.const 0 _⟩
  have hgR : ∀ {x}, x ∈ R → ∀ i, (g i).1 x = changeNear f (triangleAt (f x)) (σ x) x (u x) i :=
    fun hx i => if_pos hx
  have hg0 : ∀ i, ∀ x ∉ R, (g i).1 x = 0 := fun i x hx => if_neg hx
  obtain ⟨N, hN⟩ := exists_tendsto_pow_mul_changeOfFrame A hf hσ
  obtain ⟨F, hF, w, hw, hFw⟩ := exists_functions_of_conditions N
    (W := tangentGerms node f σ A) (fun w => mem_tangentGerms_of_eventuallyEq hN) (g := g)
    fun ω hω => by
      obtain ⟨θ, hθ, hθω⟩ := exists_mem_tangentForms_of_orthogonal hf hσ hn hinj hA hnA ω
        fun K hK hKn => hω (fun i => ⟨fun x => changeNear f (triangleAt (f x)) (σ x) x (K x) i,
          fun x _ => meromorphicAt_changeNear hf hσ (fun i => (hK x i).meromorphicAt) i⟩)
            ⟨fun x i => K x i (chartAt ℂ x x), fun x _ i =>
              ((hK x i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
                (hCD x (K x) i).symm, fun k => funext (hKn k)⟩
      rw [← h θ hθ, Finset.sum_comm, ← Finset.sum_subset hRA fun x _ hxR => ?_]
      · refine Finset.sum_congr rfl fun x hxR => ?_
        rw [← residue_sum Finset.univ (F := fun i z => (g i).1 x z * (ω i).1 (chartMem x) z)
          fun i _ => ((g i).2 x (hRA hxR)).mul ((ω i).2.2 x (hRA hxR))]
        refine residue_congr ?_
        filter_upwards [eventually_sum_spreadForm_mul (A := A) hf hσ (fun i => (ω i).1) x,
          eventually_chartAt_symm_notMem A.finite_toSet x, mem_nhdsWithin_of_mem_nhds
            ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))] with z h1 h2 h3
        simp only [hgR hxR]
        refine (h1 (u x)).symm.trans (Finset.sum_congr rfl fun l _ => ?_)
        rw [hθω _ _ (chartMem x) z h3 h2, mul_comm]
      · simp only [hg0 _ x hxR, Pi.zero_apply, zero_mul]
        exact Finset.sum_eq_zero fun i _ => residue_eq_zero_of_analyticAt analyticAt_const
  obtain ⟨v, hv, hvR⟩ := exists_mem_polarTangents_of_germs hf hn hσ hA hnA hRA hF hg0 hw hFw
  refine ⟨v, hv, fun x hxR i => (hvR x hxR i).imp fun c hc => hc.congr' ?_⟩
  filter_upwards [hCD x (u x) i] with z hz
  simp only [hgR hxR]
  exact congrArg _ hz

end GromovWitten.ToricTriangulation
