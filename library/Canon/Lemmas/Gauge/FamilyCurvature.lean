/-
The curvature of the form of a family of Lie-algebra valued one-forms.
-/
import Canon.Geometry.Manifold.ChernSimons.Form
import Canon.Lemmas.Gauge.FormInChart
import Canon.Lemmas.LinearAlgebra.AlternatizationPairs

/-!
# The curvature of a family of one-forms

A family `θ` of one-forms on `X` with values in a Lie algebra and parameters in a normed space `W`
is a one-form on `W × X` without component along `W`.  Its curvature on a parameter direction `u`
and a vector `v` of `X` is the derivative of `θ v` along `u`, and it vanishes on two parameter
directions.

## Main results

* `LieGroup.curvatureForm_family_mixed`, `LieGroup.curvatureForm_family_parameter`.
* `LieGroup.chernWeilForm_family`: the Chern–Weil form of degree four on two parameter directions
  and two vectors of `X`.
* `LieGroup.differentiableWithinAt_formInChart_family`: smooth families qualify.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace LieGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {HX : Type} [TopologicalSpace HX]
  {J : ModelWithCorners ℝ F HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The one-form on `W × X` of a family of one-forms on `X`, with no component along `W`. -/
def familyForm (θ : W → ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (z : W × X) :
    TangentSpace (𝓘(ℝ, W).prod J) z →L[ℝ] GroupLieAlgebra I G :=
  θ z.1 z.2 ∘L mfderiv (𝓘(ℝ, W).prod J) J Prod.snd z

/-- The bracket of the Lie algebra of a group vanishes on zero. -/
theorem groupLieAlgebra_zero_lie (b : GroupLieAlgebra I G) :
    ⁅@id (GroupLieAlgebra I G) (0 : E), b⁆ = 0 := by
  rw [GroupLieAlgebra.bracket_def,
    show mulInvariantVectorField (@id (GroupLieAlgebra I G) (0 : E)) = 0 from
      funext fun g => map_zero _, VectorField.mlieBracket_zero_left]
  rfl

/-- The Chern–Weil form of degree four is the pairing of the curvature with itself over the three
splittings of four vectors into pairs. -/
theorem chernWeilForm_apply_four [LieGroup I ∞ G] [FiniteDimensional ℝ E] [IsManifold J ∞ X]
    (pol : invariantForms I G 2) (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (x : X)
    (v : Fin 4 → TangentSpace J x) :
    invariantForms.chernWeilForm I J pol Θ x v =
      2 * (pol.1 ![curvatureForm I J Θ x (v 0) (v 1), curvatureForm I J Θ x (v 2) (v 3)] -
        pol.1 ![curvatureForm I J Θ x (v 0) (v 2), curvatureForm I J Θ x (v 1) (v 3)] +
        pol.1 ![curvatureForm I J Θ x (v 0) (v 3), curvatureForm I J Θ x (v 1) (v 2)]) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : LieGroup I (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  have hA : ∀ a b : TangentSpace J x,
      curvatureForm I J Θ x a b = -curvatureForm I J Θ x b a := fun a b => by
    set f := extDerivWithin (formInChart I J Θ x) (range J) (extChartAt J x x)
    have h := f.toAlternatingMap.map_swap (v := (![b, a] : Fin 2 → F)) (i := 0) (j := 1)
      (by decide)
    rw [show (![b, a] : Fin 2 → F) ∘ Equiv.swap 0 1 = ![a, b] by
      funext i; fin_cases i <;> rfl] at h
    show @id (GroupLieAlgebra I G) (f ![a, b]) + ⁅Θ x a, Θ x b⁆ =
      -(@id (GroupLieAlgebra I G) (f ![b, a]) + ⁅Θ x b, Θ x a⁆)
    rw [show f ![a, b] = -f ![b, a] from h, neg_add, lie_skew]
    rfl
  have hB : ∀ a b : GroupLieAlgebra I G, pol.1 ![a, b] = pol.1 ![b, a] := fun a b => by
    rw [← pol.2.1 (Equiv.swap 0 1) ![a, b]]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hneg : ∀ a b : GroupLieAlgebra I G, pol.1 ![-a, b] = -pol.1 ![a, b] := fun a b => by
    have e : ∀ c, Function.update ![a, b] 0 c = ![c, b] := fun c => by
      funext i; fin_cases i <;> rfl
    simpa [e] using pol.1.map_update_neg ![a, b] 0 a
  have hm : ∀ w : Fin 4 → TangentSpace J x, chernWeilProduct I J pol Θ x w =
      pol.1 ![curvatureForm I J Θ x (w 0) (w 1), curvatureForm I J Θ x (w 2) (w 3)] := fun w => by
    refine congrArg pol.1 (funext fun i => ?_)
    fin_cases i
    · exact congrArg₂ (fun a b : GroupLieAlgebra I G => a + b)
        (congrArg (extDerivWithin (formInChart I J Θ x) (range J) (extChartAt J x x))
          (funext fun j => by fin_cases j <;> rfl)) rfl
    · exact congrArg₂ (fun a b : GroupLieAlgebra I G => a + b)
        (congrArg (extDerivWithin (formInChart I J Θ x) (range J) (extChartAt J x x))
          (funext fun j => by fin_cases j <;> rfl)) rfl
  show ((2 ^ 2 : ℝ)⁻¹ • MultilinearMap.alternatization (chernWeilProduct I J pol Θ x).1) v = _
  rw [AlternatingMap.smul_apply, MultilinearMap.alternatization_bilinear_pairs
    (chernWeilProduct I J pol Θ x).1 (curvatureForm I J Θ x) (fun a b => pol.1 ![a, b]) hA hB hneg
    hm v, smul_eq_mul]
  ring

variable (θ : W → ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G)

theorem familyForm_apply (z : W × X) (u : W × F) : familyForm θ z u = θ z.1 z.2 u.2 := by
  rw [familyForm, mfderiv_snd]
  rfl

variable [IsManifold J ∞ X]

/-- The chart expression of the family form at a chart point. -/
theorem formInChart_familyForm (w : W) (x : X) {z : W × F} (hz : z.2 ∈ (extChartAt J x).target)
    (d : W × F) :
    formInChart I (𝓘(ℝ, W).prod J) (familyForm θ) (w, x) z ![d] =
      @id E (θ z.1 ((extChartAt J x).symm z.2)
        (mfderivWithin 𝓘(ℝ, F) J (extChartAt J x).symm (range J) z.2 d.2)) := by
  set σ := extChartAt (𝓘(ℝ, W).prod J) ((w, x) : W × X)
  have hσsymm : σ.symm z = (z.1, (extChartAt J x).symm z.2) := by
    simp only [σ]
    rw [extChartAt_prod, extChartAt_model_space_eq_id]
    rfl
  have hcomp : (Prod.snd : W × X → X) ∘ σ.symm = (extChartAt J x).symm ∘ Prod.snd := by
    simp only [σ]
    rw [extChartAt_prod, extChartAt_model_space_eq_id]
    rfl
  have hz' : z ∈ σ.target := by
    simp only [σ]
    rw [extChartAt_prod, extChartAt_model_space_eq_id]
    exact ⟨mem_univ _, hz⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, W × F) (range (𝓘(ℝ, W).prod J)) z :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      ((𝓘(ℝ, W).prod J).uniqueDiffOn _ (extChartAt_target_subset_range _ hz'))
  have hsnd : MDifferentiableWithinAt 𝓘(ℝ, W × F) 𝓘(ℝ, F) Prod.snd
      (range (𝓘(ℝ, W).prod J)) z :=
    differentiableWithinAt_snd.mdifferentiableWithinAt
  have h1 := mfderiv_comp_mfderivWithin z (g := Prod.snd) mdifferentiableAt_snd
    (mdifferentiableWithinAt_extChartAt_symm hz') hu
  have h2 := mfderivWithin_comp z (g := (extChartAt J x).symm) (u := range J)
    (mdifferentiableWithinAt_extChartAt_symm hz) hsnd
    (fun y hy => by rw [ModelWithCorners.range_prod] at hy; exact hy.2) hu
  have h3 : mfderivWithin 𝓘(ℝ, W × F) 𝓘(ℝ, F) Prod.snd (range (𝓘(ℝ, W).prod J)) z =
      ContinuousLinearMap.snd ℝ W F := by
    rw [mfderivWithin_eq_fderivWithin]
    exact fderivWithin_snd (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1 hu)
  rw [hcomp, h2, h3, mfderiv_snd] at h1
  show familyForm θ (σ.symm z)
    (mfderivWithin 𝓘(ℝ, W × F) (𝓘(ℝ, W).prod J) σ.symm (range (𝓘(ℝ, W).prod J)) z d) = _
  refine (familyForm_apply θ _ _).trans ((congrArg (θ (σ.symm z).1 (σ.symm z).2)
    (DFunLike.congr_fun h1 d).symm).trans ?_)
  have key : ∀ (p : W × X) (v : F), p = (z.1, (extChartAt J x).symm z.2) →
      θ p.1 p.2 v = θ z.1 ((extChartAt J x).symm z.2) v := fun p v hp => by subst hp; rfl
  exact key _ _ hσsymm

/-- Along the line in the parameter through a chart point the chart expression of the family form
is the family on the vector of `X`. -/
theorem formInChart_familyForm_line (w u : W) (x : X) (t : ℝ) (d : W × F) :
    formInChart I (𝓘(ℝ, W).prod J) (familyForm θ) (w, x) (w + t • u, extChartAt J x x) ![d] =
      @id E (θ (w + t • u) x d.2) := by
  rw [formInChart_familyForm θ w x (mem_extChartAt_target x)]
  have key : ∀ (p : X) (v : F), p = x → v = d.2 →
      θ (w + t • u) p v = θ (w + t • u) x d.2 := fun p v hp hv => by subst hp hv; rfl
  exact key _ _ (extChartAt_to_inv x)
    (DFunLike.congr_fun (mfderivWithin_range_extChartAt_symm (I := J) (x := x)) d.2)

variable {w : W} {x : X}

/-- The derivative of the chart expression along a parameter direction. -/
theorem fderivWithin_formInChart_familyForm
    (hd : DifferentiableWithinAt ℝ (formInChart I (𝓘(ℝ, W).prod J) (familyForm θ) (w, x))
      (range (𝓘(ℝ, W).prod J)) (extChartAt (𝓘(ℝ, W).prod J) (w, x) (w, x)))
    (u : W) (d : W × F) {a : E} (ha : HasDerivAt (fun t : ℝ => @id E (θ (w + t • u) x d.2)) a 0) :
    fderivWithin ℝ (fun z => formInChart I (𝓘(ℝ, W).prod J) (familyForm θ) (w, x) z ![d])
      (range (𝓘(ℝ, W).prod J)) (extChartAt (𝓘(ℝ, W).prod J) (w, x) (w, x)) ((u, 0) : W × F) =
        a := by
  have hf := (hd.continuousAlternatingMap_apply_const ![d]).hasFDerivWithinAt
  have hg : HasDerivAt (fun t : ℝ => ((w + t • u, extChartAt J x x) : W × F))
      ((u, 0) : W × F) 0 :=
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w :
      HasDerivAt (fun t : ℝ => w + t • u) u 0).prodMk (hasDerivAt_const _ _)
  have hmaps : MapsTo (fun t : ℝ => ((w + t • u, extChartAt J x x) : W × F)) univ
      (range (𝓘(ℝ, W).prod J)) := fun t _ => by
    rw [ModelWithCorners.range_prod]
    exact ⟨⟨_, rfl⟩, extChartAt_target_subset_range x (mem_extChartAt_target x)⟩
  have hc : extChartAt (𝓘(ℝ, W).prod J) ((w, x) : W × X) (w, x) = (w, extChartAt J x x) := by
    rw [extChartAt_prod, extChartAt_model_space_eq_id]
    rfl
  have hcomp := hf.comp_hasDerivWithinAt_of_eq (x := 0) hg.hasDerivWithinAt hmaps
    (by rw [hc, zero_smul, add_zero])
  rw [Function.comp_def] at hcomp
  simp only [formInChart_familyForm_line] at hcomp
  exact (hasDerivWithinAt_univ.1 hcomp).unique ha

omit [IsManifold J ∞ X] in
/-- The exterior derivative of the chart expression in terms of directional derivatives. -/
theorem extDerivWithin_formInChart_familyForm
    (hd : DifferentiableWithinAt ℝ (formInChart I (𝓘(ℝ, W).prod J) (familyForm θ) (w, x))
      (range (𝓘(ℝ, W).prod J)) (extChartAt (𝓘(ℝ, W).prod J) (w, x) (w, x))) (p q : W × F) :
    extDerivWithin (formInChart I (𝓘(ℝ, W).prod J) (familyForm θ) (w, x))
        (range (𝓘(ℝ, W).prod J)) (extChartAt (𝓘(ℝ, W).prod J) (w, x) (w, x)) ![p, q] =
      fderivWithin ℝ (fun z => formInChart I (𝓘(ℝ, W).prod J) (familyForm θ) (w, x) z ![q])
          (range (𝓘(ℝ, W).prod J)) (extChartAt (𝓘(ℝ, W).prod J) (w, x) (w, x)) p -
        fderivWithin ℝ (fun z => formInChart I (𝓘(ℝ, W).prod J) (familyForm θ) (w, x) z ![p])
          (range (𝓘(ℝ, W).prod J)) (extChartAt (𝓘(ℝ, W).prod J) (w, x) (w, x)) q := by
  have hr0 : Fin.removeNth 0 ![p, q] = ![q] := by funext i; fin_cases i; rfl
  have hr1 : Fin.removeNth 1 ![p, q] = ![p] := by funext i; fin_cases i; rfl
  rw [extDerivWithin_apply hd ((𝓘(ℝ, W).prod J).uniqueDiffOn _
    (extChartAt_target_subset_range _ (mem_extChartAt_target _))), Fin.sum_univ_two, hr0, hr1]
  simp [sub_eq_add_neg]

/-- The chart expression vanishes on a parameter direction. -/
theorem fderivWithin_formInChart_familyForm_parameter (u : W) :
    fderivWithin ℝ (fun z => formInChart I (𝓘(ℝ, W).prod J) (familyForm θ) (w, x) z
        ![((u, 0) : W × F)]) (range (𝓘(ℝ, W).prod J))
      (extChartAt (𝓘(ℝ, W).prod J) (w, x) (w, x)) = 0 := by
  set σ := extChartAt (𝓘(ℝ, W).prod J) ((w, x) : W × X)
  have h0 : ∀ z ∈ σ.target, formInChart I (𝓘(ℝ, W).prod J) (familyForm θ) (w, x) z
      ![((u, 0) : W × F)] = 0 := fun z hz => by
    simp only [σ] at hz
    rw [extChartAt_prod] at hz
    rw [formInChart_familyForm θ w x hz.2]
    exact (congrArg _ (map_zero _)).trans (map_zero _)
  have hev : (fun z => formInChart I (𝓘(ℝ, W).prod J) (familyForm θ) (w, x) z
      ![((u, 0) : W × F)]) =ᶠ[𝓝[range (𝓘(ℝ, W).prod J)] (σ (w, x))] fun _ => 0 :=
    eventually_of_mem (extChartAt_target_mem_nhdsWithin _) h0
  rw [hev.fderivWithin_eq (h0 _ (mem_extChartAt_target _))]
  exact fderivWithin_const_apply _

variable [LieGroup I ∞ G]

/-- The curvature of a family form on a parameter direction and a vector of `X`. -/
theorem curvatureForm_family_mixed
    (hd : DifferentiableWithinAt ℝ (formInChart I (𝓘(ℝ, W).prod J) (familyForm θ) (w, x))
      (range (𝓘(ℝ, W).prod J)) (extChartAt (𝓘(ℝ, W).prod J) (w, x) (w, x)))
    (u : W) (v : F) {a : GroupLieAlgebra I G}
    (ha : HasDerivAt (fun t : ℝ => @id E (θ (w + t • u) x v)) (@id E a) 0) :
    curvatureForm I (𝓘(ℝ, W).prod J) (familyForm θ) (w, x) ((u, 0) : W × F) ((0, v) : W × F) =
      a := by
  have hB : familyForm θ (w, x) ((u, 0) : W × F) = @id (GroupLieAlgebra I G) (0 : E) :=
    (familyForm_apply θ _ _).trans (map_zero _)
  show @id (GroupLieAlgebra I G) (extDerivWithin
    (formInChart I (𝓘(ℝ, W).prod J) (familyForm θ) (w, x)) _ _ _) + ⁅_, _⁆ = _
  rw [hB, groupLieAlgebra_zero_lie, add_zero,
    extDerivWithin_formInChart_familyForm θ hd,
    fderivWithin_formInChart_familyForm θ hd u _ ha,
    fderivWithin_formInChart_familyForm_parameter]
  exact sub_zero _

/-- The curvature of a family form vanishes on two parameter directions. -/
theorem curvatureForm_family_parameter
    (hd : DifferentiableWithinAt ℝ (formInChart I (𝓘(ℝ, W).prod J) (familyForm θ) (w, x))
      (range (𝓘(ℝ, W).prod J)) (extChartAt (𝓘(ℝ, W).prod J) (w, x) (w, x))) (u u' : W) :
    curvatureForm I (𝓘(ℝ, W).prod J) (familyForm θ) (w, x) ((u, 0) : W × F) ((u', 0) : W × F) =
      @id (GroupLieAlgebra I G) (0 : E) := by
  have hB : familyForm θ (w, x) ((u, 0) : W × F) = @id (GroupLieAlgebra I G) (0 : E) :=
    (familyForm_apply θ _ _).trans (map_zero _)
  show @id (GroupLieAlgebra I G) (extDerivWithin
    (formInChart I (𝓘(ℝ, W).prod J) (familyForm θ) (w, x)) _ _ _) + ⁅_, _⁆ = _
  rw [hB, groupLieAlgebra_zero_lie, add_zero,
    extDerivWithin_formInChart_familyForm θ hd, fderivWithin_formInChart_familyForm_parameter,
    fderivWithin_formInChart_familyForm_parameter]
  simp

/-- **The Chern–Weil form of degree four of a family form** on two parameter directions and two
vectors of `X`. -/
theorem chernWeilForm_family [FiniteDimensional ℝ E] (pol : invariantForms I G 2)
    (hd : DifferentiableWithinAt ℝ (formInChart I (𝓘(ℝ, W).prod J) (familyForm θ) (w, x))
      (range (𝓘(ℝ, W).prod J)) (extChartAt (𝓘(ℝ, W).prod J) (w, x) (w, x)))
    (u u' : W) (v v' : F) {a a' b b' : GroupLieAlgebra I G}
    (ha : HasDerivAt (fun t : ℝ => @id E (θ (w + t • u) x v)) (@id E a) 0)
    (ha' : HasDerivAt (fun t : ℝ => @id E (θ (w + t • u) x v')) (@id E a') 0)
    (hb : HasDerivAt (fun t : ℝ => @id E (θ (w + t • u') x v)) (@id E b) 0)
    (hb' : HasDerivAt (fun t : ℝ => @id E (θ (w + t • u') x v')) (@id E b') 0) :
    invariantForms.chernWeilForm I (𝓘(ℝ, W).prod J) pol (familyForm θ) (w, x)
        ![((u, 0) : W × F), (u', 0), (0, v), (0, v')] =
      -2 * (pol.1 ![a, b'] - pol.1 ![a', b]) := by
  rw [chernWeilForm_apply_four pol]
  simp only [Matrix.cons_val]
  rw [curvatureForm_family_parameter θ hd, curvatureForm_family_mixed θ hd u v ha,
    curvatureForm_family_mixed θ hd u v' ha', curvatureForm_family_mixed θ hd u' v hb,
    curvatureForm_family_mixed θ hd u' v' hb',
    show pol.1 ![@id (GroupLieAlgebra I G) (0 : E), _] = 0 from pol.1.map_coord_zero 0 rfl]
  ring

omit [LieGroup I ∞ G] in
/-- The form of a family that is smooth in the parameter and the tangent vector together is
smooth. -/
theorem contMDiff_familyForm
    (hθ : ContMDiff (𝓘(ℝ, W).prod J.tangent) 𝓘(ℝ, E) ∞
      fun z : W × TangentBundle J X => @id E (θ z.1 z.2.1 z.2.2)) :
    ContMDiff (𝓘(ℝ, W).prod J).tangent 𝓘(ℝ, E) ∞
      fun v : TangentBundle (𝓘(ℝ, W).prod J) (W × X) => @id E (familyForm θ v.1 v.2) :=
  hθ.comp (((contMDiff_fst.comp (contMDiff_proj (TangentSpace (𝓘(ℝ, W).prod J)))).prodMk
    (contMDiff_snd.contMDiff_tangentMap (n := ∞) (by simp))))

omit [LieGroup I ∞ G] in
/-- The chart expression of a smooth family form is differentiable. -/
theorem differentiableWithinAt_formInChart_family
    (hθ : ContMDiff (𝓘(ℝ, W).prod J.tangent) 𝓘(ℝ, E) ∞
      fun z : W × TangentBundle J X => @id E (θ z.1 z.2.1 z.2.2)) (z : W × X) :
    DifferentiableWithinAt ℝ (formInChart I (𝓘(ℝ, W).prod J) (familyForm θ) z)
      (range (𝓘(ℝ, W).prod J)) (extChartAt (𝓘(ℝ, W).prod J) z z) :=
  differentiableWithinAt_formInChart (contMDiff_familyForm θ hθ) z

end LieGroup
