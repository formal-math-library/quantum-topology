import Canon.Lemmas.GromovWitten.BehrendFantechi.ExpansionZero
import Canon.Lemmas.GromovWitten.PointSurface.LinePullback

/-!
# Residues of principal parts

Let `X'` be a curve with a morphism `g` to a scheme `X` over the projective line.  A function `T` on
an open subset of `X` and a point of `X'` give the principal part `(T - T(x)) ^ (-k - 1) e`, where
`e` is a frame of the tautological line.  The residue of its product with a differential with values
in `O(1)` is a coefficient of the expansion of the differential in `T`.

## Main results

* `GromovWitten.IsPointSurface.residueAt_principalPart`
-/

open CategoryTheory AlgebraicGeometry Filter Set Topology RiemannSurface TopologicalRecursion
open StableMappingClass.Moduli FurtherNotions.StableMap StatementNotions StatementNotions.SchemePoints
open AlgebraicGeometry.Scheme.ValuedPoints (evalOrZero)
open ClassicalLanglands (cocycleSections restrictFun)
open FurtherTheory (AnalyticPoints.map)
open FurtherTheory.AnalyticPoints (evalHom_map map_mem_pointsIn)
open GromovWitten.FixedMaps
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- The residue of a product with a section that is the quotient of the frame by a power of
`T - T(x)`. -/
theorem FixedMaps.residueAt_lineProduct_eq_taylorResidue {Y κ : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {l : ℤ} (hφ : Continuous φ)
    {v : Bool → Y → ℂ} (hv : ∀ y (z : ℂ), z ≠ 0 → φ y = z → v false y = z ^ l * v true y)
    {θ : Bool → atlas ℂ Y → ℂ → ℂ} (hθ : θ ∈ lineForms node φ (-l)) {b : Bool} {x : Y}
    (hb : φ x ≠ framePole b) {T : Y → ℂ} {k : ℕ}
    (h : ∀ᶠ y in 𝓝[≠] x, (T y - T x) ^ (k + 1) * v b y = 1) :
    residueAt (lineProduct φ v θ) x = taylorResidue b T k x θ := by
  have hx : (chartMem x).1.symm (chartAt ℂ x x) = x := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  refine residue_congr ?_
  filter_upwards [(tendsto_chartAt_symm_punctured x).eventually h,
    mem_nhdsWithin_of_mem_nhds (lineProduct_eventuallyEq (e := chartMem x) hv hθ hφ
      (mem_chart_target ℂ x) (by rwa [hx]))] with z h1 h2
  rw [h2, div_eq_inv_mul, eq_inv_of_mul_eq_one_right h1]

variable {X X' : Over (Spec (CommRingCat.of ℂ))} {φ : X ⟶ projectiveLine ℂ}
  {φ' : X' ⟶ projectiveLine ℂ} {g : X' ⟶ X} {V : X.left.Opens} {W : X'.left.Opens}
  {n : ℕ} {N : NodalCurve n} {q : N.carrier → analyticPoints X'} {f : N.carrier → OnePoint ℂ}

/-- The values of a multiple of a section. -/
theorem sectionValues_smul (τ : Γ(X'.left, W)) (s : Γ(pullbackTautologicalLine φ'.left, W))
    {b : Bool} {x : N.carrier} (hx : q x ∈ pointsIn W) :
    sectionValues q (τ • s) b x = evalOrZero τ (q x) * sectionValues q s b x := by
  by_cases hb : q x ∈ pointsIn (W ⊓ φ'.left ⁻¹ᵁ standardChart ℂ (cond b 1 0))
  · rw [sectionValues, sectionValues, evalOrZero_of_mem _ hb, evalOrZero_of_mem _ hb,
      evalOrZero_of_mem _ hx, ← evalHom_res inf_le_left _ hb τ]
    exact map_mul (evalHom (q x) hb) (restrictFun inf_le_left τ) (frameCoefficient s b)
  · have h0 (r : Γ(pullbackTautologicalLine φ'.left, W)) : sectionValues q r b x = 0 := dif_neg hb
    rw [h0, h0, mul_zero]

/-- The frame has the value `1`. -/
theorem sectionValues_tautologicalFrame {q : N.carrier → analyticPoints X} {b : Bool}
    {x : N.carrier} (hx : q x ∈ pointsIn (φ.left ⁻¹ᵁ standardChart ℂ (cond b 1 0))) :
    sectionValues q (tautologicalFrame φ.left (cond b 1 0)) b x = 1 := by
  have h1 : q x ∈ pointsIn (φ.left ⁻¹ᵁ standardChart ℂ (cond b 1 0) ⊓
    φ.left ⁻¹ᵁ standardChart ℂ (cond b 1 0)) := (pointsIn_inf _ _).ge ⟨hx, hx⟩
  have h2 : frameCoefficient (tautologicalFrame φ.left (cond b 1 0)) b = 1 :=
    tautologicalTransition_self φ.left (cond b 1 0)
  rw [sectionValues, h2, evalOrZero_of_mem _ h1, map_one]

/-- The values of a section that is the quotient of the frame by a function. -/
theorem mul_sectionValues_tautologicalPullback (h : g.left ≫ φ.left = φ'.left)
    (hf : ∀ x, AnalyticPoints.map φ' (q x) = lineSphere (f x)) {b : Bool}
    (hV : V ≤ φ.left ⁻¹ᵁ standardChart ℂ (cond b 1 0)) (hW : W ≤ g.left ⁻¹ᵁ V) {τ : Γ(X'.left, W)}
    {s : Γ((Scheme.Modules.pullback g.left).obj (pullbackTautologicalLine φ.left), W)}
    (hs : τ • s = Scheme.Modules.pullbackSectionHom g.left _ hW
      ((pullbackTautologicalLine φ.left).res hV (tautologicalFrame φ.left (cond b 1 0))))
    {x : N.carrier} (hx : q x ∈ pointsIn W) :
    evalOrZero τ (q x) * sectionValues q ((tautologicalPullback h).app W s) b x = 1 := by
  have hxV : AnalyticPoints.map g (q x) ∈ pointsIn V := map_mem_pointsIn.2 (pointsIn_mono hW hx)
  have hf' (x : N.carrier) : AnalyticPoints.map φ (AnalyticPoints.map g (q x)) =
      lineSphere (f x) := by
    rw [← hf]
    exact toHom_injective ((Category.assoc _ _ _).trans (congrArg _ h))
  let e := (pullbackTautologicalLine φ.left).res hV (tautologicalFrame φ.left (cond b 1 0))
  have h1 : (tautologicalPullback h).app W (Scheme.Modules.pullbackSectionHom g.left _ hW e) =
      (pullbackTautologicalLine φ'.left).res hW ((tautologicalPullbackHom h).app V e) :=
    (Scheme.Modules.res_app _ hW _).symm.trans (congrArg _
      (Scheme.Modules.homEquiv_symm_app_pullbackSec g.left _ _ e))
  rw [← sectionValues_smul _ _ hx, ← Scheme.Modules.Hom.app_smul, hs, h1]
  refine (sectionValues_res (U := g.left ⁻¹ᵁ V) hf hW _ hx).trans ?_
  rw [sectionValues_tautologicalPullbackHom h]
  exact (sectionValues_res hf' hV _ hxV).trans
    (sectionValues_tautologicalFrame (pointsIn_mono hV hxV))

/-- **The residue of a principal part** is a coefficient of the expansion of the differential. -/
theorem IsPointSurface.residueAt_principalPart [IsProper X'.hom]
    (hX' : ∀ x, HasAxesChart X'.hom x) (hN : IsPointSurface N q)
    (hf : ∀ x, AnalyticPoints.map φ' (q x) = lineSphere (f x)) (hfc : Continuous f)
    (h : g.left ≫ φ.left = φ'.left) {W₀ W₁ : X'.left.Opens} (hW : W₀ ⊔ W₁ = ⊤)
    (hWV : W₀ ≤ g.left ⁻¹ᵁ V) {b : Bool} (hV : V ≤ φ.left ⁻¹ᵁ standardChart ℂ (cond b 1 0))
    {T : Γ(X.left, V)} {k : ℕ} {x : N.carrier}
    {s : Γ((Scheme.Modules.pullback g.left).obj (pullbackTautologicalLine φ.left), W₀ ⊓ W₁)}
    (hs : (g.left.appLE V (W₀ ⊓ W₁) (inf_le_left.trans hWV) T -
        Scheme.Modules.baseToSections X'.hom (W₀ ⊓ W₁)
          (evalOrZero T (AnalyticPoints.map g (q x)))) ^ (k + 1) • s =
      Scheme.Modules.pullbackSectionHom g.left _ (inf_le_left.trans hWV)
        ((pullbackTautologicalLine φ.left).res hV (tautologicalFrame φ.left (cond b 1 0))))
    (hx : q x ∉ pointsIn W₁) (hfin : {y | q y ∉ pointsIn W₁}.Finite)
    {θ : Bool → atlas ℂ N.carrier → ℂ → ℂ} (hθ : θ ∈ lineForms N.node f 1) :
    residueAt (lineProduct f (sectionValues q ((tautologicalPullback h).app _ s)) θ) x =
      taylorResidue b (fun y => evalOrZero T (AnalyticPoints.map g (q y))) k x θ := by
  have hx0 : q x ∈ pointsIn W₀ := (mem_pointsIn_or_of_sup_eq_top hW _).resolve_right hx
  refine residueAt_lineProduct_eq_taylorResidue (l := -1) hfc
    (fun y z hz hy => sectionValues_false hf _ hz hy) hθ ?_ ?_
  · refine lineSphere_mem_pointsIn_iff.1 (hf x ▸ map_mem_pointsIn.2 ?_)
    rw [← h]
    exact pointsIn_mono (hWV.trans (g.left.preimage_mono hV)) hx0
  · filter_upwards [nhdsWithin_le_nhds ((hN.isOpen_preimage_and_finite hX' W₀).1.mem_nhds hx0),
      nhdsNE_of_nhdsNE_sdiff_finite Filter.univ_mem hfin] with y h0 h1
    have hy : q y ∈ pointsIn (W₀ ⊓ W₁) := (pointsIn_inf _ _).ge ⟨h0, not_not.1 h1.2⟩
    have key := mul_sectionValues_tautologicalPullback h hf hV (inf_le_left.trans hWV) hs hy
    rw [evalOrZero_of_mem _ hy, map_pow, map_sub] at key
    have h2 : evalHom (q y) hy (g.left.appLE V (W₀ ⊓ W₁) (inf_le_left.trans hWV) T) =
        evalOrZero T (AnalyticPoints.map g (q y)) := by
      have hyV : AnalyticPoints.map g (q y) ∈ pointsIn V :=
        map_mem_pointsIn.2 (pointsIn_mono hWV h0)
      rw [evalOrZero_of_mem _ hyV, evalHom_map]
      exact evalHom_res (inf_le_left.trans hWV) _ hy (g.left.app V T)
    have h3 (t : ℂ) : evalHom (q y) hy (Scheme.Modules.baseToSections X'.hom (W₀ ⊓ W₁) t) = t :=
      DFunLike.congr_fun (evalHom_comp_constHom (q y) hy) t
    rwa [h2, h3] at key

end GromovWitten
