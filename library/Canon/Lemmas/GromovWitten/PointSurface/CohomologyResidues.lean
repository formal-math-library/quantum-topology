/-
The classes of sections of the tautological line over a curve and their residues.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffineClass
import Canon.Lemmas.GromovWitten.PointSurface.AffineNeighbourhood
import Canon.Lemmas.GromovWitten.PointSurface.LineCohomology

/-!
# The residues of the cohomology classes of the tautological line

Let `φ` be a morphism from a proper curve `X` with at most nodes to the projective line.  The space
`H¹(X, φ^* O(-1))` is dual to that of the regular differentials with values in `φ^* O(1)` on the
surface of the complex points.  One identification gives the sums of the residues off `V` for all
pairs of affine open sets `U` and `V` that cover the curve, with the nodes in `V`.

## Main definitions

* `GromovWitten.IsPointSurface.HasResidues`: the values of the classes are sums of residues.

## Main results

* `GromovWitten.IsPointSurface.existsUnique_cohomologyEquiv`
-/

open CategoryTheory AlgebraicGeometry Function Set StableMappingClass.Moduli FurtherNotions.StableMap
open FurtherTheory (AnalyticPoints.map)
open GromovWitten.FixedMaps
open StatementNotions StatementNotions.SchemePoints
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold Topology

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.IsPointSurface

variable {n : ℕ} {N : NodalCurve n} {X : Over (Spec (CommRingCat.of ℂ))}
  {q : N.carrier → analyticPoints X} {φ : X ⟶ projectiveLine ℂ} {f : N.carrier → OnePoint ℂ}
  {U V U' V' : X.left.Opens}

section Residues

variable [IsSeparated X.hom] [HasDerivedCategory.{1} X.left.Modules]
  [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)]
  {E E' : Scheme.Modules.cohomologyModule X.hom (pullbackTautologicalLine φ.left) 1 ≃ₗ[ℂ]
    Module.Dual ℂ (lineForms N.node f 1)}

variable (q E) in
/-- The values of the classes of the sections over `U ⊓ V` are the sums of the residues off `V`, if
the two open sets are affine and cover the curve. -/
def HasResidues (U V : X.left.Opens) : Prop :=
  haveI : X.left.IsSeparated := Scheme.Modules.isSeparated_of_spec X.hom
  haveI := isQuasicoherent_pullbackTautologicalLine φ.left
  letI := Scheme.Modules.sectionsModuleOver X.hom (pullbackTautologicalLine φ.left)
  ∀ (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (s : Γ(pullbackTautologicalLine φ.left, U ⊓ V)) (θ : lineForms N.node f 1),
      E (Scheme.Modules.cohomologyOneEquivTwoCech X.hom (pullbackTautologicalLine φ.left) hU hV hUV
        (Submodule.Quotient.mk s)) θ =
          ∑ᶠ x ∈ {x | q x ∉ pointsIn V}, residueAt (lineProduct f (sectionValues q s) θ.1) x

/-- The classes of the sections for one pair of affine open sets are all classes. -/
theorem HasResidues.unique (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hE : HasResidues q E U V) (hE' : HasResidues q E' U V) : E = E' := by
  have : X.left.IsSeparated := Scheme.Modules.isSeparated_of_spec X.hom
  have := isQuasicoherent_pullbackTautologicalLine φ.left
  let _ := Scheme.Modules.sectionsModuleOver X.hom (pullbackTautologicalLine φ.left)
  refine LinearEquiv.ext fun a => LinearMap.ext fun θ => ?_
  obtain ⟨a, rfl⟩ := (Scheme.Modules.cohomologyOneEquivTwoCech X.hom (pullbackTautologicalLine
    φ.left) hU hV hUV).surjective a
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rw [hE hU hV hUV, hE' hU hV hUV]

end Residues

variable [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x) (h : IsPointSurface N q)
  (hf : ∀ x, AnalyticPoints.map φ (q x) = lineSphere (f x)) (hfd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)

include hX h hf hfd

/-- The sum of the residues off `V` for smaller affine open sets. -/
theorem finsum_residueAt_res (hUa : IsAffineOpen U') (hVa : IsAffineOpen V') (hcov : U' ⊔ V' = ⊤)
    (hU : U' ≤ U) (hV : V' ≤ V) (hn : ∀ x ∈ RiemannSurface.branches N.node, q x ∈ pointsIn V')
    (s : Γ(pullbackTautologicalLine φ.left, U ⊓ V)) (θ : lineForms N.node f 1) :
    ∑ᶠ x ∈ {x | q x ∉ pointsIn V'}, residueAt (lineProduct f (sectionValues q
        ((pullbackTautologicalLine φ.left).res (inf_le_inf hU hV) s)) θ.1) x =
      ∑ᶠ x ∈ {x | q x ∉ pointsIn V}, residueAt (lineProduct f (sectionValues q s) θ.1) x := by
  have hfin : {x | q x ∉ pointsIn (U' ⊓ V')}.Finite :=
    ((h.finite_notMem_pointsIn hX hVa hcov).union
      (h.finite_notMem_pointsIn hX hUa ((sup_comm _ _).trans hcov))).subset fun x hx =>
        or_iff_not_and_not.2 fun h' => hx ((pointsIn_inf _ _).ge (h'.imp not_not.1 not_not.1))
  have h1 (x) : residueAt (lineProduct f (sectionValues q
      ((pullbackTautologicalLine φ.left).res (inf_le_inf hU hV) s)) θ.1) x =
        residueAt (lineProduct f (sectionValues q s) θ.1) x :=
    TopologicalRecursion.residue_congr (by
      have h2 : ∀ᶠ y in 𝓝[≠] x, y ∉ {x | q x ∉ pointsIn (U' ⊓ V')} := Filter.mem_of_superset
        (nhdsNE_of_nhdsNE_sdiff_finite Filter.univ_mem hfin) fun _ hy => hy.2
      filter_upwards [(tendsto_chartAt_symm_punctured x).eventually h2] with z hz
      exact congrArg (· * _) (sectionValues_res hf _ s (not_not.1 hz)))
  simp only [h1]
  refine finsum_mem_inter_support_eq' _ _ _ fun x hx => ⟨fun hxV' hxV => hx ?_,
    fun hxV hxV' => hxV (pointsIn_mono hV hxV')⟩
  have hxU := pointsIn_mono hU ((mem_pointsIn_or_of_sup_eq_top hcov (q x)).resolve_right hxV')
  have hS : {x | q x ∉ pointsIn (U ⊓ V)}.Finite := hfin.subset fun y hy h' =>
    hy (pointsIn_mono (inf_le_inf hU hV) h')
  have hv := h.sectionValues_mem hf hX hS (fun y hy => not_not.1 hy) s
  have hxx : (chartMem x).1.symm (chartAt ℂ x x) = x :=
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  refine TopologicalRecursion.residue_eq_zero_of_analyticAt (analyticAt_lineProduct (l := -1)
    hv.2.1 θ.2 hfd.continuous (mem_chart_target ℂ x)
      (by rw [hxx]; exact fun hb => hxV' (hn x hb)) ?_)
  rw [hxx]
  filter_upwards [hS.isClosed.isOpen_compl.mem_nhds fun h' =>
    h' ((pointsIn_inf _ _).ge ⟨hxU, hxV⟩)] with y hy b hb using ((hv.1 b y).1 hb).2 hy

variable [HasDerivedCategory.{1} X.left.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)]

theorem exists_hasResidues (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hn : ∀ x ∈ RiemannSurface.branches N.node, q x ∈ pointsIn V) :
    ∃ E : Scheme.Modules.cohomologyModule X.hom (pullbackTautologicalLine φ.left) 1 ≃ₗ[ℂ]
      Module.Dual ℂ (lineForms N.node f 1), HasResidues q E U V := by
  have : X.left.IsSeparated := Scheme.Modules.isSeparated_of_spec X.hom
  have := isQuasicoherent_pullbackTautologicalLine φ.left
  have hfin := h.finite_notMem_pointsIn hX hU ((sup_comm _ _).trans hUV)
  obtain ⟨E, hE⟩ := h.exists_cohomologyEquiv hX hf hfd hU hV hUV (T := hfin.toFinset)
    (fun x => hfin.mem_toFinset) (disjoint_left.2 fun x hx hxT => hfin.mem_toFinset.1 hxT (hn x hx))
  exact ⟨E, fun _ _ _ s θ => (hE s θ).trans (finsum_mem_eq_finite_toFinset_sum _ hfin).symm⟩

variable {E : Scheme.Modules.cohomologyModule X.hom (pullbackTautologicalLine φ.left) 1 ≃ₗ[ℂ]
  Module.Dual ℂ (lineForms N.node f 1)}

/-- Smaller affine open sets give the same identification. -/
theorem HasResidues.of_le (hUa : IsAffineOpen U) (hVa : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hUa' : IsAffineOpen U') (hVa' : IsAffineOpen V') (hUV' : U' ⊔ V' = ⊤) (hU : U' ≤ U)
    (hV : V' ≤ V) (hn : ∀ x ∈ RiemannSurface.branches N.node, q x ∈ pointsIn V')
    (hE : HasResidues q E U' V') : HasResidues q E U V := fun _ _ _ s θ => by
  have : X.left.IsSeparated := Scheme.Modules.isSeparated_of_spec X.hom
  have := isQuasicoherent_pullbackTautologicalLine φ.left
  have h1 := Scheme.Modules.cohomologyFunctor_map_cohomologyOneEquivTwoCech X.hom (𝟙 _) hUa hVa hUV
    hUa' hVa' hUV' hU hV s
  rw [CategoryTheory.Functor.map_id] at h1
  refine (congrArg (E · θ) h1).trans ((hE hUa' hVa' hUV' _ θ).trans ?_)
  exact h.finsum_residueAt_res hX hf hfd hUa' hVa' hUV' hU hV hn s θ

/-- Larger affine open sets give the same identification. -/
theorem HasResidues.of_ge (hUa : IsAffineOpen U) (hVa : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hUa' : IsAffineOpen U') (hVa' : IsAffineOpen V') (hUV' : U' ⊔ V' = ⊤) (hU : U' ≤ U)
    (hV : V' ≤ V) (hn : ∀ x ∈ RiemannSurface.branches N.node, q x ∈ pointsIn V')
    (hE : HasResidues q E U V) : HasResidues q E U' V' := by
  obtain ⟨E', hE'⟩ := h.exists_hasResidues hX hf hfd hUa' hVa' hUV' hn
  exact hE.unique hUa hVa hUV
    (HasResidues.of_le hX h hf hfd hUa hVa hUV hUa' hVa' hUV' hU hV hn hE') ▸ hE'

/-- Any two pairs of affine open sets give the same identification. -/
theorem HasResidues.congr (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hn : ∀ x ∈ RiemannSurface.branches N.node, q x ∈ pointsIn V)
    (hn' : ∀ x ∈ RiemannSurface.branches N.node, q x ∈ pointsIn V')
    (hE : HasResidues q E U V) : HasResidues q E U' V' := fun hU' hV' hUV' => by
  have : X.left.IsSeparated := Scheme.Modules.isSeparated_of_spec X.hom
  obtain ⟨W, hW, hWT⟩ := h.exists_isAffineOpen_of_finite hX
    ((h.finite_notMem_pointsIn hX hU ((sup_comm _ _).trans hUV)).union
      (h.finite_notMem_pointsIn hX hU' ((sup_comm _ _).trans hUV')))
  have hcov {A B : X.left.Opens} (hAB : ∀ x, q x ∉ pointsIn B → q x ∈ pointsIn A) : A ⊔ B = ⊤ := by
    refine top_unique (FurtherNotions.le_of_pointsIn_subset fun p _ => ?_)
    obtain ⟨x, rfl⟩ := h.surjective p
    by_cases hx : q x ∈ pointsIn B
    exacts [pointsIn_mono le_sup_right hx, pointsIn_mono le_sup_left (hAB x hx)]
  have h1 := hcov (A := U ⊓ W) (B := V) fun x hx => (pointsIn_inf _ _).ge
    ⟨(mem_pointsIn_or_of_sup_eq_top hUV _).resolve_right hx, hWT x (.inl hx)⟩
  have h2 := hcov (A := W) (B := V) fun x hx => hWT x (.inl hx)
  have h3 := hcov (A := W) (B := V ⊓ V') fun x hx => hWT x (by
    rw [pointsIn_inf] at hx
    exact not_and_or.1 hx)
  have h4 := hcov (A := W) (B := V') fun x hx => hWT x (.inr hx)
  have h5 := hcov (A := U' ⊓ W) (B := V') fun x hx => (pointsIn_inf _ _).ge
    ⟨(mem_pointsIn_or_of_sup_eq_top hUV' _).resolve_right hx, hWT x (.inr hx)⟩
  have hn2 (x) (hx : x ∈ RiemannSurface.branches N.node) : q x ∈ pointsIn (V ⊓ V') :=
    (pointsIn_inf _ _).ge ⟨hn x hx, hn' x hx⟩
  have e1 := hE.of_ge hX h hf hfd hU hV hUV (hU.inf hW) hV h1 inf_le_left le_rfl hn
  have e2 := e1.of_le hX h hf hfd hW hV h2 (hU.inf hW) hV h1 inf_le_right le_rfl hn
  have e3 := e2.of_ge hX h hf hfd hW hV h2 hW (hV.inf hV') h3 le_rfl inf_le_left hn2
  have e4 := e3.of_le hX h hf hfd hW hV' h4 hW (hV.inf hV') h3 le_rfl inf_le_right hn2
  have e5 := e4.of_ge hX h hf hfd hW hV' h4 (hU'.inf hW) hV' h5 inf_le_right le_rfl hn'
  exact e5.of_le hX h hf hfd hU' hV' hUV' (hU'.inf hW) hV' h5 inf_le_left le_rfl hn' hU' hV' hUV'

/-- **The cohomology of the tautological line is dual to the differentials by residues**: there is
one identification that gives the sums of the residues for all pairs of affine open sets. -/
theorem existsUnique_cohomologyEquiv :
    ∃! E : Scheme.Modules.cohomologyModule X.hom (pullbackTautologicalLine φ.left) 1 ≃ₗ[ℂ]
        Module.Dual ℂ (lineForms N.node f 1),
      ∀ U V, (∀ x ∈ RiemannSurface.branches N.node, q x ∈ pointsIn V) → HasResidues q E U V := by
  obtain ⟨U, V, hU, hV, hUV, hb⟩ := h.exists_isAffineOpen_cover hX
  have hn : ∀ x ∈ RiemannSurface.branches N.node, q x ∈ pointsIn V := by
    rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
    exacts [hb _ ⟨(k, false), rfl⟩, hb _ ⟨(k, true), rfl⟩]
  obtain ⟨E, hE⟩ := h.exists_hasResidues hX hf hfd hU hV hUV hn
  exact ⟨E, fun U' V' hn' => hE.congr hX h hf hfd hU hV hUV hn hn', fun E' hE' =>
    (hE' U V hn).unique hU hV hUV hE⟩

end GromovWitten.IsPointSurface
