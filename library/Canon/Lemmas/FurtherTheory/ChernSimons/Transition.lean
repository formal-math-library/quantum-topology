/-
The phases of transitions of classifying maps and relative cycles of bordered fields.
-/
import Canon.Lemmas.ChernSimons.BorderedPhase
import Canon.Lemmas.ChernSimons.LinePushforward
import Canon.Lemmas.FurtherTheory.ChernSimons.BorderedIndex
import Canon.Lemmas.FurtherTheory.ChernSimons.Potential

/-!
# Transitions of bordered fields

For a potential `β` on the universal total space a path of classifying maps and a change of the
relative cycle have a value in `ℝ/ℤ`: the cochain on the cylinder over the surface and on the
image of the change, plus `β` on the images of the section. A choice of one function to the
circle that changes by these values is a generator of the line of the field.

## Main results

* `ChernSimons.UniversalData.exists_isTransition`
* `ChernSimons.UniversalData.IsTransition.comp_map`
* `ChernSimons.UniversalData.exists_generator`
-/

open Bundle MulOpposite Manifold Manifold.SmoothSimplex
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

/-- A potential of the projected cochain less the integral of the Chern–Simons form. -/
def IsPotential (β : (SmoothSimplex D.IP D.bundle.E 2 →₀ ℤ) →+ AddCircle (1 : ℝ)) : Prop :=
  ∀ c : SmoothSimplex D.IP D.bundle.E 3 →₀ ℤ, β (chainBoundary 2 c) =
    (D.cochain (pushChain D.isSmooth.contMDiff_proj 3 c) : AddCircle (1 : ℝ)) -
      (chainIntegral D.IP (D.bundle.chernSimonsForm I D.IP (k := 1) D.form
        ⟨D.connection, D.isConnection⟩) c : AddCircle (1 : ℝ))

/-- The value of the cochain modulo the integers. -/
def cochainMod : (SmoothSimplex D.IB D.B 3 →₀ ℤ) →+ AddCircle (1 : ℝ) :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp D.cochain

variable (β : (SmoothSimplex D.IP D.bundle.E 2 →₀ ℤ) →+ AddCircle (1 : ℝ))

/-- Classifying maps and relative cycles of a bordered field. -/
abbrev Point (W : BorderedField I G) :=
  PrincipalBundle.connectionMaps D.connection W.connection × W.Index

variable {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type} [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  {K : ℝ × Q.E → D.bundle.E} {k : ℝ × Y → D.B}

/-- The value of a path with base `k` on a chain `y` with lifted boundary `z`, and of a change
`(w, v)` at its end. -/
def value (hK : ContMDiff (𝓘(ℝ, ℝ).prod IQ) D.IP ∞ K)
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) D.IB ∞ k) (y : SmoothSimplex IY Y 2 →₀ ℤ)
    (z : SmoothSimplex IQ Q.E 1 →₀ ℤ) (w : SmoothSimplex IY Y 3 →₀ ℤ)
    (v : SmoothSimplex IQ Q.E 2 →₀ ℤ) : AddCircle (1 : ℝ) :=
  D.cochainMod (pushChain hk 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
      β (pushChain hK 2 (crossOne 1 (Finsupp.single unitPath 1) z)) +
    (D.cochainMod (pushChain (f := fun x => k (1, x))
        (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3 w) +
      β (pushChain (f := fun q => K (1, q)) (hK.comp (contMDiff_const.prodMk contMDiff_id)) 2 v))

variable {D β}

/-- The value is additive in the chains. -/
theorem value_add (hK : ContMDiff (𝓘(ℝ, ℝ).prod IQ) D.IP ∞ K)
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) D.IB ∞ k) (y y' : SmoothSimplex IY Y 2 →₀ ℤ)
    (z z' : SmoothSimplex IQ Q.E 1 →₀ ℤ) (w w' : SmoothSimplex IY Y 3 →₀ ℤ)
    (v v' : SmoothSimplex IQ Q.E 2 →₀ ℤ) :
    D.value β hK hk (y + y') (z + z') (w + w') (v + v') =
      D.value β hK hk y z w v + D.value β hK hk y' z' w' v' := by
  simp only [value, map_add]
  abel

/-- The value is odd in the chains. -/
theorem value_neg (hK : ContMDiff (𝓘(ℝ, ℝ).prod IQ) D.IP ∞ K)
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) D.IB ∞ k) (y : SmoothSimplex IY Y 2 →₀ ℤ)
    (z : SmoothSimplex IQ Q.E 1 →₀ ℤ) (w : SmoothSimplex IY Y 3 →₀ ℤ)
    (v : SmoothSimplex IQ Q.E 2 →₀ ℤ) :
    D.value β hK hk (-y) (-z) (-w) (-v) = -D.value β hK hk y z w v := by
  simp only [value, map_neg]
  abel

variable {EY' : Type} [NormedAddCommGroup EY'] [NormedSpace ℝ EY'] {HY' : Type}
  [TopologicalSpace HY'] {IY' : ModelWithCorners ℝ EY' HY'} {Y' : Type} [TopologicalSpace Y']
  [ChartedSpace HY' Y']
  {EQ' : Type} [NormedAddCommGroup EQ'] [NormedSpace ℝ EQ'] {HQ' : Type} [TopologicalSpace HQ']
  {IQ' : ModelWithCorners ℝ EQ' HQ'} {Q' : PrincipalBundle.{0} G Y'} [ChartedSpace HQ' Q'.E]

/-- The value of a path composed with a map of bundles is the value on the images of the
chains. -/
theorem value_comp {φ : Y' → Y} (hφ : ContMDiff IY' IY ∞ φ) {ψ : Q'.E → Q.E}
    (hψ : ContMDiff IQ' IQ ∞ ψ) (hK : ContMDiff (𝓘(ℝ, ℝ).prod IQ) D.IP ∞ K)
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) D.IB ∞ k) (y : SmoothSimplex IY' Y' 2 →₀ ℤ)
    (z : SmoothSimplex IQ' Q'.E 1 →₀ ℤ) (w : SmoothSimplex IY' Y' 3 →₀ ℤ)
    (v : SmoothSimplex IQ' Q'.E 2 →₀ ℤ) :
    D.value β (hK.comp (contMDiff_id.prodMap hψ)) (hk.comp (contMDiff_id.prodMap hφ)) y z w v =
      D.value β hK hk (pushChain hφ 2 y) (pushChain hψ 1 z) (pushChain hφ 3 w)
        (pushChain hψ 2 v) := by
  simp only [value]
  rw [pushChain_crossOne_pushChain hk hφ, pushChain_crossOne_pushChain hK hψ,
    pushChain_pushChain hφ, pushChain_pushChain hψ]

variable (D β)

/-- Passing from one classifying map and relative cycle to another with the value `x`. -/
def IsTransition {W : BorderedField I G} (a b : D.Point W) (x : AddCircle (1 : ℝ)) : Prop :=
  ∃ (K : ℝ × W.bundle.E → D.bundle.E) (k : ℝ × W.carrier → D.B)
    (hK : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection W.connection K)
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod W.IY) D.IB ∞ k)
    (w : SmoothSimplex W.IY W.carrier 3 →₀ ℤ)
    (v : SmoothSimplex (𝓡 1) W.circles.carrier 2 →₀ ℤ),
    (∀ q, K (0, q) = a.1.1 q) ∧ (∀ q, K (1, q) = b.1.1 q) ∧
    (∀ t q, k (t, W.bundle.proj q) = D.bundle.proj (K (t, q))) ∧
    chainBoundary 2 w + pushChain W.contMDiff_incl 2 v = b.2.surface.chain - a.2.surface.chain ∧
    chainBoundary 1 v = b.2.boundary.chain - a.2.boundary.chain ∧
    x = D.value β hK.1 hk a.2.surface.chain
      (pushChain W.contMDiff_boundarySection 1 a.2.boundary.chain) w
      (pushChain W.contMDiff_boundarySection 2 v)

/-- The classifying maps of a bordered field exist, with an index. -/
theorem nonempty_point (W : BorderedField I G) : Nonempty (D.Point W) := by
  have := W.secondCountableTopology_carrier
  obtain ⟨F, hF⟩ := (D.bordered_exists_path W.finrank_eq.le W.isConnection).1
  obtain ⟨i⟩ := W.nonempty_index
  exact ⟨(⟨F, hF⟩, i)⟩

variable {D β}

/-- Any two points are joined by a transition. -/
theorem exists_isTransition {W : BorderedField I G} (a b : D.Point W) :
    ∃ x, D.IsTransition β a b x := by
  have := W.secondCountableTopology_carrier
  obtain ⟨K, k, hK, hk, h0, h1, hkK⟩ :=
    (D.bordered_exists_path W.finrank_eq.le W.isConnection).2 a.1 b.1
  obtain ⟨w, v, hw, hv⟩ := W.exists_relation a.2 b.2
  exact ⟨_, K, k, hK, hk, w, v, h0, h1, hkK, hw, hv, rfl⟩

variable (D) in
/-- **A generator of the line of a bordered field**: a function to the circle that changes by the
values of transitions. -/
theorem exists_generator (hβ : D.IsPotential β) (W : BorderedField I G) :
    ∃ u : D.Point W → Circle,
      ∀ a b x, D.IsTransition β a b x → u b = AddCircle.toCircle x * u a := by
  have := W.secondCountableTopology_carrier
  have := W.nonempty_index
  obtain ⟨u, hu, hiff⟩ := D.exists_bordered_generator W.finrank_eq.le W.isConnection
    W.contMDiff_incl W.contMDiff_boundarySection W.proj_boundarySection
    (fun {EX HX} _ _ _ IX {X} _ _ _ K hK =>
      D.pullback_chernSimonsForm_family_eq_zero (by simp) W.contMDiff_boundarySection IX K hK)
    hβ W.exists_chainBoundary_eq_three exists_chainBoundary_eq_curve
    (y := fun i : W.Index => i.surface.chain) (z := fun i => i.boundary.chain)
    (fun i => i.chainBoundary_surface) (fun i => i.boundary.chainBoundary_eq_zero)
    W.exists_relation
  refine ⟨fun a => ⟨u a.1 a.2, mem_sphere_zero_iff_norm.2 (hu a.1 a.2)⟩, fun a b x h => ?_⟩
  obtain ⟨K, k, hK, hk, w, v, h0, h1, hkK, hw, hv, rfl⟩ := h
  have e := (hiff u).2 ⟨1, (one_smul ℂ u).symm⟩ a.2 b.2 w v hw hv a.1 b.1 K hK h0 h1 k hk hkK
  refine Subtype.ext (e.trans ?_)
  simp only [cylinderPhase, productPhase, cochainPhase_eq, value,
    AddCircle.toCircle_add]
  rw [pushChain_crossOne_pushChain hK.1 W.contMDiff_boundarySection,
    pushChain_pushChain W.contMDiff_boundarySection]
  rfl

end ChernSimons.UniversalData
