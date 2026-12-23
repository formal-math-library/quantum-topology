/-
The class of a map from a compact Riemann surface to the toric threefold of a triangulation.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.PowerMap
import Canon.Lemmas.GromovWitten.ToricSpace.Action
import Canon.Lemmas.GromovWitten.ToricSpace.SecondHomology
import Canon.Lemmas.RiemannSurface.FibreCount
import Canon.Lemmas.RiemannSurface.MapDegree
import Canon.Lemmas.RiemannSurface.SphereFundamentalClass
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PlaneCoverSurface

/-!
# The class of a map to the toric threefold of a triangulation

A continuous map from a compact Riemann surface to the toric threefold has a class, the image of the
fundamental class of the surface.  It is a relation among the rays, as the second homology of the
threefold is the group of these relations.

## Main definitions

* `GromovWitten.ToricTriangulation.HasClass`: the class of a map.

## Main results

* `GromovWitten.ToricTriangulation.existsUnique_hasClass`: a continuous map has one class.
* `GromovWitten.ToricTriangulation.hasClass_of_parts`: the class of a map that is constant on some
  parts of the surface and covers invariant curves on the other ones.
-/

open AlgebraicTopology CategoryTheory Function RiemannSurface Set Topology
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten.ToricTriangulation

/-- The image of a class under a composition. -/
private theorem map_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ)
    (c : (singularChainComplexB ℤ X).homology n) :
    (HomologicalComplex.homologyMap (singularChainMap ℤ (g.comp f)) n).hom c =
      (HomologicalComplex.homologyMap (singularChainMap ℤ g) n).hom
        ((HomologicalComplex.homologyMap (singularChainMap ℤ f) n).hom c) := by
  rw [singularChainMap_comp, HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply]

/-- **The second homology of the toric threefold** is the group of the relations among the rays: the
coefficient of a class at a vertex is its intersection number with the divisor of the vertex. -/
def secondHomologyEquiv (X : ToricTriangulation) :
    (singularChainComplexB ℤ X.ComplexPoints).homology 2 ≃ₗ[ℤ] X.secondHomology :=
  X.exists_secondHomology_equiv.choose

variable (X : ToricTriangulation) {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [RiemannSurface Y] [CompactSpace Y]

/-- The map `f` of a compact Riemann surface **has the class** `β`: it is continuous and carries the
fundamental class of the surface to `β`.  The coefficients of `β` are the intersection numbers with
the divisors (`hasClass_iff`), and an invariant curve has its `curveClass` (`hasClass_line`). -/
def HasClass (f : Y → X.ComplexPoints) (β : ℤ × ℤ →₀ ℤ) : Prop :=
  ∃ hf : Continuous f, (X.secondHomologyEquiv ((HomologicalComplex.homologyMap
    (singularChainMap ℤ ⟨f, hf⟩) 2).hom (fundamentalClass Y))).1 = β

variable {X} {f : Y → X.ComplexPoints} {β : ℤ × ℤ →₀ ℤ}

/-- The class of a map by intersection numbers: near the divisor of a vertex `p`, the image of the
fundamental class is `β p` times the transverse disc. -/
theorem hasClass_iff : X.HasClass f β ↔ β ∈ X.secondHomology ∧ ∃ hf : Continuous f,
    ∀ p : X.Vertex, (ZeroSetChart.toRelative ℤ (X.piece {p.1}ᶜ) 2).hom
      ((HomologicalComplex.homologyMap (singularChainMap ℤ ⟨f, hf⟩) 2).hom (fundamentalClass Y)) =
        β p.1 • discClass p (subset_univ _) (subset_univ _) (torus_subset_piece _) := by
  have h1 := X.exists_secondHomology_equiv.choose_spec.1
  constructor
  · rintro ⟨hf, rfl⟩
    exact ⟨Subtype.prop _, hf, h1 _⟩
  · rintro ⟨hβ, hf, h⟩
    refine ⟨hf, Finsupp.ext fun p => ?_⟩
    by_cases hp : ∃ σ i, X.vertex σ i = p
    · refine sub_eq_zero.1 (eq_zero_of_smul_discClass (p := ⟨p, hp⟩) ?_)
      rw [sub_zsmul, ← sub_eq_add_neg, sub_eq_zero]
      exact (h1 _ ⟨p, hp⟩).symm.trans (h ⟨p, hp⟩)
    · have hp' : ∀ σ i, X.vertex σ i ≠ p := fun σ i h => hp ⟨σ, i, h⟩
      exact (Subtype.prop (X.secondHomologyEquiv _)).1 p hp' |>.trans (hβ.1 p hp').symm

/-- A continuous map has exactly one class. -/
theorem existsUnique_hasClass (hf : Continuous f) : ∃! β, X.HasClass f β :=
  ⟨_, ⟨hf, rfl⟩, fun _ ⟨_, h⟩ => h.symm⟩

/-- Homotopic maps have the same class. -/
theorem HasClass.of_homotopic (h : X.HasClass f β) {g : Y → X.ComplexPoints} (hg : Continuous g)
    (hfg : ContinuousMap.Homotopic ⟨f, h.choose⟩ ⟨g, hg⟩) : X.HasClass g β := by
  obtain ⟨hf, rfl⟩ := h
  exact ⟨hg, by rw [homologyMap_singularChainMap_eq_of_homotopic ℤ hfg]⟩

instance : ContinuousSMul (X.Vertex → Circle) X.ComplexPoints := by
  refine ⟨continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_mem_piece x
  have h : ContinuousAt (fun q : (X.Vertex → Circle) × X.ComplexPoints =>
      X.chartMap σ fun i => chartCharacter σ i q.1 * chart σ q.2 i) (s, x) := by
    refine (isOpenEmbedding_chartMap σ).continuous.continuousAt.comp (continuousAt_pi.2 fun i => ?_)
    have h1 : Continuous fun s : X.Vertex → Circle => (chartCharacter σ i s : ℂ) :=
      continuous_subtype_val.comp (continuous_finsetProd _ fun p _ => (continuous_apply p).zpow _)
    have h2 := (mdifferentiableAt_chart hσ).continuousAt
    exact (h1.continuousAt.comp continuousAt_fst).mul
      ((continuous_apply i).continuousAt.comp (h2.comp continuousAt_snd))
  refine h.congr ?_
  filter_upwards [prod_mem_nhds Filter.univ_mem ((isOpen_piece _).mem_nhds hσ)] with q hq
  rw [← smul_chartMap, chartMap_chart hq.2]

/-- The torus does not change the class of a map. -/
theorem HasClass.smul (h : X.HasClass f β) (s : X.Vertex → Circle) :
    X.HasClass (fun y => s • f y) β := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined 1 s
  refine h.of_homotopic (h.choose.const_smul s) ⟨⟨⟨fun q => γ q.1 • f q.2, ?_⟩, fun y => ?_,
    fun y => ?_⟩⟩
  · exact (γ.continuous.comp continuous_fst).smul (h.choose.comp continuous_snd)
  · exact (congrArg (· • f y) γ.source).trans (one_smul _ _)
  · exact congrArg (· • f y) γ.target

/-- A constant map has the class zero. -/
theorem hasClass_const (x : X.ComplexPoints) : X.HasClass (fun _ : Y => x) 0 := by
  have h1 := subsingleton_homology_of_contractibleSpace (X := Unit) two_ne_zero
  let g : C(Y, Unit) := ⟨fun _ => (), continuous_const⟩
  let i : C(Unit, X.ComplexPoints) := ⟨fun _ => x, continuous_const⟩
  refine ⟨continuous_const, ?_⟩
  have h2 : (HomologicalComplex.homologyMap (singularChainMap ℤ (i.comp g)) 2).hom
      (fundamentalClass Y) = 0 := by
    rw [map_comp_apply,
      Subsingleton.elim ((HomologicalComplex.homologyMap (singularChainMap ℤ g) 2).hom _) 0,
      map_zero]
  exact (congrArg (fun c => (X.secondHomologyEquiv c).1) h2).trans (by rw [map_zero]; rfl)

/-- A map meets the divisor of every vertex at which its class is not zero. -/
theorem HasClass.exists_notMem_piece (h : X.HasClass f β) {p : ℤ × ℤ} (hp : β p ≠ 0) :
    ∃ y, f y ∉ X.piece {p}ᶜ := by
  by_contra! hfp
  obtain ⟨hβ, hf, h⟩ := hasClass_iff.1 h
  obtain ⟨σ, i, hσ⟩ : ∃ σ i, X.vertex σ i = p := by
    by_contra! h
    exact hp (hβ.1 p h)
  refine hp (eq_zero_of_smul_discClass (p := ⟨p, σ, i, hσ⟩) ((h ⟨p, σ, i, hσ⟩).symm.trans ?_))
  have := relativeHomology.subsingleton_of_subset ℤ (subset_univ (univ : Set Y)) subset_rfl 2
  refine (congrArg (fun f => f.hom (fundamentalClass Y)) (ZeroSetChart.toRelative_naturality ℤ
    ⟨f, hf⟩ univ (X.piece {p}ᶜ) (fun y _ => hfp y) 2)).symm.trans ?_
  exact (congrArg _ (Subsingleton.elim ((ZeroSetChart.toRelative ℤ univ 2).hom _) 0)).trans
    (map_zero (ModuleCat.Hom.hom _))

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- **The class of a map to an invariant curve** is `d` times that of the curve exactly if the map
has degree `d`: all but finitely many points of the curve have `d` preimages. -/
theorem hasClass_line_comp_iff (e : X.InteriorSide) {g : Y → OnePoint ℂ}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) {d : ℕ} :
    X.HasClass (fun y => e.line (g y)) (d • curveClass e) ↔
      {q | (g ⁻¹' {q}).ncard ≠ d}.Finite := by
  -- a point where the map is not ramified, with `k` preimages
  obtain ⟨q, hq⟩ := (RiemannSurfaceFibre.finite_not_simple_value hg).exists_notMem
  have hq (y) (hy : g y = q) : ∃ U ∈ 𝓝 y, InjOn g U := by
    by_contra! h
    exact hq ⟨y, hy, h⟩
  have h1 := RiemannSurfaceFibre.finite_ncard_preimage_ne hg hq
  set k := (g ⁻¹' {q}).ncard
  have h2 : X.HasClass (fun y => e.line (g y)) (k • curveClass e) := by
    let p : C(Y, OnePoint ℂ) := ⟨g, hg.continuous⟩
    have h : (HomologicalComplex.homologyMap (singularChainMap ℤ (e.line.comp p)) 2).hom
        (fundamentalClass Y) = k • e.lineHomology := by
      rw [map_comp_apply, map_fundamentalClass (f := p) hg hq, fundamentalClass_onePoint, map_nsmul]
      rfl
    refine ⟨(e.line.comp p).continuous,
      (congrArg (fun c => (X.secondHomologyEquiv c).1) h).trans ?_⟩
    rw [map_nsmul, ← X.exists_secondHomology_equiv.choose_spec.2]
    rfl
  constructor <;> intro h
  · have h3 := DFunLike.congr_fun ((existsUnique_hasClass h.choose).unique h h2) (X.apex e.source)
    simp only [Finsupp.smul_apply, e.curveClass_of_notMem e.apex_source_notMem, if_true,
      nsmul_eq_mul, mul_one, Nat.cast_inj] at h3
    rwa [h3]
  · obtain ⟨p, hp⟩ := (h.union h1).exists_notMem
    rw [mem_union, not_or] at hp
    rwa [← not_not.1 hp.1, not_not.1 hp.2]

/-- A cover of an invariant curve has a multiple of its class. -/
theorem hasClass_line (e : X.InteriorSide) {d : ℕ} (hd : 0 < d) :
    X.HasClass (fun z : OnePoint ℂ => e.line (OnePoint.map (· ^ d) z)) (d • curveClass e) := by
  refine (hasClass_line_comp_iff e (FixedMaps.mdifferentiable_map_pow hd.ne')).2
    ((toFinite {((0 : ℂ) : OnePoint ℂ), OnePoint.infty}).subset fun q hq => ?_)
  by_contra h
  rw [mem_insert_iff, mem_singleton_iff, not_or] at h
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h.2
  have h1 : OnePoint.map (· ^ d) ⁻¹' {(w : OnePoint ℂ)} = (↑) '' {z : ℂ | z ^ d = w} := by
    ext z
    cases z <;> simp
  refine hq ?_
  rw [h1, ncard_image_of_injective _ OnePoint.coe_injective, ncard,
    StableMappingClass.Moduli.encard_pow_eq hd fun hw => h.1 (congrArg _ hw), ENat.toNat_natCast]

/-- **The class of a map that is put together.**  The surface consists of parts on which the map is
constant and of spheres that cover invariant curves. -/
theorem hasClass_of_parts {K L : Type*} [Fintype K] [Fintype L] {P : K → Type}
    [∀ k, TopologicalSpace (P k)] [∀ k, ChartedSpace ℂ (P k)] [∀ k, RiemannSurface (P k)]
    [∀ k, CompactSpace (P k)] {i : ∀ k, P k → Y} {j : L → OnePoint ℂ → Y}
    (hi : ∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (i k)) (hj : ∀ l, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (j l))
    (hb : Bijective (Sum.elim (fun p : Σ k, P k => i p.1 p.2) fun p : L × OnePoint ℂ => j p.1 p.2))
    (hf : Continuous f) {x : K → X.ComplexPoints} (hx : ∀ k y, f (i k y) = x k)
    {e : L → X.InteriorSide} {d : L → ℕ} (hd : ∀ l, 0 < d l)
    (he : ∀ l z, f (j l z) = (e l).line (OnePoint.map (· ^ d l) z)) :
    X.HasClass f (∑ l, d l • curveClass (e l)) := by
  let I (k : K) : C(P k, Y) := ⟨i k, (hi k).continuous⟩
  let J (l : L) : C(OnePoint ℂ, Y) := ⟨j l, (hj l).continuous⟩
  have h1 : fundamentalClass Y = ∑ k : K ⊕ L, Sum.elim (fun k => (HomologicalComplex.homologyMap
      (singularChainMap ℤ (I k)) 2).hom (fundamentalClass (P k))) (fun l =>
        (HomologicalComplex.homologyMap (singularChainMap ℤ (J l)) 2).hom
          (fundamentalClass (OnePoint ℂ))) k := by
    refine fundamentalClass_eq_sum (U := Sum.elim (fun k => range (i k)) fun l => range (j l)) ?_
      (eq_univ_of_forall fun y => ?_)
      (Sum.rec (fun k => isPartClass_map (f := I k) (hi k) fun a b h => ?_)
        fun l => isPartClass_map (f := J l) (hj l) fun a b h => ?_)
    · rintro (k | l) (k' | l') hne <;> refine disjoint_left.2 ?_ <;> rintro _ ⟨a, rfl⟩ ⟨b, h⟩
      · exact hne (congrArg Sum.inl (congrArg Sigma.fst (Sum.inl.inj
          (hb.1 (a₁ := .inl ⟨k', b⟩) (a₂ := .inl ⟨k, a⟩) h)).symm))
      · exact Sum.inr_ne_inl (hb.1 (a₁ := .inr (l', b)) (a₂ := .inl ⟨k, a⟩) h)
      · exact Sum.inl_ne_inr (hb.1 (a₁ := .inl ⟨k', b⟩) (a₂ := .inr (l, a)) h)
      · exact hne (congrArg Sum.inr (congrArg Prod.fst (Sum.inr.inj
          (hb.1 (a₁ := .inr (l', b)) (a₂ := .inr (l, a)) h)).symm))
    · obtain ⟨q | q, rfl⟩ := hb.2 y
      exacts [mem_iUnion.2 ⟨.inl q.1, q.2, rfl⟩, mem_iUnion.2 ⟨.inr q.1, q.2, rfl⟩]
    · exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj
        (hb.1 (a₁ := .inl ⟨k, a⟩) (a₂ := .inl ⟨k, b⟩) h))).2
    · exact congrArg Prod.snd (Sum.inr.inj (hb.1 (a₁ := .inr (l, a)) (a₂ := .inr (l, b)) h))
  have h2 (k : K) : X.HasClass (f ∘ i k) 0 :=
    (funext (hx k) : f ∘ i k = fun _ => x k) ▸ hasClass_const (x k)
  have h3 (l : L) : X.HasClass (f ∘ j l) (d l • curveClass (e l)) :=
    (funext (he l) : f ∘ j l = _) ▸ hasClass_line (e l) (hd l)
  refine ⟨hf, ?_⟩
  rw [h1, Fintype.sum_sum_type]
  simp only [map_add, map_sum, Sum.elim_inl, Sum.elim_inr, ← map_comp_apply, Submodule.coe_add,
    AddSubmonoidClass.coe_finsetSum]
  rw [Finset.sum_eq_zero fun k _ => (h2 k).choose_spec, zero_add]
  exact Finset.sum_congr rfl fun l _ => (h3 l).choose_spec

end GromovWitten.ToricTriangulation
