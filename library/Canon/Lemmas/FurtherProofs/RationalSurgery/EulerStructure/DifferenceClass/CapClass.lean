/-
The homology class of a map to three-space without zeros on a space with a three-cycle.
-/
import Canon.Lemmas.Duality.ConvexChart
import Canon.Lemmas.FurtherProofs.RationalSurgery.EulerStructure.DifferenceClass.CapResidue
import Canon.Lemmas.FurtherProofs.RationalSurgery.EulerStructure.DifferenceClass.SphereCocycle
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Invariance of the class of a map without zeros

The cochain of a map without zeros is the pullback of one cocycle of the punctured three-space, so
homotopic maps have cohomologous cochains and, with a three-cycle, homologous cap products.  On
a space with a small contractible neighbourhood of a point it is enough that the maps are homotopic
off that point: cutting the homotopy off near the point changes the map only inside the
neighbourhood, and every one-cycle there bounds.

## Main results

* `SpinorCocycle.cochain_sub_mem_of_homotopy`: homotopic maps.
* `SpinorCocycle.capChain_sub_mem_of_homotopy_off_point`: maps homotopic off one point.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology
  FurtherProofs.RationalSurgery.AlgebraicTopology SingularSimplex
open scoped unitInterval

noncomputable section

namespace FurtherProofs.RationalSurgery.SpinorCocycle

variable {X : Type} [TopologicalSpace X]

/-- The cochain pulled back along a continuous map. -/
theorem singularCochainMap_cochain {Y : Type} [TopologicalSpace Y] (G : C(X, ℝ × ℂ))
    (f : C(Y, X)) : singularCochainMap ℤ ℤ 2 f (cochain G) = cochain (G.comp f) := by
  funext ρ
  rw [singularCochainMap_apply]
  have e : G.comp (toMap ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋2⦌) ρ)) =
      (G.comp f).comp (toMap ρ) := rfl
  simp only [cochain]
  rw! (castMode := .all) [e]
  rfl

/-- The cochain of a map without zeros is a cocycle. -/
theorem singularCoboundary_cochain_eq_zero (G : C(X, ℝ × ℂ)) (h0 : ∀ x, G x ≠ 0) :
    singularCoboundary ℤ X ℤ 2 (cochain G) = 0 :=
  funext fun _ => singularCoboundary_cochain fun _ => h0 _

/-- The inclusion of the non-zero vectors. -/
def nonzeroIncl : C({p : ℝ × ℂ // p ≠ 0}, ℝ × ℂ) := ⟨Subtype.val, continuous_subtype_val⟩

/-- Homotopic maps without zeros have cohomologous cochains. -/
theorem cochain_sub_mem_of_homotopy {G G' : C(X, ℝ × ℂ)} (H : C(I × X, ℝ × ℂ))
    (hH : ∀ z, H z ≠ 0) (h0 : ∀ x, H (0, x) = G x) (h1 : ∀ x, H (1, x) = G' x) :
    cochain G - cochain G' ∈ singularCoboundariesB ℤ X ℤ 2 := by
  let f : C(X, {p : ℝ × ℂ // p ≠ 0}) :=
    ⟨fun x => ⟨G x, h0 x ▸ hH _⟩, G.continuous.subtype_mk _⟩
  let f' : C(X, {p : ℝ × ℂ // p ≠ 0}) :=
    ⟨fun x => ⟨G' x, h1 x ▸ hH _⟩, G'.continuous.subtype_mk _⟩
  let Hf : f.Homotopy f' :=
    { toFun := fun z => ⟨H z, hH z⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := fun x => Subtype.ext (h0 x)
      map_one_left := fun x => Subtype.ext (h1 x) }
  have h := singularCochainMap_sub_mem_singularCoboundaries ℤ ℤ 2 Hf
    ⟨cochain nonzeroIncl, singularCoboundary_cochain_eq_zero nonzeroIncl fun p => p.2⟩
  rwa [singularCochainMap_cochain, singularCochainMap_cochain] at h

/-- **Invariance off a point**: two maps without zeros which are homotopic on the complement of
one point of a small contractible open set have homologous cap products with a three-cycle. -/
theorem capChain_sub_mem_of_homotopy_off_point [T2Space X] [NormalSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : E → X}
    (hψ : Topology.IsOpenEmbedding ψ) {x : X} (hx : x ∈ range ψ)
    {G G' : C(X, ℝ × ℂ)} (hG : ∀ y, G y ≠ 0) (hG' : ∀ y, G' y ≠ 0) {F : ℝ × X → ℝ × ℂ}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ ({x}ᶜ : Set X)))
    (hF0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ ({x}ᶜ : Set X), F p ≠ 0)
    (h0 : ∀ y, y ≠ x → F (0, y) = G y) (h1 : ∀ y, y ≠ x → F (1, y) = G' y)
    {μ : singularChain X 3} (hμ : singularChainBoundary X 3 μ = 0) :
    capChain 1 2 3 (cochain G) μ - capChain 1 2 3 (cochain G') μ ∈
      LinearMap.range (singularChainBoundary X 2) := by
  classical
  obtain ⟨V, hVo, hVc, hxV, -, -⟩ := exists_disjoint_balls hψ (finite_singleton x)
    (singleton_subset_iff.2 hx) isOpen_univ (subset_univ _)
  set B := V ⟨x, rfl⟩
  have := hVc ⟨x, rfl⟩
  obtain ⟨U, hU, hxU, hUB⟩ := normal_exists_closure_subset (isClosed_singleton (x := x))
    (hVo ⟨x, rfl⟩) (singleton_subset_iff.2 (hxV _))
  obtain ⟨U', hU', hxU', hU'U⟩ := normal_exists_closure_subset (isClosed_singleton (x := x))
    hU hxU
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_closure (s := U')) hU.isClosed_compl
    (disjoint_left.2 fun y hy hy' => hy' (hU'U hy))
  -- the homotopy cut off near the point
  let H : I × X → ℝ × ℂ := fun z => if z.2 = x then G x else F (z.1 * ρ z.2, z.2)
  have hmem : ∀ z : I × X, (z.1 : ℝ) * ρ z.2 ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨mul_nonneg z.1.2.1 (hρ z.2).1, mul_le_one₀ z.1.2.2 (hρ z.2).1 (hρ z.2).2⟩
  have hnear : ∀ z : I × X, z.2 ∈ U' → H z = G z.2 := fun z hz => by
    simp only [H]
    split_ifs with h
    · rw [h]
    · rw [show ρ z.2 = 0 from hρ0 (subset_closure hz), mul_zero, h0 _ h]
  have hHc : Continuous H := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases h : z.2 = x
    · refine (G.continuous.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hU'.mem_nhds (h ▸ singleton_subset_iff.1 hxU'))] with w hw
      exact (hnear w hw).symm
    · have hne : (Prod.snd ⁻¹' ({x}ᶜ : Set X) : Set (I × X)) ∈ nhds z :=
        (isOpen_ne.preimage continuous_snd).mem_nhds h
      have hc : ContinuousOn (fun w : I × X => F (w.1 * ρ w.2, w.2)) (Prod.snd ⁻¹' ({x}ᶜ : Set X) :
        Set (I × X)) :=
        hF.comp (by fun_prop) fun w hw => ⟨hmem w, hw⟩
      refine (hc.continuousAt hne).congr ?_
      filter_upwards [hne] with w hw
      exact (if_neg hw).symm
  have hH0 : ∀ z, H z ≠ 0 := fun z => by
    simp only [H]
    split_ifs with h
    · exact hG x
    · exact hF0 _ ⟨hmem z, h⟩
  let G'' : C(X, ℝ × ℂ) := ⟨fun y => H (1, y), hHc.comp (by fun_prop)⟩
  have hz : ∀ y, H (0, y) = G y := fun y => by
    simp only [H]
    split_ifs with h
    · rw [h]
    · simp [h0 _ h]
  obtain ⟨a, ha⟩ := exists_singularChainBoundary_eq_capChain_sub_left 1 2 3 rfl
    (cochain_sub_mem_of_homotopy ⟨H, hHc⟩ hH0 hz fun _ => rfl : cochain G - cochain G'' ∈ _) μ hμ
  have hout : ∀ y, y ∉ closure U → G'' y = G' y := fun y hy => by
    have hne : y ≠ x := fun e => hy (subset_closure (e ▸ singleton_subset_iff.1 hxU))
    show H (1, y) = G' y
    simp only [H, if_neg hne]
    rw [show ρ y = 1 from hρ1 fun h => hy (subset_closure h), Icc.coe_one, one_mul, h1 _ hne]
  -- inside the contractible set every cycle bounds
  have hm := capChain_sub_capChain_mem (hVo _) isClosed_closure hUB
    (α := cochain G'') (β := cochain G') (fun τ hτ => cochain_congr fun t => hout _ (hτ t))
    (singularCoboundary_cochain_eq_zero _ fun y => hH0 _)
    (singularCoboundary_cochain_eq_zero _ hG') hμ
  have hcyc : ∀ {α : singularCochain X ℤ 2}, singularCoboundary ℤ X ℤ 2 α = 0 →
      singularChainBoundary X 1 (capChain 1 2 3 α μ) = 0 := fun {α} hα => by
    rw [singularChainBoundary_capChain 0 2 3 rfl α μ, hμ, map_zero, hα, capChain_zero_left,
      smul_zero, add_zero]
  obtain ⟨_, ⟨d, rfl⟩, c, hc, hdc⟩ := Submodule.mem_sup.1 hm
  have hc0 : singularChainBoundary X 1 c = 0 := by
    have e := congrArg (singularChainBoundary X 1) hdc
    rwa [map_add, map_sub, singularChainBoundary_singularChainBoundary_succ 1 d, zero_add,
      hcyc (singularCoboundary_cochain_eq_zero G'' fun y => hH0 _),
      hcyc (singularCoboundary_cochain_eq_zero G' hG'), sub_zero] at e
  obtain ⟨d', -, hd'⟩ := exists_boundary_eq_of_contractibleSpace hc hc0
  refine ⟨a + (d + d'), ?_⟩
  rw [map_add, map_add, ha, hd', hdc]
  abel

end FurtherProofs.RationalSurgery.SpinorCocycle
