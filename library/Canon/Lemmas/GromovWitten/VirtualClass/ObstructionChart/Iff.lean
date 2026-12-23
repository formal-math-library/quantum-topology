/-
Linear forms with the classes of the charts of the residues.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.BranchClass
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Cover
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.EveryChart
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.ResiduePowerSums

/-!
# Linear forms with the classes of the charts of the residues

The charts of the residues cover the space of stable maps to the sphere.  A linear form on the
equivariant cohomology that respects the parameter is determined by its values at the multiples of
the classes of the fixed branch divisors.  These classes have their support at the fixed maps.
There every linear form that has the class of the charts takes the same values.

## Main results

* `GromovWitten.FixedMaps.hasLocalForms_iff_forall_exists`
-/

open AlgebraicTopology GromovWitten.TorusKnotBrane GromovWitten.VertexChart Set
open StableMappingClass StableMappingClass.Moduli StableMappingClass.Recon
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

variable {g d r : ℕ} {hd : 0 < d} {hr : r + 2 = 2 * g + 2 * d}
  {c c' : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹]}

/-- The fixed maps with a graph, for the product of both sides. -/
theorem range_smallGraphMap {a b e : ℕ} (Γ : FixedGraph g d 0 a b e) :
    range (smallGraphMap hd Γ) = range (graphMap hd Γ) := by
  refine subset_antisymm (range_subset_iff.2 fun y => ⟨_, rfl⟩) ?_
  rintro _ ⟨y, rfl⟩
  refine ⟨(fun i => y (.inl i), fun i => y (.inr i)), congrArg (graphMap hd Γ) (funext fun v => ?_)⟩
  cases v <;> rfl

/-- Two linear forms agree at a cocycle with support at the maps with a fixed branch divisor if they
agree at the cocycles with support at the maps with one graph, for enough graphs. -/
private theorem apply_eq_of_graphs {p : ∀ {a b e : ℕ}, FixedGraph g d 0 a b e → Prop}
    (hp : ∀ x : FixedSpace g 0 0 d, ∃ Γ : NumberedGraph g 0 0 d, p Γ.graph ∧ x ∈ range Γ.glue)
    {j : Fin (r + 1)} {k : ℕ}
    {z : singularCocyclesB ℂ (HomotopyQuotient Unit (StableMap.SmallModuli g 0 d)) ℂ k}
    (hz : z.1 ∈ relativeCocycles ℂ _ ℂ (homotopyQuotientMap id (branchMap hd hr)
      (branchMap_smul hd hr) ⁻¹' FormSpace.offPoint j) k)
    (h : ∀ {a b e : ℕ} (Γ : FixedGraph g d 0 a b e), p Γ → ∑ v, branchNumber Γ (.inl v) = j →
      ∀ x : singularCocyclesB ℂ _ ℂ k, x.1 ∈ relativeCochains ℂ _ ℂ
          (toHomotopyQuotient '' {p | p.1 ∉ range (smallGraphMap hd Γ)}) k →
        singularCochainMap ℂ ℂ k (residueObstructionChart hd Γ).borelToSpace x.1 =
          singularCochainMap ℂ ℂ k (residueObstructionChart hd Γ).borelToSpace z.1 →
        c (ComplexCohomology.of k (Submodule.Quotient.mk x)) =
          c' (ComplexCohomology.of k (Submodule.Quotient.mk x))) :
    c (ComplexCohomology.of k (Submodule.Quotient.mk z)) =
      c' (ComplexCohomology.of k (Submodule.Quotient.mk z)) := by
  obtain ⟨s, hs, hdisj, hU⟩ := exists_finset_graphs_of_forall hd hr j hp
  obtain ⟨y, hy, hyz⟩ := exists_sum_graphs_eq hdisj hU hz
  have hy' (Γ : s) : y Γ ∈ singularCocyclesB ℂ _ ℂ k := (hy Γ Γ.2).2
  have h0 : z = ∑ Γ : s, ⟨y Γ, hy' Γ⟩ := Subtype.ext (hyz.symm.trans (by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (Finset.sum_coe_sort s y).symm))
  let L (c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹]) : singularCocyclesB ℂ _ ℂ k →ₗ[ℂ] ℂ[T;T⁻¹] :=
    c ∘ₗ ComplexCohomology.of k ∘ₗ Submodule.mkQ _
  change L c z = L c' z
  rw [h0, map_sum, map_sum]
  refine Finset.sum_congr rfl fun Γ _ =>
    h Γ.1.graph (hs Γ Γ.2).1 (hs Γ Γ.2).2 ⟨y Γ, hy' Γ⟩ ?_ ?_
  · rw [range_smallGraphMap]
    exact (hy Γ Γ.2).1
  -- the other summands are zero on the chart
  let K := residueObstructionChart hd Γ.1.graph
  have h1 (Γ') (h' : Γ' ∈ s) (hne : Γ' ≠ Γ.1) (x : K.domain) :
      K.toSpace x ∉ range (graphMap hd Γ'.graph) := fun hx => by
    obtain ⟨b, hb⟩ := mem_range_zero_of_branchMap hd Γ.1.graph hr (hs Γ Γ.2).2
      (hU.subset (mem_biUnion h' hx))
    exact disjoint_left.1 (hdisj h' Γ.2 hne) hx ((range_smallGraphMap _).subset
      ⟨b, (K.toSpace_zero b).symm.trans (congrArg K.toSpace (Subtype.ext hb))⟩)
  refine Eq.trans ?_ (congrArg (singularCochainMap ℂ ℂ k _) hyz)
  refine Eq.trans ?_ (map_sum (singularCochainMap ℂ ℂ k _) y s).symm
  exact (Finset.sum_eq_single Γ.1 (fun Γ' h' hne => ObstructionChart.map_borelToSpace_eq_zero
    (h1 Γ' h' hne) (hy Γ' h').1) fun h => absurd Γ.2 h).symm

/-- The fixed maps in a chart are those with the graph of the chart. -/
private theorem exists_of_mem_range {p : ∀ {a b e : ℕ}, FixedGraph g d 0 a b e → Prop}
    {a b e : ℕ} {Γ : FixedGraph g d 0 a b e} (hΓ : p Γ) (K : GraphObstructionChart hd Γ)
    {f : FixedSpace g 0 0 d} (hf : StableMap.toSmallModuli g 0 d f.1 ∈ range K.toSpace) :
    ∃ Γ : NumberedGraph g 0 0 d, p Γ.graph ∧ f ∈ range Γ.glue := by
  have := StableMap.t2Space_stableMaps hd (g := g) (n := 0)
  refine ⟨⟨Γ, ![], fun v _ => exists_slotVertex_eq_of_pos hd Γ v⟩, hΓ, ?_⟩
  obtain ⟨y, hy⟩ := hf
  obtain ⟨G, hG⟩ := exists_glue_eq f
  obtain ⟨z, hz : _ = StableMap.toSmallModuli g 0 d f.1⟩ :=
    (range_graphMap hd G).superset ⟨f, hG, rfl⟩
  obtain ⟨b, hb⟩ := K.mem_range_zero_of_toSpace (y := y) fun t => by rw [hy, ← hz, smul_graphMap]
  have h : StableMap.toSmallModuli g 0 d f.1 ∈ range (smallGraphMap hd Γ) :=
    ⟨b, (K.toSpace_zero b).symm.trans ((congrArg K.toSpace (Subtype.ext hb)).trans hy)⟩
  rw [range_smallGraphMap] at h
  obtain ⟨f', hf', h⟩ := (range_graphMap hd ⟨Γ, ![], fun v _ =>
    exists_slotVertex_eq_of_pos hd Γ v⟩).subset h
  rwa [← Subtype.ext (Subtype.ext ((StableMap.toSmallModuli g 0 d).injective h))]

/-- **Linear forms with the class of the charts of the residues** agree at the multiples of the
class of a fixed branch divisor.  For one of them charts that cover the space are enough. -/
theorem apply_mul_pointClass_eq [ContinuousSMul (Unit → ℂˣ) (StableMap.SmallModuli g 0 d)]
    (hc : ∀ f, ∃ (a b e : ℕ) (Γ : FixedGraph g d 0 a b e),
      f ∈ range (residueObstructionChart hd Γ).toSpace ∧
        (residueObstructionChart hd Γ).HasClass (isOrbifoldAtlas_graphAtlas Γ) c)
    (hc' : ∀ {a b e : ℕ} (Γ : FixedGraph g d 0 a b e),
      (residueObstructionChart hd Γ).HasClass (isOrbifoldAtlas_graphAtlas Γ) c')
    (j : Fin (r + 1)) (x : MapCohomology g d) :
    c (x * ComplexCohomology.pullback (homotopyQuotientMap id (branchMap hd hr)
        (branchMap_smul hd hr)) (pointClass j)) =
      c' (x * ComplexCohomology.pullback (homotopyQuotientMap id (branchMap hd hr)
        (branchMap_smul hd hr)) (pointClass j)) := by
  have := StableMap.t2Space_stableMaps hd (g := g) (n := 0)
  have hG (f : FixedSpace g 0 0 d) : ∃ Γ : NumberedGraph g 0 0 d, (residueObstructionChart hd
      Γ.graph).HasClass (isOrbifoldAtlas_graphAtlas Γ.graph) c ∧ f ∈ range Γ.glue := by
    obtain ⟨a, b, e, Γ, hf, hΓ⟩ := hc (StableMap.toSmallModuli g 0 d f.1)
    exact exists_of_mem_range (p := fun Γ => (residueObstructionChart hd Γ).HasClass
      (isOrbifoldAtlas_graphAtlas Γ) c) hΓ _ hf
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul, map_zero, map_zero]
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy]
  | of n x =>
    obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    cases r with
    | zero =>
      have hj (i : Fin (0 + 1)) : i = j := Subsingleton.elim (α := Fin 1) i j
      have hp : pointClass j = 1 :=
        Finset.prod_eq_one fun i hi => absurd (hj i) (Finset.ne_of_mem_erase hi)
      rw [hp, OneMemClass.coe_one, map_one, mul_one]
      refine apply_eq_of_graphs (p := fun Γ => (residueObstructionChart hd Γ).HasClass
        (isOrbifoldAtlas_graphAtlas Γ) c) hG (hd := hd) (hr := hr) (j := j) (z := α)
        ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, α.2⟩ fun Γ hΓc _ y hy _ => ?_
      · obtain ⟨⟨p, u⟩, hp, -⟩ := hσ (stdSimplex.vertex 0)
        obtain ⟨p, rfl⟩ := FormSpace.isOpenQuotientMap_mk.surjective p
        exact absurd ((FormSpace.mk_eq_point_iff j).2 fun i hi => absurd (hj i) hi) hp
      · have h0 : ∑ v, branchNumber Γ v = 0 := by
          have := sum_branchNumber_add_two hd Γ
          omega
        exact ObstructionChart.HasClass.apply_eq_of_forall_mem hΓc (hc' Γ)
          (mem_range_zero_of_sum_branchNumber_eq_zero hd Γ h0) (scale_mem_residueDomain hd Γ)
          (act_scale_residueObstructionChart hd Γ)
          ((rank_residueObstructionChart_le hd Γ).trans_eq (congrArg _ h0)) hy
    | succ q =>
      let θ : singularCocyclesB ℂ (HomotopyQuotient Unit (FormSpace (q + 1))) ℂ (2 * (q + 1)) :=
        ⟨(FormSpace.thomClass j).out.1, (FormSpace.thomClass j).out.2.2⟩
      have hθ : (pointClass j).1 = ComplexCohomology.of _ (Submodule.Quotient.mk θ) :=
        (FormSpace.of_forget_thomClass j).symm.trans (congrArg (fun τ => ComplexCohomology.of _
          (relativeCohomology.forget ℂ _ ℂ _ _ τ)) (Quotient.out_eq (FormSpace.thomClass j)).symm)
      obtain ⟨w, hw, h⟩ := exists_of_mul_of_mk (n := n + 2 * (q + 1)) rfl α
        (singularCocycleMap ℂ ℂ (2 * (q + 1)) (homotopyQuotientMap id (branchMap hd hr)
          (branchMap_smul hd hr)) θ)
      have hp := (congrArg (fun τ => ComplexCohomology.of n (Submodule.Quotient.mk α) *
        ComplexCohomology.pullback (homotopyQuotientMap id (branchMap hd hr) (branchMap_smul hd hr))
          τ) hθ).trans ((congrArg (_ * ·) (singularCohomologyRingMap_of ..)).trans h)
      refine (congrArg c hp).trans (Eq.trans ?_ (congrArg c' hp).symm)
      refine apply_eq_of_graphs (p := fun Γ => (residueObstructionChart hd Γ).HasClass
        (isOrbifoldAtlas_graphAtlas Γ) c) hG (hd := hd) (hr := hr) (j := j) (z := w) ?_
        fun Γ hΓc hΓ y hy hyw => ?_
      · rw [hw]
        exact cup_mem_relativeCocycles α.2 (map_mem_relativeCocycles (mapsTo_preimage _ _)
          (FormSpace.thomClass j).out.2) rfl
      · have hq : ∑ v, branchNumber Γ v = q + 1 := by
          have := sum_branchNumber_add_two hd Γ
          omega
        obtain rfl : leftNumber hq = j := Fin.ext hΓ
        obtain ⟨Q, hQ, hQ0, hQf⟩ := exists_extension_branchMap hd Γ hq hr
        exact ObstructionChart.HasClass.apply_eq_of_ofPowerSums hΓc (hc' Γ)
          (branchMap_smul hd hr) hQ hQ0 hQf (scale_mem_residueDomain hd Γ)
          (act_scale_residueObstructionChart hd Γ)
          ((rank_residueObstructionChart_le hd Γ).trans_eq (congrArg _ hq)) rfl α.2 hy
          (hyw.trans (congrArg _ hw))

/-- **The class of the charts of the residues**: a linear form over the polynomials in the parameter
has the integrals near the fixed branch divisors as values exactly when every stable map lies in a
chart whose class it has. -/
theorem hasLocalForms_iff_forall_exists {r : ℕ} (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d)
    {c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹]} :
    have := StableMap.continuousSMul (g := g) (n := 0) hd
    HasLocalForms hd hr c ↔ (∀ x, c (x * borelParameter _) = LaurentPolynomial.T 1 * c x) ∧
      ∀ f, ∃ (a b e : ℕ) (Γ : FixedGraph g d 0 a b e),
        f ∈ range (residueObstructionChart hd Γ).toSpace ∧
          (residueObstructionChart hd Γ).HasClass (isOrbifoldAtlas_graphAtlas Γ) c := by
  intro _
  refine ⟨fun hc => ⟨hc.1, fun f => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun j x => ?_⟩⟩
  · obtain ⟨a, b, e, Γ, h⟩ := exists_forall_mem_range_toSpace hd f
    exact ⟨a, b, e, Γ, h _, hc.hasClass (isOfMaps_residueObstructionChart hd Γ)⟩
  · obtain ⟨c₀, hc₀, -⟩ := existsUnique_hasLocalForms hd hr
    exact (apply_mul_pointClass_eq h2 (fun Γ => hc₀.hasClass
      (isOfMaps_residueObstructionChart hd Γ)) j x).trans (hc₀.2 j x)

end GromovWitten.FixedMaps
