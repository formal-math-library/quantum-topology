/-
The localisation theorem for the space of stable maps to the sphere.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.Localisation.ChartImage
import Canon.Lemmas.GromovWitten.BehrendFantechi.Localisation.Homology
import Canon.Lemmas.GromovWitten.VirtualClass.LagrangeIdentity
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Cover
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.ResiduePowerSums

/-!
# The localisation theorem for stable maps

The multiplicative group acts on the space of stable maps to the sphere by the rotations of the
sphere.  The localised equivariant homology of this space is the homology of the space of fixed
maps, with Laurent polynomials as coefficients.

## Main results

* `GromovWitten.borelParameter_pow_eq_zero_of_ne_point`: a power of the parameter is zero on a space
  that maps to the divisors that are not fixed.
* `GromovWitten.FixedMaps.bijective_ofFixedPoints`: the localisation theorem for stable maps.
-/

open Function Set Topology StableMappingClass.Moduli StableMappingClass.Recon
open AlgebraicTopology GromovWitten.TorusKnotBrane GromovWitten.VertexChart MulAction
open scoped Nat

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction nonzeroFormAction

/-- **The parameter off the fixed divisors**: for a space with an equivariant map to the divisors
that avoids the fixed ones, a power of the parameter is zero. -/
theorem borelParameter_pow_eq_zero_of_ne_point {X : Type} [TopologicalSpace X]
    [MulAction (Unit → ℂˣ) X] [ContinuousSMul (Unit → ℂˣ) X] {r : ℕ} {b : C(X, FormSpace r)}
    (hb : ∀ (t : Unit → ℂˣ) x, b (t • x) = t • b x) (h : ∀ j x, b x ≠ FormSpace.point j) :
    borelParameter X ^ r = 0 := by
  have h0 (j : Fin (r + 1)) : evenPullback (homotopyQuotientMap id b hb) (pointClass j) = 0 := by
    refine Subtype.ext ?_
    have h1 := mul_pullback_pointClass_eq_zero hb (j := j) (U := ⊥) (a := 1) isOpen_empty
      (fun x hx => (h j x hx).elim) ?_
    · exact (one_mul _).symm.trans h1
    · refine (pullback_restrict_range_eq_zero_iff
        (isOpenEmbedding_subInclusion (⊥ : SubMulAction _ X) isOpen_empty).isEmbedding).1
          (StableMappingClass.ComplexCohomology.pullback_restrict_eq_zero_of_eq_empty ?_ 1)
      refine eq_empty_of_forall_notMem fun z ⟨y, _⟩ => ?_
      obtain ⟨p, rfl⟩ := Quotient.mk_surjective y
      exact p.1.2
  have h1 := sum_prod_erase_eq_pow (m := fun j : Fin (r + 1) => ((j : ℕ) : ℂ))
    (fun j k hjk => Fin.ext (Nat.cast_injective hjk)) (evenHyperplaneClass hb) (evenParameter X)
  simp only [← evenPullback_pointClass, h0, smul_zero, Finset.sum_const_zero, Fintype.card_fin,
    Nat.add_sub_cancel] at h1
  exact (congrArg Subtype.val h1).symm

namespace FixedMaps

variable {g d a b e : ℕ} {hd : 0 < d} {Γ : FixedGraph g d 0 a b e}

/-- The symmetries of a graph respect the scalars. -/
private theorem symmetry_scale {x x' : GraphChart Γ hd} {k : ℂˣ}
    (h : ∀ v, x'.1 v = (k : ℂ) • x.1 v) (s : symmetryGroup Γ) (v : Fin a ⊕ Fin b) :
    (s • x').1 v = (k : ℂ) • (s • x).1 v := by
  obtain ⟨v, rfl⟩ := s.1.right.vertex.surjective v
  have hX (v) : (graphModel Γ hd v).IsHomogeneous :=
    isHomogeneous_vertexModel d.factorial_pos (degree_dvd_factorial Γ) _
  obtain ⟨P, t, hP⟩ := (isComplete_graphModel hd).exists_isMap (x.1 v) (x.2 v).1
  have h1 := hX _ hP k
  rw [← h] at h1
  have h2 := isCarried_smul s x' v h1
  have h3 := hX _ (isCarried_smul s x v hP) k
  refine (isComplete_graphModel hd).eq_of_isMap h2 ((congrArg _ (funext fun i => ?_)).mp h3)
  have h4 : placeDegree Γ (s.1.right.vertex v) i = placeDegree Γ v ((s.2.1.place v).symm i) :=
    (congrArg (fun i : Fin _ => placeDegree Γ _ i) ((s.2.1.place v).apply_symm_apply i)).symm.trans
      (s.2.1.placeDegree_place v _)
  exact (mul_left_comm _ _ _).trans (congrArg (fun k => _ * (_ ^ (d ! / k) * _)) h4)

/-- The zeros of the residues, multiplied by a scalar. -/
private def zerosScale (k : ℂ) (y : GraphZeros Γ hd) : GraphZeros Γ hd :=
  ⟨fun v => k • y.1 v, fun v => smul_mem_zeros (y.2 v) k⟩

private theorem zerosScale_smul (k : ℂ) (t : Unit → ℂˣ) (y : GraphZeros Γ hd) :
    zerosScale k (t • y) = t • zerosScale k y :=
  Subtype.ext (funext fun v => smul_comm k (vertexScalar (t ()) v : ℂ) (y.1 v))

private theorem zerosScale_mem_discPart {k : ℂ} (hk : ‖k‖ ≤ 1) {y : GraphZeros Γ hd}
    (hy : y ∈ discPart Γ hd) : zerosScale k y ∈ discPart Γ hd := fun v z hz => by
  have h := (congrArg (z ∈ ·) ((graphModel Γ hd v).branch_smul _ (y.2 v) k)).mp hz
  obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 h
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg u) (pow_le_one₀ (norm_nonneg _) hk)).trans_lt
    (hy v u hu)

/-- The zeros of the residues that belong to stable maps, multiplied by a small scalar. -/
private def graphScale {k : ℂ} (hk : ‖k‖ ≤ 1) (y : graphDomain Γ hd) : graphDomain Γ hd :=
  ⟨zerosScale k y.1, y.2.imp fun t ht =>
    (zerosScale_smul k t y.1) ▸ zerosScale_mem_discPart hk ht⟩

private theorem graphScale_smul {k : ℂ} (hk : ‖k‖ ≤ 1) (t : Unit → ℂˣ) (y : graphDomain Γ hd) :
    graphScale hk (t • y) = t • graphScale hk y :=
  Subtype.ext (zerosScale_smul k t y.1)

/-- The symmetries of the graph commute with the scalars. -/
private theorem symmetry_graphScale {k : ℂ} (hk : ‖k‖ ≤ 1) (h0 : k ≠ 0) (s : symmetryGroup Γ)
    (y : graphDomain Γ hd) : s • graphScale hk y = graphScale hk (s • y) := by
  have key (z : discPart Γ hd) :
      s • graphScale hk (toGraphDomain z) = graphScale hk (s • toGraphDomain z) := by
    refine (smul_toGraphDomain s ⟨zerosScale k z.1, zerosScale_mem_discPart hk z.2⟩).trans ?_
    rw [smul_toGraphDomain]
    exact Subtype.ext (Subtype.ext (funext (symmetry_scale (k := Units.mk0 k h0)
      (x := discPartHomeomorph Γ hd z) (fun _ => rfl) s)))
  obtain ⟨t, ht⟩ := y.2
  refine smul_left_cancel t ?_
  rw [← smul_comm s t, ← graphScale_smul, ← graphScale_smul, ← smul_comm s t]
  exact key ⟨_, ht⟩

/-- The stable maps of the multiples of a vector. -/
private theorem residueToSpace_scale (s : unitInterval) (hk : ‖((s : ℝ) : ℂ)‖ ≤ 1)
    (z : graphDomain Γ hd) :
    residueToSpace hd Γ ⟨_, scale_mem_residueDomain hd Γ s _ (domainHomeomorph hd Γ z).2⟩ =
      graphDomainMap Γ hd (graphScale hk z) := by
  refine Eq.trans (congrArg (residueToSpace hd Γ) (Subtype.ext ?_))
    (residueToSpace_domainHomeomorph hd Γ (graphScale hk z))
  exact CurveBundle.scale_sidesTotal (fun v => (graphVertex hd Γ v).bundle)
    (fun v => (graphVertex hd Γ v).weight_pos) (two_lt_numPoints Γ ![]) _ z.1.1

private theorem graphDomainMap_graphScale_eq {k : ℂ} (hk : ‖k‖ ≤ 1) (h0 : k ≠ 0)
    {x y : graphDomain Γ hd} (h : graphDomainMap Γ hd x = graphDomainMap Γ hd y) :
    graphDomainMap Γ hd (graphScale hk x) = graphDomainMap Γ hd (graphScale hk y) := by
  obtain ⟨σ, rfl⟩ := graphDomainMap_eq_iff.1 h
  exact graphDomainMap_eq_iff.2 ⟨σ, symmetry_graphScale hk h0 σ x⟩

/-- Vectors of the same stable map have multiples of the same stable map. -/
private theorem residueToSpace_scale_eq (s : unitInterval) (x y : residueDomain hd Γ)
    (h : residueToSpace hd Γ x = residueToSpace hd Γ y) :
    residueToSpace hd Γ ⟨_, scale_mem_residueDomain hd Γ s _ x.2⟩ =
      residueToSpace hd Γ ⟨_, scale_mem_residueDomain hd Γ s _ y.2⟩ := by
  have := StableMap.t2Space_stableMaps hd (g := g) (n := 0)
  let F (x : residueDomain hd Γ) (s : unitInterval) : StableMap.SmallModuli g 0 d :=
    residueToSpace hd Γ ⟨_, scale_mem_residueDomain hd Γ s _ x.2⟩
  have hF (x : residueDomain hd Γ) : Continuous (F x) := (residueToSpace hd Γ).continuous.comp
    (Continuous.subtype_mk ((graphDeformations hd Γ).continuous_scale.comp
      (f := fun s : unitInterval => (((s : ℝ) : ℂ), x.1)) (by fun_prop)) _)
  refine congrFun ((hF x).ext_on (dense_compl_singleton 0) (hF y) fun s hs => ?_) s
  obtain ⟨x, rfl⟩ := (domainHomeomorph hd Γ).surjective x
  obtain ⟨y, rfl⟩ := (domainHomeomorph hd Γ).surjective y
  have hk : ‖((s : ℝ) : ℂ)‖ ≤ 1 :=
    (Complex.norm_real _).trans_le ((Real.norm_of_nonneg s.2.1).trans_le s.2.2)
  have hs0 : ((s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h => hs (Subtype.ext h)
  exact (residueToSpace_scale s hk x).trans ((graphDomainMap_graphScale_eq hk hs0
    ((residueToSpace_domainHomeomorph hd Γ x).symm.trans
      (h.trans (residueToSpace_domainHomeomorph hd Γ y)))).trans (residueToSpace_scale s hk y).symm)

/-- **The localisation theorem for stable maps**: the localised equivariant homology of the space of
stable maps to the sphere is the homology of the space of fixed maps, with Laurent polynomials as
coefficients. -/
theorem bijective_ofFixedPoints (hd : 0 < d) :
    Bijective (EquivariantHomology.ofFixedPoints (StableMap.SmallModuli g 0 d)) := by
  have := StableMap.continuousSMul (g := g) (n := 0) hd
  have := StableMap.t2Space_stableMaps hd (g := g) (n := 0)
  have hr : 2 * g + 2 * d - 2 + 2 = 2 * g + 2 * d := by omega
  choose s _ hdisj hs using fun j => exists_finset_graphs hd hr j
  let K (i : Σ j, s j) := residueObstructionChart hd i.2.1.graph
  have hfix {j x} (hx : branchMap hd hr x = .point j) (t : Unit → ℂˣ) : t • x = x := by
    obtain ⟨Γ, -, y, rfl⟩ := mem_iUnion₂.1 ((hs j).superset hx)
    exact smul_graphMap hd _ t y
  refine EquivariantHomology.bijective_ofFixedPoints (N := fun i => (K i).objects)
    (fun i => (K i).isOpenMap_toSpace.isOpen_range) (fun x hx => ?_) ?_
    (borelParameter_pow_eq_zero_of_ne_point (b := (branchMap hd hr).comp (subInclusion _))
      (fun t x => branchMap_smul hd hr t x.1) fun j x hx => x.2 (hfix hx))
    fun i => (K i).contractsToFixedPoints_objects (scale_mem_residueDomain hd _)
      (act_scale_residueObstructionChart hd _) residueToSpace_scale_eq
  · obtain ⟨j, hj⟩ := FormSpace.exists_forall_exists_smul_mem (branchMap hd hr x)
    have hxj : branchMap hd hr x = .point j := by_contra fun h => by
      obtain ⟨t, ht⟩ := hj _ (isOpen_compl_singleton.mem_nhds (Ne.symm h))
      exact ht ((branchMap_smul hd hr t x).symm.trans (congrArg _ (hx t)))
    obtain ⟨Γ, hΓ, y, hy⟩ := mem_iUnion₂.1 ((hs j).superset hxj)
    refine ⟨⟨j, Γ, hΓ⟩, ?_, ?_⟩
    · refine ⟨⟨_, (K ⟨j, Γ, hΓ⟩).zero_mem (fun i => y (.inl i), fun i => y (.inr i))⟩,
        ((K ⟨j, Γ, hΓ⟩).toSpace_zero _).trans (Eq.trans (congrArg (graphMap hd Γ.graph)
          (funext fun v => ?_)) hy)⟩
      cases v <;> rfl
    · rintro ⟨j', Γ', hΓ'⟩ ⟨z, hz⟩
      obtain ⟨b, hb⟩ := (K ⟨j', Γ', hΓ'⟩).mem_range_zero_of_toSpace (y := z) fun t => by
        rw [hz]
        exact hx t
      have hx' : x ∈ range (graphMap hd Γ'.graph) :=
        ⟨_, ((K ⟨j', Γ', hΓ'⟩).toSpace_zero b).symm.trans
          ((congrArg _ (Subtype.ext hb)).trans hz)⟩
      have hxj' : branchMap hd hr x = .point j' := (hs j').subset (mem_biUnion hΓ' hx')
      obtain rfl : j' = j := by_contra fun h => one_ne_zero (((Pi.single_eq_same j' 1).symm.trans
        ((FormSpace.mk_eq_point_iff j).1 (hxj'.symm.trans hxj) j' h)))
      by_contra h
      exact disjoint_left.1 (hdisj j' hΓ' hΓ fun h' => h (by subst h'; rfl)) hx' ⟨y, hy⟩
  · have h : (movedPoints (StableMap.SmallModuli g 0 d) : Set (StableMap.SmallModuli g 0 d)) =
        ⋃ t : Unit → ℂˣ, {x | t • x ≠ x} := by
      ext x
      refine Iff.trans ?_ mem_iUnion.symm
      exact not_forall
    rw [h]
    exact isOpen_iUnion fun t => isOpen_ne_fun (continuous_const_smul t) continuous_id

end FixedMaps

end GromovWitten
