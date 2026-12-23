import Canon.Lemmas.GarsideBaxter.Polyhedron.Realization
import Canon.Lemmas.HomotopyGroup.Basic
import Mathlib.Topology.Covering.Quotient

/-!
# Group actions on realisations and their quotient coverings

A group acting on the vertices of a complex and carrying faces to faces acts on the realisation.
When it acts freely on the vertices and only the identity fixes a face as a set, each point has a
ball for the sum distance of weights that all other elements move off itself, so a quotient by
the orbits is a covering. If the complex is finitely null, the quotient is path connected and its
higher homotopy groups vanish.

* `GarsideBaxter.Polyhedron.IsInvariant`: faces go to faces.
* `GarsideBaxter.Polyhedron.weightDist`: the sum distance of weights.
* `GarsideBaxter.Polyhedron.isQuotientCoveringMap`: the covering.
* `GarsideBaxter.Polyhedron.pathConnectedSpace_and_subsingleton`: the homotopy of the quotient.
-/

open Set Topology

namespace GarsideBaxter.Polyhedron

variable {G V : Type*} [Group G] [MulAction G V] {K : PreAbstractSimplicialComplex V}

variable (G K) in
/-- Each element of the group carries faces to faces. -/
class IsInvariant : Prop where
  /-- The image of a face is a face. -/
  map_mem : ∀ (g : G), ∀ σ ∈ K.faces, σ.map (MulAction.toPerm g).toEmbedding ∈ K.faces

/-- The translate of a point of a simplex lies in the translated simplex. -/
theorem comp_inv_smul_mem_simplex (g : G) {σ : Finset V} {z : V → ℝ} (hz : z ∈ simplex σ) :
    (fun v => z (g⁻¹ • v)) ∈ simplex (σ.map (MulAction.toPerm g).toEmbedding) := by
  refine ⟨fun v => hz.1 _, fun v hv => hz.2.1 _ fun h => hv ?_, ?_⟩
  · exact Finset.mem_map.2 ⟨_, h, smul_inv_smul g v⟩
  · simp [hz.2.2]

variable [IsInvariant G K]

/-- The action moves the weights along. -/
instance : SMul G (Realization K) where
  smul g z := ⟨fun v => z.weight (g⁻¹ • v), by
    obtain ⟨σ, hσ, hz⟩ := mem_carrier.1 z.mem
    exact mem_carrier.2 ⟨_, IsInvariant.map_mem g σ hσ, comp_inv_smul_mem_simplex g hz⟩⟩

/-- The weights of a translate. -/
theorem weight_smul (g : G) (z : Realization K) (v : V) :
    (g • z).weight v = z.weight (g⁻¹ • v) := rfl

instance : MulAction G (Realization K) where
  one_smul z := Realization.ext (funext fun v => by simp [weight_smul])
  mul_smul g h z := Realization.ext (funext fun v => by simp [weight_smul, mul_smul])

instance : ContinuousConstSMul G (Realization K) where
  continuous_const_smul g := continuous_iff_simplex.2 fun σ hσ => by
    have hτ := IsInvariant.map_mem g σ hσ
    refine ((continuous_ofSimplex hτ).comp (Continuous.subtype_mk ?_ fun z =>
      comp_inv_smul_mem_simplex g z.2)).congr fun _ => rfl
    exact continuous_pi fun v => (continuous_apply _).comp continuous_subtype_val

/-- The sum distance of two weight functions. -/
noncomputable def weightDist (z p : V → ℝ) : ℝ := ∑ᶠ v, |z v - p v|

/-- The distance is a sum over any finite set outside of which both functions vanish. -/
theorem weightDist_eq_sum {z p : V → ℝ} {s : Finset V} (hz : ∀ v ∉ s, z v = 0)
    (hp : ∀ v ∉ s, p v = 0) : weightDist z p = ∑ v ∈ s, |z v - p v| :=
  finsum_eq_sum_of_support_subset _ fun v hv => by
    by_contra h
    exact hv (by simp [hz v h, hp v h])

omit [IsInvariant G K] in
/-- Translation keeps distances. -/
theorem weightDist_comp_inv_smul (g : G) (z p : V → ℝ) :
    weightDist (fun v => z (g⁻¹ • v)) (fun v => p (g⁻¹ • v)) = weightDist z p :=
  finsum_comp_equiv (MulAction.toPerm g⁻¹) (f := fun v => |z v - p v|)

/-- The distance to a point is continuous on the realisation. -/
theorem continuous_weightDist (p : Realization K) :
    Continuous fun z : Realization K => weightDist z.weight p.weight := by
  classical
  obtain ⟨τ, -, hp⟩ := mem_carrier.1 p.mem
  refine continuous_iff_simplex.2 fun σ _ => ?_
  refine Continuous.congr (f := fun z : simplex σ => ∑ v ∈ σ ∪ τ, |z.1 v - p.weight v|) ?_
    fun z => ?_
  · exact continuous_finsetSum _ fun v _ =>
      (((continuous_apply v).comp continuous_subtype_val).sub continuous_const).abs
  · exact (weightDist_eq_sum (fun v hv => z.2.2.1 v fun h => hv (Finset.mem_union_left _ h))
      fun v hv => hp.2.1 v fun h => hv (Finset.mem_union_right _ h)).symm

/-- The triangle inequality, through a middle point. -/
theorem weightDist_le {a b c : Realization K} :
    weightDist a.weight c.weight ≤
      weightDist b.weight a.weight + weightDist b.weight c.weight := by
  classical
  obtain ⟨σ, -, ha⟩ := mem_carrier.1 a.mem
  obtain ⟨τ, -, hb⟩ := mem_carrier.1 b.mem
  obtain ⟨υ, -, hc⟩ := mem_carrier.1 c.mem
  have hsub : ∀ {z : V → ℝ} {ρ : Finset V}, z ∈ simplex ρ → ρ ⊆ σ ∪ τ ∪ υ →
      ∀ v ∉ σ ∪ τ ∪ υ, z v = 0 := fun h hρ v hv => h.2.1 v fun h' => hv (hρ h')
  have ha' := hsub ha fun v hv => by simp [hv]
  have hb' := hsub hb fun v hv => by simp [hv]
  have hc' := hsub hc fun v hv => by simp [hv]
  rw [weightDist_eq_sum ha' hc', weightDist_eq_sum hb' ha', weightDist_eq_sum hb' hc',
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => by
    rw [abs_sub_comm (b.weight v) (a.weight v)]
    exact abs_sub_le _ _ _

/-- Distinct points have positive distance. -/
theorem weightDist_pos {a b : Realization K} (h : a ≠ b) :
    0 < weightDist a.weight b.weight := by
  classical
  obtain ⟨σ, -, ha⟩ := mem_carrier.1 a.mem
  obtain ⟨τ, -, hb⟩ := mem_carrier.1 b.mem
  have ha' : ∀ v ∉ σ ∪ τ, a.weight v = 0 := fun v hv => ha.2.1 v fun h => hv (by simp [h])
  have hb' : ∀ v ∉ σ ∪ τ, b.weight v = 0 := fun v hv => hb.2.1 v fun h => hv (by simp [h])
  rw [weightDist_eq_sum ha' hb']
  obtain ⟨v, hv⟩ := Function.ne_iff.1 fun h' : a.weight = b.weight => h (Realization.ext h')
  refine Finset.sum_pos' (fun v _ => abs_nonneg _) ⟨v, ?_, abs_pos.2 (sub_ne_zero.2 hv)⟩
  by_contra h'
  exact hv ((ha' v h').trans (hb' v h').symm)

/-- Points on disjoint faces have distance two. -/
theorem weightDist_eq_two {a b : Realization K} {σ τ : Finset V} (ha : a.weight ∈ simplex σ)
    (hb : b.weight ∈ simplex τ) (h : Disjoint σ τ) : weightDist a.weight b.weight = 2 := by
  classical
  rw [weightDist_eq_sum (s := σ ∪ τ) (fun v hv => ha.2.1 v fun h => hv (by simp [h]))
    (fun v hv => hb.2.1 v fun h => hv (by simp [h])), Finset.sum_union h,
    Finset.sum_congr rfl fun v hv => by
      rw [hb.2.1 v (Finset.disjoint_left.1 h hv), sub_zero, abs_of_nonneg (ha.1 v)],
    ha.2.2, Finset.sum_congr rfl fun v hv => by
      rw [ha.2.1 v (Finset.disjoint_right.1 h hv), zero_sub, abs_neg, abs_of_nonneg (hb.1 v)],
    hb.2.2]
  norm_num

/-- An element that fixes a point fixes a face as a set. -/
theorem exists_map_eq_of_smul_eq {g : G} {z : Realization K} (h : g • z = z) :
    ∃ σ ∈ K.faces, σ.map (MulAction.toPerm g).toEmbedding = σ := by
  obtain ⟨σ, hσ, hz, hpos⟩ := exists_support z.mem
  refine ⟨σ, hσ, Finset.eq_of_subset_of_card_le (fun v hv => ?_) (Finset.card_map _).ge⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
  by_contra hgu
  have h' := congrFun (congrArg Realization.weight h) (g • u)
  rw [weight_smul, inv_smul_smul] at h'
  exact (hpos u hu).ne' (h'.trans (hz.2.1 _ hgu))

/-- A point has a neighbourhood that meets none of its translates by other elements. -/
theorem exists_nhds_disjoint [IsCancelSMul G V]
    (hfix : ∀ (g : G), ∀ σ ∈ K.faces, σ.map (MulAction.toPerm g).toEmbedding = σ → g = 1)
    (z : Realization K) : ∃ U ∈ 𝓝 z, ∀ g : G, ((g • ·) '' U ∩ U).Nonempty → g = 1 := by
  classical
  obtain ⟨σ, -, hz⟩ := mem_carrier.1 z.mem
  -- the elements other than the identity that carry a vertex of `σ` into `σ`
  let F : Set G := {g | g ≠ 1 ∧ ∃ v ∈ σ, g • v ∈ σ}
  have hF : F.Finite := by
    refine ((σ ×ˢ σ).finite_toSet.biUnion fun q _ =>
      (Set.Subsingleton.finite (s := {g : G | g • q.1 = q.2}) fun g hg g' hg' => ?_)).subset ?_
    · exact IsCancelSMul.right_cancel g g' q.1 (hg.trans hg'.symm)
    · rintro g ⟨-, v, hv, hgv⟩
      exact mem_iUnion₂.2 ⟨(v, g • v), Finset.mem_product.2 ⟨hv, hgv⟩, rfl⟩
  let d : G → ℝ := fun g => weightDist (g • z).weight z.weight
  have hd : ∀ g ∈ F, 0 < d g := fun g hg => weightDist_pos fun h => hg.1 <| by
    obtain ⟨τ, hτ, he⟩ := exists_map_eq_of_smul_eq h
    exact hfix g τ hτ he
  let U : Set (Realization K) :=
    {x | weightDist x.weight z.weight < 1} ∩
      ⋂ g ∈ F, {x | weightDist x.weight z.weight < d g / 2}
  have hz0 : weightDist z.weight z.weight = 0 := by simp [weightDist]
  refine ⟨U, Filter.inter_mem
    ((isOpen_lt (continuous_weightDist z) continuous_const).mem_nhds (by simp [hz0]))
    ((Filter.biInter_mem hF).2 fun g hg =>
      (isOpen_lt (continuous_weightDist z) continuous_const).mem_nhds
        (by simp [hz0, half_pos (hd g hg)])), ?_⟩
  rintro g ⟨_, ⟨x, hx, rfl⟩, hgx⟩
  by_contra hg
  have hle : d g ≤ weightDist x.weight z.weight + weightDist (g • x).weight z.weight := by
    refine (weightDist_le (b := g • x)).trans_eq ?_
    congr 1
    exact weightDist_comp_inv_smul g x.weight z.weight
  have hgz : (g • z).weight ∈ simplex (σ.map (MulAction.toPerm g).toEmbedding) :=
    comp_inv_smul_mem_simplex g hz
  by_cases hdis : Disjoint (σ.map (MulAction.toPerm g).toEmbedding) σ
  · have h2 : d g = 2 := weightDist_eq_two hgz hz hdis
    linarith [show weightDist x.weight z.weight < 1 from hx.1,
      show weightDist (g • x).weight z.weight < 1 from hgx.1]
  · obtain ⟨w, hw, hwσ⟩ := Finset.not_disjoint_iff.1 hdis
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hw
    have hgF : g ∈ F := ⟨hg, v, hv, hwσ⟩
    linarith [show weightDist x.weight z.weight < d g / 2 from mem_iInter₂.1 hx.2 g hgF,
      show weightDist (g • x).weight z.weight < d g / 2 from mem_iInter₂.1 hgx.2 g hgF]

/-- A quotient by the orbits of an action that is free on vertices and fixes no face is a
covering. -/
theorem isQuotientCoveringMap [IsCancelSMul G V] {X : Type*} [TopologicalSpace X]
    (hfix : ∀ (g : G), ∀ σ ∈ K.faces, σ.map (MulAction.toPerm g).toEmbedding = σ → g = 1)
    {p : Realization K → X} (hp : IsQuotientMap p)
    (hfib : ∀ {x y}, p x = p y ↔ x ∈ MulAction.orbit G y) : IsQuotientCoveringMap p G where
  toIsQuotientMap := hp
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := hfib
  disjoint := exists_nhds_disjoint hfix

omit [IsInvariant G K] in
/-- A space covered by the realisation of a finitely null complex is path connected and its
higher homotopy groups vanish. -/
theorem pathConnectedSpace_and_subsingleton {X : Type*} [TopologicalSpace X]
    {p : Realization K → X} (hK : IsFinitelyNull K) (hp : IsCoveringMap p)
    (hs : p.Surjective) :
    PathConnectedSpace X ∧ ∀ x : X, ∀ n ≥ 2, Subsingleton (π_ n X x) := by
  have hnull := isCompactlyNull_realization hK
  have := hnull.pathConnectedSpace
  refine ⟨hs.pathConnectedSpace hp.continuous, fun x n hn => ?_⟩
  obtain ⟨e, rfl⟩ := hs x
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have : NeZero n := ⟨by omega⟩
  exact hp.subsingleton_homotopyGroup_base e (hnull.subsingleton_homotopyGroup e)

end GarsideBaxter.Polyhedron
