/-
Changes of the circles of one kind carry the classes on generators with a point in each window.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleNonneg
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Frame
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Relation
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepMaps

/-!
# Triangle maps and frames

Let the circles of a diagram and the new family of a triangle step follow a frame whose connected
set holds the basepoint.  The triangles that the map of hat groups counts have non-negative domains
that vanish at the basepoint, so they lead from generators with a point in each window to such
generators, and the step carries the classes on these generators.

## Main results

* `FurtherProofs.ContactClass.leadsAlong_upper`: a change of the upper circles.
* `FurtherProofs.ContactClass.leadsAlong_lower`: a change of the lower circles.
-/

open Set FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis.HS StatementNotions FurtherProofs.FloerNaturality
open Complex (I)
open scoped Manifold ContDiff Polynomial

namespace FurtherProofs.ContactClass

section Domain

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The points of a tuple in a torus lie on its circles. -/
private theorem mem_circleSet_of_mem_torus {c : Fin d → Circle → S} {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ c)) {p : S} (hp : p ∈ SymmetricProductSpace.points x) :
    p ∈ circleSet c := by
  obtain ⟨P, hP, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
  exact mem_iUnion.2 ⟨k, hP k⟩

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b c : Fin d → Circle → S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {T : ℝ} {x y v : SymmetricProductSpace S d} {z : S} {C : Set S}

/-- A non-zero count of triangles whose multiplicity at a marked point is not positive gives a
domain without negative coefficients that vanishes at this point. -/
private theorem exists_isTriangleDomain (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c)
    (hK : IsTriangleFamily (range ∘ a) (range ∘ b) (range ∘ c) B V g Jab Jbc Jac T K)
    (hC : circleSet a ∪ circleSet b ∪ circleSet c = C)
    (hB : ∀ p ∉ C, ∃ q ∈ B, q ∈ connectedComponentIn Cᶜ p) (hz : z ∈ B) {k : ℤ} (hk : k ≤ 0)
    (h : triangleLevelCount (range ∘ a) (range ∘ b) (range ∘ c) z K x y v k ≠ 0) :
    ∃ f : S → ℤ, IsTriangleDomain a b c x y v f ∧
      (∀ u ∈ Cᶜ, ∀ u' ∈ connectedComponentIn Cᶜ u, f u' = f u) ∧ (∀ u ∉ C, 0 ≤ f u) ∧
      f z = 0 := by
  obtain ⟨u, ψ, -, hmul, hu⟩ := nonempty_of_ncard_ne_zero fun h0 => h (by
    rw [triangleLevelCount, h0, Nat.cast_zero])
  have hC' : (univ \ (circleSet a ∪ circleSet b)) \ circleSet c = Cᶜ := by
    rw [sdiff_sdiff, ← compl_eq_univ_sdiff, hC]
  have hne : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ∈ puncturedTriangle := fun w hw =>
    ⟨Metric.ball_subset_closedBall hw, fun h => by
      simp only [mem_insert_iff, mem_singleton_iff] at h
      rcases h with rfl | rfl | rfl <;> simp at hw⟩
  obtain ⟨⟨⟨-, hab, hV, -, hBV, -⟩, -⟩, ⟨-, hbc, -⟩, -⟩ :=
    hK.2.1 0 (hne 0 (Metric.mem_ball_self one_pos))
  obtain ⟨f, hf, hf0, hfm⟩ := exists_nonneg_isTriangleDomain ha hb hc hV hBV
    (fun w hw => (hK.2.1 w (hne w hw)).1.2.2.1 0 (left_mem_Icc.2 zero_le_one))
    (fun p hp => by
      rw [hC'] at hp ⊢
      obtain ⟨q, hq, hqp⟩ := hB p hp
      exact ⟨q, hqp, hq⟩) hu
  have hoff : z ∉ circleSet a ∧ z ∉ circleSet b ∧ z ∉ circleSet c := by
    simp only [iUnion_union_distrib, disjoint_union_right] at hab hbc
    exact ⟨disjoint_left.1 hab.1 hz, disjoint_left.1 hab.2 hz, disjoint_left.1 hbc.2 hz⟩
  have hfz : f z = k := (hmul _).1 ((hfm z hoff.1 hoff.2.1 hoff.2.2 _).2 rfl)
  refine ⟨f, hf, hC' ▸ hf.const, fun u hu => hf0 u (hC' ▸ hu), le_antisymm (hfz.trans_le hk) ?_⟩
  exact hf0 z ⟨⟨mem_univ z, fun h => h.elim hoff.1 hoff.2.1⟩, hoff.2.2⟩

end Domain

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- A homotopy equivalence of Floer complexes induces an isomorphism of Floer groups. -/
private theorem exists_equiv_inducesOnHomology {f : Flavour} {n n' : FloerVertex X f s}
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (h : HasHomotopyInverse n.chainU n.chainDifferential n'.chainU n'.chainDifferential φ) :
    ∃ e : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup, InducesOnHomology φ e.toLinearMap := by
  obtain ⟨ψ, h, h', h₁, h₂⟩ := h
  obtain ⟨m, hm⟩ := exists_inducesOnHomology h.2 h.1
  obtain ⟨m', hm'⟩ := exists_inducesOnHomology h'.2 h'.1
  exact ⟨.ofLinearMap m m' ((inducesOnHomology_of_areHomotopic (hm.comp hm') h₂).unique .id)
    ((inducesOnHomology_of_areHomotopic (hm'.comp hm) h₁).unique .id), hm⟩

variable {n n' : FloerVertex X Flavour.hat s} {κ : Type*} {Z : Set n.diagram.Surface}
  {Ψ : κ → OpenPartialHomeomorph n.diagram.Surface ℂ}

/-- Generators with a point in each window meet the squares. -/
private theorem meetsSquares_of_mem_meeting {x : n.diagram.Generator}
    (hx : x ∈ meeting n.diagram fun j => n.diagram.inclusion '' square (Ψ j)) :
    MeetsSquares Ψ x.1 := fun j => by
  obtain ⟨p, hp, q, hq, e⟩ := hx j
  exact ⟨p, hp, n.diagram.isDiagram.complexStructure.isEmbedding.injective e ▸ hq⟩

/-- Generators that correspond to tuples that meet the squares have a point in each window. -/
private theorem mem_meeting_of_carries {h : n.diagram.Surface → n'.diagram.Surface}
    (hh : n'.diagram.inclusion ∘ h = n.diagram.inclusion) {v : n.diagram.SymProduct}
    {y : n'.diagram.Generator} (hv : Carries h v y.1) (hm : MeetsSquares Ψ v) :
    y ∈ meeting n'.diagram fun j => n.diagram.inclusion '' square (Ψ j) := fun j => by
  obtain ⟨p, σ, rfl, e⟩ := hv
  obtain ⟨_, hq, hqs⟩ := hm j
  obtain ⟨i, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hq
  exact ⟨h (p i), e ▸ SymmetricProductSpace.mem_points_mk.2 ⟨σ.symm i, by simp⟩, p i, hqs,
    (congrFun hh (p i)).symm⟩

/-- Every region of the three families of a triangle step holds a marked point. -/
private theorem exists_mem_marked (τ : TripleData n.diagram) {C : Set n.diagram.Surface}
    (hC : circleSet n.diagram.lower ∪ circleSet n.diagram.upper ∪ circleSet τ.third = C) :
    ∀ p ∉ C, ∃ q ∈ τ.marked, q ∈ connectedComponentIn Cᶜ p := by
  have h := τ.meetsEveryRegion
  rwa [iUnion_union_distrib, iUnion_union_distrib, ← circleSet, ← circleSet, ← circleSet, hC] at h

/-- **A change of the upper circles** along a frame carries the classes on the generators with a
point in each window. -/
theorem leadsAlong_upper
    (σ : UpperTriangleStep Flavour.hat s n.diagram n.path n'.diagram n'.path) (hΨ : IsFrame Z Ψ)
    (hZ : n.diagram.basepoint ∈ Z) (ha : Follows Z Ψ 1 (circleSet n.diagram.lower))
    (hb : Follows Z Ψ I (circleSet n.diagram.upper)) (hc : Follows Z Ψ I (circleSet σ.third)) :
    LeadsAlong (fun j => n.diagram.inclusion '' square (Ψ j)) n n' := by
  obtain ⟨φ, hφ, hinv⟩ := exists_isUpperChainMap σ
  obtain ⟨m, hm⟩ := exists_equiv_inducesOnHomology hinv
  have hσ := isMap_of_isUpperChainMap hφ hm
  refine ⟨m, .upper σ _ hσ, fun h hh => ?_⟩
  obtain ⟨J, ⟨θ, hθ⟩, hJ⟩ := HoldsForGenericPath.exists_path hσ
  obtain ⟨⟨K₀, hK₀⟩, G, -, hG, hGm⟩ := hJ θ hθ 1 le_rfl
  obtain ⟨K, hK⟩ := @Dense.nonempty _ _ _ ⟨⟨K₀, hK₀⟩⟩ hG
  refine IsVertexClassOn.map (hGm K hK) (fun x y hx hy i hi j hj => ?_) hh
  obtain ⟨hl, hu, -⟩ := DiagramClasses.isCurveFamily_and_crosses n.diagram.isDiagram
    (a := n.diagram.lower) (b := n.diagram.upper) fun _ _ => ⟨rfl, rfl⟩
  have ht := Diag.isCurveFamily_of_isSmoothEmbedding σ.third_isSmoothEmbedding σ.third_disjoint
  refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
  split_ifs with hv
  · refine Finset.sum_eq_zero fun q _ => by_contra fun h0 =>
      hy (mem_meeting_of_carries σ.inclusion_eq.1 hv ?_)
    have hq : i - j + (q.2 : ℤ) ≤ 0 := by
      rw [show i = 0 from hi, show j = 0 from hj, sub_zero, zero_add]
      exact q.2.2
    obtain ⟨f, hf, hfC, hf0, hfz⟩ := exists_isTriangleDomain hl hu ht K.2 (union_assoc _ _ _)
      (exists_mem_marked _ (union_assoc _ _ _)) σ.basepoint_mem hq (right_ne_zero_of_mul h0)
    exact hΨ.meetsSquares_lower hl ha (isClosed_iUnion_of_finite hu.isClosed_range)
      (isClosed_iUnion_of_finite ht.isClosed_range) hb hc hfC hf0 hZ hfz hf.lower
      (fun p hp => .inl (mem_circleSet_of_mem_torus x.1.2.2 hp))
      (fun p hp => .inr (mem_circleSet_of_mem_torus v.2.2 hp)) (meetsSquares_of_mem_meeting hx)
  · rfl

/-- **A change of the lower circles** along a frame carries the classes on the generators with a
point in each window. -/
theorem leadsAlong_lower
    (σ : LowerTriangleStep Flavour.hat s n.diagram n.path n'.diagram n'.path) (hΨ : IsFrame Z Ψ)
    (hZ : n.diagram.basepoint ∈ Z) (ha : Follows Z Ψ 1 (circleSet n.diagram.lower))
    (hb : Follows Z Ψ I (circleSet n.diagram.upper)) (hc : Follows Z Ψ 1 (circleSet σ.third)) :
    LeadsAlong (fun j => n.diagram.inclusion '' square (Ψ j)) n n' := by
  obtain ⟨φ, hφ, hinv⟩ := exists_isLowerChainMap σ
  obtain ⟨m, hm⟩ := exists_equiv_inducesOnHomology hinv
  have hσ := isMap_of_isLowerChainMap hφ hm
  refine ⟨m, .lower σ _ hσ, fun h hh => ?_⟩
  obtain ⟨J, ⟨θ, hθ⟩, hJ⟩ := HoldsForGenericPath.exists_path hσ
  obtain ⟨⟨K₀, hK₀⟩, G, -, hG, hGm⟩ := hJ θ hθ 1 le_rfl
  obtain ⟨K, hK⟩ := @Dense.nonempty _ _ _ ⟨⟨K₀, hK₀⟩⟩ hG
  refine IsVertexClassOn.map (hGm K hK) (fun x y hx hy i hi j hj => ?_) hh
  obtain ⟨hl, hu, -⟩ := DiagramClasses.isCurveFamily_and_crosses n.diagram.isDiagram
    (a := n.diagram.lower) (b := n.diagram.upper) fun _ _ => ⟨rfl, rfl⟩
  have ht := Diag.isCurveFamily_of_isSmoothEmbedding σ.third_isSmoothEmbedding σ.third_disjoint
  refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
  split_ifs with hv
  · refine Finset.sum_eq_zero fun q _ => by_contra fun h0 =>
      hy (mem_meeting_of_carries σ.inclusion_eq.1 hv ?_)
    have hq : i - j + (q.2 : ℤ) ≤ 0 := by
      rw [show i = 0 from hi, show j = 0 from hj, sub_zero, zero_add]
      exact q.2.2
    obtain ⟨f, hf, hfC, hf0, hfz⟩ := exists_isTriangleDomain ht hl hu K.2 (union_comm _ _)
      (exists_mem_marked _ (by ac_rfl)) σ.basepoint_mem hq (right_ne_zero_of_mul h0)
    exact hΨ.meetsSquares_upper hu hb (isClosed_iUnion_of_finite ht.isClosed_range)
      (isClosed_iUnion_of_finite hl.isClosed_range) hc ha hfC hf0 hZ hfz hf.third
      (fun p hp => .inr (mem_circleSet_of_mem_torus x.1.2.1 hp))
      (fun p hp => .inl (mem_circleSet_of_mem_torus v.2.1 hp)) (meetsSquares_of_mem_meeting hx)
  · rfl

end FurtherProofs.ContactClass
