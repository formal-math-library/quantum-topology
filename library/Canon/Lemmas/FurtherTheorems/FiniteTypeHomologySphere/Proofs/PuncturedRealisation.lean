/-
Realisations of trivalent graphs in closed 3-manifolds, after a puncture.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.Linked
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Capping.Congr
import Canon.Lemmas.Clasper.CarrierInterior
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryCollar
import Canon.Lemmas.FiniteTypeFoundations.Topology.YGraphClassSurgery
import Canon.Lemmas.Jacobi.EdgeWedgeTranslation
import Canon.Lemmas.Jacobi.Vacuum.Glue
import Canon.Lemmas.Manifold.DiscTheoremLarge
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold3.KKT.Universality.Assembly.Atlas
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.CapLagrangian
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.PuncturedCubes

/-!
# Punctured realisations of trivalent graphs

A realisation of a trivalent graph by Y-graphs in a closed 3-manifold misses a ball.  Without this
ball the Y-graphs are linked as the graph in a cobordism between discs.

## Main results

* `FurtherTheorems.FiniteTypeHomologySphere.exists_isLinkedFamily_outside`.
* `FurtherTheorems.FiniteTypeHomologySphere.exists_isLeafBracket_of_isGraphRealisation`: the surgeries.
-/

open Set Metric TopologicalSpace FiniteTypeFoundations FurtherTheorems.LMOFunctor
open Clasper hiding hopfPoint
open FurtherTheorems.HomologySphereFiltration (IsReversedBall)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.FiniteTypeHomologySphere

section Ball

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N]
  {oN : Manifold.Orientation (𝓡 3) N}

/-- An embedding of space agrees on a ball with one that stays close to the image of the ball. -/
theorem exists_isLocalDiffeomorph_eqOn_closedBall {f : Space → N}
    (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f) (hinj : Function.Injective f)
    (ho : (Manifold.Orientation.euclidean 3).Preserves oN f) {r b : ℝ} (hr : 0 < r) (hrb : r < b) :
    ∃ f' : Space → N, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f' ∧ Function.Injective f' ∧
      (Manifold.Orientation.euclidean 3).Preserves oN f' ∧ (∀ v, f' v ∈ f '' ball 0 b) ∧
      ∀ v ∈ closedBall 0 r, f' v = f v := by
  obtain ⟨φ, hφ, hφi, hφo, hφb, hφr⟩ := Manifold.exists_isLocalDiffeomorph_smul (n := 3) hr hrb
  let A : Space ≃L[ℝ] Space := ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_pos.2 hr).ne')
  have hA : ∀ v, A v = r⁻¹ • v := fun v => rfl
  have hAo : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) A := by
    refine Manifold.Orientation.euclidean_preserves_of_det_pos A ?_
    have hA : (A.toLinearEquiv : Space →ₗ[ℝ] Space) = r⁻¹ • LinearMap.id := rfl
    rw [hA, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos (inv_pos.2 hr) _
  have hAd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ A := A.toDiffeomorph.isLocalDiffeomorph
  have hφA : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ ∘ A) := fun v => (hAd v).comp _ _ (hφ _)
  refine ⟨f ∘ φ ∘ A, fun v => (hφA v).comp _ _ (hf _), hinj.comp (hφi.comp A.injective),
    fun v => (ho _).comp ((hφo _).comp (hAo v) (hφ.mdifferentiable (by simp) _)
      (hAd.mdifferentiable (by simp) _)) (hf.mdifferentiable (by simp) _)
        (hφA.mdifferentiable (by simp) _), fun v => mem_image_of_mem f (hφb _), fun v hv => ?_⟩
  have hv' : A v ∈ closedBall (0 : Space) 1 := by
    rw [hA, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.2 hr).le,
      inv_mul_le_one₀ hr]
    exact mem_closedBall_zero_iff.1 hv
  show f (φ (A v)) = f v
  rw [hφr _ hv', hA, smul_inv_smul₀ hr.ne']

end Ball

/-- The points of the unit discs of the standard Hopf link have norm at most `2`. -/
theorem norm_hopfPoint_le (b : Bool) {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖hopfPoint b w‖ ≤ 2 := by
  have h : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    rw [← Complex.normSq_add_mul_I, Complex.re_add_im, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  refine (sq_le_sq₀ (norm_nonneg _) zero_le_two).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  cases b <;> simp [hopfPoint] <;> nlinarith

section Hull

open Manifold3.KKT (RealisationAtlas)

variable {N : BordismB.ClosedOrientedManifold 3} {m : ℕ} {D : Jacobi.Diagram (Fin m) Empty}
  {S : Fin m → GraphClasper N.orientation (∅ : Set N.carrier)} (R : RealisationAtlas D S)

/-- The Y-graphs of a realisation, with large closed balls around the Hopf links. -/
def hull : Set N.carrier :=
  (⋃ v, (S v).carrier) ∪ ⋃ h ∈ D.tailSlots, R.ball h '' closedBall 0 3

theorem isClosed_hull : IsClosed (hull R) :=
  (isClosed_iUnion_of_finite fun v => (S v).isCompact_carrier.isClosed).union
    (isClosed_biUnion_finset fun h hh => ((isCompact_closedBall _ _).image
      (R.ball_cores h hh).1.contMDiff.continuous).isClosed)

theorem hull_ne_univ [Nonempty N.carrier] : hull R ≠ univ := by
  intro e
  have hc : IsClosed (⋃ h ∈ D.tailSlots, R.ball h '' closedBall 0 3) :=
    isClosed_biUnion_finset fun h hh => ((isCompact_closedBall _ _).image
      (R.ball_cores h hh).1.contMDiff.continuous).isClosed
  have hB : (⋃ h ∈ D.tailSlots, R.ball h '' closedBall 0 3) = univ := by
    have hd : Dense (⋂ v, (S v).carrierᶜ) := by
      exact dense_iInter_of_isOpen (fun v => (S v).isCompact_carrier.isClosed.isOpen_compl)
        fun v => (S v).dense_compl_carrier
    refine univ_subset_iff.1 (hd.closure_eq ▸ hc.closure_subset_iff.2 fun x hx => ?_)
    rcases (e ▸ mem_univ x : x ∈ hull R) with hx' | hx'
    · obtain ⟨v, hv⟩ := mem_iUnion.1 hx'
      exact absurd hv (mem_iInter.1 hx v)
    · exact hx'
  obtain ⟨x⟩ := ‹Nonempty N.carrier›
  obtain ⟨h, hh, -⟩ := mem_iUnion₂.1 (hB ▸ mem_univ x)
  obtain ⟨u, hu⟩ := exists_norm_eq Space (c := 4) (by norm_num)
  obtain ⟨h', hh', v, hv, e'⟩ := mem_iUnion₂.1 (hB ▸ mem_univ (R.ball h u))
  obtain rfl : h' = h := by_contra fun hne =>
    disjoint_left.1 (R.disjoint_ball hh' hh hne) ⟨v, rfl⟩ (e' ▸ ⟨_, rfl⟩)
  rw [(R.ball_cores h' hh).2.1 e', mem_closedBall_zero_iff, hu] at hv
  norm_num at hv

/-- The two leaves at an edge of a realisation are the circles of the standard Hopf link in the ball
of the edge, and the other leaves lie in other balls. -/
theorem exists_edgeBall (a : Fin m × Fin 3) : ∃ h ∈ D.tailSlots, (∃ β : Bool, ∀ z : Circle,
      R.χ a.1 (Sum.inl (R.leafAt a.1 a.2)) (0, (z : ℂ)) = R.ball h (hopfPoint β z) ∧
      R.χ (D.slotPair a).1 (Sum.inl (R.leafAt (D.slotPair a).1 (D.slotPair a).2)) (0, (z : ℂ)) =
        R.ball h (hopfPoint (!β) z)) ∧
    ∀ s, s ≠ a → s ≠ D.slotPair a → ∀ z : Circle,
      R.χ s.1 (Sum.inl (R.leafAt s.1 s.2)) (0, (z : ℂ)) ∉ range (R.ball h) := by
  have key : ∀ h ∈ D.tailSlots, ∀ z : Circle,
      R.χ h.1 (Sum.inl (R.leafAt h.1 h.2)) (0, (z : ℂ)) = R.ball h (hopfPoint false z) ∧
      R.χ (D.slotPair h).1 (Sum.inl (R.leafAt (D.slotPair h).1 (D.slotPair h).2)) (0, (z : ℂ)) =
        R.ball h (hopfPoint true z) := fun h hh z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hopfPoint_exp, hopfPoint_exp, Circle.coe_exp]
    exact (R.ball_cores h hh).2.2.2 t
  have tail : ∀ s, ∃ h ∈ D.tailSlots, s = h ∨ s = D.slotPair h := fun s =>
    (D.mem_tailSlots_or_slotPair_mem s).elim (fun h => ⟨s, h, Or.inl rfl⟩)
      fun h => ⟨_, h, Or.inr (Jacobi.Vacuum.slotPair_slotPair D s).symm⟩
  obtain ⟨h, hh, ha⟩ := tail a
  refine ⟨h, hh, ?_, fun s hsa hsb z hz => ?_⟩
  · rcases ha with rfl | rfl
    · exact ⟨false, key _ hh⟩
    · refine ⟨true, fun z => ?_⟩
      rw [Jacobi.Vacuum.slotPair_slotPair]
      exact (key _ hh z).symm
  · obtain ⟨h', hh', hs⟩ := tail s
    have hne : h' ≠ h := by
      rintro rfl
      rcases ha with rfl | rfl <;> rcases hs with rfl | rfl
      · exact hsa rfl
      · exact hsb rfl
      · exact hsb (Jacobi.Vacuum.slotPair_slotPair D _).symm
      · exact hsa rfl
    refine disjoint_left.1 (R.disjoint_ball hh' hh hne) ?_ hz
    rcases hs with rfl | rfl
    exacts [⟨_, (key _ hh' z).1.symm⟩, ⟨_, (key _ hh' z).2.symm⟩]

/-- A graph without legs, with its legs named by `Fin 0`. -/
def noLegs (D : Jacobi.Diagram (Fin m) Empty) : Jacobi.Diagram (Fin m) (Fin 0) :=
  D.map (Equiv.sumCongr (Equiv.refl _) (Equiv.equivOfIsEmpty Empty (Fin 0)))

theorem noLegs_pair (D : Jacobi.Diagram (Fin m) Empty) (a : Fin m × Fin 3) :
    (noLegs D).pair (Sum.inl a) = Sum.inl (D.slotPair a) := by
  show Sum.map _ _ (D.pair (Sum.inl a)) = _
  rw [Jacobi.Vacuum.pair_inl]
  rfl

variable [ConnectedSpace N.carrier] [SecondCountableTopology N.carrier]

/-- **The Y-graphs of a realisation are linked as the graph after a puncture.** -/
theorem exists_isLinkedFamily_outside {i : Space → N.carrier} (hi : IsReversedBall N.orientation i)
    (hS : Pairwise fun v w => Disjoint (S v).carrier (S w).carrier)
    (hd : Disjoint (hull R) (range i))
    (hU : ∀ v, ∃ (ends : Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes × Fin 3 ≃
        Fin (S v).numEdges × Bool) (twist : Fin (S v).numEdges → Bool)
        (χ : Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes → ℝ × ℂ → N.carrier),
      IsAtlas N.orientation ∅ (S v).leaf (S v).diskLeaf (S v).node (S v).edge ends twist χ ∧
        ∀ c, ∀ p ∈ chartDomain c, χ c p ∈ outside hi) :
    ∃ χ, IsLinkedFamily (fun b z => hopfPoint b (z : ℂ)) (noLegs D) Fin.elim0 (outsidePiece hi)
      (fun v => (S v).restrictOpens (outside hi) (hU v)) R.ends χ R.leafAt Fin.elim0 := by
  have hO : hull R ⊆ outside hi := fun x hx ⟨v, _, e⟩ => disjoint_left.1 hd hx ⟨v, e⟩
  choose χ' hat hsub heq using fun v => (R.isAtlas v).exists_isAtlas_subset_eqOn
    (outside hi).isOpen (((subset_iUnion (fun v => (S v).carrier) v).trans subset_union_left).trans hO)
  have hχ : ∀ v c, ∀ p ∈ chartDomain c, χ' v c p ∈ outside hi := fun v c p hp =>
    (hsub v c (mem_image_of_mem _ hp)).1
  -- the cores of the leaves are the old ones
  have hcore : ∀ (a : Fin m × Fin 3) (z : Circle),
      (opensLift (outside hi) (χ' a.1 (Sum.inl (R.leafAt a.1 a.2))) (0, (z : ℂ)) : N.carrier) =
        R.χ a.1 (Sum.inl (R.leafAt a.1 a.2)) (0, (z : ℂ)) := fun a z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [Circle.coe_exp]
    have h := Manifold3.KKT.mem_stdAnnulus_core t
    exact (coe_opensLift (hχ _ _ _ (stdPiece_subset_chartDomain (Sum.inl _) h))).trans
      (heq _ _ (Or.inl h))
  -- balls around the Hopf links off the puncture
  have hball : ∀ a : Fin m × Fin 3, ∃ (f : Space → outside hi) (β : Bool),
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f ∧ Function.Injective f ∧
      (Manifold.Orientation.euclidean 3).Preserves (N.orientation.restrictOpens (outside hi)) f ∧
      (∀ z : Circle,
        opensLift (outside hi) (χ' a.1 (Sum.inl (R.leafAt a.1 a.2))) (0, (z : ℂ)) =
          f (hopfPoint β z) ∧
        opensLift (outside hi) (χ' (D.slotPair a).1
          (Sum.inl (R.leafAt (D.slotPair a).1 (D.slotPair a).2))) (0, (z : ℂ)) =
            f (hopfPoint (!β) z)) ∧
      ∀ s, s ≠ a → s ≠ D.slotPair a → ∀ v (z : Circle),
        f v ≠ opensLift (outside hi) (χ' s.1 (Sum.inl (R.leafAt s.1 s.2))) (0, (z : ℂ)) := by
    intro a
    obtain ⟨h, hh, ⟨β, hβ⟩, hother⟩ := exists_edgeBall R a
    obtain ⟨hf, hfi, hfo, -⟩ := R.ball_cores h hh
    obtain ⟨f, hf', hfi', hfo', hfb, hfr⟩ := exists_isLocalDiffeomorph_eqOn_closedBall hf hfi hfo
      zero_lt_two (show (2 : ℝ) < 3 by norm_num)
    have hfO : ∀ v, f v ∈ outside hi := fun v => hO (Or.inr (mem_iUnion₂.2 ⟨h, hh,
      image_mono ball_subset_closedBall (hfb v)⟩))
    have hz : ∀ b (z : Circle), f (hopfPoint b z) = R.ball h (hopfPoint b z) := fun b z =>
      hfr _ (mem_closedBall_zero_iff.2 (norm_hopfPoint_le b (Circle.norm_coe z).le))
    refine ⟨fun v => ⟨f v, hfO v⟩, β,
      Manifold.isLocalDiffeomorph_codRestrict_opens hf' (outside hi) hfO,
      fun v w e => hfi' (congrArg Subtype.val e), fun v => ?_, fun z => ⟨?_, ?_⟩,
      fun s hsa hsb v z e => ?_⟩
    · exact Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : outside hi → _))
        (N.orientation.restrictOpens_preserves (outside hi) _) (hfo' v)
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
        ((Manifold.isLocalDiffeomorph_codRestrict_opens hf' (outside hi) hfO).mdifferentiable
          (by simp) v)
    · exact Subtype.ext ((hcore a z).trans ((hβ z).1.trans (hz _ _).symm))
    · exact Subtype.ext ((hcore _ z).trans ((hβ z).2.trans (hz _ _).symm))
    · refine hother s hsa hsb z ?_
      rw [← hcore, ← e]
      exact image_subset_range _ _ (hfb v)
  obtain ⟨c, hc, hc0⟩ := hi.puncture.exists_collar
  refine ⟨fun v c => opensLift (outside hi) (χ' v c),
    { legsOnVertices := fun l => l.elim0
      isYGraph := fun v => ⟨(R.isYGraph v).1, (R.isYGraph v).2.1, (R.isYGraph v).2.2.1,
        isConnected_carrier_restrictOpens (R.isYGraph v).2.2.2
          (((subset_iUnion (fun v => (S v).carrier) v).trans subset_union_left).trans hO)⟩
      disjoint := fun v w hvw => ?_
      isAtlas := fun v => (hat v).restrictOpens (outside hi) (hχ v)
      bijective_leafAt := R.bijective_leafAt
      ends_leafAt := R.slot
      exists_isPushOff := ⟨c, Fin.elim0, hc, hc0, fun l => l.elim0, fun l => l.elim0,
        fun l => l.elim0⟩
      continuousOn_leg := fun l => l.elim0
      leg_inj := fun l => l.elim0
      core_leg := fun v i l => l.elim0
      parallel_leg := fun v i l => l.elim0
      core_edge := fun a b hab => ?_
      disc_edge := fun a b hab => ?_ }⟩
  · show Disjoint ((S v).restrictOpens (outside hi) (hU v)).carrier
      ((S w).restrictOpens (outside hi) (hU w)).carrier
    rw [GraphClasper.carrier_restrictOpens, GraphClasper.carrier_restrictOpens]
    exact (hS hvw).preimage _
  · obtain rfl := Sum.inl_injective ((noLegs_pair D a).symm.trans hab)
    obtain ⟨f, β, hf, hfi, hfo, hfz, -⟩ := hball a
    exact ⟨f, β, hf, hfi, hfo, hfz⟩
  · obtain rfl := Sum.inl_injective ((noLegs_pair D a).symm.trans hab)
    obtain ⟨f, β, hf, -, -, hfz, hother⟩ := hball a
    exact ⟨⟨fun w => f (hopfPoint β w), hf.contMDiff.continuous.comp
      ((continuous_hopfPoint β).comp continuous_subtype_val)⟩, fun z => (hfz z).1.symm,
      fun s hsa hsb w z => hother s hsa hsb _ z⟩

/-- **The surgeries on a realisation after a puncture.**  The homology spheres obtained by surgery
along the subfamilies of a realisation of a trivalent graph cap cobordisms between discs whose
alternating sum is a bracket with the leaves of the graph. -/
theorem exists_isLeafBracket_of_isGraphRealisation (hS : IsGraphRealisation D S)
    (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier) {U : Fin m → Set N.carrier}
    {κ : ∀ a, Fin (S a).numEdges × Bool → ℝ × ℂ → N.carrier}
    (hκ : ∀ a, (S a).IsSurgeryTube (U a) (κ a)) (hU : Pairwise fun a b => Disjoint (U a) (U b))
    {W : Finset (Fin m) → BordismB.ClosedOrientedManifold 3}
    (hW : ∀ s, Manifold3.IsIntegralHomologySphere (𝓡 3) (W s).carrier)
    (hs : ∀ s : Finset (Fin m), IsTubeSurgery N.orientation
      (fun p : (Σ a : s, Fin (S a).numEdges × Bool) => κ p.1 p.2) (W s).orientation) :
    ∃ (M₀ : LagrangianClass 0 0) (M : Cobordism 0 0) (P : M.InteriorPiece)
      (C : Finset (Fin m) → Cobordism 0 0) (c : Finset (Fin m) → yGraphClass M₀), M.IsLagrangian ∧
      (∀ s, Quot.mk _ (C s) = (c s).1.1 ∧ (C s).IsCappedBy (W s)) ∧
      (∑ s : Finset (Fin m), (-1 : ℚ) ^ s.card • Finsupp.single (c s) 1) ∈ yFiltration M₀ m ∧
      IsLeafBracket (-1) M₀ (noLegs D) Fin.elim0 P
        (∑ s : Finset (Fin m), (-1 : ℚ) ^ s.card • Finsupp.single (c s) 1) := by
  obtain ⟨R⟩ := Manifold3.KKT.nonempty_realisationAtlas hS
  have hc : ∀ s, ConnectedSpace (W s).carrier := fun s => by
    obtain ⟨-, -, -, -, h, -⟩ := hW s
    exact h
  obtain ⟨i, hi, V, κ', C, hK, hV, hC⟩ := exists_isSurgeryAlong_outsidePiece hκ hU hc hs
    (isClosed_hull R) (hull_ne_univ R)
    fun v => (subset_iUnion (fun v => (S v).carrier) v).trans subset_union_left
  have hcap : ∀ s, (C s).IsCappedBy (W s) := fun s => by
    obtain ⟨_, _, j, hj, e⟩ := (hC s).1
    exact hj.isCappedBy_puncture.congr e.symm
  have hlag : ∀ s, (C s).IsLagrangian := fun s => isLagrangian_of_isCappedBy (hcap s) (hW s)
  obtain ⟨χ, hχ⟩ := exists_isLinkedFamily_outside R hi hS.2.1 hK
    fun v => (hV v).2.2.exists_isAtlas_of_subset (hV v).2.1
  let T : Fin m → GraphClasper (outsidePiece hi).space.orientation
      (∅ : Set (outsidePiece hi).space.carrier) := fun a =>
    (S a).restrictOpens (outside hi) ((hV a).2.2.exists_isAtlas_of_subset (hV a).2.1)
  let O : Fin m → Set (outsidePiece hi).space.carrier := fun a => Subtype.val ⁻¹' V a
  let ν : ∀ a, Fin (T a).numEdges × Bool → ℝ × ℂ → (outsidePiece hi).space.carrier := fun a x =>
    opensLift (outside hi) (κ' a x)
  have hT : ∀ a, (T a).IsYGraph ∧ (T a).IsSurgeryTube (O a) (ν a) := fun a =>
    ⟨hχ.isYGraph a, (hV a).2.2.restrictOpens (hV a).2.1⟩
  have hO : Pairwise fun a b => Disjoint (O a) (O b) := fun a b hab =>
    ((hU hab).mono (hV a).1 (hV b).1).preimage _
  -- the surgeries lie in the class of the punctured manifold
  have hM := isLagrangian_of_isCappedBy hi.isCappedBy_puncture hN
  have hmem : ∀ s, (⟨_, C s, rfl, hlag s⟩ : LagrangianClass 0 0) ∈
      yGraphClass ⟨_, hi.puncture, rfl, hM⟩ := fun s =>
    eqvGen_of_reflTransGen (Cobordism.IsSurgeryAlong.reflTransGen
      (G := fun a => T (s.equivFin.symm a)) (U := fun a => O (s.equivFin.symm a))
      (κ := fun a => ν (s.equivFin.symm a)) (fun a => hT _)
      (fun a b hab => hO fun e => hab (s.equivFin.symm.injective (Subtype.ext e)))
      ((hC s).2.reindex (Equiv.sigmaCongrLeft (β := fun a : s => Fin (T a).numEdges × Bool)
        s.equivFin.symm)))
  have hx : IsSurgeryBracket _ (outsidePiece hi) T (∑ s : Finset (Fin m),
      (-1 : ℚ) ^ s.card • Finsupp.single ⟨⟨_, C s, rfl, hlag s⟩, hmem s⟩ 1) :=
    ⟨O, ν, C, _, hT, hO, fun s => ⟨rfl, (hC s).2⟩, rfl⟩
  refine ⟨_, hi.puncture, outsidePiece hi, C, _, hM, fun s => ⟨rfl, hcap s⟩, ?_,
    hχ.isLeafBracket linksWith_hopfPoint hx⟩
  cases m with
  | zero => exact Submodule.mem_top
  | succ m => exact Submodule.subset_span ⟨⟨⟨_, hi.puncture, rfl, hM⟩, .refl _⟩, _, rfl, _, T, hx⟩

end Hull

end FurtherTheorems.FiniteTypeHomologySphere

end
