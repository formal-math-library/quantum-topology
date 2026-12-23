/-
Surgeries of a closed 3-manifold along subfamilies of claspers, after a puncture.
-/
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.Punctured
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.YScheme
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.Capping
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.SurgeryStep

/-!
# Punctured surgeries along subfamilies of claspers

Disjoint graph claspers in a connected closed oriented 3-manifold miss some ball.  Without this ball
the surgeries along the subfamilies are the surgeries of one cobordism between discs.

## Main results

* `FurtherTheorems.FiniteTypeHomologySphere.isCube_of_isScheme`: the surgeries after a puncture.
-/

open Set Metric Topology TopologicalSpace Clasper FiniteTypeFoundations
open FurtherTheorems.HomologySphereFiltration
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.FiniteTypeHomologySphere

/-- **Surgery along the empty family** keeps a manifold connected. -/
theorem connectedSpace_of_isTubeSurgery {N W : BordismB.ClosedOrientedManifold 3} {ι : Type}
    [IsEmpty ι] {κ : ι → ℝ × ℂ → N.carrier} (h : IsTubeSurgery N.orientation κ W.orientation)
    [ConnectedSpace W.carrier] : ConnectedSpace N.carrier := by
  obtain ⟨f, ν, -, hc, hi, -, -, -, -, -, hcov, -⟩ := exists_isFramedSurgery_of_isTubeSurgery h
  have h0 : GraphClasper.tubeCores κ = ∅ := iUnion_of_empty _
  rw [h0, compl_empty] at hc hi hcov
  rw [iUnion_of_empty, union_empty, image_univ] at hcov
  have e := isHomeomorph_iff_continuous_bijective.2
    ⟨continuousOn_univ.1 hc.continuousOn, injOn_univ.1 hi, range_eq_univ.1 hcov⟩
  exact (e.homeomorph f).symm.surjective.connectedSpace (e.homeomorph f).symm.continuous

/-- Disjoint claspers with nodes in a connected manifold leave out a point. -/
theorem exists_notMem_carrier_family {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N] [ConnectedSpace N]
    {oN : Manifold.Orientation (𝓡 3) N} {m : ℕ} {S : Fin m → GraphClasper oN (∅ : Set N)}
    (hS : ∀ a, 0 < (S a).numNodes) (hd : Pairwise fun a b => Disjoint (S a).carrier (S b).carrier) :
    ∃ x, ∀ a, x ∉ (S a).carrier := by
  by_contra! h
  obtain ⟨x₀⟩ := (inferInstance : Nonempty N)
  obtain ⟨a, ha⟩ := h x₀
  have hclosed : ∀ b, IsClosed (S b).carrier := fun b => (S b).isCompact_carrier.isClosed
  have hopen : IsOpen (S a).carrier := by
    have e : (S a).carrier = (⋃ b : {b // b ≠ a}, (S b).carrier)ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      refine ⟨fun hx b hb => (disjoint_left.1 (hd b.2) hb) hx, fun hx => ?_⟩
      obtain ⟨b, hb⟩ := h x
      by_cases hba : b = a
      · exact hba ▸ hb
      · exact absurd hb (hx ⟨b, hba⟩)
    rw [e]
    exact (isClosed_iUnion_of_finite fun b => hclosed _).isOpen_compl
  obtain ⟨y, hy⟩ := exists_notMem_carrier (S a) (hS a)
  exact hy ((IsClopen.eq_univ ⟨hclosed a, hopen⟩ ⟨x₀, ha⟩).symm ▸ mem_univ y)

section Outside

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace Space N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N} {i : Space → N}

/-- The open part of a manifold outside an embedded closed cube. -/
def outside (h : IsReversedBall oN i) : Opens N :=
  ⟨(i '' standardCube)ᶜ, h.isClosed_image_standardCube.isOpen_compl⟩

instance (h : IsReversedBall oN i) : Nonempty (outside h) :=
  ⟨⟨i !₂[2, 0, 0], fun ⟨p, hp, e⟩ => by
    have := hp.1
    rw [h.injective e] at this
    norm_num at this⟩⟩

variable [SecondCountableTopology N] [CompactSpace N] [ConnectedSpace N]

/-- The part outside the closed cube is an interior piece of the punctured manifold. -/
def outsidePiece (h : IsReversedBall oN i) : h.puncture.InteriorPiece where
  space := { carrier := outside h, orientation := oN.restrictOpens (outside h) }
  map w := (⟨w, fun ⟨p, hp, e⟩ => w.2 ⟨p, (mem_openCube_iff.1 hp).1, e⟩⟩ : ↥(i '' openCube)ᶜ)
  isOrientedPiece := h.isOrientedPiece_puncture (outside h) (fun _ hw => hw) fun _ => rfl

end Outside

/-- **Surgeries off a ball.**  Disjoint claspers in a closed set which is not everything miss a ball
off this set.  Without the ball the surgeries along the subfamilies are surgeries of one cobordism
between discs, along the same claspers. -/
theorem exists_isSurgeryAlong_outsidePiece {N : BordismB.ClosedOrientedManifold 3}
    [ConnectedSpace N.carrier] [SecondCountableTopology N.carrier] {m : ℕ}
    {S : Fin m → GraphClasper N.orientation (∅ : Set N.carrier)} {U : Fin m → Set N.carrier}
    {κ : ∀ a, Fin (S a).numEdges × Bool → ℝ × ℂ → N.carrier}
    (hS : ∀ a, (S a).IsSurgeryTube (U a) (κ a)) (hU : Pairwise fun a b => Disjoint (U a) (U b))
    {W : Finset (Fin m) → BordismB.ClosedOrientedManifold 3}
    (hW : ∀ s, ConnectedSpace (W s).carrier)
    (hs : ∀ s : Finset (Fin m), IsTubeSurgery N.orientation
      (fun p : (Σ a : s, Fin (S a).numEdges × Bool) => κ p.1 p.2) (W s).orientation)
    {K : Set N.carrier} (hK : IsClosed K) (hne : K ≠ univ) (hSK : ∀ a, (S a).carrier ⊆ K) :
    ∃ (i : Space → N.carrier) (hi : IsReversedBall N.orientation i) (V : Fin m → Set N.carrier)
      (κ' : ∀ a, Fin (S a).numEdges × Bool → ℝ × ℂ → N.carrier)
      (C : Finset (Fin m) → Cobordism 0 0), Disjoint K (range i) ∧
      (∀ a, V a ⊆ U a ∧ V a ⊆ outside hi ∧ (S a).IsSurgeryTube (V a) (κ' a)) ∧
      ∀ s, IsPunctured (C s) (W s) ∧ hi.puncture.IsSurgeryAlong (outsidePiece hi)
        (fun p : (Σ a : s, Fin (S a).numEdges × Bool) => opensLift (outside hi) (κ' p.1 p.2))
        (C s) := by
  have hW2 : ∀ s, SecondCountableTopology (W s).carrier := fun s =>
    ChartedSpace.secondCountable_of_sigmaCompact Space (W s).carrier
  -- a ball off the set, and a smaller one in it
  obtain ⟨j, hj, hjK⟩ := exists_isReversedBall N.orientation hK.isOpen_compl
    (nonempty_compl.2 hne)
  have hB : IsClosed (j '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image hj.contMDiff.continuous).isClosed
  obtain ⟨i, hi, hij⟩ := exists_isReversedBall N.orientation (hj.isOpenEmbedding.isOpenMap _
    (isOpen_ball (x := (0 : Space)) (ε := 1))) ⟨j 0, 0, mem_ball_self one_pos, rfl⟩
  -- solid tori off the ball
  choose V κ' hκ' hV using fun a => (hS a).exists_isSurgeryTube_subset hB.isOpen_compl
    fun y hy ⟨v, _, e⟩ => hjK ⟨v, rfl⟩ (hSK a (e ▸ hy))
  have hiV : ∀ a v, i v ∉ V a := fun a v hv => by
    obtain ⟨w, hw, e⟩ := hij ⟨v, rfl⟩
    exact (hV a hv).1 ⟨w, ball_subset_closedBall hw, e⟩
  choose μ hμ hT using fun s : Finset (Fin m) => GraphClasper.exists_isTubeSurgery_family
    (G := fun a : s => S a) (U := fun a : s => U a) (U' := fun a : s => V a)
    (κ := fun a => κ a) (κ' := fun a => κ' a) (fun a => hS a) (fun a => hκ' a)
    (fun a b hab => hU fun e => hab (Subtype.ext e)) (fun a => (hV a).trans inter_subset_right)
    (hs s)
  choose f ν hf using fun s => exists_isFramedSurgery_of_isTubeSurgery (hT s)
  have hμV : ∀ s p, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, μ s p q ∈ V p.1 := fun s p q hq => by
    have hq1 := (mem_ball_zero_iff.1 hq.2).le
    have e : μ s p q = κ' p.1 p.2 q := hμ s p q.1 q.2 hq1
    rw [e]
    exact (hκ' p.1).apply_mem p.2 q.1 hq1
  have hoff : ∀ s v, i v ∈ (GraphClasper.tubeCores (μ s))ᶜ := fun s v hv => by
    obtain ⟨p, t, e⟩ := mem_iUnion.1 hv
    exact hiV p.1 v (e ▸ hμV s p _ ⟨trivial, mem_ball_self one_pos⟩)
  have hi' : ∀ s, IsReversedBall (W s).orientation (f s ∘ i) := fun s =>
    have hopen : IsOpen (GraphClasper.tubeCores (μ s))ᶜ :=
      (hf s).1.isCompact_tubeCores.isClosed.isOpen_compl
    ⟨(hf s).2.1.comp_contMDiff hi.contMDiff (hoff s),
      fun v w e => hi.injective ((hf s).2.2.1 (hoff s v) (hoff s w) e), fun v =>
        ((hf s).2.2.2.1 _ (hoff s v)).neg.comp (hi.reverses v)
          (((hf s).2.1.contMDiffAt (hopen.mem_nhds (hoff s v))).mdifferentiableAt (by simp))
          (hi.contMDiff.mdifferentiableAt (by simp))⟩
  have hVO : ∀ a, V a ⊆ outside hi := fun a y hy ⟨v, _, e⟩ => hiV a v (e ▸ hy)
  refine ⟨i, hi, V, κ', fun s => (hi' s).puncture, disjoint_left.2 fun y hy ⟨v, e⟩ => ?_,
    fun a => ⟨(hV a).trans inter_subset_right, hVO a, hκ' a⟩,
    fun s => ⟨isPunctured_puncture (hi' s), ?_⟩⟩
  · obtain ⟨w, -, e'⟩ := hij ⟨v, rfl⟩
    exact hjK ⟨w, rfl⟩ (e'.trans e ▸ hy)
  -- the surgery off the open cube
  have : Nonempty ↥(i '' openCube)ᶜ := hi.nonempty_outside.to_subtype
  have himg : f s '' (i '' openCube) = (f s ∘ i) '' openCube := (image_comp _ _ _).symm
  have : Nonempty ↥(f s '' (i '' openCube))ᶜ := himg ▸ (hi' s).nonempty_outside.to_subtype
  have key := exists_regluing_of_isFramedSurgery (hf s) (L := i '' openCube)
    fun p q hq ⟨v, _, e⟩ => hiV p.1 v (e ▸ hμV s p q hq)
  rw [himg] at key
  obtain ⟨κ₀, ψ₀, σ₀, h1, h2, h3, h4, h5⟩ := key
  have hrel : IsSurgeryRelBoundary κ₀ hi.puncture.param (hi' s).puncture.param :=
    ⟨h1, fun p hp => hoff s p (by rw [h4] at hp; exact hp), ψ₀, σ₀, h2,
      fun p => Subtype.ext (h5 _ (hoff s p))⟩
  refine hrel.congr fun p q hq => Subtype.ext ?_
  show (opensLift (outside hi) (κ' p.1 p.2) q : N.carrier) = κ₀ p q
  have hq1 := (mem_ball_zero_iff.1 hq.2).le
  rw [h3 p q hq, coe_opensLift (hVO p.1 ((hκ' p.1).apply_mem p.2 q.1 hq1))]
  exact (hμ s p q.1 q.2 hq1).symm

/-- A connected clasper stays connected in an open set around it. -/
theorem isConnected_carrier_restrictOpens {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {O : Opens M} [Nonempty O]
    {G : GraphClasper o γ} (hG : IsConnected G.carrier) (h : G.carrier ⊆ O) {hO} :
    IsConnected (G.restrictOpens O hO).carrier := by
  rw [GraphClasper.carrier_restrictOpens]
  exact hG.preimage_of_isOpenMap Subtype.val_injective O.isOpen.isOpenMap_subtype_val
    fun y hy => ⟨⟨y, h hy⟩, rfl⟩

/-- **The surgeries along the subfamilies after a puncture.**  If closed manifolds are the surgeries
of one manifold along the subfamilies of disjoint claspers, then the punctured manifolds are the
surgeries of a cobordism between discs in the same way. -/
theorem isCube_of_isScheme {N : BordismB.ClosedOrientedManifold 3} {k m : ℕ}
    {W : Finset (Fin m) → BordismB.ClosedOrientedManifold 3} (h : IsScheme N k W)
    {C : Finset (Fin m) → Cobordism 0 0} (hC : ∀ s, IsPunctured (C s) (W s)) :
    IsCube k fun s => (Quot.mk _ (C s) : CobordismClass 0 0) := by
  obtain ⟨S, U, κ, hS, hU, hk, hs⟩ := h
  have hW : ∀ s, ConnectedSpace (W s).carrier := fun s => (hC s).connectedSpace
  have hN2 := ChartedSpace.secondCountable_of_sigmaCompact Space N.carrier
  have hN : ConnectedSpace N.carrier := by
    have : IsEmpty (Σ a : (∅ : Finset (Fin m)), Fin (S a).numEdges × Bool) :=
      ⟨fun p => Finset.notMem_empty _ p.1.2⟩
    exact connectedSpace_of_isTubeSurgery (hs ∅)
  obtain ⟨x, hx⟩ := exists_notMem_carrier_family
    (fun a => ((GraphClasper.isAllowable_iff_of_connected (hS a).1).1 (hS a).2.1).2)
    fun a b hab => (hU hab).mono (hS a).2.2.carrier_subset_tube (hS b).2.2.carrier_subset_tube
  obtain ⟨i, hi, V, κ', C', -, hV, hC'⟩ := exists_isSurgeryAlong_outsidePiece
    (fun a => (hS a).2.2) hU hW hs (isClosed_iUnion_of_finite
      fun a => (S a).isCompact_carrier.isClosed)
    (fun e => by simpa [hx] using (e ▸ mem_univ x : x ∈ ⋃ a, (S a).carrier))
    (subset_iUnion fun a => (S a).carrier)
  have hc' := fun a => isConnected_carrier_restrictOpens (O := outside hi) (hS a).1
    ((hV a).2.2.carrier_subset_tube.trans (hV a).2.1)
    (hO := (hV a).2.2.exists_isAtlas_of_subset (hV a).2.1)
  exact ⟨hi.puncture, outsidePiece hi, fun a => (S a).restrictOpens (outside hi)
      ((hV a).2.2.exists_isAtlas_of_subset (hV a).2.1), fun a => Subtype.val ⁻¹' V a,
    fun a x => opensLift (outside hi) (κ' a x), C', fun a => ⟨hc' a,
      (GraphClasper.isAllowable_iff_of_connected (hc' a)).2
        ((GraphClasper.isAllowable_iff_of_connected (hS a).1).1 (hS a).2.1),
      (hV a).2.2.restrictOpens (hV a).2.1⟩,
    fun a b hab => ((hU hab).mono (hV a).1 (hV b).1).preimage _, hk,
    fun s => ⟨(hC' s).1.mk_eq (hC s) ⟨Diffeomorph.refl _ _ _,
      (W s).orientation.preserves_diffeomorph_refl⟩, (hC' s).2⟩⟩

end FurtherTheorems.FiniteTypeHomologySphere

end
