/-
Fission of a clasper in a piece of a cobordism, with star charts of the Y-graphs.
-/
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Proofs.Beside
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.FissionCut

/-!
# Fission with charts

A connected clasper over star charts without twists splits into Y-graphs near it, one for each node,
also while other surgeries are made away from it.  The Y-graphs have star charts, in which one sees
where their leaves lie.

## Main results

* `FurtherTheorems.LMOFunctor.exists_isFissionBeside_isCutAtlas`
-/

open Set Metric TopologicalSpace Clasper Canon.Clasper FiniteTypeFoundations
open FurtherTheory.SurgeryBracket
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.LMOFunctor

/-- The nodes of an atlas are the nodes of the clasper in the box models. -/
theorem bijective_boxNode {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ}
    {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
    {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
    {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) : Function.Bijective (boxNode h) := by
  refine ⟨fun u u' e => ?_, fun v => ?_⟩
  · simpa using (constituentEquiv nl nd nn).symm.injective (congrArg Subtype.val e)
  · have hv : kindOf (constituentEquiv nl nd nn v.1) = .node := v.2
    rcases e : constituentEquiv nl nd nn v.1 with l | d | u
    · simp [e, kindOf] at hv
    · simp [e, kindOf] at hv
    · exact ⟨u, Subtype.ext ((Equiv.symm_apply_eq _).2 e.symm)⟩

/-- **Fission in a smooth piece** cuts a clasper over star charts without twists. -/
theorem exists_isFission_isCutAtlas {W : Manifold.OrientedManifold.{0} (𝓡 3)}
    {G : GraphClasper W.orientation (∅ : Set W.carrier)} (hc : IsConnected G.carrier)
    (ha : G.IsAllowable)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → W.carrier}
    (hχ : IsAtlas W.orientation ∅ G.leaf G.diskLeaf G.node G.edge ends (fun _ => false) χ)
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → W.carrier}
    (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    {K : Bool → Space → Space} {τ σ : Bool → Circle × ℂ → Space} {φ : Space → Space}
    {B : Set Space} (hK : Cutting.IsEdgeSplit K τ σ φ B) :
    ∃ S V θ ends' χ' leafAt, IsFission κ S V θ ∧
      IsCutAtlas (cutLoop K) ends χ S ends' χ' leafAt := by
  obtain ⟨τ', hl, hτ⟩ := Cutting.exists_circleTubes hχ
  have hQ := (Cutting.exists_toOtherClasper_gluing hc ha hχ hl hτ).2.1
  obtain ⟨V, θ, h⟩ := exists_isFission_pieceClasper hc ha hχ hκ hK hQ
    (Equiv.ofBijective _ (bijective_boxNode hχ))
  exact ⟨_, V, θ, _, _, _, h, isCutAtlas_pieceChart hK.isEdgeCut hχ hQ⟩

variable {g f : ℕ} {M : Cobordism g f} {P : M.InteriorPiece}

/-- Y-graphs cut out of a clasper in an open part of a piece, seen in the piece. -/
theorem IsCutAtlas.ofOpenSpace {k : Bool → Circle → Space} {O : Opens P.space.carrier} [Nonempty O]
    {nl nd nn ne : ℕ} {ends₀ : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
    {χ₀ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → P.space.carrier}
    (hO : ∀ c, ∀ p ∈ chartDomain c, χ₀ c p ∈ O)
    {S : Fin nn → GraphClasper (openSpace O).orientation (∅ : Set (openSpace O).carrier)}
    {ends : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes × Fin 3 ≃
      Fin (S v).numEdges × Bool}
    {χ : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes → ℝ × ℂ →
      (openSpace O).carrier}
    {leafAt : ∀ v, Fin 3 → Fin (S v).numLeaves}
    (h : IsCutAtlas (W := openSpace O) k ends₀ (fun c => opensLift O (χ₀ c)) S ends χ leafAt) :
    IsCutAtlas k ends₀ χ₀ (fun v => FurtherTheory.SurgeryBracket.ofOpenSpace (S v)) ends
      (fun v c => (Subtype.val : O → P.space.carrier) ∘ χ v c) leafAt where
  isAtlas v := by
    have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
    exact (h.isAtlas v).map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
      (P.space.orientation.restrictOpens_preserves O)
      (fun x => by rw [ModelWithCorners.interior_eq_univ]; trivial) fun _ => Iff.rfl
  bijective_leafAt := h.bijective_leafAt
  ends_leafAt := h.ends_leafAt
  core_leaf v i l hl z := (congrArg Subtype.val (h.core_leaf v i l hl z)).trans
    (coe_opensLift (hO (.inl l) _ (mem_backBody (Circle.norm_coe z).ge (by
      rw [Circle.norm_coe]; norm_num)).1))
  parallel_leaf v i l hl := by
    obtain ⟨H, h1, h2, h3, h4⟩ := h.parallel_leaf v i l hl
    have hn : ∀ z : Circle, ‖((101 / 100 : ℝ) : ℂ) * z‖ = 101 / 100 := fun z => by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
      norm_num
    refine ⟨fun t z => Subtype.val (H t z), continuous_subtype_val.comp_continuousOn h1,
      fun z => congrArg Subtype.val (h2 z), fun z => (congrArg Subtype.val (h3 z)).trans
        (coe_opensLift (hO (.inl l) _ (mem_backBody (by rw [hn]; norm_num) (hn z).le).1)),
      fun t ht z => ?_⟩
    obtain ⟨q, hq, hq', e⟩ := h4 t ht z
    exact ⟨q, hq, hq', (congrArg Subtype.val e).trans (coe_opensLift (hO (.inl l) q hq))⟩
  core_edge a b hab he := by
    obtain ⟨φ, β, h1, h2, h3, h4⟩ := h.core_edge a b hab he
    have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
    have hv : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : O → P.space.carrier) := contMDiff_subtype_val
    have ho : (Manifold.Orientation.euclidean 3).Preserves P.space.orientation
        ((Subtype.val : O → P.space.carrier) ∘ φ) := fun y =>
      (P.space.orientation.restrictOpens_preserves O _).comp (h3 y)
        (hv.mdifferentiableAt (by simp)) (h1.contMDiff.mdifferentiableAt (by simp))
    exact ⟨_, β, fun y => (h1 y).comp _ _ (Manifold.isLocalDiffeomorph_subtype_val O _),
      Subtype.val_injective.comp h2, ho,
      fun z => ⟨congrArg Subtype.val (h4 z).1, congrArg Subtype.val (h4 z).2⟩⟩
  disc_edge a b hab he := by
    obtain ⟨d, h1, h2, h3⟩ := h.disc_edge a b hab he
    refine ⟨⟨fun w => Subtype.val (d w), continuous_subtype_val.comp d.continuous⟩,
      fun z => congrArg Subtype.val (h1 z), fun w => ?_, fun s hsa hsb w z e =>
        h3 s hsa hsb w z (Subtype.ext e)⟩
    obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 (h2 w)
    exact mem_iUnion.2 ⟨c, q, hq, ((coe_opensLift (hO c q hq)).symm.trans (congrArg Subtype.val e))⟩

/-- **Fission in a piece of a cobordism** cuts a clasper over star charts without twists. -/
theorem exists_isFissionBeside_isCutAtlas
    {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)} (hc : IsConnected G.carrier)
    (ha : G.IsAllowable)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → P.space.carrier}
    (hχ : IsAtlas P.space.orientation ∅ G.leaf G.diskLeaf G.node G.edge ends (fun _ => false) χ)
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    {K : Bool → Space → Space} {τ σ : Bool → Circle × ℂ → Space} {φ : Space → Space}
    {B : Set Space} (hK : Cutting.IsEdgeSplit K τ σ φ B) :
    ∃ S V θ ends' χ' leafAt, IsFissionBeside P (⋃ c, χ c '' chartDomain c) κ S V θ ∧
      IsCutAtlas (cutLoop K) ends χ S ends' χ' leafAt := by
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hs : G.IsSurgeryTube (⋃ c, χ c '' chartDomain c) κ := ⟨ends, _, χ, hχ, rfl, hκ⟩
  let O : Opens P.space.carrier := ⟨⋃ c, χ c '' chartDomain c, hs.isOpen⟩
  have hO : ∀ c, ∀ p ∈ chartDomain c, χ c p ∈ O := fun c p hp => mem_iUnion.2 ⟨c, p, hp, rfl⟩
  have hne : Nonempty O := hc.nonempty.elim fun w hw => ⟨⟨w, hs.carrier_subset_tube hw⟩⟩
  have : IsManifold (𝓡 3) 1 (openSpace O).carrier := IsManifold.of_le (n := ∞) (by simp)
  let G₀ : GraphClasper (openSpace O).orientation (∅ : Set (openSpace O).carrier) :=
    G.restrictOpens O (hs.exists_isAtlas_of_subset subset_rfl)
  have hs₀ : G₀.IsSurgeryTube (Subtype.val ⁻¹' ⋃ c, χ c '' chartDomain c)
      fun x => opensLift O (κ x) := hs.restrictOpens (U := O) subset_rfl
  obtain ⟨hc₀, ha₀⟩ := isConnected_restrictOpens hc ha (O := O) hs
  obtain ⟨S, V, θ, ends', χ', leafAt, h, h'⟩ := exists_isFission_isCutAtlas (G := G₀) hc₀ ha₀
    (hχ.restrictOpens O hO) (κ := fun x => opensLift O (κ x))
    (fun x t w hw => congrArg (Function.invFun (Subtype.val : O → P.space.carrier)) (hκ x t w hw))
    hK
  exact ⟨_, _, _, _, _, _, h.beside hs.isFramedTubes
    (fun x q hq => hs.apply_mem x q.1 (mem_closedBall_zero_iff.1 hq.2)) hs₀.isFramedTubes,
    h'.ofOpenSpace hO⟩

end FurtherTheorems.LMOFunctor

end
