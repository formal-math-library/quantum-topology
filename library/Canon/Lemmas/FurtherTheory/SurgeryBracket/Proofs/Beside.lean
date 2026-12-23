/-
The split of a clasper into Y-graphs beside further surgeries.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Transfer.Transport
import Canon.Lemmas.FiniteTypeFoundations.Topology.DisjointSurgeries
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Proofs.LocalFission
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Replace

/-!
# Fission beside other solid tori

After a surgery along solid tori that miss an open part of an interior piece, this part is an
interior piece of the result.  So a connected clasper splits into Y-graphs near it while other
surgeries are made away from it.

## Main definitions and results

* `FurtherTheory.SurgeryBracket.isSurgeryAlong_sum`: one surgery after another is surgery along
  both families of solid tori.
* `FurtherTheory.SurgeryBracket.IsFissionBeside`: Y-graphs which split solid tori, whatever surgery
  is made away from them.
* `FurtherTheory.SurgeryBracket.IsFission.beside`, `exists_fission_beside`
-/

open Set Metric TopologicalSpace Clasper FiniteTypeFoundations
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SurgeryBracket

variable {g f : ℕ} {M : Cobordism g f} {P : M.InteriorPiece}

/-- A result of surgery may be replaced by an equivalent cobordism. -/
theorem isSurgeryAlong_of_equivalent {ι : Type} {κ : ι → ℝ × ℂ → P.space.carrier}
    {N N' : Cobordism g f} (h : M.IsSurgeryAlong P κ N) (e : N.Equivalent N') :
    M.IsSurgeryAlong P κ N' := by
  obtain ⟨F, hF, -⟩ := e
  have h' := IsSurgeryRelBoundary.transport h (Homeomorph.refl _) F (n := M.param)
    (n' := N'.param) fun z => ⟨z, rfl, (hF z).symm⟩
  exact h'

/-- The open part `O` of a piece, seen in the result of a surgery which misses it. -/
def openPiece {ι : Type} {μ : ι → ℝ × ℂ → P.space.carrier}
    (hμ : IsFramedTubes P.space.orientation μ) {R : Cobordism g f} {φ : M.carrier → R.carrier}
    {ν : ι → ℝ × ℂ → R.carrier} (h : IsTopologicalRegluing (fun i => P.map ∘ μ i) φ ν)
    (hm : ∀ p, φ (M.param p) = R.param p) (O : Opens P.space.carrier)
    (hO : (O : Set P.space.carrier) ⊆ Cobordism.coresFree hμ) : R.InteriorPiece :=
  P.push (Cobordism.isOpen_compl_tubeCores hμ).1 h.1 (Cobordism.preservesOn_regluing hμ h hm) O
    fun w hw => Cobordism.map_mem_compl_tubeCores hμ w (hO hw)

/-- Surgery along `μ`, then along solid tori in an open part which `μ` misses, is surgery along
both. -/
theorem isSurgeryAlong_sum {ι : Type} {μ : ι → ℝ × ℂ → P.space.carrier}
    (hμ : IsFramedTubes P.space.orientation μ) {R : Cobordism g f} {φ : M.carrier → R.carrier}
    {ν : ι → ℝ × ℂ → R.carrier} (h : IsTopologicalRegluing (fun i => P.map ∘ μ i) φ ν)
    (hm : ∀ p, φ (M.param p) = R.param p) {O : Opens P.space.carrier}
    (hO : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, μ x q ∉ O) [Nonempty O] {ι₂ : Type}
    {κ : ι₂ → ℝ × ℂ → P.space.carrier} (hκ : IsFramedTubes P.space.orientation κ)
    {κO : ι₂ → ℝ × ℂ → O}
    (hκO : ∀ y, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, (κO y q : P.space.carrier) = κ y q)
    {R' : Cobordism g f}
    (hR' : R.IsSurgeryAlong (openPiece hμ h hm O (Cobordism.subset_coresFree hμ hO)) κO R') :
    M.IsSurgeryAlong P (Sum.elim μ κ) R' := by
  have hsub := Cobordism.subset_coresFree hμ hO
  have : Nonempty (Cobordism.coresFree hμ) := ‹Nonempty O›.elim fun w => ⟨⟨w, hsub w.2⟩⟩
  refine Cobordism.IsSurgeryAlong.sum_reglue hμ h hm hκ
    (fun x y q hq q' hq' e => hO x q hq ?_) ?_
  · rw [e, ← hκO y q' hq']
    exact (κO y q').2
  · refine IsSurgeryRelBoundary.congr hR' fun y q hq => ?_
    show φ (P.map (opensLift (Cobordism.coresFree hμ) (κ y) q : P.space.carrier)) =
      φ (P.map (κO y q))
    rw [coe_opensLift (U := Cobordism.coresFree hμ), hκO y q hq]
    rw [← hκO y q hq]
    exact hsub (κO y q).2

/-- The Y-graphs `S`, with the disjoint solid tori `θ` in the set `U`, **split** the solid tori `κ`
there, whatever surgery is made outside of `U`: the surgery along all of them gives what the surgery
along `κ` gives, and the surgery along fewer changes nothing. -/
structure IsFissionBeside (P : M.InteriorPiece) (U : Set P.space.carrier) {ι : Type}
    (κ : ι → ℝ × ℂ → P.space.carrier) {n : ℕ}
    (S : Fin n → GraphClasper P.space.orientation (∅ : Set P.space.carrier))
    (V : Fin n → Set P.space.carrier)
    (θ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → P.space.carrier) : Prop where
  isYGraph : ∀ i, (S i).IsYGraph
  isSurgeryTube : ∀ i, (S i).IsSurgeryTube (V i) (θ i)
  subset : ∀ i, V i ⊆ U
  disjoint : Pairwise fun i j => Disjoint (V i) (V j)
  all : ∀ {ι' : Type} {μ : ι' → ℝ × ℂ → P.space.carrier}, IsFramedTubes P.space.orientation μ →
    (∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, μ x q ∉ U) → ∀ N,
    M.IsSurgeryAlong P (Sum.elim μ κ) N → M.IsSurgeryAlong P (Sum.elim μ
      fun x : (Σ i : (Finset.univ : Finset (Fin n)), Fin (S i).numEdges × Bool) => θ x.1 x.2) N
  part : ∀ {ι' : Type} {μ : ι' → ℝ × ℂ → P.space.carrier}, IsFramedTubes P.space.orientation μ →
    (∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, μ x q ∉ U) →
    ∀ T : Finset (Fin n), T ≠ Finset.univ → ∀ N, M.IsSurgeryAlong P μ N →
    M.IsSurgeryAlong P (Sum.elim μ
      fun x : (Σ i : T, Fin (S i).numEdges × Bool) => θ x.1 x.2) N

/-- An open part of a piece as an oriented manifold. -/
def openSpace (O : Opens P.space.carrier) : Manifold.OrientedManifold.{0} (𝓡 3) where
  carrier := O
  orientation :=
    haveI : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
    P.space.orientation.restrictOpens O

/-- A clasper in an open part of a piece, seen in the piece. -/
def ofOpenSpace {O : Opens P.space.carrier}
    (G : GraphClasper (openSpace O).orientation (∅ : Set (openSpace O).carrier)) :
    GraphClasper P.space.orientation (∅ : Set P.space.carrier) :=
  haveI : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  haveI : IsManifold (𝓡 3) 1 (openSpace O).carrier := IsManifold.of_le (n := ∞) (by simp)
  G.map P.space.orientation ∅ (Subtype.val : O → P.space.carrier)
    (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
    (P.space.orientation.restrictOpens_preserves O)
    (fun x => by rw [ModelWithCorners.interior_eq_univ]; trivial) fun _ => Iff.rfl

/-- **Fission in an open part of a piece** takes place beside other solid tori. -/
theorem IsFission.beside {O : Opens P.space.carrier} [Nonempty O] {ι : Type}
    {κ : ι → ℝ × ℂ → P.space.carrier} (hκ : IsFramedTubes P.space.orientation κ)
    (hmem : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, κ x q ∈ O)
    (hκ₀ : IsFramedTubes (openSpace O).orientation fun x => opensLift O (κ x)) {n : ℕ}
    {S : Fin n → GraphClasper (openSpace O).orientation (∅ : Set (openSpace O).carrier)}
    {V : Fin n → Set (openSpace O).carrier}
    {θ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → (openSpace O).carrier}
    (h : IsFission (W := openSpace O) (fun x => opensLift O (κ x)) S V θ) :
    IsFissionBeside P O κ (fun i => ofOpenSpace (S i))
      (fun i => (Subtype.val : O → P.space.carrier) '' V i)
      fun i x => (Subtype.val : O → P.space.carrier) ∘ θ i x := by
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 (openSpace O).carrier := IsManifold.of_le (n := ∞) (by simp)
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : O → P.space.carrier) := contMDiff_subtype_val
  have hor : (P.space.orientation.restrictOpens O).Preserves P.space.orientation Subtype.val :=
    P.space.orientation.restrictOpens_preserves O
  have hint : ∀ x : O, (x : P.space.carrier) ∈ (𝓡 3).interior P.space.carrier := fun x => by
    rw [ModelWithCorners.interior_eq_univ]; trivial
  have hθ' : ∀ i, (ofOpenSpace (S i)).IsSurgeryTube ((Subtype.val : O → P.space.carrier) '' V i)
      fun x => (Subtype.val : O → P.space.carrier) ∘ θ i x := fun i =>
    GraphClasper.IsSurgeryTube.map hsm Subtype.val_injective hor hint (fun _ => Iff.rfl)
      (h.isSurgeryTube i)
  have hV' : Pairwise fun i j => Disjoint ((Subtype.val : O → P.space.carrier) '' V i)
      ((Subtype.val : O → P.space.carrier) '' V j) := fun i j hij =>
    (disjoint_image_iff Subtype.val_injective).2 (h.disjoint hij)
  have hθ : ∀ T : Finset (Fin n), IsFramedTubes P.space.orientation
      fun x : (Σ i : T, Fin (S i).numEdges × Bool) =>
        (Subtype.val : O → P.space.carrier) ∘ θ x.1 x.2 := fun T =>
    isFramedTubes_sigma (G := fun i : T => ofOpenSpace (S i)) (fun i => hθ' i)
      fun i j hij => hV' fun e => hij (Subtype.ext e)
  have hball : ∀ {ι' : Type} {μ : ι' → ℝ × ℂ → P.space.carrier},
      (∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, μ x q ∉ (O : Set P.space.carrier)) →
      ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, μ x q ∉ O := fun hdc x q hq =>
    hdc x q ⟨trivial, ball_subset_closedBall hq.2⟩
  refine ⟨fun i => ?_, hθ', ?_, hV', fun {ι' μ} hμ hdc N hN => ?_,
    fun {ι' μ} hμ hdc T hT N hN => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.isYGraph i
    refine ⟨h1, h2, h3, ?_⟩
    rw [show (ofOpenSpace (S i)).carrier = Subtype.val '' (S i).carrier from
      GraphClasper.carrier_map ..]
    exact h4.image _ continuous_subtype_val.continuousOn
  · rintro i _ ⟨x, -, rfl⟩
    exact x.2
  · have hd := hball hdc
    obtain ⟨R, hR⟩ := M.exists_isSurgeryAlong P hμ
    obtain ⟨-, -, φ, ν, hφ, hm⟩ := hR
    obtain ⟨R', hR'⟩ := R.exists_isSurgeryAlong
      (openPiece hμ hφ hm O (Cobordism.subset_coresFree hμ hd)) hκ₀
    have hsum := isSurgeryAlong_sum hμ hφ hm (O := O) hd hκ (fun y q hq =>
      coe_opensLift (U := O) (hmem y q ⟨trivial, ball_subset_closedBall hq.2⟩)) hR'
    refine isSurgeryAlong_of_equivalent (isSurgeryAlong_sum hμ hφ hm (O := O) hd (hθ Finset.univ)
      (fun _ _ _ => rfl) (h.all _ _ R' hR')) (hsum.equivalent_of_isFramedTubes
        (isFramedTubes_sumElim hμ hκ fun x y q hq q' hq' e => hdc x q hq ?_) hN)
    exact e ▸ hmem y q' hq'
  · obtain ⟨-, -, φ, ν, hφ, hm⟩ := hN
    exact isSurgeryAlong_sum hμ hφ hm (O := O) (hball hdc) (hθ T) (fun _ _ _ => rfl)
      (h.part _ _ T hT)

/-- A connected clasper of a piece is connected and allowable in an open part around it. -/
theorem isConnected_restrictOpens {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (hc : IsConnected G.carrier) (ha : G.IsAllowable) {O : Opens P.space.carrier} [Nonempty O]
    [IsManifold (𝓡 3) 1 P.space.carrier] {κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hκ : G.IsSurgeryTube O κ) :
    IsConnected (G.restrictOpens O (hκ.exists_isAtlas_of_subset subset_rfl)).carrier ∧
      (G.restrictOpens O (hκ.exists_isAtlas_of_subset subset_rfl)).IsAllowable := by
  have h : IsConnected (G.restrictOpens O (hκ.exists_isAtlas_of_subset subset_rfl)).carrier := by
    rw [GraphClasper.carrier_restrictOpens]
    exact hc.preimage_of_isOpenMap Subtype.val_injective O.isOpen.isOpenMap_subtype_val
      fun y hy => ⟨⟨y, hκ.carrier_subset_tube hy⟩, rfl⟩
  exact ⟨h, (GraphClasper.isAllowable_iff_of_connected h).2
    ((GraphClasper.isAllowable_iff_of_connected hc).1 ha)⟩

/-- **Fission beside other solid tori**: a connected clasper splits into Y-graphs near it, and this
does not disturb a surgery along further solid tori away from it. -/
theorem exists_fission_beside {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (hc : IsConnected G.carrier) (ha : G.IsAllowable) {n : ℕ} (hn : G.numNodes = n)
    {U : Set P.space.carrier} {κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hκ : G.IsSurgeryTube U κ) :
    ∃ (S : Fin n → GraphClasper P.space.orientation (∅ : Set P.space.carrier))
      (V : Fin n → Set P.space.carrier)
      (θ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → P.space.carrier),
      IsFissionBeside P U κ S V θ := by
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  let O : Opens P.space.carrier := ⟨U, hκ.isOpen⟩
  have hne : Nonempty O := hc.nonempty.elim fun w hw => ⟨⟨w, hκ.carrier_subset_tube hw⟩⟩
  have : IsManifold (𝓡 3) 1 (openSpace O).carrier := IsManifold.of_le (n := ∞) (by simp)
  let G₀ : GraphClasper (openSpace O).orientation (∅ : Set (openSpace O).carrier) :=
    G.restrictOpens O (hκ.exists_isAtlas_of_subset subset_rfl)
  have hκ₀ : G₀.IsSurgeryTube (Subtype.val ⁻¹' U) fun x => opensLift O (κ x) :=
    hκ.restrictOpens (U := O) subset_rfl
  obtain ⟨hc₀, ha₀⟩ := isConnected_restrictOpens hc ha (O := O) hκ
  obtain ⟨S, V, θ, h⟩ := exists_fission (G := G₀) hc₀ ha₀ hn hκ₀
  exact ⟨_, _, _, h.beside hκ.isFramedTubes
    (fun x q hq => hκ.apply_mem x q.1 (mem_closedBall_zero_iff.1 hq.2)) hκ₀.isFramedTubes⟩

end FurtherTheory.SurgeryBracket

end
