/-
The marked rigid pieces of a space cut along a surface with commutative fundamental groups.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Marked
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceEdges

/-!
# Marked rigid pieces of a cut space

A space is cut along a compact collared set, such as a family of tori in a three-manifold, any two
loops of which at one point commute in the space.  When the parts of the complement are injective
on fundamental groups, the marked rigid pieces of the space are those of the parts.  No minimality
of the cut is needed, and the parts may be any unions of components of the complement.

## Main results

* `UniversalPairing.isCommutativeTree_graph`: the tree of the cut.
* `UniversalPairing.matchesPieces_cut`: the marked pieces of the parts.
-/

open Function Set Topology CategoryTheory
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace UniversalPairing

variable {M : Type} [TopologicalSpace M] (C : Canon.TwoSidedCut M)

/-- Any two loops of the set at one point commute in the space. -/
def HasCommutingLoops : Prop :=
  ∀ (x : C.surface) (g k : FundamentalGroup C.surface x),
    Commute (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, M)) x g)
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, M)) x k)

variable {C}

/-- **The tree of the cut** has commutative stabilisers of edges. -/
theorem isCommutativeTree_graph [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a)) (hC : HasCommutingLoops C) (x₀ : M) :
    IsCommutativeTree (FundamentalGroup M x₀) (C.graph x₀) where
  isTree := C.isTree_graph hloc
  adj_smul := C.preservesAdj
  commute a b hab g k hga hgb hka hkb := by
    obtain ⟨e, he⟩ : ∃ e, (C.minus e = a ∧ C.plus e = b) ∨ (C.minus e = b ∧ C.plus e = a) := by
      rcases (C.graph_adj_iff hloc).1 hab with ⟨e, h⟩ | ⟨e, h⟩
      exacts [⟨e, .inl h⟩, ⟨e, .inr h⟩]
    obtain ⟨x, hx, p, rfl⟩ := e.exists_of
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    have key : ∀ g : FundamentalGroup M x₀, g • a = a → g • b = b →
        g ∈ Canon.CharacterVariety.pi1Image C.surface ⟨x, hx⟩ γ := fun g h1 h2 => by
      rw [← C.mem_pi1Image_of_smul_ends hloc, C.endsLabelling_apply, Prod.smul_mk]
      rcases he with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rw [ha, hb, h1, h2]
    obtain ⟨g, rfl⟩ := key g hga hgb
    obtain ⟨k, rfl⟩ := key k hka hkb
    exact (hC ⟨x, hx⟩ g k).map
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom

/-- A path in a union of disjoint open images that starts in one of them stays there. -/
theorem exists_path_lift {ι : Type*} {N : ι → Type} [∀ i, TopologicalSpace (N i)]
    {f : ∀ i, C(N i, M)} (hf : ∀ i, IsOpenEmbedding (f i))
    (hdisj : ∀ i j x y, f i x = f j y → i = j) {i : ι} {x : N i} {y : M} (η : Path (f i x) y)
    (hη : ∀ t, η t ∈ ⋃ j, range (f j)) :
    ∃ (x' : N i) (hx' : f i x' = y) (η' : Path x x'),
      η = (η'.map (f i).continuous).cast rfl hx'.symm := by
  have hmem : ∀ t, η t ∈ range (f i) := by
    have hpre : IsPreconnected (range η) := isPreconnected_range η.continuous
    have hsub : range η ⊆ range (f i) ∪ ⋃ j : {j // j ≠ i}, range (f j) := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hη t)
      by_cases h : j = i
      · exact .inl (h ▸ hj)
      · exact .inr (mem_iUnion.2 ⟨⟨j, h⟩, hj⟩)
    have := hpre.subset_left_of_subset_union (hf i).isOpen_range
      (isOpen_iUnion fun j => (hf _).isOpen_range) ?_ hsub ⟨f i x, ⟨0, η.source⟩, x, rfl⟩
    · exact fun t => this ⟨t, rfl⟩
    · rw [disjoint_iUnion_right]
      rintro ⟨j, hj⟩
      rw [disjoint_left]
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      exact hj (hdisj _ _ _ _ hb)
  choose l hl using hmem
  have hlc : Continuous l := (hf i).isInducing.continuous_iff.2 (by
    rw [show f i ∘ l = η from funext hl]
    exact η.continuous)
  have h0 : l 0 = x := (hf i).injective ((hl 0).trans η.source)
  exact ⟨l 1, (hl 1).trans η.target, ⟨⟨l, hlc⟩, h0, rfl⟩, Path.ext (funext fun t => (hl t).symm)⟩

variable {ι : Type*} {N : ι → Type} [∀ i, TopologicalSpace (N i)] {f : ∀ i, C(N i, M)}
  (hf : ∀ i, IsOpenEmbedding (f i)) (hdisj : ∀ i j x y, f i x = f j y → i = j)
  (hcov : ⋃ i, range (f i) = C.surfaceᶜ)
include hf hdisj hcov

/-- The stabiliser of a vertex is the image of the fundamental group of the part there. -/
theorem range_map_eq_stabilizer (i : ι) (x : N i) (h : f i x ∈ C.surfaceᶜ) :
    (FundamentalGroup.map (f i) x).range =
      MulAction.stabilizer (FundamentalGroup M (f i x)) (Canon.Piece.of h (.refl (f i x))) := by
  ext g
  rw [MulAction.mem_stabilizer_iff, Canon.Piece.smul_of, eq_comm, Canon.Piece.of_eq_of_iff]
  constructor
  · rintro ⟨c, rfl⟩
    induction c using Path.Homotopic.Quotient.ind with | mk γ =>
    refine ⟨(γ.map (f i).continuous).symm, fun t => hcov ▸ mem_iUnion.2 ⟨i, mem_range_self _⟩, ?_⟩
    rw [Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans]
    rfl
  · rintro ⟨η, hη, h'⟩
    rw [Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] at h'
    obtain ⟨x', hx', η', rfl⟩ := exists_path_lift hf hdisj η fun t => hcov ▸ hη t
    obtain rfl := (hf i).injective hx'
    refine ⟨FundamentalGroup.fromPath (qmk η'.symm), ?_⟩
    have h2 : g⁻¹ = FundamentalGroup.fromPath (qmk (η'.map (f i).continuous)) := h'
    rw [← inv_inv g, h2]
    rfl

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))
  (hC : HasCommutingLoops C) {Q : Type*} [Group Q]
include hloc hC

/-- A path class that carries one unsplit image to another is that of a path in the parts. -/
theorem exists_path_of_carries {i j : ι} {x : N i} {y : N j}
    {θ : Q →* FundamentalGroup (N i) x} {θ' : Q →* FundamentalGroup (N j) y}
    (hθ : IsUnsplit ((FundamentalGroup.map (f i) x).comp θ).range)
    {p : FundamentalGroupoid.mk (f i x) ⟶ .mk (f j y)}
    (hp : Carries p ((FundamentalGroup.map (f i) x).comp θ)
      ((FundamentalGroup.map (f j) y).comp θ')) :
    ∃ η : Path (f i x) (f j y), (∀ t, η t ∈ ⋃ i, range (f i)) ∧ p = qmk η := by
  have hx : f i x ∈ C.surfaceᶜ := hcov ▸ mem_iUnion.2 ⟨i, mem_range_self x⟩
  have hy : f j y ∈ C.surfaceᶜ := hcov ▸ mem_iUnion.2 ⟨j, mem_range_self y⟩
  have h := (hθ.existsUnique_le_stabilizer (isCommutativeTree_graph hloc hC (f i x))).unique
    (y₁ := Canon.Piece.of hx (.refl (f i x))) (y₂ := Canon.Piece.of hy p) ?_ ?_
  · obtain ⟨η, hη, h⟩ := Canon.Piece.of_eq_of_iff.1 h
    exact ⟨η, fun t => hcov ▸ hη t, h.trans (Path.Homotopic.Quotient.refl_trans _)⟩
  · rw [← range_map_eq_stabilizer hf hdisj hcov]
    rintro _ ⟨q, rfl⟩
    exact ⟨θ q, rfl⟩
  · rintro _ ⟨q, rfl⟩
    rw [MulAction.mem_stabilizer_iff, Canon.Piece.smul_of, ← map_inv]
    have e : (((FundamentalGroup.map (f i) x).comp θ) q⁻¹).toPath.trans p =
      p.trans (((FundamentalGroup.map (f j) y).comp θ') q⁻¹).toPath := hp q⁻¹
    rw [e]
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (θ' q⁻¹).toPath
    have e' : (((FundamentalGroup.map (f j) y).comp θ') q⁻¹).toPath =
        qmk (γ.map (f j).continuous) := by
      rw [Path.Homotopic.Quotient.mk_map, hγ]
      rfl
    rw [e']
    exact Canon.Piece.of_trans _ _ _ _ fun t => hcov ▸ mem_iUnion.2 ⟨j, mem_range_self _⟩

variable (hinj : ∀ i x, Injective (FundamentalGroup.map (f i) x))
include hinj

/-- The markings in a part are markings in the space. -/
theorem isRigidMarking_map_iff {i : ι} {x : N i} {θ : Q →* FundamentalGroup (N i) x} :
    IsRigidMarking ((FundamentalGroup.map (f i) x).comp θ) ↔ IsRigidMarking θ :=
  isRigidMarking_comp_iff (isCommutativeTree_graph hloc hC (f i x)) (hinj i x)
    (range_map_eq_stabilizer hf hdisj hcov i x (hcov ▸ mem_iUnion.2 ⟨i, mem_range_self x⟩))

/-- **The marked rigid pieces of a space cut along a surface with commutative fundamental groups
are those of the parts.** -/
theorem matchesPieces_cut : MatchesPieces Q f where
  marking i x θ := (isRigidMarking_map_iff hf hdisj hcov hloc hC hinj).2
  index_eq i j x y θ θ' hθ _ p hp := by
    obtain ⟨η, hη, -⟩ := exists_path_of_carries hf hdisj hcov hloc hC
      ((isRigidMarking_map_iff hf hdisj hcov hloc hC hinj).2 hθ).2.1 hp
    obtain ⟨x', hx', -⟩ := exists_path_lift hf hdisj η hη
    exact hdisj _ _ _ _ hx'
  related i x y θ θ' hθ _ p hp := by
    obtain ⟨η, hη, rfl⟩ := exists_path_of_carries hf hdisj hcov hloc hC
      ((isRigidMarking_map_iff hf hdisj hcov hloc hC hinj).2 hθ).2.1 hp
    obtain ⟨x', hx', η', rfl⟩ := exists_path_lift hf hdisj η hη
    obtain rfl := (hf i).injective hx'
    exact ⟨FundamentalGroupoid.fromPath (qmk η'), Carries.of_map (hinj i x) hp⟩
  exists_related y θ hθ := by
    obtain ⟨v, hv, -⟩ := IsUnsplit.existsUnique_le_stabilizer hθ.2.1
      (isCommutativeTree_graph hloc hC y)
    obtain ⟨z, hz, p, rfl⟩ := v.exists_of
    obtain ⟨i, x, rfl⟩ := mem_iUnion.1 (hcov.symm ▸ hz)
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    let E := FundamentalGroup.fundamentalGroupMulEquivOfPath γ
    have hE : ∀ g : FundamentalGroup M y, g.toArrow ≫ FundamentalGroupoid.fromPath (qmk γ) =
        FundamentalGroupoid.fromPath (qmk γ) ≫ (E g).toArrow := fun g => by
      have : (E g).toArrow = inv (FundamentalGroupoid.fromPath (qmk γ)) ≫ g.toArrow ≫
          FundamentalGroupoid.fromPath (qmk γ) := by
        rw [← Groupoid.inv_eq_inv]
        rfl
      rw [this, IsIso.hom_inv_id_assoc]
    have hmem : ∀ q, E (θ q) ∈ (FundamentalGroup.map (f i) x).range := fun q => by
      have h := hv ⟨q, rfl⟩
      rw [MulAction.mem_stabilizer_iff, Canon.Piece.smul_of, Canon.Piece.of_eq_of_iff] at h
      obtain ⟨η, hη, h⟩ := h
      obtain ⟨x', hx', η', rfl⟩ := exists_path_lift hf hdisj η fun t => hcov ▸ hη t
      obtain rfl := (hf i).injective hx'
      have h1 : FundamentalGroupoid.fromPath (qmk γ) =
          ((θ q)⁻¹.toArrow ≫ FundamentalGroupoid.fromPath (qmk γ)) ≫
            (FundamentalGroup.map (f i) x' (FundamentalGroup.fromPath (qmk η'))).toArrow := h
      rw [hE, Category.assoc, map_inv] at h1
      have h2 := (cancel_epi _).1 ((Category.comp_id _).trans h1)
      exact ⟨FundamentalGroup.fromPath (qmk η'), (mul_inv_eq_one.1 h2.symm)⟩
    let θ' : Q →* FundamentalGroup (N i) x :=
      (MonoidHom.ofInjective (hinj i x)).symm.toMonoidHom.comp
        ((E.toMonoidHom.comp θ).codRestrict _ hmem)
    have hθ' : (FundamentalGroup.map (f i) x).comp θ' = E.toMonoidHom.comp θ :=
      MonoidHom.ext fun q => MonoidHom.apply_ofInjective_symm (hinj i x) _
    refine ⟨i, x, θ', (isRigidMarking_map_iff hf hdisj hcov hloc hC hinj).1 ?_,
      inv (FundamentalGroupoid.fromPath (qmk γ)), fun q => ?_⟩
    · rw [hθ']
      exact (isRigidMarking_equiv_comp_iff E).2 hθ
    · rw [hθ', IsIso.comp_inv_eq, Category.assoc, hE, IsIso.inv_hom_id_assoc]
      rfl

end UniversalPairing
