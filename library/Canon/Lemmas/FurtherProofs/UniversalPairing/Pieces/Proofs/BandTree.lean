/-
The tree of a manifold cut along bands of tori.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.FurtherProofs.UniversalPairing.Peripheral
import Canon.Lemmas.FurtherProofs.UniversalPairing.PieceArcs
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.Cut
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.TopBandFamily
import Canon.Manifold3.TorusDecomposition.Proofs.Slope

/-!
# The tree of a manifold cut along bands

The pieces over a manifold cut along disjoint bands of tori are the vertices of a tree on which the
fundamental group acts, and elements which fix one edge commute.  The stabiliser of a vertex is the
image of the fundamental group of a piece of the cut manifold.

## Main results

* `UniversalPairing.exists_isCommutativeTree`: the tree.
* `UniversalPairing.range_peripheral_eq_stabilizer`: the stabilisers of its vertices.
-/

open Function Set Topology NormalSurfaces.TorusUniqueness LowDimensionalTopology.Chambers
open Canon (Piece TwoSidedCut)
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace UniversalPairing

section Tree

variable {X : Type} [TopologicalSpace X] [T2Space X] (F : TopBandFamily X)

/-- The groups of the middles of the bands are free abelian of rank two. -/
theorem nonempty_mulEquiv_middle (y : F.middle) :
    Nonempty (FundamentalGroup F.middle y ≃* Multiplicative (ℤ × ℤ)) := by
  obtain ⟨φ, c, -, h0, hφ, -⟩ := exists_collar_of_bands F.isOpenEmbedding F.pairwise_disjoint
  obtain ⟨⟨i, z⟩, rfl⟩ := φ.surjective y
  obtain ⟨e⟩ := nonempty_mulEquiv_torus z
  let f : ∀ _ : Fin F.n, C(Circle × Circle, F.middle) := fun i =>
    ⟨fun z => φ ⟨i, z⟩, φ.continuous.comp continuous_sigmaMk⟩
  have hf : ∀ i, IsOpenEmbedding (f i) := fun i => φ.isOpenEmbedding.comp .sigmaMk
  have hdisj : ∀ i j z w, f i z = f j w → i = j := fun i j z w h =>
    congrArg Sigma.fst (φ.injective h)
  refine ⟨(MulEquiv.ofBijective (FundamentalGroup.map (f i) z) ⟨?_, fun g => ?_⟩).symm.trans e⟩
  · let k : C(Circle × Circle, X) := (inclusionMap F.middle).comp (f i)
    have hk : ⇑k = fun z => F.band i (z, 0) := funext fun z => (h0 _).symm.trans (hφ i z 0)
    refine .of_comp (f := FundamentalGroup.map (inclusionMap F.middle) (f i z)) ?_
    have hinj : Injective (FundamentalGroup.map k z) := injective_map_of_isPi1Injective_range
      (IsEmbedding.subtypeVal.comp (hf i).isEmbedding) (by rw [hk]; exact F.isPi1Injective i) z
    exact fun a b hab => hinj (by
      rw [Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply]
      exact hab)
  · obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    obtain ⟨z', hz', γ', h⟩ := exists_path_lift hf hdisj γ fun t => by
      obtain ⟨⟨j, w⟩, hw⟩ := φ.surjective (γ t)
      exact mem_iUnion.2 ⟨j, w, hw⟩
    obtain rfl := (hf i).injective hz'
    exact ⟨FundamentalGroup.fromPath (qmk γ'), congrArg (FundamentalGroup.fromPath ∘ qmk)
      (h.trans (Path.ext rfl)).symm⟩

/-- The middles of the bands are one cut with the same ends, and any two of its loops at one point
commute. -/
theorem exists_twoSidedCut :
    ∃ C : TwoSidedCut X, cutSet C.collar = F.cut ∧
      C.collar '' {p | p.2 = 1 ∨ p.2 = -1} = F.ends ∧ HasCommutingLoops C := by
  obtain ⟨c, hc, h0, hcut, hends, -⟩ := F.exists_collar
  refine ⟨⟨F.middle, c, F.isCompact_middle, hc, h0⟩, hcut, hends, fun x g k => ?_⟩
  obtain ⟨e⟩ := nonempty_mulEquiv_middle F x
  have h : Commute g k := e.injective ((map_mul e g k).trans ((mul_comm _ _).trans
    (map_mul e k g).symm))
  exact h.map _

/-- Different lifts of a cut space lie in different lifts of the complement of the surface. -/
theorem ofSubset_cutSet_injective (C : TwoSidedCut X) (x₀ : X) :
    Injective (Piece.ofSubset (x₀ := x₀) (cutSet_subset_compl C)) := fun u v huv => by
  obtain ⟨x, hx, p, rfl⟩ := u.exists_of
  obtain ⟨y, hy, q, rfl⟩ := v.exists_of
  replace huv : Piece.of (cutSet_subset_compl C hx) p = Piece.of (cutSet_subset_compl C hy) q := huv
  obtain ⟨η, hη, rfl⟩ := Piece.of_eq_of_iff.1 huv
  obtain ⟨η', hη', h⟩ := exists_pushed C η hη hx hy
  exact Piece.of_eq_of_iff.2 ⟨η', hη', congrArg _ (Path.Homotopic.Quotient.eq.2 h.symm)⟩

omit [T2Space X] in
/-- Small loops are contractible in a semilocally simply connected space. -/
theorem exists_nhds_loops_homotopic (hX : SemilocallySimplyConnected X) (x : X) :
    ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a) := by
  obtain ⟨N, hN, h⟩ := hX x
  exact ⟨N, hN, fun a l hl => h l (Path.refl a) (fun t => hl ⟨t, rfl⟩) fun _ =>
    hl ⟨0, l.source⟩⟩

/-- **The tree of a manifold cut along bands.** -/
theorem exists_isCommutativeTree [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) (x₀ : X) :
    ∃ T : SimpleGraph (Piece x₀ F.cut), IsCommutativeTree (FundamentalGroup X x₀) T := by
  obtain ⟨C, hC, -, hcomm⟩ := exists_twoSidedCut F
  rw [← hC]
  let ψ : Piece x₀ (cutSet C.collar) → Piece x₀ C.surfaceᶜ :=
    Piece.ofSubset (cutSet_subset_compl C)
  have hsurj : Surjective ψ := fun v => by
    obtain ⟨x, hx, p, rfl⟩ := v.exists_of
    by_cases h : x ∈ cutSet C.collar
    · exact ⟨Piece.of h p, rfl⟩
    · obtain ⟨⟨s, t⟩, -, rfl⟩ : x ∈ C.collar '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := not_not.1 h
      have ht : t ≠ 0 := fun h0 => hx (C.collar_mem_surface_iff.2 h0)
      have hout : C.collar (s, outHeight t) ∈ cutSet C.collar := by
        rintro ⟨q, hq, e⟩
        rw [C.isOpenEmbedding.injective e] at hq
        exact absurd (abs_lt.2 hq) (not_lt.2 (one_le_abs_outHeight _))
      have hη : ∀ u, C.fibrePath s t (outHeight t) u ∈ C.surfaceᶜ := fun u hu => by
        rw [C.fibrePath_apply, C.collar_mem_surface_iff, AffineMap.lineMap_apply_ring'] at hu
        rcases ht.lt_or_gt with h | h
        · have : outHeight t ≤ t := by
            rw [outHeight, if_neg h.not_gt]
            exact min_le_left _ _
          nlinarith [u.2.1]
        · have : t ≤ outHeight t := by
            rw [outHeight, if_pos h]
            exact le_max_left _ _
          nlinarith [u.2.1]
      exact ⟨Piece.of hout (p.trans (qmk (C.fibrePath s t (outHeight t)))),
        Piece.of_trans hx _ p _ hη⟩
  let e := Equiv.ofBijective ψ ⟨ofSubset_cutSet_injective C x₀, hsurj⟩
  have hT := isCommutativeTree_graph (exists_nhds_loops_homotopic hX) hcomm x₀
  have hsmul : ∀ (g : FundamentalGroup X x₀) v, ψ (g • v) = g • ψ v := Piece.ofSubset_smul _
  refine ⟨(C.graph x₀).comap ψ,
    { isTree := (SimpleGraph.Iso.isTree_iff (SimpleGraph.Iso.comap e (C.graph x₀))).2 hT.isTree
      adj_smul := fun g a b hab => ?_
      commute := fun a b hab g k h1 h2 h3 h4 => hT.commute hab g k ?_ ?_ ?_ ?_ }⟩
  · change (C.graph x₀).Adj (ψ _) (ψ _)
    rw [hsmul, hsmul]
    exact hT.adj_smul g hab
  all_goals
    rw [← hsmul]
    exact congrArg ψ ‹_›

end Tree

/-- **The stabiliser of a piece** over a set is the image of the fundamental group of any part of
the set which no path in the set leaves. -/
theorem range_peripheral_eq_stabilizer {X : Type*} [TopologicalSpace X] {W P : Set X} (hPW : P ⊆ W)
    (hP : ∀ {x y : X} (η : Path x y), x ∈ P → (∀ t, η t ∈ W) → ∀ t, η t ∈ P) {x₀ x : X}
    (hx : x ∈ P) (γ : Path x₀ x) :
    (peripheral (inclusionMap P) (s := ⟨x, hx⟩) γ).range =
      MulAction.stabilizer (FundamentalGroup X x₀) (Piece.of (hPW hx) (qmk γ)) := by
  ext g
  rw [MulAction.mem_stabilizer_iff, Piece.smul_mk_eq_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨FundamentalGroup.map ⟨inclusion hPW, continuous_inclusion hPW⟩ _ c,
      congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm
        (Canon.fundamentalGroup_map_comp_apply (inclusionMap W) _ _ c).symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨η, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    have hη := hP (η.map continuous_subtype_val) hx fun t => (η t).2
    let η' : Path (⟨x, hx⟩ : P) ⟨x, hx⟩ :=
      ⟨⟨fun t => ⟨η t, hη t⟩, by fun_prop⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
    exact ⟨FundamentalGroup.fromPath (qmk η'), rfl⟩

end UniversalPairing
