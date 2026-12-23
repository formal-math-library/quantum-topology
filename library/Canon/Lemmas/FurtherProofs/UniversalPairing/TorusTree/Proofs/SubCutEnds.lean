/-
The ends of a cut along a part of a surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Frontier
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.SubCut
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Surface

/-!
# The ends of a cut along a part of a surface

A space is cut along a part of a surface, which is given by an invariant subgraph of the tree of the
whole surface.  Some components of the cut space form a part of it.  The ends of the collar in this
part give subgroups of its fundamental group.  They are the stabilisers of the edges that lead out
of the part of the tree.

## Main definitions

* `UniversalPairing.collarEnds`: the ends of the collar.
* `UniversalPairing.interMap`: the inclusion of what a part contains of them.

## Main results

* `UniversalPairing.range_peripheral_collarEnds`: the group of an end.
* `UniversalPairing.mem_arcSubgroups_collarEnds_iff`: the groups of all ends.
-/

noncomputable section

open Set Function Topology MulAction
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)
open Canon (Piece TwoSidedCut)
open NormalSurfaces.TorusUniqueness (cutSet)
open LowDimensionalTopology.Chambers

namespace UniversalPairing

variable {M : Type*} [TopologicalSpace M] {C : TwoSidedCut M} {x₀ : M}

/-- The stabiliser of the lifted component of the surface at a point of the collar consists of the
loops in the parallel surface through this point. -/
theorem smul_edgeAt_eq_iff {s : C.surface} {t : ℝ} (p : Quotient x₀ (C.collar (s, t)))
    (x : FundamentalGroup M x₀) : x • C.edgeAt p = C.edgeAt p ↔ ∃ η : Path s s,
      p = (x⁻¹.toPath.trans p).trans
        (qmk ((η.prod (Path.refl t)).map C.isOpenEmbedding.continuous)) := by
  constructor
  · intro h
    rw [C.smul_edgeAt] at h
    obtain ⟨η, hη, h⟩ := Piece.of_eq_of_iff.1 h
    let η' : Path s s := ⟨⟨fun u => ⟨η u, hη u⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
      Subtype.ext η.target⟩
    refine ⟨η', ?_⟩
    have h1 := C.out_trans_collar (η'.prod (Path.refl t))
    rw [show ((η'.prod (Path.refl t)).map continuous_fst).map continuous_subtype_val = η from
      Path.ext rfl] at h1
    have h2 := congrArg (fun r => r.trans (C.out s t)) h
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl] at h2
    rw [← h1, ← Path.Homotopic.Quotient.trans_assoc (C.out s t).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc] at h2
    exact h2
  · rintro ⟨η, hη⟩
    rw [C.smul_edgeAt]
    exact ((congrArg C.edgeAt hη).trans (C.edgeAt_trans _ _)).symm

/-- The inclusion of the points of a set `E` that lie in `O`. -/
def interMap (E O : Set M) : C(↥(E ∩ O), O) :=
  ⟨inclusion inter_subset_right, continuous_inclusion _⟩

/-- The ends of the collar of a cut. -/
abbrev collarEnds (D : TwoSidedCut M) : Set M := D.collar '' {p | p.2 = 1 ∨ p.2 = -1}

section Part

variable {N O : Set M} {hN : N ⊆ C.surface} {hN' : IsClopen (Subtype.val ⁻¹' N : Set C.surface)}
  (hO : ∀ {x y : M} (η : Path x y), x ∈ O → (∀ t, η t ∈ cutSet (subCut C hN hN').collar) →
    ∀ t, η t ∈ O)
include hO

/-- The group of an end in a part of the cut space is the stabiliser of a lifted component of the
surface. -/
theorem range_peripheral_collarEnds {y : M} (hy : y ∈ N) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hz : C.collar (⟨y, hN hy⟩, ε) ∈ O) (δ : Path x₀ (C.collar (⟨y, hN hy⟩, ε))) :
    (peripheral (inclusionMap (collarEnds (subCut C hN hN') ∩ O))
      (s := ⟨_, ⟨(⟨y, hy⟩, ε), hε, rfl⟩, hz⟩) δ).range =
        stabilizer (FundamentalGroup M x₀) (C.edgeAt (qmk δ)) := by
  ext x
  have hkey (η : Path (C.collar (⟨y, hN hy⟩, ε)) (C.collar (⟨y, hN hy⟩, ε))) :
      x = FundamentalGroup.fromPath (qmk (δ.trans (η.trans δ.symm))) ↔
        qmk δ = (x⁻¹.toPath.trans (qmk δ)).trans (qmk η) :=
    eq_comp_inv_iff (C := FundamentalGroupoid M) (a := .mk x₀) (qmk δ) (qmk η) (qmk δ) x.toPath
  refine (Set.ext_iff.1 (pieceArcs_self (P := collarEnds (subCut C hN hN') ∩ O)
    (x := ⟨_, ⟨(⟨y, hy⟩, ε), hε, rfl⟩, hz⟩) δ) x).symm.trans (Iff.trans ?_ mem_stabilizer_iff.symm)
  constructor
  · rintro ⟨η, hη, hx⟩
    change Path (C.collar (⟨y, hN hy⟩, ε)) (C.collar (⟨y, hN hy⟩, ε)) at η
    have hr (t : I) : η t ∈ range C.collar := by
      obtain ⟨⟨p, -, hp⟩, -⟩ := hη t
      exact ⟨_, hp⟩
    have hco {p : C.surface × ℝ} (h : C.collar p ∈ range C.collar) : C.coord ⟨C.collar p, h⟩ = p :=
      C.isOpenEmbedding.injective (C.collar_coord _)
    let Γ : Path ((⟨y, hN hy⟩, ε) : C.surface × ℝ) (⟨y, hN hy⟩, ε) :=
      { toFun t := C.coord ⟨η t, hr t⟩
        continuous_toFun := C.continuous_coord.comp (by fun_prop)
        source' := by simp [hco]
        target' := by simp [hco] }
    have h1 := (hkey η).1 hx
    rw [← show Γ.map C.isOpenEmbedding.continuous = η from
      Path.ext (funext fun t => C.collar_coord ⟨η t, hr t⟩)] at h1
    rw [C.smul_edgeAt]
    exact ((congrArg C.edgeAt h1).trans (C.edgeAt_trans _ _)).symm
  · intro h
    obtain ⟨η, hη⟩ := (smul_edgeAt_eq_iff _ _).1 h
    have hηN (t : I) : (η t : M) ∈ N := by
      have h1 : η ⁻¹' (Subtype.val ⁻¹' N) = univ :=
        (hN'.preimage η.continuous).eq_univ ⟨0, by simpa using hy⟩
      exact h1.ge (mem_univ t)
    have hcut (t : I) : C.collar (η t, ε) ∈ cutSet (subCut C hN hN').collar := by
      rintro ⟨p, hp, hpt⟩
      have h2 : p.2 = ε := congrArg Prod.snd (C.isOpenEmbedding.injective hpt)
      rw [mem_ofPred_eq, h2] at hp
      rcases hε with rfl | rfl <;> norm_num at hp
    exact ⟨_, fun t => ⟨⟨(⟨η t, hηN t⟩, ε), hε, rfl⟩, hO _ hz hcut t⟩, (hkey _).2 hη⟩

end Part

section Tree

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
include hloc

/-- The stabiliser of an edge is that of the lifted component of the surface. -/
theorem stabilizer_minus_inf_plus (e : Piece x₀ C.surface) :
    stabilizer (FundamentalGroup M x₀) (C.minus e) ⊓ stabilizer _ (C.plus e) = stabilizer _ e := by
  ext g
  simp only [Subgroup.mem_inf, mem_stabilizer_iff, ← C.minus_smul, ← C.plus_smul]
  exact ⟨fun h => C.ends_injective hloc h.1 h.2, fun h => ⟨congrArg C.minus h, congrArg C.plus h⟩⟩

variable {F : SimpleGraph (Piece x₀ C.surfaceᶜ)} (hFC : F ≤ C.graph x₀)
  (hF : ∀ (g : FundamentalGroup M x₀) {a b}, F.Adj a b → F.Adj (g • a) (g • b))
include hFC hF

/-- **The groups of the ends** in a part of the cut space are the groups of the edges that lead out
of the part of the tree. -/
theorem mem_arcSubgroups_collarEnds_iff {O : Set M}
    (hOK : O ⊆ cutSet (subCut C cutPart_subset (isClopen_cutPart hF)).collar)
    (hO : ∀ {x y : M} (η : Path x y), x ∈ O →
      (∀ t, η t ∈ cutSet (subCut C cutPart_subset (isClopen_cutPart hF)).collar) → ∀ t, η t ∈ O)
    {x : M} (hx : x ∈ O) (hxC : x ∈ C.surfaceᶜ) (g : Path x₀ x)
    (hinj : Injective (FundamentalGroup.map (inclusionMap O) ⟨x, hx⟩))
    (D : Subgroup (FundamentalGroup O ⟨x, hx⟩)) :
    D ∈ arcSubgroups (interMap (collarEnds (subCut C cutPart_subset (isClopen_cutPart hF))) O)
      ⟨x, hx⟩ ↔ ∃ b c, F.Reachable (Piece.of hxC (qmk g)) b ∧ (C.graph x₀).Adj b c ∧ ¬ F.Adj b c ∧
        D.map (peripheral (inclusionMap O) (s := ⟨x, hx⟩) g) =
          stabilizer (FundamentalGroup M x₀) b ⊓ stabilizer _ c := by
  have hmap {y : M} (hy : y ∈ cutPart C F) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
      (hz : C.collar (⟨y, cutPart_subset hy⟩, ε) ∈ O) (γ : Path (⟨x, hx⟩ : O) ⟨_, hz⟩) :
      (peripheral (interMap (collarEnds (subCut C cutPart_subset (isClopen_cutPart hF))) O)
        (s := ⟨_, ⟨(⟨y, hy⟩, ε), hε, rfl⟩, hz⟩) γ).range.map
          (peripheral (inclusionMap O) (s := ⟨x, hx⟩) g) =
        stabilizer (FundamentalGroup M x₀)
          (C.edgeAt (qmk (g.trans (γ.map continuous_subtype_val)))) := by
    rw [MonoidHom.map_range, ← range_peripheral_collarEnds hO hy hε hz]
    exact congrArg MonoidHom.range (MonoidHom.ext fun c => peripheral_peripheral
      (interMap (collarEnds (subCut C cutPart_subset (isClopen_cutPart hF))) O) (inclusionMap O)
      (x := ⟨x, hx⟩) (s := ⟨_, ⟨(⟨y, hy⟩, ε), hε, rfl⟩, hz⟩) g γ c)
  have hside {s : C.surface} {ε : ℝ} (hε : ε ≠ 0) (p : Quotient x₀ (C.collar (s, ε))) :=
    C.side_edgeAt hε hε (mul_self_pos.2 hε) p
  have hsign {ε : ℝ} (h0 : ε ≠ 0) (hε : ε = 1 ∨ ε = -1) (e : Piece x₀ C.surface) :
      C.side h0 e = C.plus e ∨ C.side h0 e = C.minus e := by
    rcases hε with rfl | rfl
    exacts [.inl rfl, .inr rfl]
  constructor
  · rintro ⟨⟨_, ⟨⟨⟨y, hy⟩, ε⟩, hε, rfl⟩, hz⟩, γ, rfl⟩
    change Path (⟨x, hx⟩ : O) ⟨C.collar (⟨y, cutPart_subset hy⟩, ε), hz⟩ at γ
    let δ : Path x₀ (C.collar (⟨y, cutPart_subset hy⟩, ε)) :=
      g.trans (γ.map continuous_subtype_val)
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have h1 : F.Reachable (Piece.of hxC (qmk g)) (C.side hε0 (C.edgeAt (qmk δ))) := by
      rw [hside, reachable_iff_ofSubset_eq hloc hFC hF]
      exact (Piece.of_trans _ _ (qmk g) (γ.map continuous_subtype_val) fun t =>
        cutSet_subset_compl _ (hOK (γ t).2)).symm
    have h2 := C.adj_ends hloc (C.edgeAt (qmk δ))
    have h3 := (mem_cutPart_iff hF (.refl (cutPart_subset hy)) (cutPart_subset hy)
      ((qmk δ).trans (C.out _ ε).symm)).1 hy
    have h4 := stabilizer_minus_inf_plus hloc (C.edgeAt (qmk δ))
    rw [← hmap hy hε hz γ] at h4
    rcases hsign hε0 hε (C.edgeAt (qmk δ)) with h | h <;> rw [h] at h1
    · exact ⟨_, _, h1, h2.symm, fun h => h3 h.symm, h4.symm.trans (inf_comm _ _)⟩
    · exact ⟨_, _, h1, h2, h3, h4.symm⟩
  · rintro ⟨b, c, hb, hbc, hF', hD⟩
    have hedge {y : M} (hy : y ∈ C.surface) (p : Quotient x₀ y) (ε : ℝ) :
        C.edgeAt (p.trans (C.out ⟨y, hy⟩ ε)) = Piece.of hy p := by
      rw [TwoSidedCut.edgeAt, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
    obtain ⟨y, hy, ε, hε, hε0, p, rfl, hD'⟩ : ∃ (y : M) (hy : y ∈ cutPart C F) (ε : ℝ)
        (_ : ε = 1 ∨ ε = -1) (hε0 : ε ≠ 0) (p : Quotient x₀ (C.collar (⟨y, cutPart_subset hy⟩, ε))),
        C.side hε0 (C.edgeAt p) = b ∧ stabilizer (FundamentalGroup M x₀) b ⊓ stabilizer _ c =
          stabilizer _ (C.edgeAt p) := by
      rcases (C.graph_adj_iff hloc).1 hbc with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;>
        obtain ⟨y, hy, p, rfl⟩ := e.exists_of
      · refine ⟨y, (mem_cutPart_iff hF (.refl hy) hy p).2 hF', -1, .inr rfl, by norm_num,
          p.trans (C.out ⟨y, hy⟩ _), ?_⟩
        rw [hedge, stabilizer_minus_inf_plus hloc]
        exact ⟨rfl, rfl⟩
      · refine ⟨y, (mem_cutPart_iff hF (.refl hy) hy p).2 fun h => hF' h.symm, 1, .inl rfl,
          by norm_num, p.trans (C.out ⟨y, hy⟩ _), ?_⟩
        rw [hedge, inf_comm, stabilizer_minus_inf_plus hloc]
        exact ⟨rfl, rfl⟩
    rw [hD'] at hD
    rw [hside, reachable_iff_ofSubset_eq hloc hFC hF] at hb
    obtain ⟨η, hη, rfl⟩ : ∃ η : Path x (C.collar (⟨y, cutPart_subset hy⟩, ε)),
        (∀ t, η t ∈ (cutPart C F)ᶜ) ∧ p = (qmk g).trans (qmk η) := Piece.of_eq_of_iff.1 hb
    have hcut : C.collar (⟨y, cutPart_subset hy⟩, ε) ∈
        cutSet (subCut C cutPart_subset (isClopen_cutPart hF)).collar := by
      rintro ⟨q, hq, hqe⟩
      have h2 : q.2 = ε := congrArg Prod.snd (C.isOpenEmbedding.injective hqe)
      rw [mem_ofPred_eq, h2] at hq
      rcases hε with rfl | rfl <;> norm_num at hq
    obtain ⟨η', hη', h⟩ := exists_pushed (subCut C cutPart_subset (isClopen_cutPart hF)) η hη
      (hOK hx) hcut
    have hηO := hO η' hx hη'
    have hz : C.collar (⟨y, cutPart_subset hy⟩, ε) ∈ O := η'.target ▸ hηO 1
    let γ : Path (⟨x, hx⟩ : O) ⟨C.collar (⟨y, cutPart_subset hy⟩, ε), hz⟩ :=
      ⟨⟨fun t => ⟨η' t, hηO t⟩, by fun_prop⟩, Subtype.ext η'.source, Subtype.ext η'.target⟩
    have h1 := hmap hy hε hz γ
    rw [show qmk (g.trans (γ.map continuous_subtype_val)) = (qmk g).trans (qmk η) from
      congrArg (qmk g).trans (Path.Homotopic.Quotient.eq.2 h), ← hD] at h1
    have h2 := Subgroup.map_injective (f := peripheral (inclusionMap O) (s := ⟨x, hx⟩) g)
      ((peripheral_injective_iff _ _).2 hinj) h1
    exact ⟨⟨_, ⟨(⟨y, hy⟩, ε), hε, rfl⟩, hz⟩, γ, h2.symm⟩

end Tree

end UniversalPairing
