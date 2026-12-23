/-
The marks next to the tori at the boundary of a part of a union.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.BoundarySides
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.EdgeFields

/-!
# The marks next to the tori at the boundary of a part

A part of a closed three-manifold is cut along tori, and the closed manifold is cut along these tori
and further ones.  The mark next to a torus is beside it: it is next to the torus, or it is the
torus itself, which happens at the boundary of the part only.  So a part of a union sees the marks
next to the tori at its boundary in the sense of `UniversalPairing.IsTorusSide.SeesSeam`, if they
are the only marks beside these tori that are visible in the boundary.

## Main results

* `UniversalPairing.IsSideTree.exists_isBeside`: the mark next to a torus is beside it.
* `UniversalPairing.IsTorusSide.seesSeam`: the marks next to the tori at the boundary.
-/

open Function Set MulAction BordismB FieldTheoryResults.UniversalPairing FundamentalGroup
open Canon (Piece TwoSidedCut)

noncomputable section

namespace UniversalPairing

section Tree

variable {G Γ V U Q W : Type} [Group G] [Group Γ] [MulAction G V] [MulAction Γ U] [MulAction Γ Q]
  {f : G →* Γ} {E : EdgeMarks V W} {L : Set V} {R : SimpleGraph U} {u : V → V → U} {r : V → Q}
  {κ : U → Q} (h : IsSideTree f E L R u r κ) {d : V × V} (hd : E.tree.Adj d.1 d.2)
  (h1 : d.1 ∈ E.inner ∪ E.outer)
include h hd h1

/-- **The mark next to a torus** is beside it. -/
theorem IsSideTree.exists_isBeside : ∃ m : Mark Γ, m.IsBeside ((stabilizer G d).map f) ∧
    m.footprint f = nearFootprint f R u d := by
  have key : ∀ {d : V × V}, E.tree.Adj d.1 d.2 → ∀ {m : Mark Γ}, m.IsAtVertex R (u d.1 d.2) →
      m.IsBeside ((stabilizer G d).map f) := fun hd m hm => by
    cases m with
    | fibre c hc =>
      obtain ⟨x, hx, -, h2⟩ := (h.isSideMap.exists_isEndFootprint hd hm rfl).2
      exact .inl ⟨f x, ⟨x, hx, rfl⟩, h2⟩
    | rigid K hK =>
      exact .inl ((h.isSideMap.stabilizer_inf_eq hd).ge.trans (inf_le_left.trans hm.2.le))
    | torus => exact hm.elim
  by_cases h2 : ∃ t, IsEndFootprint f R u d t
  · obtain ⟨t, ht⟩ := h2
    obtain ⟨-, m, hm, rfl⟩ := id ht
    exact ⟨m, key hd hm, ht.nearFootprint_eq.symm⟩
  have hL : d.1 ∈ L := by
    by_contra hL
    obtain ⟨m, -, hm, -⟩ := h.exists_isEndFootprint hd ⟨h1, hL⟩
    exact h2 ⟨_, hm⟩
  have hs : stabilizer G d.swap = stabilizer G d := by
    rw [stabilizer_prod, stabilizer_prod, inf_comm]
    rfl
  by_cases h3 : ∃ t, IsEndFootprint f R u d.swap t ∧ t.colour = 0
  · obtain ⟨-, m, hm, e⟩ := h3.choose_spec.1
    exact ⟨m, hs ▸ key hd.symm hm, by rw [nearFootprint, dif_neg h2, dif_pos h3, e]⟩
  · have hde : E.IsOpposite d d.swap :=
      ⟨hd, hd.symm, h1, (h.mem_of_adj hd hL).1, hd.ne, .inl rfl⟩
    have h4 : nearFootprint f R u d = torusFootprint d := by
      rw [nearFootprint, dif_neg h2, dif_neg h3]
    have h5 : (nearFootprint f R u d).colour = 2 := congrArg Footprint.colour h4
    have hP := h.isBareTorus hde (by rw [h5]; decide) (by rw [(h.leaf hde h5).2.2]; decide)
    have e : ((stabilizer G d).map f).comap f = stabilizer G d :=
      Subgroup.comap_map_eq_self_of_injective h.injective _
    exact ⟨.torus _ hP, .inr rfl, h4 ▸ Footprint.ext rfl (congrArg SetLike.coe e) e⟩

/-- Only tori of the boundary are next to themselves. -/
theorem IsSideTree.mem_of_colour (h2 : (nearFootprint f R u d).colour = 2) : d.1 ∈ L := by
  by_contra hL
  obtain ⟨m, hm, -, e⟩ := h.exists_isEndFootprint hd ⟨h1, hL⟩
  rw [e] at h2
  cases m with
  | fibre => exact absurd (show (0 : Fin 3) = 2 from h2) (by decide)
  | rigid => exact absurd (show (1 : Fin 3) = 2 from h2) (by decide)
  | torus => exact hm

end Tree

section Part

variable {S : ClosedOrientedManifold 2} [Nonempty S.carrier] {A : Bool → SigmaManifold S}
  {a : ∀ x, (A x).carrier} {x y : Bool} [∀ x, ConnectedSpace (A x).carrier]
  {C : TwoSidedCut (A x).carrier} {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))} (h : IsTorusSide C (g x))
  {hA : MarksAgree A} {hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)}
  {α : EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {β : EuclideanHalfSpace 1 × S.carrier → (A y).carrier} {X : ClosedOrientedManifold 3}
  {i : (A x).carrier → X.carrier} {j : (A y).carrier → X.carrier}
  (h₀ : (A x).IsUnionAlong (A y) α β X i j) {w : sideMarks a x}
  {near torus : (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) ×
    (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) → sideMarks a x}
  {U Q : Type} [MulAction (FundamentalGroup X.carrier (unionLeft h₀ (a x))) U]
  [MulAction (FundamentalGroup X.carrier (unionLeft h₀ (a x))) Q] {R : SimpleGraph U}
  {u : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier) →
    Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier) → U}
  {r : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier) → Q} {κ : U → Q}

/-- **The marks next to the tori at the boundary of a part of a union.** -/
theorem IsTorusSide.seesSeam (hs : IsSideTree (FundamentalGroup.map (unionLeft h₀) (a x))
      (h.edgeMarks (h.innerMark w) near torus) (range Sum.inr) R u r κ)
    (hnear : ∀ d, near d = nearMark (FundamentalGroup.map (unionLeft h₀) (a x)) R u d w)
    (h3 : ∀ {k v}, h.tree.Adj (h.vertex k) v →
      ∃ (l : ConnectedComponents S.carrier) (c : FundamentalGroup (A x).carrier (a x)) (z : _),
        c • h.vertex l = h.vertex k ∧ near (h.vertex k, v) = c • seamMark g hA hinj x l z)
    (h4 : ∀ {k v z}, h.tree.Adj (h.vertex k) v →
      (sideMark hA (isPart_left h₀) (seamMark g hA hinj x k z)).IsBeside
        ((stabilizer (FundamentalGroup (A x).carrier (a x)) (h.vertex k, v)).map
          (FundamentalGroup.map (unionLeft h₀) (a x))) →
            near (h.vertex k, v) = seamMark g hA hinj x k z) :
    h.SeesSeam hA hinj (isPart_left h₀) near := by
  have hM : ∀ m : Mark (FundamentalGroup X.carrier (unionLeft h₀ (a x))),
      (m.footprint (FundamentalGroup.map (unionLeft h₀) (a x))).IsVisible →
        m.footprint (FundamentalGroup.map (unionLeft h₀) (a x)) ∈ sideMarks a x :=
    fun m hm => ⟨hm, X, _, isPart_left h₀, m, rfl⟩
  have hout (k : ConnectedComponents S.carrier) : h.vertex k ∈
      boundaryVertices (FundamentalGroup (A x).carrier (a x)) h.vertex := ⟨k, 1, one_smul _ _⟩
  have hcoe : ∀ {k v}, h.tree.Adj (h.vertex k) v → (near (h.vertex k, v)).1 =
      nearFootprint (FundamentalGroup.map (unionLeft h₀) (a x)) R u (h.vertex k, v) :=
    fun {k v} hv => (congrArg Subtype.val (hnear _)).trans
      (hs.coe_nearMark hM w (d := (h.vertex k, v)) hv (.inr (hout k)))
  refine ⟨fun {k v} hv => ?_, h3, h4, fun {k v} hv hc => ?_⟩
  · obtain ⟨m, hm, e⟩ := hs.exists_isBeside (d := (h.vertex k, v)) hv (.inr (hout k))
    exact eq_sideMark hA (isPart_left h₀) (e.trans (hcoe hv).symm) ▸ hm
  · obtain ⟨b, hb⟩ := hs.mem_of_colour (d := (h.vertex k, v)) hv (.inr (hout k)) (hcoe hv ▸ hc)
    exact ⟨b, hb.symm⟩

end Part

end UniversalPairing
