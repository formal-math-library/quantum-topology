/-
A placed sheet is inserted by a good sampling.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.CollarRefine
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineSampled
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitVertices
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.GoodSampling
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Step

/-!
# Inserting a placed sheet

A placed sheet is sampled on a fine lattice by a slab of cubes, and good samplings exist.
When for fine ones the regions off the slab model the children under one diffeomorphism covering
the cut, the slab consists of products, and every square over the region is entered within such
squares, the sheet can be inserted.

## Main definitions

* `FloerLinks.Lattice.IsInsertable`: the hypotheses of an insertion.
* `FloerLinks.Lattice.HoldsForFineSamplings`
* `FloerLinks.Lattice.ChildrenModelled`, `FloerLinks.Lattice.SlabIsProduct`,
  `FloerLinks.Lattice.SplitZoneEntered`

## Main results

* `FloerLinks.Lattice.canBeSplit`: a placed sheet can be inserted.
-/

noncomputable section

open Set Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open FloerLinks.Detection (refinedCurve refinedNext scaled)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- A sheet with a reaching rim of a taut piece, placed over the region that models the piece in a
regular layout. -/
structure IsInsertable (P : Piece SphereThree) (φ : SphereThree → ℂ) (ε : ℝ) (N : ℕ) (κ : ℝ)
    (L : Layout) (c₀ : Vertex) (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (g : Space → ℂ) :
    Prop where
  /-- The mesh is positive. -/
  pos : 0 < N
  /-- The piece is taut. -/
  taut : P.IsTaut
  /-- Every component of its edge has a suture. -/
  edgeSutures : P.HasEdgeSutures
  /-- Nothing is filled. -/
  filled : P.filled = ∅
  /-- The map is a sheet. -/
  sheet : P.IsSheet φ
  /-- The sheet meets the edge. -/
  meetsEdge : P.MeetsEdge φ
  /-- Its rim reaches the sutures. -/
  reachingRim : P.HasReachingRim φ
  /-- The width is admissible. -/
  width : P.IsAdmissibleWidth φ ε
  /-- The layout is regular. -/
  regular : L.IsRegular
  /-- The sheet is placed. -/
  placed : IsPlacedSheet N κ L c₀ P φ e g

/-- For a large radius, then a small width of the slab, small tilts and fine lattices, every good
sampling has a property. -/
def HoldsForFineSamplings (N : ℕ) (L : Layout) (c₀ : Vertex) (g : Space → ℂ)
    (Q : ℕ → ℝ → ℝ → ℝ × (Fin 3 → ℝ) → Prop) : Prop :=
  ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ M₀ : ℕ,
    ∀ M ≥ M₀, ∀ l : ℝ × (Fin 3 → ℝ), |l.1| ≤ ε → (∀ m, |l.2 m| ≤ ε) →
      IsGoodSampling N M L c₀ g R δ l → Q M R δ l

/-- The regions off the slab model children by one diffeomorphism, under which they cover the
cut and, if the sheet never takes the value `-1`, lie on the side of the sheet of their points. -/
def HasChildrenAt (P : Piece SphereThree) (φ : SphereThree → ℂ) (ε : ℝ) (N : ℕ) (L : Layout)
    (c₀ : Vertex) (g : Space → ℂ) (M : ℕ) (R δ : ℝ) (l : ℝ × (Fin 3 → ℝ)) : Prop :=
  ∃ κ' e',
    (∀ c, SameRegion L.sheets c₀ (coarseCube M c) → c ∉ slabCubes N M L c₀ g R δ l →
      ∃ P', P.IsChildOfWidth φ ε P' ∧ IsModel (N * M) κ'
        (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)) c P' e') ∧
      (∀ x, 0 ≤ P.cutHeight φ ε x → ∃ c, SameRegion L.sheets c₀ (coarseCube M c) ∧
        c ∉ slabCubes N M L c₀ g R δ l ∧ e' x ∈ roundedSide (N * M) κ'
          (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).sheets c) ∧
      ((∀ x ∈ P.side, φ x ≠ -1) → ∀ x, 0 < P.cutHeight φ ε x → ∀ y,
        Canon.toSphereThree y = e' x → (0 < (g y).im ↔ 0 < (φ x).im))

/-- In fine samplings the regions off the slab model the children. -/
def ChildrenModelled : Prop :=
  ∀ P φ ε N κ L c₀ e g, IsInsertable P φ ε N κ L c₀ e g →
    HoldsForFineSamplings N L c₀ g (HasChildrenAt P φ ε N L c₀ g)

/-- In fine samplings the slab consists of products relative to the signs. -/
def SlabIsProduct : Prop :=
  ∀ P φ ε N κ L c₀ e g, IsInsertable P φ ε N κ L c₀ e g →
    HoldsForFineSamplings N L c₀ g fun M R δ l => ∀ c ∈ slabCubes N M L c₀ g R δ l,
      IsProductRegion (N * M)
        (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)) c

/-- In fine samplings of a collared region every square with a side over it is entered within
such squares. -/
def SplitZoneEntered : Prop :=
  ∀ P φ ε N κ L c₀ e g, IsInsertable P φ ε N κ L c₀ e g →
    HoldsForFineSamplings N L c₀ g fun M R δ l =>
      let L' := L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)
      ∀ K S next (hS : IsCurve S next) c₁, c₀ ∉ K → L.IsSampledAt K S next →
        L.IsCollaredAt S next c₀ → SameRegion L.sheets c₀ (coarseCube M c₁) →
          ∀ t : L'.squares, (L.refined M).Touches c₁ (t : Square) →
            (L.refined M).IsEnteredWithin L' (refinedCurve M S next) (refinedNext M hS) c₁ t

variable {P : Piece SphereThree} {φ : SphereThree → ℂ} {ε κ : ℝ} {N : ℕ} {L : Layout}
  {c₀ : Vertex} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

/-- Two properties of fine samplings hold together. -/
theorem HoldsForFineSamplings.and {Q Q' : ℕ → ℝ → ℝ → ℝ × (Fin 3 → ℝ) → Prop}
    (h : HoldsForFineSamplings N L c₀ g Q) (h' : HoldsForFineSamplings N L c₀ g Q') :
    HoldsForFineSamplings N L c₀ g fun M R δ l => Q M R δ l ∧ Q' M R δ l := by
  obtain ⟨R₀, h⟩ := h
  obtain ⟨R₁, h'⟩ := h'
  refine ⟨max R₀ R₁, fun R hR => ?_⟩
  obtain ⟨δ₀, hδ₀, h⟩ := h R (le_of_max_le_left hR)
  obtain ⟨δ₁, hδ₁, h'⟩ := h' R (le_of_max_le_right hR)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun δ hδ => ?_⟩
  obtain ⟨ε₀, hε₀, h⟩ := h δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  obtain ⟨ε₁, hε₁, h'⟩ := h' δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun ε hε => ?_⟩
  obtain ⟨M₀, h⟩ := h ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨M₁, h'⟩ := h' ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  exact ⟨max M₀ M₁, fun M hM l h₁ h₂ hl =>
    ⟨h M (le_of_max_le_left hM) l h₁ h₂ hl, h' M (le_of_max_le_right hM) l h₁ h₂ hl⟩⟩

/-- What follows from a property of fine samplings holds for them. -/
theorem HoldsForFineSamplings.mono {Q Q' : ℕ → ℝ → ℝ → ℝ × (Fin 3 → ℝ) → Prop}
    (h : HoldsForFineSamplings N L c₀ g Q) (hQ : ∀ M R δ l, Q M R δ l → Q' M R δ l) :
    HoldsForFineSamplings N L c₀ g Q' := by
  obtain ⟨R₀, h⟩ := h
  refine ⟨R₀, fun R hR => (h R hR).imp fun δ₀ h => ⟨h.1, fun δ hδ =>
    (h.2 δ hδ).imp fun ε₀ h => ⟨h.1, fun ε hε => (h.2 ε hε).imp fun M₀ h M hM l h₁ h₂ hl =>
      hQ M R δ l (h M hM l h₁ h₂ hl)⟩⟩⟩

/-- A property of fine samplings has a sampling of any fineness. -/
theorem HoldsForFineSamplings.exists_sampling
    (hi : IsInsertable P φ ε N κ L c₀ e g) {Q : ℕ → ℝ → ℝ → ℝ × (Fin 3 → ℝ) → Prop}
    (h : HoldsForFineSamplings N L c₀ g Q) (m : ℕ) :
    ∃ M R δ l, m ≤ M ∧ IsGoodSampling N M L c₀ g R δ l ∧ Q M R δ l := by
  obtain ⟨R₀, h⟩ := h
  obtain ⟨R₁, hs⟩ := hi.placed.exists_goodSampling hi.pos
  obtain ⟨δ₀, hδ₀, h⟩ := h (max R₀ R₁) (le_max_left _ _)
  obtain ⟨δ₁, hδ₁, hs⟩ := hs (max R₀ R₁) (le_max_right _ _)
  obtain ⟨δ, hδ, hlt⟩ := exists_between (lt_min hδ₀ hδ₁)
  obtain ⟨ε₀, hε₀, h⟩ := h δ ⟨hδ, hlt.trans_le (min_le_left _ _)⟩
  obtain ⟨M₀, h⟩ := h (ε₀ / 2) ⟨half_pos hε₀, half_lt_self hε₀⟩
  obtain ⟨M₁, hs⟩ := hs δ ⟨hδ, hlt.trans_le (min_le_right _ _)⟩ (ε₀ / 2) (half_pos hε₀)
  obtain ⟨l, h₁, h₂, hl⟩ := hs (max m (max M₀ M₁))
    ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨max m (max M₀ M₁), _, δ, l, le_max_left _ _, hl,
    h _ ((le_max_left _ _).trans (le_max_right _ _)) l h₁ h₂ hl⟩

open Classical in
/-- **A placed sheet can be inserted**, from three properties of fine samplings. -/
theorem canBeSplit (hchild : ChildrenModelled) (hslab : SlabIsProduct)
    (hzone : SplitZoneEntered) : CanBeSplit := by
  intro P φ ε N κ L c₀ e g hN ht hE hf hs hm hr hε hreg hg
  have hi : IsInsertable P φ ε N κ L c₀ e g := ⟨hN, ht, hE, hf, hs, hm, hr, hε, hreg, hg⟩
  obtain ⟨M, R, δ, l, -, hgood, ⟨⟨κ', e', hchild, -⟩, hprod⟩, hz⟩ :=
    (((hchild P φ ε N κ L c₀ e g hi).and (hslab P φ ε N κ L c₀ e g hi)).and
      (hzone P φ ε N κ L c₀ e g hi)).exists_sampling hi 0
  set slab := slabCubes N M L c₀ g R δ l
  set L' := L.split M slab (sheetAbove N M g l)
  have hover : ∀ c ∈ slab, SameRegion L.sheets c₀ (coarseCube M c) := fun c hc =>
    ((mem_slabCubes hgood.pos).1 hc).1
  refine ⟨M, L', ↑slab, fun c hc => hover c hc, hgood.isExtension, hgood.isRegular hreg,
    hgood.isBalanced, fun K S next hK h hcol => ?_, fun c hc => ?_⟩
  · have hc₁ : coarseCube M (scaled M c₀) = c₀ := by
      have := hgood.pos
      simp [coarseCube, scaled, Int.mul_ediv_cancel_left _ (show (M : ℤ) ≠ 0 by omega)]
    have hc₁' : SameRegion L.sheets c₀ (coarseCube M (scaled M c₀)) := by rw [hc₁]; exact .refl
    have hat := h.refine hreg hgood.pos (Layout.mem_refined hgood.pos)
      (fun _ _ _ hsub => Layout.refined_keep hgood.pos hsub)
    have H := Layout.isSampledInsertion_split_of_zone (above := sheetAbove N M g l) hgood.pos hreg
      (fun c hc => (Layout.sameRegion_refined_iff hgood.pos).2 (hc₁.symm ▸ hover c hc))
      (show scaled M c₀ ∉ coarseCube M ⁻¹' K by rw [mem_preimage, hc₁]; exact hK) hat
      hgood.unate hgood.side hgood.line
      (hz K S next h.curve _ hK h hcol hc₁')
    exact ⟨_, _, H.isSampledAt
      (H.reach_keep_of_not_faces (hcol.refined h.curve hgood.pos hc₁')) hat⟩
  · by_cases hcs : c ∈ slab
    · exact .inr ⟨hcs, hprod c hcs⟩
    · obtain ⟨P', hP', hmodel⟩ := hchild c hc hcs
      exact .inl ⟨hcs, P', κ', e', hP', hmodel⟩

end FloerLinks.Lattice

end
