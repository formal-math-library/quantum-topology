/-
The regions of a split along a parallel sheet.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Remainder
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Transport
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedTopology
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Twin

/-!
# The regions of a split along a parallel sheet

Let the regions that stay open in a split along a parallel sheet model the children of the cut
with one diffeomorphism, and let them fill the cut.  Then one of them models a twin of the piece,
and if the children on the near side of the sheet give products, all others are products.

## Main results

* `FloerLinks.Lattice.exists_remainder_of_split`
-/

noncomputable section

open Set Canon.Sutured Grid.Cubical FloerLinks.Detection.Collar
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {P : Piece SphereThree} {a η δ ε : ℝ}

/-- Children beyond a parallel sheet have one side. -/
theorem side_eq_of_far (h : IsNarrow P δ) (ha : a ^ 2 = 1) (hη : 0 < η) (hηδ : η ≤ δ)
    (hε : 0 < ε) (hεδ : ε < δ) (hε1 : ε ≤ 1) {P' P'' : Piece SphereThree}
    (hc : P.IsChildOfWidth (collarSheet P a η) ε P')
    (hc' : P.IsChildOfWidth (collarSheet P a η) ε P'')
    (hx : ∃ x ∈ P'.side, 0 < Detection.Collar.dist P a η x)
    (hy : ∃ y ∈ P''.side, 0 < Detection.Collar.dist P a η y) : P'.side = P''.side := by
  obtain ⟨E, w, hE, hwiff, -⟩ := h.exists_far ha hη hηδ hε hεδ hε1
  have himage : E '' P.side = {y | 0 ≤ w y} := by
    have hEside : ∀ x, 0 ≤ w (E x) ↔ 0 ≤ P.height x := fun x => by
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, (hE x).1, (hE x).2.1, eq_comm]
    exact subset_antisymm (image_subset_iff.2 fun x hx => (hEside x).2 hx) fun y hy =>
      ⟨E.symm y, (hEside _).1 (by rwa [E.apply_symm_apply]), E.apply_symm_apply y⟩
  have hconn : IsPreconnected {y | 0 ≤ w y} :=
    himage ▸ P.isConnected.isPreconnected.image E E.continuous.continuousOn
  obtain ⟨-, ⟨x₀, -, hs⟩, -⟩ := hc
  obtain ⟨-, ⟨y₀, -, hs'⟩, -⟩ := hc'
  obtain ⟨x, hx, hxu⟩ := hx
  obtain ⟨y, hy, hyu⟩ := hy
  rw [hs] at hx ⊢
  rw [hs'] at hy ⊢
  rw [connectedComponentIn_eq hx, connectedComponentIn_eq hy]
  have hxc : 0 ≤ P.cutHeight (collarSheet P a η) ε x :=
    (connectedComponentIn_subset {z | 0 ≤ P.cutHeight (collarSheet P a η) ε z} x₀ hx :)
  have hyc : 0 ≤ P.cutHeight (collarSheet P a η) ε y :=
    (connectedComponentIn_subset {z | 0 ≤ P.cutHeight (collarSheet P a η) ε z} y₀ hy :)
  exact connectedComponentIn_eq (hconn.subset_connectedComponentIn ((hwiff x).2 ⟨hxc, hxu⟩)
    (fun z hz => ((hwiff z).1 hz).1) ((hwiff y).2 ⟨hyc, hyu⟩))

/-- **One region of a split along a parallel sheet models a twin of the piece and the others are
products.** -/
theorem exists_remainder_of_split (h : IsNarrow P δ) (ha : a ^ 2 = 1) (hη : 0 < η) (hηδ : η ≤ δ)
    (hε : 0 < ε) (hεδ : ε < δ) (hε1 : ε ≤ 1) (hf : P.filled = ∅) {N : ℕ} {L : Layout}
    (hac : ∀ v, IsAcuteAt L.sheets v) {R F : Set Vertex} {κ : ℝ}
    {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}
    (hnear : ∀ P', P.IsChildOfWidth (collarSheet P a η) ε P' →
      (∃ x ∈ P'.side, Detection.Collar.dist P a η x < 0) →
        ∀ c, IsModel N κ L c P' e → IsProductRegion N L c)
    (hchild : ∀ c ∈ R, c ∉ F →
      ∃ P', P.IsChildOfWidth (collarSheet P a η) ε P' ∧ IsModel N κ L c P' e)
    (honto : ∀ x, 0 ≤ P.cutHeight (collarSheet P a η) ε x →
      ∃ c ∈ R, c ∉ F ∧ e x ∈ roundedSide N κ L.sheets c)
    (hslab : ∀ c ∈ R, c ∈ F → IsProductRegion N L c) :
    ∃ c₁ ∈ R, c₁ ∉ F ∧ (∃ P₁ e₁, IsTwin P P₁ ∧ IsModel N κ L c₁ P₁ e₁) ∧
      (∃ P', P.IsChildOfWidth (collarSheet P a η) ε P' ∧
        (∃ x ∈ P'.side, 0 < Detection.Collar.dist P a η x) ∧ IsModel N κ L c₁ P' e) ∧
      ∀ c ∈ R, ¬SameRegion L.sheets c₁ c → IsProductRegion N L c := by
  obtain ⟨E, w, hE, hwiff, -⟩ := h.exists_far ha hη hηδ hε hεδ hε1
  obtain ⟨x₀, hx₀⟩ := P.isConnected.nonempty
  have hw₀ : 0 ≤ w (E x₀) := by
    rcases (show (0 : ℝ) ≤ P.height x₀ from hx₀).eq_or_lt with h0 | h0
    · exact ((hE x₀).2.1.2 h0.symm).ge
    · exact ((hE x₀).1.2 h0).le
  obtain ⟨hcut, hfar⟩ := (hwiff _).1 hw₀
  obtain ⟨c₁, hc₁R, hc₁F, hxc₁⟩ := honto _ hcut
  obtain ⟨P', hP', hm'⟩ := hchild c₁ hc₁R hc₁F
  have hmem : E x₀ ∈ P'.side := by
    rw [← hm'.side] at hxc₁
    exact e.toEquiv.injective.mem_set_image.1 hxc₁
  refine ⟨c₁, hc₁R, hc₁F, ?_, ⟨P', hP', ⟨_, hmem, hfar⟩, hm'⟩, fun c hcR hne => ?_⟩
  · obtain ⟨D, hside, hedge, hsign⟩ :=
      h.exists_carried_child ha hη hηδ hε hεδ hε1 hP' ⟨_, hmem, hfar⟩
    obtain ⟨P₁, hh, hfill, hsigns, hmodel⟩ := exists_piece_of_carried D hside hedge hsign
    exact ⟨P₁, D.trans e, ⟨hh, hfill.trans hf.symm, hsigns⟩, hmodel _ _ _ _ _ hm'⟩
  by_cases hcF : c ∈ F
  · exact hslab c hcR hcF
  obtain ⟨P'', hP'', hm''⟩ := hchild c hcR hcF
  obtain ⟨z, hz, hzside⟩ : ∃ z, z ∈ P''.side ∧ Detection.Collar.dist P a η z ≠ 0 := by
    obtain ⟨z, hz⟩ := P''.isConnected.nonempty
    refine ⟨z, hz, fun h0 => ?_⟩
    obtain ⟨-, ⟨y₀, -, hs⟩, -⟩ := hP''
    have hzc : z ∈ P''.side := hz
    rw [hs] at hzc
    have := connectedComponentIn_subset _ _ hzc
    rw [mem_ofPred_eq, Piece.cutHeight, cutGauge_collarSheet ha, h0] at this
    simp [Detection.Collar.gauge] at this
    linarith
  rcases hzside.lt_or_gt with hlt | hgt
  · exact hnear P'' hP'' ⟨z, hz, hlt⟩ c hm''
  -- two regions beyond the sheet are one
  refine absurd ?_ hne
  have hround : roundedSide N κ L.sheets c = roundedSide N κ L.sheets c₁ := by
    rw [← hm''.side, ← hm'.side,
      side_eq_of_far h ha hη hηδ hε hεδ hε1 hP'' hP' ⟨z, hz, hgt⟩ ⟨_, hmem, hfar⟩]
  obtain ⟨y, hy⟩ : (roundedPart N κ L.sheets c₁).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    rw [roundedSide, h0, image_empty, closure_empty] at hxc₁
    exact hxc₁
  have hy' : y ∈ roundedPart N κ L.sheets c := by
    rw [← toSphereThree_mem_roundedSide_iff hac hm'.pos hm'.le_one, hround]
    exact subset_closure (mem_image_of_mem _ hy)
  exact hy.1.trans hy'.1.symm

end FloerLinks.Lattice

end
