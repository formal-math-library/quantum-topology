/-
Lemmas only: each component of the new squares of a fine sampling meets an old square.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.NewSquares

/-!
# The new squares reach a rim

The new squares that are joined to one by edges of new squares alone contain with each all squares
at its edges if none of them has an edge with an old square.  No such set is next to a model with
sutures on all components of its edge, so in fine samplings every component of new squares has a
rim (`FloerLinks.Lattice.IsInsertable.newSquares_meet_old`).  This is the last hypothesis of
`FloerLinks.Lattice.Layout.isSampledAt_split_of_connected`.
-/

noncomputable section

open Set Grid.Cubical Relation Canon.Sutured
open Canon (SphereThree)
open FloerLinks.Detection (edgeSign)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {P : Piece SphereThree} {φ : SphereThree → ℂ} {ε κ : ℝ} {N : ℕ} {L : Layout}
  {c₀ : Vertex} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

/-- **Every component of new squares of fine samplings has a rim**: a square of it has an edge
with an old square. -/
theorem IsInsertable.newSquares_meet_old (hchild : ChildrenModelled)
    (hi : IsInsertable P φ ε N κ L c₀ e g) :
    HoldsForFineSamplings N L c₀ g fun M R δ l =>
      let L' := L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)
      ∀ n : L'.squares, (n : Square) ∉ (L.refined M).squares →
        ∃ n₀, (∃ (x : L'.squares) (u v : Vertex), (x : Square) ∈ (L.refined M).squares ∧
            L'.edgeValue n₀ u v ≠ 0 ∧ L'.edgeValue x u v ≠ 0) ∧
          (n₀ : Square) ∉ (L.refined M).squares ∧
          ReflTransGen (fun a b : L'.squares => (b : Square) ∉ (L.refined M).squares ∧ a ≠ b ∧
            ∃ u v, L'.edgeValue a u v ≠ 0 ∧ L'.edgeValue b u v ≠ 0) n₀ n := by
  have hgood : HoldsForFineSamplings N L c₀ g (IsGoodSampling N · L c₀ g · · ·) :=
    ⟨0, fun _ _ => ⟨1, one_pos, fun _ _ => ⟨1, one_pos, fun _ _ => ⟨0, fun _ _ _ _ _ h => h⟩⟩⟩⟩
  refine ((hchild P φ ε N κ L c₀ e g hi).and hgood).mono ?_
  rintro M R δ l ⟨⟨κ', e', hmodel, -⟩, hl⟩ L' n hn
  set slab := slabCubes N M L c₀ g R δ l
  have hM := hl.pos
  have hval : ∀ {s : L'.squares} {u v : Vertex},
      L'.edgeValue s u v ≠ 0 ↔ (s : Square).boundary u v ≠ 0 := fun {s u v} => by
    simp [Layout.edgeValue, edgeSign]
  by_contra hno
  let C : Square → Prop := fun x => ∃ hx : x ∈ L'.squares, x ∉ (L.refined M).squares ∧
    ReflTransGen (fun a b : L'.squares => (b : Square) ∉ (L.refined M).squares ∧ a ≠ b ∧
      ∃ u v, L'.edgeValue a u v ≠ 0 ∧ L'.edgeValue b u v ≠ 0) ⟨x, hx⟩ n
  have hclosed : ∀ x y u v, C x → y ∈ L'.sheets → x.boundary u v ≠ 0 → y.boundary u v ≠ 0 →
      C y := by
    rintro x y u v ⟨hx, hxn, hpath⟩ hy hxb hyb
    by_cases hyn : y ∈ (L.refined M).squares
    · exact absurd ⟨⟨x, hx⟩, ⟨⟨y, hy⟩, u, v, hyn, hval.2 hxb, hval.2 hyb⟩, hxn, hpath⟩ hno
    by_cases hyx : y = x
    · subst hyx
      exact ⟨hx, hxn, hpath⟩
    exact ⟨hy, hyn, hpath.head ⟨hxn, fun he => hyx (congrArg Subtype.val he), u, v, hval.2 hyb,
      hval.2 hxb⟩⟩
  -- the cube of `n` off the slab lies in the region
  obtain ⟨w, hw, hwout⟩ : ∃ w, (n : Square).cubeOn w ∈ slab ∧ (n : Square).cubeOn (!w) ∉ slab := by
    have : decide ((n : Square).cubeOn true ∈ slab) ≠ decide ((n : Square).cubeOn false ∈ slab) :=
      (Layout.mem_split.1 (show (n : Square) ∈ L'.sheets from n.2)).resolve_left hn
    by_cases ht : (n : Square).cubeOn true ∈ slab
    · exact ⟨true, ht, by simpa [ht] using this⟩
    · exact ⟨false, by simpa [ht] using this, ht⟩
  have hreg : SameRegion L.sheets c₀ (coarseCube M ((n : Square).cubeOn !w)) :=
    ((mem_slabCubes hM).1 hw).1.trans
      ((Layout.sameRegion_refined_iff hM).1 (Layout.sameRegion_cubeOn hn w !w))
  obtain ⟨P', hP', hmodel'⟩ := hmodel _ hreg hwout
  exact hmodel'.not_mem_of_edgeClosed (Nat.mul_pos hi.pos hM) (hl.isRegular hi.regular).acute
    hl.side ⟨fun x ⟨_, hx, _⟩ => hx, hclosed⟩ n.2 hwout
    (hP'.hasEdgeSutures Canon.isOrientableManifold_sphere hi.sheet hi.meetsEdge hi.edgeSutures
      (hi.reachingRim.hasNoCoherentLeaf hi.sheet))
    ⟨n.2, hn, .refl⟩

end FloerLinks.Lattice

end
