/-
Official data with the triple of cords for the closures of braid words.
-/
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Density
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.FiniteCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisCords
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisKnotTriple
import Canon.Lemmas.FurtherProofs.KnotContact.Point.LocalProducts
import Canon.Lemmas.FurtherProofs.KnotContact.Point.RestWords
import Canon.Lemmas.FurtherProofs.KnotContact.Point.UnknotProducts
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CoherentExists
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Approximations
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.RestNumbers
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.UnknotWord

/-!
# Data with the triple of cords

A braid word that closes to a knot closes to a thin knot round the origin.  There are structures
near the model that are regular for it and for the thin unknot of the trivial word.  Their official
data have finite counts.  The products of the trivial word are known up to signs, and those of the
given one agree with them, so that they give the triple of cords.

## Main results

* `KnotContact.Thin.nonempty_linkCaps`: capping and cocapping operators exist.
* `KnotContact.Thin.exists_hasCordTriple`: the data.
-/

open Filter Set Topology Braid Multiplicative NgDGA

noncomputable section

namespace KnotContact

namespace Thin

/-- Capping and cocapping operators exist. -/
theorem nonempty_linkCaps {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    (hJ : IsCylindrical J) (hp : HasMorseLinkChords K p) : Nonempty (LinkCaps K p J) := by
  choose cap cocap h using fun c : LinkChord K p => c.exists_areCoherent hJ hp
  exact ⟨⟨cap, fun c => (h c).1, fun c => cocap c.1, fun c => (h c.1).2⟩⟩

/-- **Data with the triple of cords** for each braid word that closes to a knot. -/
theorem exists_hasCordTriple {n : ℕ} (hn : 2 ≤ n) {w : List (Fin (n - 1) × Bool)}
    (hw : IsKnotWord n w) : ∃ K : SpaceKnot, IsClosure (BraidGroup.mk n (FreeGroup.mk w)) K ∧
      ∃ D : LinkChoices K, D.HasCordTriple := by
  have hw0 : w ≠ [] := by
    rintro rfl
    have h1 := hw.2 ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [← FreeGroup.one_eq_mk, map_one, map_one] at h1
    simp at h1
  obtain ⟨M, hM'⟩ : ∃ M, M = w.length + n + 1 := ⟨_, rfl⟩
  have hclosed {v : List (Fin (n - 1) × Bool)} (hv : 1 + v.length < M)
      (hv' : ∀ i j, (strandPerm v).SameCycle i j) : (Blocks.ofWord 1 M v).IsClosed M :=
    ⟨Blocks.length_ofWord (by omega), Blocks.getD_ofWord (by omega), Blocks.getD_ofWord (by omega),
      by rwa [Blocks.slot_ofWord (by omega)]⟩
  have hβ := hclosed (v := w) (by omega) fun i j => by
    rw [strandPerm_eq_toPerm_inv]
    exact Equiv.Perm.sameCycle_inv.2 (hw.2 i j)
  have hβ₀ := hclosed (v := unknotWord n) (by simp; omega) (sameCycle_unknotWord n)
  -- thin knots for the word and for the trivial one
  obtain ⟨δ, hδ, hg⟩ := Blocks.exists_isGeneralAt n
  obtain ⟨c, b₀, hb₀⟩ := AxisKnot.exists_isThin (M := M) (by omega) (by omega) hδ hg
  obtain ⟨b₁, hb₁⟩ := KnotFamily.exists_isThin (M := M) (by omega) (by omega) ⟨_, hβ⟩ hδ hg
  obtain ⟨b₂, hb₂⟩ := AxisKnot.exists_isAxisTriple hn (by omega : n < M) hδ c
  obtain ⟨b, h0, h1, h2⟩ : ∃ b, b₀ ≤ b ∧ b₁ ≤ b ∧ b₂ ≤ b :=
    ⟨max b₀ (max b₁ b₂), by simp, by simp, by simp⟩
  have hM : 0 < M := by omega
  obtain ⟨q, hq0, hq1, hq2, hq3, hq4, hq⟩ := ((hb₀ b h0).and ((hb₁ b h1).and ((hb₂ b h2).and
    ((AxisKnot.eventually_hasShortMultiples n hM hδ b c).and
      ((AxisKnot.eventually_local_products (n := n) hM hδ b c).and
        (eventually_ge_atTop 2)))))).exists
  obtain ⟨ε, hε, ⟨T, hT, hT'⟩, ⟨S, hS, hS', h2⟩, h3, h4⟩ :=
    (hq0.and (hq1.and (hq2.and (hq3.and hq4)))).exists
  obtain ⟨A, hA, hcl, hp, hl, hR, -⟩ := hε _ hβ
  obtain ⟨A₀, hA₀, hcl₀, hp₀, hl₀, hR₀, -⟩ := hε _ hβ₀
  replace h2 := h2 T hT fun β hβ => (hT' β hβ).2
  -- structures that are regular for them
  let L : Set SpaceKnot := insert A.knot (insert A₀.knot S)
  have hL : ∀ K ∈ L, HasMorseLinkChords K 0 ∧
      HasSimpleLines (unitConormal K ∪ unitFibre 0) ∧ ∀ s, ‖K 0 s‖ < 2 := by
    simpa [L] using ⟨⟨hp, hl, hR⟩, ⟨hp₀, hl₀, hR₀⟩, hS'⟩
  have : Finite L := ((hS.insert A₀.knot).insert A.knot).to_subtype
  obtain ⟨J, hJ, hreg⟩ := isAdmissible_modelStructure.exists_isRegularStructure (R := 3)
    (K := fun K : L => K.1) (p := fun _ => 0) (fun K => (hL K K.2).1) (fun K => (hL K K.2).2.1)
    fun K => ⟨fun s => ((hL K K.2).2.2 s).trans (by norm_num), by norm_num⟩
  replace hreg (j K) (hK : K ∈ L) := (hreg j ⟨K, hK⟩).2.1
  have hJA j : IsRegularLinkStructure A.knot 0 (J j) := hreg j _ (by simp [L])
  have hJA₀ j : IsRegularLinkStructure A₀.knot 0 (J j) := hreg j _ (by simp [L])
  have hJS j K (hK : K ∈ S) : IsRegularLinkStructure K 0 (J j) := hreg j _ (by simp [L, hK])
  obtain ⟨j, h5, h6, h7, h8⟩ := ((h2 _ hβ A hA hp hR J hJ hJS hJA).and
    ((h2 _ hβ₀ A₀ hA₀ hp₀ hR₀ J hJ hJS hJA₀).and ((h3 _ hβ₀.length_eq A₀ hA₀ hp₀ hR₀ J hJ hJA₀).and
      (h4 _ _ hβ₀ hβ A₀ A hA₀ hA J hJ hJA₀ hJA)))).exists
  -- the triple of the word, with the products of the trivial one
  obtain ⟨C⟩ := nonempty_linkCaps (hJA j).cylindrical hp
  obtain ⟨C₀'⟩ := nonempty_linkCaps (hJA₀ j).cylindrical hp₀
  obtain ⟨C₀, h8⟩ := h8 C₀' C
  have hD := (hA.data (hJA j) C).hasFiniteCounts
  have hD₀ := (hA₀.data (hJA₀ j) C₀).hasFiniteCounts
  obtain ⟨σ, h5⟩ := h5 C hD
  obtain ⟨σ₀, h6⟩ := h6 C₀ hD₀
  obtain ⟨x, y, z, h7⟩ := h7 C₀ hD₀
  obtain ⟨f, hf, h8⟩ := h8 hD₀ hD
  have hw1 (v : List (Fin (n - 1) × Bool)) : (Blocks.ofWord 1 M v).reduceOption = v :=
    Blocks.reduceOption_ofWord
  rw [hw1] at hcl₀
  have h9 := h7.hasShortProducts (LinkChoices.isUnit_numbers_unknot hn one_pos (by omega)
    (by omega) (Knot.Link.equivalent_iff_isotopic.1
      (hcl₀.equivalent (isClosure_unknotWord (by omega)))) h6 h7) hf h8
  refine ⟨_, ?_, _, LinkChoices.hasCordTriple_of_isClosure hD (by rwa [hw1]) hcl
    fun _ _ _ _ E hm hl => h5.exists_areIsomorphicFixingTorus h9 hq (by omega) hβ E hm hl⟩
  rwa [hw1] at hcl

end Thin

end KnotContact

end
