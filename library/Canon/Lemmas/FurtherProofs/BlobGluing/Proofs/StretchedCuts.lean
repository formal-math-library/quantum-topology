/-
Cutting diagrams on two manifolds with a cylinder between them.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.CutConditions
import Canon.Lemmas.FurtherProofs.BlobGluing.LevelPieces
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.GenericCuts
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.GluedPairs
import Canon.Lemmas.FurtherProofs.BlobGluing.StretchedConditions

/-!
# Cutting diagrams at heights

A configuration of blobs with a field on `M ∪ Y × [0, 1] ∪ M'`, on `M` or `M'` with a collar or on a
cylinder, with given boundary conditions, is glued from two such configurations on the parts below
and above almost every height that crosses none of the blobs.

## Main definitions

* `FurtherProofs.BlobGluing.CutLabel d`: the labels of a cut.
* `FurtherProofs.BlobGluing.cylinderConditions`, `FurtherProofs.BlobGluing.rightConditions`,
  `FurtherProofs.BlobGluing.leftConditions`: the boundary conditions.

## Main results

* `FurtherProofs.BlobGluing.exists_isMeagre_cut_stretch`,
  `FurtherProofs.BlobGluing.exists_isMeagre_cut_cylinder`,
  `FurtherProofs.BlobGluing.exists_isMeagre_cut_right`,
  `FurtherProofs.BlobGluing.exists_isMeagre_cut_left`
-/

open PLBlob PLTopology SystemOfFields Set OneBall
open scoped Manifold

noncomputable section

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {M M' W : Manifold (n + 1)} {Y : Manifold n}

/-- The labels of a cut: the fields on `Y` that restrict to `d` on the boundary. -/
abbrev CutLabel (d : S.Field Y.bdry) : Type := {x : S.Field Y // S.Restricts Y.bdryIncl x d}

variable {d : S.Field Y.bdry}

/-- The boundary conditions on a cylinder. -/
abbrev cylinderConditions (J : OneBall) (x y : CutLabel d) :
    Set (S.Field (Y.cylinder J).boundary) :=
  S.boundaryConditions J (Y.cylinderStart J) (Y.cylinderEnd J) (Y.cylinderSide J) x.1 y.1 d

/-- The boundary conditions on a manifold with a collar at its right. -/
abbrev rightConditions (p : BoundaryPart M Y) (r : S.Field p.rest) (J : OneBall) (x : CutLabel d) :
    Set (S.Field (p.collar J J.1.fst (.inl rfl)).boundary) :=
  S.boundaryConditions J (p.collarRest J (.inl rfl))
    (p.collarCylinder J (.inl rfl) ∘ Y.cylinderEnd J)
    (p.collarCylinder J (.inl rfl) ∘ Y.cylinderSide J) r x.1 d

/-- The boundary conditions on a manifold with a collar at its left. -/
abbrev leftConditions (p : BoundaryPart M Y) (r : S.Field p.rest) (J : OneBall) (x : CutLabel d) :
    Set (S.Field (p.collar J J.1.snd (.inr rfl)).boundary) :=
  S.boundaryConditions J (p.collarRest J (.inr rfl))
    (p.collarCylinder J (.inr rfl) ∘ Y.cylinderStart J)
    (p.collarCylinder J (.inr rfl) ∘ Y.cylinderSide J) r x.1 d

/-- The diagram `c` is **glued** from `a` and `b`, on parts with the inclusions `i` and `j`. -/
def Glued {X X' Z : Manifold (n + 1)} (i : X → Z) (j : X' → Z) (a : Finset (Blob X) × S.Field X)
    (b : Finset (Blob X') × S.Field X') (c : Finset (Blob Z) × S.Field Z) : Prop :=
  ∃ (hi : IsPart i) (hj : IsPart j), IsGlued hi hj a b c

/-- The blobs do not cross the level `t` of the function `f`. -/
def Avoids {X : Manifold (n + 1)} (f : X → ℝ) (t : ℝ) (B : Finset (Blob X)) : Prop :=
  ∀ b ∈ B, (∀ y, f (b.map y) ≤ t) ∨ ∀ y, t ≤ f (b.map y)

theorem isPL_coe {X : Manifold (n + 1)} {I : Set ℝ} {f : X → I} (hf : IsPL f) :
    PL.IsPLMap 𝓘(ℝ, ℝ) fun x => (f x : ℝ) :=
  (isPL_inclusion (subset_univ I)).comp hf

/-- The pieces of a cover are parts. -/
theorem isPart_of_isCover {X X' Z : Manifold (n + 1)} {N : Manifold n} {i : X → Z} {j : X' → Z}
    {c : N → X.boundary} {c' : N → X'.boundary} (h : IsCover i j c c') : IsPart i := by
  obtain ⟨Z, a, b, hab⟩ := exists_isSum X X'
  exact ⟨Z, .glue (gluingOfCover hab h) (.homeo (.refl _)),
    .first hab (funext (gluingOfCover_proj_left hab h))⟩

/-- Cutting a configuration along a cover. -/
theorem exists_isMeagre_cut {Z : Manifold (n + 1)} {c : Finset (Blob Z) × S.Field Z}
    (hc : S.IsCut c.1 c.2) {I : Set ℝ} {f : Z → I} (hf : IsPL f) :
    ∃ T : Set ℝ, IsMeagre T ∧ ∀ t ∉ T,
      Avoids (fun x => (f x : ℝ)) t c.1 → ∀ {X X' : Manifold (n + 1)} {i : X → Z} {j : X' → Z},
        IsPiece i {x | (f x : ℝ) ≤ t} ∧ IsPiece j {x | t ≤ f x} → ∀ {N : Manifold n} {e : N → X}
          {s s'} (_ : Manifold.incl _ ∘ s = e) (_ : IsCover i j s s'), ∃ a b, Glued i j a b c ∧
            S.IsCut a.1 a.2 ∧ S.IsCut b.1 b.2 ∧ ∃ y, S.Restricts e a.2 y := by
  obtain ⟨T, hT, H⟩ := exists_isMeagre_isGlued hc (isPL_coe hf)
  refine ⟨T, hT, fun t ht hct X X' i j hij N e s s' he h => ?_⟩
  obtain ⟨a, b, hab, ha, hb⟩ := H t ht hct (isPart_of_isCover h)
    (isPart_of_isCover h.symm) hij.1 hij.2
  exact ⟨a, b, ⟨_, _, hab⟩, ha, hb, he ▸ exists_restricts_seam_of_isCover h hab.left hab.right⟩

section Cut

variable {a b : ℝ} (hab : a < b)

theorem exists_isMeagre_cut_cylinder {x z : CutLabel d}
    {c : Finset (Blob (Y.cylinder (.mk hab))) × S.Field (Y.cylinder (.mk hab))}
    (hc : c ∈ diagrams (cylinderConditions (.mk hab) x z)) : ∃ T : Set ℝ, IsMeagre T ∧
      ∀ t (h : a < t) (h' : t < b), t ∉ T →
        Avoids (fun x => (Y.cylinderHeight (.mk hab) x : ℝ)) t c.1 →
          ∃ y : CutLabel d, ∃ c₁ ∈ diagrams (cylinderConditions (.mk h) x y),
            ∃ c₂ ∈ diagrams (cylinderConditions (.mk h') y z),
              Glued (Y.cylinderIncl (subset_left h h')) (Y.cylinderIncl (subset_right h h'))
                c₁ c₂ c := by
  obtain ⟨T, hT, H⟩ := exists_isMeagre_cut hc.2 (Y.isPL_cylinderHeight (.mk hab))
  refine ⟨T, hT, fun t h h' ht hct => ?_⟩
  obtain ⟨s, s', hs, -, hss'⟩ := Y.exists_isCover_cylinder h h'
  obtain ⟨c₁, c₂, hcc, hc₁, hc₂, y, hy⟩ := H t ht hct (isPiece_cylinder h h' Y) hs hss'
  obtain ⟨_, _, hcc'⟩ := id hcc
  obtain ⟨hy', h1, h2⟩ := restricts_cylinder h h' (by omega) hcc'.left hcc'.right hc.1 hy
  exact ⟨⟨y, hy'⟩, c₁, ⟨h1, hc₁⟩, c₂, ⟨h2, hc₂⟩, hcc⟩

variable (p : BoundaryPart M Y) {r : S.Field p.rest}

theorem exists_isMeagre_cut_right {z : CutLabel d}
    {c : Finset (Blob (p.collar (.mk hab) a (.inl rfl))) ×
      S.Field (p.collar (.mk hab) a (.inl rfl))}
    (hc : c ∈ diagrams (rightConditions p r (.mk hab) z)) : ∃ T : Set ℝ, IsMeagre T ∧
      ∀ t (h : a < t) (h' : t < b), t ∉ T → Avoids (fun x => (p.collarHeight x : ℝ)) t c.1 →
        ∃ y : CutLabel d, ∃ c₁ ∈ diagrams (rightConditions p r (.mk h) y),
          ∃ c₂ ∈ diagrams (cylinderConditions (.mk h') y z),
            Glued (p.collarIncl (subset_left h h'))
              (p.collarCylinder _ (.inl rfl) ∘ Y.cylinderIncl (subset_right h h')) c₁ c₂ c := by
  obtain ⟨T, hT, H⟩ := exists_isMeagre_cut hc.2 BoundaryPart.isPL_collarHeight
  refine ⟨T, hT, fun t h h' ht hct => ?_⟩
  obtain ⟨s, s', hs, -, hss'⟩ := p.exists_isCover_collar_right h h'
  obtain ⟨c₁, c₂, hcc, hc₁, hc₂, y, hy⟩ := H t ht hct (isPiece_collar_right h h' p) hs hss'
  obtain ⟨_, _, hcc'⟩ := id hcc
  obtain ⟨hy', h1, h2⟩ := restricts_collar_right p h h' (by omega) hcc'.left hcc'.right hc.1 hy
  exact ⟨⟨y, hy'⟩, c₁, ⟨h1, hc₁⟩, c₂, ⟨h2, hc₂⟩, hcc⟩

theorem exists_isMeagre_cut_left {x : CutLabel d}
    {c : Finset (Blob (p.collar (.mk hab) b (.inr rfl))) ×
      S.Field (p.collar (.mk hab) b (.inr rfl))}
    (hc : c ∈ diagrams (leftConditions p r (.mk hab) x)) : ∃ T : Set ℝ, IsMeagre T ∧
      ∀ t (h : a < t) (h' : t < b), t ∉ T → Avoids (fun x => (p.collarHeight x : ℝ)) t c.1 →
        ∃ y : CutLabel d, ∃ c₁ ∈ diagrams (cylinderConditions (.mk h) x y),
          ∃ c₂ ∈ diagrams (leftConditions p r (.mk h') y),
            Glued (p.collarCylinder _ (.inr rfl) ∘ Y.cylinderIncl (subset_left h h'))
              (p.collarIncl (subset_right h h')) c₁ c₂ c := by
  obtain ⟨T, hT, H⟩ := exists_isMeagre_cut hc.2 BoundaryPart.isPL_collarHeight
  refine ⟨T, hT, fun t h h' ht hct => ?_⟩
  obtain ⟨s, s', hs, -, hss'⟩ := p.exists_isCover_collar_left h h'
  obtain ⟨c₁, c₂, hcc, hc₁, hc₂, y, hy⟩ := H t ht hct (isPiece_collar_left h h' p) hs hss'
  obtain ⟨_, _, hcc'⟩ := id hcc
  obtain ⟨hy', h1, h2⟩ := restricts_collar_left p h h' (by omega) hcc'.left hcc'.right hc.1 hy
  exact ⟨⟨y, hy'⟩, c₁, ⟨h1, hc₁⟩, c₂, ⟨h2, hc₂⟩, hcc⟩

end Cut

section Stretch

variable (G : GluedAlong M M' Y W) {r : S.Field G.left.rest} {r' : S.Field G.right.rest}

theorem exists_isMeagre_cut_stretch {c : Finset (Blob G.stretch) × S.Field G.stretch}
    (hc : c ∈ diagrams (G.stretchConditions r r' d)) : ∃ T : Set ℝ, IsMeagre T ∧
      ∀ t (h : 0 < t) (h' : t < 1), t ∉ T → Avoids (fun x => (G.height x : ℝ)) t c.1 →
        ∃ y : CutLabel d, ∃ a ∈ diagrams (rightConditions G.left r (.mk h) y),
          ∃ b ∈ diagrams (leftConditions G.right r' (.mk h') y),
            Glued (G.leftIncl rfl h'.le) (G.rightIncl h.le rfl) a b c := by
  obtain ⟨T, hT, H⟩ := exists_isMeagre_cut hc.2 G.isPL_height
  refine ⟨T, hT, fun t h h' ht hct => ?_⟩
  obtain ⟨s, s', hs, -, hss'⟩ := G.exists_isCover_stretch h h'
  obtain ⟨a, b, hab, ha, hb, y, hy⟩ := H t ht hct (isPiece_stretch G h h') hs hss'
  obtain ⟨_, _, hab'⟩ := id hab
  obtain ⟨hy', h1, h2⟩ := G.restricts_stretch h h' (by omega) hab'.left hab'.right hc.1 hy
  exact ⟨⟨y, hy'⟩, a, ⟨h1, ha⟩, b, ⟨h2, hb⟩, hab⟩

end Stretch

end FurtherProofs.BlobGluing

end
