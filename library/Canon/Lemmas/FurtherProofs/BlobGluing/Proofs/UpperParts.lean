/-
Diagrams that are cut at finitely many heights.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.CutTerms
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.BlobLevels
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.GluedMaps
import Canon.Lemmas.FurtherProofs.BlobGluing.StretchedGluing

/-!
# Diagrams that are cut at finitely many heights

The part of `M ∪ Y × [0, 1] ∪ M'` above a cut is `M'` with a collar.  A configuration of blobs with
a field, on all of the manifold or on the part above a cut, can be cut at further heights, one after
the other; almost every height that crosses none of the blobs can be added.

## Main definitions

* `FurtherProofs.BlobGluing.UpperPart G u`: the part above the cut `u`.
* `FurtherProofs.BlobGluing.IsCutAt`: diagrams that are cut at a height.
* `FurtherProofs.BlobGluing.cutUpper`: diagrams that are cut at several heights.

## Main results

* `FurtherProofs.BlobGluing.eventually_mem_cutUpper`: almost every height can be added.
-/

open PLBlob PLTopology SystemOfFields LocalRelations Set OneBall Filter

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] (U : LocalRelations S K)
  {M M' W : Manifold (n + 1)} {Y : Manifold n} (G : GluedAlong M M' Y W) (r : S.Field G.left.rest)
  (r' : S.Field G.right.rest) {d : S.Field Y.bdry}

/-- The cuts: heights with a label. -/
abbrev Cut (d : S.Field Y.bdry) : Type := Ioo (0 : ℝ) 1 × CutLabel d

/-- The part of `M ∪ Y × [0, 1] ∪ M'` above a cut, or all of it. -/
def UpperPart : Option (Cut d) → Manifold (n + 1)
  | none => G.stretch
  | some u => G.right.collar (.mk u.1.2.2) 1 (.inr rfl)

/-- The boundary conditions on the part above a cut. -/
def upperConditions : ∀ u : Option (Cut d), Set (S.Field (UpperPart G u).boundary)
  | none => G.stretchConditions r r' d
  | some u => leftConditions G.right r' (.mk u.1.2.2) u.2

/-- The height of the points above a cut. -/
def upperHeight : ∀ u : Option (Cut d), UpperPart G u → ℝ
  | none => fun x => G.height x
  | some _ => fun x => G.right.collarHeight (hm := .inr rfl) x

/-- The configurations of blobs with a field on the part above a cut. -/
abbrev UpperDiagram (u : Option (Cut d)) : Type :=
  Finset (Blob (UpperPart G u)) × S.Field (UpperPart G u)

/-- The diagram `c` above the cut `u` is **cut** at `v`, and its part above `v` is `b`. -/
def IsCutAt : ∀ (u : Option (Cut d)) (v : Cut d), UpperDiagram G u → UpperDiagram G (some v) → Prop
  | none, v => fun c b => b ∈ diagrams (upperConditions G r r' (some v)) ∧
      ∃ a ∈ diagrams (rightConditions G.left r (.mk v.1.2.1) v.2),
        Glued (G.leftIncl rfl v.1.2.2.le) (G.rightIncl v.1.2.1.le rfl) a b c
  | some u, v => fun c b => b ∈ diagrams (upperConditions G r r' (some v)) ∧
      ∃ h : u.1.1 < v.1.1, ∃ a ∈ diagrams (cylinderConditions (.mk h) u.2 v.2),
        Glued (G.right.collarCylinder _ (.inr rfl) ∘ Y.cylinderIncl (subset_left h v.1.2.2))
          (G.right.collarIncl (hm := by exact .inr rfl) (hm' := .inr rfl)
            (subset_right h v.1.2.2)) a b c

/-- The configurations of blobs with a field above the cut `u` that can be cut successively at the
elements of a list. -/
abbrev cutUpper (u : Option (Cut d)) (l : List (Cut d)) : Set (UpperDiagram G u) :=
  cutTerms (fun u => diagrams (upperConditions G r r' u)) (IsCutAt G r r') u l

variable {G r r'}

section IsCutAt

variable {u : Option (Cut d)} {v : Cut d} {c : UpperDiagram G u} {b : UpperDiagram G (some v)}
  (h : IsCutAt G r r' u v c b)

include h

theorem IsCutAt.mem_right : b ∈ diagrams (upperConditions G r r' (some v)) := by
  rcases u with _ | u
  exacts [h.1, h.1]

include U in
theorem IsCutAt.mem_left : c ∈ diagrams (upperConditions G r r' u) := by
  rcases u with _ | u
  · obtain ⟨hb, a, ha, h⟩ := h
    obtain ⟨m, hm⟩ := U.exists_isGluingMap_stretch G r r' v.2 v.1.2.1 v.1.2.2
    exact h.mem hm ha hb
  · obtain ⟨hb, huv, a, ha, h⟩ := h
    obtain ⟨m, hm⟩ := exists_isGluingMap_left U u.2 v.2 huv v.1.2.2 G.right r'
    exact h.mem hm ha hb

theorem IsCutAt.avoids {t : ℝ} (hc : Avoids (upperHeight G u) t c.1) :
    Avoids (upperHeight G (some v)) t b.1 := by
  rcases u with _ | u
  · obtain ⟨-, a, -, h⟩ := h
    exact h.avoids_right (fun _ => rfl) hc
  · obtain ⟨-, _, a, -, h⟩ := h
    exact h.avoids_right (fun _ => rfl) hc

include U in
/-- Almost every height can be added below the next cut. -/
theorem IsCutAt.exists_isMeagre : ∃ T : Set ℝ, IsMeagre T ∧ ∀ t : Ioo (0 : ℝ) 1,
    (∀ w ∈ u, w.1 < t) → t < v.1 → t.1 ∉ T → Avoids (upperHeight G u) t c.1 →
      ∃ y b', IsCutAt G r r' u (t, y) c b' ∧ IsCutAt G r r' (some (t, y)) v b' b := by
  rcases u with _ | u
  · obtain ⟨hb, a, ha, h⟩ := h
    obtain ⟨T, hT, H⟩ := exists_isMeagre_cut_right v.1.2.1 G.left ha
    refine ⟨T, hT, fun t _ htv htT ht => ?_⟩
    obtain ⟨y, a₁, ha₁, a₂, ha₂, h'⟩ := H t t.2.1 htv htT (h.avoids_left (fun _ => rfl) ht)
    obtain ⟨m, hm⟩ := exists_isGluingMap_left U y v.2 htv v.1.2.2 G.right r'
    obtain ⟨m', hm'⟩ := U.exists_isGluingMap_stretch G r r' y t.2.1 t.2.2
    obtain ⟨b', hb', h''⟩ := exists_glued hm ha₂ hb
    obtain ⟨c', -, hc'⟩ := exists_glued hm' ha₁ hb'
    refine ⟨y, b', ⟨hb', a₁, ha₁, h'.assoc h h'' hc' rfl ?_ rfl hm⟩,
      hb, htv, a₂, ha₂, h''⟩
    exact congrArg (· ∘ Y.cylinderIncl (subset_left htv v.1.2.2))
      (G.rightIncl_comp_collarCylinder t.2.1.le rfl).symm
  · obtain ⟨hb, huv, a, ha, h⟩ := h
    obtain ⟨T, hT, H⟩ := exists_isMeagre_cut_cylinder huv ha
    refine ⟨T, hT, fun t hut htv htT ht => ?_⟩
    obtain ⟨y, a₁, ha₁, a₂, ha₂, h'⟩ := H t (hut u rfl) htv htT (h.avoids_left (fun _ => rfl) ht)
    obtain ⟨m, hm⟩ := exists_isGluingMap_left U y v.2 htv v.1.2.2 G.right r'
    obtain ⟨m', hm'⟩ := exists_isGluingMap_left U u.2 y (hut u rfl) t.2.2 G.right r'
    obtain ⟨b', hb', h''⟩ := exists_glued hm ha₂ hb
    obtain ⟨c', -, hc'⟩ := exists_glued hm' ha₁ hb'
    exact ⟨y, b', ⟨hb', hut u rfl, a₁, ha₁, h'.assoc h h'' hc' rfl rfl rfl hm⟩,
      hb, htv, a₂, ha₂, h''⟩

end IsCutAt

/-- Almost every height can be added above all cuts. -/
theorem exists_isMeagre_isCutAt {u : Option (Cut d)} {c : UpperDiagram G u}
    (hc : c ∈ diagrams (upperConditions G r r' u)) : ∃ T : Set ℝ, IsMeagre T ∧
      ∀ t : Ioo (0 : ℝ) 1, (∀ w ∈ u, w.1 < t) → t.1 ∉ T → Avoids (upperHeight G u) t c.1 →
        ∃ y b, IsCutAt G r r' u (t, y) c b := by
  rcases u with _ | u
  · obtain ⟨T, hT, H⟩ := exists_isMeagre_cut_stretch G hc
    refine ⟨T, hT, fun t _ htT ht => ?_⟩
    obtain ⟨y, a, ha, b, hb, h⟩ := H t t.2.1 t.2.2 htT ht
    exact ⟨y, b, hb, a, ha, h⟩
  · obtain ⟨T, hT, H⟩ := exists_isMeagre_cut_left u.1.2.2 G.right hc
    refine ⟨T, hT, fun t hut htT ht => ?_⟩
    obtain ⟨y, a, ha, b, hb, h⟩ := H t (hut u rfl) t.2.2 htT ht
    exact ⟨y, b, hb, hut u rfl, a, ha, h⟩

include U in
theorem cutUpper_subset (u : Option (Cut d)) (l : List (Cut d)) :
    cutUpper G r r' u l ⊆ diagrams (upperConditions G r r' u) := by
  rcases l with _ | ⟨v, l⟩
  · exact subset_rfl
  · exact fun c ⟨b, _, h⟩ => h.mem_left U

include U in
/-- Almost every height that crosses none of the blobs can be added to the cuts. -/
theorem eventually_mem_cutUpper {u : Option (Cut d)} {l : List (Cut d)} {c : UpperDiagram G u}
    (hc : c ∈ cutUpper G r r' u l) {F : Filter (Ioo (0 : ℝ) 1)}
    (hF : F ≤ comap Subtype.val (residual ℝ))
    (hcF : ∀ᶠ t : Ioo (0 : ℝ) 1 in F, Avoids (upperHeight G u) t c.1) :
    ∀ᶠ t in F, (∀ w ∈ u, w.1 < t) → ∃ l' : List (Cut d),
      l'.map Prod.fst = (l.map Prod.fst).orderedInsert (· ≤ ·) t ∧ c ∈ cutUpper G r r' u l' := by
  have hgen {T : Set ℝ} (hT : IsMeagre T) : ∀ᶠ t in F, t.1 ∉ T := hF (preimage_mem_comap hT)
  refine eventually_mem_cutTerms (fun a => ?_) (N := fun u =>
    {c : UpperDiagram G u | ∀ᶠ t : Ioo (0 : ℝ) 1 in F, Avoids (upperHeight G u) t c.1})
    (fun u v c b h hc => hc.mono fun t ht => h.avoids ht) (fun u c hc => ?_)
    (fun u v c b h hc => ?_) hc hcF
  · exact (hgen (finite_singleton a.1).isMeagre).mono fun t ht h => ht (congrArg Subtype.val h)
  · obtain ⟨T, hT, H⟩ := exists_isMeagre_isCutAt hc.1
    filter_upwards [hgen hT, hc.2] with t h htc htu
    obtain ⟨y, b, hb⟩ := H t htu h htc
    exact ⟨(t, y), rfl, b, hb.mem_right, hb⟩
  · obtain ⟨T, hT, H⟩ := h.exists_isMeagre U
    filter_upwards [hgen hT, hc] with t h htc htu htv
    obtain ⟨y, b, hb⟩ := H t htu htv h htc
    exact ⟨(t, y), rfl, b, hb⟩

end FurtherProofs.BlobGluing

end
