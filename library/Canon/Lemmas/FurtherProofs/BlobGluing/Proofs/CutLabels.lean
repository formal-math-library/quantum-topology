/-
The labels of the cuts of a diagram.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.CutCocone
import Canon.Lemmas.FurtherProofs.BlobGluing.FilteredTerms
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.UpperParts

/-!
# The labels of the cuts of a diagram

If a configuration of blobs with a field on `M ∪ Y × [0, 1] ∪ M'` is cut at finitely many heights,
then the labels of the cuts are the restrictions of the field, which do not change if the field is
changed in one of the blobs.  So the terms of a chain with given labels form a chain.

## Main definitions

* `FurtherProofs.BlobGluing.cutAt G r r' x β`: the diagrams that are cut at the heights `x`, with
  the labels `β`.

## Main results

* `FurtherProofs.BlobGluing.exists_eventually_cutAt`: almost every height can be added.
* `FurtherProofs.BlobGluing.exists_terms_cutAt`: the terms with given labels.
-/

open PLBlob PLTopology SystemOfFields LocalRelations Set OneBall CutDiagram Filter Function

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

section Labelled

variable {T Obj : Type} [LinearOrder T] {x : Finset T}

theorem mem_labelled (β : x → Obj) (t : x) : (t.1, β t) ∈ labelled x β :=
  List.mem_map_of_mem ((Finset.mem_sort _).2 (Finset.mem_univ t))

theorem map_fst_labelled (β : x → Obj) : (labelled x β).map Prod.fst = x.sort := by
  have h := ((Subtype.strictMono_coe (· ∈ x)).strictMonoOn _).map_finsetSort (.subtype _) x.attach
  rw [Finset.attach_map_val] at h
  exact List.map_map.trans h

/-- Inserting an element in a finite set, in increasing order. -/
theorem sort_insert_eq [DecidableEq T] {t : T} (ht : t ∉ x) :
    (insert t x).sort = x.sort.orderedInsert (· ≤ ·) t :=
  List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _)
    ((Finset.pairwise_sort _ _).orderedInsert _ _)
    (((Finset.sort_perm_toList _ _).trans (Finset.toList_insert ht)).trans
      ((((Finset.sort_perm_toList x _).cons t).symm).trans (List.perm_orderedInsert _ _ _).symm))

end Labelled

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] {U : LocalRelations S K}
  {M M' W : Manifold (n + 1)} {Y : Manifold n} (G : GluedAlong M M' Y W) (r : S.Field G.left.rest)
  (r' : S.Field G.right.rest) {d : S.Field Y.bdry}

/-- The configurations of blobs with a field on `M ∪ Y × [0, 1] ∪ M'` that can be cut at the heights
`x`, with the labels `β`. -/
abbrev cutAt (x : Finset (Ioo (0 : ℝ) 1)) (β : x → CutLabel d) :
    Set (Finset (Blob G.stretch) × S.Field G.stretch) :=
  cutUpper G r r' none (labelled x β)

variable {r r'}

variable (U) in
include U in
/-- Almost every height in an interval that the blobs miss can be added to the cuts. -/
theorem exists_eventually_cutAt {B : Finset (Blob G.stretch)}
    (hB : MissesLevels (orderedBlob G.stretch) (fun x => (G.height x).1) B) :
    ∃ F : Filter (Ioo (0 : ℝ) 1), F.NeBot ∧ ∀ (x : Finset (Ioo (0 : ℝ) 1)) f,
      (∃ β : x → CutLabel d, (B, f) ∈ cutAt G r r' x β) →
        ∀ᶠ t in F, ∃ β : ↥(insert t x) → CutLabel d, (B, f) ∈ cutAt G r r' (insert t x) β := by
  obtain ⟨s, t, hs, hst, ht, h⟩ := hB
  refine ⟨comap Subtype.val (residual ℝ ⊓ 𝓟 (Ioo s t)), comap_neBot fun T hT => ?_,
    fun x f ⟨β, hf⟩ => ?_⟩
  · obtain ⟨a, ha, haT⟩ := Filter.Frequently.exists (Frequently.and_eventually
      (f := residual ℝ) (Real.not_isMeagre_Ioo hst) (mem_inf_principal.1 hT))
    exact ⟨⟨a, hs.trans_lt ha.1, ha.2.trans_le ht⟩, haT ha⟩
  · have hI : ∀ᶠ a : Ioo (0 : ℝ) 1 in comap Subtype.val (residual ℝ ⊓ 𝓟 (Ioo s t)), a.1 ∈ Ioo s t :=
      preimage_mem_comap (mem_inf_of_right (mem_principal_self _))
    filter_upwards [eventually_mem_cutUpper U hf (comap_mono inf_le_left) (hI.mono fun a ha b hb =>
      (h b hb).imp (fun h y => (h y).trans ha.1.le) fun h y => ha.2.le.trans (h y))] with a ha
    by_cases hx : a ∈ x
    · rw [Finset.insert_eq_of_mem hx]
      exact ⟨β, hf⟩
    · obtain ⟨l', hl', h'⟩ := ha (by simp)
      rw [map_fst_labelled, ← sort_insert_eq hx] at hl'
      obtain ⟨γ, rfl⟩ := exists_labelled_eq hl'
      exact ⟨γ, h'⟩

/-- The inclusion of `Y` at a height. -/
def atHeight (t : Ioo (0 : ℝ) 1) : Y → G.stretch :=
  G.cylinderIncl (J := .mk t.2.1) (Icc_subset_Icc_right t.2.2.le) ∘ Y.cylinderEnd (.mk t.2.1)

/-- The inclusion of the part above a cut. -/
def upperIncl : ∀ u : Option (Cut d), UpperPart G u → G.stretch
  | none => id
  | some u => G.rightIncl u.1.2.1.le rfl

variable {G}

theorem upperIncl_injective : ∀ u : Option (Cut d), Injective (upperIncl G u)
  | none => injective_id
  | some u => G.rightIncl_injective u.1.2.1.le rfl

variable (U) in
include U in
/-- The parts below and above a cut, with the label of the cut.  If the field is changed in one of
the blobs, then it changes only on one of the two parts, in a blob of this part. -/
theorem IsCutAt.exists_glued {u : Option (Cut d)} {v : Cut d} {c b} (h : IsCutAt G r r' u v c b) :
    ∃ (X : Manifold (n + 1)) (i : X → UpperPart G u) (j : UpperPart G (some v) → UpperPart G u)
      (a : Finset (Blob X) × S.Field X) (e : Y → X), Glued i j a b c ∧
        upperIncl G u ∘ i ∘ e = atHeight G v.1 ∧ upperIncl G u ∘ j = upperIncl G (some v) ∧
          S.Restricts e a.2 v.2.1 ∧ ∀ s ∈ c.1, ∀ f, S.SameOutside s.map c.2 f →
            S.Restricts j f b.2 ∨ S.Restricts i f a.2 ∧
              ∃ t ∈ b.1, ∃ g, S.Restricts j f g ∧ S.SameOutside t.map b.2 g := by
  rcases u with _ | u
  · obtain ⟨hb, a, ha, h⟩ := h
    obtain ⟨m, hm⟩ := U.exists_isGluingMap_stretch G r r' v.2 v.1.2.1 v.1.2.2
    exact ⟨_, _, _, a, _, h, rfl, rfl, ha.1.2.1.restricts, fun s hs f => h.restricts_or hm ha hb hs⟩
  · obtain ⟨hb, huv, a, ha, h⟩ := h
    obtain ⟨m, hm⟩ := exists_isGluingMap_left U u.2 v.2 huv v.1.2.2 G.right r'
    exact ⟨_, _, _, a, _, h,
      congrArg (· ∘ Y.cylinderIncl (subset_left huv v.1.2.2) ∘ Y.cylinderEnd (.mk huv))
        (G.rightIncl_comp_collarCylinder (J := .mk u.1.2.2) u.1.2.1.le rfl), rfl,
      ha.1.2.1.restricts, fun s hs f => h.restricts_or hm ha hb hs⟩

variable (U) in
include U in
/-- The field restricts to the labels of the successive cuts of a diagram, and so do all fields that
agree with it outside one of the blobs. -/
theorem forall_of_mem_cutUpper {u : Option (Cut d)} {l : List (Cut d)} {c : UpperDiagram G u}
    (hc : c ∈ cutUpper G r r' u l) : ∀ v ∈ l, ∃ e, upperIncl G u ∘ e = atHeight G v.1 ∧
      S.Restricts e c.2 v.2.1 ∧
        ∀ s ∈ c.1, ∀ f, S.SameOutside s.map c.2 f → S.Restricts e f v.2.1 := by
  refine forall_of_mem_cutTerms (P := fun u v c => ∃ e, upperIncl G u ∘ e = atHeight G v.1 ∧
      S.Restricts e c.2 v.2.1 ∧
        ∀ s ∈ c.1, ∀ f, S.SameOutside s.map c.2 f → S.Restricts e f v.2.1)
    (fun u v c b h => ?_) (fun u v w c b h ⟨e, he, hb, hs⟩ => ?_) hc
  · obtain ⟨X, i, j, a, e, ⟨_, _, h'⟩, hi, hj, ha, hs⟩ := h.exists_glued U
    refine ⟨i ∘ e, hi, S.restricts_comp h'.left ha, fun s hsc f hf => ?_⟩
    obtain hf | ⟨hf, -⟩ := hs s hsc f hf
    · have h1 : j ∘ G.right.collarCylinder _ (.inr rfl) ∘ Y.cylinderStart (.mk v.1.2.2) = i ∘ e :=
        (upperIncl_injective u).comp_left <| (congrArg (· ∘ _) hj).trans <| (congrArg
          (· ∘ Y.cylinderStart _) (G.rightIncl_comp_collarCylinder v.1.2.1.le rfl)).trans hi.symm
      exact h1 ▸ S.restricts_comp hf h.mem_right.1.2.1.restricts
    · exact S.restricts_comp hf ha
  · obtain ⟨X, i, j, a, -, ⟨_, _, h'⟩, -, hj, -, H⟩ := h.exists_glued U
    refine ⟨j ∘ e, he ▸ congrArg (· ∘ e) hj, S.restricts_comp h'.right hb, fun s hsc f hf => ?_⟩
    obtain hf | ⟨-, t, ht, g, hg, hbg⟩ := H s hsc f hf
    exacts [S.restricts_comp hf hb, S.restricts_comp hg (hs t ht g hbg)]

variable {x : Finset (Ioo (0 : ℝ) 1)} {β γ : x → CutLabel d}
  {c : Finset (Blob G.stretch) × S.Field G.stretch}

variable (U)

include U in
theorem restricts_of_mem_cutAt (h : c ∈ cutAt G r r' x β) (t : x) :
    S.Restricts (atHeight G t.1) c.2 (β t).1 :=
  let ⟨_, he, h, _⟩ := forall_of_mem_cutUpper U h _ (mem_labelled β t)
  he ▸ h

include U in
/-- The labels are determined by the field. -/
theorem eq_of_mem_cutAt (h : c ∈ cutAt G r r' x β)
    (h' : ∀ t : x, S.Restricts (atHeight G t.1) c.2 (γ t).1) : β = γ :=
  funext fun t => Subtype.ext (S.restricts_unique (restricts_of_mem_cutAt U h t) (h' t))

variable {U}

/-- The terms of a chain with given labels at the cuts. -/
theorem exists_terms_cutAt {C : Set (S.Field G.stretch.boundary)} {q : ℕ}
    (z : (U.blobComplex C).X q) (β : x → CutLabel d)
    (hz : ∀ c, terms U C q z c ≠ 0 → ∃ γ : x → CutLabel d, c ∈ cutAt G r r' x γ) :
    ∃ z', ∀ c, (c ∈ cutAt G r r' x β → terms U C q z' c = terms U C q z c) ∧
      (c ∉ cutAt G r r' x β → terms U C q z' c = 0) := by
  obtain ⟨z', hz'⟩ := exists_terms_filter z
    (F := fun f => ∀ t : x, S.Restricts (atHeight G t.1) f (β t).1) fun B f f' hf _ b hb h hF t =>
      have ⟨_, hγ⟩ := hz _ hf
      have hβ : (B, f) ∈ cutAt G r r' x β := eq_of_mem_cutAt U hγ hF ▸ hγ
      have ⟨_, he, _, h'⟩ := forall_of_mem_cutUpper U hβ _ (mem_labelled β t)
      he ▸ h' b hb f' h
  refine ⟨z', fun c => ⟨fun hc => (hz' c).1 (restricts_of_mem_cutAt U hc), fun hc => ?_⟩⟩
  by_cases h : ∀ t : x, S.Restricts (atHeight G t.1) c.2 (β t).1
  · rw [(hz' c).1 h]
    refine of_not_not fun h0 => hc ?_
    obtain ⟨γ, hγ⟩ := hz c h0
    exact eq_of_mem_cutAt U hγ h ▸ hγ
  · exact (hz' c).2 h

end FurtherProofs.BlobGluing

end
