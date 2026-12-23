import Canon.Lemmas.Jacobi.DiffOpLink
import Canon.Lemmas.Jacobi.LinkRelation
import Canon.Lemmas.Jacobi.Wheeling.FuseSum

/-!
# Link relators under a gluing

Let an open diagram `C` be glued into a diagram `D` in which a leg `ℓ` has been merged into
another leg `v`. Summed over the legs `v` of `D` to which a leg of `C` is glued, the glued
diagrams have classes with sum zero: this is the difference of two Kirchhoff laws, the one
before the gluing, over all legs of `D`, and the one after the gluing, over the legs that stay.
When `C` consists of edges joining legs of one colour to legs of another colour, it says that
merging `ℓ` into the legs of the first colour and merging it into the legs of the second colour
give opposite results after the gluing.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type} (C : TangleDiagram Unit) {k : Type*} [CommRing k] (κ : S → SiteKind)
  (D : TangleDiagram S) (ℓ : D.L) (φ : C.L ↪ {l : D.L // l ≠ ℓ})

open Classical in
/-- The Kirchhoff law for the legs that stay after a gluing: the diagrams glued after merging
`ℓ` into each of the legs of `D` that are not glued have classes with sum zero, where the
gluings that are not admissible count as zero. -/
theorem sum_of_glueInto_fuse_of_not_glued [Invertible (2 : k)] :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if ∀ l, (φ l).1 ≠ v.1 then
        (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
          TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0)
      else 0) = 0 := by
  rw [sum_of_glueInto_fuse C κ D ℓ φ (k := k) (fun v => ∀ l, (φ l).1 ≠ v) (fun v hv l => hv l)]
  by_cases h : C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _))
  · rw [dif_pos h]
    have hall := TangleSpace.sum_fuse_eq_zero (k := k) (κ := κ)
      (C.glueInto D (φ.trans (Function.Embedding.subtype _)) h)
      ⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩ Set.univ
      (fun _ _ _ _ => Set.mem_univ _)
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) hall
    rw [if_pos (Set.mem_univ _)]
    refine if_pos fun l hl => ?_
    obtain ⟨y, hy, hne⟩ := (matching_eq_self_iff (φ.trans (Function.Embedding.subtype _)) w.1.1).mp
      w.1.2
    have hg : gluedLeg (φ.trans (Function.Embedding.subtype _)) w.1 = y :=
      Sum.inr_injective ((inr_gluedLeg _ w.1).trans hy)
    exact hne ⟨l, hl.trans hg⟩
  · rw [dif_neg h]

open Classical in
/-- The Kirchhoff law for the glued legs: the diagrams glued after merging `ℓ` into each of the
legs of `D` to which a leg of `C` is glued have classes with sum zero, where the gluings that
are not admissible count as zero. -/
theorem sum_of_glueInto_fuse_of_glued [Invertible (2 : k)] :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if ∃ l, (φ l).1 = v.1 then
        (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
          TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0)
      else 0) = 0 := by
  have hall := sum_of_glueInto_fuse_eq_zero C κ D ℓ φ (k := k)
  have hnot := sum_of_glueInto_fuse_of_not_glued C κ D ℓ φ (k := k)
  have hsplit := Finset.sum_add_distrib (s := Finset.univ)
    (f := fun v : {v : D.L // v ≠ ℓ} =>
      if ∃ l, (φ l).1 = v.1 then
        (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
          TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0)
      else 0)
    (g := fun v : {v : D.L // v ≠ ℓ} =>
      if ∀ l, (φ l).1 ≠ v.1 then
        (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
          TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0)
      else 0)
  rw [hnot, add_zero] at hsplit
  rw [← hsplit]
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) hall
  by_cases hv : ∃ l, (φ l).1 = v.1
  · rw [if_pos hv, if_neg (fun h => by obtain ⟨l, hl⟩ := hv; exact h l hl), add_zero]
  · rw [if_neg hv, if_pos (fun l hl => hv ⟨l, hl⟩), zero_add]

open Classical in
/-- The Kirchhoff law for the glued legs, summed over the ways of gluing. Let each leg `l` of
`C` be glued to a leg of `D` at the site `A l`, and suppose that every such way of gluing uses
all the legs of `D` other than `ℓ` at these sites. Then the sum, over the legs `v` of `D` at
these sites, of the sums of all gluings into the diagram with `ℓ` merged into `v` is zero. -/
theorem sum_sum_of_glueInto_fuse_eq_zero [Invertible (2 : k)] (A : C.L → S)
    (hsurj : ∀ φ : C.L ↪ {l : D.L // l ≠ ℓ}, (∀ l, (φ l).1 ∈ D.legs (A l)) →
      ∀ v : {v : D.L // v ≠ ℓ}, (∃ l, v.1 ∈ D.legs (A l)) → ∃ l, (φ l).1 = v.1) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if ∃ l, v.1 ∈ D.legs (A l) then
        ∑ φ : C.L ↪ {l : D.L // l ≠ ℓ},
          (if ∀ l, (φ l).1 ∈ D.legs (A l) then
            (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
              TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0)
          else 0)
      else 0) = 0 := by
  have h1 : ∀ v : {v : D.L // v ≠ ℓ},
      (if ∃ l, v.1 ∈ D.legs (A l) then
        ∑ φ : C.L ↪ {l : D.L // l ≠ ℓ},
          (if ∀ l, (φ l).1 ∈ D.legs (A l) then
            (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
              TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0)
          else 0)
      else 0)
      = ∑ φ : C.L ↪ {l : D.L // l ≠ ℓ},
        (if ∀ l, (φ l).1 ∈ D.legs (A l) then
          (if ∃ l, (φ l).1 = v.1 then
            (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
              TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0)
          else 0)
        else 0) := by
    intro v
    by_cases hv : ∃ l, v.1 ∈ D.legs (A l)
    · rw [if_pos hv]
      refine Finset.sum_congr rfl fun φ _ => ?_
      by_cases hφ : ∀ l, (φ l).1 ∈ D.legs (A l)
      · rw [if_pos hφ, if_pos hφ, if_pos (hsurj φ hφ v hv)]
      · rw [if_neg hφ, if_neg hφ]
    · rw [if_neg hv]
      symm
      refine Finset.sum_eq_zero fun φ _ => ?_
      by_cases hφ : ∀ l, (φ l).1 ∈ D.legs (A l)
      · rw [if_pos hφ]
        refine if_neg ?_
        rintro ⟨l, hl⟩
        exact hv ⟨l, hl ▸ hφ l⟩
      · rw [if_neg hφ]
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
  refine Finset.sum_eq_zero fun φ _ => ?_
  by_cases hφ : ∀ l, (φ l).1 ∈ D.legs (A l)
  · refine Eq.trans (Finset.sum_congr rfl fun v _ => if_pos hφ) ?_
    exact sum_of_glueInto_fuse_of_glued C κ D ℓ φ
  · exact Finset.sum_eq_zero fun v _ => if_neg hφ

open Classical in
/-- Link relators under a gluing, summed over the ways of gluing. Let each leg `l` of `C` be
glued to a leg of `D` at the site `A l`, and let `p` be another colour. Then the sum, over the
legs `v` of `D` of colour `p`, of the sums of all gluings into the diagram with a free leg `ℓ`
merged into `v` lies in the span of the link relators at `p`: for each way of gluing it is the
link relator of `ℓ` at `p` in the glued diagram. -/
theorem sum_sum_of_glueInto_fuse_mem_linkRelators (A : C.L → S) {p t : S} (hp : ∀ l, A l ≠ p)
    (ht : κ t = SiteKind.asterisk ∨ κ t = SiteKind.circledAsterisk) (hℓ : ℓ ∈ D.legs t) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs p then
        ∑ φ : C.L ↪ {l : D.L // l ≠ ℓ},
          (if ∀ l, (φ l).1 ∈ D.legs (A l) then
            (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
              TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0)
          else 0)
      else 0) ∈ TangleSpace.linkRelators (k := k) κ p := by
  have h1 : ∀ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs p then
        ∑ φ : C.L ↪ {l : D.L // l ≠ ℓ},
          (if ∀ l, (φ l).1 ∈ D.legs (A l) then
            (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
              TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0)
          else 0)
      else 0)
      = ∑ φ : C.L ↪ {l : D.L // l ≠ ℓ},
        (if ∀ l, (φ l).1 ∈ D.legs (A l) then
          (if v.1 ∈ D.legs p then
            (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
              TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0)
          else 0)
        else 0) := by
    intro v
    by_cases hv : v.1 ∈ D.legs p
    · rw [if_pos hv]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [if_pos hv]
    · rw [if_neg hv]
      symm
      refine Finset.sum_eq_zero fun φ _ => ?_
      rw [if_neg hv, ite_self]
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
  refine Submodule.sum_mem _ fun φ _ => ?_
  by_cases hφ : ∀ l, (φ l).1 ∈ D.legs (A l)
  · rw [Finset.sum_congr rfl fun v _ => if_pos hφ,
      sum_of_glueInto_fuse C κ D ℓ φ (k := k) (fun v => v ∈ D.legs p)
        (fun v hv l e => D.legs_disjoint (A l) p (hp l) (e ▸ hφ l) hv)]
    by_cases h : C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _))
    · rw [dif_pos h]
      have hℓ' : (⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩ :
          (C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).L)
          ∈ (C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).legs t :=
        (mem_glueInto_legs _ h t _).mpr hℓ
      refine Submodule.subset_span ⟨C.glueInto D (φ.trans (Function.Embedding.subtype _)) h, t,
        ⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩, ht, hℓ', ?_⟩
      unfold TangleSpace.linkRelator
      exact Finset.sum_congr rfl fun w _ => if_congr (mem_glueInto_legs _ h p w.1).symm rfl rfl
    · rw [dif_neg h]
      exact Submodule.zero_mem _
  · rw [Finset.sum_eq_zero fun v _ => if_neg hφ]
    exact Submodule.zero_mem _

end TangleDiagram

end Jacobi

end
