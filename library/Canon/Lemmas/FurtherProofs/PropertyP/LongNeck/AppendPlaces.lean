/-
Insertions at the places of the union of two halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Number
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Reindex
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.InsertionImage

/-!
# The places of a union

Let two pieces be identified with parts of a third one, and let insertions on both of them be at
given places.  If their regions are disjoint in the third piece, then the images of the insertions
are at the images of the places.

## Main definitions and results

* `FurtherProofs.PropertyP.appendIndex`: the indices of two lists together.
* `FurtherProofs.PropertyP.Insertions.IsAt.append`: the places of a union.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Index

variable {α β γ : Type*} {l : List α} {m : List β} {n : List γ}

/-- The indices of two lists together. -/
def appendIndex (h : n.length = l.length + m.length) : Fin n.length ≃ Fin l.length ⊕ Fin m.length :=
  (finCongr h).trans finSumFinEquiv.symm

theorem appendIndex_eq_inl_iff {h : n.length = l.length + m.length} {a : Fin n.length}
    {b : Fin l.length} : appendIndex h a = .inl b ↔ (a : ℕ) = b := by
  rw [appendIndex, Equiv.trans_apply, Equiv.symm_apply_eq, finSumFinEquiv_apply_left, Fin.ext_iff]
  rfl

theorem appendIndex_eq_inr_iff {h : n.length = l.length + m.length} {a : Fin n.length}
    {b : Fin m.length} : appendIndex h a = .inr b ↔ (a : ℕ) = l.length + b := by
  rw [appendIndex, Equiv.trans_apply, Equiv.symm_apply_eq, finSumFinEquiv_apply_right, Fin.ext_iff]
  rfl

end Index

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {L R X : Piece G q} {κ : Type}

/-- An insertion with the region `U`, the domain `D` and the function `v` is at the place `p`. -/
private structure IsOneAt (p : Place X) (U D : Set X) (v : X → ℂ) : Prop where
  smul_mem_region (g : G) {x : X} : x ∈ U → g • x ∈ U
  smul_mem_domain (g : G) {x : X} : x ∈ D → g • x ∈ D
  domain_subset : D ⊆ p.region
  zeros_subset : p.zeros ⊆ D
  apply_smul (g : G) {x : X} : x ∈ D → v (g • x) = v x
  isCompact : IsCompact {z : ℝ × X | z.1 ∈ Icc 0 1 ∧ z.2 ∈ D ∧
    (1 - z.1) • p.toFun z.2 + z.1 • v z.2 = 0}

/-- The image of an insertion is at the image of the place. -/
private theorem IsOneAt.image {i : OpenPartialHomeomorph L X}
    (hi : ∀ (g : G), ∀ x ∈ i.source, i (g • x) = g • i x) {p : Place L} {p' : Place X}
    (hp : p.IsImage i p') {U D : Set L} {v : L → ℂ} {v' : X → ℂ} (h : IsOneAt p U D v)
    (hD : D ⊆ U) (hU : U ⊆ i.source) (hv : ∀ x ∈ U, v' (i x) = v x) :
    IsOneAt p' (i '' U) (i '' D) v' where
  smul_mem_region := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨g • x, h.smul_mem_region g hx, hi g x (hU hx)⟩
  smul_mem_domain := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨g • x, h.smul_mem_domain g hx, hi g x (hU (hD hx))⟩
  domain_subset := by
    rw [hp.region_eq]
    exact image_mono h.domain_subset
  zeros_subset := by
    rintro _ ⟨hy, hy0⟩
    rw [hp.region_eq] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, h.zeros_subset ⟨hx, by rwa [hp.apply_eq x hx] at hy0⟩, rfl⟩
  apply_smul := by
    rintro g _ ⟨x, hx, rfl⟩
    rw [← hi g x (hU (hD hx)), hv _ (hD (h.smul_mem_domain g hx)), hv _ (hD hx), h.apply_smul g hx]
  isCompact := by
    convert h.isCompact.image_of_continuousOn (f := Prod.map id i) ?_ using 1
    · ext ⟨t, y⟩
      constructor
      · rintro ⟨ht, ⟨x, hx, rfl⟩, h0⟩
        refine ⟨(t, x), ⟨ht, hx, ?_⟩, rfl⟩
        rwa [hp.apply_eq x (h.domain_subset hx), hv _ (hD hx)] at h0
      · rintro ⟨⟨t, x⟩, ⟨ht, hx, h0⟩, ⟨⟩⟩
        refine ⟨ht, ⟨x, hx, rfl⟩, ?_⟩
        rwa [id, hp.apply_eq x (h.domain_subset hx), hv _ (hD hx)]
    · exact continuousOn_id.prodMap (i.continuousOn.mono (hD.trans hU)) |>.mono
        fun z hz => ⟨mem_univ _, hz.2.1⟩

private theorem Insertions.IsAt.isOneAt {l : List (Place X)}
    {C : Insertions X.frame G (Fin l.length) κ ℂ} (h : C.IsAt l) (a : Fin l.length) :
    IsOneAt (l.get a) (C.region a) (C.domain a) (C.place a) :=
  ⟨h.smul_mem_region a, h.smul_mem_domain a, h.domain_subset a, h.zeros_subset a, h.apply_smul a,
    h.isCompact a⟩

/-- Sets which are disjoint in a part are disjoint. -/
private theorem disjoint_image_sdiff {i : OpenPartialHomeomorph L X} {U D U' D' : Set L}
    (hU : U ⊆ i.source) (hU' : U' ⊆ i.source) (h : Disjoint (U \ D) (U' \ D')) :
    Disjoint (i '' U \ i '' D) (i '' U' \ i '' D') := by
  rw [disjoint_left] at h ⊢
  rintro _ ⟨⟨x, hx, rfl⟩, hxD⟩ ⟨⟨y, hy, hyx⟩, hyD⟩
  obtain rfl := i.injOn (hU' hy) (hU hx) hyx
  exact h ⟨hx, fun h => hxD ⟨y, h, rfl⟩⟩ ⟨hy, fun h => hyD ⟨y, h, rfl⟩⟩

/-- **The places of a union.** -/
theorem Insertions.IsAt.append {i : OpenPartialHomeomorph L X} {k : OpenPartialHomeomorph R X}
    (hi : ∀ (g : G), ∀ x ∈ i.source, i (g • x) = g • i x)
    (hk : ∀ (g : G), ∀ x ∈ k.source, k (g • x) = g • k x)
    {l : List (Place L)} {m : List (Place R)} {l' m' : List (Place X)}
    (hl : List.Forall₂ (Place.IsImage i) l l') (hm : List.Forall₂ (Place.IsImage k) m m')
    {C₁ : Insertions L.frame G (Fin l.length) κ ℂ} {C₂ : Insertions R.frame G (Fin m.length) κ ℂ}
    {C : Insertions X.frame G (Fin l.length ⊕ Fin m.length) κ ℂ}
    (h₁ : C₁.IsAt l) (h₂ : C₂.IsAt m) (hC₁ : C₁.IsImage i .inl C) (hC₂ : C₂.IsImage k .inr C)
    (hd₁ : ∀ a, C₁.domain a ⊆ C₁.region a) (hd₂ : ∀ a, C₂.domain a ⊆ C₂.region a)
    (hr₁ : ∀ a, C₁.region a ⊆ i.source) (hr₂ : ∀ a, C₂.region a ⊆ k.source)
    (hr : ∀ a b, Disjoint (i '' C₁.region a) (k '' C₂.region b))
    (h : (l' ++ m').length = l.length + m.length) :
    (C.reindex (appendIndex h)).IsAt (l' ++ m') := by
  obtain ⟨hll, hl⟩ := List.forall₂_iff_get.1 hl
  obtain ⟨hmm, hm⟩ := List.forall₂_iff_get.1 hm
  have hone : ∀ a, IsOneAt ((l' ++ m').get a) (C.region (appendIndex h a))
      (C.domain (appendIndex h a)) (C.place (appendIndex h a)) := fun a => by
    rcases hσ : appendIndex h a with b | b
    · have hab := appendIndex_eq_inl_iff.1 hσ
      have hget : (l' ++ m').get a = l'.get ⟨b, hll ▸ b.2⟩ := by
        simp only [List.get_eq_getElem, hab]
        exact List.getElem_append_left _
      rw [hget, hC₁.region_eq, hC₁.domain_eq]
      exact (h₁.isOneAt b).image hi (hl b _ _) (hd₁ b) (hr₁ b) fun x hx => hC₁.place_eq b hx
    · have hab := appendIndex_eq_inr_iff.1 hσ
      have hget : (l' ++ m').get a = m'.get ⟨b, hmm ▸ b.2⟩ := by
        simp [hab, hll]
      rw [hget, hC₂.region_eq, hC₂.domain_eq]
      exact (h₂.isOneAt b).image hk (hm b _ _) (hd₂ b) (hr₂ b) fun x hx => hC₂.place_eq b hx
  have hdis : ∀ s s', s ≠ s' → Disjoint (C.domain s) (C.domain s') ∧
      Disjoint (C.region s \ C.domain s) (C.region s' \ C.domain s') := by
    have hlr := fun a b => And.intro ((hr a b).mono (image_mono (hd₁ a)) (image_mono (hd₂ b)))
      ((hr a b).mono (sdiff_subset (t := i '' C₁.domain a)) (sdiff_subset (t := k '' C₂.domain b)))
    rintro (a | a) (b | b) hab <;> simp only [hC₁.domain_eq, hC₁.region_eq, hC₂.domain_eq,
      hC₂.region_eq]
    · have hab' : a ≠ b := fun h => hab (congrArg _ h)
      exact ⟨(h₁.disjoint_domain hab').image i.injOn ((hd₁ a).trans (hr₁ a))
        ((hd₁ b).trans (hr₁ b)), disjoint_image_sdiff (hr₁ a) (hr₁ b) (h₁.disjoint_region hab')⟩
    · exact hlr a b
    · exact ⟨(hlr b a).1.symm, (hlr b a).2.symm⟩
    · have hab' : a ≠ b := fun h => hab (congrArg _ h)
      exact ⟨(h₂.disjoint_domain hab').image k.injOn ((hd₂ a).trans (hr₂ a))
        ((hd₂ b).trans (hr₂ b)), disjoint_image_sdiff (hr₂ a) (hr₂ b) (h₂.disjoint_region hab')⟩
  exact {
    smul_mem_region a := (hone a).smul_mem_region
    smul_mem_domain a := (hone a).smul_mem_domain
    domain_subset a := (hone a).domain_subset
    zeros_subset a := (hone a).zeros_subset
    apply_smul a := (hone a).apply_smul
    isCompact a := (hone a).isCompact
    disjoint_domain hab := (hdis _ _ ((appendIndex h).injective.ne hab)).1
    disjoint_region hab := (hdis _ _ ((appendIndex h).injective.ne hab)).2 }

end FurtherProofs.PropertyP
