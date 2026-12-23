import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.EndCollar
import Canon.Lemmas.FurtherNotions.RTDefect.StratumEuler

/-!
# Strata of a product with an interval

A function on the simplices of a complex that is constant on the strata with one label is determined
by its values on an end if the complex is the product of this end with an interval, and every such
function on the end extends.

## Main definitions

* `FurtherNotions.OrbifoldDatum.IsStratal`: the function is constant on the strata with one label.
* `FurtherNotions.OrbifoldDatum.IsCollar`: the complex is the product of an end with an interval.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex FurtherNotions.RTDefect

noncomputable section

universe u

namespace FurtherNotions.OrbifoldDatum

variable {n c d : ℕ} {L : Fin (n + 1) → Type u} {K : StratifiedComplex L c}
  {M : StratifiedComplex L d} {f : ℕ → ℕ} {x : Σ i, L i} {A : Type*} {F G : Finset ℕ → A}

/-- The function `F` on simplices is constant on the strata with the label `x`. -/
def IsStratal (K : StratifiedComplex L c) (x : Σ i, L i) (F : Finset ℕ → A) : Prop :=
  ∀ ⦃s t⦄, s ⊆ t → K.label s = some x → K.label t = some x → F s = F t

/-- The function takes one value on a connected set in the strata. -/
theorem IsStratal.apply_support_eq (hF : IsStratal K x F) {C : Set K.Space} (hC : IsPreconnected C)
    (hx : ∀ y ∈ C, K.labelAt y = some x) {a b : K.Space} (ha : a ∈ C) (hb : b ∈ C) :
    F (K.support a.1) = F (K.support b.1) := by
  suffices ∀ t, Relation.ReflTransGen (IsStratumStep K x) (K.support a.1) t →
      K.label t = some x ∧ F (K.support a.1) = F t from
    (this _ (reflTransGen_support hC hx ha hb)).2
  intro t ht
  induction ht with
  | refl => exact ⟨hx a ha, rfl⟩
  | tail _ hst ih =>
    refine ⟨hst.1, ih.2.trans ?_⟩
    rcases hst.2 with h | h
    exacts [hF h ih.1 hst.1, (hF h hst.1 ih.1).symm]

/-- The complex `K` is the product of `M` with an interval, and `f` embeds `M` at one height. -/
def IsCollar (K : StratifiedComplex L c) (M : StratifiedComplex L d) (f : ℕ → ℕ) : Prop :=
  ∃ (H : K.Space ≃ₜ M.Space × Set.Icc (0 : ℝ) 2) (τ : Set.Icc (0 : ℝ) 2),
    (∀ z, M.labelAt (H z).1 = K.labelAt z) ∧
      ∀ y : M.Space, K.support (H.symm (y, τ)).1 = (M.support y.1).image f

namespace IsCollar

variable (h : IsCollar K M f)
include h

/-- The projection to the end, on simplices. -/
theorem exists_apply_eq : ∃ H : K.Space ≃ₜ M.Space × Set.Icc (0 : ℝ) 2,
    (∀ z, M.labelAt (H z).1 = K.labelAt z) ∧ ∀ (x : Σ i, L i) (F : Finset ℕ → A),
      IsStratal K x F → ∀ z, K.labelAt z = some x →
        F (K.support z.1) = F ((M.support (H z).1.1).image f) := by
  obtain ⟨H, τ, hl, hτ⟩ := h
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 2) := Subtype.preconnectedSpace isPreconnected_Icc
  refine ⟨H, hl, fun x F hF z hz => ?_⟩
  rw [← hτ]
  refine hF.apply_support_eq (C := Set.range fun t => H.symm ((H z).1, t))
    (isPreconnected_range (by fun_prop)) ?_ ⟨(H z).2, H.symm_apply_apply z⟩ ⟨τ, rfl⟩
  rintro _ ⟨t, rfl⟩
  rw [← hl, H.apply_symm_apply, hl, hz]

/-- A function on the strata is determined by its values on the end. -/
theorem eq_of_forall_image (hF : IsStratal K x F) (hG : IsStratal K x G)
    (hFG : ∀ u, M.label u = some x → F (u.image f) = G (u.image f)) {s : Finset ℕ}
    (hs : K.label s = some x) : F s = G s := by
  obtain ⟨H, hl, hH⟩ := h.exists_apply_eq (A := A)
  obtain ⟨z, rfl⟩ := exists_support_eq (P := K) (mem_faces.2 (by rw [hs]; rfl))
  rw [hH x F hF z hs, hH x G hG z hs]
  exact hFG _ ((hl z).trans hs)

/-- A function on the strata of the end extends. -/
theorem exists_extension (hG : IsStratal M x G) :
    ∃ F : Finset ℕ → A, IsStratal K x F ∧ ∀ u, M.label u = some x → F (u.image f) = G u := by
  classical
  obtain ⟨H, τ, hl, hτ⟩ := h
  have key {z w : K.Space} (hzw : K.support z.1 ⊆ K.support w.1) (hz : K.labelAt z = some x)
      (hw : K.labelAt w = some x) : G (M.support (H z).1.1) = G (M.support (H w).1.1) := by
    obtain ⟨γ, hγ, rfl, rfl, h⟩ := exists_segment_of_support_subset hzw
    refine hG.apply_support_eq (C := Set.range fun t => (H (γ t)).1)
      (isPreconnected_range (by fun_prop)) ?_ ⟨0, rfl⟩ ⟨1, rfl⟩
    rintro _ ⟨t, rfl⟩
    rw [hl]
    by_cases ht : t = 0
    · rw [ht, hz]
    · exact (congrArg K.label (h t ht)).trans hw
  choose p hp using fun s : K.faces => exists_support_eq s.2
  let F (s : Finset ℕ) : A := if hs : s ∈ K.faces then G (M.support (H (p ⟨s, hs⟩)).1.1) else G ∅
  have hF {z : K.Space} (hz : K.labelAt z = some x) :
      F (K.support z.1) = G (M.support (H z).1.1) := by
    have hs : K.support z.1 ∈ K.faces := z.2.2.2.1
    refine (dif_pos hs).trans (key (hp ⟨_, hs⟩).subset ?_ hz)
    exact (congrArg K.label (hp ⟨_, hs⟩)).trans hz
  refine ⟨F, fun s t hst hs ht => ?_, fun u hu => ?_⟩
  · obtain ⟨z, rfl⟩ := exists_support_eq (P := K) (mem_faces.2 (by rw [hs]; rfl))
    obtain ⟨w, rfl⟩ := exists_support_eq (P := K) (mem_faces.2 (by rw [ht]; rfl))
    rw [hF hs, hF ht, key hst hs ht]
  · obtain ⟨y, rfl⟩ := exists_support_eq (P := M) (mem_faces.2 (by rw [hu]; rfl))
    have h1 := H.apply_symm_apply (y, τ)
    rw [← hτ, hF ((hl _).symm.trans (by rw [h1]; exact hu)), h1]

/-- The end has the labels of the complex. -/
theorem label_image {u : Finset ℕ} (hu : u ∈ M.faces) : K.label (u.image f) = M.label u := by
  obtain ⟨H, τ, hl, hτ⟩ := h
  obtain ⟨y, rfl⟩ := exists_support_eq (P := M) hu
  have h1 := hl (H.symm (y, τ))
  rw [H.apply_symm_apply] at h1
  rw [← hτ]
  exact h1.symm

/-- A function `κ` on cells that agrees where two of them meet in a stratum is determined by its
values at the end. -/
theorem apply_eq_of_cells (hF : IsStratal K x F) {T : Type*} {cell : T → Finset ℕ} {κ : T → A}
    (hpure : ∀ s, K.label s = some x → ∃ t, s ⊆ cell t)
    (hκ : ∀ s t t', K.label s = some x → s ⊆ cell t → s ⊆ cell t' → κ t = κ t')
    (hend : ∀ u, M.label u = some x → ∃ t, u.image f ⊆ cell t ∧ κ t = F (u.image f)) {t : T}
    (ht : K.label (cell t) = some x) : κ t = F (cell t) := by
  classical
  choose c hc using hpure
  let G (s : Finset ℕ) : A := if hs : K.label s = some x then κ (c s hs) else F s
  have hG {s} (hs : K.label s = some x) {t} (hst : s ⊆ cell t) : G s = κ t :=
    (dif_pos hs).trans (hκ s _ _ hs (hc s hs) hst)
  rw [← hG ht subset_rfl]
  refine h.eq_of_forall_image (fun s t hst hs ht => ?_) hF (fun u hu => ?_) ht
  · rw [hG hs (hst.trans (hc t ht)), hG ht (hc t ht)]
  · obtain ⟨t, htu, hκt⟩ := hend u hu
    rw [hG ((h.label_image (mem_faces.2 (by rw [hu]; rfl))).trans hu) htu, hκt]

/-- The simplices on which a function on the strata has a property have the same alternating count
in the end. -/
theorem sum_eq (hF : IsStratal K x F) (p : A → Prop) {S T : Finset (Finset ℕ)}
    (hS : ∀ s, s ∈ S ↔ K.label s = some x ∧ p (F s))
    (hT : ∀ u, u ∈ T ↔ M.label u = some x ∧ p (F (u.image f))) :
    ∑ s ∈ S, (-1 : ℤ) ^ (s.card + 1) = ∑ u ∈ T, (-1 : ℤ) ^ (u.card + 1) := by
  obtain ⟨H, hl, hH⟩ := h.exists_apply_eq (A := A)
  have : ContractibleSpace (Set.Icc (0 : ℝ) 2) :=
    (convex_Icc (0 : ℝ) 2).contractibleSpace ⟨0, by norm_num⟩
  refine sum_eq_of_homeomorph_prod H (fun s hs => mem_faces.2 (by rw [((hS s).1 hs).1]; rfl))
    (fun u hu => mem_faces.2 (by rw [((hT u).1 hu).1]; rfl)) fun z => ?_
  rw [hS, hT]
  have h1 : M.label (M.support (H z).1.1) = K.label (K.support z.1) := hl z
  rw [h1]
  exact and_congr_right fun hz => by rw [hH x F hF z hz]

end IsCollar

end FurtherNotions.OrbifoldDatum
