/-
Labels as tensor products over the innermost blobs.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.Cuts
import Canon.Lemmas.FurtherProofs.BlobGluing.TensorSlices

/-!
# Labels and innermost blobs

A field that splits along a finite set of blobs can be changed independently on the innermost ones.
So the labels of this set of blobs, for fields that agree outside the innermost blobs, are the
tensor product of the local relations on the innermost blobs.

## Main definitions

* `FurtherProofs.BlobGluing.Cuts.IsTwigs`: an enumeration of the innermost blobs.

## Main results

* `FurtherProofs.BlobGluing.Cuts.exists_fill`: independent changes on the innermost blobs.
* `FurtherProofs.BlobGluing.Cuts.range_fill`: labels as tensor products.
-/

noncomputable section

namespace FurtherProofs.BlobGluing.Cuts

open Finsupp Function

variable {K γ F : Type*} [Field K] [DecidableEq γ] {C : Cuts K γ F} {Q : Finset γ} {x : F}

theorem isCut_pair (hx : C.IsCut Q x) {s t : γ} (hs : s ∈ Q) (ht : t ∈ Q) : C.IsCut {s, t} x :=
  C.isCut_mono (Finset.insert_subset hs (Finset.singleton_subset_iff.2 ht)) hx

theorem isCut_singleton (hx : C.IsCut Q x) {t : γ} (ht : t ∈ Q) : C.IsCut {t} x :=
  C.isCut_mono (Finset.singleton_subset_iff.2 ht) hx

variable {τ : Type*} {j : τ → γ}

/-- The blobs `j t` are the innermost blobs of `Q`. -/
structure IsTwigs (C : Cuts K γ F) (Q : Finset γ) (j : τ → γ) : Prop where
  injective : Injective j
  mem : ∀ t, j t ∈ Q
  not_inside : ∀ t, ∀ q ∈ Q, ¬C.inside q (j t)
  exists_eq : ∀ t ∈ Q, (∀ q ∈ Q, ¬C.inside q t) → ∃ s, j s = t

/-- The fields on a blob with the boundary value of `x`. -/
abbrev Inner (C : Cuts K γ F) (x : F) (t : γ) : Type := {a // C.bd t a = C.bd t (C.res t x)}

/-- The relations on the fields on a blob with the boundary value of `x`. -/
def innerRel (C : Cuts K γ F) (x : F) (t : γ) : Submodule K (C.Inner x t →₀ K) :=
  (C.rel t (C.bd t (C.res t x))).comap (lmapDomain K K Subtype.val)

namespace IsTwigs

variable (hj : C.IsTwigs Q j)
include hj

/-- Every blob contains an innermost one or is one. -/
theorem exists_inside {q : γ} (hq : q ∈ Q) : ∃ t, j t = q ∨ C.inside (j t) q := by
  classical
  have := C.order
  obtain ⟨⟨t, ht⟩, -, hmin⟩ := ({t ∈ Q | t = q ∨ C.inside t q}.finite_toSet.wellFoundedOn
    (r := C.inside)).has_min Set.univ ⟨⟨q, by simp [hq]⟩, trivial⟩
  obtain ⟨htQ, ht'⟩ := Finset.mem_filter.1 ht
  obtain ⟨s, rfl⟩ := hj.exists_eq t htQ fun r hr hrt => hmin ⟨r, Finset.mem_coe.2
    (Finset.mem_filter.2 ⟨hr, .inr (ht'.elim (fun h => h ▸ hrt) (_root_.trans hrt))⟩)⟩ trivial hrt
  exact ⟨s, ht'⟩

/-- Nullness has to be checked at the innermost blobs only. -/
theorem mem_labels_iff {S : Set F} {u : F →₀ K} :
    u ∈ C.labels S Q ↔ (∀ x ∈ u.support, x ∈ S ∧ C.IsCut Q x) ∧ ∀ t, u ∈ C.null (j t) := by
  rw [mem_labels]
  refine and_congr_right fun hu => ⟨fun h t => h _ (hj.mem t), fun h q hq => ?_⟩
  obtain ⟨t, rfl | htq⟩ := hj.exists_inside hq
  · exact h t
  · exact null_le_null htq (fun y hy => isCut_pair (hu y hy).2 (hj.mem t) hq) (h t)

/-- Different innermost blobs are disjoint. -/
theorem disjoint {s t : τ} (hst : s ≠ t) :
    ¬C.inside (j s) (j t) ∧ ¬C.inside (j t) (j s) ∧ j s ≠ j t :=
  ⟨hj.not_inside t _ (hj.mem s), hj.not_inside s _ (hj.mem t), fun h => hst (hj.injective h)⟩

/-- **Independent changes on the innermost blobs.** -/
theorem exists_fill [Finite τ] (hx : C.IsCut Q x) :
    ∃ f : (∀ t, C.Inner x (j t)) → F, (∀ e, C.IsCut Q (f e)) ∧
      (∀ e t, C.res (j t) (f e) = e t) ∧ f (fun t => ⟨C.res (j t) x, rfl⟩) = x ∧
        ∀ t e e', (∀ s ≠ t, e s = e' s) → C.out (j t) (f e) = C.out (j t) (f e') := by
  classical
  have := Fintype.ofFinite τ
  suffices h : ∀ A : Finset τ, ∃ f : (∀ t, C.Inner x (j t)) → F,
      (∀ e, C.IsCut Q (f e)) ∧ (∀ e, ∀ t ∈ A, C.res (j t) (f e) = e t) ∧
        (∀ e, ∀ t ∉ A, C.res (j t) (f e) = C.res (j t) x) ∧
          f (fun t => ⟨C.res (j t) x, rfl⟩) = x ∧ ∀ t e e', (∀ s ∈ A, s ≠ t → e s = e' s) →
            C.out (j t) (f e) = C.out (j t) (f e') by
    obtain ⟨f, h1, h2, -, h3, h4⟩ := h Finset.univ
    exact ⟨f, h1, fun e t => h2 e t (Finset.mem_univ t), h3,
      fun t e e' h => h4 t e e' fun s _ => h s⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => x, fun _ => hx, by simp, fun _ _ _ => rfl, rfl, fun _ _ _ _ => rfl⟩
  | insert r A hrA ih =>
    obtain ⟨f, h1, h2, h3, h4, h5⟩ := ih
    have hr := hj.mem r
    have hex : ∀ e, ∃ y, C.IsCut Q y ∧ C.res (j r) y = e r ∧ C.out (j r) y = C.out (j r) (f e) :=
      fun e => C.exists_exchange (h1 e) hr (hj.not_inside r)
        ((e r).2.trans (congrArg _ (h3 e r hrA).symm))
    choose g hg hres hout using hex
    have hresne : ∀ e t, t ≠ r → C.res (j t) (g e) = C.res (j t) (f e) := fun e t ht => by
      obtain ⟨h6, h7, h8⟩ := hj.disjoint ht.symm
      exact C.res_of_disjoint h6 h7 h8 (isCut_pair (hg e) hr (hj.mem t))
        (isCut_pair (h1 e) hr (hj.mem t)) (hout e)
    refine ⟨g, hg, fun e t ht => ?_, fun e t ht => ?_, ?_, fun t e e' h => ?_⟩
    · rcases Finset.mem_insert.1 ht with rfl | htA
      · exact hres e
      · rw [hresne e t fun h => hrA (h ▸ htA), h2 e t htA]
    · rw [Finset.mem_insert, not_or] at ht
      rw [hresne e t ht.1, h3 e t ht.2]
    · have := hout fun t => ⟨C.res (j t) x, rfl⟩
      rw [h4] at this
      exact C.eq_of_parts (isCut_singleton (hg _) hr) (isCut_singleton hx hr) (hres _) this
    · rcases eq_or_ne t r with rfl | ht
      · rw [hout, hout]
        exact h5 t e e' fun s hs => h s (Finset.mem_insert_of_mem hs)
      · obtain ⟨h6, h7, h8⟩ := hj.disjoint ht
        refine C.out_of_disjoint h6 h7 h8 (isCut_pair (h1 e) (hj.mem t) hr)
          (isCut_pair (h1 e') (hj.mem t) hr) (isCut_pair (hg e) (hj.mem t) hr)
          (isCut_pair (hg e') (hj.mem t) hr) (hout e).symm (hout e').symm ?_
          (h5 t e e' fun s hs => h s (Finset.mem_insert_of_mem hs))
        rw [hres, hres, h r (Finset.mem_insert_self r A) ht.symm]

variable {f : (∀ t, C.Inner x (j t)) → F} (hcut : ∀ e, C.IsCut Q (f e))
  (hres : ∀ e t, C.res (j t) (f e) = e t)
  (hout : ∀ t e e', (∀ s ≠ t, e s = e' s) → C.out (j t) (f e) = C.out (j t) (f e'))
include hcut hres hout

theorem out_fill_iff (t : τ) (e e' : ∀ t, C.Inner x (j t)) :
    C.out (j t) (f e) = C.out (j t) (f e') ↔ ∀ s ≠ t, e s = e' s := by
  refine ⟨fun h s hs => Subtype.ext ?_, hout t e e'⟩
  obtain ⟨h1, h2, h3⟩ := hj.disjoint hs.symm
  rw [← hres, ← hres]
  exact C.res_of_disjoint h1 h2 h3 (isCut_pair (hcut e) (hj.mem t) (hj.mem s))
    (isCut_pair (hcut e') (hj.mem t) (hj.mem s)) h

variable [DecidableEq τ]

theorem innerPart_fill (t : τ) (e : ∀ t, C.Inner x (j t)) (w : (∀ t, C.Inner x (j t)) →₀ K) :
    innerPart (C.res (j t)) (C.out (j t)) (C.out (j t) (f e)) (w.mapDomain f) =
      (slice t e w).mapDomain Subtype.val := by
  classical
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [mapDomain_add, map_add, hv, hw]
  | single e' r =>
    rw [mapDomain_single, innerPart, linearCombination_single, hres,
      hj.out_fill_iff hcut hres hout, slice_single]
    split_ifs
    · rw [smul_single_one, mapDomain_single]
    · rw [smul_zero, mapDomain_zero]

theorem mapDomain_fill_mem_labels {S : Set F} (hS : ∀ e, f e ∈ S)
    {w : (∀ t, C.Inner x (j t)) →₀ K} :
    w.mapDomain f ∈ C.labels S Q ↔ ∀ t e, slice t e w ∈ C.innerRel x (j t) := by
  classical
  have hsub : ∀ y ∈ (w.mapDomain f).support, ∃ e, f e = y := fun y hy => by
    obtain ⟨e, -, he⟩ := Finset.mem_image.1 (mapDomain_support hy)
    exact ⟨e, he⟩
  have hb : ∀ t e, C.bd (j t) (C.res (j t) (f e)) = C.bd (j t) (C.res (j t) x) := fun t e =>
    (congrArg _ (hres e t)).trans (e t).2
  rw [hj.mem_labels_iff]
  constructor
  · intro h t e
    have := h.2 t (f e) (isCut_singleton (hcut e) (hj.mem t))
    rwa [hj.innerPart_fill hcut hres hout, hb] at this
  · intro h
    refine ⟨fun y hy => ?_, fun t => (mem_null_iff_support fun y hy => ?_).2 fun y hy => ?_⟩
    all_goals obtain ⟨e, rfl⟩ := hsub y hy
    · exact ⟨hS e, hcut e⟩
    · exact isCut_singleton (hcut e) (hj.mem t)
    · rw [hj.innerPart_fill hcut hres hout, hb]
      exact h t e

/-- **Labels as tensor products.** The labels of `Q` that are combinations of fields that agree with
`x` outside the innermost blobs are the tensor product of the local relations on these blobs. -/
theorem range_fill [Fintype τ] {S : Set F} (hS : ∀ e, f e ∈ S) :
    LinearMap.range (lmapDomain K K f ∘ₗ productCombination.toLinearMap ∘ₗ
      PiTensorProduct.mapIncl fun t => C.innerRel x (j t)) =
        C.labels S Q ⊓ supported K K (Set.range f) := by
  classical
  have hinj : Injective f := fun e e' h => funext fun t => Subtype.ext (by
    rw [← hres, ← hres, h])
  ext u
  rw [LinearMap.range_comp, Submodule.mem_map, Submodule.mem_inf]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(hj.mapDomain_fill_mem_labels hcut hres hout hS).2
      ((mem_range_productCombination _).1 hw), fun y hy => ?_⟩
    obtain ⟨e, -, he⟩ := Finset.mem_image.1 (mapDomain_support hy)
    exact ⟨e, he⟩
  · rintro ⟨hu, hf⟩
    have h := mapDomain_comapDomain f hinj u hf
    rw [← h] at hu
    exact ⟨_, (mem_range_productCombination _).2
      ((hj.mapDomain_fill_mem_labels hcut hres hout hS).1 hu), h⟩

end IsTwigs

end FurtherProofs.BlobGluing.Cuts

end
