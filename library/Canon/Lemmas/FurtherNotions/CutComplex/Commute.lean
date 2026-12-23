/-
Exchanges of cuts that do not meet.
-/
import Canon.Lemmas.Combinatorics.WalkHomotopy.Cube
import Canon.Lemmas.FurtherNotions.CutComplex.BoundedSurface
import Canon.Lemmas.FurtherNotions.CutComplex.Moves

/-!
# Exchanges of cuts that do not meet

A cut is exchanged for another one inside a torus with one hole.  On a connected surface this torus
can be taken off all cuts that miss the two, and these may be added or exchanged before or after.

## Main results

* `FurtherNotions.CutComplex.exchange_insert`: an exchange and the addition of a cut commute.
* `FurtherNotions.CutComplex.exchange_exchange`: two exchanges of cuts that do not meet commute.
* `FurtherNotions.CutComplex.exchange_triangle`: three cuts in a torus with one hole.
-/

open Set
open scoped Manifold ContDiff

namespace FurtherNotions.CutComplex

open Surface SimpleGraph Supplements.CutComplex
open Surface.ESurface.CutSystem (mk)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {D : Set (Set S)} {c d e f U : Set S} {g n : ℕ}

omit [IsManifold I ∞ S] in
/-- A torus with `k` holes that is bounded by some cuts of a family and misses the other cuts. -/
theorem isHoledTorus_of_closure {k : ℕ} (hU : IsOpen U) (hT : IsOfType U 1 0 k)
    (hcl : closure U ⊆ U ∪ ⋃₀ D) (hd : Disjoint U (I.boundary S ∪ ⋃₀ D)) :
    IsHoledTorus I D U k :=
  ⟨isCutComponent_of_closure hU (isConnected_iff_connectedSpace.2 hT.connectedSpace) hcl hd, hT⟩

omit [IsManifold I ∞ S] in
/-- A torus with one hole that is bounded by one cut of a family and misses all cuts. -/
theorem _root_.Supplements.CutComplex.isHoledTorus_of_mem (hU : IsOpen U) (hT : IsOfType U 1 0 1)
    (hcl : closure U = U ∪ f) (hf : f ∈ D) (hb : Disjoint U (I.boundary S))
    (hd : ∀ x ∈ D, Disjoint U x) : IsHoledTorus I D U 1 :=
  ⟨isCutComponent_of_mem hU (isConnected_iff_connectedSpace.2 hT.connectedSpace) hcl hf hb hd, hT⟩

/-- An open set bounded by one cut lies apart from the cuts that miss its closure. -/
theorem separates_of_closure {A B : Set (Set S)} (hU : IsOpen U) (hcl : closure U = U ∪ f)
    (hf : Disjoint f U) (hD : IsClosed (⋃₀ D)) (hUD : Disjoint U (⋃₀ D)) (hA : ⋃₀ A ⊆ U)
    (hB : Disjoint (⋃₀ B) (closure U ∪ ⋃₀ D)) : Separates (insert f D) A B := by
  refine ⟨U, (closure U ∪ ⋃₀ D)ᶜ, hU, (isClosed_closure.union hD).isOpen_compl,
    disjoint_compl_right.mono_left (subset_closure.trans subset_union_left), ?_, hA,
    subset_compl_iff_disjoint_right.2 hB⟩
  rw [sUnion_insert, hcl]
  ext x
  have h1 : x ∈ f → x ∉ U := fun h => disjoint_left.1 hf h
  have h2 : x ∈ U → x ∉ ⋃₀ D := fun h => disjoint_left.1 hUD h
  simp only [mem_union, mem_compl_iff]
  tauto

/-- Every exchange of a cut for a curve that crosses it once is a generalised S̄-move. -/
theorem _root_.Supplements.CutComplex.exists_isEnclosedBy (hS : IsOfType S g n 0)
    (hcd : CrossOnce c d) (hc : X.IsCutSystem (insert c D)) (hd : X.IsCutSystem (insert d D)) :
    ∃ f, IsEnclosedBy I D c d f ∧ ∀ x ∈ ({c, d} : Set (Set S)),
      f ∉ insert x D ∧ X.IsCutSystem (insert f (insert x D)) := by
  obtain ⟨U, f, hU, hT, hcU, hfU, h⟩ := exists_enclosing hS hcd hc hd
  exact ⟨f, ⟨hcd, U, ⟨union_singleton ▸ hU, hT⟩, hfU, hcU⟩, h⟩

/-- In a torus with one hole an exchange commutes with the addition of a cut outside. -/
theorem _root_.Supplements.CutComplex.exchange_insert_of_torus {C₀ C₁ C₂ C₃ : Set (Set S)}
    {h₀ : X.IsCutSystem C₀} {h₁ : X.IsCutSystem C₁} {h₂ : X.IsCutSystem C₂} {h₃ : X.IsCutSystem C₃}
    (hs : Separates D {c, d} {e}) (hT : IsHoledTorus I D U 1) (hT' : IsHoledTorus I (insert e D) U 1)
    (hcU : c ∪ d ⊆ U) (hcd : CrossOnce c d) (e₀ : C₀ = insert c D) (e₁ : C₁ = insert d D)
    (e₂ : C₂ = insert e C₁) (e₃ : C₃ = insert e C₀) (a₀ : (fullComplex X).Adj (mk C₀ h₀) (mk C₁ h₁))
    (a₁ : (fullComplex X).Adj (mk C₁ h₁) (mk C₂ h₂))
    (a₂ : (fullComplex X).Adj (mk C₀ h₀) (mk C₃ h₃))
    (a₃ : (fullComplex X).Adj (mk C₃ h₃) (mk C₂ h₂)) :
    WalkHomotopic (fullComplex X).cells (.cons a₀ (.cons a₁ .nil)) (.cons a₂ (.cons a₃ .nil)) := by
  subst e₀ e₁ e₂ e₃
  rw [union_comm] at hcU
  exact (commute_homotopic (D := D) (A := {d}) (A' := {c}) (B := {e}) (B' := ∅)
    (by rwa [singleton_union, union_empty, pair_comm]) (by simp) (by simp) (by simp) (by simp)
    (isMove_exchange hT' hcU hcd.symm (insert_comm ..) (insert_comm ..)) (isMove_remove rfl)
    (isMove_remove rfl) (isMove_exchange hT hcU hcd.symm rfl rfl) a₃.symm a₂.symm a₁.symm
    a₀.symm).reverse.symm

/-- A cut that misses two others may be added before or after these are exchanged. -/
theorem exchange_insert (hS : IsOfType S g n 0) {C₀ C₁ C₀' C₁' : Set (Set S)}
    {h₀ : X.IsCutSystem C₀} {h₁ : X.IsCutSystem C₁} {h₀' : X.IsCutSystem C₀'}
    {h₁' : X.IsCutSystem C₁'} (hcd : CrossOnce c d) (e₀ : C₀ = insert c D) (e₁ : C₁ = insert d D)
    (e₀' : C₀' = insert e C₀) (e₁' : C₁' = insert e C₁)
    (m : (fullComplex X).Adj (mk C₀ h₀) (mk C₁ h₁))
    (m' : (fullComplex X).Adj (mk C₀' h₀') (mk C₁' h₁'))
    (i : (fullComplex X).Adj (mk C₀ h₀) (mk C₀' h₀'))
    (j : (fullComplex X).Adj (mk C₁ h₁) (mk C₁' h₁')) :
    WalkHomotopic (fullComplex X).cells (.cons m (.cons j .nil)) (.cons i (.cons m' .nil)) := by
  subst e₀ e₁ e₀' e₁'
  have hcD : c ∉ D := notMem_of_crossOnce h₁ hcd
  have hdD : d ∉ D := notMem_of_crossOnce h₀ hcd.symm
  have hec : e ∉ insert c D := fun h => i.ne (by congr 1; exact (insert_eq_of_mem h).symm)
  have hed : e ∉ insert d D := fun h => j.ne (by congr 1; exact (insert_eq_of_mem h).symm)
  have hcd' : ∀ x ∈ insert e D, Disjoint (c ∪ d) x := fun x hx =>
    (h₀'.pairwise_disjoint (by grind) (by grind) fun h => by grind).union_left
      (h₁'.pairwise_disjoint (by grind) (by grind) fun h => by grind)
  obtain ⟨U, f, hf, hU, hT, hcU, hcl, hfU, hUb, hK⟩ := exists_torus hS hcd h₀ h₁ (mem_insert c D)
    (mem_insert d D) (isClosed_sUnion h₀' (insert_subset_insert (subset_insert c D)))
    (disjoint_sUnion_right.2 hcd')
  have hfc : f ⊆ closure U := hcl ▸ subset_union_right
  have hfx : ∀ x ∈ insert c (insert d (insert e D)), Disjoint f x := by
    rintro x (rfl | rfl | hx)
    exacts [hfU.mono_right (subset_union_left.trans hcU),
      hfU.mono_right (subset_union_right.trans hcU), hK.mono hfc (subset_sUnion_of_mem hx)]
  have hne := notMem_of_disjoint hf hfx
  have hins : ∀ B ⊆ insert c (insert d (insert e D)), X.IsCutSystem B →
      X.IsCutSystem (insert f B) := fun B hB h =>
    isCutSystem_insert h hf (hUb.mono_left hfc) fun x hx => hfx x (hB hx)
  have k₀ := hins (insert c D) (by grind) h₀
  have k₁ := hins (insert d D) (by grind) h₁
  have k₀' := hins (insert e (insert c D)) (by grind) h₀'
  have k₁' := hins (insert e (insert d D)) (by grind) h₁'
  have v₀ := adj_insert h₀ k₀ (c := f) (fun h => hne (by grind)) rfl
  have v₁ := adj_insert h₁ k₁ (c := f) (fun h => hne (by grind)) rfl
  have v₀' := adj_insert h₀' k₀' (c := f) (fun h => hne (by grind)) rfl
  have v₁' := adj_insert h₁' k₁' (c := f) (fun h => hne (by grind)) rfl
  have mf := adj_exchange k₀ k₁ hcd (B := insert f D) (insert_comm ..) (insert_comm ..)
  have mf' := adj_exchange k₀' k₁' hcd (B := insert f (insert e D))
    (by rw [insert_comm e, insert_comm f]) (by rw [insert_comm e, insert_comm f])
  have i' := adj_insert k₀ k₀' (c := e) (fun h => by grind) (insert_comm ..)
  have j' := adj_insert k₁ k₁' (c := e) (fun h => by grind) (insert_comm ..)
  have hT₀ : ∀ {B : Set (Set S)}, B ⊆ insert e D → IsHoledTorus I (insert f B) U 1 := fun hB =>
    isHoledTorus_of_mem hU hT hcl (mem_insert f _)
      (hUb.mono_left subset_closure) (forall_mem_insert.2 ⟨hfU.symm, fun x hx =>
        hK.mono subset_closure (subset_sUnion_of_mem (hB hx))⟩)
  have hE : ∀ {B : Set (Set S)}, B ⊆ insert e D → IsEnclosedBy I B c d f := fun hB =>
    ⟨hcd, U, union_singleton ▸ hT₀ hB, hcl ▸ subset_union_right, hcU⟩
  refine .cube (va := v₀) (vb := v₁) (vc := v₀') (vd := v₁') (ab' := mf) (bd' := j') (ac' := i')
    (cd' := mf') (exchange_enclose (hE (subset_insert e D)) rfl rfl rfl rfl ..)
    (insert_insert_homotopic rfl rfl rfl ..) (insert_insert_homotopic rfl rfl rfl ..)
    (exchange_enclose (hE le_rfl) (insert_comm ..) (insert_comm ..) rfl rfl ..)
    (exchange_insert_of_torus (D := insert f D) ?_ (hT₀ (subset_insert e D))
      (insert_comm e f D ▸ hT₀ le_rfl) hcU hcd (insert_comm ..) (insert_comm ..) (insert_comm ..)
      (insert_comm ..) ..)
  have heU : Disjoint e (closure U) := hK.symm.mono_left (subset_sUnion_of_mem (mem_insert e D))
  have heD : ∀ x ∈ D, Disjoint e x := fun x hx =>
    h₀'.pairwise_disjoint (mem_insert _ _) (by grind) fun h => by grind
  exact separates_of_closure hU hcl hfU (isClosed_sUnion h₀ (subset_insert c D))
    (hK.mono subset_closure (sUnion_mono (subset_insert e D)))
    (by simpa using hcU) (by simpa using ⟨heU, heD⟩)

/-- Two exchanges in disjoint tori with one hole may be made in either order. -/
theorem _root_.Supplements.CutComplex.exchange_exchange_of_tori {c' d' V : Set S}
    {C₀ C₁ C₂ C₃ : Set (Set S)} {h₀ : X.IsCutSystem C₀} {h₁ : X.IsCutSystem C₁}
    {h₂ : X.IsCutSystem C₂} {h₃ : X.IsCutSystem C₃} (hs : Separates D {c, c'} {d, d'})
    (hU : ∀ x ∈ ({d, d'} : Set (Set S)), IsHoledTorus I (insert x D) U 1)
    (hV : ∀ x ∈ ({c, c'} : Set (Set S)), IsHoledTorus I (insert x D) V 1) (hcU : c ∪ c' ⊆ U)
    (hdV : d ∪ d' ⊆ V) (hc : CrossOnce c c') (hd : CrossOnce d d') (e₀ : C₀ = insert c (insert d D))
    (e₁ : C₁ = insert c' (insert d D)) (e₂ : C₂ = insert c' (insert d' D))
    (e₃ : C₃ = insert c (insert d' D)) (a₀ : (fullComplex X).Adj (mk C₀ h₀) (mk C₁ h₁))
    (a₁ : (fullComplex X).Adj (mk C₁ h₁) (mk C₂ h₂))
    (a₂ : (fullComplex X).Adj (mk C₀ h₀) (mk C₃ h₃))
    (a₃ : (fullComplex X).Adj (mk C₃ h₃) (mk C₂ h₂)) :
    WalkHomotopic (fullComplex X).cells (.cons a₀ (.cons a₁ .nil)) (.cons a₂ (.cons a₃ .nil)) := by
  subst e₀ e₁ e₂ e₃
  refine commute_homotopic (D := D) (A := {c}) (A' := {c'}) (B := {d}) (B' := {d'}) (by
    rwa [singleton_union, singleton_union]) (by simp [insert_comm c]) (by simp [insert_comm c']) (by simp [insert_comm c'])
    (by simp [insert_comm c]) (isMove_exchange (hU d (by simp)) hcU hc rfl rfl)
    (isMove_exchange (hV c' (by simp)) hdV hd (insert_comm ..) (insert_comm ..))
    (isMove_exchange (hV c (by simp)) hdV hd (insert_comm ..) (insert_comm ..))
    (isMove_exchange (hU d' (by simp)) hcU hc rfl rfl) ..

/-- Beside the cuts of `D` the exchange of `c` for `c'` commutes with that of `d` for `d'`. -/
def _root_.Supplements.CutComplex.ExchangesCommute (X : ESurface I S) (c c' d d' : Set S)
    (D : Set (Set S)) : Prop :=
  ∀ (h₀ : X.IsCutSystem (insert c (insert d D))) (h₁ : X.IsCutSystem (insert c' (insert d D)))
    (h₂ : X.IsCutSystem (insert c' (insert d' D))) (h₃ : X.IsCutSystem (insert c (insert d' D)))
    (a₀ : (fullComplex X).Adj (mk _ h₀) (mk _ h₁)) (a₁ : (fullComplex X).Adj (mk _ h₁) (mk _ h₂))
    (a₂ : (fullComplex X).Adj (mk _ h₀) (mk _ h₃)) (a₃ : (fullComplex X).Adj (mk _ h₃) (mk _ h₂)),
    WalkHomotopic (fullComplex X).cells (.cons a₀ (.cons a₁ .nil)) (.cons a₂ (.cons a₃ .nil))

/-- A further cut may be added first. -/
theorem _root_.Supplements.CutComplex.ExchangesCommute.of_insert {c' d' : Set S}
    (hS : IsOfType S g n 0) (hc : CrossOnce c c') (hd : CrossOnce d d') (hf : IsSimpleClosedCurve f)
    (hfb : Disjoint f (I.boundary S))
    (hfd : ∀ x ∈ insert c (insert c' (insert d (insert d' D))), Disjoint f x)
    (h : ExchangesCommute X c c' d d' (insert f D)) : ExchangesCommute X c c' d d' D := by
  intro h₀ h₁ h₂ h₃ a₀ a₁ a₂ a₃
  have e : ∀ x y : Set S, insert x (insert y (insert f D)) = insert f (insert x (insert y D)) :=
    fun x y => by rw [insert_comm y f, insert_comm x f]
  have hins : ∀ {x y : Set S}, x ∈ ({c, c'} : Set (Set S)) → y ∈ ({d, d'} : Set (Set S)) →
      X.IsCutSystem (insert x (insert y D)) → f ∉ insert x (insert y D) ∧
        X.IsCutSystem (insert x (insert y (insert f D))) := fun {x y} hx hy h => by
    have hd : ∀ z ∈ insert x (insert y D), Disjoint f z := fun z hz => hfd z (by grind)
    exact ⟨notMem_of_disjoint hf hd, e x y ▸ isCutSystem_insert h hf hfb hd⟩
  obtain ⟨n₀, k₀⟩ := hins (by simp) (by simp) h₀
  obtain ⟨n₁, k₁⟩ := hins (by simp) (by simp) h₁
  obtain ⟨n₂, k₂⟩ := hins (by simp) (by simp) h₂
  obtain ⟨n₃, k₃⟩ := hins (by simp) (by simp) h₃
  have v₀ := adj_insert h₀ k₀ n₀ (e ..)
  have v₁ := adj_insert h₁ k₁ n₁ (e ..)
  have v₂ := adj_insert h₂ k₂ n₂ (e ..)
  have v₃ := adj_insert h₃ k₃ n₃ (e ..)
  exact .cube (va := v₀) (vb := v₁) (vc := v₃) (vd := v₂) (ab' := adj_exchange k₀ k₁ hc rfl rfl)
    (bd' := adj_exchange k₁ k₂ hd (insert_comm ..) (insert_comm ..))
    (ac' := adj_exchange k₀ k₃ hd (insert_comm ..) (insert_comm ..))
    (cd' := adj_exchange k₃ k₂ hc rfl rfl) (exchange_insert hS hc rfl rfl (e ..) (e ..) ..)
    (exchange_insert hS hd (insert_comm ..) (insert_comm ..) (e ..) (e ..) ..)
    (exchange_insert hS hd (insert_comm ..) (insert_comm ..) (e ..) (e ..) ..)
    (exchange_insert hS hc rfl rfl (e ..) (e ..) ..) (h ..)

/-- Two exchanges of cuts that do not meet may be made in either order. -/
theorem exchange_exchange (hS : IsOfType S g n 0) {c' d' : Set S} {C₀ C₁ C₂ C₃ : Set (Set S)}
    {h₀ : X.IsCutSystem C₀} {h₁ : X.IsCutSystem C₁} {h₂ : X.IsCutSystem C₂} {h₃ : X.IsCutSystem C₃}
    (hc : CrossOnce c c') (hd : CrossOnce d d') (e₀ : C₀ = insert c (insert d D))
    (e₁ : C₁ = insert c' (insert d D)) (e₂ : C₂ = insert c' (insert d' D))
    (e₃ : C₃ = insert c (insert d' D)) (a₀ : (fullComplex X).Adj (mk C₀ h₀) (mk C₁ h₁))
    (a₁ : (fullComplex X).Adj (mk C₁ h₁) (mk C₂ h₂))
    (a₂ : (fullComplex X).Adj (mk C₀ h₀) (mk C₃ h₃))
    (a₃ : (fullComplex X).Adj (mk C₃ h₃) (mk C₂ h₂)) :
    WalkHomotopic (fullComplex X).cells (.cons a₀ (.cons a₁ .nil)) (.cons a₂ (.cons a₃ .nil)) := by
  subst e₀ e₁ e₂ e₃
  have n₀ : c ∉ insert d D := notMem_of_crossOnce h₁ hc
  have n₂ : c' ∉ insert d' D := notMem_of_crossOnce h₃ hc.symm
  have n₃ : c ∉ insert d' D := notMem_of_crossOnce h₂ hc
  have n₄ : d ∉ insert c D := notMem_of_crossOnce (insert_comm c d' D ▸ h₃) hd
  have n₅ : d ∉ insert c' D := notMem_of_crossOnce (insert_comm c' d' D ▸ h₂) hd
  have n₆ : d' ∉ insert c D := notMem_of_crossOnce (insert_comm c d D ▸ h₀) hd.symm
  have hdis : ∀ x ∈ insert d (insert d' D), Disjoint (c ∪ c') x := by
    rintro x (rfl | hx)
    · exact (h₀.pairwise_disjoint (by grind) (by grind) (by grind)).union_left
        (h₁.pairwise_disjoint (by grind) (by grind) (by grind))
    · exact (h₃.pairwise_disjoint (by grind) (by grind) (by grind)).union_left
        (h₂.pairwise_disjoint (by grind) (by grind) (by grind))
  have hdD : ∀ x ∈ D, Disjoint (d ∪ d') x := fun x hx =>
    (h₀.pairwise_disjoint (Or.inr (Or.inl rfl)) (Or.inr (Or.inr hx))
      fun h => n₄ (Or.inr (h ▸ hx))).union_left
        (h₂.pairwise_disjoint (Or.inr (Or.inl rfl)) (Or.inr (Or.inr hx)) fun h => n₆ (Or.inr (h ▸ hx)))
  have hD : IsClosed (⋃₀ D) := isClosed_sUnion h₀ ((subset_insert d D).trans (subset_insert c _))
  have sd := h₀.isSimpleClosedCurve d (Or.inr (Or.inl rfl))
  have sd' := h₂.isSimpleClosedCurve d' (Or.inr (Or.inl rfl))
  have hdc : IsClosed (d ∪ d') := by
    have := X.t2Space
    exact sd.isCompact.isClosed.union sd'.isCompact.isClosed
  obtain ⟨U, f, hf, hU, hUT, hcU, hUcl, hfU, hUb, hUK⟩ := exists_torus hS hc h₀ h₁ (mem_insert c _)
    (mem_insert c' _) (hdc.union hD) ((hdis d (by simp)).union_right (hdis d' (by simp)) |>.union_right
      (disjoint_sUnion_right.2 fun x hx => hdis x (by simp [hx])))
  obtain ⟨V, f', hf', hV, hVT, hdV, hVcl, hfV, hVb, hVK⟩ := exists_torus hS hd h₀ h₂
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (isClosed_closure.union hD)
    ((hUK.symm.mono_left subset_union_left).union_right (disjoint_sUnion_right.2 hdD))
  have hfU' : f ⊆ closure U := hUcl ▸ subset_union_right
  have hfV' : f' ⊆ closure V := hVcl ▸ subset_union_right
  have hUV : Disjoint (closure U) (closure V) := (hVK.mono_right subset_union_left).symm
  obtain ⟨⟨hdU, hdU'⟩, hDU⟩ : (Disjoint (closure U) d ∧ Disjoint (closure U) d') ∧
    Disjoint (closure U) (⋃₀ D) := by simpa only [disjoint_union_right] using hUK
  have hDV : Disjoint (closure V) (⋃₀ D) := hVK.mono_right subset_union_right
  obtain ⟨hc₀, hc₁⟩ := union_subset_iff.1 hcU
  obtain ⟨hd₀, hd₁⟩ := union_subset_iff.1 hdV
  have hD' : ∀ {A : Set S} {x}, Disjoint A (⋃₀ D) → x ∈ D → Disjoint A x := fun h hx =>
    h.mono_right (subset_sUnion_of_mem hx)
  have hU' := subset_closure (s := U)
  have hV' := subset_closure (s := V)
  refine ExchangesCommute.of_insert hS hc hd hf (hUb.mono_left hfU') ?_
    (ExchangesCommute.of_insert hS hc hd hf' (hVb.mono_left hfV') ?_ fun _ _ _ _ _ _ _ _ =>
      exchange_exchange_of_tori ?_ ?_ ?_ hcU hdV hc hd rfl rfl rfl rfl ..) h₀ h₁ h₂ h₃ a₀ a₁ a₂ a₃
  · rintro x (rfl | rfl | rfl | rfl | hx)
    exacts [hfU.mono_right hc₀, hfU.mono_right hc₁, hdU.mono_left hfU', hdU'.mono_left hfU',
      (hD' hDU hx).mono_left hfU']
  · rintro x (rfl | rfl | rfl | rfl | rfl | hx)
    exacts [hUV.symm.mono hfV' (hc₀.trans hU'), hUV.symm.mono hfV' (hc₁.trans hU'),
      hfV.mono_right hd₀, hfV.mono_right hd₁, hUV.symm.mono hfV' hfU', (hD' hDV hx).mono_left hfV']
  · have hfD : IsClosed (⋃₀ insert f' D) := by
      have := X.t2Space
      rw [sUnion_insert]
      exact hf'.isCompact.isClosed.union hD
    rw [insert_comm]
    refine separates_of_closure hU hUcl hfU hfD ?_ (by simpa using hcU) ?_
    · rw [sUnion_insert]
      exact ((hUV.mono_right hfV').union_right hDU).mono_left hU'
    · rw [sUnion_pair, sUnion_insert]
      exact (hUV.symm.mono_left (hdV.trans hV')).union_right ((hfV.symm.mono_left hdV).union_right
        (hDV.mono_left (hdV.trans hV')))
  · refine fun x hx => isHoledTorus_of_mem hU hUT hUcl (f := f) (by simp) (hUb.mono_left hU') ?_
    rintro y (rfl | rfl | rfl | hy)
    · rcases hx with rfl | rfl
      exacts [hdU.mono_left hU', hdU'.mono_left hU']
    exacts [hUV.mono hU' hfV', hfU.symm, (hD' hDU hy).mono_left hU']
  · refine fun x hx => isHoledTorus_of_mem hV hVT hVcl (f := f') (by simp) (hVb.mono_left hV') ?_
    rintro y (rfl | rfl | rfl | hy)
    · rcases hx with rfl | rfl
      exacts [hUV.symm.mono hV' (hc₀.trans hU'), hUV.symm.mono hV' (hc₁.trans hU')]
    exacts [hfV.symm, hUV.symm.mono hV' hfU', (hD' hDV hy).mono_left hV']

/-- Three cuts in a torus with one hole, each two of which cross once, may be exchanged in turn. -/
theorem exchange_triangle (hS : IsOfType S g n 0) {C₀ C₁ C₂ : Set (Set S)}
    {h₀ : X.IsCutSystem C₀} {h₁ : X.IsCutSystem C₁} {h₂ : X.IsCutSystem C₂} (hU : IsOpen U)
    (hT : IsOfType U 1 0 1) (hf : IsSimpleClosedCurve f) (hfr : frontier U = f)
    (hD : Disjoint (closure U) (I.boundary S ∪ ⋃₀ D)) (hcU : c ∪ d ∪ e ⊆ U) (hcd : CrossOnce c d)
    (hde : CrossOnce d e) (hec : CrossOnce e c) (e₀ : C₀ = insert c D) (e₁ : C₁ = insert d D)
    (e₂ : C₂ = insert e D) (a₀ : (fullComplex X).Adj (mk C₀ h₀) (mk C₁ h₁))
    (a₁ : (fullComplex X).Adj (mk C₁ h₁) (mk C₂ h₂))
    (a₂ : (fullComplex X).Adj (mk C₀ h₀) (mk C₂ h₂)) :
    WalkHomotopic (fullComplex X).cells (.cons a₀ (.cons a₁ .nil)) (.cons a₂ .nil) := by
  subst e₀ e₁ e₂
  have hcl : closure U = U ∪ f := hfr ▸ closure_eq_self_union_frontier U
  have hfU : Disjoint f U := hfr ▸ hU.frontier_eq ▸ disjoint_sdiff_left
  have hfK : Disjoint f (I.boundary S ∪ ⋃₀ D) := hD.mono_left (hcl ▸ subset_union_right)
  have hx : ∀ x ⊆ U, X.IsCutSystem (insert x D) →
      f ∉ insert x D ∧ X.IsCutSystem (insert f (insert x D)) := by
    intro x hx h
    have hd : ∀ y ∈ insert x D, Disjoint f y := by
      rintro y (rfl | hy)
      · exact hfU.mono_right hx
      · exact hfK.mono_right (subset_union_of_subset_right (subset_sUnion_of_mem hy) _)
    exact ⟨notMem_of_disjoint hf hd, isCutSystem_insert h hf (hfK.mono_right subset_union_left) hd⟩
  obtain ⟨⟨hc, hd⟩, he⟩ : (c ⊆ U ∧ d ⊆ U) ∧ e ⊆ U := by simpa using hcU
  obtain ⟨n₀, k₀⟩ := hx c hc h₀
  obtain ⟨n₁, k₁⟩ := hx d hd h₁
  obtain ⟨n₂, k₂⟩ := hx e he h₂
  have v₀ := adj_insert h₀ k₀ n₀ rfl
  have v₁ := adj_insert h₁ k₁ n₁ rfl
  have v₂ := adj_insert h₂ k₂ n₂ rfl
  have m₀ := adj_exchange k₀ k₁ hcd (B := insert f D) (insert_comm ..) (insert_comm ..)
  have m₁ := adj_exchange k₁ k₂ hde (B := insert f D) (insert_comm ..) (insert_comm ..)
  have m₂ := adj_exchange k₀ k₂ hec.symm (B := insert f D) (insert_comm ..) (insert_comm ..)
  exact .prism (va := v₀) (vb := v₁) (vd := v₂) (ab' := m₀) (bd' := m₁) (ad' := m₂)
    (exchange_insert hS hcd rfl rfl rfl rfl ..) (exchange_insert hS hde rfl rfl rfl rfl ..)
    (exchange_insert hS hec.symm rfl rfl rfl rfl ..) (triangle_homotopic (isHoledTorus_of_mem hU hT
      hcl (mem_insert f D) ((hD.mono_left subset_closure).mono_right subset_union_left)
      (forall_mem_insert.2 ⟨hfU.symm, fun x hx => hD.mono subset_closure
        (subset_union_of_subset_right (subset_sUnion_of_mem hx) _)⟩)) hcU hcd hde hec
      (insert_comm ..) (insert_comm ..) (insert_comm ..) ..)

end FurtherNotions.CutComplex
