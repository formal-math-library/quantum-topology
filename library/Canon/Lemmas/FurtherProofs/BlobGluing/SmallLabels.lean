/-
Labels of small blobs inside a blob form exact complexes.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.Levels
import Canon.Lemmas.FurtherProofs.BlobGluing.SmallBlobs

/-!
# Labels of small blobs

If every blob that is not small has a squeeze with levels, made of blobs of smaller rank, then the
labels of small blobs inside it form exact complexes, and every chain of labels can be moved to
small blobs.

## Main results

* `FurtherProofs.BlobGluing.Cuts.exactAt_small`: small blobs inside a blob.
* `FurtherProofs.BlobGluing.Cuts.exists_setDiff_of_small`: chains can be moved to small blobs.
-/

noncomputable section

namespace FurtherProofs.BlobGluing.Cuts

open Finsupp

variable {K γ F : Type*} [Field K] [LinearOrder γ]

open scoped Classical in
/-- The labels of blobs inside `T`, for fields with the outer part of `x₀`. -/
def innerLabels (C : Cuts K γ F) (T : γ) (x₀ : F) (P : Finset γ) : Submodule K (F →₀ K) :=
  if ∀ q ∈ P, C.inside q T then C.labels {x | C.out T x = C.out T x₀} (insert T P) else ⊥

/-- **Squeezes.** For the blob `R` and the field `x₀` outside of it, finitely many pairs of a set of
at most `e` small blobs in `R` and a field have a squeeze with levels, whose new blobs lie in `A`,
and the image of the squeeze lies in a blob of `A`. -/
def HasSqueeze (C : Cuts K γ F) (R : γ) (x₀ : F) (W A : Set γ) (e : ℕ) : Prop :=
  ∀ Q : Finset (Finset γ × F), (∀ p ∈ Q, (p.1 : Set γ) ⊆ W ∧ p.1.card ≤ e ∧
      (∀ q ∈ p.1, C.inside q R) ∧ C.out R p.2 = C.out R x₀ ∧ C.IsCut (insert R p.1) p.2) →
    ∃ (D : Finset γ → F → Prop) (M : C.Levels {x | C.out R x = C.out R x₀} {R} A D e) (H : γ),
      (∀ p ∈ Q, D p.1 p.2) ∧ H ∈ A ∧
      (∀ {P x}, D P x → C.IsCut ({R} ∪ insert H (P.image M.blob)) (M.field x)) ∧
      ∀ {P : Finset γ} {u : F →₀ K}, (∀ x ∈ u.support, D P x) →
        u ∈ C.labels {x | C.out R x = C.out R x₀} ({R} ∪ P) → u.mapDomain M.field ∈ C.null H

variable {C : Cuts K γ F}

theorem innerLabels_eq {T : γ} {x₀ : F} {P : Finset γ} (h : ∀ q ∈ P, C.inside q T) :
    C.innerLabels T x₀ P = C.labels {x | C.out T x = C.out T x₀} (insert T P) :=
  if_pos h

theorem innerLabels_eq_bot {T : γ} {x₀ : F} {P : Finset γ} (h : ¬∀ q ∈ P, C.inside q T) :
    C.innerLabels T x₀ P = ⊥ :=
  if_neg h

/-- **Small blobs inside a blob.** -/
theorem exactAt_small {𝒲 : Set (Set γ)}
    (h𝒲 : ∀ W ∈ 𝒲, ∀ T e, ∃ (δ : Type) (β : δ → γ) (r : δ → ℕ), T ∈ Set.range β ∧
      ∀ i, β i ∉ W → ∃ W' ∈ 𝒲, W' ⊆ W ∧ ∀ x₀, C.IsCut {β i} x₀ →
        C.HasSqueeze (β i) x₀ W' {q | q ∈ W ∪ β '' {j | r j < r i} ∧ C.inside q (β i)} e)
    {W : Set γ} (hW : W ∈ 𝒲) {T : γ} (hT : T ∉ W) {x₀ : F} (hx₀ : C.IsCut {T} x₀) (e : ℕ) :
    ExactAt K W (C.innerLabels T x₀) e := by
  classical
  have := C.order
  refine exactAt_of_rank (ι := {p : γ × F // C.IsCut {p.1} p.2}) C.inside (fun p => p.1.1)
    (fun p => C.innerLabels p.1.1 p.1.2) (fun p B c hc => ?_) (fun p B hB => ?_)
    (fun p Φ T hT hmin A hA e h => ?_) 𝒲 (fun W hW T e => ?_) e W hW ⟨(T, x₀), hx₀⟩ hT
  · by_cases h : ∀ q ∈ B, C.inside q p.1.1
    · rw [innerLabels_eq h, innerLabels_eq fun q hq => h q (Finset.mem_of_mem_erase hq)]
      exact labels_anti (Finset.insert_subset_insert _ (Finset.erase_subset c B))
    · exact (innerLabels_eq_bot h).trans_le bot_le
  · by_contra h
    exact hB (innerLabels_eq_bot h)
  · by_cases hΦ : ∀ q ∈ Φ, C.inside q p.1.1
    · have hΦT : ∀ q ∈ insert p.1.1 Φ, ¬C.inside q T := fun q hq => by
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact asymm (hΦ T hT)
        · exact hmin q hq
      have hcut : ∀ {x}, C.IsCut (insert p.1.1 Φ) x → C.IsCut {T, p.1.1} x := fun hx =>
        C.isCut_mono (Finset.insert_subset (Finset.mem_insert_of_mem hT)
          (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ Φ))) hx
      refine (exactAt_labels (S := {x | C.out p.1.1 x = C.out p.1.1 p.1.2})
        (Finset.mem_insert_of_mem hT) hΦT (fun x hx x' hxc hxc' hxx' => ?_) hA
        fun x₁ hx₁ => ?_).congr fun P hP => ?_
      · exact (C.out_of_inside (hΦ T hT) (hcut hxc') (hcut hxc) hxx').trans hx
      · exact (h ⟨(T, x₁), C.isCut_mono (by simp [hT]) hx₁⟩ rfl).congr fun P hP =>
          innerLabels_eq fun q hq => hA (hP hq)
      · rw [Finset.insert_union, innerLabels_eq fun q hq => ?_]
        rcases Finset.mem_union.1 hq with hq | hq
        · exact hΦ q hq
        · exact _root_.trans (hA (hP hq)) (hΦ T hT)
    · exact exactAt_of_eq_bot fun P _ => innerLabels_eq_bot fun h => hΦ fun q hq =>
        h q (Finset.mem_union_left P hq)
  · obtain ⟨δ, β, r, hTβ, hβ⟩ := h𝒲 W hW T e
    refine ⟨δ, β, r, hTβ, fun i hi => ?_⟩
    obtain ⟨W', hW', hW'W, h⟩ := hβ i hi
    refine ⟨W', hW', hW'W, ?_⟩
    rintro ⟨⟨_, x₀⟩, hx₀⟩ rfl y hy hdy
    have hy' : ∀ P, y P ≠ 0 → (P : Set γ) ⊆ W' ∧ P.card = e ∧ (∀ q ∈ P, C.inside q (β i)) ∧
        y P ∈ C.labels {x | C.out (β i) x = C.out (β i) x₀} (insert (β i) P) := fun P hP => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hy P hP
      by_cases h : ∀ q ∈ P, C.inside q (β i)
      · exact ⟨h1, h2, h, innerLabels_eq h ▸ h3⟩
      · exact absurd ((Submodule.mem_bot K).1 (innerLabels_eq_bot h ▸ h3)) hP
    obtain ⟨D, M, H, hD, hHA, hcut, hnull⟩ := h x₀ hx₀
      (y.support.biUnion fun P => (y P).support.image (Prod.mk P)) fun p hp => by
        simp only [Finset.mem_biUnion, Finset.mem_image, mem_support_iff] at hp
        obtain ⟨P, hP, x, hx, rfl⟩ := hp
        obtain ⟨h1, h2, h3, h4⟩ := hy' P hP
        have h5 := (mem_labels.1 h4).1 x (mem_support_iff.2 hx)
        exact ⟨h1, h2.le, h3, h5.1, h5.2⟩
    obtain ⟨w, hw, hdw⟩ := M.exists_setDiff_eq hHA hcut hnull (y := y) (fun P hP => by
      obtain ⟨h1, h2, h3, h4⟩ := hy' P hP
      refine ⟨h2, h4, fun x hx => hD (P, x) ?_⟩
      simp only [Finset.mem_biUnion, Finset.mem_image]
      exact ⟨P, mem_support_iff.2 hP, x, hx, rfl⟩) hdy
    refine ⟨w, fun P hP => ?_, hdw⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hw P hP
    exact ⟨⟨fun q hq => (h1 hq).1, h2⟩, (innerLabels_eq fun q hq => (h1 hq).2).symm ▸ h3⟩

/-- **Small blobs suffice**, relative to a family `Q` of sets of blobs that contains the sets of
small blobs and that is closed under forgetting blobs and under adding blobs inside a big one. -/
theorem exists_setDiff_of_small {𝒲 : Set (Set γ)}
    (h𝒲 : ∀ W ∈ 𝒲, ∀ T e, ∃ (δ : Type) (β : δ → γ) (r : δ → ℕ), T ∈ Set.range β ∧
      ∀ i, β i ∉ W → ∃ W' ∈ 𝒲, W' ⊆ W ∧ ∀ x₀, C.IsCut {β i} x₀ →
        C.HasSqueeze (β i) x₀ W' {q | q ∈ W ∪ β '' {j | r j < r i} ∧ C.inside q (β i)} e)
    {W : Set γ} (hW : W ∈ 𝒲) {S : Set F}
    (hS : ∀ T, ∀ x ∈ S, ∀ x', C.IsCut {T} x → C.IsCut {T} x' → C.out T x' = C.out T x → x' ∈ S)
    (Q : Set (Finset γ)) (m : ℕ) (hQ : ∀ B ∈ Q, ∀ c ∈ B, B.erase c ∈ Q)
    (hsmall : ∀ B : Finset γ, B.card ≤ m → C.labels S B ≠ ⊥ → (B : Set γ) ⊆ W → B ∈ Q)
    (hin : ∀ Φ P : Finset γ, ∀ T ∈ Φ, T ∉ W → (∀ p ∈ P, C.inside p T) → Φ ∈ Q → Φ ∪ P ∈ Q)
    {z : Finset γ →₀ (F →₀ K)} (hz : z ∈ chainsOn {B | B.card = m} (C.labels S))
    (hdz : ∀ B, B ∉ Q → setDiff K _ z B = 0) :
    ∃ w ∈ chainsOn {B | B.card = m + 1} (C.labels S), ∀ B, B ∉ Q → setDiff K _ w B = z B := by
  have := C.order
  refine exists_setDiff_of_inner (fun B c _ => labels_anti (Finset.erase_subset c B)) C.inside Wᶜ Q
    m hQ (fun B hB h0 h => hsmall B hB h0 fun p hp => not_not.1 (h p hp))
    (fun Φ P T hT hTW hP _ => hin Φ P T hT hTW hP) (fun Φ T hT hTW _ hmin e _ => ?_) hz hdz
  refine exactAt_labels hT hmin (fun x hx x' hxc hxc' => hS T x hx x'
    (C.isCut_mono (by simp [hT]) hxc) (C.isCut_mono (by simp [hT]) hxc')) (fun q hq => hq.2)
    fun x₀ hx₀ => ?_
  intro y hy hdy
  obtain ⟨w, hw, hdw⟩ := exactAt_small h𝒲 hW hTW (C.isCut_mono (by simp [hT]) hx₀) e y
    (fun P hP => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hy P hP
      exact ⟨⟨fun q hq => not_not.1 (h1 hq).1, h2⟩,
        (innerLabels_eq fun q hq => (h1 hq).2).symm ▸ h3⟩) hdy
  refine ⟨w, fun P hP => ?_, hdw⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hw P hP
  by_cases h : ∀ q ∈ P, C.inside q T
  · exact ⟨⟨fun q hq => ⟨not_not.2 (h1 hq), h q hq⟩, h2⟩, (innerLabels_eq h).le h3⟩
  · exact absurd ((Submodule.mem_bot K).1 (innerLabels_eq_bot h ▸ h3)) hP

end FurtherProofs.BlobGluing.Cuts

end
