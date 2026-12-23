/-
Squeezing labels of blobs, with levels.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.Cuts

/-!
# Squeezing labels

A squeeze moves fields and blobs of a manifold; there are blobs `L j`, the parts below some levels,
such that a field and its image differ by a local relation on `L j`, and the images of the blobs
above a level are the blobs themselves.  If each blob of a cycle meets at most one of the levels,
then the cycle and its image are homologous.

## Main definitions

* `FurtherProofs.BlobGluing.Cuts.Levels`: a squeeze with levels.

## Main results

* `FurtherProofs.BlobGluing.Cuts.Levels.exists_setDiff_eq_sub`
* `FurtherProofs.BlobGluing.Cuts.Levels.exists_setDiff_eq`
-/

noncomputable section

namespace FurtherProofs.BlobGluing.Cuts

open Finsupp

variable {K γ F : Type*} [Field K] [LinearOrder γ]

/-- A **squeeze with levels** for pairs `D P x` of a set of blobs and a field that splits along it
and the fixed blobs `Ψ`: maps of fields and blobs, with values in `S` and `A`, and blobs `L j`. -/
structure Levels (C : Cuts K γ F) (S : Set F) (Ψ : Finset γ) (A : Set γ)
    (D : Finset γ → F → Prop) (e : ℕ) where
  /-- The map of the fields. -/
  field : F → F
  /-- The map of the blobs. -/
  blob : γ → γ
  /-- The part below a level. -/
  below : Fin (e + 1) → γ
  /-- The blobs above a level. -/
  above : Fin (e + 1) → Set γ
  erase : ∀ {P x}, D P x → ∀ c ∈ P, D (P.erase c) x
  field_mem : ∀ {P x}, D P x → field x ∈ S
  blob_mem : ∀ {P x}, D P x → ∀ p ∈ P, p ∈ A ∧ blob p ∈ A
  below_mem : ∀ j, below j ∈ A
  below_notMem : ∀ {P x}, D P x → ∀ j, below j ∉ P
  blob_below : ∀ j, blob (below j) = below j
  exists_forall_ne : ∀ {P x}, D P x → ∀ p ∈ P, ∃ i, ∀ j ≠ i, C.inside p (below j) ∨ p ∈ above j
  blob_above : ∀ {P x}, D P x → ∀ p ∈ P, ∀ j, p ∈ above j → blob p = p
  inside_below : ∀ {P x}, D P x → ∀ p ∈ P, ∀ j, C.inside p (below j) → C.inside (blob p) (below j)
  isCut : ∀ {P x}, D P x → ∀ I : Finset (Fin (e + 1)),
    (∀ j ∈ I, ∀ p ∈ P, C.inside p (below j) ∨ p ∈ above j) →
      C.IsCut (Ψ ∪ (I.image below ∪ P)) x ∧
        C.IsCut (Ψ ∪ (I.image below ∪ P.image blob)) (field x)
  map_mem_null : ∀ {P} {u : F →₀ K}, (∀ x ∈ u.support, D P x) → ∀ p ∈ P, u ∈ C.null p →
    u.mapDomain field ∈ C.null (blob p)
  map_mem_null_fixed : ∀ {P} {u : F →₀ K}, (∀ x ∈ u.support, D P x) → ∀ r ∈ Ψ, u ∈ C.null r →
    u.mapDomain field ∈ C.null r
  sub_mem_null : ∀ {P x}, D P x → ∀ j, (∀ p ∈ P, C.inside p (below j) ∨ p ∈ above j) →
    single x 1 - single (field x) (1 : K) ∈ C.null (below j)

namespace Levels

variable {C : Cuts K γ F} {S : Set F} {Ψ : Finset γ} {A : Set γ} {D : Finset γ → F → Prop} {e : ℕ}
  (M : C.Levels S Ψ A D e)

include M

/-- **Levels.** A cycle is homologous to its image under the squeeze. -/
theorem exists_setDiff_eq_sub {y : Finset γ →₀ (F →₀ K)}
    (hy : y ∈ chainsOn {P | P.card = e} fun P => C.labels S (Ψ ∪ P) ⊓ supported K K {x | D P x})
    (hdy : setDiff K _ y = 0) :
    ∃ w ∈ chainsOn {P | (P : Set γ) ⊆ A ∧ P.card = e + 1} fun P => C.labels S (Ψ ∪ P),
      setDiff K _ w = y - mapSets M.blob (lmapDomain K K M.field) y := by
  classical
  let G : Finset γ → Submodule K (F →₀ K) := fun P =>
    if (P : Set γ) ⊆ A then C.labels S (Ψ ∪ P) else ⊥
  let J : Finset γ → Set γ := fun P =>
    {c | ∃ j, M.below j = c ∧ ∀ p ∈ P, C.inside p (M.below j) ∨ p ∈ M.above j}
  have hne : ∀ {P}, C.labels S (Ψ ∪ P) ⊓ supported K K {x | D P x} ≠ ⊥ → ∃ x, D P x := by
    intro P h
    obtain ⟨u, hu, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨x, hx⟩ := support_nonempty_iff.2 h0
    exact ⟨x, hu.2 hx⟩
  suffices h : ∃ w ∈ chainsOn {P | P.card = e + 1} G,
      setDiff K _ w = y - mapSets M.blob (lmapDomain K K M.field) y by
    obtain ⟨w, hw, hdw⟩ := h
    refine ⟨w, fun P hP => ?_, hdw⟩
    obtain ⟨h1, h2⟩ := hw P hP
    by_cases h : (P : Set γ) ⊆ A
    · rw [show G P = _ from if_pos h] at h2
      exact ⟨⟨h, h1⟩, h2⟩
    · rw [show G P = _ from if_neg h] at h2
      exact absurd ((Submodule.mem_bot K).1 h2) hP
  refine exists_setDiff_sub_mapSets (Λ := Set.range M.below) (J := J)
    (G₀ := fun P => C.labels S (Ψ ∪ P) ⊓ supported K K {x | D P x}) (fun P c hc u hu => ?_)
    (fun P c hc => ?_) (fun P => ?_) (fun P hP p hp => ?_) (fun P hP hcard => ?_)
    (fun P I' hI' u hu => ?_) hy hdy
  · exact ⟨labels_anti (Finset.union_subset_union_right (Finset.erase_subset c P)) hu.1,
      fun x hx => M.erase (hu.2 hx) c hc⟩
  · rintro _ ⟨j, rfl, hj⟩
    exact ⟨j, rfl, fun p hp => hj p (Finset.mem_of_mem_erase hp)⟩
  · rintro _ ⟨j, rfl, -⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨x, hx⟩ := hne hP
    exact M.below_notMem hx j hp
  · obtain ⟨x, hx⟩ := hne hP
    choose! i hi using M.exists_forall_ne hx
    obtain ⟨j, hj⟩ : ∃ j, j ∉ P.image i := by
      by_contra h
      push Not at h
      have h1 := Finset.card_le_card (s := Finset.univ) fun j _ => h j
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have := Finset.card_image_le (s := P) (f := i)
      omega
    exact ⟨_, j, rfl, fun p hp => hi p hp j fun h => hj (h ▸ Finset.mem_image_of_mem i hp)⟩
  · -- the levels of `I`
    obtain ⟨I, rfl, hI⟩ : ∃ I : Finset (Fin (e + 1)), I.image M.below = I' ∧
        ∀ j ∈ I, ∀ p ∈ P, C.inside p (M.below j) ∨ p ∈ M.above j := by
      choose! f hf hf' using fun c (hc : c ∈ I') => hI' hc
      refine ⟨I'.image f, ?_, fun j hj => ?_⟩
      · rw [Finset.image_image]
        exact (Finset.image_congr fun c hc => hf c hc).trans Finset.image_id
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hj
        exact hf' c hc
    obtain ⟨hu, hD⟩ := hu
    obtain ⟨hS, hnull⟩ := mem_labels.1 hu
    have himage : (I.image M.below ∪ P).image M.blob = I.image M.below ∪ P.image M.blob := by
      rw [Finset.image_union, Finset.image_image]
      exact congrArg (· ∪ _) (Finset.image_congr fun j _ => M.blob_below j)
    rw [himage]
    by_cases h0 : u = 0
    · exact Or.inl ⟨h0 ▸ zero_mem _, h0 ▸ by simp⟩
    obtain ⟨x₀, hx₀⟩ := support_nonempty_iff.2 h0
    have hA : ∀ {P' : Finset γ}, (∀ p ∈ P', p ∈ A) →
        G (I.image M.below ∪ P') = C.labels S (Ψ ∪ (I.image M.below ∪ P')) := fun {P'} h =>
      if_pos fun p hp => by
        rcases Finset.mem_union.1 hp with hp | hp
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
          exact M.below_mem j
        · exact h p hp
    have hA' : ∀ p ∈ P.image M.blob, p ∈ A := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact (M.blob_mem (hD hx₀) q hq).2
    rw [hA fun p hp => (M.blob_mem (hD hx₀) p hp).1, hA hA', lmapDomain_apply]
    have hmap : ∀ y ∈ (u.mapDomain M.field).support, y ∈ S ∧
        C.IsCut (Ψ ∪ (I.image M.below ∪ P.image M.blob)) y := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (mapDomain_support hy)
      exact ⟨M.field_mem (hD hx), (M.isCut (hD hx) I hI).2⟩
    have hnull' : ∀ p ∈ P, u.mapDomain M.field ∈ C.null (M.blob p) := fun p hp =>
      M.map_mem_null (fun x hx => hD hx) p hp (hnull p (Finset.mem_union_right Ψ hp))
    have hfix : ∀ r ∈ Ψ, u.mapDomain M.field ∈ C.null r := fun r hr =>
      M.map_mem_null_fixed (fun x hx => hD hx) r hr (hnull r (Finset.mem_union_left P hr))
    have hpair : ∀ {P' : Finset γ} {p j x}, p ∈ P' → j ∈ I →
        C.IsCut (Ψ ∪ (I.image M.below ∪ P')) x → C.IsCut {p, M.below j} x := fun hp hj hx =>
      C.isCut_mono (Finset.insert_subset (by simp [hp]) (by
        rw [Finset.singleton_subset_iff]
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem M.below hj)))) hx
    by_cases hin : ∀ j ∈ I, ∃ p ∈ P, C.inside p (M.below j)
    · refine Or.inl ⟨mem_labels.2 ⟨fun x hx => ⟨(hS x hx).1, (M.isCut (hD hx) I hI).1⟩,
        fun q hq => ?_⟩, mem_labels.2 ⟨hmap, fun q hq => ?_⟩⟩
      · rcases Finset.mem_union.1 hq with hq | hq
        · exact hnull q (Finset.mem_union_left P hq)
        rcases Finset.mem_union.1 hq with hq | hq
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
          obtain ⟨p, hp, hpj⟩ := hin j hj
          exact null_le_null hpj (fun x hx => hpair hp hj (M.isCut (hD hx) I hI).1)
            (hnull p (Finset.mem_union_right Ψ hp))
        · exact hnull q (Finset.mem_union_right Ψ hq)
      · rcases Finset.mem_union.1 hq with hq | hq
        · exact hfix q hq
        rcases Finset.mem_union.1 hq with hq | hq
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
          obtain ⟨p, hp, hpj⟩ := hin j hj
          exact null_le_null (M.inside_below (hD hx₀) p hp j hpj)
            (fun x hx => hpair (Finset.mem_image_of_mem M.blob hp) hj (hmap x hx).2) (hnull' p hp)
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
          exact hnull' p hp
    · push Not at hin
      obtain ⟨j₀, hj₀, hout⟩ := hin
      have hblob : ∀ p ∈ P, M.blob p = p := fun p hp =>
        M.blob_above (hD hx₀) p hp j₀ ((hI j₀ hj₀ p hp).resolve_left (hout p hp))
      have hP : P.image M.blob = P := (Finset.image_congr fun p hp => hblob p hp).trans
        Finset.image_id
      refine Or.inr ⟨fun p hp => ?_, mem_labels.2 ⟨fun x hx => ?_, fun q hq => ?_⟩⟩
      · rcases Finset.mem_union.1 hp with hp | hp
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
          exact M.blob_below j
        · exact hblob p hp
      · rcases Finset.mem_union.1 (support_sub hx) with hx | hx
        · exact ⟨(hS x hx).1, (M.isCut (hD hx) I hI).1⟩
        · exact hP ▸ hmap x hx
      · rcases Finset.mem_union.1 hq with hq | hq
        · exact sub_mem (hnull q (Finset.mem_union_left P hq)) (hfix q hq)
        rcases Finset.mem_union.1 hq with hq | hq
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
          have hsum : u - u.mapDomain M.field =
              ∑ x ∈ u.support, u x • (single x 1 - single (M.field x) (1 : K)) := by
            simp only [smul_sub, smul_single_one, Finset.sum_sub_distrib]
            exact congrArg (· - u.mapDomain M.field) u.sum_single.symm
          rw [hsum]
          exact Submodule.sum_mem _ fun x hx =>
            Submodule.smul_mem _ _ (M.sub_mem_null (hD hx) j (hI j hj))
        · exact sub_mem (hnull q (Finset.mem_union_right Ψ hq)) (hblob q hq ▸ hnull' q hq)

/-- If a blob `H` of `A` contains the image of everything, then the cycles bound. -/
theorem exists_setDiff_eq {H : γ} (hHA : H ∈ A)
    (hcut : ∀ {P x}, D P x → C.IsCut (Ψ ∪ insert H (P.image M.blob)) (M.field x))
    (hnull : ∀ {P : Finset γ} {u : F →₀ K}, (∀ x ∈ u.support, D P x) → u ∈ C.labels S (Ψ ∪ P) →
      u.mapDomain M.field ∈ C.null H) {y : Finset γ →₀ (F →₀ K)}
    (hy : y ∈ chainsOn {P | P.card = e} fun P => C.labels S (Ψ ∪ P) ⊓ supported K K {x | D P x})
    (hdy : setDiff K _ y = 0) :
    ∃ w ∈ chainsOn {P | (P : Set γ) ⊆ A ∧ P.card = e + 1} fun P => C.labels S (Ψ ∪ P),
      setDiff K _ w = y := by
  classical
  obtain ⟨w, hw, hdw⟩ := M.exists_setDiff_eq_sub hy hdy
  refine ⟨w + addPoint K _ H (mapSets M.blob (lmapDomain K K M.field) y), add_mem hw ?_, ?_⟩
  · refine map_mem_of_mem_chainsOn
      (f := addPoint K _ H ∘ₗ mapSets M.blob (lmapDomain K K M.field)) (fun P hP u hu => ?_) hy
    by_cases h0 : u = 0
    · simp [h0]
    obtain ⟨x₀, hx₀⟩ := support_nonempty_iff.2 h0
    obtain ⟨n, hn, h⟩ := mapSets_single M.blob (lmapDomain K K M.field) P u
    rw [LinearMap.comp_apply, h, map_zsmul]
    by_cases hHP : H ∈ P.image M.blob
    · rw [addPoint_single_of_mem hHP, smul_zero]
      exact zero_mem _
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [zero_smul]
      exact zero_mem _
    rw [addPoint_single_of_notMem hHP]
    refine zsmul_mem (zsmul_mem (single_mem_chainsOn (Q := {P : Finset γ | (P : Set γ) ⊆ A ∧
      P.card = e + 1}) ⟨fun p hp => ?_, ?_⟩ (mem_labels.2 ⟨fun z hz => ?_, fun q hq => ?_⟩)) _) n
    · rcases Finset.mem_insert.1 hp with rfl | hp
      · exact hHA
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
        exact (M.blob_mem (hu.2 hx₀) q hq).2
    · rw [Finset.card_insert_of_notMem hHP, hn hn0, hP]
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (mapDomain_support hz)
      exact ⟨M.field_mem (hu.2 hx), hcut (hu.2 hx)⟩
    · have hq' := (mem_labels.1 hu.1).2
      rcases Finset.mem_union.1 hq with hq | hq
      · exact M.map_mem_null_fixed (fun x hx => hu.2 hx) q hq (hq' q (Finset.mem_union_left P hq))
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact hnull (fun x hx => hu.2 hx) hu.1
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
        exact M.map_mem_null (fun x hx => hu.2 hx) p hp (hq' p (Finset.mem_union_right Ψ hp))
  · rw [map_add, hdw, setDiff_addPoint, setDiff_mapSets, hdy, map_zero, map_zero, sub_zero,
      sub_add_cancel]

end Levels

end FurtherProofs.BlobGluing.Cuts

end
