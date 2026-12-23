/-
The blob complex over a field as a complex of combinations of fields.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.Labels
import Canon.Lemmas.FurtherProofs.BlobGluing.SignedSets

/-!
# The blob complex as a complex of combinations of fields

Forgetting all blobs embeds the labelled diagrams of a configuration into the combinations of
fields, over a field.

## Main results

* `FurtherProofs.BlobGluing.toFields_injective`, `FurtherProofs.BlobGluing.range_toFields`
-/

open PLBlob SystemOfFields Function CategoryTheory Opposite
open scoped Classical

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {C : Set (S.Field X.boundary)}

section Outside

variable {P Q : Finset (Blob X)} {a : Blob X} (hQ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ P)
include hQ

/-- Blobs around other blobs do not matter for the fields outside the twigs. -/
theorem fieldsOutside_eq_of_not_minimal (ha : ¬Minimal (· ∈ Q) a) {x : S.Field X}
    (hx : S.IsCut Q x ∧ S.bd x ∈ C) (hx' : S.IsCut P x ∧ S.bd x ∈ C) :
    fieldsOutside (outside ⟨x, hx'⟩) = fieldsOutside (outside ⟨x, hx⟩) := by
  have hPQ := LocalRelations.subset_of_forall hQ
  refine Set.Subset.antisymm ?_ ?_
  · rintro y ⟨hy, h⟩
    suffices ∀ b c : CutField C P, Relation.EqvGen _ b c → (S.IsCut Q b.1 ↔ S.IsCut Q c.1) ∧
        ∀ (hb : S.IsCut Q b.1 ∧ S.bd b.1 ∈ C) (hc : S.IsCut Q c.1 ∧ S.bd c.1 ∈ C),
          outside ⟨b.1, hb⟩ = outside ⟨c.1, hc⟩ by
      obtain ⟨h₁, h₂⟩ := this _ _ (Quot.eqvGen_exact h)
      exact ⟨⟨h₁.2 hx.1, hy.2⟩, h₂ _ _⟩
    intro b c hbc
    induction hbc with
    | rel b c hbc =>
      obtain ⟨⟨t, ht⟩, e, hc⟩ := hbc
      have ht' := LocalRelations.minimal_of_not_lt hQ ht fun h =>
        ha (LocalRelations.minimal_of_lt hQ ht h)
      have h1 : S.SameOutside t.map b.1 c.1 := hc ▸ b.2.1.sameOutside_replace ht e
      refine ⟨⟨fun hb => hc ▸ hb.replace ht' e, fun hb => ?_⟩, fun hb hc =>
        outside_eq_of_sameOutside ht' h1⟩
      rw [← replace_restrict_eq b.2.1 ht.1 h1.symm]
      exact hb.replace ht' _
    | refl b => exact ⟨Iff.rfl, fun _ _ => rfl⟩
    | symm b c _ ih => exact ⟨ih.1.symm, fun hb hc => (ih.2 hc hb).symm⟩
    | trans b c d _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hb hd =>
        (ih.2 hb ⟨ih.1.1 hb.1, c.2.2⟩).trans (ih'.2 _ hd)⟩
  · rintro y ⟨hy, h⟩
    suffices ∀ b c : CutField C Q, Relation.EqvGen _ b c →
        outside ⟨b.1, b.2.1.mono hPQ, b.2.2⟩ = outside (Q := P) ⟨c.1, c.2.1.mono hPQ, c.2.2⟩ from
      ⟨⟨hy.1.mono hPQ, hy.2⟩, this _ _ (Quot.eqvGen_exact h)⟩
    intro b c hbc
    induction hbc with
    | rel b c hbc =>
      obtain ⟨⟨t, ht⟩, e, hc⟩ := hbc
      exact Quot.sound ⟨⟨t, LocalRelations.minimal_of_ne hQ ht fun h => ha (h ▸ ht)⟩, e, hc⟩
    | refl b => rfl
    | symm b c _ ih => exact ih.symm
    | trans b c d _ _ ih ih' => exact ih.trans ih'

/-- The fields outside the twigs, after the field on one of them has been chosen. -/
theorem mem_fieldsOutside_replace (haP : a ∉ P) (ha : Minimal (· ∈ Q) a)
    (hP : ∀ b, Minimal (· ∈ P) b → ¬a < b) {x : S.Field X} (hx : S.IsCut Q x ∧ S.bd x ∈ C)
    {e : S.Field a.ball} (he : S.bd (S.restrict a x) = S.bd e)
    (hx' : S.IsCut P (S.replace a e x) ∧ S.bd (S.replace a e x) ∈ C) {y : S.Field X} :
    y ∈ fieldsOutside (outside ⟨S.replace a e x, hx'⟩) ↔
      y ∈ fieldsOutside (outside ⟨x, hx⟩) ∧ S.restrict a y = e := by
  have hPQ := LocalRelations.subset_of_forall hQ
  constructor
  · rintro ⟨hy, h⟩
    suffices ∀ b c : CutField C P, Relation.EqvGen _ b c → (S.IsCut Q b.1 ↔ S.IsCut Q c.1) ∧
        ∀ (hb : S.IsCut Q b.1 ∧ S.bd b.1 ∈ C) (hc : S.IsCut Q c.1 ∧ S.bd c.1 ∈ C),
          outside ⟨b.1, hb⟩ = outside ⟨c.1, hc⟩ ∧ S.restrict a b.1 = S.restrict a c.1 by
      obtain ⟨h₁, h₂⟩ := this _ _ (Quot.eqvGen_exact h)
      have hx'' := hx.1.replace ha e
      obtain ⟨h₃, h₄⟩ := h₂ ⟨h₁.2 hx'', hy.2⟩ ⟨hx'', hx'.2⟩
      exact ⟨⟨⟨h₁.2 hx'', hy.2⟩, h₃.trans (Quot.sound ⟨⟨a, ha⟩, e, rfl⟩).symm⟩,
        h₄.trans (hx.1.restrict_replace_self ha he)⟩
    intro b c hbc
    induction hbc with
    | rel b c hbc =>
      obtain ⟨⟨t, ht⟩, f, hc⟩ := hbc
      have ht' := LocalRelations.minimal_of_not_lt hQ ht (hP t ht)
      have h1 : S.SameOutside t.map b.1 c.1 := hc ▸ b.2.1.sameOutside_replace ht f
      refine ⟨⟨fun hb => hc ▸ hb.replace ht' f, fun hb => ?_⟩, fun hb hc' =>
        ⟨outside_eq_of_sameOutside ht' h1, ?_⟩⟩
      · rw [← replace_restrict_eq b.2.1 ht.1 h1.symm]
        exact hb.replace ht' _
      · rw [hc, hb.1.restrict_replace ht' ha.1 fun h => haP (ha.eq_of_le ht'.1 h ▸ ht.1)]
    | refl b => exact ⟨Iff.rfl, fun _ _ => ⟨rfl, rfl⟩⟩
    | symm b c _ ih => exact ⟨ih.1.symm, fun hb hc => ⟨(ih.2 hc hb).1.symm, (ih.2 hc hb).2.symm⟩⟩
    | trans b c d _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hb hd =>
        have hc := ⟨ih.1.1 hb.1, c.2.2⟩
        ⟨(ih.2 hb hc).1.trans (ih'.2 hc hd).1, (ih.2 hb hc).2.trans (ih'.2 hc hd).2⟩⟩
  · rintro ⟨⟨hy, h⟩, rfl⟩
    suffices ∀ b c : CutField C Q, Relation.EqvGen _ b c →
        (S.bd (S.restrict a b.1) = S.bd (S.restrict a c.1)) ∧
        ∀ f : S.Field a.ball, S.bd (S.restrict a b.1) = S.bd f →
        ∀ (hb : S.IsCut P (S.replace a f b.1) ∧ S.bd (S.replace a f b.1) ∈ C)
          (hc : S.IsCut P (S.replace a f c.1) ∧ S.bd (S.replace a f c.1) ∈ C),
        outside ⟨_, hb⟩ = outside ⟨_, hc⟩ by
      have hy' : S.replace a (S.restrict a y) y = y := hy.1.replace_restrict_self ha
      have hyP : S.IsCut P y ∧ S.bd y ∈ C := ⟨hy.1.mono hPQ, hy.2⟩
      refine ⟨hyP, ?_⟩
      have h1 := (this _ _ (Quot.eqvGen_exact h)).2 _ rfl (hy'.symm ▸ hyP) hx'
      refine Eq.trans ?_ h1
      congr 2
      exact hy'.symm
    intro b c hbc
    induction hbc with
    | rel b c hbc =>
      obtain ⟨⟨t, ht⟩, g, hc⟩ := hbc
      refine ⟨(hc ▸ b.2.1.bd_restrict_replace ht ha.1 g).symm, fun f hf hb hc' => ?_⟩
      obtain rfl | hta := eq_or_ne t a
      · congr 2
        rw [hc, b.2.1.replace_replace ht hf]
      · refine Quot.sound ⟨⟨t, LocalRelations.minimal_of_ne hQ ht hta⟩, g, ?_⟩
        change S.replace a f c.1 = S.replace t g (S.replace a f b.1)
        rw [hc, b.2.1.replace_comm ha ht hta.symm]
    | refl b => exact ⟨rfl, fun _ _ _ _ => rfl⟩
    | symm b c _ ih => exact ⟨ih.1.symm, fun f hf hb hc => (ih.2 f (ih.1.trans hf) hc hb).symm⟩
    | trans b c d _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun f hf hb hd => ?_⟩
      have hc : S.IsCut P (S.replace a f c.1) ∧ S.bd (S.replace a f c.1) ∈ C :=
        ⟨(c.2.1.replace ha f).mono hPQ, (bd_replace a f c.1).symm ▸ c.2.2⟩
      exact (ih.2 f hf hb hc).trans (ih'.2 f (ih.1.symm.trans hf) hc hd)

end Outside

variable {K : Type w} [Field K] (U : LocalRelations S K)

/-- A product over the twigs. -/
theorem prod_twig {Q : Finset (Blob X)} (f : Blob X → K) :
    ∏ t : Twig Q, f t.1 = ∏ t ∈ Q.filter fun t => Minimal (· ∈ Q) t, f t :=
  (Finset.prod_subtype _ (fun t => by
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp fun h => h.1) f).symm

/-- The fields on `X` as labelled diagrams without blobs. -/
def emptyToFields (C : Set (S.Field X.boundary)) :
    (U.labels C).obj (op ∅) →ₗ[K] (S.Field X →₀ K) :=
  (exists_labels_embedding (U := U) (C := C) (Q := ∅)).choose

/-- The combination of fields that a labelled diagram gives after forgetting all blobs. -/
def toFields (C : Set (S.Field X.boundary)) (Q : Finset (Blob X)) :
    U.Labels C Q →ₗ[K] (S.Field X →₀ K) :=
  (emptyToFields U C ∘ₗ SignedTuples.res (U.labels C) (Finset.empty_subset Q) :
    (U.labels C).obj (op Q) →ₗ[K] (S.Field X →₀ K))

variable {U}

theorem toFields_res {P Q : Finset (Blob X)} (h : P ⊆ Q) (z : (U.labels C).obj (op Q)) :
    toFields U C P (SignedTuples.res (U.labels C) h z) = toFields U C Q z :=
  congrArg _ (SignedTuples.res_res (U.labels C) h (Finset.empty_subset P) z)

theorem res_labels {P Q : Finset (Blob X)} {a : Blob X} (haP : a ∉ P)
    (hQ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ P) (h : P ⊆ Q) :
    SignedTuples.res (U.labels C) h = U.forget C haP hQ :=
  congrArg ModuleCat.Hom.hom (FinsetFunctor.functor_map
    (V := fun Q => ModuleCat.of K (U.Labels C Q))
    (δ := fun _ _ _ ha h => ModuleCat.ofHom (U.forget C ha h)) _ haP hQ _)

theorem toFields_forget {P Q : Finset (Blob X)} {a : Blob X} (haP : a ∉ P)
    (hQ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ P) (z : U.Labels C Q) :
    toFields U C P (U.forget C haP hQ z) = toFields U C Q z :=
  (congrArg (fun f => toFields U C P (f z))
    (res_labels haP hQ (LocalRelations.subset_of_forall hQ)).symm).trans (toFields_res _ z)

/-- The combination of fields given by a diagram. -/
theorem toFields_diagram (Q : Finset (Blob X)) {x : S.Field X}
    {v : ∀ b : Blob X, S.Field b.ball →₀ K} (hx : U.IsDiagram C Q x v) (y : S.Field X) :
    toFields U C Q (U.diagram C Q x v) y =
      if y ∈ fieldsOutside (outside ⟨x, hx.1⟩) then ∏ t : Twig Q, v t.1 (S.restrict t.1 y)
      else 0 := by
  induction Q using Finset.strongInduction generalizing x v with
  | H Q ih =>
    obtain rfl | ⟨b, hb⟩ := Q.eq_empty_or_nonempty
    · exact (congrArg (fun z => emptyToFields U C z y)
        (SignedTuples.res_refl (U.labels C) ∅ (U.diagram C ∅ x v))).trans
        ((exists_labels_embedding (U := U) (C := C) (Q := ∅)).choose_spec.2.2 x v hx y)
    by_cases hQ : ∃ a ∈ Q, ¬Minimal (· ∈ Q) a
    · obtain ⟨a, ha, ha'⟩ := hQ
      have hQ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ Q.erase a := fun b => by grind
      have hx' := LocalRelations.isDiagram_of_not_minimal hQ hx ha'
      rw [← toFields_forget (Finset.notMem_erase a Q) hQ, (U.isForget_forget C _ _).eq hx hQ ha',
        ih _ (Finset.erase_ssubset ha) hx', fieldsOutside_eq_of_not_minimal hQ ha' hx.1]
      simp only [prod_twig fun t => v t (S.restrict t y)]
      refine if_congr Iff.rfl (Finset.prod_congr (Finset.ext fun t => ?_) fun _ _ => rfl) rfl
      simp only [Finset.mem_filter]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := LocalRelations.minimal_of_not_lt hQ h.2 fun hat => ha'
          (LocalRelations.minimal_of_lt hQ h.2 hat)
        exact ⟨this.1, this⟩
      · have := LocalRelations.minimal_of_ne hQ h.2 fun hat => ha' (hat ▸ h.2)
        exact ⟨this.1, this⟩
    · push Not at hQ
      have hb' := hQ b hb
      have hQb : ∀ c, c ∈ Q ↔ c = b ∨ c ∈ Q.erase b := fun c => by grind
      have hP : ∀ c, Minimal (· ∈ Q.erase b) c → ¬b < c := fun c hc =>
        (hQ c (Finset.mem_of_mem_erase hc.1)).not_lt hb
      have hx' := LocalRelations.isDiagram_replace hQb hx hb' hP
      rw [← toFields_forget (Finset.notMem_erase b Q) hQb, (U.isForget_forget C _ _).sum hx hb' hP,
        map_finsuppSum, Finsupp.sum_apply]
      have key : ∀ e ∈ (v b).support, toFields U C (Q.erase b)
          (v b e • U.diagram C (Q.erase b) (S.replace b e x) v) y =
          if S.restrict b y = e then if y ∈ fieldsOutside (outside ⟨x, hx.1⟩) then
            ∏ t : Twig Q, v t.1 (S.restrict t.1 y) else 0 else 0 := fun e he => by
        have he' := (U.bd_eq_of_mem (hx.2 b hb') e he).symm
        rw [map_smul, Finsupp.smul_apply, ih _ (Finset.erase_ssubset hb) (hx' e)]
        simp only [mem_fieldsOutside_replace hQb (Finset.notMem_erase b Q) hb' hP hx.1 he']
        by_cases h : S.restrict b y = e
        · subst h
          simp only [and_true, if_true]
          split_ifs
          · simp only [prod_twig fun t => v t (S.restrict t y)]
            have hf : ∀ P ⊆ Q, (P.filter fun t => Minimal (· ∈ P) t) = P := fun P hP =>
              Finset.filter_true_of_mem fun t ht => ⟨ht, fun c hc h => (hQ t (hP ht)).2 (hP hc) h⟩
            rw [hf _ (Finset.erase_subset b Q), hf Q subset_rfl, smul_eq_mul,
              Finset.mul_prod_erase Q (fun t => v t (S.restrict t y)) hb]
          · exact smul_zero _
        · rw [if_neg fun h' => h h'.2, if_neg h, smul_zero]
      rw [Finsupp.sum, Finset.sum_congr rfl key, Finset.sum_ite_eq]
      split_ifs with h h'
      · rfl
      · rfl
      · refine (Finset.prod_eq_zero (Finset.mem_univ (⟨b, hb'⟩ : Twig Q)) ?_).symm
        exact Finsupp.notMem_support_iff.1 h
      · rfl

theorem toFields_eq (Q : Finset (Blob X)) :
    toFields U C Q = (exists_labels_embedding (U := U) (C := C) (Q := Q)).choose :=
  LocalRelations.labels_hom_ext fun x v hx => Finsupp.ext fun y => (toFields_diagram Q hx y).trans
    ((exists_labels_embedding (U := U) (C := C) (Q := Q)).choose_spec.2.2 x v hx y).symm

theorem toFields_injective (Q : Finset (Blob X)) : Injective (toFields U C Q) := by
  rw [toFields_eq]
  exact (exists_labels_embedding (U := U) (C := C) (Q := Q)).choose_spec.1

theorem range_toFields (Q : Finset (Blob X)) :
    LinearMap.range (toFields U C Q) = (ownCuts U X).labels {x | S.bd x ∈ C} Q := by
  rw [toFields_eq]
  exact (exists_labels_embedding (U := U) (C := C) (Q := Q)).choose_spec.2.1

end FurtherProofs.BlobGluing

end
