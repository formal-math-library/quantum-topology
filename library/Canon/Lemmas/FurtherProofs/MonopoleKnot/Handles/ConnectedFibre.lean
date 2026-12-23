/-
Connected fibres in a crosswise gluing.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Regluing

/-!
# Connected fibres in a crosswise gluing

Two spaces are cut along the middle of a collar each and glued crosswise.  A function that is
constant along the collars has connected fibres on the result if its fibres are connected in the
first space and, without a thick collar, in the second one.

## Main results

* `InstantonKnot.IsReglued.isPreconnected_fibre`
-/

noncomputable section

open Set Function Topology Filter

namespace FurtherProofs.InstantonKnot

/-- **Fibres of a crosswise gluing are connected** if that of the first space is so and that of the
second one without the thick collar. -/
theorem IsReglued.isPreconnected_fibre {S Y₁ Y₂ Z : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace Y₁] [T2Space Y₁] [TopologicalSpace Y₂] [TopologicalSpace Z]
    {u₁ : S × ℝ → Y₁} {u₂ : S × ℝ → Y₂} {v₁ v₂ : S × ℝ → Z} {Ψ : Y₁ ⊕ Y₂ ≃ Z}
    (X : IsReglued
      (fun q : (S ⊕ S) × ℝ => Sum.map (fun p => u₁ (p, q.2)) (fun p => u₂ (p, q.2)) q.1)
      (fun q => Sum.elim (fun p => v₁ (p, q.2)) (fun p => v₂ (p, q.2)) q.1)
      (Homeomorph.sumComm S S) Ψ) {s : ℝ} (hs : 0 < s) {A : Set Y₁} {B : Set Y₂} {C : Set S}
    (h₁ : ∀ p, ∀ t ∈ Icc (-s) s, (u₁ (p, t) ∈ A ↔ p ∈ C))
    (h₂ : ∀ p, ∀ t ∈ Icc (-s) s, (u₂ (p, t) ∈ B ↔ p ∈ C)) (hA : IsPreconnected A)
    (hC : C.Nonempty) (hB : IsPreconnected (B \ u₂ '' (univ ×ˢ Ioo (-s) s))) :
    IsPreconnected {z | Sum.elim (· ∈ A) (· ∈ B) (Ψ.symm z)} := by
  classical
  have hu₁ : IsOpenEmbedding u₁ := .of_comp _ .inl
    (X.isOpenEmbedding_source.comp (IsOpenEmbedding.inl.prodMap .id))
  have hu₂ : IsOpenEmbedding u₂ := .of_comp _ .inr
    (X.isOpenEmbedding_source.comp (IsOpenEmbedding.inr.prodMap .id))
  have hv₁ : Continuous v₁ := X.isOpenEmbedding_target.continuous.comp
    (f := fun p : S × ℝ => (Sum.inl p.1, p.2)) (by fun_prop)
  have hv₂ : Continuous v₂ := X.isOpenEmbedding_target.continuous.comp
    (f := fun p : S × ℝ => (Sum.inr p.1, p.2)) (by fun_prop)
  have e₁ (p) (t : ℝ) (ht : t ≤ 0) : Ψ (.inl (u₁ (p, t))) = v₁ (p, t) :=
    X.apply_of_nonpos (.inl p) t ht
  have e₂ (p) (t : ℝ) (ht : t ≤ 0) : Ψ (.inr (u₂ (p, t))) = v₂ (p, t) :=
    X.apply_of_nonpos (.inr p) t ht
  have e₃ (p) (t : ℝ) (ht : 0 < t) : Ψ (.inr (u₂ (p, t))) = v₁ (p, t) :=
    X.apply_of_pos (.inr p) t ht
  have e₄ (p) (t : ℝ) (ht : 0 < t) : Ψ (.inl (u₁ (p, t))) = v₂ (p, t) :=
    X.apply_of_pos (.inl p) t ht
  set E : Set Z := {z | Sum.elim (· ∈ A) (· ∈ B) (Ψ.symm z)}
  have hl (y) : Ψ (.inl y) ∈ E ↔ y ∈ A := by simp [E]
  have hr (y) : Ψ (.inr y) ∈ E ↔ y ∈ B := by simp [E]
  have hv (p) (hp : p ∈ C) (t : ℝ) (ht : t ∈ Icc (-s) s) : v₁ (p, t) ∈ E ∧ v₂ (p, t) ∈ E := by
    obtain ht' | ht' := le_or_gt t 0
    · rw [← e₁ p t ht', ← e₂ p t ht', hl, hr]
      exact ⟨(h₁ p t ht).2 hp, (h₂ p t ht).2 hp⟩
    · rw [← e₃ p t ht', ← e₄ p t ht', hl, hr]
      exact ⟨(h₂ p t ht).2 hp, (h₁ p t ht).2 hp⟩
  have hcont {y : Y₁} (hy : y ∉ range fun p => u₁ (p, 0)) : ContinuousAt (fun x => Ψ (.inl x)) y :=
    (X.continuousAt _ fun ⟨p, hp⟩ => by
      obtain p | p := p
      exacts [hy ⟨p, Sum.inl_injective hp⟩, Sum.inr_ne_inl hp]).comp continuous_inl.continuousAt
  have hcont' {y : Y₂} (hy : y ∉ range fun p => u₂ (p, 0)) :
      ContinuousAt (fun x => Ψ (.inr x)) y :=
    (X.continuousAt _ fun ⟨p, hp⟩ => by
      obtain p | p := p
      exacts [Sum.inl_ne_inr hp, hy ⟨p, Sum.inr_injective hp⟩]).comp continuous_inr.continuousAt
  have h0 : (0 : ℝ) ∈ Ioo (-s) s := ⟨neg_lt_zero.2 hs, hs⟩
  have hs₁ : s ∈ Icc (-s) s := ⟨by linarith, le_rfl⟩
  have hs₂ : -s ∈ Icc (-s) s := ⟨le_rfl, by linarith⟩
  refine isPreconnected_of_forall_constant fun f hf => ?_
  obtain ⟨p₀, hp₀⟩ := hC
  -- the second space
  have hside (p) (hp : p ∈ C) (t : ℝ) (ht : t ∈ Icc (-s) s) (ht' : t ∉ Ioo (-s) s) :
      u₂ (p, t) ∈ B \ u₂ '' (univ ×ˢ Ioo (-s) s) := by
    refine ⟨(h₂ p t ht).2 hp, ?_⟩
    rintro ⟨⟨q, r⟩, ⟨-, hr⟩, hq⟩
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (hu₂.injective hq)
    exact ht' hr
  have hB' : ∀ y ∈ B \ u₂ '' (univ ×ˢ Ioo (-s) s),
      f (Ψ (.inr y)) = f (Ψ (.inr (u₂ (p₀, s)))) := fun y hy =>
    hB.constant (f := fun y => f (Ψ (.inr y))) (fun y hy =>
      (hf _ ((hr y).2 hy.1)).comp (f := fun y => Ψ (.inr y)) (hcont' fun ⟨p, hp⟩ =>
        hy.2 ⟨(p, 0), ⟨trivial, h0⟩, hp⟩).continuousWithinAt fun y hy => (hr y).2 hy.1)
      hy (hside p₀ hp₀ s hs₁ fun h => h.2.false)
  have hv' (p) (hp : p ∈ C) (t : ℝ) (ht : t ∈ Icc (-s) s) :
      f (v₁ (p, t)) = f (Ψ (.inr (u₂ (p₀, s)))) ∧ f (v₂ (p, t)) = f (Ψ (.inr (u₂ (p₀, s)))) := by
    constructor
    · rw [← hB' _ (hside p hp s hs₁ fun h => h.2.false), e₃ p s hs]
      exact isPreconnected_Icc.constant (f := fun t => f (v₁ (p, t)))
        (hf.comp (hv₁.comp (.prodMk_right p)).continuousOn fun t ht => (hv p hp t ht).1) ht hs₁
    · rw [← hB' _ (hside p hp (-s) hs₂ fun h => h.1.false), e₂ p (-s) (by linarith)]
      exact isPreconnected_Icc.constant (f := fun t => f (v₂ (p, t)))
        (hf.comp (hv₂.comp (.prodMk_right p)).continuousOn fun t ht => (hv p hp t ht).2) ht hs₂
  -- the first space
  set c := f (Ψ (.inr (u₂ (p₀, s))))
  have hO : IsOpen (u₁ '' (univ ×ˢ Ioo (-s) s)) := hu₁.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hM : IsClosed (range fun p => u₁ (p, 0)) :=
    (isCompact_range (hu₁.continuous.comp (by fun_prop))).isClosed
  have hin : ∀ y ∈ A ∩ u₁ '' (univ ×ˢ Ioo (-s) s), f (Ψ (.inl y)) = c := by
    rintro _ ⟨hy, ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩⟩
    have ht' := Ioo_subset_Icc_self ht
    have hp := (h₁ p t ht').1 hy
    obtain h3 | h3 := le_or_gt t 0
    exacts [(congrArg f (e₁ p t h3)).trans (hv' p hp t ht').1,
      (congrArg f (e₄ p t h3)).trans (hv' p hp t ht').2]
  let f₁ : Y₁ → Bool := fun y => if y ∈ u₁ '' (univ ×ˢ Ioo (-s) s) then c else f (Ψ (.inl y))
  have hf₁ : ∀ y ∈ A, f₁ y = f (Ψ (.inl y)) := fun y hy => by
    by_cases h3 : y ∈ u₁ '' (univ ×ˢ Ioo (-s) s)
    exacts [(if_pos h3).trans (hin y ⟨hy, h3⟩).symm, if_neg h3]
  have hc₁ : ContinuousOn f₁ A := fun y hy => by
    by_cases h3 : y ∈ u₁ '' (univ ×ˢ Ioo (-s) s)
    · refine (continuousAt_const (y := c)).congr ?_ |>.continuousWithinAt
      filter_upwards [hO.mem_nhds h3] with z hz using (if_pos hz).symm
    · exact ((hf _ ((hl y).2 hy)).comp (f := fun y => Ψ (.inl y)) (hcont fun ⟨p, hp⟩ =>
        h3 ⟨(p, 0), ⟨trivial, h0⟩, hp⟩).continuousWithinAt fun y hy => (hl y).2 hy).congr
        hf₁ (hf₁ y hy)
  have hA' : ∀ y ∈ A, f (Ψ (.inl y)) = c := fun y hy => by
    have h3 : u₁ (p₀, 0) ∈ A := (h₁ p₀ 0 (Ioo_subset_Icc_self h0)).2 hp₀
    rw [← hf₁ y hy, hA.constant hc₁ hy h3]
    exact if_pos ⟨(p₀, 0), ⟨trivial, h0⟩, rfl⟩
  have key : ∀ z ∈ E, f z = c := fun z hz => by
    obtain ⟨y | y, rfl⟩ := Ψ.surjective z
    · exact hA' y ((hl y).1 hz)
    · have hy := (hr y).1 hz
      by_cases h3 : y ∈ u₂ '' (univ ×ˢ Ioo (-s) s)
      · obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := h3
        have ht' := Ioo_subset_Icc_self ht
        have hp := (h₂ p t ht').1 hy
        obtain h3 | h3 := le_or_gt t 0
        exacts [(congrArg f (e₂ p t h3)).trans (hv' p hp t ht').2,
          (congrArg f (e₃ p t h3)).trans (hv' p hp t ht').1]
      · exact hB' y ⟨hy, h3⟩
  exact fun x hx y hy => (key x hx).trans (key y hy).symm

end FurtherProofs.InstantonKnot
