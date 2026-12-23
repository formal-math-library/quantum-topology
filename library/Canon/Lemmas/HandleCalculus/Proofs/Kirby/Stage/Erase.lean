/-
Cancelling pairs erased from a link in space.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.SpatialMoves
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.SelectComponents

/-!
# Pairs erased

In a link in space with dots let components `a l` with dots bound discs, each crossed once by
`b l`, which has no dot, and met otherwise only by pairs of greater index.  Then the diagram is
related by moves to that of the other components, the pairs being erased from the last.

## Main results

* `HandleCalculus.Calculus.moveEquivalent_selectComponents`: the pairs are erased.
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff
open Canon (SpatialFramedLink)

namespace HandleCalculus.Calculus

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {U : SpatialFramedLink}

/-- The component `b` crosses the disc once, transversally, and inside. -/
def CrossesOnce (U : SpatialFramedLink) (b : Fin U.numComponents) (Δ : ℂ → S3) : Prop :=
  ∃ z ∈ ball (0 : ℂ) 1, ∃ s : ℝ, (spatialLink U).toLink b s = Δ z ∧
    (∀ w ∈ closedBall (0 : ℂ) 1, ∀ t, (spatialLink U).toLink b t = Δ w → w = z) ∧
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((spatialLink U).toLink b) s (1 : ℝ) ∉
      range (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Δ z)

/-- Components in the numbering of the link of chosen components. -/
theorem spatialLink_selectComponents {m : ℕ} (ι : Fin m ↪ Fin U.numComponents) :
    (spatialLink U).toLink.sublink ι = (spatialLink (U.selectComponents ι)).toLink :=
  Knot.Link.ext fun _ _ => rfl

/-- Chosen components keep their discs. -/
theorem _root_.HandleCalculus.IsDottable.selectComponents {s : Set (Fin U.numComponents)}
    (h : IsDottable U s) {m : ℕ}
    (ι : Fin m ↪ Fin U.numComponents) : IsDottable (U.selectComponents ι) (ι ⁻¹' s) := by
  obtain ⟨h0, Δ, hΔ, hd⟩ := h
  refine ⟨fun i hi => h0 _ hi, fun i => Δ (ι i), fun i hi => ?_, fun i hi i' hi' hne =>
    hd _ hi _ hi' fun e => hne (ι.injective e)⟩
  exact ⟨(hΔ _ hi).1, (hΔ _ hi).2.1, (hΔ _ hi).2.2.1, fun t => (hΔ _ hi).2.2.2 t⟩

/-- One pair is erased. -/
theorem moveEquivalent_selectComponents_pair {s : Set (Fin U.numComponents)}
    (h : IsDottable U s) {a b : Fin U.numComponents} (hab : a ≠ b) (ha : a ∈ s) (hb : b ∉ s)
    {Δ : ℂ → S3} (hΔ : IsSpanningDisc (spatialLink U).toLink a Δ)
    (hmiss : ∀ c, c ≠ a → c ≠ b → ∀ t, (spatialLink U).toLink c t ∉ Δ '' closedBall 0 1)
    (honce : CrossesOnce U b Δ) {m : ℕ} (ι : Fin m ↪ Fin U.numComponents)
    (hι : range ι = {a, b}ᶜ) :
    KirbyDiagram.MoveEquivalent (spatialDiagram U s h)
      (spatialDiagram (U.selectComponents ι) (ι ⁻¹' s) (h.selectComponents ι)) := by
  refine Relation.EqvGen.symm _ _ (.rel _ _ (Or.inr (Or.inr (Or.inl ?_))))
  exact ⟨a, b, ι, hab, ha, hb, hι, spatialLink_selectComponents ι, fun _ => rfl, fun _ => Iff.rfl,
    Δ, hΔ, hmiss, honce⟩

/-- **The pairs are erased**, the last first, so a disc may be crossed by the pairs after it. -/
theorem moveEquivalent_selectComponents {k : ℕ} : ∀ {U : SpatialFramedLink}
    {s : Set (Fin U.numComponents)} (h : IsDottable U s)
    (a b : Fin k → Fin U.numComponents) (_ : Injective (Sum.elim a b)) (_ : ∀ l, a l ∈ s)
    (_ : ∀ l, b l ∉ s) (Δ : Fin k → ℂ → S3)
    (_ : ∀ l, IsSpanningDisc (spatialLink U).toLink (a l) (Δ l))
    (_ : ∀ l c, c ≠ a l → c ≠ b l → (∀ l', l < l' → c ≠ a l' ∧ c ≠ b l') →
      ∀ t, (spatialLink U).toLink c t ∉ Δ l '' closedBall 0 1)
    (_ : ∀ l, CrossesOnce U (b l) (Δ l)) {m : ℕ} (ι : Fin m ↪ Fin U.numComponents)
    (_ : range ι = (range (Sum.elim a b))ᶜ),
    KirbyDiagram.MoveEquivalent (spatialDiagram U s h)
      (spatialDiagram (U.selectComponents ι) (ι ⁻¹' s) (h.selectComponents ι)) := by
  induction k with
  | zero =>
    intro U s h a b _ _ _ _ _ _ _ m ι hι
    have hsurj : Surjective ι := fun x => by
      have : x ∈ range ι := by
        rw [hι]
        rintro ⟨p | p, -⟩ <;> exact p.elim0
      exact this
    let e : Fin m ≃ Fin U.numComponents := Equiv.ofBijective ι ⟨ι.injective, hsurj⟩
    refine .rel _ _ (Or.inl ⟨e, fun _ => false, ?_, fun _ => rfl, fun _ => Iff.rfl⟩)
    exact Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun _ _ => rfl)
  | succ k ih =>
    intro U s h a b hinj ha hb Δ hΔ hmiss honce m ι hι
    set P : Fin U.numComponents → Prop := fun c => c ≠ a (Fin.last k) ∧ c ≠ b (Fin.last k)
    have hab : a (Fin.last k) ≠ b (Fin.last k) := fun e =>
      Sum.inl_ne_inr (hinj (a₁ := .inl (Fin.last k)) (a₂ := .inr (Fin.last k)) e)
    let κ : Fin (Fintype.card {c // P c}) ↪ Fin U.numComponents :=
      (Fintype.equivFin {c // P c}).symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    have hκ : range κ = {a (Fin.last k), b (Fin.last k)}ᶜ := by
      ext c
      refine ⟨?_, fun hc => ⟨Fintype.equivFin _ ⟨c, fun e => hc (.inl e), fun e => hc (.inr e)⟩,
        by simp [κ]⟩⟩
      rintro ⟨i, rfl⟩ (e | e)
      · exact ((Fintype.equivFin {c // P c}).symm i).2.1 e
      · exact ((Fintype.equivFin {c // P c}).symm i).2.2 e
    have hne : ∀ p : Fin k ⊕ Fin k, P (Sum.elim a b (Sum.map Fin.castSucc Fin.castSucc p)) := by
      rintro (l | l) <;> refine ⟨fun e => ?_, fun e => ?_⟩
      · exact (Fin.castSucc_lt_last l).ne
          (Sum.inl_injective (hinj (a₁ := .inl l.castSucc) (a₂ := .inl (Fin.last k)) e))
      · exact Sum.inl_ne_inr (hinj (a₁ := .inl l.castSucc) (a₂ := .inr (Fin.last k)) e)
      · exact Sum.inr_ne_inl (hinj (a₁ := .inr l.castSucc) (a₂ := .inl (Fin.last k)) e)
      · exact (Fin.castSucc_lt_last l).ne
          (Sum.inr_injective (hinj (a₁ := .inr l.castSucc) (a₂ := .inr (Fin.last k)) e))
    choose pre hpre using fun p => (hκ.symm.subset
      (fun h' => h'.elim (hne p).1 (hne p).2) : Sum.elim a b _ ∈ range κ)
    have hpre_inj : Injective pre := fun p q e => by
      have := congrArg κ e
      rw [hpre, hpre] at this
      exact Sum.map_injective.2 ⟨Fin.castSucc_injective k, Fin.castSucc_injective k⟩ (hinj this)
    have hικ : ∀ i, ι i ∈ range κ := fun i => by
      rw [hκ]
      have hi : ι i ∉ range (Sum.elim a b) := hι.subset (mem_range_self i)
      rintro (e | e)
      exacts [hi ⟨.inl (Fin.last k), e.symm⟩, hi ⟨.inr (Fin.last k), e.symm⟩]
    choose ι' hι' using hικ
    have hι'inj : Injective ι' := fun i i' e => ι.injective (by rw [← hι', ← hι', e])
    have hcomp : ∀ i, κ (ι' i) = ι i := hι'
    have hrange : range ι' = (range (Sum.elim (pre ∘ Sum.inl) (pre ∘ Sum.inr)))ᶜ := by
      rw [Sum.elim_comp_inl_inr]
      ext x
      constructor
      · rintro ⟨i, rfl⟩ ⟨p, hp⟩
        exact hι.subset (mem_range_self i) ⟨_, (hpre p).symm.trans ((congrArg κ hp).trans (hι' i))⟩
      · intro hx
        obtain ⟨i, hi⟩ : κ x ∈ range ι := by
          rw [hι]
          rintro ⟨p, hp⟩
          obtain ⟨q, rfl⟩ : ∃ q, p = Sum.map Fin.castSucc Fin.castSucc q := by
            have hx' : κ x ∈ ({a (Fin.last k), b (Fin.last k)}ᶜ : Set _) :=
              hκ.subset (mem_range_self x)
            rcases p with l | l
            · induction l using Fin.lastCases with
              | last => exact absurd (Or.inl hp.symm) hx'
              | cast l => exact ⟨.inl l, rfl⟩
            · induction l using Fin.lastCases with
              | last => exact absurd (Or.inr hp.symm) hx'
              | cast l => exact ⟨.inr l, rfl⟩
          exact hx ⟨q, κ.injective ((hpre q).trans hp)⟩
        exact ⟨i, κ.injective ((hι' i).trans hi)⟩
    have hsum : Sum.elim (pre ∘ Sum.inl) (pre ∘ Sum.inr) = pre := Sum.elim_comp_inl_inr _
    have hinj' : Injective (Sum.elim (pre ∘ Sum.inl) (pre ∘ Sum.inr)) := hsum.symm ▸ hpre_inj
    refine (moveEquivalent_selectComponents_pair h hab (ha _) (hb _) (hΔ _)
      (fun c hca hcb => hmiss _ c hca hcb fun l' hl' => absurd hl' (Fin.le_last l').not_gt)
      (honce _) κ hκ).trans _ _ _ ?_
    have key := ih (h.selectComponents κ) (pre ∘ Sum.inl) (pre ∘ Sum.inr) hinj'
      (fun l => show κ (pre (.inl l)) ∈ s by rw [hpre]; exact ha _)
      (fun l => show κ (pre (.inr l)) ∉ s by rw [hpre]; exact hb _)
      (fun l => Δ l.castSucc)
      (fun l => ⟨(hΔ _).1, (hΔ _).2.1, (hΔ _).2.2.1, fun t =>
        show Δ l.castSucc (Complex.exp (t * Complex.I)) =
          (spatialLink U).toLink (κ (pre (.inl l))) t by rw [hpre]; exact (hΔ _).2.2.2 t⟩)
      (fun l c hca hcb hlater => hmiss _ (κ c)
        (fun e => hca (κ.injective (e.trans (hpre (.inl l)).symm)))
        (fun e => hcb (κ.injective (e.trans (hpre (.inr l)).symm))) fun l' hl' => by
          induction l' using Fin.lastCases with
          | last =>
            have hc : κ c ∈ ({a (Fin.last k), b (Fin.last k)}ᶜ : Set _) :=
              hκ.subset (mem_range_self c)
            exact ⟨fun e => hc (.inl e), fun e => hc (.inr e)⟩
          | cast l' =>
            have hll := hlater l' (Fin.castSucc_lt_castSucc_iff.1 hl')
            exact ⟨fun e => hll.1 (κ.injective (e.trans (hpre (.inl l')).symm)),
              fun e => hll.2 (κ.injective (e.trans (hpre (.inr l')).symm))⟩)
      (fun l => by
        have e : (spatialLink (U.selectComponents κ)).toLink (pre (.inr l)) =
            (spatialLink U).toLink (b l.castSucc) :=
          show (spatialLink U).toLink (κ (pre (.inr l))) = _ by rw [hpre]; rfl
        obtain ⟨z, hz, t₀, h1, h2, h3⟩ := honce l.castSucc
        refine ⟨z, hz, t₀, ?_, fun w hw t ht => h2 w hw t ?_, ?_⟩
        · exact (congrFun e t₀).trans h1
        · exact (congrFun e t).symm.trans ht
        · show mfderiv _ _ ((spatialLink (U.selectComponents κ)).toLink (pre (.inr l))) t₀ _ ∉ _
          rw [e]
          exact h3)
      ⟨ι', hι'inj⟩ hrange
    obtain rfl : ι = ⟨fun i => κ (ι' i), κ.injective.comp hι'inj⟩ :=
      Function.Embedding.ext fun i => (hcomp i).symm
    exact key

end HandleCalculus.Calculus

end
