/-
Gluing two arcs of the boundary of a page that is cut into a disc.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.PageCut

/-!
# Gluing arcs in the boundary of a cut page

A map that glues two disjoint arcs of the binding of a page, and nothing else, makes a new page.
If the old page is cut into a disc along arcs that miss the two glued ones, the new one is cut into
the same disc along the images of these arcs and the glued arc.

## Main results

* `FarFloer.Contact.IsPageCut.exists_lift`: an arc of the binding that misses the cuts lifts to the
  circle.
* `FarFloer.Contact.IsPageCut.glue`: the new page is cut into a disc.
-/

open Set Metric

noncomputable section

namespace FarFloer.Contact.IsPageCut

variable {M M' : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace M'] {κ : Type*}
  {B : Set M} {π : M → ℂ} {Q : ℂ → M} {a : κ × Bool → ℝ → ℂ} {α : κ → ℝ → M}

omit [T2Space M] in
/-- A point of the page off the arcs has at most one point of the disc over it. -/
theorem eq_of_apply_eq (h : IsPageCut B π Q a α) {x y : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1)
    (hy : y ∈ closedBall (0 : ℂ) 1) (he : Q x = Q y) (hα : ∀ i, Q x ∉ α i '' Icc (-1) 1) :
    x = y := by
  rcases h.eq_or_of_apply_eq hx hy he with e | ⟨i, b, s, hs, rfl, -⟩
  · exact e
  · exact absurd ⟨s, hs, (h.apply_side i b s hs).symm⟩ (hα i)

/-- An arc of the binding that misses the cuts lifts to the circle. -/
theorem exists_lift (h : IsPageCut B π Q a α) {p : ℝ → M} (hp : ContinuousOn p (Icc (-1) 1))
    (hpB : MapsTo p (Icc (-1) 1) B)
    (hpα : ∀ i, Disjoint (p '' Icc (-1) 1) (α i '' Icc (-1) 1)) :
    ∃ q : ℝ → ℂ, ContinuousOn q (Icc (-1) 1) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, ‖q s‖ = 1 ∧ Q (q s) = p s := by
  have hex : ∀ s ∈ Icc (-1 : ℝ) 1, ∃ x ∈ closedBall (0 : ℂ) 1, Q x = p s := fun s hs => by
    simpa [mem_image] using h.image_eq.symm.subset (Or.inl (hpB hs))
  choose! q hq hQ using hex
  refine ⟨q, continuousOn_iff_isClosed.2 fun C hC => ?_, fun s hs =>
    ⟨((h.mem_iff (hq s hs)).1 (hQ s hs ▸ hpB hs)).1, hQ s hs⟩⟩
  have hK : IsClosed (Q '' (closedBall 0 1 ∩ C)) :=
    (((isCompact_closedBall _ _).inter_right hC).image_of_continuousOn
      (h.continuousOn.mono inter_subset_left)).isClosed
  obtain ⟨u, hu, e⟩ := continuousOn_iff_isClosed.1 hp _ hK
  refine ⟨u, hu, e ▸ ?_⟩
  ext s
  refine and_congr_left fun hs => ⟨fun hc => ⟨q s, ⟨hq s hs, hc⟩, hQ s hs⟩, ?_⟩
  rintro ⟨x, ⟨hx, hc⟩, hxs⟩
  have := h.eq_of_apply_eq hx (hq s hs) (hxs.trans (hQ s hs).symm) fun i hi =>
    Set.disjoint_left.1 (hpα i) ⟨s, hs, hxs.symm⟩ hi
  exact (this ▸ hc : q s ∈ C)

/-- **Gluing two arcs of the boundary of a page that is cut into a disc.** -/
theorem glue (h : IsPageCut B π Q a α) {B' : Set M'} {π' : M' → ℂ} {Ψ : M → M'}
    {p : Bool → ℝ → M} (hΨ : ContinuousOn Ψ (B ∪ {x | π x = -1}))
    (himage : Ψ '' (B ∪ {x | π x = -1}) = B' ∪ {x | π' x = -1})
    (hp : ∀ b, ContinuousOn (p b) (Icc (-1) 1)) (hpi : ∀ b, InjOn (p b) (Icc (-1) 1))
    (hpB : ∀ b, MapsTo (p b) (Icc (-1) 1) B)
    (hpp : Disjoint (p true '' Icc (-1) 1) (p false '' Icc (-1) 1))
    (hpα : ∀ b i, Disjoint (p b '' Icc (-1) 1) (α i '' Icc (-1) 1))
    (hglue : ∀ s ∈ Icc (-1 : ℝ) 1, Ψ (p true s) = Ψ (p false s))
    (hinj : ∀ {x y}, x ∈ B ∪ {x | π x = -1} → y ∈ B ∪ {x | π x = -1} → Ψ x = Ψ y →
      x = y ∨ ∃ b, ∃ s ∈ Icc (-1 : ℝ) 1, x = p b s ∧ y = p (!b) s)
    (hB : ∀ {x}, x ∈ B ∪ {x | π x = -1} → (Ψ x ∈ B' ↔ x ∈ B ∧ ∀ b, x ∉ p b '' Ioo (-1) 1)) :
    ∃ a' : Option κ × Bool → ℝ → ℂ, (∀ i b, a' (some i, b) = a (i, b)) ∧
      IsPageCut B' π' (Ψ ∘ Q) a' fun i s => i.elim (Ψ (p true s)) fun i => Ψ (α i s) := by
  choose q hqc hq using fun b => h.exists_lift (hp b) (hpB b) (hpα b)
  have hmem : MapsTo Q (closedBall 0 1) (B ∪ {x | π x = -1}) :=
    fun x hx => h.image_eq.subset ⟨x, hx, rfl⟩
  have hqD : ∀ b, ∀ s ∈ Icc (-1 : ℝ) 1, q b s ∈ closedBall (0 : ℂ) 1 := fun b s hs =>
    mem_closedBall_zero_iff.2 (hq b s hs).1.le
  -- a point over one of the two arcs is on its lift
  have huniq : ∀ {x b s}, x ∈ closedBall (0 : ℂ) 1 → s ∈ Icc (-1 : ℝ) 1 → Q x = p b s →
      x = q b s := fun {x b s} hx hs e =>
    h.eq_of_apply_eq hx (hqD b s hs) (e.trans (hq b s hs).2.symm) fun i hi =>
      Set.disjoint_left.1 (hpα b i) ⟨s, hs, e.symm⟩ hi
  have hqa : ∀ b p', Disjoint (q b '' Icc (-1) 1) (a p' '' Icc (-1) 1) := fun b p' => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
    exact Set.disjoint_left.1 (hpα b p'.1) ⟨s, hs, rfl⟩
      ⟨t, ht, by rw [← h.apply_side p'.1 p'.2 t ht, ← (hq b s hs).2, ← e]⟩
  have hqq : Disjoint (q true '' Icc (-1) 1) (q false '' Icc (-1) 1) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
    exact Set.disjoint_left.1 hpp ⟨s, hs, rfl⟩
      ⟨t, ht, by rw [← (hq true s hs).2, ← (hq false t ht).2, e]⟩
  refine ⟨fun i => i.1.elim (q i.2) fun j => a (j, i.2), fun _ _ => rfl, ?_⟩
  constructor
  · exact hΨ.comp h.continuousOn hmem
  · rw [image_comp, h.image_eq, himage]
  · rintro ⟨_ | i, b⟩
    exacts [hqc b, h.continuousOn_side (i, b)]
  · rintro ⟨_ | i, b⟩
    · exact fun s hs t ht e => hpi b hs ht (by
        rw [← (hq b s hs).2, ← (hq b t ht).2]
        exact congrArg Q e)
    · exact h.injOn_side (i, b)
  · rintro ⟨_ | i, b⟩ s hs
    exacts [(hq b s hs).1, h.norm_side (i, b) s hs]
  · rintro ⟨_ | i, b⟩ ⟨_ | j, c⟩ hne
    · cases b <;> cases c
      exacts [absurd rfl hne, hqq.symm, hqq, absurd rfl hne]
    · exact hqa b (j, c)
    · exact (hqa c (i, b)).symm
    · exact h.disjoint_side fun e => hne (by simpa using e)
  · rintro (_ | i) b s hs
    · cases b
      · exact (congrArg Ψ (hq false s hs).2).trans (hglue s hs).symm
      · exact congrArg Ψ (hq true s hs).2
    · exact congrArg Ψ (h.apply_side i b s hs)
  · intro x y hx hy e
    rcases hinj (hmem hx) (hmem hy) e with e | ⟨b, s, hs, e₁, e₂⟩
    · exact (h.eq_or_of_apply_eq hx hy e).imp_right fun ⟨i, r⟩ => ⟨some i, r⟩
    · exact Or.inr ⟨none, b, s, hs, huniq hx hs e₁, huniq hy hs e₂⟩
  · intro x hx
    have hb : ∀ b, Q x ∈ p b '' Ioo (-1) 1 ↔ x ∈ q b '' Ioo (-1) 1 := fun b =>
      ⟨fun ⟨s, hs, e⟩ => ⟨s, hs, (huniq hx (Ioo_subset_Icc_self hs) e.symm).symm⟩,
        fun ⟨s, hs, e⟩ => ⟨s, hs, by rw [← e, (hq b s (Ioo_subset_Icc_self hs)).2]⟩⟩
    rw [Function.comp_apply, hB (hmem hx), h.mem_iff hx, and_assoc]
    simp only [hb]
    refine and_congr_right fun _ => ⟨?_, fun hh => ⟨fun p' => hh (some p'.1, p'.2), fun b =>
      hh (none, b)⟩⟩
    rintro ⟨h₁, h₂⟩ ⟨_ | i, b⟩
    exacts [h₂ b, h₁ (i, b)]

end FarFloer.Contact.IsPageCut
