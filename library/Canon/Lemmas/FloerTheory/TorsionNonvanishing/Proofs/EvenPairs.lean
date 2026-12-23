/-
The windings of an even frame are even.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.EvenPairs
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FamilyPeriodic
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SlideCircle

/-!
# The windings of an even frame

Each null combination of the circles of a winding is a combination of the boundaries of the
periodic domains of the frame.  So all windings are even pairs if these boundaries are even.  Even
pairs are preserved by homeomorphisms, whatever the order and the parametrisations of the circles.

## Main results

* `FloerTheory.TorsionNonvanishing.IsNullCombination.exists_of_homeomorph`: null combinations follow
  homeomorphisms.
* `FloerTheory.TorsionNonvanishing.IsEvenPair.of_homeomorph`: so do even pairs.
* `FloerTheory.TorsionNonvanishing.WindFrame.isEvenPair_core`: a frame with periodic domains of even
  boundary is an even pair.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsWinding.isEvenPair`: so are its windings.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

/-- Sums of multiples of null combinations are null. -/
theorem IsNullCombination.sum_smul {S ι : Type} [TopologicalSpace S] [Fintype ι] {g : ℕ}
    {a b : Fin g → Circle → S} {ha : ∀ i, Continuous (a i)} {hb : ∀ i, Continuous (b i)}
    {x y : ι → Fin g → ℤ} (h : ∀ q, IsNullCombination ha hb (x q) (y q)) (c : ι → ℤ) :
    IsNullCombination ha hb (∑ q, c q • x q) (∑ q, c q • y q) := fun u => by
  have key (w : ι → Fin g → ℤ) (v : Fin g → ℤ) :
      ∑ i, (∑ q, c q • w q) i * v i = ∑ q, c q * ∑ i, w q i * v i := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    exact Finset.sum_comm
  rw [key, key, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun q _ => by rw [← mul_add, h q u, mul_zero]

section Homeomorph

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {g g' : ℕ}
  {a b : Fin g → Circle → S} {a' b' : Fin g' → Circle → S'} {z w : S} {z' w' : S'}

/-- Attaching circles with the same images under a homeomorphism correspond, and the degrees along
them agree up to signs. -/
theorem exists_equiv_sign (e : S ≃ₜ S') (ha : IsAttachingFamily a z) (ha' : IsAttachingFamily a' z')
    (h : range (fun i => range (e ∘ a i)) = range (range ∘ a')) :
    ∃ (σ : Fin g ≃ Fin g') (s : Fin g → ℤ), (∀ i, s i * s i = 1) ∧ ∀ i (u : C(S, Circle)),
      Circle.degree ((u.comp (e.symm : C(S', S))).comp
          ⟨a' (σ i), ha'.isCurveFamily.continuous (σ i)⟩) =
        s i * Circle.degree (u.comp ⟨a i, ha.isCurveFamily.continuous i⟩) := by
  have key {n : ℕ} {T : Type} {c : Fin n → Circle → T}
      (hc : Pairwise (Disjoint on (range ∘ c))) : Injective (range ∘ c) := fun i j hij =>
    by_contra fun hne => by
      have : Disjoint (range (c i)) (range (c j)) := hc hne
      rw [show range (c j) = range (c i) from hij.symm, disjoint_self] at this
      exact (range_nonempty (c i)).ne_empty this
  have hσ (i) : ∃ j, range (a' j) = range (e ∘ a i) := h.subset (mem_range_self i)
  choose σ hσ using hσ
  have hinj : Injective σ := fun i j hij => key ha.2.1 (e.injective.image_injective (by
    show e '' range (a i) = e '' range (a j)
    rw [← range_comp, ← range_comp, ← hσ i, ← hσ j, hij]))
  have hsurj : Surjective σ := fun j => by
    obtain ⟨i, hi⟩ := h.symm.subset (mem_range_self j)
    exact ⟨i, key ha'.2.1 ((hσ i).trans hi)⟩
  choose s hs hd using fun i => exists_sign_degree_comp
    (γ := ⟨a i, ha.isCurveFamily.continuous i⟩)
    (δ := (e.symm : C(S', S)).comp ⟨a' (σ i), ha'.isCurveFamily.continuous (σ i)⟩)
    (ha.1 i).isEmbedding.injective (e.symm.injective.comp (ha'.1 _).isEmbedding.injective) (by
      show range (e.symm ∘ a' (σ i)) = range (a i)
      rw [range_comp, hσ, range_comp, ← image_comp, e.symm_comp_self, image_id])
  exact ⟨.ofBijective σ ⟨hinj, hsurj⟩, s, hs, hd⟩

/-- **Null combinations follow homeomorphisms**, whatever the order and the parametrisations of the
circles, and the parities of their sums stay. -/
theorem IsNullCombination.exists_of_homeomorph (e : S ≃ₜ S') (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b w) (ha' : IsAttachingFamily a' z') (hb' : IsAttachingFamily b' w')
    (hl : range (fun i => range (e ∘ a i)) = range (range ∘ a'))
    (hu : range (fun i => range (e ∘ b i)) = range (range ∘ b')) {x' y' : Fin g' → ℤ}
    {hac : ∀ i, Continuous (a' i)} {hbc : ∀ i, Continuous (b' i)}
    (h : IsNullCombination hac hbc x' y') : ∃ x y : Fin g → ℤ,
      IsNullCombination ha.isCurveFamily.continuous hb.isCurveFamily.continuous x y ∧
        (Even (∑ i, x i) ↔ Even (∑ i, x' i)) ∧ (Even (∑ i, y i) ↔ Even (∑ i, y' i)) := by
  obtain ⟨σ, s, hs, hσ⟩ := exists_equiv_sign e ha ha' hl
  obtain ⟨τ, t, ht, hτ⟩ := exists_equiv_sign e hb hb' hu
  have heven (ρ : Fin g ≃ Fin g') {r : Fin g → ℤ} (x : Fin g' → ℤ) (hr : ∀ i, r i * r i = 1) :
      Even (∑ i, r i * x (ρ i)) ↔ Even (∑ i, x i) := by
    rw [← ρ.sum_comp x, ← Int.even_sub, ← Finset.sum_sub_distrib]
    refine Finset.even_sum _ fun i _ => ?_
    rcases mul_self_eq_one_iff.1 (hr i) with h | h <;> rw [h]
    · simp
    · exact ⟨-x (ρ i), by ring⟩
  refine ⟨fun i => s i * x' (σ i), fun i => t i * y' (τ i), fun u => ?_, heven σ x' hs,
    heven τ y' ht⟩
  rw [← h (u.comp (e.symm : C(S', S))), ← σ.sum_comp, ← τ.sum_comp]
  simp only [hσ, hτ, mul_assoc, mul_left_comm, mul_comm]

/-- **Even pairs follow homeomorphisms**, whatever the order and the parametrisations of the
circles. -/
theorem IsEvenPair.of_homeomorph (h : IsEvenPair a b) (e : S ≃ₜ S') (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b w) (ha' : IsAttachingFamily a' z') (hb' : IsAttachingFamily b' w')
    (hl : range (fun i => range (e ∘ a i)) = range (range ∘ a'))
    (hu : range (fun i => range (e ∘ b i)) = range (range ∘ b')) : IsEvenPair a' b' := by
  intro _ _ x' y' hxy
  obtain ⟨x, y, h', hx, hy⟩ :=
    IsNullCombination.exists_of_homeomorph e ha hb ha' hb' hl hu hxy
  exact ⟨hx.1 (h _ _ _ _ h').1, hy.1 (h _ _ _ _ h').2⟩

end Homeomorph

namespace WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {d k : ℕ} {F : WindFrame X d k} {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ}

/-- **The null combinations of a winding** are combinations of the boundaries of the periodic
domains of the frame. -/
theorem IsWinding.exists_sum_eq (hw : F.IsWinding n h) {x y : Fin k → Fin d → ℤ}
    {hl : ∀ i, Continuous (F.lower i)} {hc : ∀ i, Continuous (F.core i)}
    (hxy : ∀ q, IsNullCombination hl hc (x q) (y q))
    (hy : ∀ p q, y q (F.idx p) = if p = q then -1 else 0) {x' y' : Fin d → ℤ}
    {hu : ∀ i, Continuous (F.family A n h i)} (hn : IsNullCombination hl hu x' y') :
    ∃ c : Fin k → ℤ, x' = ∑ q, c q • x q ∧ y' = ∑ q, c q • y q := by
  classical
  let c : Fin k → ℤ := fun q => if q ∈ A then -y' (F.idx q) else 0
  have hyi (p) : (∑ q, c q • y q) (F.idx p) = -c p := by simp [Finset.sum_apply, hy]
  have hnull : IsNullCombination hl hu (x' - ∑ q, c q • x q) (y' - ∑ q, c q • y q) := fun u => by
    have e₁ := hn u
    have e₂ := hw.sum_degree_family (A := A) F.isAttachingFamily_core.1 (∑ q, c q • y q)
      (fun i hi => by rw [hyi, show c i = 0 from if_neg hi, neg_zero]) u
    have e₃ := IsNullCombination.sum_smul hxy c u
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    linarith
  obtain ⟨h₁, h₂⟩ := hw.eq_zero_of_null hnull fun i hi => by
    rw [Pi.sub_apply, hyi, show c i = -y' (F.idx i) from if_pos hi, neg_neg, sub_self]
  exact ⟨c, sub_eq_zero.1 (funext h₁), sub_eq_zero.1 (funext h₂)⟩

/-- **The windings of an even frame are even pairs.** -/
theorem IsWinding.isEvenPair (hw : F.IsWinding n h) (hF : IsEvenPair F.lower F.core)
    (A : Finset (Fin k)) : IsEvenPair F.lower (F.family A n h) := by
  obtain ⟨x, y, hxy, -, -, hy⟩ := F.exists_frame_jumps
  intro hl hu x' y' hn
  obtain ⟨c, rfl, rfl⟩ := hw.exists_sum_eq hxy hy hn
  exact hF _ _ _ _ (IsNullCombination.sum_smul hxy c)

/-- **A frame is an even pair** if the jumps of each of its periodic domains have even sums. -/
theorem isEvenPair_core (hF : ∀ q (x y : Fin d → ℤ),
    (∀ i θ, F.lower i (Circle.exp θ) ∉ circleSet F.core →
      HasJump (F.periodic q) (F.lower i) θ (x i)) →
    (∀ j θ, F.core j (Circle.exp θ) ∉ circleSet F.lower →
      HasJump (F.periodic q) (F.core j) θ (y j)) → Even (∑ i, x i) ∧ Even (∑ j, y j)) :
    IsEvenPair F.lower F.core := by
  obtain ⟨x, y, hxy, hx, hy, hidx⟩ := F.exists_frame_jumps
  obtain ⟨δ, hδ, hwind⟩ := F.exists_isWinding 1
  have hw := hwind 0 fun j => ⟨contDiff_const, fun _ => rfl, fun t =>
    ⟨by simpa using hδ.le, by simp [hδ.le]⟩⟩
  intro hl hc x' y' hn
  obtain ⟨c, rfl, rfl⟩ := hw.exists_sum_eq (A := Finset.univ) hxy hidx (x' := x') (y' := y')
    (hu := (hw.isAttachingFamily _).isCurveFamily.continuous) fun u => by
      rw [← hn u, hw.sum_degree_family F.isAttachingFamily_core.1 y'
        fun i hi => absurd (Finset.mem_univ i) hi]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i q => c q * y q i)]
  simp only [← Finset.mul_sum]
  exact ⟨Finset.even_sum _ fun q _ => ((hF q _ _ (hx q) (hy q)).1).mul_left _,
    Finset.even_sum _ fun q _ => ((hF q _ _ (hx q) (hy q)).2).mul_left _⟩

end WindFrame

end FloerTheory.TorsionNonvanishing

end
