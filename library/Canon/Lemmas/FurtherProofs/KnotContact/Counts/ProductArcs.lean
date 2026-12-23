/-
The arcs of the discs of a cobordism with two positive punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LeibnizArcs
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleCobordisms

/-!
# Arcs of the discs of a cobordism with two positive punctures

Take a chord of degree zero to the knot from the point and one of degree one to the point from the
knot.  The letters of the buildings of a cobordism with these positive punctures are pure, and the
discs with these letters lie on arcs, which are directed by the signs of the discs.

## Main results

* `KnotContact.Cobordism.IsGenericProduct.isPure_chord`, `isPure_chord_hanging`,
  `isPure_chord_covered`, `isPure_chord_left`, `isPure_chord_right`: the letters of the discs of
  buildings.
* `KnotContact.Cobordism.IsGenericProduct.isPure`: the letters of buildings.
* `KnotContact.Cobordism.IsGenericProduct.exists_hasDiscArcs`: the arcs of discs.

Role: lemma.
-/

open Set
open Multiplicative (toAdd)

noncomputable section

namespace KnotContact

open Compactness Gluing DiscKind.Count

/-- A word of degree zero that ends on the torus has pure letters. -/
private theorem IsComposable.isPure_of_sum_eq_zero {K : SpaceKnot} {p : Space} {s t : Prop} {k : ℕ}
    {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)} {b : Fin k → LinkChord K p}
    (h : IsComposable s t β b) (hb : ∑ i, (b i).degree = 0) (ht : t) (i : Fin k) :
    (b i).IsPure := by
  have h1 (i) : (b i).degree = 0 := Finset.sum_eq_zero_iff.1 hb i (Finset.mem_univ i)
  exact h.isPure (h1 i) (fun j _ => h1 j) fun _ => ht

namespace Cobordism.IsGenericProduct

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {M₁ : CountData K₁ p₁ (LinkChord K₁ p₁)}
  {M₀ : CountData K₀ p₀ (LinkChord K₀ p₀)}
  {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord}
  {cocap₁ : LinkChord K₁ p₁ → EndOperator} {cocap₀ : LinkChord K₀ p₀ → EndOperator}
  {F : (C.countKind M₁ M₀ τ).Count} {G : (C.countProductKind M₁ M₀ τ cocap₁).Count}
  {C₀ : (M₀.kind J₀).Count} {P₁ : (M₁.productKind cocap₁ J₁).Count}
  {P₀ : (M₀.productKind cocap₀ J₀).Count} {a : LinkChord K₁ p₁ × LinkChord K₁ p₁}
  {w : ChordWord (LinkChord K₀ p₀)} {m : ℤ}

/-- The letters of a disc with two positive punctures are pure. -/
theorem isPure_chord (i : G.index a) (j) :
    ((C.countProductKind M₁ M₀ τ cocap₁).chord (G.disc i) j).IsPure := by
  obtain ⟨-, h1, -⟩ := (G.disc i).2.2.2
  exact h1.2.2 j

variable (h : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀)
include h

/-- The letters of a disc on top at infinity have degree zero. -/
theorem degree_chord_left (ha : a.1.degree = 0) (t : Joined F P₀ a w m) (i) :
    ((C.countKind M₁ M₀ τ).chord (F.disc t.1.left) i).degree = 0 :=
  Finset.sum_eq_zero_iff.1
    ((h.hasPathWords h.lower_product.exponent_eq F _ t.1.left).2.1.trans ha) i (Finset.mem_univ i)

/-- The letters of a disc on top at the second positive puncture have degree zero, but for that
where the other discs hang. -/
theorem degree_chord_right (ha : a.2.degree = 1) (t : Joined F P₀ a w m) :
    ((C.countKind M₁ M₀ τ).chord (F.disc t.1.right) t.1.rightEnd).degree = 1 ∧
      ∀ i ≠ t.1.rightEnd, ((C.countKind M₁ M₀ τ).chord (F.disc t.1.right) i).degree = 0 := by
  have h1 : ∑ i, ((C.countKind M₁ M₀ τ).chord (F.disc t.1.right) i).degree = 1 :=
    (h.hasPathWords h.lower_product.exponent_eq F _ t.1.right).2.1.trans ha
  have h2 : 0 < ((C.countKind M₁ M₀ τ).chord (F.disc t.1.right) t.1.rightEnd).degree :=
    LinkChord.degree_pos_of_notMem fun ⟨s, hs, _⟩ =>
      h.lower.hasMorseLinkChords.notMem s
        (hs.trans (CountData.IsGenericProduct.sorts t.1.centre).2.1.2.1)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t.1.rightEnd)] at h1
  exact ⟨by omega, fun i hi => Finset.sum_eq_zero_iff.1 (by omega :
    ∑ i ∈ Finset.univ.erase t.1.rightEnd,
      ((C.countKind M₁ M₀ τ).chord (F.disc t.1.right) i).degree = 0) i (by simpa using hi)⟩

/-- The letters of a disc on top are pure, but for that where the other discs hang. -/
theorem isPure_chord_left (ha : a.1.degree = 0) (t : Joined F P₀ a w m) {i}
    (hi : i ≠ t.1.leftEnd) : ((C.countKind M₁ M₀ τ).chord (F.disc t.1.left) i).IsPure := by
  have h1 := h.degree_chord_left ha t
  refine (h.hasPathWords h.lower_product.exponent_eq F _ t.1.left).1.isPure (h1 i)
    (fun j _ => h1 j) fun h2 => (hi (Fin.ext ?_)).elim
  have := t.1.leftEnd_add_one
  omega

theorem isPure_chord_right (ha : a.2.degree = 1) (h₂ : a.2.IsFromKnot) (t : Joined F P₀ a w m) {i}
    (hi : i ≠ t.1.rightEnd) : ((C.countKind M₁ M₀ τ).chord (F.disc t.1.right) i).IsPure := by
  have h1 := (h.degree_chord_right ha t).2
  refine (h.hasPathWords h.lower_product.exponent_eq F _ t.1.right).1.isPure (h1 i hi)
    (fun j hj => h1 j fun h2 => ?_) fun _ => h₂.1
  have := t.1.rightEnd_eq
  rw [h2] at hj
  omega

/-- The letters of a disc hanging at a letter are pure. -/
theorem isPure_chord_hanging (ha : a.1.degree + a.2.degree = 1) (t : G.Hanging C₀ a w m) (i) :
    ((M₀.kind J₀).chord (C₀.disc t.1.2.2) i).IsPure := by
  have h0 := h.lower_product.exponent_eq
  obtain ⟨-, h1, -⟩ := h.hasPathWords_product h0 G _ t.1.1
  obtain ⟨h2, h3, -⟩ := h.lower_product.hasPathWords h0 C₀ _ t.1.2.2
  have h4 := Finset.single_le_sum
    (f := fun i => ((C.countProductKind M₁ M₀ τ cocap₁).chord (G.disc t.1.1) i).degree)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ t.1.2.1)
  dsimp only at h1 h3 h4
  exact h2.isPure_of_sum_eq_zero (by omega) (isPure_chord t.1.1 _).1 i

/-- The letters of discs that hang at the letters of a disc of the upper link are pure. -/
theorem isPure_chord_covered (ha : a.1.degree + a.2.degree = 1) (t : P₁.Covered F a w m) (j i) :
    ((C.countKind M₁ M₀ τ).chord (F.disc (t.1.2 j)) i).IsPure := by
  have h0 := h.lower_product.exponent_eq
  obtain ⟨-, h1, -⟩ := h.upper_product.hasPathWords_product (h.exponent_eq.trans h0) P₁ _ t.1.1
  obtain ⟨h2, h3, -⟩ := h.hasPathWords h0 F _ (t.1.2 j)
  have h4 := Finset.single_le_sum
    (f := fun i => ((M₁.productKind cocap₁ J₁).chord (P₁.disc t.1.1) i).degree)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  dsimp only at h1 h3 h4
  exact h2.isPure_of_sum_eq_zero (by omega)
    ((CountData.IsGenericProduct.sorts t.1.1).2.2 j).1 i

/-- **The letters of buildings are pure.** -/
theorem isPure (ha₀ : a.1.degree = 0) (ha' : a.2.degree = 1) (h₂ : a.2.IsFromKnot) {k : ℕ}
    {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)} {e : Fin k → LinkChord K₀ p₀}
    (t : G.Hanging C₀ a (alternatingWord β e) m ⊕ P₁.Covered F a (alternatingWord β e) m ⊕
      Joined F P₀ a (alternatingWord β e) m) (i) : (e i).IsPure := by
  classical
  have ha : a.1.degree + a.2.degree = 1 := by rw [ha₀, ha']
  let f (c : LinkChord K₀ p₀) : ℤ := if c.IsPure then 0 else 1
  have hf {c : LinkChord K₀ p₀} (hc : c.IsPure) : f c = 0 := if_pos hc
  have h1 : ∑ i, f (e i) = 0 := by
    rw [← toAdd_wordDegree_alternatingWord f β]
    rcases t with t | t | t
    · have h2 := t.toAdd_wordDegree (deg := f)
      rwa [C₀.top_eq, hf (isPure_chord t.1.1 _),
        Finset.sum_eq_zero fun i _ => hf (isPure_chord t.1.1 i),
        Finset.sum_eq_zero fun i _ => hf (h.isPure_chord_hanging ha t i), add_zero, add_zero] at h2
    · rw [t.toAdd_wordDegree]
      exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ =>
        hf (h.isPure_chord_covered ha t j i)
    · have h2 := t.toAdd_wordDegree (deg := f)
      rw [P₀.top_eq, Finset.sum_eq_zero fun i _ =>
          hf ((CountData.IsGenericProduct.sorts t.1.centre).2.2 i),
        Finset.sum_eq_single_of_mem _ (Finset.mem_univ t.1.leftEnd) fun i _ hi =>
          hf (h.isPure_chord_left ha₀ t hi),
        Finset.sum_eq_single_of_mem _ (Finset.mem_univ t.1.rightEnd) fun i _ hi =>
          hf (h.isPure_chord_right ha' h₂ t hi)] at h2
      linarith
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
    simp only [f]; split_ifs <;> simp).1 h1 i (Finset.mem_univ i)
  by_contra h3
  exact one_ne_zero ((if_neg h3).symm.trans h2)

/-- **The discs with two positive punctures and pure letters lie on arcs** with directions. -/
theorem exists_hasDiscArcs (h₁ : a.1.IsToKnot) (h₂ : a.2.IsFromKnot) {k : ℕ}
    {e : Fin k → LinkChord K₀ p₀} (he : ∀ i, (e i).IsPure)
    (hdeg : (a.1.degree + a.2.degree : ℤ) = ∑ i, ((e i).degree : ℤ) + 1) {f : Phase → ℝ}
    {κ R δ : ℝ} {N : Phase → Phase} (hκ : 0 < κ) (hG : IsGluingSetting (cobordismTargets C f κ)
      (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) N δ)
    (hD : ∀ {k : ℕ} (x : Fin k → ℝ) (u : ℂ → Phase) (c : LinkChord K₁ p₁)
      (e : Fin k → LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁), StrictMono x →
      (IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u (C.upperCylinder c false)
        (fun j => C.endCylinder (e j)) ↔
      IsEndDisc ⟨C.acs, f⟩ (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) x
        (.inr (.ofLinkChord c, false))
        (fun j => (e j).elim (fun b => .inl (.ofLinkChord b, false))
          fun a => .inr (.ofLinkChord a, true)) u)) :
    ∃ U κ', C.target.HasDiscArcs ⊥ (cobordismTargets C f κ) ⟨C.acs, f⟩
      (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) N δ (.inr (M₁.cylinder a.1))
      (Fin.snoc (fun i => .inl (M₀.cylinder (e i)))
        (Sum.map flipCylinder flipCylinder (.inr (M₁.cylinder a.2))) : Fin (k + 1) → _ ⊕ _)
      (C.upperCylinder (M₁.chord a.1) false) U ((M₁.chord a.1).radial J₁) (M₁.cap a.1)
      (Fin.snoc (α := fun _ => EndOperator) (fun i => M₀.cap (e i)) (cocap₁ a.2)) κ' 2 := by
  let b : Fin (k + 1) → LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁ :=
    Fin.snoc (fun i => .inl (e i)) (.inr a.2)
  have hv : (Fin.snoc (fun i => .inl (M₀.cylinder (e i)))
      (Sum.map flipCylinder flipCylinder (.inr (M₁.cylinder a.2))) : Fin (k + 1) → _ ⊕ _) =
      fun i => (b i).elim (fun b => .inl (.ofLinkChord b, false))
        fun a => .inr (.ofLinkChord a, true) := by
    refine funext (Fin.lastCases ?_ fun i => ?_) <;>
      simp [b, CountData.cylinder, flipCylinder, h.upper_product.chord_eq, h.lower_product.chord_eq]
  have hcap₁ (c) : IsCapping J₁ c (M₁.cap c) := by
    simpa only [h.upper_product.chord_eq] using h.upper.isCapping c
  have hcap₀ (c) : IsCapping J₀ c (M₀.cap c) := by
    simpa only [h.lower_product.chord_eq] using h.lower.isCapping c
  rw [hv, show M₁.cylinder a.1 = (.ofLinkChord a.1, false) by
    rw [CountData.cylinder, h.upper_product.chord_eq], h.upper_product.chord_eq]
  refine ⟨_, _, C.hasDiscArcs h.isShort h.lower.isAdmissible h.upper.isAdmissible
    h.lower.hasMorseLinkChords h.upper.hasMorseLinkChords (b := b)
    (fun {x u} hu => h.isRegular_product ⟨⟨k + 1, x, u, a.1, b, hu⟩, k,
      ⟨(a.2, e), rfl, ⟨h₁, h₂, he⟩, ?_, fun i => ?_⟩⟩) ?_ ?_ (hcap₁ _) ?_ hκ hG
        fun x u hx => hD x u _ _ hx⟩
  · simp [b]
  · simp [b]
  · simp only [Fin.sum_univ_castSucc, b, Fin.snoc_castSucc, Fin.snoc_last, Sum.elim_inl,
      Sum.elim_inr, Finset.sum_neg_distrib]
    linarith
  · refine Fin.lastCases (fun c h3 h4 => ?_) fun i c hi => ?_
    · obtain ⟨r, hr, -⟩ := h₂.1
      simp only [b, Fin.snoc_last, Sum.inr.injEq] at h3
      exact h.upper.hasMorseLinkChords.notMem r (hr.trans (h3 ▸ h4.symm.trans h₁.1.1))
    · simp [b] at hi
  · refine Fin.lastCases ?_ fun i => ?_
    · simpa [b] using (h.upper_product.isCocapping a.2 h₂).1
    · simpa [b] using hcap₀ (e i)

end Cobordism.IsGenericProduct

end KnotContact

end
