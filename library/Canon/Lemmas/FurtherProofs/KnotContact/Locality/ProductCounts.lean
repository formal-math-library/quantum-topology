/-
The products of two chords over the common part of two knots.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Relations
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.LinkCounts

/-!
# Products over the common part of two knots

If two knots agree over a part of space that contains the boundaries of the discs between two
chords, then the products of these chords agree in lowest degree.

## Main results

* `KnotContact.IsSignedCount.toDegreeZero_carry`
-/

noncomputable section

namespace KnotContact

variable {U : Set Space} {K K' : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- A word in letters of degree `0`. -/
private theorem toDegreeZero_alternatingWord {m : ℕ} (β : Fin (m + 1) → Multiplicative (ℤ × ℤ))
    (b : Fin m → AnyPureChord K p) (hb : ∀ i, (b i).1.degree = 0) :
    toDegreeZero (wordElement (alternatingWord β b)) =
      wordElement (alternatingWord β fun i => (⟨(b i).1, (b i).2, hb i⟩ : PureChord K p 0)) := by
  refine (wordHom_alternatingWord _ β b).trans ?_
  rw [← substWord_chordLetter, wordElement, ← substMap_of]
  exact congrArg (substMap β) (funext fun i => dif_pos (hb i))

/-- The letters of the discs that a product of lowest degree counts have degree `0`. -/
private theorem degree_eq_zero {v u : LinkChord K p} {D : LinkDisc K p J}
    (hD : IsProductDisc v u D) (hdeg : v.degree + u.degree = 1) {n : ℕ} (hn : n + 1 = D.arity)
    (i : Fin n) : (D.chord ⟨i, by omega⟩).degree = 0 := by
  obtain ⟨⟨-, _, h1, -, h2⟩, rfl, h3, -, h5⟩ := hD
  have h6 (i : Fin n) : D.isPositive (Fin.cast hn i.castSucc) = false := h2 _ (by simp [← hn])
  have h7 : (⟨D.arity - 1, by omega⟩ : Fin D.arity) = Fin.cast hn (Fin.last n) :=
    Fin.ext (by simp [← hn])
  have h8 : D.chord (Fin.cast hn (Fin.last n)) = u := h3 _ (by simpa using hn)
  rw [h7] at h1
  rw [LinkDisc.dimension, ← (finCongr hn).sum_comp, Fin.sum_univ_castSucc] at h5
  simp only [finCongr_apply, h6, h1, h8, if_true, Bool.false_eq_true, if_false,
    Finset.sum_neg_distrib, ← Nat.cast_sum] at h5
  exact Finset.sum_eq_zero_iff.1
    (by omega : ∑ i, (D.chord (Fin.cast hn i.castSucc)).degree = 0) i (Finset.mem_univ i)

/-- The arcs of a disc that a product counts, but for the last one, have their ends on the torus. -/
theorem IsProductDisc.endAt_mem {v u : LinkChord K p} {D : LinkDisc K p J}
    (hD : IsProductDisc v u D) (i : Fin D.arity) :
    (D.arcSource i.castSucc).1.endAt (D.arcSource i.castSucc).2 ∈ unitConormal K ∧
      (D.arcTarget i.castSucc).1.endAt (D.arcTarget i.castSucc).2 ∈ unitConormal K := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, -, -, h6, -⟩ := hD
  constructor
  · by_cases hi : 0 < (i.castSucc : ℕ)
    · have h7 : (i : ℕ) - 1 + 1 = i := Nat.sub_add_cancel hi
      rw [LinkDisc.arcSource, dif_pos hi, h5 _ (by dsimp only [Fin.val_castSucc]; omega)]
      exact (h6 _ (by dsimp only [Fin.val_castSucc]; omega)).1
    · rw [LinkDisc.arcSource, dif_neg hi]
      exact h1.2
  · rw [LinkDisc.arcTarget, dif_pos (show (i.castSucc : ℕ) < D.arity from i.2)]
    obtain hi | hi := Nat.lt_or_ge ((i : ℕ) + 1) D.arity
    · rw [h5 _ (by dsimp only [Fin.val_castSucc]; omega)]
      exact (h6 _ hi).2
    · have h7 : (⟨i.castSucc, i.2⟩ : Fin D.arity) = ⟨D.arity - 1, by omega⟩ :=
        Fin.ext (by dsimp only [Fin.val_castSucc]; omega)
      rw [h7, h3]
      exact h4.1

/-- A disc that a product counts is one for the other knot, too. -/
theorem isProductDisc_carry (h : AgreesOver U K K') (hp : ∀ s, K' 0 s ≠ p) {v u : LinkChord K p}
    (hv : v.IsOver U) (hu : u.IsOver U) (D : LinkDisc K p J) (hD : D.IsOver U) :
    IsProductDisc (v.carry h hv) (u.carry h hu) (D.carry h hD) ↔ IsProductDisc v u D := by
  refine and_congr (D.isProductShape_carry h hp hD) (and_congr (LinkChord.carry_inj h hD.top hv)
    (and_congr (forall_congr' fun i => imp_congr_right fun _ =>
      LinkChord.carry_inj h (hD.chord i) hu) (and_congr (forall_congr' fun i =>
        imp_congr_right fun _ => (D.chord i).isPure_carry h hp (hD.chord i)) ?_)))
  rw [D.dimension_carry h hp hD]

open Classical in
/-- **The product of two chords over the common part of two knots**, in lowest degree, if the
boundaries of its discs lie there. -/
theorem IsSignedCount.toDegreeZero_carry (h : AgreesOver U K K') (h' : AgreesOver U K' K)
    (hp : ∀ s, K' 0 s ≠ p) {cap cocap : LinkChord K p → EndOperator}
    {cap' cocap' : LinkChord K' p → EndOperator}
    (hcap : ∀ c (hc : c.IsOver U), cap' (c.carry h hc) = cap c ∧ cocap' (c.carry h hc) = cocap c)
    {v u : LinkChord K p} (hv : v.IsOver U) (hu : u.IsOver U) (hdeg : v.degree + u.degree = 1)
    (hU : ∀ D : LinkDisc K p J, IsProductDisc v u D → D.IsOver U)
    (hU' : ∀ D : LinkDisc K' p J, IsProductDisc (v.carry h hv) (u.carry h hu) D → D.IsOver U)
    {N N' : ℝ → Space} {coord : LinkChord K p → Bool → ℝ × ℝ}
    {coord' : LinkChord K' p → Bool → ℝ × ℝ}
    (hW : ∀ (D : LinkDisc K p J) (hD : D.IsOver U), IsProductDisc v u D → ∀ (i : Fin D.arity) γ,
      D.HasArcClass N coord i.castSucc γ → (D.carry h hD).HasArcClass N' coord' i.castSucc γ)
    {f : PureChord K p 0 → PureChord K' p 0}
    (hf : ∀ c (hc : c.1.IsOver U), (f c).1 = c.1.carry h hc)
    {x : ChordAlgebra (AnyPureChord K p)}
    (hx : IsSignedCount cap cocap (IsProductDisc (J := J) v u) (HasProductWord N coord)
      wordElement x) {x' : ChordAlgebra (AnyPureChord K' p)}
    (hx' : ∀ y, IsSignedCount cap' cocap' (IsProductDisc (J := J) (v.carry h hv) (u.carry h hu))
      (HasProductWord N' coord') wordElement y → y = x') :
    toDegreeZero x' = wordHom (fun c => wordElement (chordLetter (f c))) (toDegreeZero x) := by
  -- the letters as those of the other knot
  let g : ChordWord (AnyPureChord K p) →* ChordWord (AnyPureChord K' p) :=
    Monoid.Coprod.map (MonoidHom.id _) (FreeMonoid.lift fun c =>
      if hc : c.1.IsOver U then FreeMonoid.of ⟨c.1.carry h hc, (c.1.isPure_carry h hp hc).2 c.2⟩
      else 1)
  have hg {m : ℕ} (β : Fin (m + 1) → Multiplicative (ℤ × ℤ)) (b : Fin m → AnyPureChord K p)
      (hb : ∀ i, (b i).1.IsOver U) : g (alternatingWord β b) = alternatingWord β fun i =>
        (⟨(b i).1.carry h (hb i), ((b i).1.isPure_carry h hp (hb i)).2 (b i).2⟩ :
          AnyPureChord K' p) := by
    simp [g, alternatingWord, map_list_prod, List.map_ofFn, Function.comp_def, hb]
  -- the words as those of the other disc
  have hw (D : LinkDisc K p J) (hD : D.IsOver U) (hvu : IsProductDisc v u D)
      (w : ChordWord (AnyPureChord K p)) (hw : HasProductWord N coord D w) :
      HasProductWord N' coord' (D.carry h hD) (g w) ∧ toDegreeZero (wordElement (g w)) =
        wordHom (fun c => wordElement (chordLetter (f c))) (toDegreeZero (wordElement w)) := by
    obtain ⟨m, hm, β, b, ⟨h1, h2, h3⟩, rfl⟩ := hw
    have h4 (i : Fin m) : (b i).1 = D.chord ⟨i, by omega⟩ := by
      rw [← (h2 i).2]
      congr 1
      simp
    have hb (i) : (b i).1.IsOver U := h4 i ▸ hD.chord _
    have hb' (i) : (b i).1.degree = 0 := h4 i ▸ degree_eq_zero hvu hdeg hm i
    rw [hg β b hb]
    refine ⟨⟨m, hm, β, _, ⟨h1, fun i => ⟨(h2 i).1, ?_⟩, fun i => ?_⟩, rfl⟩, ?_⟩
    · exact (LinkChord.carry_inj h (hD.chord _) (hb i)).2 (h2 i).2
    · exact hW D hD hvu ⟨0 + i, by omega⟩ _ (h3 i)
    · rw [toDegreeZero_alternatingWord β b hb', toDegreeZero_alternatingWord β _ fun i =>
        ((b i).1.degree_carry h hp (hb i)).trans (hb' i)]
      refine Eq.symm ((wordHom_alternatingWord _ β _).trans ?_)
      rw [← substWord_chordLetter, wordElement, ← substMap_of]
      refine congrArg (substMap β) (funext fun i => ?_)
      exact congrArg (fun c => wordElement (chordLetter c)) (Subtype.ext (hf _ (hb i)))
  rw [← hx' _ (hx.carry h h' hU hU' (isProductDisc_carry h hp hv hu)
    (MonoidAlgebra.mapDomainRingHom ℤ g).toAddMonoidHom g (fun _ => 1)
    fun D hD hvu σ w hσ hDw => ⟨?_, (hw D hD hvu w hDw).1, ?_⟩)]
  · obtain ⟨n, D, σ, w, h1, -, -, rfl⟩ := hx
    simp only [map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    rw [← (hw (D i) (hU _ (h1 i).1) (h1 i).1 _ (h1 i).2.2).2]
    congr 1
    simp [wordElement]
  · rw [one_mul]
    exact (D.hasSign_carry h hp hD hcap σ).2 hσ
  · simp [wordElement]

end KnotContact

end
