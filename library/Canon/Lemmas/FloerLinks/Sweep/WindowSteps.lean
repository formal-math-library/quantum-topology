/-
Windows of a sweep without marks inside, and pairs that trade a mark, as carried steps.
-/
import Canon.Lemmas.FloerLinks.SmallMove.Subdivision
import Canon.Lemmas.FloerLinks.Sweep.IsotopyStep
import Canon.Lemmas.FloerLinks.Sweep.StrandSlide
import Canon.Lemmas.FloerLinks.TangleMaps.Basic

/-!
# The windows of a sweep as carried steps

A chain map made of pieces in a disc keeps the degree at every crossing outside, so it keeps the
sum of the degrees at those inside.  Hence it keeps the degree at a crossing that is alone in the
disc, and two crossings made where there was none have degrees of sum zero.  So a pair made on one
side of a strand, moved with it, and removed with a marked crossing hands the mark on.

* `FloerLinks.Sweep.exists_isOuterPair`: plain segments outside are pairs.
* `FloerLinks.Sweep.sum_inner_eq`: the sum of the degrees inside is kept.
* `FloerLinks.Sweep.isCarried_of_isTangleMap`: windows with the marks outside, or one mark
  alone inside at both ends.
* `FloerLinks.Sweep.isCarried_pairBlock`: a pair made, moved and removed.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.FoamBetween FoamCat

noncomputable section

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' E E' : DrawnDiagram} {d d₁ d₂ d₃ : ℤ} {U U' : Set (ℝ × ℝ)} {k k' : ℕ}
  {α P : Type*}

/-- **A plain segment that leaves the disc is one of both diagrams.** -/
theorem exists_isOuterPair (hA : AgreeOutside D D' U k) {e : Fin D.numEdges} (he : D.IsPlain e)
    (hout : D.tail e ∉ U ∨ D.head e ∉ U) :
    ∃ e', D'.IsPlain e' ∧ IsOuterPair D D' U (.inl e) (.inl e') := by
  obtain ⟨-, -, -, hD, hD', hfit, hfit', hsegs, hcorner⟩ := hA
  obtain ⟨e', hn', heq⟩ := hsegs.subset
    ⟨e, fun h => hout.elim (fun ht => ht h.1) fun hh => hh h.2, rfl⟩
  obtain ⟨ht, hh⟩ := Prod.ext_iff.1 heq
  have he' : D'.IsPlain e' := fun c' => by
    by_cases hc : (c' : ℕ) < k
    · obtain ⟨h₁, -, h₃, -⟩ := hcorner ⟨c', hc.trans_le hfit.1⟩ c' rfl hc
      exact ⟨fun e₀ => (he _).1 (tail_injective D (by rw [h₁, e₀]; exact ht.symm)),
        fun e₀ => (he _).2 (tail_injective D (by rw [h₃, e₀]; exact ht.symm))⟩
    · obtain ⟨ho, hu⟩ := hfit'.2.2.2 c' (not_lt.1 hc)
      exact ⟨fun e₀ => hn' (e₀ ▸ ho), fun e₀ => hn' (e₀ ▸ hu)⟩
  exact ⟨e', he', fun r => by simp [DrawnDiagram.pieceThickness, he, hD e],
    fun r => by simp [DrawnDiagram.pieceThickness, he', hD' e'], ht.symm, hh.symm, hout⟩

/-- The crossings numbered from `k` on. -/
def innerCrossings (D : DrawnDiagram) (k : ℕ) : Finset (Fin D.numCrossings) :=
  Finset.univ.filter fun c => k ≤ (c : ℕ)

/-- A crossing is among them when its number is at least `k`. -/
theorem mem_innerCrossings {c : Fin D.numCrossings} : c ∈ innerCrossings D k ↔ k ≤ (c : ℕ) := by
  simp [innerCrossings]

/-- The degree of a state is that at the first `k` crossings and that at the others. -/
theorem stateDegree_eq_sum_add (hk : k ≤ D.numCrossings) (r : D.State) :
    D.stateDegree r = (∑ i : Fin k, crossingDegree D (Fin.castLE hk i) r) +
      ∑ c ∈ innerCrossings D k, crossingDegree D c r := by
  rw [stateDegree_eq_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    fun c : Fin D.numCrossings => (c : ℕ) < k]
  congr 1
  · rw [show Finset.univ.filter (fun c : Fin D.numCrossings => (c : ℕ) < k) =
      Finset.univ.map (Fin.castLEEmb hk) from ?_, Finset.sum_map]
    · rfl
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun h => ⟨⟨c, h⟩, rfl⟩, fun ⟨i, e⟩ => e ▸ i.2⟩
  · simp only [not_lt, innerCrossings]

/-- **The sum of the degrees inside is kept** where the degree and the crossings outside are. -/
theorem sum_inner_eq (hA : AgreeOutside D D' U k) {r : D.State} {r' : D'.State}
    (hs : SameOuter D D' k r r') (hd : D'.stateDegree r' = D.stateDegree r) :
    ∑ c ∈ innerCrossings D k, crossingDegree D c r =
      ∑ c ∈ innerCrossings D' k, crossingDegree D' c r' := by
  obtain ⟨-, -, -, -, -, hfit, hfit', -⟩ := id hA
  rw [stateDegree_eq_sum_add hfit.1, stateDegree_eq_sum_add hfit'.1,
    Finset.sum_congr rfl fun i _ => (crossingDegree_eq_of_sameOuter hA hs
      (c := Fin.castLE hfit.1 i) (c' := Fin.castLE hfit'.1 i) rfl i.2)] at hd
  linarith

/-- An entry of a map made of pieces joins states that agree outside. -/
theorem sameOuter_of_componentEntries {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    {f : GradedChainMap N D D' d} (hf : IsLocalMapWith U k tf f) {x : Coloured N D}
    {y : Coloured N D'} (h : componentEntries f x y ≠ 0) : SameOuter D D' k x.1 y.1 :=
  by_contra fun hs => component_ne_zero h ((hf x.1 y.1).1 hs)

/-- **A mark alone in the disc at both ends** keeps its degree, as those outside do. -/
theorem isMarkedMap_of_isLocalMapWith_single {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    {f : GradedChainMap N D D' d} {m : α → Fin D.numCrossings} {m' : α → Fin D'.numCrossings}
    (hA : AgreeOutside D D' U k) (hf : IsLocalMapWith U k tf f)
    (hm : ∀ a, (m a : ℕ) = m' a ∧
      ((m a : ℕ) < k ∨ D.numCrossings = k + 1 ∧ D'.numCrossings = k + 1)) :
    IsMarkedMap (markedDiagram N D m) (markedDiagram N D' m') (componentEntries f) where
  comm := componentEntries_comm f
  degree _ _ h := stateDegree_of_componentEntries h
  mark x y h a := by
    have hs := sameOuter_of_componentEntries hf h
    obtain ⟨e, hout | ⟨hD, hD'⟩⟩ := hm a
    · exact (crossingDegree_eq_of_sameOuter hA hs e hout).le
    by_cases hout : (m a : ℕ) < k
    · exact (crossingDegree_eq_of_sameOuter hA hs e hout).le
    have single : ∀ {D₁ : DrawnDiagram}, D₁.numCrossings = k + 1 → ∀ c : Fin D₁.numCrossings,
        k ≤ (c : ℕ) → innerCrossings D₁ k = {c} := by
      intro D₁ h₁ c hc
      ext x
      simp only [mem_innerCrossings, Finset.mem_singleton, Fin.ext_iff]
      omega
    have hsum := sum_inner_eq hA hs (stateDegree_of_componentEntries h)
    rw [single hD (m a) (not_lt.1 hout), single hD' (m' a) (e ▸ not_lt.1 hout),
      Finset.sum_singleton, Finset.sum_singleton] at hsum
    exact hsum.le

/-- **A window without marks inside is carried**, and so is one with one mark alone inside at
both ends.  The tracked pieces are joined by passages to pieces outside. -/
theorem isCarried_of_isTangleMap {f : GradedChainMap N D D' d} {m : α → Fin D.numCrossings}
    {m' : α → Fin D'.numCrossings} {π : P → D.Piece} {π' : P → D'.Piece}
    (hf : TangleMaps.IsTangleMap U k f)
    (hm : ∀ a, (m a : ℕ) = m' a ∧
      ((m a : ℕ) < k ∨ D.numCrossings = k + 1 ∧ D'.numCrossings = k + 1))
    (hπ : ∀ p, ∃ q q', Relation.EqvGen (IsPassage m) (π p) q ∧ IsOuterPair D D' U q q' ∧
      Relation.EqvGen (IsPassage m') q' (π' p)) :
    IsCarried f m m' π π' := by
  obtain ⟨hA, tf, hf, -⟩ := hf
  obtain ⟨-, -, -, hD, hD', -⟩ := id hA
  choose q q' h₁ h₂ h₃ using hπ
  have h : IsCarried f m m' q q' :=
    ⟨f, .refl f, isMarkedMap_of_isLocalMapWith_single hA hf hm,
      fun p => slidesTo_of_isLocalMapWith hA hf (h₂ p)⟩
  exact h.move (fun p => slidesTo_of_passages hD (h₁ p))
    fun p => slidesTo_of_passages hD' (h₃ p)

/-- Two crossings made where there was none have degrees of sum zero. -/
theorem crossingDegree_add_eq_zero (hA : AgreeOutside D E U k) (hD : D.numCrossings = k)
    {p q : Fin E.numCrossings} (hpq : p ≠ q)
    (hE : ∀ c : Fin E.numCrossings, k ≤ (c : ℕ) ↔ c = p ∨ c = q) {r : D.State} {r' : E.State}
    (hs : SameOuter D E k r r') (hd : E.stateDegree r' = D.stateDegree r) :
    crossingDegree E p r' + crossingDegree E q r' = 0 := by
  have h := sum_inner_eq hA hs hd
  rw [show innerCrossings D k = ∅ from Finset.filter_eq_empty_iff.2 fun c _ =>
      not_le.2 (hD ▸ c.2),
    show innerCrossings E k = {p, q} from Finset.ext fun c => by
      simp [mem_innerCrossings, hE c],
    Finset.sum_empty, Finset.sum_pair hpq] at h
  exact h.symm

/-- Two crossings removed leaving none have degrees of sum zero. -/
theorem crossingDegree_add_eq_zero' (hA : AgreeOutside E D U k) (hD : D.numCrossings = k)
    {p q : Fin E.numCrossings} (hpq : p ≠ q)
    (hE : ∀ c : Fin E.numCrossings, k ≤ (c : ℕ) ↔ c = p ∨ c = q) {r : E.State} {r' : D.State}
    (hs : SameOuter E D k r r') (hd : D.stateDegree r' = E.stateDegree r) :
    crossingDegree E p r + crossingDegree E q r = 0 := by
  have h := sum_inner_eq hA hs hd
  rw [show innerCrossings D k = ∅ from Finset.filter_eq_empty_iff.2 fun c _ =>
      not_le.2 (hD ▸ c.2),
    show innerCrossings E k = {p, q} from Finset.ext fun c => by
      simp [mem_innerCrossings, hE c],
    Finset.sum_empty, Finset.sum_pair hpq] at h
  exact h

/-- The marks of the middle of a pair block lowered by no entry, with sums zero at the ends, give
the marks at the ends lowered by none. -/
theorem LowersNoMark.pairBlock {n₀ n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] {K : Type*}
    [CommRing K] {C : MarkedComplex K α n₀} {C₁ : MarkedComplex K (α ⊕ Fin 2) n₁}
    {C₂ : MarkedComplex K (α ⊕ Fin 2) n₂} {C₃ : MarkedComplex K α n₃} {a₀ : α}
    {F : Matrix n₀ n₁ K} {G : Matrix n₁ n₂ K} {H : Matrix n₂ n₃ K}
    (hF : ∀ x y, F x y ≠ 0 → (∀ a, C.mark a x ≤ C₁.mark (.inl a) y) ∧
      C₁.mark (.inr 0) y + C₁.mark (.inr 1) y = 0)
    (hG : LowersNoMark C₁ C₂ G)
    (hH : ∀ z w, H z w ≠ 0 → (∀ a, a ≠ a₀ → C₂.mark (.inl a) z ≤ C₃.mark a w) ∧
      C₂.mark (.inr 1) z ≤ C₃.mark a₀ w ∧
      C₂.mark (.inl a₀) z + C₂.mark (.inr 0) z = 0) :
    LowersNoMark C C₃ (F * G * H) := fun x w h a => by
  obtain ⟨z, hxz, hz⟩ := exists_of_mul_ne_zero h
  obtain ⟨y, hy, hyz⟩ := exists_of_mul_ne_zero hxz
  obtain ⟨hxy, hnew⟩ := hF x y hy
  obtain ⟨hzw, htake, hold⟩ := hH z w hz
  have hc := hG y z hyz (.inl a)
  by_cases ha : a = a₀
  · subst ha
    have hp := hG y z hyz (.inr 0)
    have hq := hG y z hyz (.inr 1)
    linarith [hxy a]
  · exact ((hxy a).trans hc).trans (hzw a ha)

/-- **A pair made, moved and removed.**  Two crossings are made where there was none, a carried
map follows them and the marks, and the first of them and the mark `a₀` are removed leaving none.
So the second takes over the mark `a₀`. -/
theorem isCarried_pairBlock {f : GradedChainMap N D E d₁} {g : GradedChainMap N E E' d₂}
    {h : GradedChainMap N E' D' d₃} {m : α → Fin D.numCrossings} {mE : α → Fin E.numCrossings}
    {mE' : α → Fin E'.numCrossings} {m' : α → Fin D'.numCrossings} {p q : Fin E.numCrossings}
    {p' q' : Fin E'.numCrossings} {π : P → D.Piece} {πE : P → E.Piece} {πE' : P → E'.Piece}
    {π' : P → D'.Piece} {a₀ : α} (hf : TangleMaps.IsTangleMap U k f) (hD : D.numCrossings = k)
    (hpq : p ≠ q) (hE : ∀ c : Fin E.numCrossings, k ≤ (c : ℕ) ↔ c = p ∨ c = q)
    (hm : ∀ a, (m a : ℕ) = mE a)
    (hg : IsCarried g (Sum.elim mE ![p, q]) (Sum.elim mE' ![p', q']) πE πE')
    (hh : TangleMaps.IsTangleMap U' k' h) (hD' : D'.numCrossings = k') (hpc : mE' a₀ ≠ p')
    (hE' : ∀ c : Fin E'.numCrossings, k' ≤ (c : ℕ) ↔ c = mE' a₀ ∨ c = p')
    (hm' : ∀ a, a ≠ a₀ → (mE' a : ℕ) = m' a) (hq : (q' : ℕ) = m' a₀)
    (hπ : ∀ i, IsOuterPair D E U (π i) (πE i))
    (hπ' : ∀ i, IsOuterPair E' D' U' (πE' i) (π' i)) :
    IsCarried (FoamKom.compose (FoamKom.compose f g) h) m m' π π' := by
  obtain ⟨hA, tf, hf, -⟩ := hf
  obtain ⟨hA', th, hh, -⟩ := hh
  obtain ⟨g', hg', hmark, hslide⟩ := hg
  set F := componentEntries f
  set G := componentEntries g'
  set H := componentEntries h
  have hF : ∀ x y, F x y ≠ 0 →
      (∀ a, (markedDiagram N D m).mark a x ≤
        (markedDiagram N E (Sum.elim mE ![p, q])).mark (.inl a) y) ∧
      (markedDiagram N E (Sum.elim mE ![p, q])).mark (.inr 0) y +
        (markedDiagram N E (Sum.elim mE ![p, q])).mark (.inr 1) y = 0 := fun x y hne => by
    have hs := sameOuter_of_componentEntries hf hne
    refine ⟨fun a => (crossingDegree_eq_of_sameOuter hA hs (hm a) ?_).le,
      crossingDegree_add_eq_zero hA hD hpq hE hs (stateDegree_of_componentEntries hne)⟩
    exact hD ▸ (m a).2
  have hH : ∀ z w, H z w ≠ 0 →
      (∀ a, a ≠ a₀ → (markedDiagram N E' (Sum.elim mE' ![p', q'])).mark (.inl a) z ≤
        (markedDiagram N D' m').mark a w) ∧
      (markedDiagram N E' (Sum.elim mE' ![p', q'])).mark (.inr 1) z ≤
        (markedDiagram N D' m').mark a₀ w ∧
      (markedDiagram N E' (Sum.elim mE' ![p', q'])).mark (.inl a₀) z +
        (markedDiagram N E' (Sum.elim mE' ![p', q'])).mark (.inr 0) z = 0 := fun z w hne => by
    have hs := sameOuter_of_componentEntries hh hne
    exact ⟨fun a ha => (crossingDegree_eq_of_sameOuter hA' hs (hm' a ha) (by
        rw [hm' a ha]; exact hD' ▸ (m' a).2)).le,
      (crossingDegree_eq_of_sameOuter hA' hs hq (by rw [hq]; exact hD' ▸ (m' a₀).2)).le,
      crossingDegree_add_eq_zero' hA' hD' hpc hE' hs (stateDegree_of_componentEntries hne)⟩
  refine ⟨FoamKom.compose (FoamKom.compose f g') h, (hg'.compose_left f).compose_right h,
    ⟨componentEntries_comm _, fun x w hne => stateDegree_of_componentEntries hne, ?_⟩,
    fun i => ?_⟩
  · rw [componentEntries_compose, componentEntries_compose]
    exact LowersNoMark.pairBlock hF hmark.mark hH
  obtain ⟨K, hK, e⟩ := hslide i
  rw [componentEntries_compose, componentEntries_compose]
  refine ⟨F * K * H, ⟨fun x w hne => ?_, LowersNoMark.pairBlock hF hK.mark hH⟩, ?_⟩
  · obtain ⟨z, hxz, hz⟩ := exists_of_mul_ne_zero hne
    obtain ⟨y, hy, hyz⟩ := exists_of_mul_ne_zero hxz
    have h₁ := stateDegree_of_componentEntries hy
    have h₂ := hK.degree y z hyz
    have h₃ := stateDegree_of_componentEntries hz
    simp only [markedDiagram] at h₂ ⊢
    omega
  have e₁ : Matrix.diagonal (fun x => dotValue x (π i)) * F =
      F * Matrix.diagonal fun y => dotValue y (πE i) := by
    ext x y
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hne : F x y = 0
    · rw [hne, mul_zero, zero_mul]
    · rw [dotValue, dotValue, pigments_eq_of_componentEntries_ne_zero hA hf hne (hπ i), mul_comm]
  have e₃ : Matrix.diagonal (fun z => dotValue z (πE' i)) * H =
      H * Matrix.diagonal fun w => dotValue w (π' i) := by
    ext z w
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hne : H z w = 0
    · rw [hne, mul_zero, zero_mul]
    · rw [dotValue, dotValue, pigments_eq_of_componentEntries_ne_zero hA' hh hne (hπ' i),
        mul_comm]
  have cF : F * (∑ c, stepEntries N E c) = (∑ c, stepEntries N D c) * F := componentEntries_comm f
  have cH : H * (∑ c, stepEntries N D' c) = (∑ c, stepEntries N E' c) * H :=
    componentEntries_comm h
  simp only [markedDiagram] at e ⊢
  calc _ = F * (Matrix.diagonal (fun y => dotValue y (πE i)) * G) * H := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e₁, Matrix.mul_assoc F]
    _ = F * G * (Matrix.diagonal (fun z => dotValue z (πE' i)) * H) +
        ((F * ∑ c, stepEntries N E c) * K * H + F * K * ((∑ c, stepEntries N E' c) * H)) := by
      rw [e]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [e₃, cF, ← cH]
      simp only [Matrix.mul_assoc]
      rfl

end FloerLinks.Sweep
