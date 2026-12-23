/-
Invariance of the triple of enhanced knot contact homology under cobordisms with leading discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.InducedMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LeadingMatrices

/-!
# Triples of cobordisms with leading discs

The chords are the letters of matrices with entries in the ring and the modules of the triple.  The
matrices for the chords at the positive end of a cobordism with leading discs give matrices for
those at the negative end, and so an inverse of the map of the triples.

## Main results

* `KnotContact.LinkChoices.LowestValues.IsTripleMap.isomorphicFixingTorus`
-/

open MulOpposite
open scoped LaurentPolynomial

noncomputable section

namespace KnotContact

namespace TripleMatrix

variable {K : SpaceKnot} {p : Space} {R M N : Type} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module Rᵐᵒᵖ N]

/-- The entries of a matrix with the ends of a chord. -/
theorem entries_of_mem {x : LinkChord K p} {k : ℕ} {a : TripleMatrix R M N}
    (ha : a ∈ piece (x.finish ∈ unitConormal K) (x.start ∈ unitConormal K) k) :
    (x.IsPure ∧ k = 0 ∨ a.ring = 0) ∧ (x.IsToKnot ∧ k = 0 ∨ a.left = 0) ∧
      (x.IsFromKnot ∧ k = 1 ∨ a.right = 0) ∧ a.point = 0 := by
  refine ⟨or_iff_not_imp_left.2 fun h => ha.1 fun h' => h ⟨⟨h'.2.1, h'.1⟩, h'.2.2⟩,
    or_iff_not_imp_left.2 fun h => ha.2.1 fun h' =>
      h ⟨LinkChord.isToKnot_of_notMem h'.2.1, h'.2.2⟩,
    or_iff_not_imp_left.2 fun h => ha.2.2.1 fun h' =>
      h ⟨LinkChord.isFromKnot_of_notMem h'.1, h'.2.2⟩,
    ha.2.2.2 fun h => h.2.1 (x.start_mem_or_finish_mem.resolve_right h.1)⟩

end TripleMatrix

namespace LinkChoices

open TripleMatrix

variable {K K' : SpaceKnot} {D : LinkChoices K} {D' : LinkChoices K'}

/-- The classes of the torus in the ring of the triple. -/
private def torusHom (hD : D.HasFiniteCounts) : Multiplicative (ℤ × ℤ) →* RingKK hD where
  toFun := torusClass (dA hD)
  map_one' := torusClass_one (dA hD)
  map_mul' := torusClass_mul (dA hD)

/-- The matrices `θ` of the chords have the values of `V` as entries. -/
private structure LowestValues.IsEntry (V : LowestValues D D') (hD' : D'.HasFiniteCounts)
    (θ : LinkChord K D.point → TripleMatrix (RingKK hD') (ModKp hD') (ModPK hD')) : Prop where
  mem : ∀ x, θ x ∈ piece (x.finish ∈ unitConormal K) (x.start ∈ unitConormal K) x.degree
  pure : ∀ a, (θ a.1).ring = toCokernelRing (dA hD') (V.pure a)
  toKnot : ∀ b, (θ b.1).left = leftClass (dA hD') (dB hD') (V.toKnot b)
  fromKnot : ∀ c, (θ c.1).right = rightClass (dA hD') (dC hD') (V.fromKnot c)

variable {V : LowestValues D D'} {hD' : D'.HasFiniteCounts}
  {θ : LinkChord K D.point → TripleMatrix (RingKK hD') (ModKp hD') (ModPK hD')}

/-- Matrices of the chords are those of some values. -/
private theorem exists_isEntry (hθ : ∀ x, θ x ∈ piece (x.finish ∈ unitConormal K)
    (x.start ∈ unitConormal K) x.degree) : ∃ V : LowestValues D D', V.IsEntry hD' θ := by
  choose a ha using fun x : PureChord K D.point 0 =>
    toCokernelRing_surjective (dA hD') (θ x.1).ring
  choose b hb using fun x : ToKnotChord K D.point 0 =>
    leftClass_surjective (dA hD') (dB hD') (θ x.1).left
  choose c hc using fun x : FromKnotChord K D.point 1 =>
    rightClass_surjective (dA hD') (dC hD') (θ x.1).right
  exact ⟨⟨a, b, c⟩, hθ, fun x => (ha x).symm, fun x => (hb x).symm, fun x => (hc x).symm⟩

namespace LowestValues.IsEntry

variable (h : V.IsEntry hD' θ)

include h

/-- The matrix of a combination of pure chords. -/
private theorem ring_pureWords (z : ChordAlgebra (PureChord K D.point 0)) :
    (evalWords (classes (torusHom hD')) θ (pureWords z)).ring =
      toCokernelRing (dA hD') (wordHom V.pure z) := by
  induction z using WordAlgebra.induction with
  | inl γ =>
    refine (congrArg (fun z => (evalWords _ θ z).ring) (pureWords_inl γ)).trans ?_
    rw [evalWords_inl, wordHom_inl]
    rfl
  | letter a =>
    refine (congrArg (fun z => (evalWords _ θ z).ring) (pureWords_chordLetter a)).trans ?_
    rw [evalWords_chordLetter, wordHom_chordLetter, h.pure]
  | mul a b ha hb => rw [map_mul, map_mul, ring_mul, ha, hb, map_mul, map_mul]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, ← ha, ← hb]
    rfl
  | smul r a ha => rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← ha, ring_zsmul]

/-- The matrix of a combination of chords to `K` from the point. -/
private theorem left_leftWords
    (x : ToKnotChord K D.point 0 →₀ ChordAlgebra (PureChord K D.point 0)) :
    (evalWords (classes (torusHom hD')) θ (leftWords x)).left =
      leftClass (dA hD') (dB hD') (V.left x) := by
  induction x using Finsupp.induction_linear with
  | zero =>
    rw [leftWords, Finsupp.sum_zero_index, map_zero, LowestValues.left, Finsupp.sum_zero_index,
      leftClass_zero]
    rfl
  | add x y hx hy =>
    rw [leftWords_add, map_add, V.left_add, leftClass_add, ← hx, ← hy]
    rfl
  | single b r =>
    rw [leftWords_single, map_mul, left_mul, evalWords_chordLetter,
      (entries_of_mem (h.mem b.1)).2.2.2, zero_smul, add_zero, h.ring_pureWords, h.toKnot,
      ← leftClass_smul, V.left_single]

/-- The matrix of a combination of chords to the point from `K`. -/
private theorem right_rightWords
    (y : FromKnotChord K D.point 1 →₀ ChordAlgebra (PureChord K D.point 0)) :
    (evalWords (classes (torusHom hD')) θ (rightWords y)).right =
      rightClass (dA hD') (dC hD') (V.right y) := by
  induction y using Finsupp.induction_linear with
  | zero =>
    rw [rightWords, Finsupp.sum_zero_index, map_zero, LowestValues.right, Finsupp.sum_zero_index,
      rightClass_zero]
    rfl
  | add x y hx hy =>
    rw [rightWords_add, map_add, V.right_add, rightClass_add, ← hx, ← hy]
    rfl
  | single c s =>
    rw [rightWords_single, map_mul, right_mul, evalWords_chordLetter,
      (entries_of_mem (h.mem c.1)).2.2.2, zero_smul, add_zero, h.ring_pureWords, h.fromKnot,
      ← rightClass_smul, V.right_single]

variable {hD : D.HasFiniteCounts} {𝒞 : DiscKind (LinkChord K D.point) (LinkChord K D.point)}
  {C : 𝒞.Count} {m : LinkChord K D.point × LinkChord K D.point →
    WordAlgebra ℤ[T;T⁻¹] (LinkChord K D.point)} (hC : HasValues hD C.toDiscCount.value m)

include hC

/-- The relations go to relations if the values of the differential have the matrix zero. -/
private theorem relations_eq_zero (h0 : ∀ c, evalWords (classes (torusHom hD')) θ
      (C.toDiscCount.value c) * unitAt (c.start ∈ unitConormal K) = 0) :
    (∀ c, toCokernelRing (dA hD') (wordHom V.pure (dA hD c)) = 0) ∧
      (∀ c, leftClass (dA hD') (dB hD') (V.left (dB hD c)) = 0) ∧
        ∀ c, rightClass (dA hD') (dC hD') (V.right (dC hD c)) = 0 := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩
  · rw [← h.ring_pureWords, ← hC.pure, ← ring_mul_unitAt c.2.1.1, h0]
    rfl
  · rw [← h.left_leftWords, ← hC.toKnot, ← left_mul_unitAt (D.notMem_unitConormal c.2.1.1), h0]
    rfl
  · rw [← h.right_rightWords, ← hC.fromKnot, ← right_mul_unitAt c.2.1.1, h0]
    rfl

/-- The values of the differential have the matrix zero if the relations go to relations. -/
private theorem evalWords_value_eq_zero (hC' : C.HasPathWords (fun a => a.finish ∈ unitConormal K)
      (fun a => a.start ∈ unitConormal K) LinkChord.degree 1)
    (h1 : ∀ c, toCokernelRing (dA hD') (wordHom V.pure (dA hD c)) = 0)
    (h2 : ∀ c, leftClass (dA hD') (dB hD') (V.left (dB hD c)) = 0)
    (h3 : ∀ c, rightClass (dA hD') (dC hD') (V.right (dC hD c)) = 0) (c : LinkChord K D.point) :
    evalWords (classes (torusHom hD')) θ (C.toDiscCount.value c) *
      unitAt (c.start ∈ unitConormal K) = 0 := by
  obtain hc | ⟨k, hk⟩ : c.degree = 0 ∨ ∃ k, k + 1 = c.degree := by cases c.degree <;> simp
  · rw [hC'.value_eq, Finset.sum_eq_zero fun i _ => ?_, map_zero, zero_mul]
    have := (hC' c i).2.1
    omega
  obtain ⟨h4, h5, h6, h7⟩ := entries_of_mem (evalWords_value_mem (torusHom hD') hC' h.mem hk)
  refine TripleMatrix.ext ?_ ?_ ?_ h7
  · obtain ⟨h8, rfl⟩ | h8 := h4
    · rw [ring_mul_unitAt h8.1, hC.pure ⟨c, h8, hk.symm⟩, h.ring_pureWords]
      exact h1 _
    · exact h8
  · obtain ⟨h8, rfl⟩ | h8 := h5
    · rw [left_mul_unitAt (D.notMem_unitConormal h8.1), hC.toKnot ⟨c, h8, hk.symm⟩,
        h.left_leftWords]
      exact h2 _
    · exact h8
  · obtain ⟨h8, rfl⟩ | h8 := h6
    · rw [right_mul_unitAt h8.1, hC.fromKnot ⟨c, h8, hk.symm⟩, h.right_rightWords]
      exact h3 _
    · exact h8

end LowestValues.IsEntry

section Letters

variable (D) in
/-- The chords of lowest degree as values. -/
private def letterValues : LowestValues D D where
  pure a := wordElement (chordLetter a)
  toKnot b := Finsupp.single b 1
  fromKnot c := Finsupp.single c 1

private theorem wordHom_letterValues (z : ChordAlgebra (PureChord K D.point 0)) :
    wordHom D.letterValues.pure z = z := by
  induction z using WordAlgebra.induction with
  | inl γ => exact wordHom_inl _ γ
  | letter a => exact wordHom_chordLetter _ a
  | mul a b ha hb => rw [map_mul, ha, hb]
  | add a b ha hb => rw [map_add, ha, hb]
  | smul r a ha => rw [map_zsmul, ha]

private theorem left_letterValues
    (x : ToKnotChord K D.point 0 →₀ ChordAlgebra (PureChord K D.point 0)) :
    D.letterValues.left x = x := by
  simp only [LowestValues.left, wordHom_letterValues]
  simp [letterValues]

private theorem right_letterValues
    (y : FromKnotChord K D.point 1 →₀ ChordAlgebra (PureChord K D.point 0)) :
    D.letterValues.right y = y := by
  simp only [LowestValues.right, wordHom_letterValues]
  simp [letterValues]

variable (hD : D.HasFiniteCounts)

open Classical in
/-- The chords of lowest degree as matrices. -/
private def letterMatrix (x : LinkChord K D.point) :
    TripleMatrix (RingKK hD) (ModKp hD) (ModPK hD) where
  ring := if h : x.IsPure ∧ x.degree = 0 then pureClass hD ⟨x, h⟩ else 0
  left := if h : x.IsToKnot ∧ x.degree = 0 then toKnotClass hD ⟨x, h⟩ else 0
  right := if h : x.IsFromKnot ∧ x.degree = 1 then fromKnotClass hD ⟨x, h⟩ else 0
  point := 0

private theorem isEntry_letterMatrix : D.letterValues.IsEntry hD (letterMatrix hD) where
  mem _ := ⟨fun h => dif_neg fun h' => h ⟨h'.1.2, h'.1.1, h'.2⟩,
    fun h => dif_neg fun h' => h ⟨h'.1.2, D.notMem_unitConormal h'.1.1, h'.2⟩,
    fun h => dif_neg fun h' => h ⟨D.notMem_unitConormal h'.1.2, h'.1.1, h'.2⟩, fun _ => rfl⟩
  pure a := dif_pos a.2
  toKnot b := dif_pos b.2
  fromKnot c := dif_pos c.2

variable {hD} in
/-- The values of the differential are relations. -/
private theorem evalWords_letterMatrix
    {𝒞 : DiscKind (LinkChord K D.point) (LinkChord K D.point)} {C : 𝒞.Count}
    {m : LinkChord K D.point × LinkChord K D.point → WordAlgebra ℤ[T;T⁻¹] (LinkChord K D.point)}
    (hC : HasValues hD C.toDiscCount.value m)
    (hC' : C.HasPathWords (fun a => a.finish ∈ unitConormal K) (fun a => a.start ∈ unitConormal K)
      LinkChord.degree 1) (c : LinkChord K D.point) :
    evalWords (classes (torusHom hD)) (letterMatrix hD) (C.toDiscCount.value c) *
      unitAt (c.start ∈ unitConormal K) = 0 :=
  (isEntry_letterMatrix hD).evalWords_value_eq_zero hC hC'
    (fun c => (congrArg _ (wordHom_letterValues _)).trans
      ((RingQuot.mkRingHom_rel ⟨c, rfl, rfl⟩).trans (map_zero _)))
    (fun c => (congrArg _ (left_letterValues _)).trans
      ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨c, rfl⟩)))
    (fun c => (congrArg _ (right_letterValues _)).trans
      ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨c, rfl⟩))) c

end Letters

section Image

variable {hD : D.HasFiniteCounts} {f : RingKK hD →+* RingKK hD'} {g : ModKp hD →ₛₗ[f] ModKp hD'}
  {k : ModPK hD →ₛₗ[f.op] ModPK hD'}

variable (f g k) in
/-- The matrices with entries in the images. -/
private def imageMatrices : Subring (TripleMatrix (RingKK hD') (ModKp hD') (ModPK hD')) where
  carrier := {a | a.ring ∈ Set.range f ∧ a.left ∈ Set.range g ∧ a.right ∈ Set.range k}
  zero_mem' := ⟨⟨0, map_zero f⟩, ⟨0, map_zero g⟩, ⟨0, map_zero k⟩⟩
  one_mem' := ⟨⟨1, map_one f⟩, ⟨0, map_zero g⟩, ⟨0, map_zero k⟩⟩
  add_mem' := by
    rintro a b ⟨⟨r, hr⟩, ⟨m, hm⟩, n, hn⟩ ⟨⟨r', hr'⟩, ⟨m', hm'⟩, n', hn'⟩
    exact ⟨⟨r + r', (map_add f r r').trans (congrArg₂ _ hr hr')⟩,
      ⟨m + m', (map_add g m m').trans (congrArg₂ _ hm hm')⟩,
      ⟨n + n', (map_add k n n').trans (congrArg₂ _ hn hn')⟩⟩
  neg_mem' := by
    rintro a ⟨⟨r, hr⟩, ⟨m, hm⟩, n, hn⟩
    exact ⟨⟨-r, (map_neg f r).trans (congrArg _ hr)⟩, ⟨-m, (map_neg g m).trans (congrArg _ hm)⟩,
      ⟨-n, (map_neg k n).trans (congrArg _ hn)⟩⟩
  mul_mem' := by
    rintro a b ⟨⟨r, hr⟩, ⟨m, hm⟩, n, hn⟩ ⟨⟨r', hr'⟩, ⟨m', hm'⟩, n', hn'⟩
    refine ⟨⟨r * r', ?_⟩, ⟨r • m' + b.point • m, ?_⟩, ⟨op r' • n + a.point • n', ?_⟩⟩
    · rw [map_mul, hr, hr', ring_mul]
    · rw [map_add, map_smulₛₗ, map_zsmul, hr, hm, hm', left_mul]
    · rw [map_add, map_smulₛₗ, map_zsmul, hn, hn', right_mul, ← hr']
      rfl

variable (i : IsInduced V f g k)

include i

/-- Maps are surjective if the letters are matrices with entries in the images. -/
private theorem surjective_of_letterMatrix (h : ∀ z, letterMatrix hD' z ∈ imageMatrices f g k) :
    Function.Surjective f ∧ Function.Surjective g ∧ Function.Surjective k := by
  have hf : Function.Surjective f := by
    refine RingHom.range_eq_top.1 (top_unique ?_)
    rw [← closure_torusClass_union_letters, Subring.closure_le]
    rintro _ (⟨γ, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨_, i.map_torusClass γ⟩
    · obtain ⟨r, hr⟩ := (h a.1).1
      exact ⟨r, hr.trans ((isEntry_letterMatrix hD').pure a)⟩
  have : RingHomSurjective f := ⟨hf⟩
  have : RingHomSurjective f.op := ⟨fun r => (hf r.unop).elim fun s hs => ⟨op s, congrArg op hs⟩⟩
  refine ⟨hf, LinearMap.range_eq_top.1 (top_unique ?_), LinearMap.range_eq_top.1 (top_unique ?_)⟩
  · rw [← span_leftClass_single, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    obtain ⟨m, hm⟩ := (h b.1).2.1
    exact ⟨m, hm.trans ((isEntry_letterMatrix hD').toKnot b)⟩
  · rw [← span_rightClass_single, Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    obtain ⟨n, hn⟩ := (h c.1).2.2
    exact ⟨n, hn.trans ((isEntry_letterMatrix hD').fromKnot c)⟩

end Image

section Inverse

variable {hD : D.HasFiniteCounts} {f : RingKK hD →+* RingKK hD'} {g : ModKp hD →ₛₗ[f] ModKp hD'}
  {k : ModPK hD →ₛₗ[f.op] ModPK hD'} (i : IsInduced V f g k) {V' : LowestValues D' D}
  {f' : RingKK hD' →+* RingKK hD} {g' : ModKp hD' →ₛₗ[f'] ModKp hD}
  {k' : ModPK hD' →ₛₗ[f'.op] ModPK hD} (i' : IsInduced V' f' g' k')
  {θ : LinkChord K' D'.point → TripleMatrix (RingKK hD) (ModKp hD) (ModPK hD)}
  (hθ : V'.IsEntry hD θ) {F : LinkChord K D.point → WordAlgebra ℤ[T;T⁻¹] (LinkChord K' D'.point)}
  {κ : ℤˣ} (hV : V.IsReadFrom κ F)
  (hF : ∀ z, evalWords (classes (torusHom hD)) θ (F z) * unitAt (z.start ∈ unitConormal K) =
    letterMatrix hD z)

include i i' hθ hV hF

/-- Matrices that give back the letters give a left inverse. -/
private theorem injective_of_isEntry :
    Function.Injective f ∧ Function.Injective g ∧ Function.Injective k := by
  have hf (r : RingKK hD) : f' (f r) = r := by
    refine RingHom.congr_fun (f := f'.comp f) (g := .id _) (RingHom.eq_of_eqOn_set_dense
      (closure_torusClass_union_letters (dA hD)) ?_) r
    rintro _ (⟨γ, rfl⟩ | ⟨a, rfl⟩)
    · exact (congrArg f' (i.map_torusClass γ)).trans (i'.map_torusClass γ)
    · refine (congrArg f' (i.map_pureClass a)).trans ?_
      rw [i'.ring, ← hθ.ring_pureWords, ← hV.pure, ← ring_mul_unitAt a.2.1.1, hF]
      exact (isEntry_letterMatrix hD).pure a
  have hg (m : ModKp hD) : g' (g m) = m := by
    have hm := (span_leftClass_single (dA hD) (dB hD)).symm ▸ Submodule.mem_top (x := m)
    induction hm using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨b, rfl⟩ := h
      refine (congrArg g' (i.map_toKnotClass b)).trans ?_
      rw [i'.left, ← hθ.left_leftWords, ← hV.toKnot,
        ← left_mul_unitAt (D.notMem_unitConormal b.2.1.1), hF]
      exact (isEntry_letterMatrix hD).toKnot b
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul r x _ hx => rw [map_smulₛₗ, map_smulₛₗ, hx, hf]
  have hk (n : ModPK hD) : (κ : ℤ) • k' (k n) = n := by
    have hn := (span_rightClass_single (dA hD) (dC hD)).symm ▸ Submodule.mem_top (x := n)
    induction hn using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨c, rfl⟩ := h
      refine (congrArg (fun n => (κ : ℤ) • k' n) (i.map_fromKnotClass c)).trans ?_
      dsimp only
      rw [i'.right, ← hθ.right_rightWords, ← right_zsmul, ← map_zsmul, ← hV.fromKnot,
        ← right_mul_unitAt c.2.1.1, hF]
      exact (isEntry_letterMatrix hD).fromKnot c
    | zero => rw [map_zero, map_zero, smul_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, smul_add, hx, hy]
    | smul r x _ hx =>
      rw [map_smulₛₗ, map_smulₛₗ, smul_comm, hx]
      exact congrArg (fun r => op r • x) (hf r.unop)
  exact ⟨Function.LeftInverse.injective hf, Function.LeftInverse.injective hg,
    Function.LeftInverse.injective (g := fun n => (κ : ℤ) • k' n) hk⟩

end Inverse

section Cobordism

variable {K₀ K₁ : SpaceKnot} {D₁ : LinkChoices K₁} {D₀ : LinkChoices K₀}
  {hD₁ : D₁.HasFiniteCounts} {hD₀ : D₀.HasFiniteCounts}
  {𝒞₁ : DiscKind (LinkChord K₁ D₁.point) (LinkChord K₁ D₁.point)}
  {𝒫₁ : DiscKind (LinkChord K₁ D₁.point × LinkChord K₁ D₁.point) (LinkChord K₁ D₁.point)}
  {𝒞₀ : DiscKind (LinkChord K₀ D₀.point) (LinkChord K₀ D₀.point)}
  {𝒫₀ : DiscKind (LinkChord K₀ D₀.point × LinkChord K₀ D₀.point) (LinkChord K₀ D₀.point)}
  {ℱ : DiscKind (LinkChord K₁ D₁.point) (LinkChord K₀ D₀.point)}

/-- The values of a cobordism on the chords have entries in the images of its maps. -/
private theorem evalWords_value_mem_imageMatrices {V : LowestValues D₁ D₀}
    {f : RingKK hD₁ →+* RingKK hD₀} {g : ModKp hD₁ →ₛₗ[f] ModKp hD₀}
    {k : ModPK hD₁ →ₛₗ[f.op] ModPK hD₀} (i : IsInduced V f g k) {F : ℱ.Count}
    (hF : F.HasPathWords (fun a => a.finish ∈ unitConormal K₁)
      (fun a => a.start ∈ unitConormal K₁) LinkChord.degree 0) {κ : ℤˣ}
    (hV : V.IsReadFrom κ F.toDiscCount.value) (z : LinkChord K₁ D₁.point) :
    evalWords (classes (torusHom hD₀)) (letterMatrix hD₀) (F.toDiscCount.value z) *
      unitAt (z.start ∈ unitConormal K₁) ∈ imageMatrices f g k := by
  have h := isEntry_letterMatrix hD₀
  obtain ⟨h1, h2, h3, -⟩ := entries_of_mem (evalWords_value_mem (torusHom hD₀) hF h.mem rfl)
  refine ⟨?_, ?_, ?_⟩
  · obtain h1 | h1 := h1
    · rw [ring_mul_unitAt h1.1.1, hV.pure ⟨z, h1⟩, h.ring_pureWords, wordHom_letterValues]
      exact ⟨_, i.map_pureClass _⟩
    · exact ⟨0, (map_zero f).trans h1.symm⟩
  · obtain h1 | h1 := h2
    · rw [left_mul_unitAt (D₁.notMem_unitConormal h1.1.1), hV.toKnot ⟨z, h1⟩, h.left_leftWords,
        left_letterValues]
      exact ⟨_, i.map_toKnotClass _⟩
    · exact ⟨0, (map_zero g).trans h1.symm⟩
  · obtain h1 | h1 := h3
    · rw [right_mul_unitAt h1.1.1, hV.fromKnot ⟨z, h1⟩, map_zsmul, right_zsmul, h.right_rightWords,
        right_letterValues, ← i.map_fromKnotClass, ← map_zsmul]
      exact ⟨_, rfl⟩
    · exact ⟨0, (map_zero k).trans h1.symm⟩

/-- **Triples of cobordisms with leading discs.** -/
theorem LowestValues.IsTripleMap.isomorphicFixingTorus {V : LowestValues D₁ D₀}
    (hT : V.IsTripleMap hD₁ hD₀) {C₁ : 𝒞₁.Count} {P₁ : 𝒫₁.Count} {C₀ : 𝒞₀.Count} {P₀ : 𝒫₀.Count}
    (h₁ : HasValues hD₁ C₁.toDiscCount.value P₁.toDiscCount.value)
    (h₀ : HasValues hD₀ C₀.toDiscCount.value P₀.toDiscCount.value)
    (hC₁ : C₁.HasPathWords (fun a => a.finish ∈ unitConormal K₁)
      (fun a => a.start ∈ unitConormal K₁) LinkChord.degree 1)
    (hC₀ : C₀.HasPathWords (fun a => a.finish ∈ unitConormal K₀)
      (fun a => a.start ∈ unitConormal K₀) LinkChord.degree 1)
    (hsq : ∀ c, wordDer LinkChord.degree C₀.toDiscCount.value (C₀.toDiscCount.value c) = 0)
    {F : ℱ.Count} (hF : F.HasPathWords (fun a => a.finish ∈ unitConormal K₁)
      (fun a => a.start ∈ unitConormal K₁) LinkChord.degree 0)
    (hchain : ∀ c, wordHom F.toDiscCount.value (C₁.toDiscCount.value c) =
      wordDer LinkChord.degree C₀.toDiscCount.value (F.toDiscCount.value c)) {κ : ℤˣ}
    (hV : V.IsReadFrom κ F.toDiscCount.value) (hwell : D₀.IsWellDefined) {I Q₁ Q₀ : Type}
    (e₁ : I ⊕ (Q₁ ⊕ Q₁) ≃ LinkChord K₁ D₁.point) (e₀ : I ⊕ (Q₀ ⊕ Q₀) ≃ LinkChord K₀ D₀.point)
    {w₁ : LinkChord K₁ D₁.point → ℕ} {w₀ : LinkChord K₀ D₀.point → ℕ}
    (hw : ∀ i, w₁ (e₁ (.inl i)) = w₀ (e₀ (.inl i)))
    (hwQ : ∀ q, w₁ (e₁ (.inr (.inr q))) = w₁ (e₁ (.inr (.inl q))))
    (hlead : ∀ i, F.HasLeadingDisc w₀ (e₁ (.inl i)) (e₀ (.inl i)))
    (hsmall : ∀ q (i : F.index (e₁ (.inr q))) j, w₀ (ℱ.chord (F.disc i) j) < w₁ (e₁ (.inr q)))
    (hpair₀ : ∀ q, C₀.HasLeadingDisc w₀ (e₀ (.inr (.inl q))) (e₀ (.inr (.inr q))))
    (hpair₁ : ∀ q, C₁.HasLeadingDisc w₁ (e₁ (.inr (.inl q))) (e₁ (.inr (.inr q))))
    (hsmall₁ : ∀ c (i : C₁.index (e₁ (.inl c))) j,
      w₁ (𝒞₁.chord (C₁.disc i) j) < w₁ (e₁ (.inl c))) :
    D₁.IsomorphicFixingTorus D₀ := by
  obtain ⟨f, g, k, i⟩ := exists_isInduced hT.pure hT.toKnot hT.fromKnot
  obtain ⟨θ, hθ, hθF, hθC⟩ := exists_matrices (torusHom hD₁) (isEntry_letterMatrix hD₁).mem
    (evalWords_letterMatrix h₁ hC₁) hC₁ hC₀ hsq hF hchain e₁ e₀ hw hwQ hlead hsmall hpair₀ hpair₁
    hsmall₁
  obtain ⟨V', hV'⟩ := exists_isEntry hθ
  obtain ⟨hA, hB, hC⟩ := hV'.relations_eq_zero h₀ hθC
  obtain ⟨f', g', k', i'⟩ := exists_isInduced hA hB hC
  obtain ⟨hf, hg, hk⟩ := injective_of_isEntry i i' hV' hV hθF
  have hcl (γ) : classes (torusHom hD₀) γ ∈ imageMatrices f g k :=
    ⟨⟨_, i.map_torusClass γ⟩, ⟨0, map_zero g⟩, 0, map_zero k⟩
  have hu (s) : unitAt s ∈ imageMatrices f g k :=
    ⟨by_cases (p := s) (fun h => ⟨1, by simp [unitAt, h]⟩) fun h => ⟨0, by simp [unitAt, h]⟩,
      ⟨0, map_zero g⟩, 0, map_zero k⟩
  have hψ := (isEntry_letterMatrix hD₀).mem
  obtain ⟨hf', hg', hk'⟩ := surjective_of_letterMatrix i fun z => by
    induction h : w₀ z using Nat.strong_induction_on generalizing z with
    | _ n ih =>
      obtain ⟨j | q | q, rfl⟩ := e₀.surjective z
      · exact (hlead j).mem_subring _ hF (hψ _) _ hcl (hu _) (fun z hz => ih _ (h ▸ hz) z rfl)
          (evalWords_value_mem_imageMatrices i hF hV _)
      · exact (hpair₀ q).eq_zero hC₀ (hψ _) ▸ zero_mem _
      · exact (hpair₀ q).mem_subring _ hC₀ (hψ _) _ hcl (hu _) (fun z hz => ih _ (h ▸ hz) z rfl)
          (evalWords_letterMatrix h₀ hC₀ _ ▸ zero_mem _)
  obtain ⟨_, hdesc⟩ := hwell
  exact ⟨hD₁, hD₀, RingEquiv.ofBijective f ⟨hf, hf'⟩, AddEquiv.ofBijective g ⟨hg, hg'⟩,
    AddEquiv.ofBijective k ⟨hk, hk'⟩, fun r x => map_smulₛₗ g r x, fun r y => map_smulₛₗ k (op r) y,
    i.map_torusClass, fun x y x' y' hx hy => (i.map_lowestProduct hT x y).trans
      (hdesc _ _ _ _ ((i.left x).symm.trans hx) ((i.right y).symm.trans hy))⟩

end Cobordism

end LinkChoices

end KnotContact

end
