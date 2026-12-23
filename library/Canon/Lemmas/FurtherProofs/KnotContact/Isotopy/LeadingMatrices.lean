/-
Matrices for the chords of a cobordism with leading discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LowestCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.WordMatrices

/-!
# Leading discs and matrices

A leading disc gives the matrix of its letter from that of the value of the count and those of the
letters of smaller rank.  So matrices for the chords at the positive end of a cobordism give
matrices for those at the negative end.

## Main results

* `KnotContact.exists_matrices`: matrices for the chords at the negative end.
-/

open scoped LaurentPolynomial

noncomputable section

namespace KnotContact

/-- Functions with conditions on each value and the values of smaller rank exist. -/
theorem exists_forall_of_rank {Y B : Type*} [Nonempty B] (w : Y → ℕ) {P : Y → (Y → B) → Prop}
    (h : ∀ y (θ : Y → B), ∃ b, ∀ θ', (∀ z, w z < w y → θ' z = θ z) → θ' y = b → P y θ') :
    ∃ θ : Y → B, ∀ y, P y θ := by
  classical
  choose f hf using h
  have b₀ : B := Classical.arbitrary B
  let hw : WellFounded (InvImage (· < ·) w) := InvImage.wf w wellFounded_lt
  let F (y : Y) (r : ∀ z, InvImage (· < ·) w z y → B) : B :=
    f y fun z => if hz : InvImage (· < ·) w z y then r z hz else b₀
  refine ⟨hw.fix F, fun y => hf y (fun z => if InvImage (· < ·) w z y then hw.fix F z else b₀) _
    (fun z hz => (if_pos hz).symm) ((hw.fix_eq F y).trans (congrArg (f y) (funext fun z => ?_)))⟩
  by_cases hz : InvImage (· < ·) w z y
  · rw [dif_pos hz, if_pos hz]
  · rw [dif_neg hz, if_neg hz]

variable {K : SpaceKnot} {p : Space}

/-- The word with one letter. -/
theorem IsComposable.exists_eq {s t : Prop} {k : ℕ} {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)}
    {b : Fin k → LinkChord K p} (h : IsComposable s t β b) (hk : k = 1) {y : LinkChord K p}
    (hb : ∀ j, b j = y) :
    s = (y.finish ∈ unitConormal K) ∧ t = (y.start ∈ unitConormal K) ∧
      ∑ j, (b j).degree = y.degree ∧ ∃ γ δ, ∀ (R : Type) [CommRing R],
        MonoidAlgebra.of R _ (alternatingWord β b) = MonoidAlgebra.of R _ (Monoid.Coprod.inl γ) *
          (MonoidAlgebra.of R _ (chordLetter y) * MonoidAlgebra.of R _ (Monoid.Coprod.inl δ)) := by
  subst hk
  obtain rfl := hb 0
  refine ⟨h.eq_finish, h.tail.eq.symm, by simp, β 0, β 1, fun R _ => ?_⟩
  rw [of_alternatingWord_succ, of_alternatingWord_zero]
  rfl

namespace DiscKind.Count

variable {X : Type} {𝒟 : DiscKind X (LinkChord K p)} {C : 𝒟.Count} {w : LinkChord K p → ℕ}
  {y : LinkChord K p} {s t : X → Prop} {deg : X → ℕ} {n : ℕ} {a : X}

/-- The ends, the degree and the word of a leading disc. -/
theorem HasLeadingDisc.exists_word (h : C.HasLeadingDisc w a y) (hC : C.HasPathWords s t deg n) :
    s a = (y.finish ∈ unitConormal K) ∧ t a = (y.start ∈ unitConormal K) ∧
      y.degree + n = deg a ∧ ∃ (i : C.index a) (γ δ : Multiplicative (ℤ × ℤ)),
        MonoidAlgebra.of ℤ[T;T⁻¹] _ (alternatingWord (C.arc i) (𝒟.chord (C.disc i))) =
          MonoidAlgebra.of _ _ (Monoid.Coprod.inl γ) * (MonoidAlgebra.of _ _ (chordLetter y) *
            MonoidAlgebra.of _ _ (Monoid.Coprod.inl δ)) ∧
        ∀ i' ≠ i, ∀ j, w (𝒟.chord (C.disc i') j) < w y := by
  obtain ⟨i, ⟨hk, hb⟩, hi⟩ := h
  obtain ⟨h1, h2, -⟩ := hC a i
  obtain ⟨h3, h4, h5, γ, δ, h6⟩ := h1.exists_eq hk hb
  exact ⟨h3, h4, h5 ▸ h2, i, γ, δ, h6 _, hi⟩

open TripleMatrix

variable {R M N : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
  (g : Multiplicative (ℤ × ℤ) →* R) {θ : LinkChord K p → TripleMatrix R M N}

/-- The matrix of the letter of a leading disc can be chosen so that the value of the count has a
given matrix. -/
theorem HasLeadingDisc.exists_solution (h : C.HasLeadingDisc w a y) (hC : C.HasPathWords s t deg n)
    (hθ : ∀ z, w z < w y → θ z ∈ piece (z.finish ∈ unitConormal K) (z.start ∈ unitConormal K)
      z.degree) {φ : TripleMatrix R M N}
    (hφ : φ ∈ piece (y.finish ∈ unitConormal K) (y.start ∈ unitConormal K) y.degree) :
    ∃ b ∈ piece (y.finish ∈ unitConormal K) (y.start ∈ unitConormal K) y.degree,
      ∀ θ' : LinkChord K p → TripleMatrix R M N, (∀ z, w z < w y → θ' z = θ z) → θ' y = b →
        evalWords (classes g) θ' (C.toDiscCount.value a) * unitAt (t a) = φ := by
  classical
  obtain ⟨h1, h2, h3, i, γ, δ, h4, h5⟩ := h.exists_word hC
  rw [← h1, ← h2] at hφ ⊢
  let r := ∑ i' ∈ (@Finset.univ _ (C.fintype a)).erase i,
    (C.sign i' : ℤ) • (evalWords (classes g) θ
      (MonoidAlgebra.of _ _ (alternatingWord (C.arc i') (𝒟.chord (C.disc i')))) * unitAt (t a))
  have hr : r ∈ piece (s a) (t a) y.degree := by
    refine sum_mem fun i' hi' => zsmul_mem ?_ _
    have h6 := evalWords_mem g θ (hC a i').1 fun j => hθ _ (h5 i' (Finset.ne_of_mem_erase hi') j)
    have h7 : ∑ j, (𝒟.chord (C.disc i') j).degree = y.degree := by
      have := (hC a i').2.1
      omega
    rwa [h7] at h6
  have hd := sub_mem hφ hr
  refine ⟨_, zsmul_mem (mul_classes_mem g δ⁻¹ (classes_mul_mem g γ⁻¹ hd)) (C.sign i),
    fun θ' hθ' hy => ?_⟩
  have h6 := evalWords_value (θ := θ') g C .id a
  simp only [LinearMap.id_apply] at h6
  rw [h6, Finset.sum_mul, ← Finset.add_sum_erase _ _ (@Finset.mem_univ _ (C.fintype a) i), h4]
  have h7 : ∑ i' ∈ (@Finset.univ _ (C.fintype a)).erase i, (C.sign i' : ℤ) • evalWords (classes g)
      θ' (MonoidAlgebra.of _ _ (alternatingWord (C.arc i') (𝒟.chord (C.disc i')))) * unitAt (t a) =
        r := Finset.sum_congr rfl fun i' hi' => by
    rw [evalWords_congr g θ _ fun j => hθ' _ (h5 i' (Finset.ne_of_mem_erase hi') j),
      smul_mul_assoc]
  have hγ (x : TripleMatrix R M N) : classes g γ * (classes g γ⁻¹ * x) = x := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have hδ (x : TripleMatrix R M N) : x * classes g δ⁻¹ * classes g δ = x := by
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  rw [h7, map_mul, map_mul, evalWords_inl, evalWords_inl, evalWords_chordLetter, hy, smul_mul_assoc,
    smul_mul_assoc, hδ, mul_smul_comm, hγ, smul_mul_assoc, smul_smul, Int.units_coe_mul_self,
    one_smul, mul_unitAt hd, sub_add_cancel]

/-- Classes of the torus around a matrix can be cancelled. -/
private theorem classes_cancel (γ δ : Multiplicative (ℤ × ℤ)) (x : TripleMatrix R M N) (s : Prop) :
    classes g γ⁻¹ * (classes g γ * (x * classes g δ) * unitAt s) * classes g δ⁻¹ =
      x * unitAt s := by
  rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, mul_assoc,
    ← classes_mul_unitAt, mul_assoc, ← mul_assoc (classes g δ), ← map_mul, mul_inv_cancel, map_one,
    one_mul]

private theorem eq_zero_of_classes {γ δ : Multiplicative (ℤ × ℤ)} {x : TripleMatrix R M N}
    {s : Prop} (h : classes g γ * (x * classes g δ) * unitAt s = 0) : x * unitAt s = 0 := by
  rw [← classes_cancel g γ δ, h, mul_zero, zero_mul]

/-- If the derivative of the value of a count has the matrix zero, and so have those of the letters
of smaller rank, then so has that of the letter of the leading disc. -/
theorem HasLeadingDisc.evalWords_eq_zero (h : C.HasLeadingDisc w a y)
    (hC : C.HasPathWords s t deg n)
    (hθ : ∀ z, θ z ∈ piece (z.finish ∈ unitConormal K) (z.start ∈ unitConormal K) z.degree)
    {deg' : LinkChord K p → ℕ} {d : LinkChord K p → WordAlgebra ℤ[T;T⁻¹] (LinkChord K p)}
    (hd : ∀ z, w z < w y → evalWords (classes g) θ (d z) * unitAt (z.start ∈ unitConormal K) = 0)
    (h0 : evalWords (classes g) θ (wordDer deg' d (C.toDiscCount.value a)) * unitAt (t a) = 0) :
    evalWords (classes g) θ (d y) * unitAt (y.start ∈ unitConormal K) = 0 := by
  obtain ⟨-, h2, -, i, γ, δ, h4, h5⟩ := h.exists_word hC
  rw [evalWords_value, Finset.sum_mul, Finset.sum_eq_single i, h4, wordDer_mul, wordDer_inl,
    zero_mul, add_zero, wordDer_mul, wordDer_inl, mul_zero, zero_add, wordDer_chordLetter,
    wordParity_inl, map_mul, map_mul, evalWords_inl, evalWords_inl, smul_mul_assoc] at h0
  · rw [← h2]
    refine eq_zero_of_classes g ?_ (γ := γ) (δ := δ)
    rw [← one_smul ℤ (_ * _), ← Int.units_coe_mul_self (C.sign i), mul_smul, h0, smul_zero]
  · intro i' _ hi'
    rw [smul_mul_assoc, evalWords_wordDer_eq_zero g θ (hC a i').1 (fun j => hθ _) deg' fun j =>
      hd _ (h5 i' hi' j), smul_zero]
  · exact fun h => (h (@Finset.mem_univ _ (C.fintype a) i)).elim

/-- If the value of a count has the matrix zero, before and after a substitution that keeps the
matrices of the letters of smaller rank, then the substitution keeps that of the letter of the
leading disc. -/
theorem HasLeadingDisc.evalWords_eq (h : C.HasLeadingDisc w a y) (hC : C.HasPathWords s t deg n)
    (hθ : ∀ z, θ z ∈ piece (z.finish ∈ unitConormal K) (z.start ∈ unitConormal K) z.degree)
    {K' : SpaceKnot} {p' : Space} {θ' : LinkChord K' p' → TripleMatrix R M N}
    {f : LinkChord K p → WordAlgebra ℤ[T;T⁻¹] (LinkChord K' p')}
    (hf : ∀ z, w z < w y →
      evalWords (classes g) θ' (f z) * unitAt (z.start ∈ unitConormal K) = θ z)
    (h0 : evalWords (classes g) θ (C.toDiscCount.value a) * unitAt (t a) = 0)
    (h1 : evalWords (classes g) θ' (wordHom f (C.toDiscCount.value a)) * unitAt (t a) = 0) :
    evalWords (classes g) θ' (f y) * unitAt (y.start ∈ unitConormal K) = θ y := by
  obtain ⟨-, h2, -, i, γ, δ, h4, h5⟩ := h.exists_word hC
  have h6 := evalWords_value (θ := θ) g C .id a
  have h7 := evalWords_value (θ := θ') g C (wordHom f).toLinearMap a
  simp only [LinearMap.id_apply, AlgHom.toLinearMap_apply] at h6 h7
  have h0 := congrArg₂ (· - ·) h1 h0
  simp only [h6, h7, ← sub_mul, ← Finset.sum_sub_distrib, ← smul_sub, sub_zero] at h0
  rw [Finset.sum_mul, Finset.sum_eq_single i, h4, smul_mul_assoc] at h0
  · have h8 := eq_zero_of_classes g (γ := γ) (δ := δ) (s := t a)
      (x := evalWords (classes g) θ' (f y) - θ y) (by
        rw [← one_smul ℤ (_ * _), ← Int.units_coe_mul_self (C.sign i), mul_smul,
          ← smul_zero (C.sign i : ℤ), ← h0]
        simp only [map_mul, wordHom_inl, wordHom_chordLetter, evalWords_inl, evalWords_chordLetter,
          mul_sub, sub_mul])
    rw [sub_mul, sub_eq_zero, h2, mul_unitAt (hθ y)] at h8
    exact h8
  · intro i' _ hi'
    rw [smul_mul_assoc, sub_mul, evalWords_wordHom g θ' (hC a i').1 (fun j => hθ _)
      fun j => hf _ (h5 i' hi' j), sub_self, smul_zero]
  · exact fun h => (h (@Finset.mem_univ _ (C.fintype a) i)).elim

/-- A subring with the classes of the torus, the value of the count and the matrices of the letters
of smaller rank has the matrix of the letter of the leading disc. -/
theorem HasLeadingDisc.mem_subring (h : C.HasLeadingDisc w a y) (hC : C.HasPathWords s t deg n)
    (hy : θ y ∈ piece (y.finish ∈ unitConormal K) (y.start ∈ unitConormal K) y.degree)
    (S : Subring (TripleMatrix R M N)) (hg : ∀ γ, classes g γ ∈ S)
    (hu : unitAt (y.start ∈ unitConormal K) ∈ S) (hθ : ∀ z, w z < w y → θ z ∈ S)
    (h0 : evalWords (classes g) θ (C.toDiscCount.value a) * unitAt (t a) ∈ S) : θ y ∈ S := by
  classical
  obtain ⟨-, h2, -, i, γ, δ, h4, h5⟩ := h.exists_word hC
  rw [← h2] at hy hu
  have h6 := evalWords_value (θ := θ) g C .id a
  simp only [LinearMap.id_apply] at h6
  rw [h6, Finset.sum_mul, ← Finset.add_sum_erase _ _ (@Finset.mem_univ _ (C.fintype a) i),
    add_mem_cancel_right (sum_mem fun i' hi' => ?_), h4] at h0
  · have h7 := mul_mem (mul_mem (hg γ⁻¹) (zsmul_mem h0 (C.sign i))) (hg δ⁻¹)
    rwa [smul_mul_assoc, smul_smul, Int.units_coe_mul_self, one_smul, map_mul, map_mul,
      evalWords_inl, evalWords_inl, evalWords_chordLetter, classes_cancel, mul_unitAt hy] at h7
  · rw [smul_mul_assoc]
    exact zsmul_mem (mul_mem (evalWords_mem_subring g θ hg _ fun j =>
      hθ _ (h5 i' (Finset.ne_of_mem_erase hi') j)) hu) _

/-- A chord with a leading disc of the differential is not of lowest degree, so its matrix is
zero. -/
theorem HasLeadingDisc.eq_zero {𝒞 : DiscKind (LinkChord K p) (LinkChord K p)} {C : 𝒞.Count}
    {x : LinkChord K p} (h : C.HasLeadingDisc w x y)
    (hC : C.HasPathWords (fun a => a.finish ∈ unitConormal K) (fun a => a.start ∈ unitConormal K)
      LinkChord.degree 1) {b : TripleMatrix R M N}
    (hb : b ∈ piece (x.finish ∈ unitConormal K) (x.start ∈ unitConormal K) x.degree) : b = 0 := by
  obtain ⟨h1, -, h3, -⟩ := h.exists_word hC
  refine TripleMatrix.ext (hb.1 ?_) (hb.2.1 ?_) (hb.2.2.1 fun h4 => ?_) (hb.2.2.2 ?_)
  · omega
  · omega
  · have := LinkChord.degree_pos_of_notMem (h1 ▸ h4.1)
    omega
  · omega

end DiscKind.Count

section Cobordism

open TripleMatrix

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {𝒞₁ : DiscKind (LinkChord K₁ p₁) (LinkChord K₁ p₁)}
  {𝒞₀ : DiscKind (LinkChord K₀ p₀) (LinkChord K₀ p₀)}
  {ℱ : DiscKind (LinkChord K₁ p₁) (LinkChord K₀ p₀)} {C₁ : 𝒞₁.Count} {C₀ : 𝒞₀.Count} {F : ℱ.Count}
  {R M N : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
  (g : Multiplicative (ℤ × ℤ) →* R)

/-- **Matrices for the chords of a cobordism with leading discs**: matrices `φ` for the chords at the
positive end, zero on the values of the differential, are those of the values of the cobordism for
matrices `θ` of the same sort for the chords at the negative end. -/
theorem exists_matrices {φ : LinkChord K₁ p₁ → TripleMatrix R M N}
    (hφ : ∀ z, φ z ∈ piece (z.finish ∈ unitConormal K₁) (z.start ∈ unitConormal K₁) z.degree)
    (hφ₀ : ∀ z, evalWords (classes g) φ (C₁.toDiscCount.value z) *
      unitAt (z.start ∈ unitConormal K₁) = 0)
    (hC₁ : C₁.HasPathWords (fun a => a.finish ∈ unitConormal K₁)
      (fun a => a.start ∈ unitConormal K₁) LinkChord.degree 1)
    (hC₀ : C₀.HasPathWords (fun a => a.finish ∈ unitConormal K₀)
      (fun a => a.start ∈ unitConormal K₀) LinkChord.degree 1)
    (hsq : ∀ c, wordDer LinkChord.degree C₀.toDiscCount.value (C₀.toDiscCount.value c) = 0)
    (hF : F.HasPathWords (fun a => a.finish ∈ unitConormal K₁)
      (fun a => a.start ∈ unitConormal K₁) LinkChord.degree 0)
    (hchain : ∀ c, wordHom F.toDiscCount.value (C₁.toDiscCount.value c) =
      wordDer LinkChord.degree C₀.toDiscCount.value (F.toDiscCount.value c)) {I Q₁ Q₀ : Type}
    (e₁ : I ⊕ (Q₁ ⊕ Q₁) ≃ LinkChord K₁ p₁) (e₀ : I ⊕ (Q₀ ⊕ Q₀) ≃ LinkChord K₀ p₀)
    {w₁ : LinkChord K₁ p₁ → ℕ} {w₀ : LinkChord K₀ p₀ → ℕ}
    (hw : ∀ i, w₁ (e₁ (.inl i)) = w₀ (e₀ (.inl i)))
    (hwQ : ∀ q, w₁ (e₁ (.inr (.inr q))) = w₁ (e₁ (.inr (.inl q))))
    (hlead : ∀ i, F.HasLeadingDisc w₀ (e₁ (.inl i)) (e₀ (.inl i)))
    (hsmall : ∀ q (i : F.index (e₁ (.inr q))) j, w₀ (ℱ.chord (F.disc i) j) < w₁ (e₁ (.inr q)))
    (hpair₀ : ∀ q, C₀.HasLeadingDisc w₀ (e₀ (.inr (.inl q))) (e₀ (.inr (.inr q))))
    (hpair₁ : ∀ q, C₁.HasLeadingDisc w₁ (e₁ (.inr (.inl q))) (e₁ (.inr (.inr q))))
    (hsmall₁ : ∀ c (i : C₁.index (e₁ (.inl c))) j,
      w₁ (𝒞₁.chord (C₁.disc i) j) < w₁ (e₁ (.inl c))) :
    ∃ θ : LinkChord K₀ p₀ → TripleMatrix R M N,
      (∀ z, θ z ∈ piece (z.finish ∈ unitConormal K₀) (z.start ∈ unitConormal K₀) z.degree) ∧
      (∀ z, evalWords (classes g) θ (F.toDiscCount.value z) * unitAt (z.start ∈ unitConormal K₁) =
        φ z) ∧
      ∀ c, evalWords (classes g) θ (C₀.toDiscCount.value c) * unitAt (c.start ∈ unitConormal K₀) =
        0 := by
  obtain ⟨θ, hθ⟩ := exists_forall_of_rank w₀ (B := TripleMatrix R M N)
    (P := fun y θ => (∀ z, w₀ z < w₀ y → θ z ∈ piece (z.finish ∈ unitConormal K₀)
      (z.start ∈ unitConormal K₀) z.degree) →
        θ y ∈ piece (y.finish ∈ unitConormal K₀) (y.start ∈ unitConormal K₀) y.degree ∧
        (∀ i, e₀ (.inl i) = y → evalWords (classes g) θ (F.toDiscCount.value (e₁ (.inl i))) *
          unitAt ((e₁ (.inl i)).start ∈ unitConormal K₁) = φ (e₁ (.inl i))) ∧
        ∀ q, e₀ (.inr (.inr q)) = y →
          evalWords (classes g) θ (C₀.toDiscCount.value (e₀ (.inr (.inl q)))) *
            unitAt ((e₀ (.inr (.inl q))).start ∈ unitConormal K₀) = 0) fun y θ => by
    by_cases h : ∀ z, w₀ z < w₀ y → θ z ∈ piece (z.finish ∈ unitConormal K₀)
      (z.start ∈ unitConormal K₀) z.degree
    swap
    · exact ⟨0, fun θ' hθ' _ h' => (h fun z hz => hθ' z hz ▸ h' z hz).elim⟩
    obtain ⟨i | q | q, rfl⟩ := e₀.surjective y
    · obtain ⟨h1, h2, h3, -⟩ := (hlead i).exists_word hF
      have h4 := hφ (e₁ (.inl i))
      rw [h1, h2, ← h3] at h4
      obtain ⟨b, hb, h5⟩ := (hlead i).exists_solution g hF h h4
      refine ⟨b, fun θ' hθ' hy _ => ⟨hy ▸ hb, fun i' hi' => ?_, fun q hq => by simp at hq⟩⟩
      obtain rfl : i' = i := by simpa using hi'
      exact h5 θ' hθ' hy
    · exact ⟨0, fun θ' _ hy _ => ⟨hy ▸ zero_mem _, fun i hi => by simp at hi,
        fun q hq => by simp at hq⟩⟩
    · obtain ⟨b, hb, h5⟩ := (hpair₀ q).exists_solution g hC₀ h (zero_mem _)
      refine ⟨b, fun θ' hθ' hy _ => ⟨hy ▸ hb, fun i hi => by simp at hi, fun q' hq' => ?_⟩⟩
      obtain rfl : q' = q := by simpa using hq'
      exact h5 θ' hθ' hy
  have hθ₀ (y) : θ y ∈ piece (y.finish ∈ unitConormal K₀) (y.start ∈ unitConormal K₀) y.degree := by
    induction h : w₀ y using Nat.strong_induction_on generalizing y with
    | _ n ih => exact (hθ y fun z hz => ih _ (h ▸ hz) z rfl).1
  replace hθ (y) := (hθ y fun z _ => hθ₀ z).2
  have key (n : ℕ) : (∀ z, w₁ z < n → evalWords (classes g) θ (F.toDiscCount.value z) *
      unitAt (z.start ∈ unitConormal K₁) = φ z) ∧ ∀ c, w₀ c < n →
        evalWords (classes g) θ (C₀.toDiscCount.value c) * unitAt (c.start ∈ unitConormal K₀) =
          0 := by
    induction n with
    | zero => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      refine ⟨fun z hz => ?_, fun c hc => ?_⟩
      · obtain h | h := (Nat.lt_succ_iff.1 hz).lt_or_eq
        · exact ih.1 z h
        obtain ⟨i | q | q, rfl⟩ := e₁.surjective z
        · exact (hθ _).1 i rfl
        · rw [(hpair₁ q).eq_zero hC₁ (evalWords_value_mem g hF hθ₀ rfl),
            (hpair₁ q).eq_zero hC₁ (hφ _)]
        · refine (hpair₁ q).evalWords_eq g hC₁ hφ (fun z hz => ih.1 z (h ▸ hz)) (hφ₀ _) ?_
          rw [hchain]
          exact evalWords_wordDer_value g hF hθ₀ _ fun i j => ih.2 _ (h ▸ hwQ q ▸ hsmall _ i j)
      · obtain h | h := (Nat.lt_succ_iff.1 hc).lt_or_eq
        · exact ih.2 c h
        obtain ⟨i | q | q, rfl⟩ := e₀.surjective c
        · refine (hlead i).evalWords_eq_zero g hF hθ₀ (fun z hz => ih.2 z (h ▸ hz))
            (deg' := LinkChord.degree) ?_
          rw [← hchain, evalWords_wordHom_value g hC₁ hφ fun j k => ih.1 _
            (h ▸ hw i ▸ hsmall₁ i j k)]
          exact hφ₀ _
        · exact (hθ _).2 q rfl
        · refine (hpair₀ q).evalWords_eq_zero g hC₀ hθ₀ (fun z hz => ih.2 z (h ▸ hz))
            (deg' := LinkChord.degree) ?_
          rw [hsq, map_zero, zero_mul]
  exact ⟨θ, hθ₀, fun z => (key _).1 z (Nat.lt_succ_self _), fun c =>
    (key _).2 c (Nat.lt_succ_self _)⟩

end Cobordism

end KnotContact

end
