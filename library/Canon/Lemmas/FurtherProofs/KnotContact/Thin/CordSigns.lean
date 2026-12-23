/-
Signs of the cords make the letters of a thin knot the crossings of Ng.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Letter
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Passage
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Units

/-!
# Signs of the cords

Twists of the shape of crossings that respect two half turns over the integers determine these half
turns up to signs, if the unknot has only one augmentation.  A change of the signs of the cords
makes the half turns those of Ng and the twists his crossings.

## Main results

* `NgDGA.signTwist_mul_signTwist`: changes of signs have order two.
* `KnotContact.Thin.exists_signTwist`: the letters are crossings.
-/

noncomputable section

namespace NgDGA

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- A change of the signs of the cords has order two. -/
theorem signTwist_mul_signTwist (s : OffDiag ι → ℤˣ) : signTwist R s * signTwist R s = 1 := by
  refine Twist.ext (FreeAlgebra.hom_ext (funext fun p => ?_)) ?_ ?_
  · have h : (s p : ℤ) * s p = 1 := Int.isUnit_mul_self (s p).isUnit
    simp only [signTwist, Twist.mul_φ, Function.comp_apply, AlgHom.comp_apply,
      FreeAlgebra.lift_ι_apply, map_zsmul, smul_smul, h, one_smul, Twist.one_φ, AlgHom.id_apply]
  · simp [Twist.mul_L, signTwist]
  · simp [Twist.mul_R', signTwist]

omit [Fintype ι] in
/-- A matrix of cords after a change of the signs. -/
theorem weighted_map_signTwist (α : ι → ι → R) (δ : R) (s : OffDiag ι → ℤˣ) :
    (weighted α δ (FreeAlgebra.ι R)).map (signTwist R s).φ =
      weighted α δ fun p => (s p : ℤ) • FreeAlgebra.ι R p := by
  rw [weighted_map]
  congr 1
  ext p
  simp [signTwist]

end NgDGA

namespace KnotContact.Thin

open NgDGA

variable {n : ℕ}

theorem signTwist_conj_L (s : OffDiag (Fin n) → ℤˣ) (G : Twist ℤ (Fin n)) :
    (signTwist ℤ s * G * signTwist ℤ s).L = G.L.map (signTwist ℤ s).φ := by
  simp [Twist.mul_L, signTwist]

theorem signTwist_conj_R' (s : OffDiag (Fin n) → ℤˣ) (G : Twist ℤ (Fin n)) :
    (signTwist ℤ s * G * signTwist ℤ s).R' = G.R'.map (signTwist ℤ s).φ := by
  simp [Twist.mul_R', signTwist]

/-- A twist that respects a matrix of cords still does so after a change of the signs. -/
private theorem map_conj_signTwist {s : OffDiag (Fin n) → ℤˣ} {ε : ℤˣ} {G : Twist ℤ (Fin n)}
    {M M₀ : Matrix (Fin n) (Fin n) (CordAlg ℤ (Fin n))}
    (hM : M.map (signTwist ℤ s).φ = (ε : ℤ) • M₀) (hG : M.map G.φ = G.L * M * G.R') :
    M₀.map (signTwist ℤ s * G * signTwist ℤ s).φ =
      (signTwist ℤ s * G * signTwist ℤ s).L * M₀ * (signTwist ℤ s * G * signTwist ℤ s).R' := by
  have hε : (ε : ℤ) * ε = 1 := Int.isUnit_mul_self ε.isUnit
  have hs (A : Matrix (Fin n) (Fin n) (CordAlg ℤ (Fin n)))
      (F : CordAlg ℤ (Fin n) →ₐ[ℤ] CordAlg ℤ (Fin n)) :
      ((ε : ℤ) • A).map F = (ε : ℤ) • A.map F := Matrix.map_smul F _ (map_zsmul F _) A
  have h1 : M₀.map (signTwist ℤ s).φ = (ε : ℤ) • M := by
    have h2 : (M.map (signTwist ℤ s).φ).map (signTwist ℤ s).φ = M := by
      rw [Matrix.map_map]
      exact Matrix.ext fun i j =>
        AlgHom.congr_fun (congrArg Twist.φ (signTwist_mul_signTwist (R := ℤ) s)) (M i j)
    rw [← h2, hM, hs, smul_smul, hε, one_smul]
  have h3 : M₀.map (signTwist ℤ s * G * signTwist ℤ s).φ =
      ((M₀.map (signTwist ℤ s).φ).map G.φ).map (signTwist ℤ s).φ := by
    simp [Matrix.map_map, Function.comp_def]
  rw [h3, h1, hs, hs, hG, Matrix.map_mul, Matrix.map_mul, hM, signTwist_conj_L, signTwist_conj_R',
    mul_smul_comm, smul_mul_assoc, smul_smul, hε, one_smul]

open scoped DualNumber in
/-- The entries of the two half turns agree. -/
private theorem entries_eq_of_letters (hn : 2 ≤ n) {N : ℤ} {w : Bool → Weight ℤ (Fin n)}
    (hα : ∀ b i j, j < i → (w b).α i j = 0) (hβ : ∀ b i j, i < j → (w b).β i j = 0)
    (hδ : ∀ b, (w b).δ = N) (hγ : ∀ b, (w b).γ = N)
    (hun : ∀ b i j, (i < j → IsUnit ((w b).α i j)) ∧ (j < i → IsUnit ((w b).β i j)))
    {t : Fin (n - 1) → Twist ℤ (Fin n)} {x y : Fin (n - 1) → ℤ}
    (hL : ∀ k, (t k).L = swapMat (lowStrand k) (highStrand k) (x k • FreeAlgebra.ι ℤ
      (⟨(highStrand k, lowStrand k), (lowStrand_ne_highStrand k).symm⟩ : OffDiag (Fin n))))
    (hR : ∀ k, (t k).R' = swapMat (lowStrand k) (highStrand k) (y k • FreeAlgebra.ι ℤ
      (⟨(lowStrand k, highStrand k), lowStrand_ne_highStrand k⟩ : OffDiag (Fin n))))
    (hφ : ∀ k, IsLinearLetter (t k).φ k) (hv : ∀ k b, (t k).IsValid (w b)) {i j : Fin n}
    (hij : i ≠ j) : (w true).α i j + (w true).β i j = (w false).α i j + (w false).β i j := by
  choose σ hσ using hφ
  have hσ1 : ∀ k p, FreeAlgebra.lift ℤ (fun _ : OffDiag (Fin n) => (ε : ℤ[ε]))
      ((t k).φ (FreeAlgebra.ι ℤ p)) = (σ k p : ℤ) • (ε : ℤ[ε]) := fun k p => by
    simpa using hσ k ℤ (fun _ _ => 1) p
  have hA (k b) := (weights_of_letter (u := 1) (v := 1) (x := x k) (y := y k)
    (by simpa using! hL k) (by simpa using! hR k) (hσ1 k) (hv k b).mapA).2
  have hH (k b) := (weights_of_letter (u := 1) (v := 1) (x := x k) (y := y k)
    (by simpa using! hL k) (by simpa using! hR k) (hσ1 k) (hv k b).mapH).2
  simp only [Pi.one_apply, Units.val_one, one_mul, hδ, hγ] at hA hH
  have hunit (b) {i j : Fin n} (h : i ≠ j) : IsUnit ((w b).α i j + (w b).β i j) := by
    rcases h.lt_or_gt with h | h
    · rw [hβ b i j h, add_zero]
      exact (hun b i j).1 h
    · rw [hα b i j h, zero_add]
      exact (hun b i j).2 h
  have hlt (k : Fin (n - 1)) : lowStrand k < highStrand k := by
    simp [lowStrand, highStrand, Fin.lt_def]
  set c : Bool → Fin n → Fin n → ℤ := fun b i j => (w b).α i j + (w b).β i j with hc
  have hσ2 (k p) : (σ k p : ℤ) * σ k p = 1 := Int.isUnit_mul_self (σ k p).isUnit
  -- at the two strands of a letter the entries agree
  have h1 (k) : c true (lowStrand k) (highStrand k) * c false (lowStrand k) (highStrand k) = 1 := by
    have h (b) := hA k b _ _ (lowStrand_ne_highStrand k)
    simp [hα _ _ _ (hlt k), (lowStrand_ne_highStrand k).symm] at h
    have h2 : c true (lowStrand k) (highStrand k) = c false (lowStrand k) (highStrand k) := by
      simp only [hc, hβ _ _ _ (hlt k), add_zero]
      exact mul_left_cancel₀ (Units.ne_zero _) (h.2.trans h.1.symm)
    rw [h2]
    exact Int.isUnit_mul_self (hunit false (lowStrand_ne_highStrand k))
  have h2 (k) : c true (highStrand k) (lowStrand k) * c false (highStrand k) (lowStrand k) = 1 := by
    have h (b) := hH k b _ _ (lowStrand_ne_highStrand k).symm
    simp [hβ _ _ _ (hlt k), (lowStrand_ne_highStrand k).symm] at h
    have h2 : c true (highStrand k) (lowStrand k) = c false (highStrand k) (lowStrand k) := by
      simp only [hc, hα _ _ _ (hlt k), zero_add]
      exact mul_left_cancel₀ (Units.ne_zero _) (h.2.trans h.1.symm)
    rw [h2]
    exact Int.isUnit_mul_self (hunit false (lowStrand_ne_highStrand k).symm)
  have h3 := eq_of_forall_strandSwap (f := fun i j => c true i j * c false i j)
    (fun k i j hij => ?_) hij (lowStrand_ne_highStrand ⟨0, by omega⟩)
  · have h4 := h3.trans (h1 _)
    have h5 := Int.isUnit_mul_self (hunit false hij)
    linear_combination c false i j * h4 - c true i j * h5
  · by_cases hp : i = lowStrand k ∧ j = highStrand k
    · obtain ⟨rfl, rfl⟩ := hp
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, h1, h2]
    · by_cases hq : i = highStrand k ∧ j = lowStrand k
      · obtain ⟨rfl, rfl⟩ := hq
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, h1, h2]
      · have h4 (b) : c b (strandSwap k i) (strandSwap k j) = σ k ⟨(i, j), hij⟩ * c b i j := by
          have ha := hA k b i j hij
          have hb := hH k b i j hij
          rw [if_neg hp, if_neg hq, sub_zero, sub_zero] at ha hb
          simp only [hc, mul_add, ha, hb]
        simp only [h4]
        linear_combination c true i j * c false i j * hσ2 k ⟨(i, j), hij⟩

/-- **The letters are crossings.**  Twists with the shape of crossings that respect two half turns
with integers are crossings after a change of the signs of the cords, if the unknot has only one
augmentation. -/
theorem exists_signTwist (hn : 2 ≤ n) {N : ℤ} {w : Bool → Weight ℤ (Fin n)}
    (hα : ∀ b i j, j < i → (w b).α i j = 0) (hβ : ∀ b i j, i < j → (w b).β i j = 0)
    (hδ : ∀ b, (w b).δ = N) (hγ : ∀ b, (w b).γ = N) {J : Type*}
    {G : J → Fin (n - 1) × Bool → Twist ℤ (Fin n)}
    (hL : ∀ j g, ∃ x : ℤ, (G j g).L =
      swapMat (outer g) (inner g) (x • FreeAlgebra.ι ℤ (inward g)))
    (hR : ∀ j g, ∃ y : ℤ, (G j g).R' =
      swapMat (outer g) (inner g) (y • FreeAlgebra.ι ℤ (outward g)))
    (hφ : ∀ j g, IsLinearLetter (G j g).φ g.1) (hv : ∀ j g b, (G j g).IsValid (w b))
    (f : Fin (n - 1) → J)
    (hu : ∀ (S : Type) [CommRing S] (P U μ : Sˣ), ∃ l : Fin n → Sˣ, ∏ i, l i = P ∧
      ∀ g g' : CordAlg ℤ (Fin n) →ₐ[ℤ] S,
        ((List.ofFn fun k => G (f k) (k, true)).reverse.prod).IsClosed (w true) (w false) l U μ g →
        ((List.ofFn fun k => G (f k) (k, true)).reverse.prod).IsClosed (w true) (w false) l U μ g' →
        g = g') :
    ∃ (s : OffDiag (Fin n) → ℤˣ) (ε : ℤˣ),
      (∀ b, (w b).mA.map (signTwist ℤ s).φ = (ε : ℤ) • (braidWeight (1 : ℤ) 0 0 1 n).mA ∧
        (w b).mH.map (signTwist ℤ s).φ = (ε : ℤ) • (braidWeight (1 : ℤ) 0 0 1 n).mH) ∧
      ∀ j g, signTwist ℤ s * G j g * signTwist ℤ s = swapTwist ℤ (outer_ne_inner g) := by
  have hL1 (k) := hL (f k) (k, true)
  have hR1 (k) := hR (f k) (k, true)
  choose x hx using hL1
  choose y hy using hR1
  obtain ⟨hN, hun⟩ := Twist.isUnit_of_unique hn (N := N.natAbs) (w := w)
    (fun b => ⟨hα b, hβ b, by rw [hδ], by rw [hγ]⟩) (t := fun k => G (f k) (k, true))
    (fun k => ⟨1, 1, x k, y k, by simpa using! hx k, by simpa using! hy k⟩)
    (fun k => hφ _ _) (fun k b => hv _ _ b) hu
  have heq := fun {i j} => entries_eq_of_letters (i := i) (j := j) hn hα hβ hδ hγ hun (x := x)
    (y := y) hx hy (fun k => hφ _ _) (fun k b => hv _ _ b)
  obtain ⟨ε, rfl⟩ : ∃ ε : ℤˣ, (ε : ℤ) = N := Int.isUnit_iff_natAbs_eq.2 hN
  have hunit (p : OffDiag (Fin n)) :
      ∃ a : ℤˣ, (a : ℤ) = (w false).α p.1.1 p.1.2 + (w false).β p.1.1 p.1.2 := by
    rcases lt_or_gt_of_ne p.2 with h | h
    · rw [hβ _ _ _ h, add_zero]
      exact (hun _ _ _).1 h
    · rw [hα _ _ _ h, zero_add]
      exact (hun _ _ _).2 h
  choose a ha using hunit
  have haa (p) : (a p : ℤ) * a p = 1 := Int.isUnit_mul_self (a p).isUnit
  have hsum (b) (p : OffDiag (Fin n)) : (w b).α p.1.1 p.1.2 + (w b).β p.1.1 p.1.2 = a p := by
    cases b
    · exact (ha p).symm
    · rw [heq p.2, ha]
  have key (b) :
      (w b).mA.map (signTwist ℤ fun p => ε * a p).φ = (ε : ℤ) • (braidWeight (1 : ℤ) 0 0 1 n).mA ∧
      (w b).mH.map (signTwist ℤ fun p => ε * a p).φ =
        (ε : ℤ) • (braidWeight (1 : ℤ) 0 0 1 n).mH := by
    have hs (p : OffDiag (Fin n)) (x : CordAlg ℤ (Fin n)) :
        ((a p : ℤ) : CordAlg ℤ (Fin n)) * ((ε : ℤ) * (a p : ℤ) * x) = (ε : ℤ) * x := by
      rw [← mul_assoc, ← Int.cast_mul, ← Int.cast_mul, mul_left_comm, haa, mul_one]
    constructor
    · rw [Weight.mA, weighted_map_signTwist, hδ]
      ext i j
      rcases lt_trichotomy i j with h | rfl | h
      · have h1 := hsum b ⟨(i, j), h.ne⟩
        simp only [hβ _ _ _ h, add_zero] at h1
        simp [weighted_ne _ _ _ h.ne, h1, Weight.mA, braidWeight, h, Algebra.smul_def, hs]
      · simp [Weight.mA, braidWeight]
      · simp [weighted_ne _ _ _ h.ne', hα _ _ _ h, Weight.mA, braidWeight, h.not_gt,
          Algebra.smul_def]
    · rw [Weight.mH, weighted_map_signTwist, hγ]
      ext i j
      rcases lt_trichotomy i j with h | rfl | h
      · simp [weighted_ne _ _ _ h.ne, hβ _ _ _ h, Weight.mH, braidWeight, h, Algebra.smul_def]
      · simp [Weight.mH, braidWeight]
      · have h1 := hsum b ⟨(i, j), h.ne'⟩
        simp only [hα _ _ _ h, zero_add] at h1
        simp [weighted_ne _ _ _ h.ne', h1, Weight.mH, braidWeight, h.not_gt, Algebra.smul_def, hs]
  refine ⟨fun p => ε * a p, ε, key, fun j g => ?_⟩
  obtain ⟨x', hx'⟩ := hL j g
  obtain ⟨y', hy'⟩ := hR j g
  have hg : (outer g : ℕ) + 1 = inner g ∨ (inner g : ℕ) + 1 = outer g := by
    rcases g with ⟨k, _ | _⟩ <;> simp [outer, inner, lowStrand, highStrand]
  have hone : scaleTwist (R := ℤ) (fun _ : Fin n => 1) = 1 := by
    refine Twist.ext (FreeAlgebra.hom_ext (funext fun p => ?_)) ?_ ?_ <;>
      simp [scaleTwist, Algebra.smul_def]
  have h := Twist.eq_swapTwist_mul_scaleTwist (outer_ne_inner g) hg
    (t := signTwist ℤ (fun p => ε * a p) * G j g * signTwist ℤ fun p => ε * a p)
    ⟨map_conj_signTwist (key false).1 (hv j g false).mapA,
      map_conj_signTwist (key false).2 (hv j g false).mapH⟩ (u := fun _ => 1) (v := fun _ => 1)
    (x := x' * (ε * a (inward g) : ℤˣ)) (y := y' * (ε * a (outward g) : ℤˣ)) ?_ ?_
  · rw [h, hone, mul_one]
  · rw [signTwist_conj_L, hx', swapMat_map]
    simp [signTwist, mul_assoc, inward, Algebra.smul_def]
  · rw [signTwist_conj_R', hy', swapMat_map]
    simp [signTwist, mul_assoc, outward, Algebra.smul_def]

end KnotContact.Thin

end
