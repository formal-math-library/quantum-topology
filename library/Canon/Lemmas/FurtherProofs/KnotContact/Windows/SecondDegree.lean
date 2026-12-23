/-
Differentials whose parts change a second degree.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Windows.Cylinder
import Canon.Lemmas.RingTheory.FreeAlgebraWords

/-!
# Differentials with a second degree

The generators of a semifree algebra have a second degree, and the differential is the sum of three
parts: one keeps this degree, one raises it by `t`, and one lowers it by `t`.  As the square of the
differential is zero, the parts that change the degree anticommute with the part that keeps it.

## Main result

* `KnotContact.Windows.IsSemifree.signedDer_add_signedDer_eq_zero`
-/

namespace KnotContact.Windows

open NgDGA

variable {R : Type*} [CommRing R] {X M : Type*} [AddCommGroup M] {deg : X → ℕ} {g : X → M}

private theorem signedDer_add (d d' : X → FreeAlgebra R X) (p : FreeAlgebra R X) :
    signedDer deg (fun x => d x + d' x) p = signedDer deg d p + signedDer deg d' p := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => simp
  | mul a b ha hb => simp only [signedDer_mul, ha, hb, mul_add, add_mul]; abel
  | add a b ha hb => simp only [map_add, ha, hb]; abel

/-- A derivation whose values change the degrees of the generators by `s` changes all by `s`. -/
private theorem signedDer_mem {d : X → FreeAlgebra R X} {s : M}
    (hd : ∀ x, d x ∈ homog R g (g x + s)) {k : M} {p : FreeAlgebra R X} (hp : p ∈ homog R g k) :
    signedDer deg d p ∈ homog R g (k + s) := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl, rfl⟩ := hx
    induction u with
    | nil =>
      have h1 : signedDer deg d (1 : FreeAlgebra R X) = 0 := twistedDer_one ..
      simp [h1]
    | cons a l ih =>
      have hl : (l.map (FreeAlgebra.ι R)).prod ∈ homog R g (l.map g).sum :=
        Submodule.subset_span ⟨l, rfl, rfl⟩
      simp only [List.map_cons, List.prod_cons, List.sum_cons, signedDer_mul, signedDer_ι, parity_ι,
        smul_mul_assoc]
      have h1 := mul_mem_homog (ι_mem_homog (R := R) g a) ih
      have h2 := mul_mem_homog (hd a) hl
      rw [← add_assoc] at h1
      rw [add_right_comm] at h2
      exact add_mem (Submodule.smul_mem _ _ h1) h2
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

/-- The part of an element in one degree. -/
private theorem exists_part (g : X → M) (k : M) : ∃ L : FreeAlgebra R X →ₗ[R] FreeAlgebra R X,
    (∀ p ∈ homog R g k, L p = p) ∧ ∀ l, l ≠ k → ∀ p ∈ homog R g l, L p = 0 := by
  classical
  let b := FreeAlgebra.basisFreeMonoid R X
  let L := b.constr R fun w => if ((FreeMonoid.toList w).map g).sum = k then b w else 0
  have hL : ∀ w : List X, L (w.map (FreeAlgebra.ι R)).prod =
      if (w.map g).sum = k then (w.map (FreeAlgebra.ι R)).prod else 0 := fun w => by
    have h : b (FreeMonoid.ofList w) = (w.map (FreeAlgebra.ι R)).prod := by
      rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, FreeMonoid.toList_ofList]
    rw [← h, b.constr_basis, FreeMonoid.toList_ofList]
  refine ⟨L, fun p hp => ?_, fun l hl p hp => ?_⟩
  · refine LinearMap.eqOn_span (g := LinearMap.id) ?_ hp
    rintro _ ⟨w, hw, rfl⟩
    rw [hL, if_pos hw, LinearMap.id_apply]
  · refine LinearMap.eqOn_span (g := 0) ?_ hp
    rintro _ ⟨w, hw, rfl⟩
    rw [hL, if_neg (hw.trans_ne hl), LinearMap.zero_apply]

private theorem eq_zero_of_isSemifree {t : M} (h1 : t ≠ 0) (h2 : t + t ≠ 0) (h3 : t + t + t ≠ 0)
    {d₀ d₁ d₂ : X → FreeAlgebra R X} (h : IsSemifree deg fun x => d₀ x + d₁ x + d₂ x)
    (h₀ : ∀ x, d₀ x ∈ homog R g (g x)) (h₁ : ∀ x, d₁ x ∈ homog R g (g x + t))
    (h₂ : ∀ x, d₂ x ∈ homog R g (g x - t)) (x : X) :
    signedDer deg d₁ (d₀ x) + signedDer deg d₀ (d₁ x) = 0 := by
  obtain ⟨L, hL, hL'⟩ := exists_part (R := R) g (g x + t)
  have h0 : ∀ {k : M} {p : FreeAlgebra R X}, p ∈ homog R g k → signedDer deg d₀ p ∈ homog R g k :=
    fun {k p} hp => by
      have h4 := signedDer_mem (deg := deg) (s := 0) (fun x => by simpa using h₀ x) hp
      rwa [add_zero] at h4
  have h2' := fun x => (sub_eq_add_neg (g x) t) ▸ h₂ x
  have h4 := congrArg L (h.signedDer_eq_zero x)
  simp only [signedDer_add, map_add, map_zero] at h4
  rw [hL' _ ?_ _ (h0 (h₀ x)), hL' _ ?_ _ (h0 (h₂ x)), hL' _ ?_ _ (signedDer_mem h₁ (h₁ x)),
    hL' _ ?_ _ (signedDer_mem h₁ (h₂ x)), hL' _ ?_ _ (signedDer_mem h2' (h₀ x)),
    hL' _ ?_ _ (signedDer_mem h2' (h₁ x)), hL' _ ?_ _ (signedDer_mem h2' (h₂ x)),
    hL _ (h0 (h₁ x)), hL _ (signedDer_mem h₁ (h₀ x))] at h4
  · simpa [add_comm] using h4
  all_goals refine sub_ne_zero.1 ?_
  · convert neg_ne_zero.2 h3 using 1
    abel
  · convert neg_ne_zero.2 h1 using 1
    abel
  · convert neg_ne_zero.2 h2 using 1
    abel
  · convert neg_ne_zero.2 h1 using 1
    abel
  · convert h1 using 1
    abel
  · convert neg_ne_zero.2 h2 using 1
    abel
  · convert neg_ne_zero.2 h1 using 1
    abel

/-- **The parts of a differential that change a second degree are flat.** -/
theorem IsSemifree.signedDer_add_signedDer_eq_zero {t : M} (h1 : t ≠ 0) (h2 : t + t ≠ 0)
    (h3 : t + t + t ≠ 0) {d₀ : X → FreeAlgebra R X} {d : ℤˣ → X → FreeAlgebra R X}
    (h : IsSemifree deg fun x => d₀ x + d 1 x + d (-1) x) (h₀ : ∀ x, d₀ x ∈ homog R g (g x))
    (hd : ∀ (σ : ℤˣ) x, d σ x ∈ homog R g (g x + (σ : ℤ) • t)) (σ : ℤˣ) (x : X) :
    signedDer deg (d σ) (d₀ x) + signedDer deg d₀ (d σ x) = 0 := by
  have hp := fun x => by simpa using hd 1 x
  have hn := fun x => by simpa [← sub_eq_add_neg] using hd (-1) x
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact eq_zero_of_isSemifree h1 h2 h3 h h₀ hp hn x
  · have h4 : (fun x => d₀ x + d 1 x + d (-1) x) = fun x => d₀ x + d (-1) x + d 1 x :=
      funext fun x => add_right_comm ..
    rw [h4] at h
    refine eq_zero_of_isSemifree (t := -t) (neg_ne_zero.2 h1) ?_ ?_ h h₀ (fun x => ?_)
      (fun x => ?_) x
    · rwa [← neg_add, neg_ne_zero]
    · rwa [← neg_add, ← neg_add, neg_ne_zero]
    · rw [← sub_eq_add_neg]
      exact hn x
    · rw [sub_neg_eq_add]
      exact hp x

end KnotContact.Windows
