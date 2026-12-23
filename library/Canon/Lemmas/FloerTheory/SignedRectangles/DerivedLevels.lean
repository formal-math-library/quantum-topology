/-
Lemmas only: derivatives along functionals of classes give the identities of the loop operators.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.AlgebraLevels
import Canon.Lemmas.FloerTheory.SignedRectangles.Configurations
import Canon.Lemmas.FloerTheory.SignedRectangles.SymmetricLevels
import Canon.Lemmas.FloerApplications.Signs.Triangle.SignedConfigurations

/-!
# Derived identities of signed counts

The operator of a loop has the signed counts weighted by an additive functional of the classes.
Where signed configurations add up to zero over each class they still do so after the weight of
the class.  So the operators anticommute with the differential, with one another once that is
zero, and pass through the counts of triangles up to the sign of the middle vertex.  A
differential that anticommutes with flips and kills the top is zero in every multiplicity.

## Main results

* `FloerTheory.SignedRectangles.sum_convolve_eq_zero_of_classes`: pairs weighted by their classes.
* `FloerTheory.SignedRectangles.convolve_derived_add_eq_zero`: the first derivative of the square.
* `FloerTheory.SignedRectangles.convolve_derived_anticomm`: the second one.
* `FloerTheory.SignedRectangles.convolve_derived_leibniz`: the derivative of the Leibniz rule.
* `FloerTheory.SignedRectangles.levels_eq_zero_of_sectors`: such a differential is zero.
* `FloerTheory.SignedRectangles.coeff_convolve_single_left`: labels of the products.
-/

open FloerAnalysis.FlavourLevels (convolve)
open FloerTheory.TriangleLevels (finsum_subtype_sum)

noncomputable section

namespace FloerTheory.SignedRectangles

variable {R : Type*} [CommRing R]

section Square

variable {G K : Type*} [Finite G] {T : G → G → Type*} {M : ∀ x y, T x y → ℤ → Prop}
  {σ : ∀ x y, T x y → R} {x z : G} {glue : (Σ y, T x y × T y z) → K} {MK : K → ℤ → Prop} (n : ℤ)
  (hlev : ∀ y, IsLevelledPair (M x y) (M y z) fun e m => MK (glue ⟨y, e⟩) m)
  (hsum : ∀ k, MK k n → Finite {t // glue t = k} →
    ∑ᶠ t : {t // glue t = k}, σ x t.1.1 t.1.2.1 * σ t.1.1 z t.1.2.2 = 0)
include hlev hsum

/-- **Pairs weighted by their classes.**  Where the weight of the class of a pair splits into
products, the convolutions of the factors add up to zero. -/
theorem sum_convolve_eq_zero_of_classes {J : Type*} [Fintype J] (Ω : K → R)
    (f g : J → ∀ a b, T a b → R)
    (hΩ : ∀ t : Σ y, T x y × T y z, Ω (glue t) * (σ x t.1 t.2.1 * σ t.1 z t.2.2) =
      ∑ j, f j x t.1 t.2.1 * g j t.1 z t.2.2) :
    ∑ j, convolve (fun a b => levelCount (f j a b) (M a b))
      (fun a b => levelCount (g j a b) (M a b)) x z n = 0 := by
  classical
  have e := fun j => finsum_sigma_mul_eq_convolve (I := G) (F := fun y => T x y)
    (G := fun y => T y z) (P := M x) (Q := fun y => M y z) (S := fun t => MK (glue t) n) (n := n)
    (fun y => (hlev y).unique_left) (fun y => (hlev y).unique_right)
    (fun y => (hlev y).nonneg_left) (fun y => (hlev y).nonneg_right)
    (fun y => (hlev y).finite_left) (fun y => (hlev y).finite_right)
    (fun y a b k m => (hlev y).add a b k m n) (fun y => f j x y) (fun y => g j y z)
    (f := fun a b => levelCount (f j a b) (M a b)) (g := fun a b => levelCount (g j a b) (M a b))
    (x := x) (z := z) (fun _ _ => rfl) fun _ _ => rfl
  rcases isEmpty_or_nonempty J with _ | ⟨⟨j₀⟩⟩
  · exact Fintype.sum_empty _
  have := (e j₀).1
  have key := finsum_classWeight_mul_eq_zero (S := fun t => MK (glue t) n) glue
    (L := fun k => MK k n) (fun _ => Iff.rfl) Ω (fun t => σ x t.1 t.2.1 * σ t.1 z t.2.2) hsum
  rw [finsum_congr fun t : {t // MK (glue t) n} => hΩ t.1,
    finsum_sum_comm _ _ fun _ _ => Set.toFinite _] at key
  rw [← key]
  exact Finset.sum_congr rfl fun j _ => (e j).2.symm

/-- **The first derivative of the square.**  The counts weighted by an additive functional of the
classes anticommute with the counts. -/
theorem convolve_derived_add_eq_zero (A : K → R) (a : ∀ x y, T x y → R)
    (hA : ∀ t, A (glue t) = a x t.1 t.2.1 + a t.1 z t.2.2) :
    convolve (fun p q => levelCount (fun t => a p q t * σ p q t) (M p q))
        (fun p q => levelCount (σ p q) (M p q)) x z n +
      convolve (fun p q => levelCount (σ p q) (M p q))
        (fun p q => levelCount (fun t => a p q t * σ p q t) (M p q)) x z n = 0 := by
  have := sum_convolve_eq_zero_of_classes n hlev hsum A
    ![fun p q t => a p q t * σ p q t, σ] ![σ, fun p q t => a p q t * σ p q t] fun t => by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hA]
      ring
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using this

/-- **The second derivative of the square.**  Where the counts are zero, those weighted by two
additive functionals of the classes anticommute. -/
theorem convolve_derived_anticomm (hD : ∀ p q k, levelCount (σ p q) (M p q) k = 0) (A B : K → R)
    (a b : ∀ x y, T x y → R) (hA : ∀ t, A (glue t) = a x t.1 t.2.1 + a t.1 z t.2.2)
    (hB : ∀ t, B (glue t) = b x t.1 t.2.1 + b t.1 z t.2.2) :
    convolve (fun p q => levelCount (fun t => a p q t * σ p q t) (M p q))
        (fun p q => levelCount (fun t => b p q t * σ p q t) (M p q)) x z n +
      convolve (fun p q => levelCount (fun t => b p q t * σ p q t) (M p q))
        (fun p q => levelCount (fun t => a p q t * σ p q t) (M p q)) x z n = 0 := by
  have := sum_convolve_eq_zero_of_classes n hlev hsum (fun k => A k * B k)
    ![fun p q t => a p q t * σ p q t, fun p q t => b p q t * σ p q t,
      fun p q t => a p q t * b p q t * σ p q t, σ]
    ![fun p q t => b p q t * σ p q t, fun p q t => a p q t * σ p q t, σ,
      fun p q t => a p q t * b p q t * σ p q t] fun t => by
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, hA, hB]
      ring
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at this
  simpa [convolve, hD] using this

end Square

section Leibniz

variable {A B C K : Type*} [Finite A] [Finite B] [Finite C] {DA : A → A → Type*}
  {DB : B → B → Type*} {DC : C → C → Type*} {N : A → B → C → Type*}
  {MA : ∀ x x', DA x x' → ℤ → Prop} {MB : ∀ y y', DB y y' → ℤ → Prop}
  {MC : ∀ v v', DC v v' → ℤ → Prop} {MN : ∀ x y v, N x y v → ℤ → Prop}
  {σA : ∀ x x', DA x x' → R} {σB : ∀ y y', DB y y' → R} {σC : ∀ v v', DC v v' → R}
  {σN : ∀ x y v, N x y v → R} {κ : A → R} {x : A} {y : B} {v : C}
  {glue : ((Σ x', DA x x' × N x' y v) ⊕ (Σ y', DB y y' × N x y' v)) ⊕
    (Σ v', N x y v' × DC v' v) → K} {MK : K → ℤ → Prop}

/-- **The derivative of the Leibniz rule** along an additive functional of the classes. -/
theorem convolve_derived_leibniz (n : ℤ)
    (h₁ : ∀ x', IsLevelledPair (MA x x') (MN x' y v)
      fun e m => MK (glue (.inl (.inl ⟨x', e⟩))) m)
    (h₂ : ∀ y', IsLevelledPair (MB y y') (MN x y' v)
      fun e m => MK (glue (.inl (.inr ⟨y', e⟩))) m)
    (h₃ : ∀ v', IsLevelledPair (MN x y v') (MC v' v) fun e m => MK (glue (.inr ⟨v', e⟩)) m)
    (hsum : ∀ k, MK k n → Finite {t // glue t = k} →
      ∑ᶠ t : {t // glue t = k}, FarFloer.Signs.configurationSign σA σB σC σN κ x y v t.1 = 0)
    (W : K → R) (a : ∀ x x', DA x x' → R) (b : ∀ y y', DB y y' → R) (c : ∀ v v', DC v v' → R)
    (e : ∀ x y v, N x y v → R)
    (hA : ∀ t, W (glue (.inl (.inl t))) = a x t.1 t.2.1 + e t.1 y v t.2.2)
    (hB : ∀ t, W (glue (.inl (.inr t))) = b y t.1 t.2.1 + e x t.1 v t.2.2)
    (hC : ∀ t, W (glue (.inr t)) = e x y t.1 t.2.1 + c t.1 v t.2.2) :
    convolve (fun p q => levelCount (fun t => a p q t * σA p q t) (MA p q))
        (fun p q => levelCount (σN p y q) (MN p y q)) x v n +
      convolve (fun p q => levelCount (σA p q) (MA p q))
        (fun p q => levelCount (fun t => e p y q t * σN p y q t) (MN p y q)) x v n +
      κ x * (convolve (fun p q => levelCount (fun t => b p q t * σB p q t) (MB p q))
          (fun p q => levelCount (σN x p q) (MN x p q)) y v n +
        convolve (fun p q => levelCount (σB p q) (MB p q))
          (fun p q => levelCount (fun t => e x p q t * σN x p q t) (MN x p q)) y v n) =
      convolve (fun p q => levelCount (fun t => e p y q t * σN p y q t) (MN p y q))
          (fun p q => levelCount (σC p q) (MC p q)) x v n +
        convolve (fun p q => levelCount (σN p y q) (MN p y q))
          (fun p q => levelCount (fun t => c p q t * σC p q t) (MC p q)) x v n := by
  classical
  have p₁ := fun (f : ∀ p q, DA p q → R) (g : ∀ p q r, N p q r → R) => finsum_sigma_mul_eq_convolve (I := A) (F := DA x) (G := fun i => N i y v)
    (P := MA x) (Q := fun i => MN i y v) (S := fun t => MK (glue (.inl (.inl t))) n) (n := n)
    (fun i => (h₁ i).unique_left) (fun i => (h₁ i).unique_right) (fun i => (h₁ i).nonneg_left)
    (fun i => (h₁ i).nonneg_right) (fun i => (h₁ i).finite_left) (fun i => (h₁ i).finite_right)
    (fun i t u k m => (h₁ i).add t u k m n) (fun i => f x i) (fun i => g i y v)
    (f := fun p q => levelCount (f p q) (MA p q))
    (g := fun p q => levelCount (g p y q) (MN p y q)) (x := x) (z := v)
    (fun _ _ => rfl) fun _ _ => rfl
  have p₂ := fun (f : ∀ p q, DB p q → R) (g : ∀ p q r, N p q r → R) => finsum_sigma_mul_eq_convolve (I := B) (F := DB y) (G := fun i => N x i v)
    (P := MB y) (Q := fun i => MN x i v) (S := fun t => MK (glue (.inl (.inr t))) n) (n := n)
    (fun i => (h₂ i).unique_left) (fun i => (h₂ i).unique_right) (fun i => (h₂ i).nonneg_left)
    (fun i => (h₂ i).nonneg_right) (fun i => (h₂ i).finite_left) (fun i => (h₂ i).finite_right)
    (fun i t u k m => (h₂ i).add t u k m n) (fun i => f y i) (fun i => g x i v)
    (f := fun p q => levelCount (f p q) (MB p q))
    (g := fun p q => levelCount (g x p q) (MN x p q)) (x := y) (z := v)
    (fun _ _ => rfl) fun _ _ => rfl
  have p₃ := fun (f : ∀ p q r, N p q r → R) (g : ∀ p q, DC p q → R) => finsum_sigma_mul_eq_convolve (I := C) (F := fun i => N x y i)
    (G := fun i => DC i v) (P := MN x y) (Q := fun i => MC i v)
    (S := fun t => MK (glue (.inr t)) n) (n := n)
    (fun i => (h₃ i).unique_left) (fun i => (h₃ i).unique_right) (fun i => (h₃ i).nonneg_left)
    (fun i => (h₃ i).nonneg_right) (fun i => (h₃ i).finite_left) (fun i => (h₃ i).finite_right)
    (fun i t u k m => (h₃ i).add t u k m n) (fun i => f x y i) (fun i => g i v)
    (f := fun p q => levelCount (f p y q) (MN p y q))
    (g := fun p q => levelCount (g p q) (MC p q)) (x := x) (z := v)
    (fun _ _ => rfl) fun _ _ => rfl
  let L := fun t => MK (glue t) n
  let F := fun t => W (glue t) * FarFloer.Signs.configurationSign σA σB σC σN κ x y v t
  have := (p₁ σA σN).1
  have := (p₂ σB σN).1
  have := (p₃ σN σC).1
  obtain ⟨f₁₂, s₁₂⟩ := finsum_subtype_sum (fun t => L (.inl t)) fun t => F (.inl t)
  obtain ⟨f₁₂₃, s₁₂₃⟩ := finsum_subtype_sum L F
  have key := finsum_classWeight_mul_eq_zero (S := L) glue (L := fun k => MK k n)
    (fun _ => Iff.rfl) W (FarFloer.Signs.configurationSign σA σB σC σN κ x y v) hsum
  rw [s₁₂₃, s₁₂] at key
  rw [← (p₁ (fun p q t => a p q t * σA p q t) σN).2,
    ← (p₁ σA fun p q r t => e p q r t * σN p q r t).2,
    ← (p₂ (fun p q t => b p q t * σB p q t) σN).2,
    ← (p₂ σB fun p q r t => e p q r t * σN p q r t).2,
    ← (p₃ (fun p q r t => e p q r t * σN p q r t) σC).2,
    ← (p₃ σN fun p q t => c p q t * σC p q t).2,
    ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _),
    ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _),
    ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _),
    mul_finsum' _ _ (Set.toFinite _), ← sub_eq_zero, sub_eq_add_neg, ← finsum_neg_distrib]
  refine Eq.trans ?_ key
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
    refine finsum_congr fun t => ?_ <;> simp only [F, FarFloer.Signs.configurationSign, hA, hB, hC] <;> ring

end Leibniz

section Flipped

variable {G ι : Type*} [Fintype G] [DecidableEq G] {E : ι → G → G → ℤ → R}

/-- **A differential that anticommutes with flips and kills the tops is zero**, where every
generator is in a sector that flips from such a top. -/
theorem levels_eq_zero_of_sectors {D : G → G → ℤ → R}
    (h : ∀ x, ∃ hD top s, x ∈ s ∧ IsFlipped E hD top s ∧ ∀ y k, D top y k = 0)
    (hneg : ∀ x y k, k < 0 → D x y k = 0)
    (hcomm : ∀ i x z k, convolve D (E i) x z k + convolve (E i) D x z k = 0) (x y : G) (k : ℤ) :
    D x y k = 0 := by
  rcases lt_or_ge k 0 with hk | hk
  · exact hneg x y k hk
  lift k to ℕ using hk
  have hgen : FloerAnalysis.Surgery.Plus.Generates (fun i => levelMatrix k (E i))
      {z | ∀ v j, D z v j = 0} Set.univ := fun p hp hinv z _ => by
    obtain ⟨hD, top, s, hz, hflip, htop⟩ := h z
    exact hflip.generates k p (fun v hv => hp v (Set.mem_singleton_iff.1 hv ▸ htop)) hinv z hz
  have hzero : levelMatrix k D = 0 := eq_zero_of_anticommute hgen (fun i =>
    Matrix.ext fun x z => by
      simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.of_apply]
      rw [sum_truncSum_mul (root_pow_eq_zero R k) D (E i),
        sum_truncSum_mul (root_pow_eq_zero R k) (E i) D, eq_neg_iff_add_eq_zero, ← truncSum_add,
        show convolve D (E i) x z + convolve (E i) D x z = 0 from funext (hcomm i x z),
        truncSum_zero])
    fun z hz v => by
      show truncSum _ _ k (D z v) = 0
      rw [show D z v = 0 from funext (hz v), truncSum_zero]
  exact eq_of_truncSum_eq ((congrFun₂ hzero x y).trans truncSum_zero.symm) le_rfl

end Flipped

section Labels

variable {G G' G'' M : Type*} [AddCommMonoid M]

/-- A coefficient of a convolution with counts of label zero on the left. -/
theorem coeff_convolve_single_left [Finite G'] (a : G → G' → ℤ → R)
    (b : G' → G'' → ℤ → AddMonoidAlgebra R M) (x : G) (z : G'') (n : ℤ) (e : M) :
    (convolve (fun p q k => AddMonoidAlgebra.single 0 (a p q k)) b x z n).coeff e =
      convolve a (fun p q k => (b p q k).coeff e) x z n := by
  have := Fintype.ofFinite G'
  simp only [convolve, finsum_eq_sum_of_fintype, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [mul_comm, AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul e fun _ _ => by simp, mul_comm]

/-- A coefficient of a convolution with counts of label zero on the right. -/
theorem coeff_convolve_single_right [Finite G'] (a : G → G' → ℤ → AddMonoidAlgebra R M)
    (b : G' → G'' → ℤ → R) (x : G) (z : G'') (n : ℤ) (e : M) :
    (convolve a (fun p q k => AddMonoidAlgebra.single 0 (b p q k)) x z n).coeff e =
      convolve (fun p q k => (a p q k).coeff e) b x z n := by
  have := Fintype.ofFinite G'
  simp only [convolve, finsum_eq_sum_of_fintype, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul e fun _ _ => by simp

end Labels

end FloerTheory.SignedRectangles
