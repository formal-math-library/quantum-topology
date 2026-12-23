import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.Letters
import Canon.Lemmas.SymmetricFunction.CompleteFunctions

/-!
# Schur classes for one variable less

A Schur function in all variables but one is a combination of Schur functions in all variables, with
powers of the last variable as coefficients: the parts of the partition become smaller by one or
stay as they are. So the inverse image of a Schur class is a combination of Schur classes, if one
coordinate is split off.

## Main definitions

* `WebsterWilliamson.QuotientStack.ChernClasses.IsPullSum`: the inverse image of a class is a
  combination of inverse images of other classes, with powers of a Chern class.
* `WebsterWilliamson.QuotientStack.TwistClasses.Equal`: two classes have the same products.

## Main results

* `WebsterWilliamson.Schur.jtDet_eq_sum_subsets`: Schur functions in all variables but one.
* `WebsterWilliamson.Web.isPullSum_schurClasses`: the inverse images of products of Schur classes.
* `WebsterWilliamson.Web.equal_schurClasses`: parts that are zero can be left out.
-/

universe w

open CategoryTheory StatementNotions.EtaleCohomology JacobiTrudi Finset
open MvPolynomial (X rename)

noncomputable section

namespace WebsterWilliamson.Schur

variable {C : Type*} [CommRing C] {l n : ℕ}

/-- A Schur function without the variable `z`, as a combination of powers of `z`. -/
theorem jtDet_eq_sum_subsets {h h' : ℕ → C} {z : C}
    (hz : ∀ p : ℤ, extend h' p = extend h p - z * extend h (p - 1)) {b : Fin l → ℕ}
    (hb : Antitone b) : jtDet h' b = ∑ s : {s : Finset (Fin l) // ∀ i ∈ s, b i ≠ 0},
      (-z) ^ s.1.card * jtDet h fun i ↦ b i - if i ∈ s.1 then 1 else 0 := by
  let u (i : Fin l) (j : Fin l) : C := extend h ((b i : ℤ) - i + j)
  let v (i : Fin l) (j : Fin l) : C := extend h ((b i : ℤ) - i + j - 1)
  have h₁ (s : Finset (Fin l)) : s.piecewise (fun i ↦ (-z) • v i) u =
      s.piecewise (fun i ↦ (-z) • s.piecewise v u i) (s.piecewise v u) := by
    ext i j
    by_cases hi : i ∈ s <;> simp [hi]
  have h₂ : jtDet h' b = ∑ s : Finset (Fin l), (-z) ^ s.card * Matrix.det (s.piecewise v u) := by
    have := (Matrix.detRowAlternating (n := Fin l) (R := C)).toMultilinearMap.map_add_univ
      (fun i ↦ (-z) • v i) u
    simp only [h₁, MultilinearMap.map_piecewise_smul] at this
    refine .trans (congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)) (this.trans ?_)
    · simp [hz, u, v]
      ring
    · simp
      rfl
  rw [h₂, ← Finset.sum_subtype {s : Finset (Fin l) | ∀ i ∈ s, b i ≠ 0} (by simp) fun s ↦
    (-z) ^ s.card * jtDet h fun i ↦ b i - if i ∈ s then 1 else 0]
  refine (Finset.sum_subset (subset_univ _) fun s _ hs ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun s hs ↦ congrArg (_ * ·) (congrArg Matrix.det ?_))
  · obtain ⟨i₀, hi₀, h₀⟩ : ∃ i ∈ s, b i = 0 := by simpa using hs
    obtain ⟨i, hi, hmax⟩ := s.exists_max_image id ⟨i₀, hi₀⟩
    have hbi : b i = 0 := Nat.eq_zero_of_le_zero ((hb (hmax i₀ hi₀)).trans_eq h₀)
    refine mul_eq_zero_of_right _ ?_
    obtain hl | hl := (Nat.succ_le_of_lt i.isLt).eq_or_lt
    · refine Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ ?_
      simp only [Finset.piecewise_eq_of_mem _ _ _ hi, v, hbi]
      refine extend_of_neg h ?_
      have := j.isLt
      omega
    · let i' : Fin l := ⟨i + 1, hl⟩
      have hi' : i' ∉ s := fun h ↦ (Fin.lt_def.2 (Nat.lt_succ_self i.1)).not_ge (hmax i' h)
      have hbi' : b i' = 0 :=
        Nat.eq_zero_of_le_zero ((hb (Fin.le_def.2 (Nat.le_succ i.1))).trans_eq hbi)
      refine Matrix.det_zero_of_row_eq (i := i) (j := i') (fun h ↦ hi' (h ▸ hi)) ?_
      rw [Finset.piecewise_eq_of_mem _ _ _ hi, Finset.piecewise_eq_of_notMem _ _ _ hi']
      funext j
      simp only [u, v, hbi, hbi', i']
      congr 1
      push_cast
      ring
  · ext i j
    by_cases hi : i ∈ s
    · have : 1 ≤ b i := Nat.one_le_iff_ne_zero.2 ((Finset.mem_filter.1 hs).2 i hi)
      simp only [Finset.piecewise_eq_of_mem _ _ _ hi, Matrix.of_apply, v, if_pos hi]
      congr 1
      push_cast [this]
      ring
    · simp [hi, u]

/-- The complete symmetric functions without the last variable. -/
theorem extend_completeHom {m : ℕ} (hm : m = n + 1) (x : Fin m → C) {i : Fin m} (hi : (i : ℕ) = n)
    (p : ℤ) : extend (completeHom fun i : Fin n ↦ x (i.castLE (hm ▸ n.le_succ))) p =
      extend (completeHom x) p - x i * extend (completeHom x) (p - 1) := by
  subst hm
  obtain rfl : i = Fin.last n := Fin.ext hi
  obtain hp | rfl | hp := lt_trichotomy p 0
  · simp [extend_of_neg _ hp, extend_of_neg _ (show p - 1 < 0 by omega)]
  · simp [extend, completeHom_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = (k + 1 : ℕ) := ⟨p.toNat - 1, by omega⟩
    rw [extend_natCast, extend_natCast, completeHom_succ_eq_add]
    push_cast
    rw [add_sub_cancel_right, extend_natCast, add_sub_cancel_right]
    rfl

/-- A ring homomorphism on a Schur function. -/
theorem map_jtDet_completeHom {C' : Type*} [CommRing C'] (f : C →+* C') (x : Fin n → C)
    (b : Fin l → ℕ) : f (jtDet (completeHom x) b) = jtDet (completeHom (f ∘ x)) b := by
  rw [map_jtDet]
  exact congrArg (jtDet · b) (funext fun k ↦ map_completeHom f x k)

end WebsterWilliamson.Schur

namespace WebsterWilliamson.QuotientStack

open Charts

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {T S₁ S₂ : QuotientStack k} (χ : Character T) {d d' : ℕ}

/-- The product with a class and with a power of the negative of a Chern class. -/
def ChernClasses.signedProduct (i : ℕ) (z : TwistClasses F ℓ T d)
    {P : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])} (x : Classes P) : Classes P :=
  (((-1) ^ i : ℤ) : ℤ_[ℓ]) • (c.mul χ ^ i) (Classes.product z x)

/-- The inverse image of a class is a combination of inverse images of other classes, with powers of
the negative of a Chern class as coefficients. -/
def ChernClasses.IsPullSum {φ₁ : Map T S₁} (h₁ : φ₁.IsSmooth) {φ₂ : Map T S₂} (h₂ : φ₂.IsSmooth)
    (z : TwistClasses F ℓ S₁ d) {α : Type*} [Fintype α] (q : α → ℕ) {e : α → ℕ}
    (y : ∀ a, TwistClasses F ℓ S₂ (e a)) : Prop :=
  ∀ (P : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (x : Classes P),
    Classes.product (z.pull @h₁) x = ∑ a, c.signedProduct χ (q a) ((y a).pull @h₂) x

/-- Two classes have the same products. -/
def TwistClasses.Equal (z : TwistClasses F ℓ T d) (z' : TwistClasses F ℓ T d') : Prop :=
  ∀ (P : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (x : Classes P),
    Classes.product z x = Classes.product z' x

end WebsterWilliamson.QuotientStack

namespace WebsterWilliamson.Web

open Schur QuotientStack Charts

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι]

section Variables

variable [DecidableEq ι] {n n' l : ι → ℕ} (h : ∀ s, n s ≤ n' s) {t : ι} (ht : n' t = n t + 1)
  (hs : ∀ s ≠ t, n' s = n s) {b : ∀ s, Fin (l s) → ℕ} (hb : Antitone (b t))

/-- More variables in every set. -/
def moreVariables (a : Σ s, Fin (n s)) : Σ s, Fin (n' s) :=
  ⟨a.1, a.2.castLE (h a.1)⟩

include ht hs hb

/-- A product of Schur functions, one of them without the last variable. -/
theorem rename_schurProd {p : Fin (n' t)} (hp : (p : ℕ) = n t) :
    rename (moreVariables h) (schurProd ℓ n b univ) =
      ∑ s : {s : Finset (Fin (l t)) // ∀ i ∈ s, b t i ≠ 0}, (-X ⟨t, p⟩) ^ s.1.card *
        schurProd ℓ n' (Function.update b t fun i ↦ b t i - if i ∈ s.1 then 1 else 0) univ := by
  have h₁ (s) : rename (moreVariables h) (rename (Sigma.mk s) (jtDet (completeHom X) (b s))) =
      jtDet (completeHom fun i : Fin (n s) ↦ (X ⟨s, i.castLE (h s)⟩ :
        MvPolynomial (Σ s, Fin (n' s)) ℤ_[ℓ])) (b s) := by
    rw [MvPolynomial.rename_rename]
    refine (map_jtDet_completeHom (rename _ : _ →ₐ[ℤ_[ℓ]] _).toRingHom _ _).trans ?_
    congr 2
    ext i : 1
    simp [moreVariables]
  have h₂ (s) (c : Fin (l s) → ℕ) : rename (Sigma.mk s) (jtDet (completeHom X) c) =
      jtDet (completeHom fun i ↦ (X ⟨s, i⟩ : MvPolynomial (Σ s, Fin (n' s)) ℤ_[ℓ])) c := by
    refine (map_jtDet_completeHom (rename _ : _ →ₐ[ℤ_[ℓ]] _).toRingHom _ _).trans ?_
    congr 2
    ext i : 1
    simp
  have h₃ {m n : ℕ} (hm : m = n) (h : n ≤ m) (x : Fin m → MvPolynomial (Σ s, Fin (n' s)) ℤ_[ℓ]) :
      completeHom (fun i : Fin n ↦ x (i.castLE h)) = completeHom x := by
    subst hm
    rfl
  simp only [schurProd, map_prod, h₁, h₂]
  have h₄ := jtDet_eq_sum_subsets (extend_completeHom ht
    (fun i ↦ (X ⟨t, i⟩ : MvPolynomial (Σ s, Fin (n' s)) ℤ_[ℓ])) hp) hb
  rw [← mul_prod_erase univ _ (mem_univ t), h₄, sum_mul]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← mul_prod_erase univ _ (mem_univ t), Function.update_self, mul_assoc]
  refine congrArg _ (congrArg _ (prod_congr rfl fun r hr ↦ ?_))
  rw [Function.update_of_ne (ne_of_mem_erase hr)]
  exact congrArg (jtDet · (b r)) (h₃ (hs r (ne_of_mem_erase hr)) (h r) fun i ↦ X ⟨r, i⟩)

variable {N : ℕ} {V V₁ V₂ : Web N} {k : Type} [Field k] [Fintype k] {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ)

/-- The product with Schur classes, one of them without the last coordinate. -/
theorem product_schurClasses_eq_sum {x : ι → V.Edge} {e : ∀ t, Fin (n' t) ↪ Fin N}
    (he : ∀ t, V.IsUnion (x t) (e t))
    (he' : ∀ t, V.IsUnion (x t) ((Fin.castLEEmb (h t)).trans (e t))) {p : Fin (n' t)}
    (hp : (p : ℕ) = n t) (hp' : ∀ q, V.edge (x t) q = V.edge (x t) (e t p) → q = e t p)
    {P : Sheaf (etaleTopology (V.stack k) F) (ModuleCat.{0} ℤ_[ℓ])} (y : Classes P) :
    Classes.product (schurClasses c he' b) y = ∑ s : {s : Finset (Fin (l t)) // ∀ i ∈ s, b t i ≠ 0},
      c.signedProduct (V.strandCharacter k (x t) (e t p) hp') s.1.card
        (schurClasses c he (Function.update b t fun i ↦ b t i - if i ∈ s.1 then 1 else 0)) y := by
  obtain ⟨W, g, hg, hi, hW⟩ := exists_flags k F ℓ c (fun a : Σ t, Fin (n' t) ↦ x a.1)
    fun a ↦ e a.1 a.2
  refine hi @hg P ?_
  rw [c.pull_product_eq_eval (isHomogeneous_schurProd b _) @hg
    (pull_schurClasses_eq_value c he' b @hg fun a ↦ hW (moreVariables h a)), map_sum]
  refine (congrArg (fun T : Module.End ℤ_[ℓ] (Classes _) ↦ T (Classes.pull @hg P y))
    ((c.eval_rename (hW.character k) (moreVariables h) _).symm.trans
      (congrArg _ (rename_schurProd h ht hs hb hp)))).trans ?_
  rw [map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun s _ ↦ ?_
  have neg_pow_apply {M : Type _} [AddCommGroup M] [Module ℤ_[ℓ] M] (T : Module.End ℤ_[ℓ] M)
      (i : ℕ) (x : M) : ((-T) ^ i) x = (((-1) ^ i : ℤ) : ℤ_[ℓ]) • (T ^ i) x := by
    obtain h | h := Nat.even_or_odd i <;> simp [h.neg_pow]
  rw [ChernClasses.signedProduct, map_smul,
    c.pull_mul_pow @hg (χ := hW.character k ⟨t, p⟩) fun A _ _ g ↦ rfl,
    c.pull_product_eq_eval (isHomogeneous_schurProd _ _) @hg
      (pull_schurClasses_eq_value c he _ @hg hW),
    map_mul, map_pow, map_neg, c.eval_X, Module.End.mul_apply, neg_pow_apply]

/-- The inverse image of a product of Schur classes, if one more coordinate is split off. -/
theorem isPullSum_schurClasses {f₁ : V.Hom V₁} (hf₁ : (f₁.map k).IsSmooth) {f₂ : V.Hom V₂}
    (hf₂ : (f₂.map k).IsSmooth) {x₁ : ι → V₁.Edge} {x₂ : ι → V₂.Edge}
    (hx : ∀ s, f₁.edge (x₁ s) = f₂.edge (x₂ s)) {e₁ : ∀ t, Fin (n t) ↪ Fin N}
    {e₂ : ∀ t, Fin (n' t) ↪ Fin N} (he₁ : ∀ t, V₁.IsUnion (x₁ t) (e₁ t))
    (he₂ : ∀ t, V₂.IsUnion (x₂ t) (e₂ t)) (hee : ∀ t i, e₁ t i = e₂ t (i.castLE (h t))) {p : Fin N}
    (hp : f₂.IsSplit (x₂ t) p) (hp' : e₂ t ⟨n t, by omega⟩ = p) :
    c.IsPullSum hp.character hf₁ hf₂ (schurClasses c he₁ b)
      (fun s : {s : Finset (Fin (l t)) // ∀ i ∈ s, b t i ≠ 0} ↦ s.1.card) fun s ↦
        schurClasses c he₂ (Function.update b t fun i ↦ b t i - if i ∈ s.1 then 1 else 0) := by
  subst hp'
  obtain rfl : e₁ = fun t ↦ (Fin.castLEEmb (h t)).trans (e₂ t) :=
    funext fun t ↦ DFunLike.ext _ _ (hee t)
  have he₂' (t) : V.IsUnion (f₂.edge (x₂ t)) (e₂ t) := fun i q hq ↦ he₂ t i q (f₂.edge_eq _ _ _ hq)
  have he₁' (t) : V.IsUnion (f₁.edge (x₁ t)) ((Fin.castLEEmb (h t)).trans (e₂ t)) :=
    fun i q hq ↦ he₁ t i q (f₁.edge_eq _ _ _ hq)
  have key {x x' : ι → V.Edge} (hx : x = x') {e : ∀ t, Fin (n t) ↪ Fin N}
      (he : ∀ t, V.IsUnion (x t) (e t)) (he' : ∀ t, V.IsUnion (x' t) (e t)) :
      schurClasses c he b = schurClasses c he' b := by
    subst hx
    rfl
  intro P y
  rw [pull_schurClasses c he₁ b @hf₁ he₁', key (funext hx) he₁' fun t ↦ hx t ▸ he₁' t]
  simp only [pull_schurClasses c he₂ _ @hf₂ he₂']
  exact product_schurClasses_eq_sum h ht hs hb c he₂' _ rfl _ y

end Variables

/-- Parts that are zero can be left out. -/
theorem equal_schurClasses {N : ℕ} {V : Web N} {k : Type} [Field k] [Fintype k] {F : Type} [Field F]
    [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] [NeZero (ℓ : k)]
    [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
    (c : ChernClasses.{w} k F ℓ) {n l l' : ι → ℕ} {x : ι → V.Edge} {e : ∀ t, Fin (n t) ↪ Fin N}
    (he : ∀ t, V.IsUnion (x t) (e t)) {b : ∀ t, Fin (l t) → ℕ} {b' : ∀ t, Fin (l' t) → ℕ}
    (hl : ∀ t, l t ≤ l' t) (hb : ∀ t i, b' t (i.castLE (hl t)) = b t i)
    (hb' : ∀ t (i : Fin (l' t)), l t ≤ i → b' t i = 0) :
    (schurClasses c he b).Equal (schurClasses c he b') := by
  have h : schurProd ℓ n b' univ = schurProd ℓ n b univ := prod_congr rfl fun t _ ↦ congrArg _
    ((jtDet_eq_of_le _ (completeHom_zero _) (hl t) _ (hb' t)).trans
      (congrArg _ (funext (hb t))))
  obtain ⟨W, g, hg, hi, hW⟩ := exists_flags k F ℓ c (fun a : Σ t, Fin (n t) ↦ x a.1)
    fun a ↦ e a.1 a.2
  refine fun P y ↦ hi @hg P ?_
  rw [c.pull_product_eq_eval (isHomogeneous_schurProd b _) @hg
      (pull_schurClasses_eq_value c he b @hg hW),
    c.pull_product_eq_eval (isHomogeneous_schurProd b' _) @hg
      (pull_schurClasses_eq_value c he b' @hg hW), h]

end WebsterWilliamson.Web
