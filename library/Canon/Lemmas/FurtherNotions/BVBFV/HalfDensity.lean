/-
Half-densities of graded spaces: the line that they form, and the cotangent case.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Berezinian
import Canon.Lemmas.FieldTheory.BVBFV.Laplacian

/-!
# Half-densities of a graded space

A graded space has a graded basis exactly when its parts are finite dimensional.  When only
finitely many parts are non-zero, the half-densities with values in `X` are the multiples
`|Ber (e₀, ·)| ^ (1/2) x` of the half-density of a fixed basis; when infinitely many are, only zero
is a half-density.

On the shifted cotangent space `A ⊕ A^*` of a graded space `A` a change of basis of `A` acts with
the square of its Berezinian, so the half-densities there are the densities of `A`.  This is how
the torsion of a manifold, an element of a determinant line, is a half-density on the residual
fields.

## Main results

* `FurtherNotions.OddSymplectic.nonempty_gradedBasis_iff`
* `FurtherNotions.OddSymplectic.berezinian_eq_det_mul_inv`
* `FurtherNotions.OddSymplectic.isHalfDensity_iff`
* `FurtherNotions.OddSymplectic.eq_zero_of_infinite`
* `FurtherNotions.OddSymplectic.exists_dual_gradedBasis`
* `FurtherNotions.OddSymplectic.berezinian_cotangentBasis`
-/

open Module BVBFV

universe u w

noncomputable section

namespace FurtherNotions.OddSymplectic

variable {V : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {X : Type w} [AddCommGroup X] [Module ℝ X]

/-- A graded space has a graded basis exactly when its parts are finite dimensional. -/
theorem nonempty_gradedBasis_iff :
    Nonempty (GradedBasis V) ↔ ∀ g, FiniteDimensional ℝ (V g) :=
  ⟨fun ⟨e⟩ g => (e g).finiteDimensional_of_finite, fun _ => ⟨fun g => finBasis ℝ (V g)⟩⟩

/-- **The Berezinian of a space with one even and one odd part** is the determinant on the even part
over that on the odd part. -/
theorem berezinian_eq_det_mul_inv {p q : ℤ} (hp : Even p) (hq : Odd q)
    (h : ∀ g, g ≠ p → g ≠ q → Subsingleton (V g)) (e e' : GradedBasis V) :
    berezinian e e' = (e p).det (e' p) * ((e q).det (e' q))⁻¹ := by
  rw [berezinian_eq_prod e e' (s := {p, q}) fun g hg => ?_, Finset.prod_pair ?_,
    Int.negOnePow_even p hp, Int.negOnePow_odd q hq]
  · simp
  · rintro rfl
    exact Int.not_even_iff_odd.2 hq hp
  · by_contra hne
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
    exact not_nontrivial_iff_subsingleton.2 (h g hne.1 hne.2) hg

/-- **The half-densities are the multiples of the half-density of a fixed basis.** -/
theorem isHalfDensity_iff (hfin : {g | Nontrivial (V g)}.Finite) (e₀ : GradedBasis V)
    (Ψ : GradedBasis V → X) :
    IsHalfDensity Ψ ↔ ∃ x, Ψ = fun e => |berezinian e₀ e| ^ (1 / 2 : ℝ) • x := by
  refine ⟨fun h => ⟨Ψ e₀, funext fun e => h e₀ e⟩, ?_⟩
  rintro ⟨x, rfl⟩
  exact isHalfDensity_extend hfin e₀ x

/-- The graded basis `e` with the vectors of degree `g` multiplied by `c g`. -/
def rescale (e : GradedBasis V) (c : ℤ → ℝˣ) : GradedBasis V :=
  fun g => (e g).unitsSMul fun _ => c g

/-- The determinant of a rescaled basis in another one. -/
theorem det_rescale (e : GradedBasis V) (c c' : ℤ → ℝˣ) (g : ℤ) :
    (rescale e c g).det (rescale e c' g) = ((c g)⁻¹ * c' g : ℝ) ^ finrank ℝ (V g) := by
  rw [rescale, rescale, Basis.det_unitsSMul]
  simp [Basis.det_unitsSMul_self, mul_pow]

/-- Without a change of scale the basis stays. -/
theorem rescale_one (e : GradedBasis V) : rescale e 1 = e :=
  funext fun g => Basis.eq_of_apply_eq fun i => by simp [rescale, Basis.unitsSMul_apply]

/-- The Berezinian between two rescaled bases. -/
theorem berezinian_rescale (e : GradedBasis V) (c c' : ℤ → ℝˣ) :
    berezinian (rescale e c) (rescale e c') =
      ∏ᶠ g : ℤ, (((c g)⁻¹ * c' g : ℝ) ^ finrank ℝ (V g)) ^ ((g.negOnePow : ℤˣ) : ℤ) :=
  finprod_congr fun g => by rw [det_rescale]

/-- A positive number other than one has no power one with exponent a sign times a dimension. -/
theorem pow_finrank_zpow_ne_one {g : ℤ} [Nontrivial (V g)] [FiniteDimensional ℝ (V g)] {a : ℝ}
    (ha : 1 < a) : (a ^ finrank ℝ (V g)) ^ ((g.negOnePow : ℤˣ) : ℤ) ≠ 1 := by
  have h1 : 1 < a ^ finrank ℝ (V g) := one_lt_pow₀ ha finrank_pos.ne'
  rcases Int.units_eq_one_or g.negOnePow with h | h
  · simpa [h] using h1.ne'
  · simpa [h] using h1.ne'

/-- **With infinitely many non-zero parts only zero is a half-density.** -/
theorem eq_zero_of_infinite (hinf : {g | Nontrivial (V g)}.Infinite) {Ψ : GradedBasis V → X}
    (h : IsHalfDensity Ψ) : Ψ = 0 := by
  funext e
  have hfd : ∀ g, FiniteDimensional ℝ (V g) := nonempty_gradedBasis_iff.1 ⟨e⟩
  obtain ⟨g₀, hg₀⟩ := hinf.nonempty
  have : Nontrivial (V g₀) := hg₀
  set two : ℤ → ℝˣ := fun g => if g = g₀ then Units.mk0 2 two_ne_zero else 1
  set three : ℤ → ℝˣ := fun _ => Units.mk0 3 three_ne_zero
  have hone : ∀ c : ℤ → ℝˣ, (∀ g, g ≠ g₀ → c g = 1) →
      berezinian (rescale e c) (rescale e three) = 1 := fun c hc => by
    rw [berezinian_rescale]
    refine finprod_of_infinite_mulSupport fun hf => (hinf.sdiff (Set.finite_singleton g₀))
      (hf.subset fun g hg => ?_)
    have : Nontrivial (V g) := hg.1
    have := pow_finrank_zpow_ne_one (V := V) (g := g) (a := 3) (by norm_num)
    simpa [hc g hg.2, three] using this
  have h1 := h (rescale e 1) (rescale e three)
  have h2 := h (rescale e two) (rescale e three)
  have h3 := h (rescale e 1) (rescale e two)
  rw [hone 1 fun _ _ => rfl] at h1
  rw [hone two fun g hg => if_neg hg] at h2
  rw [abs_one, Real.one_rpow, one_smul] at h1 h2
  rw [berezinian_rescale, finprod_eq_single _ g₀ fun g hg => by simp [two, hg], ← h2, h1,
    rescale_one] at h3
  set t : ℝ := (((((1 : ℤ → ℝˣ) g₀)⁻¹ * two g₀ : ℝ)) ^ finrank ℝ (V g₀)) ^
    ((g₀.negOnePow : ℤˣ) : ℤ)
  have ht : t ≠ 1 := by
    have := pow_finrank_zpow_ne_one (V := V) (g := g₀) (a := 2) (by norm_num)
    simpa [t, two] using this
  have ht0 : 0 < t := by
    have : (0 : ℝ) < ((1 : ℤ → ℝˣ) g₀)⁻¹ * two g₀ := by simp [two]
    positivity
  rw [abs_of_pos ht0] at h3
  have hr : t ^ (1 / 2 : ℝ) ≠ 1 := fun hr => ht (by
    have := congrArg (fun y : ℝ => y ^ (2 : ℝ)) hr
    simpa [← Real.rpow_mul ht0.le] using this)
  have h4 : (t ^ (1 / 2 : ℝ) - 1) • Ψ e = 0 := by rw [sub_smul, one_smul, ← h3, sub_self]
  exact (smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hr)

variable {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}

/-- Conjugate parts of an odd symplectic space have equal dimensions. -/
theorem finrank_conjugate (hb : IsOddSymplectic b) {g h : ℤ} (hgh : g + h = -1) :
    finrank ℝ (V g) = finrank ℝ (V h) := by
  have := hb.1 g
  have := hb.1 h
  have key : ∀ {g h : ℤ}, g + h = -1 → finrank ℝ (V h) ≤ finrank ℝ (V g) := fun {g h} hgh => by
    have := hb.1 g
    have := hb.1 h
    have hi : Function.Injective (b g h).flip := (injective_iff_map_eq_zero _).2 fun w hw =>
      hb.eq_zero_of_pairing hgh fun v => LinearMap.congr_fun hw v
    simpa using LinearMap.finrank_le_finrank_of_injective hi
  exact le_antisymm (key (by omega)) (key hgh)

/-- **Every graded basis of an odd symplectic space has exactly one dual graded basis.** -/
theorem exists_dual_gradedBasis (hb : IsOddSymplectic b) (e : GradedBasis V) :
    ∃! e' : GradedBasis V, ∀ g h, g + h = -1 → ∀ i j,
      b g h (e g i) (e' h j) = if (i : ℕ) = j then 1 else 0 := by
  have hex : ∀ h, ∃ w : Basis (Fin (finrank ℝ (V h))) ℝ (V h), ∀ i j,
      b (-1 - h) h (e (-1 - h) i) (w j) = if (i : ℕ) = j then 1 else 0 := fun h => by
    have hr : finrank ℝ (V h) = finrank ℝ (V (-1 - h)) := finrank_conjugate hb (by omega)
    have := hb.1 h
    choose w hw using fun j : Fin (finrank ℝ (V h)) =>
      hb.exists_pairing_eq (g := -1 - h) (h := h) (by omega) ((e (-1 - h)).coord (Fin.cast hr j))
    have hw' : ∀ i j, b (-1 - h) h (e (-1 - h) i) (w j) = if (i : ℕ) = j then 1 else 0 :=
      fun i j => by
        rw [hw, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
        exact if_congr (by rw [Fin.ext_iff]; rfl) rfl rfl
    have hli : LinearIndependent ℝ w := by
      refine Fintype.linearIndependent_iff.2 fun c hc j => ?_
      have := congrArg (b (-1 - h) h (e (-1 - h) (Fin.cast hr j))) hc
      simpa [hw', Fin.val_inj] using this
    exact ⟨Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by simp)).ge, by simpa using hw'⟩
  choose w hw using hex
  refine ⟨w, fun g h hgh i j => ?_, fun w' hw' => funext fun h => Basis.eq_of_apply_eq fun j => ?_⟩
  · obtain rfl : g = -1 - h := by omega
    exact hw h i j
  · refine sub_eq_zero.1 (hb.eq_zero_of_pairing (g := -1 - h) (by omega) fun v => ?_)
    have hz : (b (-1 - h) h).flip (w' h j - w h j) = 0 := (e (-1 - h)).ext fun i => by
      simp [hw' (-1 - h) h (by omega), hw]
    exact LinearMap.congr_fun hz v

/-! ### The shifted cotangent space -/

section Cotangent

variable {A : ℤ → Type u} [∀ g, AddCommGroup (A g)] [∀ g, Module ℝ (A g)]

variable (A) in
/-- The shifted cotangent space `A ⊕ A^*`: the part of degree `g` has the linear forms on the part
of degree `-1 - g` of `A` as its second summand. -/
abbrev Cotangent (g : ℤ) : Type u := A g × Dual ℝ (A (-1 - g))

variable [∀ g, FiniteDimensional ℝ (A g)]

/-- A graded basis of `A` with its dual basis, as a graded basis of the shifted cotangent space. -/
def cotangentBasis (u : GradedBasis A) : GradedBasis (Cotangent A) := fun g =>
  ((u g).prod (u (-1 - g)).dualBasis).reindex (finSumFinEquiv.trans (finCongr (by
    rw [finrank_prod, Subspace.dual_finrank_eq])))

/-- The determinant of a dual basis in another one is the inverse of that of the bases. -/
theorem det_dualBasis {M κ : Type*} [AddCommGroup M] [Module ℝ M] [Fintype κ] [DecidableEq κ]
    (c c' : Basis κ ℝ M) : c.dualBasis.det c'.dualBasis = (c.det c')⁻¹ := by
  have h : c.dualBasis.toMatrix c'.dualBasis = (c'.toMatrix c).transpose := by
    ext i j
    simp [Basis.toMatrix_apply, Matrix.transpose_apply]
  rw [Basis.det_apply, h, Matrix.det_transpose, ← Basis.det_apply]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_mul, Basis.toMatrix_mul_toMatrix_flip,
    Matrix.det_one]

/-- The determinants between two cotangent bases. -/
theorem det_cotangentBasis (u u' : GradedBasis A) (g : ℤ) :
    (cotangentBasis u g).det (cotangentBasis u' g) =
      (u g).det (u' g) * ((u (-1 - g)).det (u' (-1 - g)))⁻¹ := by
  have hprod : ((u g).prod (u (-1 - g)).dualBasis).toMatrix
      ((u' g).prod (u' (-1 - g)).dualBasis) = Matrix.fromBlocks ((u g).toMatrix (u' g)) 0 0
        ((u (-1 - g)).dualBasis.toMatrix (u' (-1 - g)).dualBasis) := by
    ext (i | i) (j | j) <;> simp [Basis.toMatrix_apply]
  rw [cotangentBasis, cotangentBasis, Basis.det_reindex, ← det_dualBasis, Basis.det_apply,
    Basis.det_apply, Basis.det_apply, ← Matrix.det_fromBlocks_zero₂₁, ← hprod]
  congr 2
  funext i
  simp only [Function.comp_apply, Basis.reindex_apply, Equiv.symm_apply_apply]

/-- **A change of basis acts on the shifted cotangent space with the square of its Berezinian.** -/
theorem berezinian_cotangentBasis (hfin : {g | Nontrivial (A g)}.Finite) (u u' : GradedBasis A) :
    berezinian (cotangentBasis u) (cotangentBasis u') = berezinian u u' ^ 2 := by
  set f : ℤ → ℝ := fun g => (u g).det (u' g) ^ ((g.negOnePow : ℤˣ) : ℤ)
  have hf : f.mulSupport.Finite := hfin.subset fun g hg => by
    by_contra h
    have : Subsingleton (A g) := not_nontrivial_iff_subsingleton.1 h
    have : IsEmpty (Fin (finrank ℝ (A g))) := ⟨fun i => (u g).ne_zero i (Subsingleton.elim _ _)⟩
    exact hg (by simp [f])
  set c : ℤ ≃ ℤ := Equiv.subLeft (-1)
  have hc : (Function.mulSupport fun g => f (c g)).Finite :=
    hf.preimage c.injective.injOn
  have hterm : ∀ g, (cotangentBasis u g).det (cotangentBasis u' g) ^ ((g.negOnePow : ℤˣ) : ℤ) =
      f g * f (c g) := fun g => by
    have hs : (((-1 - g).negOnePow : ℤˣ) : ℤ) = -((g.negOnePow : ℤˣ) : ℤ) := by
      rw [Int.negOnePow_sub]
      simp
    show _ = f g * (u (-1 - g)).det (u' (-1 - g)) ^ (((-1 - g).negOnePow : ℤˣ) : ℤ)
    rw [det_cotangentBasis, mul_zpow, hs, zpow_neg, inv_zpow]
  rw [berezinian, finprod_congr hterm, finprod_mul_distrib hf hc, finprod_comp_equiv c, sq]
  rfl

/-- **Half-densities of the shifted cotangent space are densities**: they are multiplied by the
absolute value of the Berezinian of a change of basis of `A`. -/
theorem apply_cotangentBasis (hfin : {g | Nontrivial (A g)}.Finite)
    {Ψ : GradedBasis (Cotangent A) → X} (h : IsHalfDensity Ψ) (u u' : GradedBasis A) :
    Ψ (cotangentBasis u') = |berezinian u u'| • Ψ (cotangentBasis u) := by
  rw [h (cotangentBasis u), berezinian_cotangentBasis hfin, abs_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (abs_nonneg _)]
  norm_num

end Cotangent

end FurtherNotions.OddSymplectic
