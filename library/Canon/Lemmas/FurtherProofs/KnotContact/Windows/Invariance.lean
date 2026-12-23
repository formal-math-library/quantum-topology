import Canon.Lemmas.FurtherProofs.KnotContact.Windows.Cone

/-!
# Stable tame isomorphism from filtered chain maps

A chain map of finite semifree algebras that keeps windows of generators, and whose linear part in
the windows is a homotopy equivalence with integral coefficients, makes the algebras stable tame
isomorphic: its cylinder contracts to both.

* `KnotContact.Windows.isStableTameIsomorphic_of_windows`: this statement.
-/

noncomputable section

namespace KnotContact.Windows

open NgDGA Matrix

variable {R : Type*} [CommRing R] {X Y Q W V : Type*}

/-- The coefficient of a generator in an element of another degree vanishes. -/
theorem linearCoeff_eq_zero_of_mem_homog [DecidableEq W] {deg : W → ℕ} {x : W} {n : ℕ}
    (hx : deg x ≠ n) {p : FreeAlgebra R W} (hp : p ∈ homog R deg n) : linearCoeff R x p = 0 := by
  induction hp using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, rfl, rfl⟩ := hy
    rcases u with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp [linearCoeff]
    · have : a ≠ x := by
        rintro rfl
        simp at hx
      simp [linearCoeff, this]
    · simp [linearCoeff, twistedDer_mul]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

/-- Renumbering the generators of a semifree algebra. -/
theorem IsSemifree.rename {deg : W → ℕ} {D : W → FreeAlgebra R W} (hD : IsSemifree deg D)
    (e : W ≃ V) {deg' : V → ℕ} (he : ∀ w, deg' (e w) = deg w) :
    IsSemifree deg' (fun v => rename R e (D (e.symm v))) ∧
      ChainEquiv deg D deg' fun v => NgDGA.rename R e (D (e.symm v)) := by
  have hv : ∀ v, deg (e.symm v) = deg' v := fun v => by rw [← he, e.apply_symm_apply]
  refine ⟨⟨fun v => ?_, fun v h => ?_, fun v => ?_⟩, .of_equiv e he fun w => ?_⟩
  · rw [← hv]
    exact rename_mem_homog he (hD.mem_homog _)
  · rw [hD.eq_zero _ (by rw [hv, h]), map_zero]
  · rw [signedDer_rename he (d := D) fun w => by rw [e.symm_apply_apply], hD.signedDer_eq_zero,
      map_zero]
  · rw [e.symm_apply_apply]

section Units

variable [Fintype Q] {deg : X → ℕ} {d : X → FreeAlgebra R X} {degQ w : Q → ℕ} {m : Matrix Q Q ℤ}
  {D : X ⊕ Q → FreeAlgebra R (X ⊕ Q)}

/-- Rescaling the generators of `Q` by units. -/
theorem exists_rescale [Finite X] (c : Q → Rˣ) (hD : IsSemifree (Sum.elim deg degQ) D)
    (hX : ∀ x, D (.inl x) = rename R Sum.inl (d x))
    (hQ : ∀ p, D (.inr p) -
      ∑ q, ((c p : R) * m p q * ((c q)⁻¹ : Rˣ)) • FreeAlgebra.ι R (Sum.inr q) ∈
        below R (relRank w) (w p + 1)) :
    ∃ D', IsSemifree (Sum.elim deg degQ) D' ∧ (∀ x, D' (.inl x) = rename R Sum.inl (d x)) ∧
      (∀ p, D' (.inr p) - ∑ q, (m p q : R) • FreeAlgebra.ι R (Sum.inr q) ∈
        below R (relRank w) (w p + 1)) ∧
      ChainEquiv (Sum.elim deg degQ) D (Sum.elim deg degQ) D' := by
  let F (c : Q → Rˣ) : FreeAlgebra R (X ⊕ Q) →ₐ[R] FreeAlgebra R (X ⊕ Q) :=
    FreeAlgebra.lift R (Sum.elim (fun x => FreeAlgebra.ι R (.inl x))
      fun q => (c q : R) • FreeAlgebra.ι R (.inr q))
  have hF : ∀ c, F c ∈ tame R (Sum.elim deg degQ) := by
    refine fun c => mem_tame_of_triangular (fun _ => 0) (fun z => ?_) fun z => ?_
    · rcases z with x | q
      · simpa [F] using ι_mem_homog (R := R) (Sum.elim deg degQ) (Sum.inl x)
      · simpa [F] using Submodule.smul_mem _ (c q : R)
          (ι_mem_homog (R := R) (Sum.elim deg degQ) (Sum.inr q))
    · rcases z with x | q
      · exact ⟨1, by simp [F]⟩
      · exact ⟨c q, by simp [F]⟩
  have hFF : ∀ c, F c * F (fun q => (c q)⁻¹) = 1 := fun c => by
    ext z
    rcases z with x | q <;> simp [F, smul_smul]
  have h1 := hD.change (hF fun q => (c q)⁻¹) (hF c) (by simpa using hFF fun q => (c q)⁻¹) (hFF c)
  refine ⟨_, h1.1, fun x => ?_, fun p => ?_, h1.2⟩
  · have : (F c).comp (rename R Sum.inl) = rename R Sum.inl := by ext x; simp [F]
    have h2 : F (fun q => (c q)⁻¹) (FreeAlgebra.ι R (.inl x)) = FreeAlgebra.ι R (.inl x) := by
      simp [F]
    rw [conjugate, h2, signedDer_ι, hX]
    exact DFunLike.congr_fun this (d x)
  · have h2 : below R (relRank w) (w p + 1) ≤ (below R (relRank w) (w p + 1)).comap (F c) := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨z, hz, rfl⟩
      rcases z with x | q
      · simpa [F] using ι_mem_below hz
      · simpa [F] using Subalgebra.smul_mem _ (ι_mem_below hz) (c q : R)
    have h3 : (((c p)⁻¹ : Rˣ) : R) • F c (D (.inr p) - ∑ q, ((c p : R) * m p q * ((c q)⁻¹ : Rˣ)) •
        FreeAlgebra.ι R (Sum.inr q)) ∈ below R (relRank w) (w p + 1) :=
      Subalgebra.smul_mem (below R (relRank w) (w p + 1)) (h2 (hQ p)) _
    refine (congrArg (· ∈ below R (relRank w) (w p + 1)) ?_).mpr h3
    simp only [conjugate, F, FreeAlgebra.lift_ι_apply, Sum.elim_inr, map_smul, signedDer_ι, map_sub,
      map_sum, smul_sub, Finset.smul_sum, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    simp only [← mul_assoc, Units.inv_mul, one_mul, Units.inv_mul_cancel_right]

end Units

section Windows

variable {deg : X → ℕ} {d : X → FreeAlgebra R X} {deg' : Y → ℕ} {d' : Y → FreeAlgebra R Y}
  {f : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y}

/-- The linear part of an element is made of generators of its degree. -/
theorem deg_eq_of_ne_zero [Fintype Y] {p : FreeAlgebra R Y} {n r : ℕ} (hp : p ∈ homog R deg' n)
    {w' : Y → ℕ} {u : Y → R} (hu : p - ∑ y, u y • FreeAlgebra.ι R y ∈ below R w' r) {y : Y}
    (hy : w' y = r) (h : u y ≠ 0) : deg' y = n := by
  classical
  by_contra hn
  have h1 := linearCoeff_eq_zero (x := y) (by simp [hy]) hu
  rw [map_sub, linearCoeff_eq_zero_of_mem_homog hn hp] at h1
  simp [linearCoeff, Pi.single_apply, h] at h1

/-- The linear part of a differential lowers degrees by one. -/
theorem IsSemifree.window [Fintype X] (hd : IsSemifree deg d) {w : X → ℕ} {A : Matrix X X R}
    (hA : ∀ x, d x - ∑ z, A x z • FreeAlgebra.ι R z ∈ below R w (w x))
    (hAw : ∀ x z, A x z ≠ 0 → w z = w x) {x z : X} (h : A x z ≠ 0) :
    w z = w x ∧ deg x = deg z + 1 := by
  refine ⟨hAw x z h, ?_⟩
  have h1 := deg_eq_of_ne_zero (hd.mem_homog x) (hA x) (hAw x z h) h
  rcases Nat.eq_zero_or_pos (deg x) with h0 | h0
  · have h2 : d x ∈ homog R deg (deg z + 1) := by
      rw [hd.eq_zero x h0]
      exact zero_mem _
    have := deg_eq_of_ne_zero h2 (hA x) (hAw x z h) h
    omega
  · omega

/-- The matrix `M` after rescaling the bases by units and applying `ε`. -/
def rescaled {I J : Type*} (ε : R →+* ℤ) (u : I → Rˣ) (v : J → Rˣ) (M : Matrix I J R) :
    Matrix I J ℤ :=
  .of fun i j => ε (((u i)⁻¹ : Rˣ) * M i j * v j)

theorem rescaled_mul {I J L : Type*} [Fintype J] (ε : R →+* ℤ) (u : I → Rˣ) (v : J → Rˣ)
    (t : L → Rˣ) (M : Matrix I J R) (N : Matrix J L R) :
    rescaled ε u v M * rescaled ε v t N = rescaled ε u t (M * N) := by
  ext i l
  simp only [rescaled, Matrix.mul_apply, of_apply, ← map_mul, ← map_sum, Finset.mul_sum,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination (((u i)⁻¹ : Rˣ) * M i j * N j l * t l) * (v j).mul_inv

theorem rescaled_add {I J : Type*} (ε : R →+* ℤ) (u : I → Rˣ) (v : J → Rˣ) (M N : Matrix I J R) :
    rescaled ε u v (M + N) = rescaled ε u v M + rescaled ε u v N := by
  ext i j
  simp [rescaled, mul_add, add_mul]

theorem rescaled_one {I : Type*} [DecidableEq I] (ε : R →+* ℤ) (u : I → Rˣ) :
    rescaled ε u u (1 : Matrix I I R) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    rw [rescaled, of_apply, one_apply_eq, mul_one, Units.inv_mul, map_one, one_apply_eq]
  · simp [rescaled, h]

theorem rescaled_eq {I J : Type*} (ε : R →+* ℤ) {u : I → Rˣ} {v : J → Rˣ} {M : Matrix I J R}
    {n : Matrix I J ℤ} (h : ∀ i j, M i j * v j = n i j * u i) : rescaled ε u v M = n := by
  ext i j
  rw [rescaled, of_apply, mul_assoc, h, mul_comm (n i j : R), Units.inv_mul_cancel_left,
    map_intCast, Int.cast_id]

/-- A homotopy equivalence over `R` of two integral complexes is one over the integers. -/
theorem exists_integral_homotopy [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (ε : R →+* ℤ) {A : Matrix X X R} {B : Matrix Y Y R} {Φ : Matrix X Y R} {c : X → Rˣ}
    {c' : Y → Rˣ} {a : Matrix X X ℤ} {b : Matrix Y Y ℤ} {φ : Matrix X Y ℤ}
    (ha : ∀ x z, A x z * c z = a x z * c x) (hb : ∀ y z, B y z * c' z = b y z * c' y)
    (hφ : ∀ x y, Φ x y * c' y = φ x y * c x) {Ψ : Matrix Y X R} {H : Matrix X X R}
    {K : Matrix Y Y R} (hΨ : B * Ψ = Ψ * A) (hH : Φ * Ψ = 1 + (A * H + H * A))
    (hK : Ψ * Φ = 1 + (B * K + K * B)) :
    ∃ (ψ : Matrix Y X ℤ) (h : Matrix X X ℤ) (k : Matrix Y Y ℤ), b * ψ = ψ * a ∧
      φ * ψ = 1 + (a * h + h * a) ∧ ψ * φ = 1 + (b * k + k * b) := by
  refine ⟨rescaled ε c' c Ψ, rescaled ε c c H, rescaled ε c' c' K, ?_, ?_, ?_⟩
  · rw [← rescaled_eq ε ha, ← rescaled_eq ε hb, rescaled_mul, rescaled_mul, hΨ]
  · rw [← rescaled_eq ε ha, ← rescaled_eq ε hφ, rescaled_mul, rescaled_mul, rescaled_mul, hH,
      rescaled_add, rescaled_add, rescaled_one]
  · rw [← rescaled_eq ε hb, ← rescaled_eq ε hφ, rescaled_mul, rescaled_mul, rescaled_mul, hK,
      rescaled_add, rescaled_add, rescaled_one]

variable (hd : IsSemifree deg d) (hd' : IsSemifree deg' d')
  (hf : ∀ x, f (FreeAlgebra.ι R x) ∈ homog R deg' (deg x))
  (hfd : ∀ x, f (d x) = signedDer deg' d' (f (FreeAlgebra.ι R x)))

include hd hd' hf hfd in
/-- **Invariance in windows.** Let `f` be a chain map of finite semifree algebras whose generators
lie in windows `w`, `w'`, such that both differentials and `f` are linear on the generators of one
window up to terms in the lower windows. If the linear parts `A`, `B`, `Φ` are integral after
rescaling the generators by units and `Φ` is a homotopy equivalence, the algebras are stable tame
isomorphic. -/
theorem isStableTameIsomorphic_of_windows [CharZero R] (ε : R →+* ℤ) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {w : X → ℕ} {w' : Y → ℕ} {A : Matrix X X R} {B : Matrix Y Y R}
    {Φ : Matrix X Y R}
    (hA : ∀ x, d x - ∑ z, A x z • FreeAlgebra.ι R z ∈ below R w (w x))
    (hB : ∀ y, d' y - ∑ z, B y z • FreeAlgebra.ι R z ∈ below R w' (w' y))
    (hΦ : ∀ x, f (FreeAlgebra.ι R x) - ∑ y, Φ x y • FreeAlgebra.ι R y ∈ below R w' (w x))
    (hAw : ∀ x z, A x z ≠ 0 → w z = w x) (hBw : ∀ y z, B y z ≠ 0 → w' z = w' y)
    (hΦw : ∀ x y, Φ x y ≠ 0 → w' y = w x) (c : X → Rˣ) (c' : Y → Rˣ)
    (hAc : ∀ x z, ∃ n : ℤ, A x z * c z = n * c x) (hBc : ∀ y z, ∃ n : ℤ, B y z * c' z = n * c' y)
    (hΦc : ∀ x y, ∃ n : ℤ, Φ x y * c' y = n * c x) {Ψ : Matrix Y X R} {H : Matrix X X R}
    {K : Matrix Y Y R} (hΨ : B * Ψ = Ψ * A) (hH : Φ * Ψ = 1 + (A * H + H * A))
    (hK : Ψ * Φ = 1 + (B * K + K * B)) : IsStableTameIsomorphic deg d deg' d' := by
  obtain ⟨a, ha⟩ : ∃ a : Matrix X X ℤ, ∀ x z, A x z * c z = a x z * c x := by
    choose a ha using hAc
    exact ⟨a, ha⟩
  obtain ⟨b, hb⟩ : ∃ b : Matrix Y Y ℤ, ∀ y z, B y z * c' z = b y z * c' y := by
    choose b hb using hBc
    exact ⟨b, hb⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Matrix X Y ℤ, ∀ x y, Φ x y * c' y = φ x y * c x := by
    choose φ hφ using hΦc
    exact ⟨φ, hφ⟩
  obtain ⟨ψ, h, k, hψ, hh, hk⟩ := exists_integral_homotopy ε ha hb hφ hΨ hH hK
  let e : Y ⊕ (X ⊕ X) ≃ X ⊕ (Y ⊕ X) :=
    { toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim (Sum.inr ∘ Sum.inr) Sum.inl)
      invFun := Sum.elim (Sum.inr ∘ Sum.inr) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl))
      left_inv := by rintro (y | x | x) <;> rfl
      right_inv := by rintro (x | y | x) <;> rfl }
  obtain ⟨h1, h2⟩ := (isSemifree_cylinder hd hd' hf hfd).rename e
    (deg' := Sum.elim deg (Sum.elim deg' fun x => deg x + 1)) (by rintro (y | x | x) <;> rfl)
  have hX : ∀ x, rename R e (cylinder deg d d' f (e.symm (.inl x))) = rename R Sum.inl (d x) :=
    fun x => rename_rename _ _ _
  let m : Matrix (Y ⊕ X) (Y ⊕ X) ℤ := fromBlocks b 0 (-φ) (-a)
  have hQ : ∀ p, rename R e (cylinder deg d d' f (e.symm (.inr p))) -
      ∑ q, ((Sum.elim c' c p : Rˣ) * (m p q : R) * ((Sum.elim c' c q)⁻¹ : Rˣ)) •
        FreeAlgebra.ι R (Sum.inr q) ∈ below R (relRank (Sum.elim w' w)) (Sum.elim w' w p + 1) := by
    have hfb : ∀ x, f (FreeAlgebra.ι R x) ∈ below R w' (w x + 1) := fun x => by
      rw [← sub_add_cancel (f (FreeAlgebra.ι R x)) (∑ y, Φ x y • FreeAlgebra.ι R y)]
      refine add_mem (below_mono (Nat.le_succ _) (hΦ x)) (Subalgebra.sum_mem _ fun y _ => ?_)
      by_cases h0 : Φ x y = 0
      · simp [h0]
      · exact Subalgebra.smul_mem _ (ι_mem_below (by rw [hΦw x y h0]; exact Nat.lt_succ_self _)) _
    have e1 : ∀ (u v : Rˣ) (M n : R), M * v = n * u → u * n * (v⁻¹ : Rˣ) = M := by
      intro u v M n h
      rw [mul_comm (u : R), ← h, Units.mul_inv_cancel_right]
    rintro (y | x)
    · have h8 := rename_mem_adjoin (f := Sum.inr ∘ Sum.inl) (s := {z | w' z < w' y})
        (t := {z : X ⊕ (Y ⊕ X) | relRank (Sum.elim w' w) z < w' y + 1})
        (fun z hz => Nat.succ_lt_succ hz) (hB y)
      refine (congrArg (· ∈ below R (relRank (Sum.elim w' w)) (w' y + 1)) ?_).mpr h8
      rw [Fintype.sum_sum_type, map_sub, map_sum]
      simp only [map_smul, rename_ι, m, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply,
        Int.cast_zero, mul_zero, zero_mul, zero_smul, Finset.sum_const_zero, add_zero, Sum.elim_inl,
        e1 _ _ _ _ (hb y _)]
      exact congrArg (· - _) (rename_rename _ _ _)
    · have h8 := rename_mem_adjoin (f := Sum.inr ∘ Sum.inl) (s := {z | w' z < w x})
        (t := {z : X ⊕ (Y ⊕ X) | relRank (Sum.elim w' w) z < w x + 1})
        (fun z hz => Nat.succ_lt_succ hz) (hΦ x)
      have h9 := cylinderHom_mem_adjoin (deg := deg) (f := f) (s := {z | w z < w x})
        (t := {z | w' z < w x})
        (T := {z | relRank (Sum.elim w' w) (e z) < w x + 1})
        (fun z hz => below_mono (Nat.succ_le_of_lt hz) (hfb z))
        (fun z hz => Nat.succ_lt_succ hz) (fun z hz => ⟨Nat.succ_lt_succ hz, Nat.succ_pos _⟩) (hA x)
      have h10 := rename_mem_adjoin (f := e)
        (t := {z : X ⊕ (Y ⊕ X) | relRank (Sum.elim w' w) z < w x + 1}) (fun z hz => hz) h9
      have h11 : FreeAlgebra.ι R (Sum.inl x : X ⊕ (Y ⊕ X)) ∈
          below R (relRank (Sum.elim w' w)) (w x + 1) := ι_mem_below (Nat.succ_pos _)
      have h12 : rename R e (cylinder deg d d' f (e.symm (.inr (.inr x)))) =
          FreeAlgebra.ι R (.inl x) - rename R (Sum.inr ∘ Sum.inl) (f (FreeAlgebra.ι R x)) -
            rename R e (cylinderHom deg f (d x)) := by
        change rename R e (FreeAlgebra.ι R (.inr (.inr x)) -
          rename R Sum.inl (f (FreeAlgebra.ι R x)) - cylinderHom deg f (d x)) = _
        rw [map_sub, map_sub, rename_ι, rename_rename]
        rfl
      have h13 : ∀ z, rename R e (cylinderHom deg f (FreeAlgebra.ι R z)) =
          FreeAlgebra.ι R (.inr (.inr z)) := fun z => by
        rw [cylinderHom, twistedDer_ι, rename_ι]
        rfl
      refine (congrArg (· ∈ below R (relRank (Sum.elim w' w)) (w x + 1)) ?_).mpr
        (sub_mem (sub_mem h11 h8) h10)
      rw [Fintype.sum_sum_type, map_sub, map_sum, map_sub, map_sum, map_sub, map_sum]
      simp only [map_smul, rename_ι, m, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.neg_apply,
        Int.cast_neg, mul_neg, neg_mul, neg_smul, Finset.sum_neg_distrib, Sum.elim_inl,
        Sum.elim_inr, e1 _ _ _ _ (hφ x _), e1 _ _ _ _ (ha x _), h12, h13, Function.comp_apply]
      abel
  obtain ⟨D, h3, h4, h5, h6⟩ := exists_rescale (Sum.elim c' c) h1 hX hQ
  have hm : ∀ p q, m p q ≠ 0 → Sum.elim w' w q = Sum.elim w' w p ∧
      Sum.elim deg' (fun x => deg x + 1) p = Sum.elim deg' (fun x => deg x + 1) q + 1 := by
    have hu : ∀ (u v : Rˣ) (M : R) (n : ℤ), M * v = n * u → n ≠ 0 → M ≠ 0 := by
      intro u v M n h hn h0
      rw [h0, zero_mul, eq_comm, Units.mul_left_eq_zero, Int.cast_eq_zero] at h
      exact hn h
    rintro (y | x) (z | z) hpq
    · exact hd'.window hB hBw (hu _ _ _ _ (hb y z) hpq)
    · exact absurd rfl hpq
    · have h0 := hu _ _ _ _ (hφ x z) (neg_ne_zero.1 hpq)
      have h8 := deg_eq_of_ne_zero (hf x) (hΦ x) (hΦw x z h0) h0
      exact ⟨hΦw x z h0, by simp [h8]⟩
    · have h8 := hd.window hA hAw (hu _ _ _ _ (ha x z) (neg_ne_zero.1 hpq))
      exact ⟨h8.1, by simp [h8.2]⟩
  have hmm := mul_self_eq_zero_of_isSemifree h3 h4 h5 hm
  have haφ : a * φ = φ * b := by
    have h8 := congrArg toBlocks₂₁ hmm
    rw [fromBlocks_multiply, toBlocks_fromBlocks₂₁] at h8
    rw [← sub_eq_zero, ← show toBlocks₂₁ (0 : Matrix (Y ⊕ X) (Y ⊕ X) ℤ) = 0 from rfl, ← h8]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    abel
  obtain ⟨s, hs⟩ := exists_contraction_cone haφ hψ hh hk
  have h7 : IsRelative deg d _ _ m D := ⟨h3, h4, h5, hm, exact_of_contraction hmm hs⟩
  exact ((h7.stableEquiv.symm.trans (h2.trans h6).symm.stableEquiv).trans
    (stableEquiv_cylinder hd hd' hf hfd)).isStableTameIsomorphic

end Windows

end KnotContact.Windows
