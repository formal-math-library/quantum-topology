import Canon.Lemmas.FurtherProofs.KnotContact.Windows.Cancel
import Mathlib.Algebra.Exact.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Contractible extensions of semifree algebras

A semifree algebra on the generators of `X` and `Q` that extends one on `X` is filtered by windows
of `Q`: on the generators of one window the differential is linear with integral coefficients, up to
terms in `X` and in the lower windows. If the complex of these coefficients is exact, the generators
of `Q` cancel in pairs and the algebra is stably equivalent to that on `X`: Euclid's algorithm makes
one coefficient a unit, and Gauss elimination removes its pair.

* `KnotContact.Windows.IsRelative deg d degQ w m D`: such an extension, with an exact matrix `m`.
* `KnotContact.Windows.IsRelative.stableEquiv`: it is stably equivalent to the subalgebra.
-/

noncomputable section

namespace KnotContact.Windows

open NgDGA Matrix

variable {R : Type*} [CommRing R] {X Q W Z : Type*}

section Conj

variable {deg : W → ℕ} {D : W → FreeAlgebra R W} {F G : FreeAlgebra R W →ₐ[R] FreeAlgebra R W}

/-- The differential after the change of variables `F`, with inverse `G`. -/
def conjugate (deg : W → ℕ) (D : W → FreeAlgebra R W) (F G : FreeAlgebra R W →ₐ[R] FreeAlgebra R W)
    (x : W) : FreeAlgebra R W :=
  G (signedDer deg D (F (FreeAlgebra.ι R x)))

/-- The conjugate differential on all elements. -/
theorem signedDer_conjugate (hF : ∀ x, F (FreeAlgebra.ι R x) ∈ homog R deg (deg x))
    (hGF : G * F = 1) (p : FreeAlgebra R W) :
    signedDer deg (conjugate deg D F G) p = G (signedDer deg D (F p)) := by
  have hGF' : ∀ p, G (F p) = p := fun p => DFunLike.congr_fun hGF p
  induction p using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => simp [conjugate]
  | mul a b ha hb =>
    rw [signedDer_mul, ha, hb, map_mul, signedDer_mul, map_add, map_mul, map_mul, parity_map hF,
      hGF', hGF']
  | add a b ha hb => simp [ha, hb]

/-- A tame change of variables carries a semifree algebra to a chain equivalent one. -/
theorem IsSemifree.change (hD : IsSemifree deg D) (hF : F ∈ tame R deg) (hG : G ∈ tame R deg)
    (hFG : F * G = 1) (hGF : G * F = 1) :
    IsSemifree deg (conjugate deg D F G) ∧ ChainEquiv deg D deg (conjugate deg D F G) := by
  have hFG' : ∀ p, F (G p) = p := fun p => DFunLike.congr_fun hFG p
  have key := signedDer_conjugate (D := D) (tame_mem_homog hF) hGF
  refine ⟨⟨fun x => ?_, fun x hx => ?_, fun x => ?_⟩, .of_tame hF fun p => ?_⟩
  · exact map_mem_homog (tame_mem_homog hG)
      (signedDer_mem_homog hD.mem_homog hD.eq_zero (tame_mem_homog hF x))
  · have := tame_mem_homog hF x
    rw [hx] at this
    rw [conjugate, signedDer_eq_zero_of_mem_homog_zero hD.eq_zero this, map_zero]
  · rw [key, conjugate, hFG', hD.signedDer_signedDer, map_zero]
  · rw [key, hFG']

end Conj

section Relative

/-- The ranks of the generators relative to `X`: those of `X` come first, then those of `Q` window
by window. -/
def relRank (w : Q → ℕ) : X ⊕ Q → ℕ :=
  Sum.elim (fun _ => 0) fun q => w q + 1

variable [Fintype Q]

/-- The differential `D` on the generators of `X` and `Q` extends that of the semifree algebra on
`X`, and on the generators `q` of one window it is linear, with the integral matrix `m`, up to terms
in the generators of `X` and of the lower windows; the complex given by `m` is exact. -/
structure IsRelative (deg : X → ℕ) (d : X → FreeAlgebra R X) (degQ w : Q → ℕ) (m : Matrix Q Q ℤ)
    (D : X ⊕ Q → FreeAlgebra R (X ⊕ Q)) : Prop where
  isSemifree : IsSemifree (Sum.elim deg degQ) D
  inl : ∀ x, D (.inl x) = rename R Sum.inl (d x)
  inr : ∀ p, D (.inr p) - ∑ q, (m p q : R) • FreeAlgebra.ι R (Sum.inr q) ∈
    below R (relRank w) (w p + 1)
  window : ∀ p q, m p q ≠ 0 → w q = w p ∧ degQ p = degQ q + 1
  exact : Function.Exact (fun v : Q → ℤ => v ᵥ* m) fun v => v ᵥ* m

/-- The linear substitution `q ↦ ∑ U q p • p`. -/
def linearHom (R X : Type*) [CommRing R] (U : Matrix Q Q ℤ) :
    FreeAlgebra R (X ⊕ Q) →ₐ[R] FreeAlgebra R (X ⊕ Q) :=
  FreeAlgebra.lift R (Sum.elim (fun x => FreeAlgebra.ι R (Sum.inl x))
    fun p => ∑ q, (U p q : R) • FreeAlgebra.ι R (Sum.inr q))

@[simp]
theorem linearHom_inl (U : Matrix Q Q ℤ) (x : X) :
    linearHom R X U (FreeAlgebra.ι R (.inl x)) = FreeAlgebra.ι R (.inl x) := by
  simp [linearHom]

@[simp]
theorem linearHom_inr (U : Matrix Q Q ℤ) (p : Q) :
    linearHom R X U (FreeAlgebra.ι R (.inr p)) =
      ∑ q, (U p q : R) • FreeAlgebra.ι R (Sum.inr q) := by
  simp [linearHom]

/-- Sums with the entries of a product of matrices. -/
theorem sum_mul_smul (U V : Matrix Q Q ℤ) (p : Q) (g : Q → FreeAlgebra R (X ⊕ Q)) :
    ∑ q, (U p q : R) • ∑ r, (V q r : R) • g r = ∑ r, ((U * V) p r : R) • g r := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Int.cast_sum, Int.cast_mul,
    Finset.sum_smul]
  exact Finset.sum_comm

/-- Inverse matrices give inverse substitutions. -/
theorem linearHom_mul_linearHom [DecidableEq Q] {U V : Matrix Q Q ℤ} (h : U * V = 1) :
    linearHom R X V * linearHom R X U = 1 := by
  ext x
  rcases x with x | p
  · simp
  · simp [sum_mul_smul, h, Matrix.one_apply]

variable {deg : X → ℕ} {d : X → FreeAlgebra R X} {degQ w : Q → ℕ} {m : Matrix Q Q ℤ}
  {D : X ⊕ Q → FreeAlgebra R (X ⊕ Q)}

/-- A linear substitution within the windows keeps the subalgebras of the lower windows. -/
theorem linearHom_mem_below {U : Matrix Q Q ℤ} (hU : ∀ p q, U p q ≠ 0 → w q = w p) {r : ℕ}
    {p : FreeAlgebra R (X ⊕ Q)} (hp : p ∈ below R (relRank w) r) :
    linearHom R X U p ∈ below R (relRank w) r := by
  suffices h : below R (relRank w) r ≤ (below R (relRank w) r).comap (linearHom R X U) from h hp
  refine Algebra.adjoin_le ?_
  rintro _ ⟨z, hz, rfl⟩
  rcases z with x | q
  · simpa using ι_mem_below hz
  · simp only [SetLike.mem_coe, Subalgebra.mem_comap, linearHom_inr]
    refine Subalgebra.sum_mem _ fun s _ => ?_
    by_cases h : U q s = 0
    · simp [h]
    · refine Subalgebra.smul_mem _ (ι_mem_below ?_) _
      simp only [Set.mem_ofPred_eq] at hz
      simpa [relRank, hU q s h] using hz

/-- A tame linear substitution within the windows conjugates the matrix. -/
theorem IsRelative.linear [DecidableEq Q] (h : IsRelative deg d degQ w m D) {U V : Matrix Q Q ℤ}
    (hUV : U * V = 1) (hVU : V * U = 1) (hU : ∀ p q, U p q ≠ 0 → w q = w p ∧ degQ q = degQ p)
    (hV : ∀ p q, V p q ≠ 0 → w q = w p ∧ degQ q = degQ p)
    (hF : linearHom R X U ∈ tame R (Sum.elim deg degQ))
    (hG : linearHom R X V ∈ tame R (Sum.elim deg degQ)) :
    IsRelative deg d degQ w (U * m * V)
        (conjugate (Sum.elim deg degQ) D (linearHom R X U) (linearHom R X V)) ∧
      ChainEquiv (Sum.elim deg degQ) D (Sum.elim deg degQ)
        (conjugate (Sum.elim deg degQ) D (linearHom R X U) (linearHom R X V)) := by
  have h1 := h.isSemifree.change hF hG (linearHom_mul_linearHom hVU) (linearHom_mul_linearHom hUV)
  refine ⟨⟨h1.1, fun x => ?_, fun p => ?_, fun p q hpq => ?_, fun v => ?_⟩, h1.2⟩
  · have : (linearHom R X V).comp (rename R Sum.inl) = rename R Sum.inl := by ext x; simp
    rw [conjugate, linearHom_inl, signedDer_ι, h.inl]
    exact DFunLike.congr_fun this (d x)
  · have e : conjugate (Sum.elim deg degQ) D (linearHom R X U) (linearHom R X V) (.inr p) -
        ∑ q, ((U * m * V) p q : R) • FreeAlgebra.ι R (Sum.inr q) =
        linearHom R X V (∑ q, (U p q : R) •
          (D (.inr q) - ∑ s, (m q s : R) • FreeAlgebra.ι R (Sum.inr s))) := by
      simp only [conjugate, linearHom_inr, map_sum, map_smul, signedDer_ι, smul_sub,
        Finset.sum_sub_distrib, map_sub, sum_mul_smul]
    rw [e]
    refine linearHom_mem_below (fun p q h => (hV p q h).1) (Subalgebra.sum_mem _ fun q _ => ?_)
    by_cases hq : U p q = 0
    · simp [hq]
    · refine Subalgebra.smul_mem _ ?_ _
      rw [← (hU p q hq).1]
      exact h.inr q
  · rw [Matrix.mul_apply] at hpq
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpq
    have hs' := left_ne_zero_of_mul hs
    rw [Matrix.mul_apply] at hs'
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs'
    have a1 := hU _ _ (left_ne_zero_of_mul ht)
    have a2 := h.window _ _ (right_ne_zero_of_mul ht)
    have a3 := hV _ _ (right_ne_zero_of_mul hs)
    omega
  · have hinj : ∀ u : Q → ℤ, u ᵥ* V = 0 ↔ u = 0 := fun u =>
      ⟨fun hu => by rw [← Matrix.vecMul_one u, ← hVU, ← Matrix.vecMul_vecMul, hu, zero_vecMul],
        fun hu => by rw [hu, zero_vecMul]⟩
    change v ᵥ* (U * m * V) = 0 ↔ ∃ u, u ᵥ* (U * m * V) = v
    rw [← Matrix.vecMul_vecMul, hinj, ← Matrix.vecMul_vecMul]
    refine (h.exact (v ᵥ* U)).trans ⟨fun ⟨u, hu⟩ => ⟨u ᵥ* V, ?_⟩, fun ⟨u, hu⟩ => ⟨u ᵥ* U, ?_⟩⟩
    · simp only at hu
      rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, Matrix.vecMul_vecMul u, hVU,
        Matrix.vecMul_one, hu, Matrix.vecMul_vecMul, hUV, Matrix.vecMul_one]
    · rw [← hu]
      simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc, hVU, Matrix.mul_one]

/-- Adding a multiple of one generator to another of the same degree is tame. -/
theorem linearHom_transvection_mem_tame [DecidableEq Q] {i j : Q} (hij : i ≠ j)
    (h : degQ j = degQ i) (n : ℤ) :
    linearHom R X (transvection i j n) ∈ tame R (Sum.elim deg degQ) := by
  have key : ∀ p, linearHom R X (transvection i j n) (FreeAlgebra.ι R (.inr p)) =
      FreeAlgebra.ι R (.inr p) + if p = i then (n : R) • FreeAlgebra.ι R (.inr j) else 0 := by
    intro p
    simp only [linearHom_inr, transvection, Matrix.add_apply, Int.cast_add, add_smul,
      Finset.sum_add_distrib, Matrix.one_apply, Matrix.single_apply]
    congr 1
    · simp
    · split_ifs with hp
      · subst hp
        simp
      · exact Finset.sum_eq_zero fun q _ => by simp [Ne.symm hp]
  refine IsElem.mem_tame ⟨.inr i, 1, (n : R) • FreeAlgebra.ι R (.inr j), ?_, ?_, ?_, ?_⟩
  · refine Submodule.smul_mem _ _ ?_
    simpa [h] using ι_mem_homog (R := R) (Sum.elim deg degQ) (Sum.inr j : X ⊕ Q)
  · refine Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _
    exact ⟨.inr j, by simpa using hij.symm, rfl⟩
  · simp [key]
  · rintro (x | p) hp
    · simp
    · rw [key, if_neg fun e => hp (congrArg _ e), add_zero]

/-- Euclid's algorithm: after a tame change of variables the matrix has a unit in the column of a
generator of smallest degree. -/
theorem IsRelative.exists_isUnit [DecidableEq Q] (h : IsRelative deg d degQ w m D) {q₀ : Q}
    (hq₀ : ∀ q, degQ q₀ ≤ degQ q) :
    ∃ m' D', IsRelative deg d degQ w m' D' ∧
      ChainEquiv (Sum.elim deg degQ) D (Sum.elim deg degQ) D' ∧ ∃ q₁, IsUnit (m' q₁ q₀) := by
  induction hN : ∑ q, (m q q₀).natAbs using Nat.strong_induction_on generalizing m D with
  | _ N ih =>
    subst hN
    obtain ⟨u, hu⟩ : ∃ u : Q → ℤ, u ᵥ* m = Pi.single q₀ 1 := by
      refine (h.exact (Pi.single q₀ 1)).1 ?_
      simp only [single_one_vecMul]
      funext q
      by_contra hq
      have := (h.window _ _ hq).2
      have := hq₀ q
      omega
    have hu₀ : ∑ q, u q * m q q₀ = 1 := by
      simpa [vecMul, dotProduct] using congrFun hu q₀
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hu₀]; exact one_ne_zero)
    obtain ⟨i, hi, hmin⟩ := (Finset.univ.filter fun q => m q q₀ ≠ 0).exists_min_image
      (fun q => (m q q₀).natAbs) ⟨i₀, by simpa using right_ne_zero_of_mul hi₀⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmin
    by_cases h1 : IsUnit (m i q₀)
    · exact ⟨m, D, h, .refl _ _, i, h1⟩
    obtain ⟨j, hj⟩ : ∃ j, ¬ m i q₀ ∣ m j q₀ := by
      by_contra! hall
      exact h1 (isUnit_of_dvd_one (hu₀ ▸ Finset.dvd_sum fun q _ => (hall q).mul_left _))
    have hj0 : m j q₀ ≠ 0 := fun e => hj (e ▸ dvd_zero _)
    have hij : j ≠ i := fun e => hj (e ▸ dvd_rfl)
    have wi := h.window _ _ hi
    have wj := h.window _ _ hj0
    let n : ℤ := -(m j q₀ / m i q₀)
    have hT : ∀ n : ℤ, ∀ p q, transvection j i n p q ≠ 0 → w q = w p ∧ degQ q = degQ p := by
      intro n p q hpq
      by_cases hp : p = q
      · exact hp ▸ ⟨rfl, rfl⟩
      · have : j = p ∧ i = q := by
          by_contra hc
          exact hpq (by simp [transvection, hp, hc])
        rw [← this.1, ← this.2]
        omega
    have e1 : ∀ n : ℤ, transvection j i n * transvection j i (-n) = 1 := fun n => by
      rw [transvection_mul_transvection_same _ _ hij, add_neg_cancel, transvection_zero]
    obtain ⟨h2, h3⟩ := h.linear (e1 n) (by simpa using e1 (-n)) (hT n) (hT (-n))
      (linearHom_transvection_mem_tame hij (by omega) n)
      (linearHom_transvection_mem_tame hij (by omega) (-n))
    have col : ∀ q, (transvection j i n * m * transvection j i (-n)) q q₀ =
        if q = j then m j q₀ % m i q₀ else m q q₀ := by
      intro q
      have hq : i ≠ q₀ := by
        rintro rfl
        omega
      rw [mul_transvection_apply_of_ne _ _ _ _ hq.symm]
      split_ifs with hqj
      · subst hqj
        rw [transvection_mul_apply_same, Int.emod_def]
        ring
      · rw [transvection_mul_apply_of_ne _ _ _ _ hqj]
    have hlt : (m j q₀ % m i q₀).natAbs < (m j q₀).natAbs := by
      refine lt_of_lt_of_le ?_ (hmin j hj0)
      have h6 := Int.emod_lt_abs (m j q₀) hi
      have h7 := Int.emod_nonneg (m j q₀) hi
      rw [Int.abs_eq_natAbs] at h6
      omega
    have hN : ∑ q, ((transvection j i n * m * transvection j i (-n)) q q₀).natAbs <
        ∑ q, (m q q₀).natAbs := by
      refine Finset.sum_lt_sum (fun q _ => ?_) ⟨j, Finset.mem_univ j, by simpa [col] using hlt⟩
      rw [col]
      split_ifs with hqj
      · exact hqj ▸ hlt.le
      · exact le_rfl
    obtain ⟨m', D', h4, h5, h6⟩ := ih _ hN h2 rfl
    exact ⟨m', D', h4, h3.trans h5, h6⟩

omit [Fintype Q] in
/-- Elements in some of the generators of the image of `f` are images. -/
theorem exists_rename_eq {f : Z → W} {s : Set Z} {t : Set W} (hst : t ⊆ f '' s)
    {p : FreeAlgebra R W} (hp : p ∈ Algebra.adjoin R (FreeAlgebra.ι R '' t)) :
    ∃ p' ∈ Algebra.adjoin R (FreeAlgebra.ι R '' s), rename R f p' = p := by
  have h : Algebra.adjoin R (FreeAlgebra.ι R '' t) ≤
      (Algebra.adjoin R (FreeAlgebra.ι R '' s)).map (rename R f) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hst hx
    exact ⟨FreeAlgebra.ι R z, Algebra.subset_adjoin ⟨z, hz, rfl⟩, rename_ι f z⟩
  exact h hp

/-- Gauss elimination keeps exactness. -/
theorem exact_cancel {S : Type*} [Fintype S] (e : S ⊕ (Unit ⊕ Unit) ≃ Q)
    (hu : IsUnit (m (e (.inr (.inl ()))) (e (.inr (.inr ())))))
    (hm : Function.Exact (fun v : Q → ℤ => v ᵥ* m) fun v => v ᵥ* m) :
    let m' : Matrix S S ℤ := .of fun s t => m (e (.inl s)) (e (.inl t)) -
      m (e (.inl s)) (e (.inr (.inr ()))) * m (e (.inr (.inl ()))) (e (.inr (.inr ()))) *
        m (e (.inr (.inl ()))) (e (.inl t))
    Function.Exact (fun v : S → ℤ => v ᵥ* m') fun v => v ᵥ* m' := by
  intro m' v
  set a := e (.inr (.inl ()))
  set b := e (.inr (.inr ()))
  have hε : m a b * m a b = 1 := by
    rcases Int.isUnit_iff.1 hu with h | h <;> rw [h] <;> rfl
  have hvec : ∀ (x : Q → ℤ) (q : Q), (x ᵥ* m) q =
      ∑ s, x (e (.inl s)) * m (e (.inl s)) q + (x a * m a q + x b * m b q) := by
    intro x q
    simp only [vecMul, dotProduct]
    rw [← e.sum_comp]
    simp [a, b]
  have hvec' : ∀ (x : S → ℤ) (t : S), (x ᵥ* m') t = ∑ s, x s * m (e (.inl s)) (e (.inl t)) -
      (∑ s, x s * m (e (.inl s)) b) * m a b * m a (e (.inl t)) := by
    intro x t
    simp only [vecMul, dotProduct, m', of_apply, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring
  -- the chain map from the smaller complex
  let J (x : S → ℤ) (q : Q) : ℤ := Sum.elim x (Sum.elim
    (fun _ => -((∑ s, x s * m (e (.inl s)) b) * m a b)) fun _ => 0) (e.symm q)
  have hJ : ∀ x s, J x (e (.inl s)) = x s := fun x s => by simp [J]
  have hJa : ∀ x, J x a = -((∑ s, x s * m (e (.inl s)) b) * m a b) := fun x => by simp [J, a]
  have hJb : ∀ x, J x b = 0 := fun x => by simp [J, b]
  have hJm : ∀ x t, (J x ᵥ* m) (e (.inl t)) = (x ᵥ* m') t := fun x t => by
    rw [hvec, hvec', hJa, hJb]
    simp only [hJ]
    ring
  have hJmb : ∀ x, (J x ᵥ* m) b = 0 := fun x => by
    rw [hvec, hJa, hJb]
    simp only [hJ]
    linear_combination (-∑ s, x s * m (e (.inl s)) b) * hε
  have hmm : ∀ x : Q → ℤ, x ᵥ* m ᵥ* m = 0 := fun x => (hm _).2 ⟨x, rfl⟩
  refine ⟨fun hv => ?_, ?_⟩
  · have h1 : ∀ q, (J v ᵥ* m) a * m a q = 0 := fun q => by
      have h2 := congrFun (hmm (J v)) q
      rw [hvec] at h2
      simpa [hJm, hJmb, show v ᵥ* m' = 0 from hv] using h2
    have h2 : J v ᵥ* m = 0 := by
      funext q
      obtain ⟨q, rfl⟩ := e.surjective q
      rcases q with s | ⟨⟩ | ⟨⟩
      · rw [hJm, show v ᵥ* m' = 0 from hv]
        rfl
      · exact (mul_eq_zero.1 (h1 b)).resolve_right hu.ne_zero
      · exact hJmb v
    obtain ⟨u, hu'⟩ := (hm (J v)).1 h2
    simp only at hu'
    let u₂ : Q → ℤ := u - (m a b * u b) • m a
    have h3 : u₂ ᵥ* m = J v := by
      classical
      have : m a ᵥ* m = 0 := by
        have h := hmm (Pi.single a 1)
        rwa [single_one_vecMul] at h
      rw [sub_vecMul, smul_vecMul, this, smul_zero, sub_zero, hu']
    have h4 : u₂ b = 0 := by
      simp only [u₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-u b) * hε
    refine ⟨fun s => u₂ (e (.inl s)), funext fun t => ?_⟩
    have h5 := congrFun h3 b
    rw [hvec, h4, hJb] at h5
    have h6 := congrFun h3 (e (.inl t))
    rw [hvec, h4, hJ] at h6
    simp only [hvec']
    linear_combination h6 - m a b * m a (e (.inl t)) * h5 + u₂ a * m a (e (.inl t)) * hε
  · rintro ⟨u, rfl⟩
    have h1 : ∀ q, ∑ s, (u ᵥ* m') s * m (e (.inl s)) q + (J u ᵥ* m) a * m a q = 0 := fun q => by
      have h2 := congrFun (hmm (J u)) q
      rw [hvec] at h2
      simpa [hJm, hJmb] using h2
    funext t
    refine (hvec' (u ᵥ* m') t).trans ?_
    change _ = (0 : ℤ)
    linear_combination h1 (e (.inl t)) - m a b * m a (e (.inl t)) * h1 b +
      (J u ᵥ* m) a * m a (e (.inl t)) * hε

/-- A unit of the matrix cancels a pair of generators. -/
theorem IsRelative.cancel [Finite X] {S : Type*} [Fintype S] (h : IsRelative deg d degQ w m D)
    (e : S ⊕ (Unit ⊕ Unit) ≃ Q) (hu : IsUnit (m (e (.inr (.inl ()))) (e (.inr (.inr ()))))) :
    ∃ m' D', IsRelative deg d (fun s => degQ (e (.inl s))) (fun s => w (e (.inl s))) m' D' ∧
      StableEquiv (Sum.elim deg degQ) D (Sum.elim deg fun s => degQ (e (.inl s))) D' := by
  classical
  set a := e (.inr (.inl ())) with ha
  set b := e (.inr (.inr ())) with hb
  have hε : m a b * m a b = 1 := by
    rcases Int.isUnit_iff.1 hu with h | h <;> rw [h] <;> rfl
  have hw := h.window a b hu.ne_zero
  let E : (X ⊕ S) ⊕ (Unit ⊕ Unit) ≃ X ⊕ Q :=
    (Equiv.sumAssoc X S (Unit ⊕ Unit)).trans (Equiv.sumCongr (Equiv.refl X) e)
  let w' : S → ℕ := fun s => w (e (.inl s))
  let u : Rˣ := ⟨m a b, m a b, by rw [← Int.cast_mul, hε, Int.cast_one],
    by rw [← Int.cast_mul, hε, Int.cast_one]⟩
  have hsum : ∀ g : Q → FreeAlgebra R (X ⊕ Q),
      ∑ q, g q = ∑ s, g (e (.inl s)) + (g a + g b) := fun g => by
    rw [← e.sum_comp]
    simp [a, b]
  -- terms in the lower windows come from the other generators
  have hlow : ∀ r ≤ w b + 1, ∀ p ∈ below R (relRank (X := X) w) r,
      ∃ p' ∈ below R (relRank (X := X) w') r, rename R (fun z => E (.inl z)) p' = p := by
    intro r hr p hp
    refine exists_rename_eq (fun z hz => ?_) hp
    simp only [Set.mem_ofPred_eq] at hz
    rcases z with x | q
    · exact ⟨.inl x, by simpa [relRank] using hz, rfl⟩
    · obtain ⟨q, rfl⟩ := e.surjective q
      simp only [relRank, Sum.elim_inr] at hz
      rcases q with s | ⟨⟩ | ⟨⟩
      · exact ⟨.inr s, by simpa [relRank] using hz, rfl⟩
      · rw [← ha] at hz
        omega
      · rw [← hb] at hz
        omega
  obtain ⟨p, hp, hp'⟩ := hlow _ (by omega) _ (h.inr a)
  have haa : m a a = 0 := by
    by_contra h0
    have := h.window _ _ h0
    omega
  let α : FreeAlgebra R (X ⊕ S) := ∑ s, (m a (e (.inl s)) : R) • FreeAlgebra.ι R (.inr s) + p
  have hDa : D (.inr a) = (u : R) • FreeAlgebra.ι R (.inr b) +
      rename R (fun z => E (.inl z)) α := by
    rw [map_add, hp', map_sum, hsum, haa]
    simp only [map_smul, rename_ι]
    simp [E, u]
    abel
  obtain ⟨π, hπ, hπa, hπb, h1, h2⟩ := h.isSemifree.cancel E hw.2 u α hDa
  have hdeg : (fun z => Sum.elim deg degQ (E (.inl z))) =
      Sum.elim deg fun s => degQ (e (.inl s)) := by
    funext z
    rcases z with x | s <;> rfl
  rw [hdeg] at h1 h2
  refine ⟨_, _, ⟨h1, fun x => ?_, fun s => ?_, fun s t hst => ?_, exact_cancel e hu h.exact⟩, h2⟩
  · have : π.comp (rename R Sum.inl) = rename R Sum.inl := by
      ext x
      simp only [Function.comp_apply, AlgHom.comp_apply, rename_ι]
      exact hπ (.inl x)
    exact (congrArg π (h.inl x)).trans (DFunLike.congr_fun this (d x))
  · have hαw : ∀ r, w b + 1 < r → α ∈ below R (relRank w') r := fun r hr => by
      refine add_mem (Subalgebra.sum_mem _ fun t _ => ?_) (below_mono (by omega) hp)
      by_cases h0 : m a (e (.inl t)) = 0
      · simp [h0]
      · refine Subalgebra.smul_mem _ (ι_mem_below ?_) _
        have := h.window _ _ h0
        simp only [relRank, w', Sum.elim_inr]
        omega
    have hπw : ∀ r, ∀ q ∈ below R (relRank (X := X) w) r, π q ∈ below R (relRank w') r := by
      intro r
      suffices h : below R (relRank w) r ≤ (below R (relRank w') r).comap π from h
      refine Algebra.adjoin_le ?_
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨z, rfl⟩ := E.surjective z
      simp only [Set.mem_ofPred_eq] at hz
      simp only [SetLike.mem_coe, Subalgebra.mem_comap]
      rcases z with (x | t) | ⟨⟩ | ⟨⟩
      · rw [hπ]
        exact ι_mem_below hz
      · rw [hπ]
        exact ι_mem_below hz
      · rw [hπa]
        exact zero_mem _
      · rw [hπb]
        exact neg_mem (Subalgebra.smul_mem _ (hαw r hz) _)
    have hs := hπw _ _ (h.inr (e (.inl s)))
    have e1 : π (D (.inr (e (.inl s)))) - ∑ t, ((m (e (.inl s)) (e (.inl t)) -
        m (e (.inl s)) b * m a b * m a (e (.inl t)) : ℤ) : R) • FreeAlgebra.ι R (Sum.inr t) =
        π (D (.inr (e (.inl s))) - ∑ q, (m (e (.inl s)) q : R) • FreeAlgebra.ι R (Sum.inr q)) -
          ((m (e (.inl s)) b : R) * (m a b : R)) • p := by
      have hπs : ∀ t, π (FreeAlgebra.ι R (.inr (e (.inl t)))) = FreeAlgebra.ι R (.inr t) := fun t =>
        hπ (.inr t)
      have hπa' : π (FreeAlgebra.ι R (.inr a)) = 0 := hπa
      have hπb' : π (FreeAlgebra.ι R (.inr b)) = -((m a b : R) • α) := hπb
      rw [map_sub, hsum, map_add, map_add, map_sum]
      simp only [map_smul, hπs, hπa', hπb', Int.cast_sub, Int.cast_mul, sub_smul,
        Finset.sum_sub_distrib, α, smul_add, smul_neg, Finset.smul_sum, smul_smul, smul_zero,
        mul_assoc]
      abel
    refine (congrArg (· ∈ below R (relRank w') (w' s + 1)) e1).mpr (sub_mem hs ?_)
    by_cases h0 : m (e (.inl s)) b = 0
    · simp [h0]
    · have := h.window _ _ h0
      exact Subalgebra.smul_mem _ (below_mono (by simp only [w']; omega) hp) _
  · simp only [Matrix.of_apply] at hst
    by_cases h0 : m (e (.inl s)) (e (.inl t)) = 0
    · rw [h0, zero_sub, neg_ne_zero] at hst
      have h3 := h.window (e (.inl s)) b (left_ne_zero_of_mul (left_ne_zero_of_mul hst))
      have h4 := h.window a (e (.inl t)) (right_ne_zero_of_mul hst)
      omega
    · exact h.window _ _ h0

/-- A relative semifree algebra with an exact matrix is stably equivalent to the subalgebra. -/
theorem IsRelative.stableEquiv [Finite X] (h : IsRelative deg d degQ w m D) :
    StableEquiv (Sum.elim deg degQ) D deg d := by
  classical
  induction hn : Fintype.card Q using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
    subst hn
    rcases isEmpty_or_nonempty Q with hQ | hQ
    · refine (ChainEquiv.of_equiv (Equiv.sumEmpty X Q) (fun z => ?_) fun z => ?_).stableEquiv
      · rcases z with x | q
        exacts [rfl, isEmptyElim q]
      · rcases z with x | q
        · rw [h.inl, rename_rename]
          exact (rename_id (d x)).symm
        · exact isEmptyElim q
    · obtain ⟨b, -, hb⟩ := Finset.univ.exists_min_image degQ Finset.univ_nonempty
      obtain ⟨m', D', h1, h2, a, ha⟩ := h.exists_isUnit fun q => hb q (Finset.mem_univ q)
      have hab : a ≠ b := by
        rintro rfl
        have := h1.window _ _ ha.ne_zero
        omega
      let S := {q : Q // q ≠ a ∧ q ≠ b}
      let e : S ⊕ (Unit ⊕ Unit) ≃ Q := Equiv.ofBijective
        (Sum.elim Subtype.val (Sum.elim (fun _ => a) fun _ => b)) ⟨by
          rintro (⟨s, hs⟩ | ⟨⟩ | ⟨⟩) (⟨t, ht⟩ | ⟨⟩ | ⟨⟩) hst <;> simp_all
          exacts [ht.1 hst.symm, ht.2 hst.symm], fun q => by
          by_cases h3 : q = a
          · exact ⟨.inr (.inl ()), h3.symm⟩
          by_cases h4 : q = b
          · exact ⟨.inr (.inr ()), h4.symm⟩
          exact ⟨.inl ⟨q, h3, h4⟩, rfl⟩⟩
      obtain ⟨m₂, D₂, h3, h4⟩ := h1.cancel e ha
      have hlt : Fintype.card S < Fintype.card Q := Fintype.card_subtype_lt (x := a) (by simp)
      exact h2.stableEquiv.trans (h4.trans (ih _ hlt h3 rfl))

end Relative

end KnotContact.Windows
