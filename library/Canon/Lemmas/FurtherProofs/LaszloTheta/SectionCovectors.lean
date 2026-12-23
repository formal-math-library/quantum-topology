/-
General covectors for sections with a pole.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Covectors.Existence
import Canon.Lemmas.FurtherProofs.LaszloTheta.Points

/-!
# General covectors for sections

At `r * e` points in general position, `e` the dimension of the functions with a pole of order `n`,
general covectors `lam i` of `ℂ ^ r` are such that no `r` sections of a given irreducible unitary
bundle satisfy `∑ l, lam i l • u l (x i) = 0` at all points but zero.  The covectors can be taken
such that sections of one further bundle do satisfy the equations.

## Main results

* `LaszloTheta.IsGoodDegree.exists_covectors`.
-/

noncomputable section

open Module FlatConnection UpperHalfPlane QuantumRep.SUn
open scoped MatrixGroups

namespace LaszloTheta

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {N n : ℕ}

/-- The values at a point of the elements of a basis of a space of sections. -/
def valueMatrixAt {M : ℕ} {S : Submodule ℂ (ℂ → Fin M → ℂ)} {ι : Type*} (b : ι → S) (z : ℂ) :
    Matrix (Fin M) ι ℂ :=
  Matrix.of fun t s => (b s).1 z t

/-- The matrix of values at a combination. -/
theorem valueMatrixAt_mulVec {M : ℕ} {S : Submodule ℂ (ℂ → Fin M → ℂ)} {ι : Type*} [Fintype ι]
    (b : ι → S) (z : ℂ) (c : ι → ℂ) :
    (valueMatrixAt b z).mulVec c = (∑ s, c s • b s : S).1 z := by
  funext t
  simp [valueMatrixAt, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- A matrix that projects onto a subspace. -/
theorem exists_projection_matrix {d : ℕ} (K : Submodule ℂ (Fin d → ℂ)) :
    ∃ P : Matrix (Fin d) (Fin d) ℂ, (∀ c, P.mulVec c ∈ K) ∧ ∀ c ∈ K, P.mulVec c = c := by
  obtain ⟨p, hp⟩ := LinearMap.exists_extend (LinearMap.id : K →ₗ[ℂ] K)
  refine ⟨LinearMap.toMatrix' (K.subtype ∘ₗ p), fun c => ?_, fun c hc => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]
    exact (p c).2
  · rw [LinearMap.toMatrix'_mulVec]
    exact congrArg Subtype.val (LinearMap.congr_fun hp ⟨c, hc⟩)

/-- The images of a subspace of coordinates under the matrix of values. -/
theorem finrank_map_valueMatrixAt {M : ℕ} {S : Submodule ℂ (ℂ → Fin M → ℂ)} {d : ℕ}
    (b : Basis (Fin d) ℂ S) (z : ℂ) (T : Submodule ℂ (Fin d → ℂ)) :
    finrank ℂ (T.map (valueMatrixAt b z).mulVecLin) =
      valueRank ((T.map b.equivFun.symm.toLinearMap).map S.subtype) z := by
  have h : (valueMatrixAt b z).mulVecLin =
      ((LinearMap.proj z).comp S.subtype).comp b.equivFun.symm.toLinearMap :=
    LinearMap.ext fun c => by
      rw [Matrix.mulVecLin_apply, valueMatrixAt_mulVec]
      simp [Basis.equivFun_symm_apply]
  rw [valueRank, ← Submodule.map_comp, ← Submodule.map_comp, h]

/-- The values at many points of a space of sections that has few points with values of dimension
less than `k`. -/
theorem mul_le_sum_valueRank {M q k b : ℕ} {S : Submodule ℂ (ℂ → Fin M → ℂ)} {x : Fin q → ℍ}
    (hb : Nat.card {i | valueRank S (x i) < k} ≤ b) :
    k * q ≤ ∑ i, valueRank S (x i) + k * b := by
  classical
  have h1 : ∀ i, k ≤ valueRank S (x i) + if valueRank S (x i) < k then k else 0 := fun i => by
    split <;> omega
  calc k * q = ∑ _i : Fin q, k := by simp [mul_comm]
    _ ≤ ∑ i, (valueRank S (x i) + if valueRank S (x i) < k then k else 0) :=
      Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ i, valueRank S (x i) + k * Nat.card {i | valueRank S (x i) < k} := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm k,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left k hb) _

/-- The equations at the points `x i` with the covectors `lam i` for families of sections. -/
def sectionEquations (h : SurfaceGroupExtension g →* SL(2, ℝ)) {M : ℕ}
    (R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ) (n : ℕ) {q r : ℕ} (x : Fin q → ℍ)
    (lam : Fin q → Fin r → ℂ) : (Fin r → polarSections h R n) →ₗ[ℂ] Fin q → Fin M → ℂ :=
  LinearMap.pi fun i => ∑ l, lam i l •
    ((LinearMap.proj (x i : ℂ)).comp (polarSections h R n).subtype).comp (LinearMap.proj l)

theorem sectionEquations_apply {M : ℕ} (R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ) {q r : ℕ}
    (x : Fin q → ℍ) (lam : Fin q → Fin r → ℂ) (u : Fin r → polarSections h R n) (i : Fin q) :
    sectionEquations h R n x lam u i = ∑ l, lam i l • (u l).1 (x i) := by
  simp [sectionEquations]

/-- The values at points in general position of all sections. -/
theorem IsGoodDegree.mul_finrank_le_sum (hn : IsGoodDegree h N n) {q r M : ℕ}
    (hq : q = r * functionCount h n) {x : Fin q → ℍ} (hM : M ≤ N)
    {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ}
    (hR : ∀ x, R x ∈ Matrix.unitaryGroup (Fin M) ℂ) (hirr : IsIrreducibleSystem R)
    (hmax : ∀ i z, valueRank (polarSections h R n) z ≤ valueRank (polarSections h R n) (x i)) :
    r * finrank ℂ (polarSections h R n) ≤ ∑ i, valueRank (polarSections h R n) (x i) := by
  rcases eq_or_ne (polarSections h R n) ⊥ with hbot | hbot
  · rw [hbot, finrank_bot, mul_zero]
    exact Nat.zero_le _
  obtain ⟨k, -, hk, -, -, hcard⟩ := hn.exists_rank hM hR hirr _ le_rfl hbot
  obtain ⟨y, hy⟩ := exists_inDifferentOrbits h (k * n + 1)
  obtain ⟨i₀, hi₀⟩ : ∃ i, k ≤ valueRank (polarSections h R n) (y i) := by
    by_contra! hlt
    have h1 := hcard hy
    rw [show {i | finrank ℂ ((polarSections h R n).map (LinearMap.proj (y i : ℂ))) < k} =
      Set.univ from Set.eq_univ_of_forall hlt, Nat.card_univ, Nat.card_fin] at h1
    omega
  calc r * finrank ℂ (polarSections h R n) ≤ r * (k * functionCount h n) :=
        Nat.mul_le_mul_left r hk
    _ = ∑ _i : Fin q, k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hq]
      ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => hi₀.trans (hmax i _)

/-- The values at many points of the sections in a subspace. -/
theorem IsGoodDegree.mul_finrank_add_lt_sum (hn : IsGoodDegree h N n) {q r M : ℕ}
    (hq : q = r * functionCount h n) {x : Fin q → ℍ} (hx : InDifferentOrbits h x) (hM : M ≤ N)
    {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ}
    (hR : ∀ x, R x ∈ Matrix.unitaryGroup (Fin M) ℂ) (hirr : IsIrreducibleSystem R) {b : ℕ}
    (hr : N ^ 2 * n + b < r) {S : Submodule ℂ (ℂ → Fin M → ℂ)} (hS : S < polarSections h R n)
    (hS0 : S ≠ ⊥) : r * finrank ℂ S + b < ∑ i, valueRank S (x i) := by
  obtain ⟨k, hkM, -, hlt, -, hcard⟩ := hn.exists_rank hM hR hirr S hS.le hS0
  have h1 := mul_le_sum_valueRank (S := S) (hcard hx)
  have h2 : r * (finrank ℂ S + 1) ≤ k * q :=
    (Nat.mul_le_mul_left r (hlt hS.ne)).trans_eq (by rw [hq]; ring)
  have h3 : k * (k * n) ≤ N ^ 2 * n := by
    rw [← mul_assoc, ← sq]
    exact Nat.mul_le_mul_right n (Nat.pow_le_pow_left (hkM.trans hM) 2)
  rw [mul_add, mul_one] at h2
  omega

/-- **General covectors for sections.**  At points in general position there are covectors for which
the equations have no solution but zero in the sections of given irreducible unitary bundles, and
have one in the sections of a further bundle whose maps to these bundles do not respect zeros. -/
theorem IsGoodDegree.exists_covectors (hn : IsGoodDegree h N n) {q r : ℕ}
    (hq : q = r * functionCount h n)
    (hr : N ^ 2 * n + 2 * (N * functionCount h n) ^ 3 + (N * functionCount h n) ^ 2 + (N + 1) * n <
      r) {x : Fin q → ℍ} (hx : InDifferentOrbits h x) {J : Type*} [Finite J] {M : J → ℕ}
    (hM : ∀ j, M j ≤ N) {R : ∀ j, Fin g × Fin 2 → Matrix (Fin (M j)) (Fin (M j)) ℂ}
    (hR : ∀ j x, R j x ∈ Matrix.unitaryGroup (Fin (M j)) ℂ) (hirr : ∀ j, IsIrreducibleSystem (R j))
    (hmax : ∀ j i z,
      valueRank (polarSections h (R j) n) z ≤ valueRank (polarSections h (R j) n) (x i))
    {M₀ : ℕ} (hM₀ : M₀ ≤ N) {R₀ : Fin g × Fin 2 → Matrix (Fin M₀) (Fin M₀) ℂ}
    [FiniteDimensional ℂ (polarSections h R₀ n)]
    (hd₀ : finrank ℂ (polarSections h R₀ n) ≤ N * functionCount h n)
    (hrel : ∀ j, ∀ F : polarSections h R₀ n →ₗ[ℂ] polarSections h (R j) n, F ≠ 0 →
      ∀ {q' : ℕ} {y : Fin q' → ℍ}, InDifferentOrbits h y → (M₀ + 1) * n < q' →
        ∃ i f, f.1 (y i) = 0 ∧ (F f).1 (y i) ≠ 0) :
    ∃ lam : Fin q → Fin r → ℂ, (∃ v : Fin r → polarSections h R₀ n,
      (polarSections h R₀ n ≠ ⊥ → v ≠ 0) ∧ sectionEquations h R₀ n x lam v = 0) ∧
        ∀ j, (sectionEquations h (R j) n x lam).ker = ⊥ := by
  classical
  have hfin := fun j => hn.finiteDimensional (hM j) (hR j)
  set e := functionCount h n
  set d₀ := finrank ℂ (polarSections h R₀ n)
  let b₀ : Basis (Fin d₀) ℂ (polarSections h R₀ n) := finBasis ℂ _
  let b : ∀ j, Basis (Fin (finrank ℂ (polarSections h (R j) n))) ℂ (polarSections h (R j) n) :=
    fun j => finBasis ℂ _
  have hd : ∀ j, finrank ℂ (polarSections h (R j) n) ≤ N * e := fun j => by
    rcases eq_or_ne (polarSections h (R j) n) ⊥ with hbot | hbot
    · rw [hbot, finrank_bot]
      exact Nat.zero_le _
    · obtain ⟨k, hkM, hk, -⟩ := hn.exists_rank (hM j) (hR j) (hirr j) _ le_rfl hbot
      exact hk.trans (Nat.mul_le_mul_right e (hkM.trans (hM j)))
  have hd₀r : d₀ + (r - d₀) = r := by
    have := Nat.le_self_pow two_ne_zero (N * e)
    omega
  choose P hP hP' using fun i =>
    exists_projection_matrix (valueMatrixAt b₀ (x i : ℂ)).mulVecLin.ker
  have hbasis : ∀ j (S : Submodule ℂ (Fin (finrank ℂ (polarSections h (R j) n)) → ℂ)),
      finrank ℂ ((S.map (b j).equivFun.symm.toLinearMap).map (polarSections h (R j) n).subtype) =
        finrank ℂ S := fun j S => by
    rw [Submodule.finrank_map_subtype_eq, LinearEquiv.finrank_map_eq]
  obtain ⟨y, z, hyz⟩ := LaszloTheta.exists_covectors (c := Fin (r - d₀)) P
    (fun j i => valueMatrixAt (b j) (x i : ℂ))
    (fun j => by
      simp only [Fintype.card_fin, hd₀r]
      refine (hn.mul_finrank_le_sum hq (hM j) (hR j) (hirr j) (hmax j)).trans_eq
        (Finset.sum_congr rfl fun i _ => ?_)
      rw [LinearMap.range_eq_map, finrank_map_valueMatrixAt, Submodule.map_top, LinearEquiv.range,
        Submodule.map_top, Submodule.range_subtype])
    (fun j S hS hS' => by
      simp only [Fintype.card_fin, hd₀r, finrank_map_valueMatrixAt]
      have hle : finrank ℂ S ≤ N * e := (Submodule.finrank_le S).trans
        ((Module.finrank_fin_fun ℂ).trans_le (hd j))
      have hb : finrank ℂ S * ((finrank ℂ S + d₀) *
          (finrank ℂ (polarSections h (R j) n) - finrank ℂ S)) ≤ 2 * (N * e) ^ 3 :=
        (Nat.mul_le_mul hle (Nat.mul_le_mul (Nat.add_le_add hle hd₀)
          ((Nat.sub_le _ _).trans (hd j)))).trans_eq (by ring)
      rw [← hbasis j S] at hb ⊢
      refine hn.mul_finrank_add_lt_sum hq hx (hM j) (hR j) (hirr j) (by omega)
        (lt_of_le_of_ne (Submodule.map_subtype_le _ _) fun heq => hS' ?_) fun heq => hS ?_
      · refine Submodule.eq_top_of_finrank_eq ?_
        rw [← hbasis, heq, Module.finrank_fin_fun]
      · refine Submodule.finrank_eq_zero.1 ?_
        rw [← hbasis, heq, finrank_bot])
    fun j f hf => by
      let F : polarSections h R₀ n →ₗ[ℂ] polarSections h (R j) n :=
        b₀.constr ℂ fun t => (b j).equivFun.symm (f t)
      have hF : ∀ t, F (b₀ t) = (b j).equivFun.symm (f t) := fun t => b₀.constr_basis _ _ _
      have hF0 : F ≠ 0 := fun h0 => hf <| funext fun t => by
        have h1 := hF t
        rw [h0, LinearMap.zero_apply] at h1
        exact (LinearEquiv.map_eq_zero_iff _).1 h1.symm
      have hval : ∀ i t, (valueMatrixAt (b j) (x i : ℂ)).mulVec (f t) = (F (b₀ t)).1 (x i) :=
        fun i t => by rw [hF, valueMatrixAt_mulVec, Basis.equivFun_symm_apply]
      simp only [Fintype.card_fin, hval]
      set A : Finset (Fin q) := {i | ∃ s, ∑ t, P i t s • (F (b₀ t)).1 (x i) ≠ 0}
      have hA : Aᶜ.card ≤ (M₀ + 1) * n := by
        by_contra! hlt
        obtain ⟨i, u, hu, hFu⟩ := hrel j F hF0 (hx.comp (Aᶜ.orderEmbOfFin rfl).injective) hlt
        set i' := Aᶜ.orderEmbOfFin rfl i
        have hi' : ∀ s, ∑ t, P i' t s • (F (b₀ t)).1 (x i') = 0 := fun s => not_not.1 fun hs =>
          Finset.mem_compl.1 (Aᶜ.orderEmbOfFin_mem rfl i)
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, s, hs⟩)
        have hker : (P i').mulVec (b₀.equivFun u) = b₀.equivFun u := hP' i' _ <| by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, valueMatrixAt_mulVec, b₀.sum_equivFun]
          exact hu
        refine hFu ?_
        have h1 : (F u).1 (x i') = ∑ t, (P i').mulVec (b₀.equivFun u) t • (F (b₀ t)).1 (x i') := by
          conv_lhs => rw [← b₀.sum_equivFun u, map_sum]
          simp only [map_smul, hker, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
            Submodule.coe_smul, Pi.smul_apply]
        refine h1.trans ?_
        simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun s _ => ?_
        simp only [mul_comm _ (b₀.equivFun u s), mul_smul, ← Finset.smul_sum, hi', smul_zero]
      have he : 0 < finrank ℂ (polarSections h (R j) n) := by
        by_contra! h0
        refine hf (funext fun t => funext fun s => absurd s.2 ?_)
        omega
      have hqr : r ≤ q := hq ▸ Nat.le_mul_of_pos_right r
        (Nat.pos_of_mul_pos_left (he.trans_le (hd j)))
      have hdd : d₀ * finrank ℂ (polarSections h (R j) n) ≤ (N * e) ^ 2 :=
        (Nat.mul_le_mul hd₀ (hd j)).trans_eq (sq _).symm
      have hMn : (M₀ + 1) * n ≤ (N + 1) * n := Nat.mul_le_mul_right n (Nat.add_le_add_right hM₀ 1)
      have hcard := Finset.card_add_card_compl A
      rw [Fintype.card_fin] at hcard
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      change _ < A.card
      omega
  let eq : Fin r ≃ Fin d₀ ⊕ Fin (r - d₀) := (finCongr hd₀r.symm).trans finSumFinEquiv.symm
  refine ⟨fun i l => Sum.elim ((P i).mulVec (y i)) (z i) (eq l),
    ⟨fun l => Sum.elim b₀ 0 (eq l), fun hbot hv => ?_, funext fun i => ?_⟩, fun j =>
      LinearMap.ker_eq_bot'.2 fun u hu => ?_⟩
  · have hd₀0 : 0 < d₀ := Nat.pos_of_ne_zero fun h0 => hbot (Submodule.finrank_eq_zero.1 h0)
    refine b₀.ne_zero ⟨0, hd₀0⟩ ?_
    simpa using congrFun hv (eq.symm (Sum.inl ⟨0, hd₀0⟩))
  · rw [sectionEquations_apply, eq.sum_comp fun s => Sum.elim ((P i).mulVec (y i)) (z i) s •
      (Sum.elim b₀ 0 s : polarSections h R₀ n).1 (x i), Fintype.sum_sum_type]
    have h1 := valueMatrixAt_mulVec b₀ (x i : ℂ) ((P i).mulVec (y i))
    have h2 := hP i (y i)
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, h1] at h2
    simpa using h2
  · have h1 := LinearMap.ker_eq_bot'.1 (hyz j) (fun s => (b j).equivFun (u (eq.symm s))) <|
      funext fun i => by
        have h2 : ∀ s, constantMap ℂ (valueMatrixAt (b j) (x i : ℂ))
            ((b j).equivFun (u (eq.symm s))) = (u (eq.symm s)).1 (x i) := fun s =>
          (valueMatrixAt_mulVec (b j) _ _).trans (by rw [(b j).sum_equivFun])
        rw [equations_apply]
        simp only [h2]
        rw [← eq.sum_comp]
        simpa only [sectionEquations_apply, Equiv.symm_apply_apply] using congrFun hu i
    funext l
    have h2 := congrFun h1 (eq l)
    simpa using h2

end LaszloTheta
