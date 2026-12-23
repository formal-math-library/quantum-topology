import Canon.Lemmas.FurtherTheory.StolzTeichner.CubeToSphere

/-!
# Conjugation by permutation matrices on stable classes

For an orthogonal spectrum `X`, a loop `p : (Iⁿ, ∂Iⁿ) → (Xₙ, *)` and a permutation matrix `C`, the
loops `p` and `C p C⁻¹` have the same class in the naive homotopy group of degree zero. After one
stabilisation the exchange of two coordinates is joined, through reflections, to the reflection of
the new coordinate, and conjugation by the latter fixes every stabilised loop.

## Main results

* `FurtherTheory.naiveClass_conjugate`: conjugation by a permutation matrix acts trivially.
-/

open CategoryTheory Limits OnePoint SymmetricSpectrum
open scoped unitInterval Matrix

noncomputable section

namespace FurtherTheory

namespace StableConjugation

/-- The conjugates of a map of the sphere by the ends of a path of orthogonal matrices, acting on
source and target, are homotopic. -/
theorem mk_eq_mk_of_path (X : OrthogonalSpectrum.{0}) {d : ℕ} (f : C(sphere (d + 1), X.X (d + 1)))
    (hf : f ∞ = X.base (d + 1)) (γ : C(I, Matrix.orthogonalGroup (Fin (d + 1)) ℝ))
    (p q : GenLoop (Fin (d + 1)) (X.X (d + 1)) (X.base (d + 1)))
    (hp : ∀ t, p t = X.act (d + 1) (γ 0) (f (OnePoint.map ((γ 0).1 *ᵥ ·) (cubeToSphere d t))))
    (hq : ∀ t, q t = X.act (d + 1) (γ 1) (f (OnePoint.map ((γ 1).1 *ᵥ ·) (cubeToSphere d t)))) :
    (⟦p⟧ : HomotopyGroup (Fin (d + 1)) (X.X (d + 1)) (X.base (d + 1))) = ⟦q⟧ := by
  refine Quotient.sound ⟨{
    toFun := fun r =>
      X.act (d + 1) (γ r.1) (f (OnePoint.map ((γ r.1).1 *ᵥ ·) (cubeToSphere d r.2)))
    continuous_toFun := ?_
    map_zero_left := fun t => (hp t).symm
    map_one_left := fun t => (hq t).symm
    prop' := fun r t ht => ?_ }⟩
  · exact (X.continuous_act (d + 1)).comp ((γ.continuous.comp continuous_fst).prodMk
      (f.continuous.comp ((continuous_map_mulVec (d + 1)).comp
        ((γ.continuous.comp continuous_fst).prodMk
          ((cubeToSphere d).continuous.comp continuous_snd)))))
  · change X.act (d + 1) (γ r) (f (OnePoint.map ((γ r).1 *ᵥ ·) (cubeToSphere d t))) = _
    rw [(cubeToSphere_eq_infty_iff d t).2 ht]
    exact ((congrArg (X.act (d + 1) (γ r)) hf).trans (X.act_base (d + 1) _)).trans (p.2 t ht).symm

/-- The path of reflections from the exchange of two coordinates to the reflection of a third. -/
theorem exists_path {m : ℕ} {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ γ : C(I, Matrix.orthogonalGroup (Fin m) ℝ),
      (γ 0).1 = (Equiv.swap i j).permMatrix ℝ ∧
      (γ 1).1 = Matrix.diagonal (Function.update 1 k (-1)) := by
  let v : ℝ → Fin m → ℝ := fun r =>
    Real.cos (Real.pi / 2 * r) • (Pi.single i 1 - Pi.single j 1) +
      (Real.sin (Real.pi / 2 * r) * √2) • Pi.single k 1
  have hv : ∀ r, v r ⬝ᵥ v r = 2 := by
    intro r
    simp only [v, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      sub_dotProduct, dotProduct_sub, single_dotProduct, Pi.single_eq_same, smul_eq_mul,
      Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hik,
      Pi.single_eq_of_ne hik.symm, Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hjk.symm]
    have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    have h := Real.sin_sq_add_cos_sq (Real.pi / 2 * r)
    linear_combination 2 * h + (Real.sin (Real.pi / 2 * r)) ^ 2 * h2
  have hD : ∀ r, (1 - Matrix.vecMulVec (v r) (v r) : Matrix (Fin m) (Fin m) ℝ) ∈
      Matrix.orthogonalGroup (Fin m) ℝ := by
    intro r
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_vecMulVec, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one,
      Matrix.vecMulVec_mul_vecMulVec, hv]
    rw [Matrix.vecMulVec_smul, two_smul]
    abel
  refine ⟨⟨fun r => ⟨1 - Matrix.vecMulVec (v r) (v r), hD r⟩, ?_⟩, ?_, ?_⟩
  · refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun r : I => v r := by
      fun_prop
    exact continuous_const.sub (hc.matrix_vecMulVec hc)
  · ext a b
    have hs : (Equiv.swap i j).permMatrix ℝ a b = if Equiv.swap i j a = b then 1 else 0 := by
      simp [PEquiv.toMatrix_apply, Equiv.Perm.permMatrix]
    simp only [v, hs, ContinuousMap.coe_mk, Set.Icc.coe_zero, mul_zero, Real.cos_zero,
      Real.sin_zero, zero_mul, zero_smul, one_smul, add_zero, Matrix.sub_apply,
      Matrix.vecMulVec_apply, Pi.sub_apply, Pi.single_apply, Matrix.one_apply,
      Equiv.swap_apply_def]
    clear hv hD hs v
    grind
  · ext a b
    simp only [v, ContinuousMap.coe_mk, Set.Icc.coe_one, mul_one, Real.cos_pi_div_two,
      Real.sin_pi_div_two, one_mul, zero_smul, zero_add, Matrix.sub_apply,
      Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Function.update_apply, Pi.one_apply]
    clear hv hD v
    have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    grind

/-- The stabilisation of a loop of an orthogonal spectrum. -/
def stabilize (X : OrthogonalSpectrum.{0}) {d e : ℕ} (p : GenLoop (Fin d) (X.X e) (X.base e)) :
    GenLoop (Fin (d + 1)) (X.X (e + 1)) (X.base (e + 1)) :=
  stabilizationLoop X.base (fun n x t => X.σ n 1 (n + 1) rfl x t)
    (fun n => (X.continuous_σ n 1 (n + 1) rfl).continuousGeneratedBy)
    (fun n t => X.σ_base n 1 (n + 1) rfl t) (fun n x => X.σ_infty n 1 (n + 1) rfl x) p

theorem stabilize_apply (X : OrthogonalSpectrum.{0}) {d e : ℕ}
    (p : GenLoop (Fin d) (X.X e) (X.base e)) (t : Fin (d + 1) → I) :
    stabilize X p t = X.σ e 1 (e + 1) rfl (p (Fin.init t)) (circleCoord.1 (t (Fin.last d))) :=
  rfl

/-- A block sum with a matrix of size one, by entries. -/
theorem eq_blockSum {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin 1) (Fin 1) ℝ}
    (h₁ : ∀ a b, M (Fin.castSucc a) (Fin.castSucc b) = A a b)
    (h₂ : ∀ a, M (Fin.castSucc a) (Fin.last n) = 0) (h₃ : ∀ b, M (Fin.last n) (Fin.castSucc b) = 0)
    (h₄ : M (Fin.last n) (Fin.last n) = B 0 0) :
    M = Matrix.reindex (finSumFinEquiv.trans (finCongr rfl)) (finSumFinEquiv.trans (finCongr rfl))
      (Matrix.fromBlocks A 0 0 B) := by
  ext a b
  have hc : ∀ a : Fin n, (finSumFinEquiv.trans (finCongr (rfl : n + 1 = n + 1))).symm
      a.castSucc = Sum.inl a := finSumFinEquiv_symm_apply_castAdd
  have hl : (finSumFinEquiv.trans (finCongr (rfl : n + 1 = n + 1))).symm
      (Fin.last n) = Sum.inr 0 := finSumFinEquiv_symm_last
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => rw [hl, h₄]; rfl
    | cast b => rw [hl, hc, h₃]; rfl
  | cast a =>
    induction b using Fin.lastCases with
    | last => rw [hl, hc, h₂]; rfl
    | cast b => rw [hc, hc, h₁]; rfl

/-- A stabilised loop commutes with the reflection of the new coordinate. -/
theorem apply_reflection (X : OrthogonalSpectrum.{0}) {n : ℕ}
    (p : GenLoop (Fin n) (X.X n) (X.base n)) (f : C(sphere (n + 1), X.X (n + 1)))
    (hf : f ∞ = X.base (n + 1)) (hp : ∀ t, stabilize X p t = f (cubeToSphere n t))
    (D : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hD : D.1 = Matrix.diagonal (Function.update 1 (Fin.last n) (-1))) (w : sphere (n + 1)) :
    f (OnePoint.map (D.1 *ᵥ ·) w) = X.act (n + 1) D (f w) := by
  have hne := fun i : Fin n => (Fin.castSucc_lt_last i).ne
  have hN : ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = -1 := rfl
  have hσ := X.σ_equivariant n 1 (n + 1) rfl 1 (-1) D (by
    refine eq_blockSum (fun a b => ?_) (fun a => ?_) (fun b => ?_) ?_
    · rw [hD]
      simp [Matrix.diagonal_apply, Matrix.one_apply, hne]
    · rw [hD, Matrix.diagonal_apply_ne _ (hne a)]
    · rw [hD, Matrix.diagonal_apply_ne _ (hne b).symm]
    · rw [hD, Matrix.diagonal_apply_eq, Function.update_self, hN, Matrix.neg_apply,
        Matrix.one_apply_eq])
  induction w using OnePoint.rec with
  | infty => exact hf.trans ((congrArg (X.act (n + 1) D) hf).trans (X.act_base _ _)).symm
  | coe v =>
    obtain ⟨t, ht⟩ := (isQuotientMap_cubeToSphere n).surjective (v : sphere (n + 1))
    obtain ⟨r, hr⟩ := circleCoord_surjective ((fun _ => -v (Fin.last n) : Fin 1 → ℝ) : sphere 1)
    have h := (cubeToSphere_eq_coe_iff n t v).1 ht
    have ht' : cubeToSphere n (Fin.snoc (α := fun _ => I) (Fin.init t) r) =
        ((D.1 *ᵥ v : Fin (n + 1) → ℝ) : sphere (n + 1)) := by
      refine (cubeToSphere_eq_coe_iff n _ _).2 (Fin.forall_fin_succ'.2 ⟨fun i => ?_, ?_⟩)
      · rw [Fin.snoc_castSucc, hD, Matrix.mulVec_diagonal, Function.update_of_ne (hne i),
          Pi.one_apply, one_mul]
        exact h i.castSucc
      · rw [Fin.snoc_last, hD, Matrix.mulVec_diagonal, Function.update_self, neg_one_mul, hr]
    change f ((D.1 *ᵥ v : Fin (n + 1) → ℝ) : sphere (n + 1)) = _
    rw [← ht', ← ht, ← hp, ← hp, stabilize_apply, stabilize_apply, Fin.init_snoc, Fin.snoc_last,
      ← hσ, X.act_one, hr, h (Fin.last n)]
    refine congrArg (X.σ n 1 (n + 1) rfl _) ?_
    rw [hN, OnePoint.map_some, Matrix.neg_mulVec, Matrix.one_mulVec]
    rfl

/-- After one stabilisation, a loop is homotopic to its conjugate by an exchange of coordinates. -/
theorem mk_stabilize_eq (X : OrthogonalSpectrum.{0}) {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (C : Matrix.orthogonalGroup (Fin n) ℝ)
    (hC : (C : Matrix (Fin n) (Fin n) ℝ) = (Equiv.swap i j).permMatrix ℝ)
    (p q : GenLoop (Fin n) (X.X n) (X.base n))
    (h : ∀ t, q t = X.act n C (p (t ∘ Equiv.swap i j))) :
    (⟦stabilize X q⟧ : HomotopyGroup (Fin (n + 1)) (X.X (n + 1)) (X.base (n + 1))) =
      ⟦stabilize X p⟧ := by
  obtain ⟨f, hf, hp⟩ := exists_eq_comp (stabilize X p)
  have hne := fun i : Fin n => (Fin.castSucc_lt_last i).ne
  obtain ⟨γ, h₀, h₁⟩ := exists_path ((Fin.castSucc_injective n).ne hij) (hne i) (hne j)
  have hlast : Equiv.swap i.castSucc j.castSucc (Fin.last n) = Fin.last n :=
    Equiv.swap_apply_of_ne_of_ne (hne i).symm (hne j).symm
  have hcast : ∀ k : Fin n, Equiv.swap i.castSucc j.castSucc k.castSucc =
      (Equiv.swap i j k).castSucc := fun k => ((Fin.castSucc_injective n).map_swap i j k).symm
  refine mk_eq_mk_of_path X f hf γ _ _ (fun t => ?_) fun t => ?_
  · have e : OnePoint.map ((γ 0).1 *ᵥ ·) (cubeToSphere n t) =
        cubeToSphere n (t ∘ Equiv.swap i.castSucc j.castSucc) := by
      rw [cubeToSphere_comp_perm, h₀]
      congr 1
      funext a
      exact Matrix.permMatrix_mulVec _
    have hi : Fin.init (t ∘ Equiv.swap i.castSucc j.castSucc) = Fin.init t ∘ Equiv.swap i j :=
      funext fun k => congrArg t (hcast k)
    rw [e, ← hp, stabilize_apply, stabilize_apply, hi, Function.comp_apply, hlast, h]
    refine Eq.trans ?_ (X.σ_equivariant n 1 (n + 1) rfl C 1 (γ 0) ?_ _ _)
    · congr 1
      have h1 : ((1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ).mulVec = id :=
        funext Matrix.one_mulVec
      rw [h1, OnePoint.map_id, id]
    · have hs : ∀ {m : ℕ} (s : Equiv.Perm (Fin m)) a b,
          s.permMatrix ℝ a b = if s a = b then 1 else 0 := fun s a b => by
        simp [PEquiv.toMatrix_apply, Equiv.Perm.permMatrix]
      refine eq_blockSum (fun a b => ?_) (fun a => ?_) (fun b => ?_) ?_
      · simp only [h₀, hC, hs, hcast, Fin.castSucc_inj]
      · rw [h₀, hs, hcast, if_neg (hne _)]
      · rw [h₀, hs, hlast, if_neg (hne _).symm]
      · rw [h₀, hs, hlast, if_pos rfl]
        rfl
  · have h1 : γ 1 * γ 1 = 1 := Subtype.ext (by
      rw [Submonoid.coe_mul, h₁, Matrix.diagonal_mul_diagonal, Submonoid.coe_one,
        ← Matrix.diagonal_one]
      congr 1
      funext a
      rw [Function.update_apply]
      split_ifs <;> simp)
    rw [apply_reflection X p f hf hp _ h₁, ← X.act_mul, h1, X.act_one, hp]

/-- A loop and its stabilisation have the same stable class. -/
theorem naiveClass_stabilize (X : OrthogonalSpectrum.{0}) (k : ℤ) {d e : ℕ} (hd : (d : ℤ) = k + e)
    (he : (-k).toNat + 2 ≤ e) (p : GenLoop (Fin d) (X.X e) (X.base e)) :
    X.naiveClass k (d := d + 1) (e := e + 1) (by omega) (by omega) ⟦stabilize X p⟧ =
      X.naiveClass k hd he ⟦p⟧ := by
  obtain ⟨j, rfl⟩ : ∃ j, e = (-k).toNat + j + 2 := ⟨e - ((-k).toNat + 2), by omega⟩
  obtain rfl : d = k.toNat + j + 2 := by omega
  have hι : ∀ {F : ℕ ⥤ AddCommGrpCat.{0}} (m j' : ℕ) (hm : m = j') (a : F.obj m)
      (b : F.obj j'), a ≍ b → colimit.ι F m a = colimit.ι F j' b := by
    rintro F m _ rfl a b h
    cases h
    rfl
  have hcls : ∀ (j' : ℕ) (y : HomotopyGroup (Fin (k.toNat + j' + 2))
      (X.X ((-k).toNat + j' + 2)) (X.base _)) hd he,
      X.naiveClass k hd he y = colimit.ι (X.naiveLevels k) j' (Additive.ofMul y) :=
    fun j' y hd he => hι _ _ (by omega) _ _ (cast_heq _ y)
  refine (hcls (j + 1) ⟦stabilize X p⟧ (by omega) (by omega)).trans (Eq.trans ?_
    ((colimit.w_apply (X.naiveLevels k) (homOfLE (Nat.le_succ j)) _).trans
      (hcls j ⟦p⟧ hd he).symm))
  refine congrArg _ ?_
  simp only [OrthogonalSpectrum.naiveLevels, naiveLevelsOf, Functor.ofSequence_map_homOfLE_succ]
  rfl

end StableConjugation

open StableConjugation in
/-- Conjugation by a permutation matrix acts trivially on the stable classes of degree zero of an
orthogonal spectrum. -/
theorem naiveClass_conjugate (X : OrthogonalSpectrum.{0}) {n : ℕ} (hn : 2 ≤ n)
    (s : Equiv.Perm (Fin n)) (C : Matrix.orthogonalGroup (Fin n) ℝ)
    (hC : (C : Matrix (Fin n) (Fin n) ℝ) = s.permMatrix ℝ)
    (p q : GenLoop (Fin n) (X.X n) (X.base n)) (h : ∀ t, q t = X.act n C (p (t ∘ s.symm))) :
    X.naiveClass 0 (zero_add (n : ℤ)).symm hn ⟦q⟧ =
      X.naiveClass 0 (zero_add (n : ℤ)).symm hn ⟦p⟧ := by
  have hO : ∀ s : Equiv.Perm (Fin n), s.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    intro s
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]
  induction s using Equiv.Perm.swap_induction_on generalizing C p q with
  | one =>
    have h1 : C = 1 := Subtype.ext (hC.trans Matrix.permMatrix_one)
    have e : q = p := GenLoop.ext _ _ fun t => by
      rw [h, h1, X.act_one]
      rfl
    rw [e]
  | swap_mul s i j hij ih =>
    let D : Matrix.orthogonalGroup (Fin n) ℝ := ⟨_, hO (Equiv.swap i j)⟩
    let E : Matrix.orthogonalGroup (Fin n) ℝ := ⟨_, hO s⟩
    let r : GenLoop (Fin n) (X.X n) (X.base n) :=
      ⟨⟨fun t => X.act n D (p (t ∘ Equiv.swap i j)), (X.continuous_act n).comp
        (continuous_const.prodMk (p.1.continuous.comp (continuous_pi fun k =>
          continuous_apply (Equiv.swap i j k))))⟩,
        fun t ⟨k, hk⟩ => (congrArg (X.act n D) (p.2 _ ⟨Equiv.swap i j k, by
          simpa using hk⟩)).trans (X.act_base n D)⟩
    have hED : C = E * D := Subtype.ext (hC.trans (Matrix.permMatrix_mul _ _))
    refine (ih E rfl r q fun t => ?_).trans ?_
    · rw [h, hED, X.act_mul]
      rfl
    · refine (naiveClass_stabilize X 0 _ hn r).symm.trans
        (Eq.trans ?_ (naiveClass_stabilize X 0 _ hn p))
      rw [mk_stabilize_eq X hij D rfl p r fun _ => rfl]

end FurtherTheory
