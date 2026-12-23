/-
Isomorphisms of Bott–Samelson bimodules: rotation, distant letters, equal neighbours.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylThick

/-!
# Rotation of a word, distant letters and equal neighbours

* `GlFoam.Vinyl.toOp_mem_pairingKernel_iff`: exchanging the sides keeps the trace quotient.
* `GlFoam.Vinyl.thickExchangeEquiv`, `GlFoam.Vinyl.thickRegularOpEquiv`: a letter on the right.
* `GlFoam.Vinyl.thickCommEquiv`: distant letters commute.
* `GlFoam.Vinyl.traceQuotientEquivProd`: the functor is additive.
* `GlFoam.Vinyl.splitMap`, `GlFoam.Vinyl.mergeMap`: two equal neighbouring letters.
-/

open MvPolynomial

namespace GlFoam

namespace Vinyl

variable {k : ℕ} (N : ℕ)

/-- An isomorphism of bimodules gives one of their trace quotients. -/
noncomputable def traceEquiv {M M' : Bimodule k} (e : M ≃ₗ[Sides k] M') :
    traceQuotient N M ≃ₗ[Sides k] traceQuotient N M' :=
  LinearEquiv.ofLinearMap (traceMap N e.toLinearMap) (traceMap N e.symm.toLinearMap)
    (LinearMap.ext fun x => by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      simp)
    (LinearMap.ext fun x => by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      simp)

/-- An isomorphism of bimodules gives one of their opposites. -/
noncomputable def Bimodule.opCongr {M M' : Bimodule k} (e : M ≃ₗ[Sides k] M') :
    M.op ≃ₗ[Sides k] M'.op where
  __ := M.toOp.symm.trans (e.toAddEquiv.trans M'.toOp)
  map_smul' s m := by
    obtain ⟨m, rfl⟩ := M.toOp.surjective m
    simp

/-- An isomorphism of bimodules gives one of their tensor products with a thick edge. -/
noncomputable def thickCongr (i j : Fin k) {M M' : Bimodule k} (e : M ≃ₗ[Sides k] M') :
    thick i j M ≃ₗ[Sides k] thick i j M' :=
  LinearEquiv.ofLinearMap (thickMap i j e.toLinearMap) (thickMap i j e.symm.toLinearMap)
    (LinearMap.ext fun m => by
      obtain ⟨u, rfl⟩ : ∃ u, thick.mk i j _ u = m := ⟨_, thick.mk_fst_snd m⟩
      simp)
    (LinearMap.ext fun m => by
      obtain ⟨u, rfl⟩ : ∃ u, thick.mk i j _ u = m := ⟨_, thick.mk_fst_snd m⟩
      simp)

/-- An additive bijection that commutes with all variables is an isomorphism of bimodules. -/
noncomputable def equivOfVariables {M M' : Bimodule k} (f : M ≃+ M')
    (h : ∀ (x : Fin k ⊕ Fin k) m, f ((X x : Sides k) • m) = (X x : Sides k) • f m) :
    M ≃ₗ[Sides k] M' where
  __ := f
  map_smul' := (ofVariables f.toAddMonoidHom h).map_smul'

/-- Both sides of the polynomials are the polynomials. -/
noncomputable def regularOpEquiv : (regular k).op ≃ₗ[Sides k] regular k where
  __ := (regular k).toOp.symm
  map_smul' s m := by
    obtain ⟨m, rfl⟩ := (regular k).toOp.surjective m
    simp [regular_rename_swap_smul]

/-- Exchanging the sides keeps the invariants. -/
theorem toOp_mem_invariants_iff {M : Bimodule k} (m : M) :
    M.toOp m ∈ invariants M.op ↔ m ∈ invariants M := by
  simp [mem_invariants, eq_comm]

/-- Exchanging the sides keeps the kernel of the trace quotient. -/
theorem toOp_mem_pairingKernel_iff {M : Bimodule k} (m : invariants M) :
    (⟨M.toOp m.1, (toOp_mem_invariants_iff m.1).2 m.2⟩ : invariants M.op) ∈
        pairingKernel N M.op ↔ m ∈ pairingKernel N M := by
  constructor
  · intro h φ
    exact h (ofVariables (φ.toAddMonoidHom.comp M.toOp.symm.toAddMonoidHom) fun x m => by
      obtain ⟨m, rfl⟩ := M.toOp.surjective m
      show φ (M.toOp.symm ((X x : Sides k) • M.toOp m)) = (X x : Sides k) • φ _
      rw [Bimodule.toOp_smul, AddEquiv.symm_apply_apply, map_smul, regular_rename_swap_smul]
      simp)
  · intro h φ
    exact h (ofVariables (φ.toAddMonoidHom.comp M.toOp.toAddMonoidHom) fun x m => by
      show φ (M.toOp ((X x : Sides k) • m)) = _
      rw [← regular_rename_swap_smul (X x : Sides k), rename_X]
      show _ = (X x.swap : Sides k) • φ (M.toOp m)
      rw [← map_smul φ, Bimodule.toOp_smul, rename_X, Sum.swap_swap])

/-- An element of `B ⊗ M` written through its coefficients. -/
noncomputable def thick.coordinates {i j : Fin k} {M : Bimodule k} :
    thick i j M ≃+ M.carrier × M.carrier :=
  AddEquiv.refl _

/-- The transposition of the coefficients of two nested thick edges. -/
def transposeCoefficients (A : Type) [AddCommGroup A] : (A × A) × A × A ≃+ (A × A) × A × A where
  toFun z := ((z.1.1, z.2.1), (z.1.2, z.2.2))
  invFun z := ((z.1.1, z.2.1), (z.1.2, z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable {i j l m : Fin k}

/-- A letter on the left commutes with one on the right. -/
noncomputable def thickExchangeEquiv (hij : i ≠ j) (hlm : l ≠ m) (M : Bimodule k) :
    (thick i j (thick l m M).op).op ≃ₗ[Sides k] thick l m (thick i j M.op).op := by
  let f : (thick i j (thick l m M).op).op ≃+ thick l m (thick i j M.op).op :=
    (thick i j (thick l m M).op).toOp.symm.trans (thick.coordinates.trans
      (((thick l m M).toOp.symm.trans thick.coordinates).prodCongr
        ((thick l m M).toOp.symm.trans thick.coordinates) |>.trans
      ((transposeCoefficients M.carrier).trans
      (((M.toOp.prodCongr M.toOp).trans
        (thick.coordinates.symm.trans (thick i j M.op).toOp)).prodCongr
        ((M.toOp.prodCongr M.toOp).trans (thick.coordinates.symm.trans (thick i j M.op).toOp))
        |>.trans thick.coordinates.symm))))
  have hf : ∀ a₀ a₁ b₀ b₁ : M,
      f ((thick i j (thick l m M).op).toOp (thick.mk i j _
        ((thick l m M).toOp (thick.mk l m M (a₀, a₁)),
          (thick l m M).toOp (thick.mk l m M (b₀, b₁))))) =
      thick.mk l m _ ((thick i j M.op).toOp (thick.mk i j _ (M.toOp a₀, M.toOp b₀)),
        (thick i j M.op).toOp (thick.mk i j _ (M.toOp a₁, M.toOp b₁))) :=
    fun _ _ _ _ => rfl
  refine equivOfVariables f fun x z => ?_
  obtain ⟨z, rfl⟩ := (thick i j (thick l m M).op).toOp.surjective z
  obtain ⟨⟨a, b⟩, rfl⟩ : ∃ u, thick.mk i j _ u = z := ⟨_, thick.mk_fst_snd z⟩
  obtain ⟨a, rfl⟩ := (thick l m M).toOp.surjective a
  obtain ⟨b, rfl⟩ := (thick l m M).toOp.surjective b
  obtain ⟨⟨a₀, a₁⟩, rfl⟩ : ∃ u, thick.mk l m M u = a := ⟨_, thick.mk_fst_snd a⟩
  obtain ⟨⟨b₀, b₁⟩, rfl⟩ : ∃ u, thick.mk l m M u = b := ⟨_, thick.mk_fst_snd b⟩
  rcases x with p | p
  · by_cases hl : p = l
    · subst hl
      simp only [hf, Bimodule.toOp_smul, rename_X, Sum.swap_inl, Sum.swap_inr,
        thick.variable_left_self, thick.variable_right, thick.fst_mk, thick.snd_mk, sumLeft,
        prodLeft, add_smul, mul_smul, ← map_add, ← map_neg, Prod.mk_add_mk, Prod.neg_mk]
    by_cases hm : p = m
    · subst hm
      simp only [hf, Bimodule.toOp_smul, rename_X, Sum.swap_inl, Sum.swap_inr,
        thick.variable_left_other hlm, thick.variable_right, thick.fst_mk, thick.snd_mk, sumLeft,
        prodLeft, add_smul, mul_smul, ← map_add, ← map_neg, Prod.mk_add_mk, Prod.neg_mk]
    simp only [hf, Bimodule.toOp_smul, rename_X, Sum.swap_inl, Sum.swap_inr,
      thick.variable_left_of_ne hl hm, thick.variable_right, thick.fst_mk, thick.snd_mk]
  · by_cases hi : p = i
    · subst hi
      simp only [hf, Bimodule.toOp_smul, rename_X, Sum.swap_inl, Sum.swap_inr,
        thick.variable_left_self, thick.variable_right, thick.fst_mk, thick.snd_mk, sumLeft,
        prodLeft, add_smul, mul_smul, ← map_add, ← map_neg, Prod.mk_add_mk, Prod.neg_mk]
    by_cases hj : p = j
    · subst hj
      simp only [hf, Bimodule.toOp_smul, rename_X, Sum.swap_inl, Sum.swap_inr,
        thick.variable_left_other hij, thick.variable_right, thick.fst_mk, thick.snd_mk, sumLeft,
        prodLeft, add_smul, mul_smul, ← map_add, ← map_neg, Prod.mk_add_mk, Prod.neg_mk]
    simp only [hf, Bimodule.toOp_smul, rename_X, Sum.swap_inl, Sum.swap_inr,
      thick.variable_left_of_ne hi hj, thick.variable_right, thick.fst_mk, thick.snd_mk]

/-- The exchange of a letter to the right, in components. -/
theorem thickExchangeEquiv_symm_mk (hij : i ≠ j) (hlm : l ≠ m) {M : Bimodule k}
    (a₀ a₁ b₀ b₁ : M) :
    (thickExchangeEquiv hij hlm M).symm
        (thick.mk l m _ ((thick i j M.op).toOp (thick.mk i j _ (M.toOp a₀, M.toOp b₀)),
          (thick i j M.op).toOp (thick.mk i j _ (M.toOp a₁, M.toOp b₁)))) =
      (thick i j (thick l m M).op).toOp (thick.mk i j _
        ((thick l m M).toOp (thick.mk l m M (a₀, a₁)),
          (thick l m M).toOp (thick.mk l m M (b₀, b₁)))) := rfl

/-- The change of coordinates between the bases `1 ⊗ 1, xᵢ ⊗ 1` and `1 ⊗ 1, 1 ⊗ xᵢ`. -/
noncomputable def changeBasis (i j : Fin k) :
    MvPolynomial (Fin k) ℚ × MvPolynomial (Fin k) ℚ →+
      MvPolynomial (Fin k) ℚ × MvPolynomial (Fin k) ℚ :=
  let b := (Soergel.demazure (k := ℚ) i j).toAddMonoidHom
  let a := AddMonoidHom.id (MvPolynomial (Fin k) ℚ) - (AddMonoidHom.mulRight (X i)).comp b
  AddMonoidHom.coprod (a.prod b)
    (((AddMonoidHom.mulLeft (X i)).comp a).prod ((AddMonoidHom.mulLeft (X i)).comp b))

/-- The change of basis in terms of divided differences. -/
theorem changeBasis_apply (u v : MvPolynomial (Fin k) ℚ) :
    changeBasis i j (u, v) =
      (u - Soergel.demazure i j u * X i + X i * (v - Soergel.demazure i j v * X i),
        Soergel.demazure i j u + X i * Soergel.demazure i j v) := by
  simp [changeBasis, mul_sub]

/-- The change of basis is an involution. -/
theorem changeBasis_changeBasis (hij : i ≠ j)
    (z : MvPolynomial (Fin k) ℚ × MvPolynomial (Fin k) ℚ) :
    changeBasis i j (changeBasis i j z) = z := by
  obtain ⟨u, v⟩ := z
  have hb := Soergel.rename_swap_demazure (k := ℚ) hij
  have ha := Soergel.rename_swap_sub_demazure_mul_X (k := ℚ) hij
  have e : ∀ p q : MvPolynomial (Fin k) ℚ, rename (Equiv.swap i j) p = p →
      rename (Equiv.swap i j) q = q → Soergel.demazure i j (p + X i * q) = q := fun p q hp hq => by
    rw [map_add, Soergel.demazure_of_invariant hij hp, mul_comm,
      Soergel.demazure_invariant_mul hij hq, Soergel.demazure_X_left hij, mul_one, zero_add]
  rw [changeBasis_apply, changeBasis_apply, e _ _ (ha u) (ha v), e _ _ (hb u) (hb v)]
  ext1 <;> ring

/-- The bimodule of one thick edge with the sides exchanged is itself. -/
noncomputable def thickRegularOpEquiv (hij : i ≠ j) :
    (thick i j (regular k)).op ≃ₗ[Sides k] thick i j (regular k) := by
  let c : MvPolynomial (Fin k) ℚ × MvPolynomial (Fin k) ℚ ≃+
      MvPolynomial (Fin k) ℚ × MvPolynomial (Fin k) ℚ :=
    { toFun := changeBasis i j
      invFun := changeBasis i j
      left_inv := changeBasis_changeBasis hij
      right_inv := changeBasis_changeBasis hij
      map_add' := map_add _ }
  let co : thick i j (regular k) ≃+ MvPolynomial (Fin k) ℚ × MvPolynomial (Fin k) ℚ :=
    thick.coordinates.trans (toPolynomial.prodCongr toPolynomial)
  refine equivOfVariables ((thick i j (regular k)).toOp.symm.trans
    (co.trans (c.trans co.symm))) fun x z => ?_
  obtain ⟨z, rfl⟩ := (thick i j (regular k)).toOp.surjective z
  obtain ⟨⟨f, g⟩, rfl⟩ := co.symm.surjective z
  rw [Bimodule.toOp_smul, rename_X]
  refine co.injective ?_
  simp only [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  have co_eq : ∀ w, co w = (toPolynomial (thick.fst w), toPolynomial (thick.snd w)) := fun _ => rfl
  have right : ∀ p w, co ((X (.inr p) : Sides k) • w) = (X p * (co w).1, X p * (co w).2) :=
    fun p w => by simp [co_eq, thick.variable_right, fold]
  have left : ∀ p, p ≠ i → p ≠ j → ∀ w,
      co ((X (.inl p) : Sides k) • w) = (X p * (co w).1, X p * (co w).2) :=
    fun p hi hj w => by simp [co_eq, thick.variable_left_of_ne hi hj, fold]
  have self : ∀ w, co ((X (.inl i) : Sides k) • w) =
      (-(X i * X j * (co w).2), (co w).1 + (X i + X j) * (co w).2) :=
    fun w => by simp [co_eq, thick.variable_left_self, sumLeft, prodLeft, fold]
  have other : ∀ w, co ((X (.inl j) : Sides k) • w) =
      ((X i + X j) * (co w).1 + X i * X j * (co w).2, -(co w).1) :=
    fun w => by simp [co_eq, thick.variable_left_other hij, sumLeft, prodLeft, fold]
  have hc : ∀ u v, c (u, v) = changeBasis i j (u, v) := fun _ _ => rfl
  have hsum : rename (Equiv.swap i j) (X i + X j : MvPolynomial (Fin k) ℚ) = X i + X j := by
    simp [add_comm]
  have hprod : rename (Equiv.swap i j) (X i * X j : MvPolynomial (Fin k) ℚ) = X i * X j := by
    simp [mul_comm]
  have hother : ∀ p, p ≠ i → p ≠ j →
      rename (Equiv.swap i j) (X p : MvPolynomial (Fin k) ℚ) = X p := fun p hi hj => by
    rw [rename_X, Equiv.swap_apply_of_ne_of_ne hi hj]
  have hXi : ∀ f : MvPolynomial (Fin k) ℚ, Soergel.demazure i j (X i * f) =
      f + X j * Soergel.demazure i j f := fun f => by
    rw [Soergel.demazure_mul hij, Soergel.demazure_X_left hij, rename_X, Equiv.swap_apply_left,
      one_mul]
  have hXj : ∀ f : MvPolynomial (Fin k) ℚ, Soergel.demazure i j (X j * f) =
      -f + X i * Soergel.demazure i j f := fun f => by
    rw [Soergel.demazure_mul hij, Soergel.demazure_X_right hij, rename_X, Equiv.swap_apply_right,
      neg_one_mul]
  rcases x with p | p <;> simp only [Sum.swap_inl, Sum.swap_inr]
  · by_cases hi : p = i
    · subst hi
      simp only [self, right, AddEquiv.apply_symm_apply, hc, changeBasis_apply, hXi, Prod.mk.injEq]
      constructor <;> ring
    by_cases hj : p = j
    · subst hj
      simp only [other, right, AddEquiv.apply_symm_apply, hc, changeBasis_apply, hXj, Prod.mk.injEq]
      constructor <;> ring
    simp only [left p hi hj, right, AddEquiv.apply_symm_apply, hc, changeBasis_apply,
      Soergel.demazure_invariant_mul hij (hother p hi hj), Prod.mk.injEq]
    constructor <;> ring
  · by_cases hi : p = i
    · subst hi
      simp only [self, right, AddEquiv.apply_symm_apply, hc, changeBasis_apply, map_add, map_neg,
        Soergel.demazure_invariant_mul hij hsum, Soergel.demazure_invariant_mul hij hprod,
        Prod.mk.injEq]
      constructor <;> ring
    by_cases hj : p = j
    · subst hj
      simp only [other, right, AddEquiv.apply_symm_apply, hc, changeBasis_apply, map_add, map_neg,
        Soergel.demazure_invariant_mul hij hsum, Soergel.demazure_invariant_mul hij hprod,
        Prod.mk.injEq]
      constructor <;> ring
    simp only [left p hi hj, right, AddEquiv.apply_symm_apply, hc, changeBasis_apply,
      Soergel.demazure_invariant_mul hij (hother p hi hj), Prod.mk.injEq]
    constructor <;> ring

/-- Distant thick edges commute. -/
noncomputable def thickCommEquiv (hij : i ≠ j) (hlm : l ≠ m) (hil : i ≠ l) (him : i ≠ m)
    (hjl : j ≠ l) (hjm : j ≠ m) (M : Bimodule k) :
    thick i j (thick l m M) ≃ₗ[Sides k] thick l m (thick i j M) := by
  refine equivOfVariables (thick.coordinates.trans
    ((thick.coordinates.prodCongr thick.coordinates).trans ((transposeCoefficients M.carrier).trans
      ((thick.coordinates.symm.prodCongr thick.coordinates.symm).trans thick.coordinates.symm))))
    fun x z => ?_
  obtain ⟨⟨a, b⟩, rfl⟩ : ∃ u, thick.mk i j _ u = z := ⟨_, thick.mk_fst_snd z⟩
  obtain ⟨⟨a₀, a₁⟩, rfl⟩ : ∃ u, thick.mk l m M u = a := ⟨_, thick.mk_fst_snd a⟩
  obtain ⟨⟨b₀, b₁⟩, rfl⟩ : ∃ u, thick.mk l m M u = b := ⟨_, thick.mk_fst_snd b⟩
  rcases x with p | p
  · by_cases hi : p = i
    · subst hi
      simp [thick.variable_left_self, thick.variable_left_of_ne hil him,
        thick.variable_left_of_ne hjl hjm, sumLeft, prodLeft, add_smul, mul_smul,
        thick.coordinates, transposeCoefficients, thick.mk]
      rfl
    by_cases hj : p = j
    · subst hj
      simp [thick.variable_left_other hij, thick.variable_left_of_ne hil him,
        thick.variable_left_of_ne hjl hjm, sumLeft, prodLeft, add_smul, mul_smul,
        thick.coordinates, transposeCoefficients, thick.mk]
      rfl
    by_cases hl : p = l
    · subst hl
      simp [thick.variable_left_of_ne hi hj, thick.variable_left_self,
        thick.variable_left_of_ne him.symm hjm.symm,
        sumLeft, prodLeft, add_smul, mul_smul, thick.coordinates, transposeCoefficients, thick.mk]
      rfl
    by_cases hm : p = m
    · subst hm
      simp [thick.variable_left_of_ne hi hj, thick.variable_left_other hlm,
        thick.variable_left_of_ne hil.symm hjl.symm,
        sumLeft, prodLeft, add_smul, mul_smul, thick.coordinates, transposeCoefficients, thick.mk]
      rfl
    simp [thick.variable_left_of_ne hi hj, thick.variable_left_of_ne hl hm, thick.coordinates,
      transposeCoefficients, thick.mk]
    rfl
  · simp [thick.variable_right, thick.coordinates, transposeCoefficients, thick.mk]
    rfl

/-- Maps that split a bimodule in two split its trace quotient. -/
noncomputable def traceQuotientEquivProd {Z A B : Bimodule k} (p₁ : Z →ₗ[Sides k] A)
    (p₂ : Z →ₗ[Sides k] B) (i₁ : A →ₗ[Sides k] Z) (i₂ : B →ₗ[Sides k] Z)
    (h₁₁ : ∀ a, p₁ (i₁ a) = a) (h₂₂ : ∀ b, p₂ (i₂ b) = b) (h₁₂ : ∀ b, p₁ (i₂ b) = 0)
    (h₂₁ : ∀ a, p₂ (i₁ a) = 0) (h : ∀ z, i₁ (p₁ z) + i₂ (p₂ z) = z) :
    traceQuotient N Z ≃ₗ[Sides k] traceQuotient N A × traceQuotient N B :=
  LinearEquiv.ofLinearMap ((traceMap N p₁).prod (traceMap N p₂))
    ((traceMap N i₁).coprod (traceMap N i₂))
    (LinearMap.ext fun x => by
      obtain ⟨x, y⟩ := x
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      simp [h₁₁, h₂₂, h₁₂, h₂₁, ← Submodule.Quotient.mk_add])
    (LinearMap.ext fun x => by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.prod_apply,
        LinearMap.coprod_apply, LinearMap.id_coe, id_eq]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (h z.1)))

end Vinyl

end GlFoam
