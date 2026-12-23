import Canon.Lemmas.KhovanovRozansky.DividedDiagram
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OutsideDegree

/-!
# The identity outside a disc tensored with a map inside

Two marked link diagrams are one outside a disc.  The chains of each are the tensor product, over
the polynomials in the marks on the boundary, of those outside and those inside.  A map of the
chains is the identity outside tensored with a map inside, `f (o ⊗ v) = ± o ⊗ F v` with the Koszul
sign, if and only if it is linear over the outside and brings in no mark outside.

## Main definitions

* `Supplements.DividedDiagram.idTensor`: the identity outside tensored with a map inside.

## Main results

* `Supplements.DividedDiagram.IsOutsideLinear.exists_inside`,
  `Supplements.DividedDiagram.isOutsideLinear_of_inside`: the two directions, for diagrams in two
  parts.
* `Supplements.isOutsideLinear_iff_existsUnique`: for a matching of the parts outside a disc, the
  maps linear over the outside are those of the form `1 ⊗ F`, with polynomials in all matched marks.
* `Supplements.isOutsideIdentity_iff_existsUnique`: those that bring in no mark outside are those
  of the form `1 ⊗ F` for the parts inside.
-/

noncomputable section

open KhovanovRozansky LinkMarking FurtherTheorems.TangleCobordism MvPolynomial TensorProduct
open MatrixFactorization (paritySign paritySign_mul_self)

namespace Supplements

variable {Z Z' : Σ P : Diagram.PD, P.Orientation} {n : ℕ}

namespace DividedDiagram

theorem sum_bidegree_update {P : Type} [Fintype P] [DecidableEq P]
    {kind : P → Bool ⊕ (Unit ⊕ Unit)} (o : ∀ z, FactorGen n (kind z)) (z : P)
    (a : FactorGen n (kind z)) :
    ∑ y, bidegree n _ (Function.update o z a y) =
      bidegree n _ a + bidegree n _ (o z) + ∑ y, bidegree n _ (o y) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), Function.update_self,
    ← Finset.add_sum_erase _ (fun y => bidegree n _ (o y)) (Finset.mem_univ z), add_assoc,
    ← add_assoc (bidegree n _ (o z)), add_self_bidegree, zero_add]
  exact congrArg _ (Finset.sum_congr rfl fun y hy => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)])

variable {m : LinkMarking Z} {m' : LinkMarking Z'} {P B O I I' Q Q' : Type}
  {kind : P → Bool ⊕ (Unit ⊕ Unit)} {D : DividedDiagram m kind B O I Q}
  {D' : DividedDiagram m' kind B O I' Q'} {p : ZMod 2 × ZMod 2} {f : m.Chain n →ₗ[ℚ] m'.Chain n}

variable (n D D') in
/-- The map commutes with the marks outside and on the boundary and, with the signs of a map of
bidegree `p`, with the exchanges of basis elements outside. -/
structure IsOutsideLinear (p : ZMod 2 × ZMod 2) (f : m.Chain n →ₗ[ℚ] m'.Chain n) : Prop where
  map_mark : ∀ (x : O ⊕ B) v, f ((X (D.mark (.inr x)) : MvPolynomial m.MarkVar ℚ) • v) =
    (X (D'.mark (.inr x)) : MvPolynomial m'.MarkVar ℚ) • f v
  map_replaceGen : ∀ (z : P) (a b : FactorGen n (kind z)) v,
    f (m.replaceGen n (D.factor (.inr z)) ((D.genEquiv n z).symm a) ((D.genEquiv n z).symm b) v) =
      paritySign (koszul p (bidegree n _ a + bidegree n _ b)) •
        m'.replaceGen n (D'.factor (.inr z)) ((D'.genEquiv n z).symm a) ((D'.genEquiv n z).symm b)
          (f v)

/-- The part inside of an element of the tensor product, at one basis element outside. -/
def partAt (D : DividedDiagram m kind B O I Q) (o : ∀ z, FactorGen n (kind z)) :
    OutsideChain kind B O n ⊗[MvPolynomial B ℚ] D.InsideChain n →ₗ[MvPolynomial B ℚ]
      D.InsideChain n :=
  TensorProduct.lift (LinearMap.lsmul _ _ ∘ₗ lcoeff (MvPolynomial B ℚ) 0 ∘ₗ Finsupp.lapply o)

theorem partAt_single_one_tmul (o : ∀ z, FactorGen n (kind z)) (v : D.InsideChain n) :
    D.partAt o (Finsupp.single o 1 ⊗ₜ v) = v := by
  simp [partAt]

variable [Fintype P] [Fintype Q] [Fintype Q'] {t : P → P → ZMod 2}

/-- A map that is linear over the marks outside, on the tensor product. -/
def IsOutsideLinear.transfer (hf : D.IsOutsideLinear n D' p f) (t : P → P → ZMod 2) :
    OutsideChain kind B O n ⊗[MvPolynomial B ℚ] D.InsideChain n
      →ₗ[MvPolynomial O (MvPolynomial B ℚ)]
        OutsideChain kind B O n ⊗[MvPolynomial B ℚ] D'.InsideChain n where
  toFun x := (D'.tensorEquiv n t).symm (f (D.tensorEquiv n t x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' c x := by
    rw [tensorEquiv_smul, polynomialEquiv_tmul_one, map_rename_smul hf.map_mark,
      ← polynomialEquiv_tmul_one, LinearEquiv.symm_apply_eq, RingHom.id_apply, tensorEquiv_smul,
      LinearEquiv.apply_symm_apply]

/-- The identity outside tensored with a map inside brings in no mark outside. -/
theorem notMem_vars_of_inside {F : D.InsideChain n →ₗ[MvPolynomial B ℚ] D'.InsideChain n}
    (hF : ∀ o c v, f (D.tensorEquiv n t (Finsupp.single o c ⊗ₜ v)) =
      paritySign (koszul p (∑ z, bidegree n _ (o z))) •
        D'.tensorEquiv n t (Finsupp.single o c ⊗ₜ F v)) (x : O) {v : m.Chain n}
    (hv : ∀ γ, D.mark (.inr (.inl x)) ∉ (v γ).vars) (γ : m'.Index n) :
    D'.mark (.inr (.inl x)) ∉ (f v γ).vars := by
  have key : ∀ v,
      f (Finsupp.mapRange.linearMap (eraseVariable (D.mark (.inr (.inl x)))).toLinearMap v) =
        Finsupp.mapRange.linearMap (eraseVariable (D'.mark (.inr (.inl x)))).toLinearMap (f v) := by
    intro v
    induction v using D.tensorEquiv_induction n (t := t) with
    | h₀ => simp only [map_zero]
    | h₁ v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]
    | h₂ o c v => rw [eraseVariable_tensorEquiv, hF, hF, map_zsmul, eraseVariable_tensorEquiv]
  have e : Finsupp.mapRange.linearMap (eraseVariable (D.mark (.inr (.inl x)))).toLinearMap v = v :=
    Finsupp.ext fun γ => eraseVariable_eq_self_iff.2 (hv γ)
  have h := key v
  rw [e] at h
  exact eraseVariable_eq_self_iff.1 (DFunLike.congr_fun h γ).symm

/-- The map inside is determined by its tensor product with the identity outside. -/
theorem inside_unique [Nonempty (∀ z, FactorGen n (kind z))]
    {F G : D.InsideChain n →ₗ[MvPolynomial B ℚ] D'.InsideChain n}
    (hF : ∀ o c v, f (D.tensorEquiv n t (Finsupp.single o c ⊗ₜ v)) =
      paritySign (koszul p (∑ z, bidegree n _ (o z))) •
        D'.tensorEquiv n t (Finsupp.single o c ⊗ₜ F v))
    (hG : ∀ o c v, f (D.tensorEquiv n t (Finsupp.single o c ⊗ₜ v)) =
      paritySign (koszul p (∑ z, bidegree n _ (o z))) •
        D'.tensorEquiv n t (Finsupp.single o c ⊗ₜ G v)) : F = G := by
  obtain ⟨o⟩ := ‹Nonempty (∀ z, FactorGen n (kind z))›
  refine LinearMap.ext fun v => ?_
  have h := congrArg (paritySign (koszul p (∑ z, bidegree n _ (o z))) • ·)
    ((hF o 1 v).symm.trans (hG o 1 v))
  rw [smul_smul, smul_smul, paritySign_mul_self, one_smul, one_smul] at h
  rw [← D'.partAt_single_one_tmul o (F v), (D'.tensorEquiv n t).injective h,
    D'.partAt_single_one_tmul]

/-- The identity of the chains outside, with the Koszul signs of passing a map of bidegree `p`. -/
def koszulId (p : ZMod 2 × ZMod 2) :
    OutsideChain kind B O n →ₗ[MvPolynomial B ℚ] OutsideChain kind B O n :=
  Finsupp.lsum (MvPolynomial B ℚ) fun o =>
    paritySign (koszul p (∑ z, bidegree n _ (o z))) • Finsupp.lsingle o

variable (n D D') in
/-- **The identity outside tensored with a map inside** of bidegree `p`, with the Koszul signs:
`o ⊗ v` goes to `± o ⊗ F v`. -/
def idTensor (t : P → P → ZMod 2) (p : ZMod 2 × ZMod 2)
    (F : D.InsideChain n →ₗ[MvPolynomial B ℚ] D'.InsideChain n) : m.Chain n →ₗ[ℚ] m'.Chain n :=
  (D'.tensorEquiv n t).toLinearMap ∘ₗ (TensorProduct.map (koszulId p) F).restrictScalars ℚ ∘ₗ
    (D.tensorEquiv n t).symm.toLinearMap

theorem idTensor_tensorEquiv (F : D.InsideChain n →ₗ[MvPolynomial B ℚ] D'.InsideChain n)
    (o : ∀ z, FactorGen n (kind z)) (c : MvPolynomial O (MvPolynomial B ℚ)) (v : D.InsideChain n) :
    D.idTensor n D' t p F (D.tensorEquiv n t (Finsupp.single o c ⊗ₜ v)) =
      paritySign (koszul p (∑ z, bidegree n _ (o z))) •
        D'.tensorEquiv n t (Finsupp.single o c ⊗ₜ F v) := by
  simp only [idTensor, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.restrictScalars_apply, TensorProduct.map_tmul, koszulId, Finsupp.lsum_single,
    LinearMap.smul_apply, Finsupp.lsingle_apply]
  rw [← tensorEquiv_tmul_zsmul, TensorProduct.smul_tmul]

/-- A map is the identity outside tensored with a map inside if it is so on products. -/
theorem idTensor_eq_iff {F : D.InsideChain n →ₗ[MvPolynomial B ℚ] D'.InsideChain n} :
    D.idTensor n D' t p F = f ↔ ∀ o c v, f (D.tensorEquiv n t (Finsupp.single o c ⊗ₜ v)) =
      paritySign (koszul p (∑ z, bidegree n _ (o z))) •
        D'.tensorEquiv n t (Finsupp.single o c ⊗ₜ F v) := by
  refine ⟨fun h o c v => h ▸ idTensor_tensorEquiv F o c v, fun h => LinearMap.ext fun v => ?_⟩
  induction v using D.tensorEquiv_induction n (t := t) with
  | h₀ => rw [map_zero, map_zero]
  | h₁ v w hv hw => rw [map_add, map_add, hv, hw]
  | h₂ o c v => rw [idTensor_tensorEquiv, h]

variable [DecidableEq P] [DecidableEq Q] [DecidableEq Q']

/-- The identity outside tensored with a map inside commutes with the outside. -/
theorem isOutsideLinear_of_inside (ht : IsOrder t)
    {F : D.InsideChain n →ₗ[MvPolynomial B ℚ] D'.InsideChain n}
    (hF : ∀ o c v, f (D.tensorEquiv n t (Finsupp.single o c ⊗ₜ v)) =
      paritySign (koszul p (∑ z, bidegree n _ (o z))) •
        D'.tensorEquiv n t (Finsupp.single o c ⊗ₜ F v)) :
    D.IsOutsideLinear n D' p f where
  map_mark x v := by
    obtain ⟨c, hc, hc'⟩ : ∃ c : MvPolynomial O (MvPolynomial B ℚ),
        D.polynomialEquiv (c ⊗ₜ 1) = X (D.mark (.inr x)) ∧
          D'.polynomialEquiv (c ⊗ₜ 1) = X (D'.mark (.inr x)) := by
      obtain o | b := x
      · exact ⟨X o, D.polynomialEquiv_X_tmul_one o, D'.polynomialEquiv_X_tmul_one o⟩
      · exact ⟨C (X b), D.polynomialEquiv_C_X_tmul_one b, D'.polynomialEquiv_C_X_tmul_one b⟩
    rw [← hc, ← hc']
    induction v using D.tensorEquiv_induction n (t := t) with
    | h₀ => simp only [map_zero, smul_zero]
    | h₁ v w hv hw => rw [smul_add, map_add, hv, hw, map_add, smul_add]
    | h₂ o d v =>
      rw [hF, ← tensorEquiv_smul, smul_comm, ← tensorEquiv_smul, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', Finsupp.smul_single, hF]
  map_replaceGen z a b v := by
    induction v using D.tensorEquiv_induction n (t := t) with
    | h₀ => simp only [map_zero, smul_zero]
    | h₁ v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add, smul_add]
    | h₂ o c v =>
      rw [D.replaceGen_tensorEquiv n ht, hF, map_zsmul, D'.replaceGen_tensorEquiv n ht]
      split_ifs with h
      · rw [map_zsmul, hF, smul_comm, sum_bidegree_update, h, add_comm (bidegree n _ b),
          koszul_add_right, DiscMatching.paritySign_add, mul_smul]
      · rw [map_zero, smul_zero, smul_zero]

/-- A map that commutes with the outside and keeps the chains with one basis element outside is the
identity outside tensored with a map inside. -/
theorem IsOutsideLinear.exists_inside_of_forall (hf : D.IsOutsideLinear n D' p f) (ht : IsOrder t)
    (o₀ : ∀ z, FactorGen n (kind z))
    (h : ∀ v, ∃ u, D'.tensorEquiv n t (Finsupp.single o₀ 1 ⊗ₜ u) =
      f (D.tensorEquiv n t (Finsupp.single o₀ 1 ⊗ₜ v))) :
    ∃ F : D.InsideChain n →ₗ[MvPolynomial B ℚ] D'.InsideChain n, ∀ o c v,
      f (D.tensorEquiv n t (Finsupp.single o c ⊗ₜ v)) =
        paritySign (koszul p (∑ z, bidegree n _ (o z))) •
          D'.tensorEquiv n t (Finsupp.single o c ⊗ₜ F v) := by
  let σ (o : ∀ z, FactorGen n (kind z)) : ℤ := paritySign (koszul p (∑ z, bidegree n _ (o z)))
  let F : D.InsideChain n →ₗ[MvPolynomial B ℚ] D'.InsideChain n :=
    σ o₀ • D'.partAt o₀ ∘ₗ (hf.transfer t).restrictScalars (MvPolynomial B ℚ) ∘ₗ
      TensorProduct.mk _ _ _ (Finsupp.single o₀ 1)
  have h₀ : ∀ v, f (D.tensorEquiv n t (Finsupp.single o₀ 1 ⊗ₜ v)) =
      σ o₀ • D'.tensorEquiv n t (Finsupp.single o₀ 1 ⊗ₜ F v) := by
    intro v
    obtain ⟨u, hu⟩ := h v
    have hF : F v = σ o₀ • u := by
      refine congrArg (σ o₀ • ·) ((congrArg (D'.partAt o₀) ?_).trans
        (D'.partAt_single_one_tmul o₀ u))
      exact (D'.tensorEquiv n t).symm_apply_eq.2 hu.symm
    rw [hF, tensorEquiv_tmul_zsmul, smul_smul, paritySign_mul_self, one_smul, hu]
  have h₁ : ∀ (s : Finset P) o, (∀ z ∉ s, o z = o₀ z) → ∀ v,
      f (D.tensorEquiv n t (Finsupp.single o 1 ⊗ₜ v)) =
        σ o • D'.tensorEquiv n t (Finsupp.single o 1 ⊗ₜ F v) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro o ho v
      rw [funext fun z => ho z (Finset.notMem_empty z), h₀]
    | insert z s hz ih =>
      intro o ho v
      have e := ih (Function.update o z (o₀ z)) (fun y hy => by
        by_cases h : y = z
        · rw [h, Function.update_self]
        · rw [Function.update_of_ne h, ho y fun h' => (Finset.mem_insert.1 h').elim h hy]) v
      have e₁ := hf.map_replaceGen z (o₀ z) (o z)
        (D.tensorEquiv n t (Finsupp.single (Function.update o z (o₀ z)) 1 ⊗ₜ v))
      rw [e, map_zsmul, D.replaceGen_tensorEquiv n ht, D'.replaceGen_tensorEquiv n ht,
        if_pos (Function.update_self ..), if_pos (Function.update_self ..), Function.update_idem,
        Function.update_eq_self, map_zsmul] at e₁
      have e₂ := congrArg (fun x => paritySign (koszul (bidegree n _ (o₀ z) + bidegree n _ (o z))
        (∑ y, t y z • bidegree n _ (Function.update o z (o₀ z) y))) • x) e₁
      rw [smul_smul, paritySign_mul_self, one_smul] at e₂
      rw [e₂, smul_comm (σ _), smul_comm (paritySign (koszul p _)), smul_smul, paritySign_mul_self,
        one_smul, smul_smul, ← DiscMatching.paritySign_add, ← koszul_add_right,
        sum_bidegree_update, ← add_assoc (_ + _), add_self_bidegree, zero_add]
  refine ⟨F, fun o c v => ?_⟩
  have e : (Finsupp.single o c : OutsideChain kind B O n) = c • Finsupp.single o 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', tensorEquiv_smul,
    tensorEquiv_smul, polynomialEquiv_tmul_one, map_rename_smul hf.map_mark,
    ← polynomialEquiv_tmul_one, h₁ Finset.univ o (fun z hz => absurd (Finset.mem_univ z) hz),
    smul_comm]

/-- A map that commutes with the outside and brings in no mark outside is the identity outside
tensored with a map inside. -/
theorem IsOutsideLinear.exists_inside (hf : D.IsOutsideLinear n D' p f) (ht : IsOrder t)
    (hx : ∀ (x : O) v, (∀ γ, D.mark (.inr (.inl x)) ∉ (v γ).vars) →
      ∀ γ, D'.mark (.inr (.inl x)) ∉ (f v γ).vars) :
    ∃ F : D.InsideChain n →ₗ[MvPolynomial B ℚ] D'.InsideChain n, ∀ o c v,
      f (D.tensorEquiv n t (Finsupp.single o c ⊗ₜ v)) =
        paritySign (koszul p (∑ z, bidegree n _ (o z))) •
          D'.tensorEquiv n t (Finsupp.single o c ⊗ₜ F v) := by
  cases isEmpty_or_nonempty (∀ z, FactorGen n (kind z)) with
  | inl h => exact ⟨0, fun o => isEmptyElim o⟩
  | inr h =>
  obtain ⟨o₀⟩ := h
  refine hf.exists_inside_of_forall ht o₀ fun v => ?_
  have hz : ∀ z, m'.replaceGen n (D'.factor (.inr z)) ((D'.genEquiv n z).symm (o₀ z))
      ((D'.genEquiv n z).symm (o₀ z)) (f (D.tensorEquiv n t (Finsupp.single o₀ 1 ⊗ₜ v))) =
        f (D.tensorEquiv n t (Finsupp.single o₀ 1 ⊗ₜ v)) := fun z => by
    have h := hf.map_replaceGen z (o₀ z) (o₀ z) (D.tensorEquiv n t (Finsupp.single o₀ 1 ⊗ₜ v))
    have h0 : ∀ x, paritySign (koszul 0 x) = 1 := fun x => by simp [koszul, paritySign]
    rwa [D.replaceGen_tensorEquiv n ht, if_pos rfl, add_self_bidegree, Function.update_eq_self,
      h0, koszul_comm, h0, one_smul, one_smul, eq_comm] at h
  refine D'.exists_single_tmul n t (fun γ hγ => funext fun z => ?_) fun x γ =>
    hx x _ (D.notMem_vars_tensorEquiv n t x o₀ v) γ
  rw [← hz z, replaceGen_apply] at hγ
  split_ifs at hγ with h
  · rw [indexEquiv_fst, h, Equiv.apply_symm_apply]
  · exact absurd rfl hγ

end DividedDiagram

section matching

/-- The pairs of matched elements. -/
abbrev MatchedPair {α β : Type} (e : α ≃. β) : Type := {z : α × β // z.2 ∈ e z.1}

theorem bijective_elim_fst {α β : Type} (e : α ≃. β) : Function.Bijective
    (Sum.elim Subtype.val fun z => z.1.1 : {a // e a = none} ⊕ MatchedPair e → α) := by
  refine ⟨Subtype.val_injective.sumElim (fun z w h => Subtype.ext (Prod.ext h ?_)) fun a z h => ?_,
    fun a => ?_⟩
  · exact Option.mem_unique z.2 (h ▸ w.2)
  · exact Option.some_ne_none _ ((z.2 : e _ = _).symm.trans (h ▸ a.2))
  · by_cases h : e a = none
    · exact ⟨.inl ⟨a, h⟩, rfl⟩
    · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h
      exact ⟨.inr ⟨(a, b), hb⟩, rfl⟩

theorem bijective_elim_snd {α β : Type} (e : α ≃. β) : Function.Bijective
    (Sum.elim Subtype.val fun z => z.1.2 : {b // e.symm b = none} ⊕ MatchedPair e → β) := by
  refine (congrArg _ (funext fun x => ?_)).mp ((bijective_elim_fst e.symm).comp
    (Equiv.sumCongr (.refl _) ((Equiv.prodComm α β).subtypeEquiv
      fun _ => e.mem_iff_mem.symm)).bijective)
  rcases x with b | z <;> rfl

variable (L : DiscMatching Z Z') {O B : Type} (e : O ⊕ B ≃ MatchedPair L.marks)

/-- The first diagram in two parts.  The matched marks are outside or on the boundary. -/
def sourceParts :
    DividedDiagram L.marking (fun z : MatchedPair L.positions => L.marking.kind z.1.1) B O
      {x // L.marks x = none} {r // L.positions r = none} where
  mark := (Equiv.sumCongr (.refl _) e).trans (.ofBijective _ (bijective_elim_fst _))
  factor := .ofBijective _ (bijective_elim_fst _)
  kind_factor _ := rfl

theorem sourceParts_mark (x : O ⊕ B) : (sourceParts L e).mark (.inr x) = (e x).1.1 := rfl

/-- The order of the tensor factors outside, that of the first diagram. -/
def outsideOrder (z w : MatchedPair L.positions) : ZMod 2 :=
  placeOrder L.marking.positionEquiv z.1.1 w.1.1

theorem isOrder_outsideOrder : IsOrder (outsideOrder L) where
  self z := (isOrder_placeOrder _).self z.1.1
  add z w h := (isOrder_placeOrder _).add _ _ fun e =>
    h (Subtype.ext (Prod.ext e (Option.mem_unique z.2 (e ▸ w.2))))

variable (hL : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r')

/-- The second diagram in two parts. -/
def targetParts :
    DividedDiagram L.marking' (fun z : MatchedPair L.positions => L.marking.kind z.1.1) B O
      {x // L.marks.symm x = none} {r // L.positions.symm r = none} where
  mark := (Equiv.sumCongr (.refl _) e).trans (.ofBijective _ (bijective_elim_snd _))
  factor := .ofBijective _ (bijective_elim_snd _)
  kind_factor z := (hL _ _ z.2).symm

theorem targetParts_mark (x : O ⊕ B) : (targetParts L e hL).mark (.inr x) = (e x).1.2 := rfl

variable {L} {p : ZMod 2} {h : ℤ} {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}

theorem isOutsideLinear_iff : L.IsOutsideLinear n p h f ↔
    (sourceParts L e).IsOutsideLinear n (targetParts L e hL) (p, h) f := by
  have hg : ∀ (z : MatchedPair L.positions) (a : FactorGen n (L.marking.kind z.1.1)),
      ((targetParts L e hL).genEquiv n z).symm a = hL _ _ z.2 ▸ a := fun z a =>
    (factorGen_cast (hL _ _ z.2) a).symm
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x v => h₁ _ _ (e x).2 v, fun z a b v => ?_⟩
    rw [hg, hg, koszul_comm, ← ClosureDatum.koszul_bidegree_add]
    exact h₂ _ _ z.2 (hL _ _ z.2) a b v
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x x' hx v => ?_, fun r r' hr e' a b v => ?_⟩
    · have h := h₁ (e.symm ⟨(x, x'), hx⟩) v
      rwa [sourceParts_mark, targetParts_mark, Equiv.apply_symm_apply] at h
    · have h := h₂ ⟨(r, r'), hr⟩ a b v
      rwa [hg, hg, koszul_comm, ← ClosureDatum.koszul_bidegree_add] at h

theorem nonempty_factorGen (hn : 0 < n) : ∀ k, Nonempty (FactorGen n k)
  | .inl _ => inferInstance
  | .inr (.inl _) => inferInstance
  | .inr (.inr _) => ⟨⟨0, hn⟩⟩

/-- A map between the complexes of two marked link diagrams is linear over the outside of a disc if
and only if it is the identity of the tensor factors outside tensored with a map of those inside,
linear over the polynomials in all matched marks. -/
theorem isOutsideLinear_iff_existsUnique (hn : 0 < n) :
    L.IsOutsideLinear n p h f ↔
      ∃! F : (sourceParts L (.emptySum Empty _)).InsideChain n
          →ₗ[MvPolynomial (MatchedPair L.marks) ℚ]
            (targetParts L (.emptySum Empty _) hL).InsideChain n,
        (sourceParts L _).idTensor n (targetParts L _ hL) (outsideOrder L) (p, h) F = f := by
  classical
  have : ∀ z : MatchedPair L.positions, Nonempty (FactorGen n (L.marking.kind z.1.1)) :=
    fun z => nonempty_factorGen hn _
  simp only [DividedDiagram.idTensor_eq_iff]
  rw [isOutsideLinear_iff (.emptySum Empty _) hL]
  constructor
  · intro h
    obtain ⟨F, hF⟩ := h.exists_inside (isOrder_outsideOrder L) fun x => x.elim
    exact ⟨F, hF, fun G hG => DividedDiagram.inside_unique hG hF⟩
  · rintro ⟨F, hF, -⟩
    exact DividedDiagram.isOutsideLinear_of_inside (isOrder_outsideOrder L) hF

/-- The marks outside the disc, in both diagrams. -/
abbrev OutsideMark (L : DiscMatching Z Z') : Type :=
  {z : MatchedPair L.marks // AreOutside L z.1.1 z.1.2}

/-- The marks on the boundary of the disc, in both diagrams. -/
abbrev BoundaryMark (L : DiscMatching Z Z') : Type :=
  {z : MatchedPair L.marks // ¬AreOutside L z.1.1 z.1.2}

open Classical in
/-- The matched marks are outside the disc or on its boundary. -/
def outsideEquiv (L : DiscMatching Z Z') : OutsideMark L ⊕ BoundaryMark L ≃ MatchedPair L.marks :=
  Equiv.sumCompl _

/-- A map between the complexes of two marked link diagrams is linear over the outside of a disc and
brings in no mark outside if and only if it is the identity of the part outside tensored with a map
of the parts inside, linear over the polynomials in the marks on the boundary. -/
theorem isOutsideIdentity_iff_existsUnique (hn : 0 < n) :
    IsOutsideIdentity L n p h f ↔
      ∃! F : (sourceParts L (outsideEquiv L)).InsideChain n →ₗ[MvPolynomial (BoundaryMark L) ℚ]
          (targetParts L (outsideEquiv L) hL).InsideChain n,
        (sourceParts L _).idTensor n (targetParts L _ hL) (outsideOrder L) (p, h) F = f := by
  classical
  have : ∀ z : MatchedPair L.positions, Nonempty (FactorGen n (L.marking.kind z.1.1)) :=
    fun z => nonempty_factorGen hn _
  simp only [DividedDiagram.idTensor_eq_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨F, hF⟩ := ((isOutsideLinear_iff (outsideEquiv L) hL).1 h₁).exists_inside
      (isOrder_outsideOrder L) fun x v hv => h₂ _ _ x.2 v hv
    exact ⟨F, hF, fun G hG => DividedDiagram.inside_unique hG hF⟩
  · rintro ⟨F, hF, -⟩
    exact ⟨(isOutsideLinear_iff _ hL).2 (DividedDiagram.isOutsideLinear_of_inside
      (isOrder_outsideOrder L) hF), fun x x' hx v hv =>
        DividedDiagram.notMem_vars_of_inside hF ⟨⟨(x, x'), hx.1⟩, hx⟩ (v := v) hv⟩

end matching

end Supplements
