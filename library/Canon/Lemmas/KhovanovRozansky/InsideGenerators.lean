import Canon.Lemmas.KhovanovRozansky.InsideComplex

/-!
# Generators of the part inside a disc

A marked link diagram is in two parts, outside and inside a disc, and a chain of the part inside is
one of the diagram, with `1` in the tensor factors outside.  This takes the exchanges of basis
elements inside to those of the diagram, and a map that is the identity outside tensored with a map
inside to the latter.  Conversely, a map that commutes with the outside and keeps the chains with
`1` outside is the identity outside tensored with a map inside.

## Main definitions

* `Supplements.DividedDiagram.extend`: a chain inside as one of the diagram.
* `Supplements.DividedDiagram.arcInside`: putting in the odd generator of an arc inside.

## Main results

* `Supplements.DividedDiagram.IsOutsideLinear.exists_idTensor`: the maps that are the identity
  outside tensored with a map inside.
-/

noncomputable section

open KhovanovRozansky LinkMarking FurtherTheorems.TangleCobordism MvPolynomial TensorProduct
open MatrixFactorization (paritySign paritySign_mul_self)

namespace Supplements

variable {Z Z' : Σ P : Diagram.PD, P.Orientation} {n : ℕ}

/-- The basis element `1` of a tensor factor: that of the oriented resolution at a crossing, `1` on
an arc or a circle. -/
def oneGen (hn : 0 < n) : ∀ k, FactorGen n k
  | .inl _ => (false, .inl 0)
  | .inr (.inl _) => (0 : Fin 2)
  | .inr (.inr _) => (⟨0, hn⟩ : Fin n)

theorem bidegree_oneGen (hn : 0 < n) : ∀ {k : Bool ⊕ (Unit ⊕ Unit)}, k ≠ .inr (.inr ()) →
    bidegree n k (oneGen hn k) = 0
  | .inl s, _ => by cases s <;> rfl
  | .inr (.inl _), _ => rfl
  | .inr (.inr _), h => absurd rfl h

theorem cast_oneGen (hn : 0 < n) {k k' : Bool ⊕ (Unit ⊕ Unit)} (e : k = k') :
    Equiv.cast (congrArg (FactorGen n) e) (oneGen hn k) = oneGen hn k' := by
  subst e
  rfl

namespace DividedDiagram

variable {m : LinkMarking Z} {P B O I Q : Type} {kind : P → Bool ⊕ (Unit ⊕ Unit)}
  (D : DividedDiagram m kind B O I Q)

section replace

variable [Fintype Q] [DecidableEq Q]

open Classical in
/-- The map that takes the basis element `a` of the factor `q` inside to `b` and the others to zero,
tensored with the identities of the other factors inside. -/
def replaceInside (q : Q) (a b : FactorGen n (m.kind (D.factor (.inl q)))) :
    D.InsideChain n →ₗ[MvPolynomial I (MvPolynomial B ℚ)] D.InsideChain n :=
  Finsupp.linearCombination _ fun i =>
    if i q = a then
      paritySign (koszul (bidegree n _ a + bidegree n _ b)
          (∑ r, D.order (.inl r) (.inl q) • bidegree n _ (i r))) •
        Finsupp.single (Function.update i q b) 1
    else 0

open Classical in
theorem replaceInside_apply (q : Q) (a b : FactorGen n (m.kind (D.factor (.inl q))))
    (v : D.InsideChain n) (i : D.InsideIndex n) :
    D.replaceInside q a b v i = if i q = b then
      paritySign (koszul (bidegree n _ a + bidegree n _ b)
          (∑ r, D.order (.inl r) (.inl q) • bidegree n _ (i r))) •
        v (Function.update i q a) else 0 := by
  have hu : ∀ (i : D.InsideIndex n) (c : FactorGen n (m.kind (D.factor (.inl q)))),
      ∑ r, D.order (.inl r) (.inl q) • bidegree n _ (Function.update i q c r) =
        ∑ r, D.order (.inl r) (.inl q) • bidegree n _ (i r) := fun i c => by
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : r = q
    · subst h
      rw [D.isOrder_order.self, zero_smul, zero_smul]
    · rw [Function.update_of_ne h]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, Finsupp.add_apply, hv, hw]
    split_ifs
    · rw [Finsupp.add_apply, smul_add]
    · rw [add_zero]
  | single k p =>
    rw [replaceInside, Finsupp.linearCombination_single]
    by_cases hi : i q = b
    · rw [if_pos hi]
      by_cases hk : k = Function.update i q a
      · subst hk
        rw [if_pos (Function.update_self ..), Finsupp.smul_apply, Finsupp.smul_apply, hu,
          Function.update_idem, ← hi, Function.update_eq_self, Finsupp.single_eq_same,
          Finsupp.single_eq_same, smul_comm, smul_eq_mul, mul_one]
      · rw [Finsupp.single_eq_of_ne' hk, smul_zero]
        split_ifs with hk'
        · rw [Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero, smul_zero]
          rintro rfl
          exact hk (by rw [Function.update_idem, ← hk', Function.update_eq_self])
        · rw [smul_zero, Finsupp.zero_apply]
    · rw [if_neg hi]
      split_ifs with hk'
      · rw [Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero, smul_zero]
        rintro rfl
        exact hi (Function.update_self ..)
      · rw [smul_zero, Finsupp.zero_apply]

end replace

section tensor

variable [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] {t : P → P → ZMod 2}

/-- An exchange of basis elements inside. -/
theorem replaceGen_tensorEquiv_inside (ht : IsOrder t) (q : Q)
    (a b : FactorGen n (m.kind (D.factor (.inl q)))) (o : ∀ z, FactorGen n (kind z))
    (c : MvPolynomial O (MvPolynomial B ℚ)) (v : D.InsideChain n) :
    m.replaceGen n (D.factor (.inl q)) a b (D.tensorEquiv n t (Finsupp.single o c ⊗ₜ v)) =
      paritySign (koszul (bidegree n _ a + bidegree n _ b) (∑ z, bidegree n _ (o z))) •
        D.tensorEquiv n t (Finsupp.single o c ⊗ₜ D.replaceInside q a b v) := by
  refine Finsupp.ext fun γ => D.eq_of_sign_smul_eq n t γ ?_
  have hn : ∑ r, D.newOrder t r (.inl q) • bidegree n _ (γ (D.factor r)) =
      ∑ r, D.order (.inl r) (.inl q) • bidegree n _ ((D.indexEquiv n γ).2 r) +
        ∑ z, bidegree n _ ((D.indexEquiv n γ).1 z) := by
    rw [Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun z _ => ?_)
    rw [indexEquiv_fst, bidegree_genEquiv]
    exact one_smul _ _
  rw [D.sign_smul_replaceGen n ht, Finsupp.smul_apply, tensorEquiv_tmul_apply,
    smul_comm (D.sign n t γ), sign_smul_sign_smul, tensorEquiv_tmul_apply, sign_smul_sign_smul,
    indexEquiv_update_inl, hn, replaceInside_apply]
  by_cases ho : (D.indexEquiv n γ).1 = o
  swap
  · rw [Finsupp.single_eq_of_ne ho, zero_tmul, map_zero, smul_zero, zero_tmul, map_zero, smul_zero,
      ite_self]
  rw [ho]
  dsimp only
  have hγ : γ (D.factor (.inl q)) = (D.indexEquiv n γ).2 q := rfl
  rw [hγ]
  split_ifs with h
  · have hz : ∀ (k : ℤ) x w, D.polynomialEquiv (x ⊗ₜ (k • w)) = k • D.polynomialEquiv (x ⊗ₜ w) :=
      fun k x w => map_zsmul (D.polynomialEquiv.toAddEquiv.toAddMonoidHom.comp
        (TensorProduct.mk (MvPolynomial B ℚ) _ _ x).toAddMonoidHom) k w
    rw [koszul_add_right, DiscMatching.paritySign_add, mul_comm, mul_smul, hz]
  · rw [tmul_zero, map_zero, smul_zero]

end tensor

section one

/-- The element `1` of the chains inside. -/
def one (hn : 0 < n) : D.InsideChain n :=
  Finsupp.single (fun _ => oneGen hn _) 1

variable [Fintype P] [Fintype Q]

/-- A chain inside as one of the diagram, with `1` in the factors outside. -/
def extend (hn : 0 < n) (t : P → P → ZMod 2) : D.InsideChain n →ₗ[ℚ] m.Chain n :=
  (D.tensorEquiv n t).toLinearMap ∘ₗ
    (TensorProduct.mk (MvPolynomial B ℚ) (OutsideChain kind B O n) (D.InsideChain n)
      (Finsupp.single (fun z => oneGen hn (kind z)) 1)).restrictScalars ℚ

variable {D} {hn : 0 < n} {t : P → P → ZMod 2}

theorem extend_apply (v : D.InsideChain n) : D.extend hn t v =
    D.tensorEquiv n t (Finsupp.single (fun z => oneGen hn (kind z)) 1 ⊗ₜ v) := rfl

theorem extend_injective : Function.Injective (D.extend hn t) := fun v w h => by
  rw [extend_apply, extend_apply, EmbeddingLike.apply_eq_iff_eq] at h
  rw [← D.partAt_single_one_tmul (fun z => oneGen hn (kind z)) v, h, partAt_single_one_tmul]

theorem extend_smul (p : MvPolynomial I (MvPolynomial B ℚ)) (v : D.InsideChain n) :
    D.extend hn t (p • v) = D.polynomialEquiv (1 ⊗ₜ p) • D.extend hn t v := by
  refine Finsupp.ext fun γ => ?_
  rw [Finsupp.smul_apply, extend_apply, extend_apply, tensorEquiv_tmul_apply,
    tensorEquiv_tmul_apply, smul_comm, smul_eq_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, Finsupp.smul_apply, smul_eq_mul]

theorem extend_one (hm : ∀ r, m.kind r ≠ .inr (.inr ())) :
    D.extend hn t (D.one hn) = Finsupp.single (fun r => oneGen hn (m.kind r)) 1 := by
  have hγ : D.indexEquiv n (fun r => oneGen hn (m.kind r)) =
      (fun z => oneGen hn (kind z), fun _ => oneGen hn _) :=
    Prod.ext (funext fun z => cast_oneGen hn (D.kind_factor z)) rfl
  refine Finsupp.ext fun γ => ?_
  rw [extend_apply, tensorEquiv_tmul_apply]
  by_cases h : γ = fun r => oneGen hn (m.kind r)
  · subst h
    have hs : D.sign n t (fun r => oneGen hn (m.kind r)) = 1 := by
      rw [sign, shuffleSign]
      simp only [bidegree_oneGen hn (hm _)]
      simp [koszul, paritySign]
    rw [hs, hγ, one, Finsupp.single_eq_same, Finsupp.single_eq_same, Finsupp.single_eq_same,
      one_smul]
    exact map_one _
  · rw [Finsupp.single_eq_of_ne h]
    by_cases h₁ : (D.indexEquiv n γ).1 = fun z => oneGen hn (kind z)
    · rw [one, Finsupp.single_eq_of_ne (a := fun _ => oneGen hn _) fun h₂ =>
        h ((D.indexEquiv n).injective ((Prod.ext h₁ h₂).trans hγ.symm)), tmul_zero, map_zero,
        smul_zero]
    · rw [Finsupp.single_eq_of_ne h₁, zero_tmul, map_zero, smul_zero]

theorem sum_bidegree_oneGen (hk : ∀ z, kind z ≠ .inr (.inr ())) :
    ∑ z, bidegree n (kind z) (oneGen hn (kind z)) = 0 :=
  Finset.sum_eq_zero fun z _ => bidegree_oneGen hn (hk z)

theorem replaceGen_extend [DecidableEq P] [DecidableEq Q] (ht : IsOrder t)
    (hk : ∀ z, kind z ≠ .inr (.inr ())) (q : Q) (a b : FactorGen n (m.kind (D.factor (.inl q))))
    (v : D.InsideChain n) : m.replaceGen n (D.factor (.inl q)) a b (D.extend hn t v) =
      D.extend hn t (D.replaceInside q a b v) := by
  rw [extend_apply, replaceGen_tensorEquiv_inside D ht, sum_bidegree_oneGen hk]
  simp [koszul, paritySign, extend_apply]

variable {m' : LinkMarking Z'} {I' Q' : Type} [Fintype Q'] {D' : DividedDiagram m' kind B O I' Q'}
  {p : ZMod 2 × ZMod 2} {f : m.Chain n →ₗ[ℚ] m'.Chain n}

theorem idTensor_extend (hk : ∀ z, kind z ≠ .inr (.inr ()))
    (F : D.InsideChain n →ₗ[MvPolynomial B ℚ] D'.InsideChain n) (v : D.InsideChain n) :
    D.idTensor n D' t p F (D.extend hn t v) = D'.extend hn t (F v) := by
  rw [extend_apply, idTensor_tensorEquiv, sum_bidegree_oneGen hk]
  simp [koszul, paritySign, extend_apply]

/-- A map that commutes with the outside is the identity outside tensored with a map inside if it
keeps the chains with `1` outside. -/
theorem IsOutsideLinear.exists_idTensor [DecidableEq P] [DecidableEq Q] [DecidableEq Q']
    (hf : D.IsOutsideLinear n D' p f) (ht : IsOrder t)
    (h : ∀ i d, f (D.extend hn t (Finsupp.single i (monomial d 1))) ∈
      LinearMap.range (D'.extend hn t)) :
    ∃ F : D.InsideChain n →ₗ[MvPolynomial B ℚ] D'.InsideChain n, D.idTensor n D' t p F = f := by
  let e : OutsideChain kind B O n := Finsupp.single (fun z => oneGen hn (kind z)) 1
  let N : Submodule (MvPolynomial B ℚ) (D.InsideChain n) :=
    (LinearMap.range (TensorProduct.mk (MvPolynomial B ℚ) _ (D'.InsideChain n) e)).comap
      ((hf.transfer t).restrictScalars (MvPolynomial B ℚ) ∘ₗ TensorProduct.mk _ _ _ e)
  have hN : ∀ v, v ∈ N ↔ f (D.extend hn t v) ∈ LinearMap.range (D'.extend hn t) := fun v => by
    exact exists_congr fun u => (D'.tensorEquiv n t).toEquiv.eq_symm_apply
  have htop : ∀ v, v ∈ N := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => exact N.zero_mem
    | add v w hv hw => exact N.add_mem hv hw
    | single i q =>
      induction q using MvPolynomial.induction_on' with
      | monomial d b =>
        have : (Finsupp.single i (monomial d b) : D.InsideChain n) =
            b • Finsupp.single i (monomial d 1) := by
          rw [Finsupp.smul_single, smul_monomial, smul_eq_mul, mul_one]
        exact this ▸ N.smul_mem b ((hN _).2 (h i d))
      | add q q' hq hq' => exact Finsupp.single_add i q q' ▸ N.add_mem hq hq'
  obtain ⟨F, hF⟩ := hf.exists_inside_of_forall ht (fun z => oneGen hn (kind z)) fun v =>
    (hN v).1 (htop v)
  exact ⟨F, idTensor_eq_iff.2 hF⟩

omit [Fintype P] [Fintype Q] in
/-- Polynomials in the marks on the boundary. -/
theorem polynomialEquiv_one_tmul_C (r : MvPolynomial B ℚ) :
    D.polynomialEquiv (1 ⊗ₜ C r) = rename (fun b => D.mark (.inr (.inr b))) r := by
  refine AlgHom.congr_fun (φ₁ := (D.polynomialEquiv.toAlgHom.comp
    (Algebra.TensorProduct.includeRight.restrictScalars ℚ)).comp
      (IsScalarTower.toAlgHom ℚ (MvPolynomial B ℚ) (MvPolynomial I (MvPolynomial B ℚ))))
    (φ₂ := rename _) (algHom_ext fun b => ?_) r
  rw [rename_X]
  exact D.polynomialEquiv_one_tmul_C_X b

theorem extend_boundary_smul (r : MvPolynomial B ℚ) (v : D.InsideChain n) :
    D.extend hn t (r • v) = rename (fun b => D.mark (.inr (.inr b))) r • D.extend hn t v := by
  rw [← algebraMap_smul (MvPolynomial I (MvPolynomial B ℚ)) r v, extend_smul,
    MvPolynomial.algebraMap_eq, polynomialEquiv_one_tmul_C]

/-- The value of a map inside, read outside. -/
theorem apply_eq_iff (hk : ∀ z, kind z ≠ .inr (.inr ()))
    {F : D.InsideChain n →ₗ[MvPolynomial B ℚ] D'.InsideChain n} (hF : D.idTensor n D' t p F = f)
    {v : D.InsideChain n} {w : D'.InsideChain n} :
    F v = w ↔ f (D.extend hn t v) = D'.extend hn t w := by
  rw [← hF, idTensor_extend hk, extend_injective.eq_iff]

end one

section arcs

variable [Fintype Q] [DecidableEq Q]

/-- Putting in the odd generator of an arc inside in place of `1`, from the left. -/
def arcInside (q : Q) (h : m.kind (D.factor (.inl q)) = .inr (.inl ())) :
    D.InsideChain n →ₗ[MvPolynomial I (MvPolynomial B ℚ)] D.InsideChain n :=
  D.replaceInside q ((Equiv.cast (congrArg (FactorGen n) h)).symm (0 : Fin 2))
    ((Equiv.cast (congrArg (FactorGen n) h)).symm (1 : Fin 2))

theorem extend_arcInside [Fintype P] [DecidableEq P] {hn : 0 < n} {t : P → P → ZMod 2}
    (ht : IsOrder t) (hk : ∀ z, kind z ≠ .inr (.inr ())) {q : Q} {j : Fin m.linkArcs.length}
    (hj : D.factor (.inl q) = .inr (.inl j)) (h : m.kind (D.factor (.inl q)) = .inr (.inl ()))
    (v : D.InsideChain n) :
    D.extend hn t (D.arcInside q h v) = m.arcUp n j (D.extend hn t v) := by
  have key : ∀ (r : m.Position) (_ : r = .inr (.inl j)) (e : m.kind r = .inr (.inl ())),
      m.replaceGen n r ((Equiv.cast (congrArg (FactorGen n) e)).symm (0 : Fin 2))
        ((Equiv.cast (congrArg (FactorGen n) e)).symm (1 : Fin 2)) = m.arcUp n j := by
    rintro _ rfl e
    rfl
  rw [← key _ hj h, replaceGen_extend ht hk, arcInside]

/-- A basis element has `1` at an arc or is, up to sign, the odd generator of the arc times the one
with `1` there. -/
theorem single_eq_or_eq_arcInside (hn : 0 < n) {q : Q}
    (h : m.kind (D.factor (.inl q)) = .inr (.inl ())) (i : D.InsideIndex n)
    (p : MvPolynomial I (MvPolynomial B ℚ)) :
    (Finsupp.single i p : D.InsideChain n) =
        Finsupp.single (Function.update i q (oneGen hn _)) p ∨
      ∃ z, Finsupp.single i p = paritySign z •
        D.arcInside q h (Finsupp.single (Function.update i q (oneGen hn _)) p) := by
  have hg : oneGen hn (m.kind (D.factor (.inl q))) =
      (Equiv.cast (congrArg (FactorGen n) h)).symm (0 : Fin 2) :=
    (Equiv.eq_symm_apply _).2 (cast_oneGen hn h)
  rcases (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide)
    (Equiv.cast (congrArg (FactorGen n) h) (i q)) with e | e
  · left
    rw [hg, ← e, Equiv.symm_apply_apply, Function.update_eq_self]
  · right
    rw [arcInside, hg, replaceInside, Finsupp.linearCombination_single,
      if_pos (Function.update_self ..), Function.update_idem, ← e, Equiv.symm_apply_apply,
      Function.update_eq_self, smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact ⟨_, by rw [smul_smul, paritySign_mul_self, one_smul]⟩

/-- With two arcs inside and nothing else, a subspace contains all basis elements if it contains `1`
and the products of `1` with the odd generators of the arcs. -/
theorem single_mem_of_twoArcs {N : Submodule ℚ (D.InsideChain n)} {hn : 0 < n} {q₁ q₂ : Q}
    (e₁ : m.kind (D.factor (.inl q₁)) = .inr (.inl ()))
    (e₂ : m.kind (D.factor (.inl q₂)) = .inr (.inl ())) (hq : ∀ q, q = q₁ ∨ q = q₂)
    (h₀ : D.one hn ∈ N) (h₁ : D.arcInside q₁ e₁ (D.one hn) ∈ N)
    (h₂ : D.arcInside q₂ e₂ (D.one hn) ∈ N)
    (h₁₂ : D.arcInside q₂ e₂ (D.arcInside q₁ e₁ (D.one hn)) ∈ N) (i : D.InsideIndex n) :
    Finsupp.single i 1 ∈ N := by
  have hi : Function.update (Function.update i q₂ (oneGen hn _)) q₁ (oneGen hn _) =
      fun _ => oneGen hn _ :=
    Function.update_eq_iff.2 ⟨rfl, fun q h => (hq q).resolve_left h ▸ Function.update_self ..⟩
  rcases D.single_eq_or_eq_arcInside hn e₂ i 1 with h | ⟨z, h⟩ <;>
  rcases D.single_eq_or_eq_arcInside hn e₁ (Function.update i q₂ (oneGen hn _)) 1
    with h' | ⟨z', h'⟩ <;> rw [h, h', hi]
  · exact h₀
  · exact N.smul_of_tower_mem _ h₁
  · exact N.smul_of_tower_mem _ h₂
  · rw [LinearMap.map_smul_of_tower]
    exact N.smul_of_tower_mem _ (N.smul_of_tower_mem _ h₁₂)

/-- The chain with the coefficients `v` at `1`, `a₂ a₁`, `a₁` and `a₂`, for the odd generators `a₁`
and `a₂` of two arcs inside and four marks `x` on the boundary. -/
def twoArcs (hn : 0 < n)
    (a₁ a₂ : D.InsideChain n →ₗ[MvPolynomial I (MvPolynomial B ℚ)] D.InsideChain n) (x : Fin 4 → B)
    (v : Fin 2 ⊕ Fin 2 → MvPolynomial (Fin 4) ℚ) : D.InsideChain n :=
  rename x (v (.inl 0)) • D.one hn + rename x (v (.inl 1)) • a₂ (a₁ (D.one hn)) +
    (rename x (v (.inr 0)) • a₁ (D.one hn) + rename x (v (.inr 1)) • a₂ (D.one hn))

end arcs

end DividedDiagram

end Supplements
