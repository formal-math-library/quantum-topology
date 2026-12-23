import Canon.Lemmas.KhovanovRozansky.InsideTensor
import Canon.Lemmas.KhovanovRozansky.MatchedMaps

/-!
# The complex of the part inside a disc

Two marked link diagrams are one outside a disc.  The part of each inside the disc has a complex of
matrix factorizations of its own: the tensor product of the factors inside, over the polynomials in
the marks inside and on the boundary.  The maps of the complexes of the diagrams that are local to
the disc are those of the form `1 ⊗ F`, where `1` is the identity of the part outside and `F` a
morphism of the complexes of the parts inside.

## Main definitions

* `Supplements.DividedDiagram.factorDifferential`,
  `Supplements.DividedDiagram.edgeDifferential`: the differentials of the part inside.
* `Supplements.DividedDiagram.HasTridegree`: its degrees.
* `Supplements.DividedDiagram.IsChainMapWith`: the morphisms of the parts inside.

## Main results

* `Supplements.isChainMapWith_idTensor_iff`: `1 ⊗ F` is a morphism if and only if `F` is one.
* `KhovanovRozansky.DiscMatching.isLocalMorphism_iff_existsUnique`: the maps local to a disc are
  those of the form `1 ⊗ F`.
-/

noncomputable section

open KhovanovRozansky LinkMarking FurtherTheorems.TangleCobordism MvPolynomial TensorProduct
open MatrixFactorization (paritySign paritySign_add_one paritySign_mul_self)

namespace Supplements.DividedDiagram

variable {Z : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking Z} {P B O I Q : Type}
  {kind : P → Bool ⊕ (Unit ⊕ Unit)} (D : DividedDiagram m kind B O I Q) (n : ℕ)

/-- A mark in the polynomials of the part inside, where the marks outside are zero. -/
def insideMark (x : m.MarkVar) : MvPolynomial I (MvPolynomial B ℚ) :=
  Sum.elim X (Sum.elim (fun _ => 0) fun b => C (X b)) (D.mark.symm x)

theorem polynomialEquiv_one_tmul_insideMark {x : m.MarkVar}
    (hx : ∀ o, D.mark (.inr (.inl o)) ≠ x) : D.polynomialEquiv (1 ⊗ₜ D.insideMark x) = X x := by
  obtain ⟨i | o | b, rfl⟩ := D.mark.surjective x
  · rw [insideMark, Equiv.symm_apply_apply]
    exact D.polynomialEquiv_one_tmul_X i
  · exact absurd rfl (hx o)
  · rw [insideMark, Equiv.symm_apply_apply]
    exact D.polynomialEquiv_one_tmul_C_X b

/-- The entries of the matrices of a factor without ends outside come from the inside. -/
theorem polynomialEquiv_one_tmul_matrix {Φ : KindMatrix n} {δ : ZMod 2 × ZMod 2}
    (hΦ : IsNatural Φ δ) {l : List m.MarkVar} (hl : ∀ o, D.mark (.inr (.inl o)) ∉ l)
    (k : Bool ⊕ (Unit ⊕ Unit)) (a b : FactorGen n k) :
    D.polynomialEquiv (1 ⊗ₜ Φ k (fun i => aeval D.insideMark (endValues l i)) a b) =
      Φ k (endValues l) a b := by
  let g : MvPolynomial I (MvPolynomial B ℚ) →ₐ[ℚ] MvPolynomial m.MarkVar ℚ :=
    D.polynomialEquiv.toAlgHom.comp (Algebra.TensorProduct.includeRight.restrictScalars ℚ)
  refine (hΦ.map g.toRingHom k _ a b).symm.trans ?_
  congr 1
  funext i
  rw [← l.attach_map_subtype_val, endValues_map]
  refine AlgHom.congr_fun (φ₁ := (g.comp (aeval D.insideMark)).comp (rename _))
    (φ₂ := rename _) (algHom_ext fun x => ?_) (endValues l.attach i)
  rw [rename_X]
  refine Eq.trans ?_ (D.polynomialEquiv_one_tmul_insideMark fun o e => hl o (e ▸ x.2))
  change g (aeval D.insideMark (rename _ (X x))) = _
  rw [rename_X, aeval_X]
  rfl

variable [Fintype Q] [DecidableEq Q]

/-- The map of the chains of the part inside that matrices give in its tensor factors, with the
Koszul signs of a map of bidegree `δ`. -/
def insideMap (Φ : KindMatrix n) (δ : ZMod 2 × ZMod 2) :
    D.InsideChain n →ₗ[MvPolynomial B ℚ] D.InsideChain n :=
  ((Finsupp.linearEquivFunOnFinite _ _ _).symm.toLinearMap ∘ₗ
    changeOne (passingSign (fun s r => D.order (.inl s) (.inl r))
        (fun q => bidegree n (m.kind (D.factor (.inl q)))) δ)
      (fun q => Φ (m.kind (D.factor (.inl q))) fun i =>
        aeval D.insideMark (endValues (m.ends (D.factor (.inl q))) i)) ∘ₗ
    (Finsupp.linearEquivFunOnFinite (MvPolynomial I (MvPolynomial B ℚ)) _ _).toLinearMap
    ).restrictScalars (MvPolynomial B ℚ)

theorem insideMap_apply (Φ : KindMatrix n) (δ : ZMod 2 × ZMod 2) (v : D.InsideChain n)
    (i : D.InsideIndex n) :
    D.insideMap n Φ δ v i = ∑ q, passingSign (fun s r => D.order (.inl s) (.inl r))
        (fun q => bidegree n (m.kind (D.factor (.inl q)))) δ q i •
      ∑ h, Φ (m.kind (D.factor (.inl q))) (fun i =>
        aeval D.insideMark (endValues (m.ends (D.factor (.inl q))) i)) (i q) h •
          v (Function.update i q h) := rfl

omit [Fintype Q] in
theorem indexEquiv_update_inl (γ : m.Index n) (q : Q)
    (a : FactorGen n (m.kind (D.factor (.inl q)))) :
    D.indexEquiv n (Function.update γ (D.factor (.inl q)) a) =
      ((D.indexEquiv n γ).1, Function.update (D.indexEquiv n γ).2 q a) := by
  refine Prod.ext (funext fun y => ?_) (funext fun r => ?_)
  · rw [indexEquiv_fst, indexEquiv_fst,
      Function.update_of_ne fun e => by simpa using D.factor.injective e]
  · change Function.update γ (D.factor (.inl q)) a (D.factor (.inl r)) =
      Function.update (D.indexEquiv n γ).2 q a r
    by_cases h : r = q
    · subst h
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h,
        Function.update_of_ne fun e => h (Sum.inl_injective (D.factor.injective e))]
      rfl

variable {n} [Fintype P] [DecidableEq P] {t : P → P → ZMod 2} {Φ : KindMatrix n}
  {δ : ZMod 2 × ZMod 2}

/-- After moving the factors outside to the front, the matrices of a factor have the sign of passing
the factors before in the new order. -/
theorem sign_smul_matrixMap (hΦ : IsNatural Φ δ) (ht : IsOrder t) (s : Q ⊕ P) (v : m.Chain n)
    (γ : m.Index n) :
    D.sign n t γ • matrixMap Φ m (D.factor s) v γ =
      paritySign (koszul δ (∑ r, D.newOrder t r s • bidegree n _ (γ (D.factor r)))) •
        ∑ x, Φ (m.kind (D.factor s)) (endValues (m.ends (D.factor s))) (γ (D.factor s)) x •
          D.sign n t (Function.update γ (D.factor s) x) • v (Function.update γ (D.factor s) x) := by
  rw [matrixMap_apply, Finsupp.finsetSum_apply, Finset.smul_sum]
  refine (Finset.sum_eq_single (γ (D.factor s)) (fun y _ hy => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  · rw [Finsupp.finsetSum_apply, Finset.smul_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Finsupp.smul_apply, smul_comm, sign_smul_replaceGen D n ht, if_neg (Ne.symm hy), smul_zero]
  · rw [Finsupp.finsetSum_apply, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finsupp.smul_apply, smul_comm, sign_smul_replaceGen D n ht, if_pos rfl]
    by_cases h : Φ (m.kind (D.factor s)) (endValues (m.ends (D.factor s))) (γ (D.factor s)) x = 0
    · rw [h, zero_smul, zero_smul, smul_zero]
    · rw [smul_comm, add_comm (bidegree n _ x), hΦ.bidegree_add _ _ _ _ h]

/-- The matrices of the factors inside act on the part inside, and pass the part outside with its
Koszul sign. -/
theorem sum_matrixMap_tensorEquiv (hΦ : IsNatural Φ δ) (ht : IsOrder t)
    (hD : ∀ q o, D.mark (.inr (.inl o)) ∉ m.ends (D.factor (.inl q)))
    (o : ∀ z, FactorGen n (kind z)) (c : MvPolynomial O (MvPolynomial B ℚ)) (v : D.InsideChain n) :
    (∑ q, matrixMap Φ m (D.factor (.inl q))) (D.tensorEquiv n t (Finsupp.single o c ⊗ₜ v)) =
      paritySign (koszul δ (∑ z, bidegree n _ (o z))) •
        D.tensorEquiv n t (Finsupp.single o c ⊗ₜ D.insideMap n Φ δ v) := by
  refine Finsupp.ext fun γ => D.eq_of_sign_smul_eq n t γ ?_
  rw [LinearMap.sum_apply, Finsupp.finsetSum_apply, Finset.smul_sum, Finsupp.smul_apply,
    tensorEquiv_tmul_apply, smul_comm, sign_smul_sign_smul, insideMap_apply]
  simp only [D.sign_smul_matrixMap hΦ ht, tensorEquiv_tmul_apply, sign_smul_sign_smul,
    indexEquiv_update_inl]
  by_cases h : (D.indexEquiv n γ).1 = o
  swap
  · simp only [Finsupp.single_eq_of_ne h, zero_tmul, map_zero, smul_zero, Finset.sum_const_zero]
  subst h
  have hn : ∀ q, ∑ r, D.newOrder t r (.inl q) • bidegree n _ (γ (D.factor r)) =
      ∑ r, D.order (.inl r) (.inl q) • bidegree n _ ((D.indexEquiv n γ).2 r) +
        ∑ z, bidegree n _ ((D.indexEquiv n γ).1 z) := fun q => by
    rw [Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun z _ => ?_)
    rw [indexEquiv_fst, bidegree_genEquiv]
    exact one_smul _ _
  simp only [Finsupp.single_eq_same, hn, koszul_add_right, DiscMatching.paritySign_add]
  let g : MvPolynomial I (MvPolynomial B ℚ) →+ MvPolynomial m.MarkVar ℚ :=
    D.polynomialEquiv.toAddEquiv.toAddMonoidHom.comp
      (TensorProduct.mk (MvPolynomial B ℚ) _ _ c).toAddMonoidHom
  have hg : ∀ p w, g (p • w) = D.polynomialEquiv (1 ⊗ₜ p) • g w := fun p w => by
    have h := map_mul D.polynomialEquiv (1 ⊗ₜ p) (c ⊗ₜ w)
    rwa [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h
  refine Eq.trans ?_ (congrArg _ (map_sum g _ _).symm)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_zsmul, map_sum, mul_comm, mul_smul]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun x _ => ?_))
  rw [hg, D.polynomialEquiv_one_tmul_matrix n hΦ (hD q)]
  rfl

/-- The matrices of the factors inside give the identity outside tensored with their map inside. -/
theorem sum_matrixMap_inl (hΦ : IsNatural Φ δ) (ht : IsOrder t)
    (hD : ∀ q o, D.mark (.inr (.inl o)) ∉ m.ends (D.factor (.inl q))) :
    ∑ q, matrixMap Φ m (D.factor (.inl q)) =
      D.idTensor n D t δ (D.insideMap n Φ δ) := by
  refine (idTensor_eq_iff.2 fun o c v => ?_).symm
  rw [sum_matrixMap_tensorEquiv D hΦ ht hD]

end Supplements.DividedDiagram

namespace Supplements.DividedDiagram

variable {Z Z' Z'' : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking Z} {m' : LinkMarking Z'}
  {m'' : LinkMarking Z''} {P B O I I' I'' Q Q' Q'' : Type} {kind : P → Bool ⊕ (Unit ⊕ Unit)}
  {D : DividedDiagram m kind B O I Q} {D' : DividedDiagram m' kind B O I' Q'}
  {D'' : DividedDiagram m'' kind B O I'' Q''} {n : ℕ} [Fintype P] [Fintype Q] [Fintype Q']
  [Fintype Q''] {t : P → P → ZMod 2} {p p' : ZMod 2 × ZMod 2}

theorem idTensor_comp (F : D.InsideChain n →ₗ[MvPolynomial B ℚ] D'.InsideChain n)
    (G : D'.InsideChain n →ₗ[MvPolynomial B ℚ] D''.InsideChain n) :
    D'.idTensor n D'' t p' G ∘ₗ D.idTensor n D' t p F = D.idTensor n D'' t (p' + p) (G ∘ₗ F) := by
  refine (idTensor_eq_iff.2 fun o c v => ?_).symm
  rw [LinearMap.comp_apply, idTensor_tensorEquiv, map_zsmul, idTensor_tensorEquiv, smul_smul,
    koszul_add_left, DiscMatching.paritySign_add, mul_comm, LinearMap.comp_apply]

theorem idTensor_add (F G : D.InsideChain n →ₗ[MvPolynomial B ℚ] D'.InsideChain n) :
    D.idTensor n D' t p (F + G) = D.idTensor n D' t p F + D.idTensor n D' t p G := by
  refine idTensor_eq_iff.2 fun o c v => ?_
  rw [LinearMap.add_apply, idTensor_tensorEquiv, idTensor_tensorEquiv, ← smul_add, ← map_add,
    ← tmul_add, LinearMap.add_apply]

theorem idTensor_zsmul (k : ℤ) (F : D.InsideChain n →ₗ[MvPolynomial B ℚ] D'.InsideChain n) :
    D.idTensor n D' t p (k • F) = k • D.idTensor n D' t p F := by
  refine idTensor_eq_iff.2 fun o c v => ?_
  rw [LinearMap.smul_apply, idTensor_tensorEquiv, smul_comm, ← tensorEquiv_tmul_zsmul,
    LinearMap.smul_apply]

theorem idTensor_injective [Nonempty (∀ z, FactorGen n (kind z))] :
    Function.Injective (D.idTensor n D' t p) := fun _ _ h =>
  inside_unique (idTensor_eq_iff.1 h) fun o c v => idTensor_tensorEquiv _ o c v

section degrees

variable (D n)

/-- The chain of the part inside lies in parity `ε`, cohomological degree `i` and internal degree
`j`. -/
def HasTridegree (ε : ZMod 2) (i j : ℤ) (v : D.InsideChain n) : Prop :=
  ∀ ι, ∀ a ∈ ((sumAlgEquiv ℚ I B).symm (v ι)).support,
    ∑ q, genParity n _ (ι q) = ε ∧ ∑ q, genHeight n _ (ι q) = i ∧
      ∑ q, genDeg n _ (ι q) + 2 * (a.degree : ℕ) = j

theorem sum_indexEquiv {M : Type} [AddCommMonoid M] (g : ∀ k, FactorGen n k → M) (γ : m.Index n) :
    ∑ r, g (m.kind r) (γ r) =
      ∑ z, g (kind z) ((D.indexEquiv n γ).1 z) + ∑ q, g _ ((D.indexEquiv n γ).2 q) := by
  have hg : ∀ {k k'} (e : k = k') a, g k' (Equiv.cast (congrArg (FactorGen n) e) a) = g k a := by
    rintro k _ rfl a
    rfl
  rw [← D.factor.sum_comp, Fintype.sum_sum_type, add_comm]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun z _ => (hg (D.kind_factor z) _).symm) rfl

theorem hasTridegree_iff {ε : ZMod 2} {i j : ℤ} {v : m.Chain n} :
    m.HasTridegree n ε i j v ↔ ∀ γ, ∀ a ∈ (v γ).support,
      ∑ z, genParity n _ ((D.indexEquiv n γ).1 z) + ∑ q, genParity n _ ((D.indexEquiv n γ).2 q) =
          ε ∧
        ∑ z, genHeight n _ ((D.indexEquiv n γ).1 z) + ∑ q, genHeight n _ ((D.indexEquiv n γ).2 q) =
          i ∧
        ∑ z, genDeg n _ ((D.indexEquiv n γ).1 z) + ∑ q, genDeg n _ ((D.indexEquiv n γ).2 q) +
          2 * (a.degree : ℕ) = j := by
  refine forall_congr' fun γ => forall₂_congr fun a _ => ?_
  obtain ⟨h₁, h₂, h₃⟩ := m.degrees_indexEquiv n γ
  rw [← D.sum_indexEquiv n (genParity n), ← D.sum_indexEquiv n (genHeight n),
    ← D.sum_indexEquiv n (genDeg n), ← h₁, ← h₂, ← h₃]
  exact Iff.rfl

variable {n}

omit [Fintype P] [Fintype Q] in
/-- A monomial in the marks outside. -/
theorem polynomialEquiv_monomial_tmul (u : O →₀ ℕ) (c : MvPolynomial I (MvPolynomial B ℚ)) :
    D.polynomialEquiv (monomial u 1 ⊗ₜ c) =
      monomial (u.mapDomain fun o => D.mark (.inr (.inl o))) 1 *
        rename (fun x : I ⊕ B => D.mark (x.map id .inr)) ((sumAlgEquiv ℚ I B).symm c) := by
  have h : D.polynomialEquiv (monomial u 1 ⊗ₜ 1) =
      monomial (u.mapDomain fun o => D.mark (.inr (.inl o))) 1 := by
    induction u using Finsupp.induction_linear with
    | zero => rw [Finsupp.mapDomain_zero, monomial_zero', monomial_zero', C_1, C_1]; exact map_one _
    | add u w hu hw =>
      rw [Finsupp.mapDomain_add, ← mul_one (1 : ℚ), ← monomial_mul, ← hu, ← hw, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, monomial_mul, mul_one, mul_one]
    | single o k =>
      rw [Finsupp.mapDomain_single, ← X_pow_eq_monomial, ← X_pow_eq_monomial,
        ← D.polynomialEquiv_X_tmul_one, ← map_pow, Algebra.TensorProduct.tmul_pow, one_pow]
  rw [← h, ← polynomialEquiv_one_tmul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul]

theorem hasTridegree_tensorEquiv_iff {o : ∀ z, FactorGen n (kind z)} {u : O →₀ ℕ} {ε : ZMod 2}
    {i j : ℤ} {v : D.InsideChain n} :
    m.HasTridegree n (∑ z, genParity n _ (o z) + ε) (∑ z, genHeight n _ (o z) + i)
        (∑ z, genDeg n _ (o z) + 2 * (u.degree : ℕ) + j)
        (D.tensorEquiv n t (Finsupp.single o (monomial u 1) ⊗ₜ v)) ↔
      D.HasTridegree n ε i j v := by
  classical
  have hφ : Function.Injective fun x : I ⊕ B => D.mark (x.map id .inr) :=
    D.mark.injective.comp (Function.injective_id.sumMap Sum.inr_injective)
  rw [D.hasTridegree_iff]
  constructor
  · intro h ι a ha
    obtain ⟨γ, hγ⟩ := (D.indexEquiv n).surjective (o, ι)
    have h := h γ (u.mapDomain (fun o => D.mark (.inr (.inl o))) +
      a.mapDomain fun x : I ⊕ B => D.mark (x.map id .inr)) ?_
    · rw [hγ, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain] at h
      push_cast at h
      exact ⟨add_left_cancel h.1, add_left_cancel h.2.1, by linarith [h.2.2]⟩
    · rw [tensorEquiv_tmul_apply, hγ, Finsupp.single_eq_same, polynomialEquiv_monomial_tmul]
      refine mem_support_iff.2 fun h₀ => mem_support_iff.1 ha ?_
      rw [coeff_smul, coeff_monomial_mul, one_mul, coeff_rename_mapDomain _ hφ] at h₀
      exact (smul_eq_zero.1 h₀).resolve_left
        (left_ne_zero_of_mul_eq_one (shuffleSign_mul_self _))
  · intro h γ a ha
    rw [tensorEquiv_tmul_apply] at ha
    have ha := Finsupp.support_smul ha
    by_cases ho : (D.indexEquiv n γ).1 = o
    swap
    · rw [Finsupp.single_eq_of_ne ho, zero_tmul, map_zero] at ha
      simp at ha
    rw [ho, Finsupp.single_eq_same, polynomialEquiv_monomial_tmul] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul _ _ ha)
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hb)
    rw [support_rename_of_injective hφ] at hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨h₁, h₂, h₃⟩ := h _ d hd
    rw [ho, h₁, h₂, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain, ← h₃]
    push_cast
    exact ⟨rfl, rfl, by ring⟩

omit [Fintype P] [Fintype Q] in
theorem exists_mapDomain_add (d : m.MarkVar →₀ ℕ) : ∃ (u : O →₀ ℕ) (w : I ⊕ B →₀ ℕ),
    u.mapDomain (fun o => D.mark (.inr (.inl o))) +
      w.mapDomain (fun x => D.mark (x.map id .inr)) = d := by
  induction d using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by rw [Finsupp.mapDomain_zero, Finsupp.mapDomain_zero, add_zero]⟩
  | add d e hd he =>
    obtain ⟨u, w, rfl⟩ := hd
    obtain ⟨u', w', rfl⟩ := he
    exact ⟨u + u', w + w', by
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, add_add_add_comm]⟩
  | single x k =>
    obtain ⟨i | o | b, rfl⟩ := D.mark.surjective x
    · exact ⟨0, Finsupp.single (.inl i) k, by
        rw [Finsupp.mapDomain_zero, zero_add, Finsupp.mapDomain_single]; rfl⟩
    · exact ⟨Finsupp.single o k, 0, by
        rw [Finsupp.mapDomain_zero, add_zero, Finsupp.mapDomain_single]⟩
    · exact ⟨0, Finsupp.single (.inr b) k, by
        rw [Finsupp.mapDomain_zero, zero_add, Finsupp.mapDomain_single]; rfl⟩

/-- A monomial at a choice is a product of one outside and a chain inside. -/
theorem exists_tensorEquiv_eq_single (t : P → P → ZMod 2) (γ : m.Index n) (d : m.MarkVar →₀ ℕ) :
    ∃ u v, D.tensorEquiv n t (Finsupp.single (D.indexEquiv n γ).1 (monomial u 1) ⊗ₜ v) =
      Finsupp.single γ (monomial d 1) := by
  classical
  obtain ⟨u, w, rfl⟩ := D.exists_mapDomain_add d
  refine ⟨u, D.sign n t γ • Finsupp.single (D.indexEquiv n γ).2 (sumAlgEquiv ℚ I B (monomial w 1)),
    Finsupp.ext fun γ' => ?_⟩
  rw [tensorEquiv_tmul_zsmul, Finsupp.smul_apply, tensorEquiv_tmul_apply]
  by_cases h : γ = γ'
  · subst h
    rw [sign_smul_sign_smul, Finsupp.single_eq_same, Finsupp.single_eq_same, Finsupp.single_eq_same,
      polynomialEquiv_monomial_tmul, AlgEquiv.symm_apply_apply, rename_monomial, monomial_mul,
      mul_one]
  · rw [Finsupp.single_eq_of_ne' h]
    by_cases h₁ : (D.indexEquiv n γ').1 = (D.indexEquiv n γ).1
    · rw [Finsupp.single_eq_of_ne (a := (D.indexEquiv n γ).2) fun h₂ =>
        h ((D.indexEquiv n).injective (Prod.ext h₁ h₂)).symm, tmul_zero, map_zero, smul_zero,
        smul_zero]
    · rw [Finsupp.single_eq_of_ne h₁, zero_tmul, map_zero, smul_zero, smul_zero]

omit [Fintype P] in
theorem HasTridegree.zsmul {D : DividedDiagram m kind B O I Q} {ε : ZMod 2} {i j : ℤ}
    {v : D.InsideChain n} (hv : D.HasTridegree n ε i j v) (k : ℤ) :
    D.HasTridegree n ε i j (k • v) := fun ι a ha => by
  rw [Finsupp.smul_apply, map_zsmul] at ha
  exact hv ι a (support_smul ha)

variable {D}

/-- The identity outside tensored with a map inside has the degrees of this map. -/
theorem isHomogeneous_idTensor_iff [Nonempty (∀ z, FactorGen n (kind z))]
    {F : D.InsideChain n →ₗ[MvPolynomial B ℚ] D'.InsideChain n} {e : ZMod 2} {h q : ℤ} :
    (∀ ε i j v, m.HasTridegree n ε i j v →
        m'.HasTridegree n (ε + e) (i + h) (j + q) (D.idTensor n D' t p F v)) ↔
      ∀ ε i j v, D.HasTridegree n ε i j v → D'.HasTridegree n (ε + e) (i + h) (j + q) (F v) := by
  have key : ∀ (o : ∀ z, FactorGen n (kind z)) (u : O →₀ ℕ) v ε i j,
      m'.HasTridegree n (∑ z, genParity n _ (o z) + ε + e) (∑ z, genHeight n _ (o z) + i + h)
        (∑ z, genDeg n _ (o z) + 2 * (u.degree : ℕ) + j + q) (D.idTensor n D' t p F
          (D.tensorEquiv n t (Finsupp.single o (monomial u 1) ⊗ₜ v))) ↔
      D'.HasTridegree n (ε + e) (i + h) (j + q) (F v) := by
    intro o u v ε i j
    rw [idTensor_tensorEquiv, ← tensorEquiv_tmul_zsmul, add_assoc, add_assoc, add_assoc _ j,
      D'.hasTridegree_tensorEquiv_iff]
    refine ⟨fun h => ?_, fun h => h.zsmul _⟩
    have h' := h.zsmul (paritySign (koszul p (∑ z, bidegree n _ (o z))))
    rwa [smul_smul, paritySign_mul_self, one_smul] at h'
  constructor
  · intro H ε i j v hv
    obtain ⟨o⟩ := ‹Nonempty (∀ z, FactorGen n (kind z))›
    exact (key o 0 v ε i j).1 (H _ _ _ _ (D.hasTridegree_tensorEquiv_iff.2 hv))
  · intro H
    refine isHomogeneous_of_monomials n (⟨m, m', ⊥, ⊥⟩ : DiscMatching Z Z')
      fun γ d ε i j hγ => ?_
    obtain ⟨u, v, hv⟩ := D.exists_tensorEquiv_eq_single t γ d
    rw [← hv] at hγ ⊢
    generalize (D.indexEquiv n γ).1 = o at hγ ⊢
    obtain ⟨ε, rfl⟩ : ∃ ε', ∑ z, genParity n _ (o z) + ε' = ε := ⟨_, add_sub_cancel _ _⟩
    obtain ⟨i, rfl⟩ : ∃ i', ∑ z, genHeight n _ (o z) + i' = i := ⟨_, add_sub_cancel _ _⟩
    obtain ⟨j, rfl⟩ : ∃ j', ∑ z, genDeg n _ (o z) + 2 * (u.degree : ℕ) + j' = j :=
      ⟨_, add_sub_cancel _ _⟩
    exact (key o u v ε i j).2 (H _ _ _ _ (D.hasTridegree_tensorEquiv_iff.1 hγ))

end degrees

section complex

variable (D n)

/-- The differential of the factorizations of the part inside: on the tensor product of its factors
it is that of each factor, with the signs of the odd elements before. -/
def factorDifferential [DecidableEq Q] :
    D.InsideChain n →ₗ[MvPolynomial B ℚ] D.InsideChain n :=
  D.insideMap n (factorMatrix n) (1, 0)

/-- The differential of the complex of the part inside: on the tensor product of its factors it is
that of each factor, with the signs of the cohomological degrees before. -/
def edgeDifferential [DecidableEq Q] :
    D.InsideChain n →ₗ[MvPolynomial B ℚ] D.InsideChain n :=
  D.insideMap n (edgeMatrix n) (0, 1)

variable (D')

/-- The maps `F` and `G` are a morphism of the complexes of the parts inside and the homotopy that
goes with it: `F` has parity `p`, cohomological degree `h` and internal degree `q`, takes the
differentials of factorizations to each other with the sign of `p`, and those of the complexes with
the sign of `h` up to the homotopy `G` of factorizations. -/
def IsChainMapWith [DecidableEq Q] [DecidableEq Q'] (p : ZMod 2) (h q : ℤ)
    (F G : D.InsideChain n →ₗ[MvPolynomial B ℚ] D'.InsideChain n) : Prop :=
  (∀ ε i j v, D.HasTridegree n ε i j v → D'.HasTridegree n (ε + p) (i + h) (j + q) (F v)) ∧
    (∀ ε i j v, D.HasTridegree n ε i j v →
      D'.HasTridegree n (ε + (p + 1)) (i + (h + 1)) (j + (q - (n + 1))) (G v)) ∧
    (∀ v, D'.factorDifferential n (F v) = paritySign p • F (D.factorDifferential n v)) ∧
    ∀ v, D'.edgeDifferential n (F v) - (h.negOnePow : ℤ) • F (D.edgeDifferential n v) =
      D'.factorDifferential n (G v) + paritySign p • G (D.factorDifferential n v)

end complex

end Supplements.DividedDiagram

namespace Supplements

open DividedDiagram

variable {Z Z' : Σ P : Diagram.PD, P.Orientation} {L : DiscMatching Z Z'} {n : ℕ} {p : ZMod 2}
  {h q : ℤ}
  (hL : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' ∧
    List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r'))

/-- The first diagram outside and inside the disc. -/
abbrev discSource (L : DiscMatching Z Z') := sourceParts L (outsideEquiv L)

/-- The second diagram outside and inside the disc. -/
abbrev discTarget := targetParts L (outsideEquiv L) fun r r' hr => (hL r r' hr).1

/-- The maps of the chains of the parts inside, linear over the polynomials in the marks on the
boundary. -/
abbrev DiscMap (n : ℕ) : Type :=
  (discSource L).InsideChain n →ₗ[MvPolynomial (BoundaryMark L) ℚ] (discTarget hL).InsideChain n

/-- The commutator of `1 ⊗ F` with matrices in all factors is `1` tensored with the one inside. -/
theorem comp_idTensor_sub {Φ : KindMatrix n} {δ : ZMod 2 × ZMod 2} (hΦ : IsNatural Φ δ)
    (F : DiscMap hL n) :
    (∑ r', matrixMap Φ L.marking' r') ∘ₗ
          (discSource L).idTensor n (discTarget hL) (outsideOrder L) (p, (h : ZMod 2)) F -
        paritySign (koszul δ (p, h)) •
          (discSource L).idTensor n (discTarget hL) (outsideOrder L) (p, (h : ZMod 2)) F ∘ₗ
            ∑ r, matrixMap Φ L.marking r =
      (discSource L).idTensor n (discTarget hL) (outsideOrder L) (δ + (p, (h : ZMod 2)))
          ((discTarget hL).insideMap n Φ δ ∘ₗ F) -
        paritySign (koszul δ (p, h)) •
          (discSource L).idTensor n (discTarget hL) (outsideOrder L) (δ + (p, (h : ZMod 2)))
            (F ∘ₗ (discSource L).insideMap n Φ δ) := by
  have hf : L.IsOutsideLinear n p h
      ((discSource L).idTensor n (discTarget hL) (outsideOrder L) (p, (h : ZMod 2)) F) :=
    (isOutsideLinear_iff (outsideEquiv L) _).2
      (isOutsideLinear_of_inside (isOrder_outsideOrder L) (idTensor_eq_iff.1 rfl))
  have hD : ∀ q o, (discSource L).mark (.inr (.inl o)) ∉
      L.marking.ends ((discSource L).factor (.inl q)) := fun q o => by
    rw [sourceParts_mark]
    exact o.2.2.1 q.1 q.2
  have hD' : ∀ q o, (discTarget hL).mark (.inr (.inl o)) ∉
      L.marking'.ends ((discTarget hL).factor (.inl q)) := fun q o => by
    rw [targetParts_mark]
    exact o.2.2.2 q.1 q.2
  have h₁ : ∑ r with L.positions r = none, matrixMap Φ L.marking r =
      (discSource L).idTensor n (discSource L) (outsideOrder L) δ
        ((discSource L).insideMap n Φ δ) := by
    rw [← sum_matrixMap_inl _ hΦ (isOrder_outsideOrder L) hD]
    exact Finset.sum_subtype _ (fun r => by simp) _
  have h₂ : ∑ r' with L.positions.symm r' = none, matrixMap Φ L.marking' r' =
      (discTarget hL).idTensor n (discTarget hL) (outsideOrder L) δ
        ((discTarget hL).insideMap n Φ δ) := by
    rw [← sum_matrixMap_inl _ hΦ (isOrder_outsideOrder L) hD']
    exact Finset.sum_subtype _ (fun r => by simp) _
  rw [hΦ.comp_sub_comp hf hL, h₁, h₂, idTensor_comp, idTensor_comp, add_comm (p, (h : ZMod 2)) δ]

theorem factorCommutator_idTensor (F : DiscMap hL n) :
    factorCommutator p
        ((discSource L).idTensor n (discTarget hL) (outsideOrder L) (p, (h : ZMod 2)) F) =
      (discSource L).idTensor n (discTarget hL) (outsideOrder L) ((1, 0) + (p, (h : ZMod 2)))
          ((discTarget hL).factorDifferential n ∘ₗ F) -
        paritySign p •
          (discSource L).idTensor n (discTarget hL) (outsideOrder L) ((1, 0) + (p, (h : ZMod 2)))
            (F ∘ₗ (discSource L).factorDifferential n) := by
  have e := comp_idTensor_sub (p := p) (h := h) hL isNatural_factorMatrix F
  rw [← factorDifferential_eq_sum_matrixMap, ← factorDifferential_eq_sum_matrixMap,
    show koszul (1, 0) (p, (h : ZMod 2)) = p by simp [koszul]] at e
  rw [factorCommutator, DividedDiagram.factorDifferential, DividedDiagram.factorDifferential, e]

theorem edgeCommutator_idTensor (F : DiscMap hL n) :
    edgeCommutator h
        ((discSource L).idTensor n (discTarget hL) (outsideOrder L) (p, (h : ZMod 2)) F) =
      (discSource L).idTensor n (discTarget hL) (outsideOrder L) ((0, 1) + (p, (h : ZMod 2)))
          ((discTarget hL).edgeDifferential n ∘ₗ F) -
        (h.negOnePow : ℤ) •
          (discSource L).idTensor n (discTarget hL) (outsideOrder L) ((0, 1) + (p, (h : ZMod 2)))
            (F ∘ₗ (discSource L).edgeDifferential n) := by
  have e := comp_idTensor_sub (p := p) (h := h) hL isNatural_edgeMatrix F
  rw [← edgeDifferential_eq_sum_matrixMap, ← edgeDifferential_eq_sum_matrixMap,
    show koszul (0, 1) (p, (h : ZMod 2)) = h by simp [koszul], paritySign_intCast] at e
  rw [edgeCommutator, DividedDiagram.edgeDifferential, DividedDiagram.edgeDifferential, e]

/-- The morphisms of the complexes and their homotopies by commutators with the differentials. -/
theorem isChainMapWith_iff {m : LinkMarking Z} {m' : LinkMarking Z'}
    {f K : m.Chain n →ₗ[ℚ] m'.Chain n} : m.IsChainMapWith n m' p h q f K ↔
      (∀ ε i j v, m.HasTridegree n ε i j v → m'.HasTridegree n (ε + p) (i + h) (j + q) (f v)) ∧
        (∀ ε i j v, m.HasTridegree n ε i j v →
          m'.HasTridegree n (ε + (p + 1)) (i + (h + 1)) (j + (q - (n + 1))) (K v)) ∧
        factorCommutator p f = 0 ∧ edgeCommutator h f = factorCommutator (p + 1) K := by
  refine and_congr_right' (and_congr_right' (and_congr ?_ ?_))
  · rw [LinearMap.ext_iff]
    exact forall_congr' fun v => sub_eq_zero.symm
  · rw [LinearMap.ext_iff]
    exact forall_congr' fun v => by simp [edgeCommutator, factorCommutator, paritySign_add_one]

/-- A map `1 ⊗ F` with the homotopy `1 ⊗ G` is a morphism of the complexes if and only if `F` with
the homotopy `G` is one of those of the parts inside. -/
theorem isChainMapWith_idTensor_iff (hn : 0 < n) {F G : DiscMap hL n} :
    L.marking.IsChainMapWith n L.marking' p h q
        ((discSource L).idTensor n (discTarget hL) (outsideOrder L) (p, (h : ZMod 2)) F)
        ((discSource L).idTensor n (discTarget hL) (outsideOrder L)
          (p + 1, ((h + 1 : ℤ) : ZMod 2)) G) ↔
      (discSource L).IsChainMapWith (discTarget hL) n p h q F G := by
  have : ∀ z : MatchedPair L.positions, Nonempty (FactorGen n (L.marking.kind z.1.1)) :=
    fun z => nonempty_factorGen hn _
  have hf := factorCommutator_idTensor (p := p) (h := h) hL F
  have he := edgeCommutator_idTensor (p := p) (h := h) hL F
  have hg := factorCommutator_idTensor (p := p + 1) (h := h + 1) hL G
  have e : ((1, 0) + (p + 1, ((h + 1 : ℤ) : ZMod 2)) : ZMod 2 × ZMod 2) =
      (0, 1) + (p, (h : ZMod 2)) := by
    refine Prod.ext ((by decide : ∀ p : ZMod 2, 1 + (p + 1) = 0 + p) p) ?_
    change 0 + ((h + 1 : ℤ) : ZMod 2) = 1 + h
    push_cast
    ring
  rw [isChainMapWith_iff]
  refine and_congr isHomogeneous_idTensor_iff (and_congr isHomogeneous_idTensor_iff
    (and_congr ?_ ?_))
  · rw [hf]
    refine (sub_eq_zero (G := L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n)).trans ?_
    rw [← idTensor_zsmul, idTensor_injective.eq_iff, LinearMap.ext_iff]
    rfl
  · rw [he, hg, e]
    refine (sub_eq_sub_iff_add_eq_add
      (G := L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n)).trans ?_
    rw [← idTensor_zsmul, ← idTensor_zsmul, ← idTensor_add, ← idTensor_add,
      idTensor_injective.eq_iff, LinearMap.ext_iff]
    refine forall_congr' fun v => ?_
    rw [paritySign_add_one]
    have key : ∀ {M : Type} [AddCommGroup M] (a b c d : M) (k s : ℤ),
        a + -s • d = c + k • b ↔ a - k • b = c + s • d := fun a b c d k s => by
      rw [neg_smul, ← sub_eq_sub_iff_add_eq_add, sub_neg_eq_add]
    exact key (M := (discTarget hL).InsideChain n) _ _ _ _ _ _

/-- A map of the form `1 ⊗ F` keeps the degrees in the marks outside. -/
theorem markPart_eq_self {K : Type} {u : K → L.marking.MarkVar} {u' : K → L.marking'.MarkVar}
    (hu : ∀ i, AreOutside L (u i) (u' i)) {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    (hf : IsOutsideIdentity L n p h f) : markPart u u' f = f := by
  classical
  refine (linkBasis L.marking n).ext fun x => ?_
  have hx : HasDegreeIn (linkBasis L.marking' n) (fun y i => (y.2 (u' i) : ℤ))
      (fun i => (x.2 (u i) : ℤ)) (f (linkBasis L.marking n x)) := by
    refine fun y hy => funext fun i => ?_
    rw [map_linkBasis (fun i => (hu i).1) hf.1 x i] at hy
    have hy' : coeff y.2 (monomial (Finsupp.single (u' i) (x.2 (u i))) 1 *
      f (Finsupp.single x.1 (monomial (x.2.erase (u i)) 1)) y.1) ≠ 0 := hy
    rw [coeff_monomial_mul', one_mul] at hy'
    split_ifs at hy' with hle
    swap
    · exact absurd rfl hy'
    have h₀ := hf.2 _ _ (hu i) (Finsupp.single x.1 (monomial (x.2.erase (u i)) 1))
      (fun γ hγ => by
        obtain ⟨w, hw, hw'⟩ := (mem_vars_iff_mem_support _).1 hγ
        rw [Finsupp.single_apply] at hw
        split_ifs at hw
        · obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hw)
          exact Finsupp.mem_support_iff.1 hw' Finsupp.erase_same
        · simp at hw) y.1
    have h₁ : (y.2 - Finsupp.single (u' i) (x.2 (u i))) (u' i) = 0 := by_contra fun h₁ =>
      h₀ ((mem_vars_iff_mem_support _).2
        ⟨_, mem_support_iff.2 hy', Finsupp.mem_support_iff.2 h₁⟩)
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same] at h₁
    exact congrArg Nat.cast
      (le_antisymm (Nat.sub_eq_zero_iff_le.1 h₁) (Finsupp.single_le_iff.1 hle))
  rw [markPart, (hasDegreeIn_basis x).mapPart_apply, hx.vectorPart_eq, if_pos (add_zero _).symm]

end Supplements

open Supplements in
/-- **The maps local to a disc are those of the form `1 ⊗ F`**, where `1` is the identity of the
part outside and `F` a morphism of the complexes of the parts inside: it takes the differentials of
the complexes to each other up to a homotopy `G` of factorizations.  The map determines `F`. -/
theorem KhovanovRozansky.DiscMatching.isLocalMorphism_iff_existsUnique
    {Z Z' : Σ P : Diagram.PD, P.Orientation} {L : DiscMatching Z Z'}
    (hL : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' ∧
      List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r'))
    (hd : L.HasDistinctBoundary) (hd' : L.symm.HasDistinctBoundary) {n : ℕ} (hn : 0 < n)
    {p : ZMod 2} {h q : ℤ} {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} :
    L.IsLocalMorphism n p h q f ↔
      ∃! F : DiscMap hL n, (∃ G, (discSource L).IsChainMapWith (discTarget hL) n p h q F G) ∧
        (discSource L).idTensor n (discTarget hL) (outsideOrder L) (p, (h : ZMod 2)) F = f := by
  have hk : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' :=
    fun r r' hr => (hL r r' hr).1
  have : ∀ z : MatchedPair L.positions, Nonempty (FactorGen n (L.marking.kind z.1.1)) :=
    fun z => nonempty_factorGen hn _
  constructor
  · rintro ⟨-, -, -, ⟨h₁, K, h₂, h₃⟩, h₄⟩
    have hf : IsOutsideIdentity L n p h f := ⟨h₁, fun x x' hx => h₄ x x' hx.1 hx.2.1 hx.2.2⟩
    have ho : ∀ z : OutsideMark L, AreOutside L z.1.1.1 z.1.1.2 := fun z => z.2
    obtain ⟨F, hF, hu⟩ := (isOutsideIdentity_iff_existsUnique hk hn).1 hf
    obtain ⟨G, hG, -⟩ := (isOutsideIdentity_iff_existsUnique hk hn).1
      (isOutsideIdentity_markPart (fun z => (ho z).1)
        (fun x x' hx => ⟨⟨⟨(x, x'), hx.1⟩, hx⟩, rfl, rfl⟩) h₂)
    have h₅ := isChainMapWith_markPart hL ho h₁ h₂ h₃
    rw [markPart_eq_self ho hf, ← hF, ← hG] at h₅
    exact ⟨F, ⟨⟨G, (isChainMapWith_idTensor_iff hL hn).1 h₅⟩, hF⟩, fun F' hF' => hu F' hF'.2⟩
  · rintro ⟨F, ⟨⟨G, hG⟩, rfl⟩, -⟩
    have hi : ∀ (p : ZMod 2) (h : ℤ) (F : DiscMap hL n), IsOutsideIdentity L n p h
        ((discSource L).idTensor n (discTarget hL) (outsideOrder L) (p, (h : ZMod 2)) F) :=
      fun p h F => (isOutsideIdentity_iff_existsUnique hk hn).2
        ⟨F, rfl, fun _ hG => DividedDiagram.idTensor_injective hG⟩
    exact ⟨hL, hd, hd',
      ⟨(hi p h F).1, _, (hi (p + 1) (h + 1) G).1, (isChainMapWith_idTensor_iff hL hn).2 hG⟩,
      fun x x' h₁ h₂ h₃ => (hi p h F).2 x x' ⟨h₁, h₂, h₃⟩⟩

end
