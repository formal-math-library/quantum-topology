/-
The base change of a based chain complex: its universal property, and two examples.
-/
import Canon.Lemmas.KTheory.BaseChangeMap
import Canon.Lemmas.KTheory.ScaledSimpleUnit

/-!
# The base change of a based chain complex

* `BasedChainComplex.baseChangeIso`: the universal property of the base change `C ⊗_S R` of a
  based complex along `f : S → R`.  A based complex `D` over `R` with the ranks of `C` and maps
  `C_n → D_n`, semilinear over `f`, that commute with the differentials and send the basis to
  the basis give a chain isomorphism `C ⊗_S R ≅ D`; it matches the bases, so its torsion and
  that of its inverse are trivial.
* `BasedChainComplex.baseChangeIdIso`: the base change along the identity is the complex itself,
  and the simple stabilizations correspond, with the same torsion.
* `BasedChainComplex.baseChangeScaledSimpleIso`: the base change of the simple complex scaled by
  `a` is the simple complex scaled by `f a`; so the base change of `S → S`, `x ↦ a x`, has a
  simple stabilization exactly when `f a` is a unit, and its torsion is then the class of `f a`.
-/

universe u v

open CategoryTheory AlgebraicKTheory BasedModule

noncomputable section

namespace BasedChainComplex

variable {S : Type v} [Ring S] {R : Type u} [Ring R]

/-- The comparison map sends the basis of a based complex to the basis of its base change. -/
theorem baseChangeUnit_basis_eq (f : S →+* R) (C : BasedChainComplex S) (n : ℤ)
    (i : Fin (C.rank n)) : baseChangeUnit f C n (C.basis n i) = (C.baseChange f).basis n i :=
  (baseChangeUnit_basis f C n i).trans (Pi.basisFun_apply Rᵐᵒᵖ (Fin (C.rank n)) i).symm

/-- For a based complex `D` over `R` with the ranks of `C`: the linear equivalence from the
module of the base change of `C` to the module of `D` in degree `n` that matches the bases. -/
def baseChangeEquiv (f : S →+* R) (C : BasedChainComplex S) (D : BasedChainComplex R)
    (h : ∀ n, C.rank n = D.rank n) (n : ℤ) :
    (C.baseChange f).complex.X n ≃ₗ[Rᵐᵒᵖ] D.complex.X n :=
  ((D.basis n).reindex (finCongr (h n)).symm).equivFun.symm

/-- The equivalence `baseChangeEquiv` on the basis of the base change. -/
theorem baseChangeEquiv_basis (f : S →+* R) (C : BasedChainComplex S) (D : BasedChainComplex R)
    (h : ∀ n, C.rank n = D.rank n) (n : ℤ) (i : Fin (C.rank n)) :
    baseChangeEquiv f C D h n ((C.baseChange f).basis n i) = D.basis n (finCongr (h n) i) := by
  have h1 : ((D.basis n).reindex (finCongr (h n)).symm).equivFun.symm
      (Pi.basisFun Rᵐᵒᵖ (Fin (C.rank n)) i) = D.basis n (finCongr (h n) i) := by
    refine (LinearEquiv.symm_apply_eq _).2 (funext fun j => ?_)
    rw [Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
      Module.Basis.repr_self, Finsupp.single_apply, Pi.basisFun_apply, Pi.single_apply]
    by_cases hij : i = j
    · rw [if_pos (congrArg _ hij), if_pos hij.symm]
    · rw [if_neg fun h' => hij ((finCongr (h n)).injective h'), if_neg (Ne.symm hij)]
  exact h1

/-- The equivalence `baseChangeEquiv` after the comparison map `x ↦ x ⊗ 1` is the family of
semilinear maps that sends the basis of `C` to the basis of `D`. -/
theorem baseChangeEquiv_baseChangeUnit (f : S →+* R) (C : BasedChainComplex S)
    (D : BasedChainComplex R) (h : ∀ n, C.rank n = D.rank n)
    (F : ∀ n, C.complex.X n →ₛₗ[RingHom.op f] D.complex.X n)
    (hF : ∀ n i, F n (C.basis n i) = D.basis n (finCongr (h n) i)) (n : ℤ) (z : C.complex.X n) :
    baseChangeEquiv f C D h n (baseChangeUnit f C n z) = F n z := by
  have h1 : ((baseChangeEquiv f C D h n).toLinearMap.comp (baseChangeUnit f C n)) = F n :=
    (C.basis n).ext fun i => by
      rw [LinearMap.comp_apply, baseChangeUnit_basis_eq, LinearEquiv.coe_coe,
        baseChangeEquiv_basis, hF]
  exact congrArg (fun g => g z) h1

/-- The universal property of the base change, on based complexes: a based complex `D` over `R`
with the ranks of `C` and maps `F n : C_n → D_n`, semilinear over `f`, that commute with the
differentials and send the basis of `C` to the basis of `D`, give a chain isomorphism from
`C ⊗_S R` to `D`. -/
def baseChangeIso (f : S →+* R) (C : BasedChainComplex S) (D : BasedChainComplex R)
    (h : ∀ n, C.rank n = D.rank n)
    (F : ∀ n, C.complex.X n →ₛₗ[RingHom.op f] D.complex.X n)
    (hF : ∀ n i, F n (C.basis n i) = D.basis n (finCongr (h n) i))
    (hd : ∀ n x, (D.complex.d (n + 1) n).hom (F (n + 1) x) = F n ((C.complex.d (n + 1) n).hom x)) :
    (C.baseChange f).complex ≅ D.complex :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (baseChangeEquiv f C D h n).toModuleIso)
    (fun i j hij => by
      obtain rfl : i = j + 1 := hij.symm
      refine ModuleCat.hom_ext (((C.baseChange f).basis (j + 1)).ext fun i => ?_)
      show (D.complex.d (j + 1) j).hom (baseChangeEquiv f C D h (j + 1)
          ((C.baseChange f).basis (j + 1) i)) =
        baseChangeEquiv f C D h j (((C.baseChange f).complex.d (j + 1) j).hom
          ((C.baseChange f).basis (j + 1) i))
      rw [← baseChangeUnit_basis_eq f C (j + 1) i, baseChangeUnit_d,
        baseChangeEquiv_baseChangeUnit f C D h F hF, baseChangeEquiv_baseChangeUnit f C D h F hF,
        hd])

/-- The isomorphism `baseChangeIso` in a degree. -/
theorem baseChangeIso_hom_apply (f : S →+* R) (C : BasedChainComplex S) (D : BasedChainComplex R)
    (h : ∀ n, C.rank n = D.rank n)
    (F : ∀ n, C.complex.X n →ₛₗ[RingHom.op f] D.complex.X n)
    (hF : ∀ n i, F n (C.basis n i) = D.basis n (finCongr (h n) i))
    (hd : ∀ n x, (D.complex.d (n + 1) n).hom (F (n + 1) x) = F n ((C.complex.d (n + 1) n).hom x))
    (n : ℤ) (x : (C.baseChange f).complex.X n) :
    ((baseChangeIso f C D h F hF hd).hom.f n).hom x = baseChangeEquiv f C D h n x := rfl

/-- The isomorphism `baseChangeIso` after the comparison map `x ↦ x ⊗ 1` is the given family of
semilinear maps. -/
theorem baseChangeIso_hom_baseChangeUnit (f : S →+* R) (C : BasedChainComplex S)
    (D : BasedChainComplex R) (h : ∀ n, C.rank n = D.rank n)
    (F : ∀ n, C.complex.X n →ₛₗ[RingHom.op f] D.complex.X n)
    (hF : ∀ n i, F n (C.basis n i) = D.basis n (finCongr (h n) i))
    (hd : ∀ n x, (D.complex.d (n + 1) n).hom (F (n + 1) x) = F n ((C.complex.d (n + 1) n).hom x))
    (n : ℤ) (x : C.complex.X n) :
    ((baseChangeIso f C D h F hF hd).hom.f n).hom (baseChangeUnit f C n x) = F n x :=
  baseChangeEquiv_baseChangeUnit f C D h F hF n x

/-- The isomorphism `baseChangeIso` matches the bases, so its torsion is trivial. -/
theorem isoTorsion_baseChangeIso (f : S →+* R) (C : BasedChainComplex S) (D : BasedChainComplex R)
    (h : ∀ n, C.rank n = D.rank n)
    (F : ∀ n, C.complex.X n →ₛₗ[RingHom.op f] D.complex.X n)
    (hF : ∀ n i, F n (C.basis n i) = D.basis n (finCongr (h n) i))
    (hd : ∀ n x, (D.complex.d (n + 1) n).hom (F (n + 1) x) = F n ((C.complex.d (n + 1) n).hom x)) :
    isoTorsion (baseChangeIso f C D h F hF hd) h = 1 :=
  isoTorsion_eq_one_of_forall _ _ fun n => ⟨finCongr (h n), fun i =>
    (baseChangeIso_hom_apply f C D h F hF hd n _).trans (baseChangeEquiv_basis f C D h n i)⟩

/-- The inverse of a chain isomorphism that matches the bases up to a permutation has trivial
torsion. -/
theorem isoTorsion_symm_eq_one_of_forall {C' C : BasedChainComplex R}
    (φ : C'.complex ≅ C.complex) (h : ∀ n, C.rank n = C'.rank n)
    (hσ : ∀ n, ∃ σ : Fin (C'.rank n) ≃ Fin (C.rank n),
      ∀ i, (φ.hom.f n).hom (C'.basis n i) = C.basis n (σ i)) :
    isoTorsion φ.symm h = 1 :=
  isoTorsion_eq_one_of_forall _ _ fun n => by
    obtain ⟨σ, hσ⟩ := hσ n
    refine ⟨σ.symm, fun i => ?_⟩
    have h1 := hσ (σ.symm i)
    rw [Equiv.apply_symm_apply] at h1
    rw [← h1]
    exact (HomologicalComplex.Hom.isoApp φ n).toLinearEquiv.symm_apply_apply _

/-- The inverse of the isomorphism `baseChangeIso` has trivial torsion. -/
theorem isoTorsion_baseChangeIso_symm (f : S →+* R) (C : BasedChainComplex S)
    (D : BasedChainComplex R) (h : ∀ n, C.rank n = D.rank n)
    (F : ∀ n, C.complex.X n →ₛₗ[RingHom.op f] D.complex.X n)
    (hF : ∀ n i, F n (C.basis n i) = D.basis n (finCongr (h n) i))
    (hd : ∀ n x, (D.complex.d (n + 1) n).hom (F (n + 1) x) = F n ((C.complex.d (n + 1) n).hom x)) :
    isoTorsion (baseChangeIso f C D h F hF hd).symm (fun n => (h n).symm) = 1 :=
  isoTorsion_symm_eq_one_of_forall _ _ fun n => ⟨finCongr (h n), fun i =>
    (baseChangeIso_hom_apply f C D h F hF hd n _).trans (baseChangeEquiv_basis f C D h n i)⟩

/-- The identity of the modules of a based complex, as a map semilinear over the identity of
the ring. -/
def idSemilinear (C : BasedChainComplex R) (n : ℤ) :
    C.complex.X n →ₛₗ[RingHom.op (RingHom.id R)] C.complex.X n where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The base change of a based complex along the identity of the ring is the complex itself,
by a chain isomorphism that matches the bases. -/
def baseChangeIdIso (C : BasedChainComplex R) :
    (C.baseChange (RingHom.id R)).complex ≅ C.complex :=
  baseChangeIso (RingHom.id R) C C (fun _ => rfl) (idSemilinear C) (fun _ _ => rfl)
    (fun _ _ => rfl)

/-- A simple stabilization of a based complex gives one of its base change along the identity,
with the same torsion. -/
theorem exists_simpleStabilization_baseChange_id (C : BasedChainComplex R)
    (s : C.SimpleStabilization) :
    ∃ s' : (C.baseChange (RingHom.id R)).SimpleStabilization,
      isoTorsion s'.iso s'.rank_eq = isoTorsion s.iso s.rank_eq :=
  ⟨s.transport (baseChangeIdIso C).symm (fun _ => rfl),
    (SimpleStabilization.isoTorsion_transport s _ _).trans
      ((congrArg (isoTorsion s.iso s.rank_eq * ·)
        (isoTorsion_baseChangeIso_symm (RingHom.id R) C C (fun _ => rfl) (idSemilinear C)
          (fun _ _ => rfl) (fun _ _ => rfl))).trans (mul_one _))⟩

/-- A simple stabilization of the base change of a based complex along the identity gives one
of the complex, with the same torsion. -/
theorem exists_simpleStabilization_of_baseChange_id (C : BasedChainComplex R)
    (s' : (C.baseChange (RingHom.id R)).SimpleStabilization) :
    ∃ s : C.SimpleStabilization, isoTorsion s.iso s.rank_eq = isoTorsion s'.iso s'.rank_eq :=
  ⟨s'.transport (baseChangeIdIso C) (fun _ => rfl),
    (SimpleStabilization.isoTorsion_transport s' _ _).trans
      ((congrArg (isoTorsion s'.iso s'.rank_eq * ·)
        (isoTorsion_baseChangeIso (RingHom.id R) C C (fun _ => rfl) (idSemilinear C)
          (fun _ _ => rfl) (fun _ _ => rfl))).trans (mul_one _))⟩

/-- The ring homomorphism `f` applied to the coordinates of a pair of vectors. -/
def prodMapOp (f : S →+* R) (p q : ℕ) :
    ((Fin p → Sᵐᵒᵖ) × (Fin q → Sᵐᵒᵖ)) →ₛₗ[RingHom.op f] ((Fin p → Rᵐᵒᵖ) × (Fin q → Rᵐᵒᵖ)) where
  toFun z := (fun i => RingHom.op f (z.1 i), fun i => RingHom.op f (z.2 i))
  map_add' z w := Prod.ext (funext fun i => map_add (RingHom.op f) (z.1 i) (w.1 i))
    (funext fun i => map_add (RingHom.op f) (z.2 i) (w.2 i))
  map_smul' c z := Prod.ext (funext fun i => map_mul (RingHom.op f) c (z.1 i))
    (funext fun i => map_mul (RingHom.op f) c (z.2 i))

/-- The ring homomorphism applied to the coordinates sends standard basis vectors to standard
basis vectors. -/
theorem prodMapOp_basis (f : S →+* R) (p q : ℕ) (i : Fin (p + q)) :
    prodMapOp f p q ((((Pi.basisFun Sᵐᵒᵖ (Fin p)).prod (Pi.basisFun Sᵐᵒᵖ (Fin q))).reindex
      finSumFinEquiv) i) =
      (((Pi.basisFun Rᵐᵒᵖ (Fin p)).prod (Pi.basisFun Rᵐᵒᵖ (Fin q))).reindex finSumFinEquiv) i := by
  have hsingle : ∀ (r : ℕ) (j : Fin r), (fun i => RingHom.op f (Pi.basisFun Sᵐᵒᵖ (Fin r) j i)) =
      Pi.basisFun Rᵐᵒᵖ (Fin r) j := by
    intro r j
    funext i
    rw [Pi.basisFun_apply, Pi.basisFun_apply, Pi.single_apply, Pi.single_apply]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij, map_one]
    · rw [if_neg hij, if_neg hij, map_zero]
  rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
  rcases finSumFinEquiv.symm i with j | j
  · rw [Module.Basis.prod_apply, Module.Basis.prod_apply]
    exact Prod.ext (hsingle p j) (funext fun i => map_zero (RingHom.op f))
  · rw [Module.Basis.prod_apply, Module.Basis.prod_apply]
    exact Prod.ext (funext fun i => map_zero (RingHom.op f)) (hsingle q j)

/-- The base change of the simple complex scaled by `a` is the simple complex scaled by `f a`,
by a chain isomorphism that matches the bases. -/
def baseChangeScaledSimpleIso (f : S →+* R) (k : ℤ → ℕ) (hk : (Function.support k).Finite)
    (a : S) (b : R) (hb : f a = b) :
    ((scaledSimple k hk a).baseChange f).complex ≅ (scaledSimple k hk b).complex :=
  baseChangeIso f (scaledSimple k hk a) (scaledSimple k hk b) (fun _ => rfl)
    (fun n => prodMapOp f (k n) (k (n + 1))) (fun n i => prodMapOp_basis f (k n) (k (n + 1)) i)
    (fun n x => by
      obtain ⟨x, y⟩ := x
      refine (scaledSimple_d_apply k hk b n _ _).trans ?_
      refine (congrArg (prodMapOp f (k n) (k (n + 1))) (scaledSimple_d_apply k hk a n x y)).symm ▸ ?_
      refine Prod.ext (funext fun i => (map_zero (RingHom.op f)).symm) (funext fun i => ?_)
      show RingHom.op f (x i) * MulOpposite.op b = RingHom.op f (x i * MulOpposite.op a)
      rw [map_mul, ← hb]
      rfl)

/-- For a unit `u` with `f a = u`, the base change along `f` of the complex `S → S`, `x ↦ a x`,
in the degrees `1` and `0` has a simple stabilization with the torsion `[u]`. -/
theorem exists_simpleStabilization_baseChange_scaledSimple (f : S →+* R) (a : S) (u : Rˣ)
    (hu : f a = u) :
    ∃ s : ((scaledSimple (oneRank 1) (oneRank_finite 1) a).baseChange f).SimpleStabilization,
      isoTorsion s.iso s.rank_eq = ReducedK₁.unitClass u :=
  ⟨(scaledSimpleStab (oneRank 1) (oneRank_finite 1) u).transport
    (baseChangeScaledSimpleIso f (oneRank 1) (oneRank_finite 1) a u hu).symm (fun _ => rfl),
    (SimpleStabilization.isoTorsion_transport _ _ _).trans
      ((congrArg (isoTorsion (scaledSimpleStab (oneRank 1) (oneRank_finite 1) u).iso
        (scaledSimpleStab (oneRank 1) (oneRank_finite 1) u).rank_eq * ·)
          (isoTorsion_baseChangeIso_symm f _ _ (fun _ => rfl) _ _ _)).trans
        ((mul_one _).trans (isoTorsion_scaledSimpleStab_oneRank u)))⟩

/-- Every simple stabilization of the base change along `f` of the complex `S → S`, `x ↦ a x`,
in the degrees `1` and `0` has the torsion `[u]` for a unit `u` with `f a = u`. -/
theorem exists_unit_of_simpleStabilization_baseChange_scaledSimple (f : S →+* R) (a : S)
    (s : ((scaledSimple (oneRank 1) (oneRank_finite 1) a).baseChange f).SimpleStabilization) :
    ∃ u : Rˣ, f a = u ∧ isoTorsion s.iso s.rank_eq = ReducedK₁.unitClass u := by
  have h1 : isoTorsion (s.transport
      (baseChangeScaledSimpleIso f (oneRank 1) (oneRank_finite 1) a (f a) rfl) (fun _ => rfl)).iso
      (s.transport (baseChangeScaledSimpleIso f (oneRank 1) (oneRank_finite 1) a (f a) rfl)
        (fun _ => rfl)).rank_eq = isoTorsion s.iso s.rank_eq :=
    (SimpleStabilization.isoTorsion_transport s _ _).trans
      ((congrArg (isoTorsion s.iso s.rank_eq * ·) (isoTorsion_baseChangeIso f _ _
        (fun _ => rfl) _ _ _)).trans (mul_one _))
  obtain ⟨u, hu⟩ := isUnit_of_simpleStabilization_scaledSimple (f a) (s.transport
    (baseChangeScaledSimpleIso f (oneRank 1) (oneRank_finite 1) a (f a) rfl) (fun _ => rfl))
  exact ⟨u, hu.symm, h1.symm.trans (isoTorsion_eq_unitClass_of_scaledSimple (f a) u hu _)⟩

end BasedChainComplex
