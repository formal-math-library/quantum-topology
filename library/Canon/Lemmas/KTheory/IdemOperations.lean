import Canon.Lemmas.GradedModule.Examples
import Canon.Lemmas.KTheory.IdemK0

/-!
# Operations on the Grothendieck groups of graded rings, through idempotent matrices

Operations on homogeneous idempotent matrices and the homomorphisms they induce on the
Grothendieck groups `KTheory.GradedK0` of graded rings:

* `IdemModule.Datum.shiftBy`, with `T ^ a • [P] = [P{a}]`;
* `IdemModule.Datum.map` and `KTheory.GradedK0.mapHom`: the entrywise image under a
  degree-preserving multiplicative additive map `φ : B → A`, which need not preserve `1`. On
  modules this is induction along `φ`: the class of `B e` goes to the class of `A φ(e)`;
* `IdemModule.Datum.kron` and `KTheory.GradedK0.extProd`: the Kronecker product along a
  biadditive map `j : B × B' → A` that is multiplicative and adds degrees. On modules this is
  the outer tensor product followed by induction along `B ⊗ B' → A`;
* `IdemModule.Datum.dual` and `KTheory.GradedK0.dualHom`: the transpose twisted by a
  degree-preserving anti-multiplicative additive map `ψ : A → A`, with the shifts negated. On
  modules this is the dual `Hom_A(P, A)`, made a left module through `ψ`;
* `KTheory.GradedK0.gradedTrace`: the graded trace `[(d, p)] ↦ ∑ᵢ χ(p i i) T ^ (d i)` for a ring
  homomorphism `χ : A → K` to a commutative ring that vanishes in nonzero degrees. It shows that
  classes do not vanish.

The last part reduces graded rings such as a polynomial ring `K[x]` with `x` in positive degree
to `K`:

* `IdemModule.Equivalent.map_of_retraction`: for a degree-preserving idempotent ring
  endomorphism `ε` that fixes the elements of degree at most zero, a homogeneous idempotent
  matrix `p` is equivalent to `ε(p)`, because `p ε(p) + (1 - p) (1 - ε(p))` differs from `1` by
  a nilpotent matrix;
* `KTheory.GradedK0.mapHom_smul`, `KTheory.GradedK0.mapHom_of_regular`: `mapHom` is linear over
  the Laurent polynomials and sends the class of the ring to the class of the ring;
* `KTheory.GradedK0.mapHom_mapHom_of_retraction`: for such a retraction `A → B → A` the induced
  homomorphisms of Grothendieck groups are inverse to each other.
-/

universe u w u' w' u'' w''

open CategoryTheory GradedModuleCatB

namespace IdemModule

namespace Datum

section Basic

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} {ι κ : Type} [Fintype ι] [Fintype κ]

omit [AddSubgroupClass σ A] in
/-- Two homogeneous idempotent matrices with the same shifts and the same entries are
equal. -/
theorem ext' {P Q : Datum 𝒜 ι} (hs : P.shift = Q.shift) (hm : P.matrix = Q.matrix) : P = Q := by
  cases P
  cases Q
  cases hs
  cases hm
  rfl

/-- The same homogeneous idempotent matrix with all shifts raised by `a`. -/
def shiftBy (a : ℤ) (P : Datum 𝒜 ι) : Datum 𝒜 ι where
  shift i := P.shift i + a
  matrix := P.matrix
  idem := P.idem
  homog i j := by
    have h := P.homog i j
    rwa [add_sub_add_right_eq_sub]

/-- The homogeneous idempotent matrix with one entry `e`, an idempotent of degree `0`, and
shift `a`: the datum of the module `A e {a}`. -/
def single [SetLike.GradedMonoid 𝒜] (e : A) (he : e * e = e) (hdeg : e ∈ 𝒜 0) (a : ℤ) :
    Datum 𝒜 Unit where
  shift _ := a
  matrix := Matrix.of fun _ _ => e
  idem := by
    ext i j
    simp [Matrix.mul_apply, he]
  homog i j := by
    change e ∈ 𝒜 (a - a)
    rwa [sub_self]

end Basic

section Map

variable {B : Type u'} [Ring B] {σ' : Type w'} [SetLike σ' B] [AddSubgroupClass σ' B]
  {ℬ : ℤ → σ'}
variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The entrywise image of a homogeneous idempotent matrix under a degree-preserving
multiplicative additive map. -/
def map (φ : B →+ A) (hφ : ∀ a b, φ (a * b) = φ a * φ b)
    (hdeg : ∀ (m : ℤ) (a : B), a ∈ ℬ m → φ a ∈ 𝒜 m) (P : Datum ℬ ι) : Datum 𝒜 ι where
  shift := P.shift
  matrix := P.matrix.map φ
  idem := by rw [← map_mul_of_mul φ hφ, P.idem]
  homog := IsHomog.map hdeg P.homog

end Map

section Dual

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The transpose of a homogeneous idempotent matrix with a degree-preserving
anti-multiplicative additive map `ψ` applied to the entries, and the shifts negated. -/
def dual (ψ : A →+ A) (hψ : ∀ a b, ψ (a * b) = ψ b * ψ a)
    (hdeg : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → ψ a ∈ 𝒜 m) (P : Datum 𝒜 ι) : Datum 𝒜 ι where
  shift := -P.shift
  matrix := IdemModule.dual ψ P.matrix
  idem := by rw [← dual_mul ψ hψ, P.idem]
  homog := IsHomog.dual hdeg P.homog

end Dual

section Kron

variable {B : Type u'} [Ring B] {σ' : Type w'} [SetLike σ' B] [AddSubgroupClass σ' B]
  {ℬ : ℤ → σ'}
variable {B' : Type u''} [Ring B'] {σ'' : Type w''} [SetLike σ'' B'] [AddSubgroupClass σ'' B']
  {ℬ' : ℤ → σ''}
variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} {ι ι' : Type} [Fintype ι] [Fintype ι']

/-- The Kronecker product of two homogeneous idempotent matrices along a biadditive map `j`
that is multiplicative and adds degrees: the entry at `((i, i'), (k, k'))` is
`j (p i k) (p' i' k')`, and the shift at `(i, i')` is the sum of the shifts. -/
def kron (j : B →+ B' →+ A) (hj : ∀ a a' b b', j (a * a') (b * b') = j a b * j a' b')
    (hdeg : ∀ (m n : ℤ) (a : B) (b : B'), a ∈ ℬ m → b ∈ ℬ' n → j a b ∈ 𝒜 (m + n))
    (P : Datum ℬ ι) (P' : Datum ℬ' ι') : Datum 𝒜 (ι × ι') where
  shift := prodShift P.shift P'.shift
  matrix := IdemModule.kron j P.matrix P'.matrix
  idem := by rw [← kron_mul j hj, P.idem, P'.idem]
  homog := IsHomog.kron hdeg P.homog P'.homog

end Kron

end Datum

end IdemModule

namespace KTheory

namespace GradedK0

open IdemModule

section Basic

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜] {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Reindexing a homogeneous idempotent matrix along a bijection does not change its class. -/
theorem ofIdem_eq_of_reindex {P : Datum 𝒜 ι} {Q : Datum 𝒜 κ} (e : ι ≃ κ)
    (hs : P.shift ∘ e.symm = Q.shift) (hm : Matrix.reindex e e P.matrix = Q.matrix) :
    ofIdem P = ofIdem Q := by
  refine ofIdem_eq_of_equivalent ?_
  rw [← hs, ← hm]
  exact Equivalent.reindex P.idem P.homog e

/-- An integer constant acts on the Grothendieck group as the integer multiple. -/
theorem C_smul (c : ℤ) (x : GradedK0 𝒜) :
    (LaurentPolynomial.C c : LaurentPolynomial ℤ) • x = c • x :=
  SplitK0.C_smul c x

/-- The monomial `T ^ a` sends the class of a homogeneous idempotent matrix to the class of
the same matrix with all shifts raised by `a`. -/
theorem T_smul_ofIdem (a : ℤ) (P : Datum 𝒜 ι) :
    (LaurentPolynomial.T a : LaurentPolynomial ℤ) • ofIdem P = ofIdem (P.shiftBy a) := by
  refine (T_smul_of a P.obj).trans (of_iso (P := fgShift a P.obj) (Q := (P.shiftBy a).obj) ?_)
  refine isoOfLinearEquiv (M := P.module.shift a) (N := (P.shiftBy a).module)
    (LinearEquiv.refl A (carrier P.matrix)) fun n (x : carrier P.matrix) => ?_
  change (∀ i, (x : ι → A) i ∈ 𝒜 (n - a - P.shift i)) ↔
    ∀ i, (x : ι → A) i ∈ 𝒜 (n - (P.shift i + a))
  refine forall_congr' fun i => ?_
  rw [show n - a - P.shift i = n - (P.shift i + a) by ring]

end Basic

section Map

variable {B : Type u'} [Ring B] {σ' : Type w'} [SetLike σ' B] [AddSubgroupClass σ' B]
  {ℬ : ℤ → σ'} [GradedRing ℬ]
variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜] {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The homomorphism of Grothendieck groups induced by a degree-preserving multiplicative
additive map `φ : B → A` of graded rings, which need not preserve `1`: the class of the module
cut out by a homogeneous idempotent matrix `p` goes to the class of the module cut out by the
entrywise image `φ(p)`. -/
noncomputable def mapHom (φ : B →+ A) (hφ : ∀ a b, φ (a * b) = φ a * φ b)
    (hdeg : ∀ (m : ℤ) (a : B), a ∈ ℬ m → φ a ∈ 𝒜 m) : GradedK0 ℬ →+ GradedK0 𝒜 :=
  liftIdem (fun _ _ P => ofIdem (P.map φ hφ hdeg))
    (fun _ _ _ _ _ _ h => ofIdem_eq_of_equivalent (Equivalent.map φ hφ hdeg h))
    (fun _ _ _ _ P Q => by
      rw [← ofIdem_sum]
      exact congrArg ofIdem (Datum.ext' rfl (map_fromBlocks φ P.matrix Q.matrix)))

/-- The value of `mapHom` on the class of a homogeneous idempotent matrix. -/
theorem mapHom_ofIdem (φ : B →+ A) (hφ : ∀ a b, φ (a * b) = φ a * φ b)
    (hdeg : ∀ (m : ℤ) (a : B), a ∈ ℬ m → φ a ∈ 𝒜 m) (P : Datum ℬ ι) :
    mapHom φ hφ hdeg (ofIdem P) = ofIdem (P.map φ hφ hdeg) :=
  liftIdem_ofIdem _ _ _ P

end Map

section Dual

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜] {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The homomorphism of the Grothendieck group induced by a degree-preserving
anti-multiplicative additive map `ψ : A → A`: the class of the module cut out by a homogeneous
idempotent matrix `p` with shifts `d` goes to the class of the module cut out by the transpose
of `ψ(p)` with shifts `-d`. -/
noncomputable def dualHom (ψ : A →+ A) (hψ : ∀ a b, ψ (a * b) = ψ b * ψ a)
    (hdeg : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → ψ a ∈ 𝒜 m) : GradedK0 𝒜 →+ GradedK0 𝒜 :=
  liftIdem (fun _ _ P => ofIdem (P.dual ψ hψ hdeg))
    (fun _ _ _ _ _ _ h => ofIdem_eq_of_equivalent (Equivalent.dual ψ hψ hdeg h))
    (fun _ _ _ _ P Q => by
      rw [← ofIdem_sum]
      refine congrArg ofIdem (Datum.ext' ?_ (dual_fromBlocks ψ P.matrix Q.matrix))
      funext i
      cases i <;> rfl)

/-- The value of `dualHom` on the class of a homogeneous idempotent matrix. -/
theorem dualHom_ofIdem (ψ : A →+ A) (hψ : ∀ a b, ψ (a * b) = ψ b * ψ a)
    (hdeg : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → ψ a ∈ 𝒜 m) (P : Datum 𝒜 ι) :
    dualHom ψ hψ hdeg (ofIdem P) = ofIdem (P.dual ψ hψ hdeg) :=
  liftIdem_ofIdem _ _ _ P

/-- The duality `dualHom` turns the shift by `a` into the shift by `-a`. -/
theorem dualHom_T_smul (ψ : A →+ A) (hψ : ∀ a b, ψ (a * b) = ψ b * ψ a)
    (hdeg : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → ψ a ∈ 𝒜 m) (a : ℤ) (x : GradedK0 𝒜) :
    dualHom ψ hψ hdeg ((LaurentPolynomial.T a : LaurentPolynomial ℤ) • x) =
      (LaurentPolynomial.T (-a) : LaurentPolynomial ℤ) • dualHom ψ hψ hdeg x := by
  have hx : (dualHom ψ hψ hdeg).comp
      (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T a : LaurentPolynomial ℤ)) =
      (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T (-a) : LaurentPolynomial ℤ)).comp
        (dualHom ψ hψ hdeg) := by
    refine hom_ext_ofIdem fun n P => ?_
    simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, T_smul_ofIdem,
      dualHom_ofIdem]
    refine congrArg ofIdem (Datum.ext' ?_ rfl)
    funext i
    simp only [Datum.dual, Datum.shiftBy, Pi.neg_apply]
    ring
  exact DFunLike.congr_fun hx x

end Dual

section Kron

variable {B : Type u'} [Ring B] {σ' : Type w'} [SetLike σ' B] [AddSubgroupClass σ' B]
  {ℬ : ℤ → σ'} [GradedRing ℬ]
variable {B' : Type u''} [Ring B'] {σ'' : Type w''} [SetLike σ'' B'] [AddSubgroupClass σ'' B']
  {ℬ' : ℤ → σ''} [GradedRing ℬ']
variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜] {ι ι' : Type} [Fintype ι] [Fintype ι']

/-- The product of Grothendieck groups induced by a biadditive map `j : B × B' → A` of graded
rings that is multiplicative, `j (a a') (b b') = j a b * j a' b'`, and adds degrees: the
classes of the modules cut out by homogeneous idempotent matrices `p` and `p'` go to the class
of the module cut out by their Kronecker product along `j`. -/
noncomputable def extProd (j : B →+ B' →+ A)
    (hj : ∀ a a' b b', j (a * a') (b * b') = j a b * j a' b')
    (hdeg : ∀ (m n : ℤ) (a : B) (b : B'), a ∈ ℬ m → b ∈ ℬ' n → j a b ∈ 𝒜 (m + n)) :
    GradedK0 ℬ →+ GradedK0 ℬ' →+ GradedK0 𝒜 :=
  liftIdem₂ (fun _ _ _ _ P P' => ofIdem (P.kron j hj hdeg P'))
    (fun _ _ _ _ _ _ _ _ P' h => ofIdem_eq_of_equivalent
      (Equivalent.kron hj hdeg h (Equivalent.refl P'.idem P'.homog)))
    (fun _ _ _ _ _ _ P _ _ h => ofIdem_eq_of_equivalent
      (Equivalent.kron hj hdeg (Equivalent.refl P.idem P.homog) h))
    (fun ι κ ι' _ _ _ P Q P' => by
      rw [← ofIdem_sum]
      exact ofIdem_eq_of_reindex (Equiv.sumProdDistrib ι κ ι')
        (prodShift_sum_elim_left P.shift Q.shift P'.shift)
        (kron_fromBlocks_left j P.matrix Q.matrix P'.matrix))
    (fun ι ι' κ' _ _ _ P P' Q' => by
      rw [← ofIdem_sum]
      exact ofIdem_eq_of_reindex (Equiv.prodSumDistrib ι ι' κ')
        (prodShift_sum_elim_right P.shift P'.shift Q'.shift)
        (kron_fromBlocks_right j P.matrix P'.matrix Q'.matrix))

/-- The value of `extProd` on the classes of two homogeneous idempotent matrices. -/
theorem extProd_ofIdem (j : B →+ B' →+ A)
    (hj : ∀ a a' b b', j (a * a') (b * b') = j a b * j a' b')
    (hdeg : ∀ (m n : ℤ) (a : B) (b : B'), a ∈ ℬ m → b ∈ ℬ' n → j a b ∈ 𝒜 (m + n))
    (P : Datum ℬ ι) (P' : Datum ℬ' ι') :
    extProd j hj hdeg (ofIdem P) (ofIdem P') = ofIdem (P.kron j hj hdeg P') :=
  liftIdem₂_ofIdem _ _ _ _ _ P P'

/-- The product `extProd` commutes with the shifts in the first variable. -/
theorem extProd_T_smul_left (j : B →+ B' →+ A)
    (hj : ∀ a a' b b', j (a * a') (b * b') = j a b * j a' b')
    (hdeg : ∀ (m n : ℤ) (a : B) (b : B'), a ∈ ℬ m → b ∈ ℬ' n → j a b ∈ 𝒜 (m + n))
    (a : ℤ) (x : GradedK0 ℬ) (y : GradedK0 ℬ') :
    extProd j hj hdeg ((LaurentPolynomial.T a : LaurentPolynomial ℤ) • x) y =
      (LaurentPolynomial.T a : LaurentPolynomial ℤ) • extProd j hj hdeg x y := by
  have hx : (extProd j hj hdeg).comp
      (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T a : LaurentPolynomial ℤ)) =
      (AddMonoidHom.compHom
        (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T a : LaurentPolynomial ℤ))).comp
        (extProd j hj hdeg) := by
    refine hom_ext_ofIdem fun n P => hom_ext_ofIdem fun n' P' => ?_
    simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, T_smul_ofIdem,
      extProd_ofIdem, AddMonoidHom.compHom_apply_apply]
    refine congrArg ofIdem (Datum.ext' ?_ rfl)
    funext i
    simp only [Datum.kron, Datum.shiftBy, prodShift]
    ring
  exact DFunLike.congr_fun (DFunLike.congr_fun hx x) y

/-- The product `extProd` commutes with the shifts in the second variable. -/
theorem extProd_T_smul_right (j : B →+ B' →+ A)
    (hj : ∀ a a' b b', j (a * a') (b * b') = j a b * j a' b')
    (hdeg : ∀ (m n : ℤ) (a : B) (b : B'), a ∈ ℬ m → b ∈ ℬ' n → j a b ∈ 𝒜 (m + n))
    (a : ℤ) (x : GradedK0 ℬ) (y : GradedK0 ℬ') :
    extProd j hj hdeg x ((LaurentPolynomial.T a : LaurentPolynomial ℤ) • y) =
      (LaurentPolynomial.T a : LaurentPolynomial ℤ) • extProd j hj hdeg x y := by
  have hx : (AddMonoidHom.compHom'
      (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T a : LaurentPolynomial ℤ))).comp
        (extProd j hj hdeg) =
      (AddMonoidHom.compHom
        (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T a : LaurentPolynomial ℤ))).comp
        (extProd j hj hdeg) := by
    refine hom_ext_ofIdem fun n P => hom_ext_ofIdem fun n' P' => ?_
    simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, T_smul_ofIdem,
      extProd_ofIdem, AddMonoidHom.compHom_apply_apply, AddMonoidHom.compHom'_apply_apply]
    refine congrArg ofIdem (Datum.ext' ?_ rfl)
    funext i
    simp only [Datum.kron, Datum.shiftBy, prodShift]
    ring
  exact DFunLike.congr_fun (DFunLike.congr_fun hx x) y

/-- The product `extProd` is linear over the Laurent polynomials in the first variable. -/
theorem extProd_smul_left (j : B →+ B' →+ A)
    (hj : ∀ a a' b b', j (a * a') (b * b') = j a b * j a' b')
    (hdeg : ∀ (m n : ℤ) (a : B) (b : B'), a ∈ ℬ m → b ∈ ℬ' n → j a b ∈ 𝒜 (m + n))
    (r : LaurentPolynomial ℤ) (x : GradedK0 ℬ) (y : GradedK0 ℬ') :
    extProd j hj hdeg (r • x) y = r • extProd j hj hdeg x y := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, add_smul, map_add, AddMonoidHom.add_apply, hp, hq]
  | C_mul_T n c =>
    rw [mul_smul, mul_smul, C_smul, C_smul, map_zsmul, AddMonoidHom.zsmul_apply,
      extProd_T_smul_left]

/-- The product `extProd` is linear over the Laurent polynomials in the second variable. -/
theorem extProd_smul_right (j : B →+ B' →+ A)
    (hj : ∀ a a' b b', j (a * a') (b * b') = j a b * j a' b')
    (hdeg : ∀ (m n : ℤ) (a : B) (b : B'), a ∈ ℬ m → b ∈ ℬ' n → j a b ∈ 𝒜 (m + n))
    (r : LaurentPolynomial ℤ) (x : GradedK0 ℬ) (y : GradedK0 ℬ') :
    extProd j hj hdeg x (r • y) = r • extProd j hj hdeg x y := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, add_smul, map_add, hp, hq]
  | C_mul_T n c =>
    rw [mul_smul, mul_smul, C_smul, C_smul, map_zsmul, extProd_T_smul_right]

end Kron

section Trace

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜] {ι : Type} [Fintype ι]
variable {K : Type*} [CommRing K]

/-- The graded trace on the Grothendieck group of a graded ring `A`, for a ring homomorphism
`χ : A → K` to a commutative ring that vanishes on the elements of nonzero degree: the class of
the module cut out by a homogeneous idempotent matrix `p` with shifts `d` goes to the Laurent
polynomial `∑ᵢ χ(p i i) T ^ (d i)`. -/
noncomputable def gradedTrace (χ : A →+* K)
    (hχ : ∀ (m : ℤ) (a : A), m ≠ 0 → a ∈ 𝒜 m → χ a = 0) :
    GradedK0 𝒜 →+ LaurentPolynomial K :=
  liftIdem
    (fun ι _ P => ∑ i, LaurentPolynomial.C (χ (P.matrix i i)) * LaurentPolynomial.T (P.shift i))
    (by
      rintro ι ι' _ _ P P' ⟨u, v, hu, hv, huv, hvu⟩
      rw [← huv, ← hvu]
      simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      by_cases h : P.shift i = P'.shift j
      · rw [h, mul_comm (LaurentPolynomial.C (χ (u i j)))]
      · rw [hχ _ _ (sub_ne_zero.mpr h) (hu i j), map_zero, zero_mul, mul_zero, zero_mul,
          zero_mul])
    (by
      intro ι ι' _ _ P P'
      rw [Fintype.sum_sum_type]
      rfl)

/-- The graded trace of the class of the module cut out by a homogeneous idempotent matrix. -/
theorem gradedTrace_ofMatrix (χ : A →+* K)
    (hχ : ∀ (m : ℤ) (a : A), m ≠ 0 → a ∈ 𝒜 m → χ a = 0) (d : ι → ℤ) (p : Matrix ι ι A)
    (hp : p * p = p) (hd : IsHomog 𝒜 d d p) :
    gradedTrace χ hχ (ofMatrix d p hp hd) =
      ∑ i, LaurentPolynomial.C (χ (p i i)) * LaurentPolynomial.T (d i) :=
  liftIdem_ofIdem _ _ _ ⟨d, p, hp, hd⟩

/-- The graded trace turns the shift of the grading by `a` into multiplication by `T ^ a`. -/
theorem gradedTrace_T_smul (χ : A →+* K)
    (hχ : ∀ (m : ℤ) (a : A), m ≠ 0 → a ∈ 𝒜 m → χ a = 0) (a : ℤ) (x : GradedK0 𝒜) :
    gradedTrace χ hχ ((LaurentPolynomial.T a : LaurentPolynomial ℤ) • x) =
      LaurentPolynomial.T a * gradedTrace χ hχ x := by
  have key : (gradedTrace χ hχ).comp
      (DistribSMul.toAddMonoidHom (GradedK0 𝒜) (LaurentPolynomial.T a : LaurentPolynomial ℤ)) =
      (AddMonoidHom.mulLeft (LaurentPolynomial.T a : LaurentPolynomial K)).comp
        (gradedTrace χ hχ) := by
    refine hom_ext_ofIdem fun n P => ?_
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply,
      T_smul_ofIdem, ofIdem_eq_ofMatrix, ofIdem_eq_ofMatrix, gradedTrace_ofMatrix,
      gradedTrace_ofMatrix, AddMonoidHom.coe_mulLeft, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change LaurentPolynomial.C (χ (P.matrix i i)) * LaurentPolynomial.T (P.shift i + a) = _
    rw [LaurentPolynomial.T_add]
    ring
  exact DFunLike.congr_fun key x

end Trace

end GradedK0

end KTheory

namespace IdemModule

section Homog

variable {A : Type*} [Ring A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℤ → σ)
variable {ι ι' : Type*}

/-- The identity matrix is homogeneous. -/
theorem IsHomog.one [DecidableEq ι] [SetLike.GradedOne 𝒜] (d : ι → ℤ) :
    IsHomog 𝒜 d d (1 : Matrix ι ι A) := by
  intro i j
  by_cases h : i = j
  · subst h
    rw [Matrix.one_apply_eq, sub_self]
    exact SetLike.GradedOne.one_mem
  · rw [Matrix.one_apply_ne h]
    exact zero_mem _

variable {𝒜}

/-- A sum of homogeneous matrices is homogeneous. -/
theorem IsHomog.add {d : ι → ℤ} {d' : ι' → ℤ} {u v : Matrix ι ι' A} (hu : IsHomog 𝒜 d d' u)
    (hv : IsHomog 𝒜 d d' v) : IsHomog 𝒜 d d' (u + v) :=
  fun i j => add_mem (hu i j) (hv i j)

/-- A difference of homogeneous matrices is homogeneous. -/
theorem IsHomog.sub {d : ι → ℤ} {d' : ι' → ℤ} {u v : Matrix ι ι' A} (hu : IsHomog 𝒜 d d' u)
    (hv : IsHomog 𝒜 d d' v) : IsHomog 𝒜 d d' (u - v) :=
  fun i j => sub_mem (hu i j) (hv i j)

/-- A finite sum of homogeneous matrices is homogeneous. -/
theorem IsHomog.sum {κ : Type*} {d : ι → ℤ} {d' : ι' → ℤ} (s : Finset κ)
    {f : κ → Matrix ι ι' A} (h : ∀ k ∈ s, IsHomog 𝒜 d d' (f k)) :
    IsHomog 𝒜 d d' (∑ k ∈ s, f k) := by
  intro i j
  rw [Matrix.sum_apply]
  exact sum_mem fun k hk => h k hk i j

/-- A power of a homogeneous square matrix is homogeneous. -/
theorem IsHomog.pow [Fintype ι] [DecidableEq ι] [SetLike.GradedMonoid 𝒜] {d : ι → ℤ}
    {u : Matrix ι ι A} (hu : IsHomog 𝒜 d d u) (k : ℕ) : IsHomog 𝒜 d d (u ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact IsHomog.one 𝒜 d
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul 𝒜 hu

end Homog

section Nilpotent

variable {A : Type*} [Ring A] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A square matrix whose nonzero entries strictly lower a shift is nilpotent. -/
theorem exists_pow_eq_zero_of_lt {d : ι → ℤ} {n : Matrix ι ι A}
    (hn : ∀ i j, n i j ≠ 0 → d j < d i) : ∃ N : ℕ, n ^ N = 0 := by
  have key : ∀ (k : ℕ) (i j : ι), (n ^ k) i j ≠ 0 → d j + k ≤ d i := by
    intro k
    induction k with
    | zero =>
      intro i j h
      by_cases hij : i = j
      · subst hij
        simp
      · rw [pow_zero, Matrix.one_apply_ne hij] at h
        exact absurd rfl h
    | succ k ih =>
      intro i j h
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have h1 := ih i l (left_ne_zero_of_mul hl)
      have h2 := hn l j (right_ne_zero_of_mul hl)
      push_cast
      omega
  refine ⟨(Finset.univ.sup fun x : ι × ι => (d x.1 - d x.2).toNat) + 1, ?_⟩
  ext i j
  by_contra h
  have h1 := key _ i j h
  have h2 : (d i - d j).toNat ≤ Finset.univ.sup fun x : ι × ι => (d x.1 - d x.2).toNat :=
    Finset.le_sup (f := fun x : ι × ι => (d x.1 - d x.2).toNat) (Finset.mem_univ (i, j))
  push_cast at h1
  omega

end Nilpotent

section Conjugate

variable {A : Type*} [Ring A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℤ → σ}
  [GradedRing 𝒜]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two homogeneous idempotent matrices `p`, `q` with the same shifts are equivalent when the
nonzero entries of `p + q - 2 p q = 1 - (p q + (1 - p) (1 - q))` strictly lower the shift: then
`w = p q + (1 - p) (1 - q)` is invertible, with a homogeneous inverse, and `p w = w q`. -/
theorem Equivalent.of_sub_lt {d : ι → ℤ} {p q : Matrix ι ι A} (hp : p * p = p) (hq : q * q = q)
    (hhp : IsHomog 𝒜 d d p) (hhq : IsHomog 𝒜 d d q)
    (hn : ∀ i j, (1 - (p * q + (1 - p) * (1 - q))) i j ≠ 0 → d j < d i) :
    Equivalent 𝒜 d p d q := by
  obtain ⟨N, hN⟩ := exists_pow_eq_zero_of_lt hn
  set w : Matrix ι ι A := p * q + (1 - p) * (1 - q) with hw
  have hhw : IsHomog 𝒜 d d w :=
    (hhp.mul 𝒜 hhq).add (((IsHomog.one 𝒜 d).sub hhp).mul 𝒜 ((IsHomog.one 𝒜 d).sub hhq))
  set g : Matrix ι ι A := ∑ k ∈ Finset.range N, (1 - w) ^ k with hg
  have hhg : IsHomog 𝒜 d d g :=
    IsHomog.sum _ fun k _ => ((IsHomog.one 𝒜 d).sub hhw).pow k
  have hwg : w * g = 1 := by
    have h := mul_neg_geom_sum (1 - w) N
    rwa [sub_sub_cancel, hN, sub_zero] at h
  have hgw : g * w = 1 := by
    have h := geom_sum_mul_neg (1 - w) N
    rwa [sub_sub_cancel, hN, sub_zero] at h
  have h1 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  have h2 : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq, sub_self]
  have hpw : p * w = p * q := by
    rw [hw, mul_add, ← mul_assoc, hp, ← mul_assoc p (1 - p), h1, zero_mul, add_zero]
  have hwq : w * q = p * q := by
    rw [hw, add_mul, mul_assoc, hq, mul_assoc (1 - p), h2, mul_zero, add_zero]
  refine ⟨p * w, g * p, hhp.mul 𝒜 hhw, hhg.mul 𝒜 hhp, ?_, ?_⟩
  · calc p * w * (g * p) = p * (w * g) * p := by simp only [mul_assoc]
      _ = p := by rw [hwg, mul_one, hp]
  · calc g * p * (p * w) = g * (p * p) * w := by simp only [mul_assoc]
      _ = g * (w * q) := by rw [hp, mul_assoc, hpw, hwq]
      _ = q := by rw [← mul_assoc, hgw, one_mul]

/-- For a degree-preserving idempotent ring endomorphism `ε` of a graded ring that fixes the
elements of degree at most zero (as the constant term of a polynomial ring does), every
homogeneous idempotent matrix is equivalent to its image under `ε`. -/
theorem Equivalent.map_of_retraction (ε : A →+* A) (hε : ∀ a, ε (ε a) = ε a)
    (hdeg : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → ε a ∈ 𝒜 m)
    (hfix : ∀ (m : ℤ) (a : A), m ≤ 0 → a ∈ 𝒜 m → ε a = a)
    {d : ι → ℤ} {p : Matrix ι ι A} (hp : p * p = p) (hhp : IsHomog 𝒜 d d p) :
    Equivalent 𝒜 d p d (p.map ε) := by
  have hq : p.map ε * p.map ε = p.map ε := by
    rw [← RingHom.mapMatrix_apply, ← map_mul, hp]
  have hhq : IsHomog 𝒜 d d (p.map ε) := hhp.map hdeg
  refine Equivalent.of_sub_lt hp hq hhp hhq fun i j hij => ?_
  by_contra hlt
  have hmem : (1 - (p * p.map ε + (1 - p) * (1 - p.map ε))) i j ∈ 𝒜 (d i - d j) :=
    ((IsHomog.one 𝒜 d).sub ((hhp.mul 𝒜 hhq).add
      (((IsHomog.one 𝒜 d).sub hhp).mul 𝒜 ((IsHomog.one 𝒜 d).sub hhq)))) i j
  have h0 : (1 - (p * p.map ε + (1 - p) * (1 - p.map ε))).map ε = 0 := by
    have hεε : (p.map ε).map ε = p.map ε := by
      ext i j
      exact hε _
    rw [← RingHom.mapMatrix_apply, map_sub, map_add, map_mul, map_mul, map_sub, map_sub, map_one,
      RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hεε, hq, sub_mul, one_mul, mul_sub,
      mul_one, hq, sub_self, sub_zero, add_sub_cancel, sub_self]
  have h1 : ε ((1 - (p * p.map ε + (1 - p) * (1 - p.map ε))) i j) = 0 :=
    congrFun (congrFun h0 i) j
  exact hij ((hfix _ _ (by omega) hmem).symm.trans h1)

end Conjugate

end IdemModule

namespace KTheory

namespace GradedK0

open IdemModule LaurentPolynomial

section Regular

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- The class of the ring, as a graded module over itself, is the class of the module cut out
by the matrix of size one with entry `1` and shift `0`. -/
theorem of_regular_eq_ofIdem :
    of (regular 𝒜) isFGProjective_regular =
      ofIdem (Datum.single (𝒜 := 𝒜) 1 (one_mul 1) SetLike.GradedOne.one_mem 0) := by
  let e : A ≃ₗ[A] IdemModule.carrier (Matrix.of fun _ _ : Unit => (1 : A)) :=
    { toFun := fun a => ⟨fun _ => a, by
        rw [IdemModule.mem_carrier]
        funext j
        simp [Matrix.vecMul, dotProduct]⟩
      map_add' := fun a b => rfl
      map_smul' := fun r a => rfl
      invFun := fun v => v.1 ()
      left_inv := fun a => rfl
      right_inv := fun v => Subtype.ext (funext fun _ => rfl) }
  refine of_eq_of_iso (isoOfLinearEquiv (M := regular 𝒜)
    (N := (Datum.single (𝒜 := 𝒜) 1 (one_mul 1) SetLike.GradedOne.one_mem 0).module) e
    fun n x => ⟨fun hx i => ?_, fun hx => ?_⟩) _ _
  · change x ∈ 𝒜 (n - 0)
    rw [sub_zero]
    exact hx
  · have h : x ∈ 𝒜 (n - 0) := hx ()
    rw [sub_zero] at h
    exact h

end Regular

section MapHom

variable {B : Type u'} [Ring B] {σ' : Type w'} [SetLike σ' B] [AddSubgroupClass σ' B]
  {ℬ : ℤ → σ'} [GradedRing ℬ]
variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- The homomorphism `mapHom` commutes with the shifts of the grading. -/
theorem mapHom_T_smul (φ : B →+ A) (hφ : ∀ a b, φ (a * b) = φ a * φ b)
    (hdeg : ∀ (m : ℤ) (a : B), a ∈ ℬ m → φ a ∈ 𝒜 m) (a : ℤ) (x : GradedK0 ℬ) :
    mapHom φ hφ hdeg ((T a : LaurentPolynomial ℤ) • x) =
      (T a : LaurentPolynomial ℤ) • mapHom φ hφ hdeg x := by
  have key : (mapHom φ hφ hdeg).comp
      (DistribSMul.toAddMonoidHom (GradedK0 ℬ) (T a : LaurentPolynomial ℤ)) =
      (DistribSMul.toAddMonoidHom (GradedK0 𝒜) (T a : LaurentPolynomial ℤ)).comp
        (mapHom φ hφ hdeg) := by
    refine hom_ext_ofIdem fun n P => ?_
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply,
      DistribSMul.toAddMonoidHom_apply, T_smul_ofIdem, mapHom_ofIdem, mapHom_ofIdem,
      T_smul_ofIdem]
    rfl
  exact DFunLike.congr_fun key x

/-- The homomorphism `mapHom` is linear over the Laurent polynomials. -/
theorem mapHom_smul (φ : B →+ A) (hφ : ∀ a b, φ (a * b) = φ a * φ b)
    (hdeg : ∀ (m : ℤ) (a : B), a ∈ ℬ m → φ a ∈ 𝒜 m) (r : LaurentPolynomial ℤ)
    (x : GradedK0 ℬ) : mapHom φ hφ hdeg (r • x) = r • mapHom φ hφ hdeg x := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, add_smul, map_add, hp, hq]
  | C_mul_T n c => rw [mul_smul, mul_smul, C_smul, C_smul, map_zsmul, mapHom_T_smul]

/-- A degree-preserving multiplicative additive map that preserves `1` sends the class of the
ring to the class of the ring. -/
theorem mapHom_of_regular (φ : B →+ A) (hφ : ∀ a b, φ (a * b) = φ a * φ b)
    (hdeg : ∀ (m : ℤ) (a : B), a ∈ ℬ m → φ a ∈ 𝒜 m) (h1 : φ 1 = 1) :
    mapHom φ hφ hdeg (of (regular ℬ) isFGProjective_regular) =
      of (regular 𝒜) isFGProjective_regular := by
  rw [of_regular_eq_ofIdem, of_regular_eq_ofIdem, mapHom_ofIdem]
  refine congrArg ofIdem (Datum.ext' rfl ?_)
  ext i j
  exact h1

/-- If `χ ∘ φ` is the identity, the homomorphism induced by `χ` is a left inverse of the one
induced by `φ`. -/
theorem mapHom_mapHom_of_leftInverse (φ : B →+ A) (hφ : ∀ a b, φ (a * b) = φ a * φ b)
    (hdeg : ∀ (m : ℤ) (a : B), a ∈ ℬ m → φ a ∈ 𝒜 m) (χ : A →+ B)
    (hχ : ∀ a b, χ (a * b) = χ a * χ b) (hdeg' : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → χ a ∈ ℬ m)
    (h : ∀ b, χ (φ b) = b) (y : GradedK0 ℬ) :
    mapHom χ hχ hdeg' (mapHom φ hφ hdeg y) = y := by
  have key : (mapHom χ hχ hdeg').comp (mapHom φ hφ hdeg) = AddMonoidHom.id _ := by
    refine hom_ext_ofIdem fun n P => ?_
    rw [AddMonoidHom.comp_apply, mapHom_ofIdem, mapHom_ofIdem, AddMonoidHom.id_apply]
    refine congrArg ofIdem (Datum.ext' rfl ?_)
    ext i j
    exact h _
  exact DFunLike.congr_fun key y

/-- Let `φ : B → A` and `χ : A → B` be degree-preserving multiplicative additive maps of
graded rings such that `φ ∘ χ` fixes the elements of `A` of degree at most zero and `χ ∘ φ` is
the identity, as for the constants and the constant term of a polynomial ring. Then the
homomorphism induced by `φ` is a left inverse of the one induced by `χ`: every finitely
generated graded projective `A`-module is extended from `B`, up to its class. -/
theorem mapHom_mapHom_of_retraction (φ : B →+ A) (hφ : ∀ a b, φ (a * b) = φ a * φ b)
    (hdeg : ∀ (m : ℤ) (a : B), a ∈ ℬ m → φ a ∈ 𝒜 m) (χ : A →+ B)
    (hχ : ∀ a b, χ (a * b) = χ a * χ b) (hdeg' : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → χ a ∈ ℬ m)
    (h : ∀ b, χ (φ b) = b) (hfix : ∀ (m : ℤ) (a : A), m ≤ 0 → a ∈ 𝒜 m → φ (χ a) = a)
    (x : GradedK0 𝒜) : mapHom φ hφ hdeg (mapHom χ hχ hdeg' x) = x := by
  classical
  let ε : A →+* A :=
    { toFun := fun a => φ (χ a)
      map_one' := hfix 0 1 le_rfl SetLike.GradedOne.one_mem
      map_mul' := fun a b => by rw [hχ, hφ]
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun a b => by rw [map_add, map_add] }
  have key : (mapHom φ hφ hdeg).comp (mapHom χ hχ hdeg') = AddMonoidHom.id _ := by
    refine hom_ext_ofIdem fun n P => ?_
    rw [AddMonoidHom.comp_apply, mapHom_ofIdem, mapHom_ofIdem, AddMonoidHom.id_apply]
    refine (ofIdem_eq_of_equivalent ?_).symm
    exact Equivalent.map_of_retraction (𝒜 := 𝒜) ε (fun a => congrArg φ (h (χ a)))
      (fun m a ha => hdeg m _ (hdeg' m a ha)) hfix P.idem P.homog
  exact DFunLike.congr_fun key x

end MapHom

end GradedK0

end KTheory
