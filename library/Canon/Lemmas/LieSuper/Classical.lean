import Canon.LieSuper.Classical
import Canon.Lemmas.LieSuper.OfSubmodule
import Canon.Lemmas.LieSuper.Subquotient
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Lemmas on subquotients and on the classical families of Lie superalgebras

* A Lie superalgebra that is a subquotient `S / (S ∩ Z)` of given data is determined by the data
  up to isomorphism, and every Lie superalgebra isomorphic to it is such a subquotient.
* The Lie superalgebra `LieSuperalgebraB.ofSubmodule` of a graded subspace of a superalgebra
  closed under the supercommutator is a subquotient with `Z = ⊥`.
* The bracket `LieSuperalgebraB.dTwoOneBracket` makes `sl(2) × sl(2) × sl(2) × (k² ⊗ k² ⊗ k²)` a
  Lie superalgebra, `LieSuperalgebraB.dTwoOne`, when its three parameters add up to zero.
* The matrices that preserve an even form in the graded sense, in particular those of
  `LieSuperalgebraB.ospSubmodule`, form a graded subspace closed under the supercommutator.
* The quotient of a graded subspace closed under the supercommutator by a central even element is
  a Lie superalgebra, `LieSuperalgebraB.modCentral`, realised on the kernel of a linear form; this
  gives `psl(n|n)` on the matrices of supertrace and trace zero.
* A Lie algebra `G`, a module `M` over it and a symmetric equivariant pairing `M × M → G` whose
  cyclic sum of actions vanishes make `G × M` a Lie superalgebra, `LieSuperalgebraB.ofPairing`.
* For a Lie algebra `K` and a `K`-module `V` with an invariant symmetric form and an equivariant
  pairing `Φ : V × V → K` that satisfy one cubic identity, `LieSuperalgebraB.planeExtension` is
  the Lie superalgebra `sl(2) ⊕ K ⊕ (k² ⊗ V)`; over a field it is simple when the form is
  non-degenerate, `K` acts faithfully and the values of `Φ` generate `K` as an ideal.  When `K`
  is a Lie algebra of matrices and `V = k^d` with the dot product, it is the subquotient by zero
  of `LieSuperalgebraB.planeSubmodule` under `LieSuperalgebraB.planeBracket`.
-/

namespace LieSuperalgebraB

variable {R : Type*} {L L' M : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup L'] [Module R L'] [AddCommGroup M] [Module R M]

/-! ### Subquotients -/

/-- An element of a Lie superalgebra that is both even and odd is zero. -/
theorem eq_zero_of_mem_part_zero_of_mem_part_one (g : LieSuperalgebraB R L) {x : L}
    (h0 : x ∈ g.part 0) (h1 : x ∈ g.part 1) : x = 0 := by
  have h : x ∈ g.part 0 ⊓ g.part 1 := ⟨h0, h1⟩
  rwa [g.isCompl.inf_eq_bot, Submodule.mem_bot] at h

/-- In a subquotient, every homogeneous element of `g` is the image of a homogeneous element of
`S` of the same degree. -/
theorem exists_homogeneous_preimage (g : LieSuperalgebraB R L) {p : ZMod 2 → Submodule R M}
    {S : Submodule R M} (hgr : S ≤ (S ⊓ p 0) ⊔ (S ⊓ p 1)) {φ : S →ₗ[R] L}
    (hφs : Function.Surjective φ)
    (hφp : ∀ (i : ZMod 2) (x : S), (x : M) ∈ p i → φ x ∈ g.part i) {i : ZMod 2} {y : L}
    (hy : y ∈ g.part i) : ∃ x : S, (x : M) ∈ p i ∧ φ x = y := by
  obtain ⟨x, rfl⟩ := hφs y
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hgr x.2)
  have hx : x = (⟨u, hu.1⟩ : S) + ⟨v, hv.1⟩ := Subtype.ext huv.symm
  have h0 := hφp 0 ⟨u, hu.1⟩ hu.2
  have h1 := hφp 1 ⟨v, hv.1⟩ hv.2
  rw [hx, map_add] at hy ⊢
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl
  · refine ⟨⟨u, hu.1⟩, hu.2, ?_⟩
    have hv0 : φ ⟨v, hv.1⟩ ∈ g.part 0 := by
      have := Submodule.sub_mem _ hy h0
      rwa [add_sub_cancel_left] at this
    rw [g.eq_zero_of_mem_part_zero_of_mem_part_one hv0 h1, add_zero]
  · refine ⟨⟨v, hv.1⟩, hv.2, ?_⟩
    have hu1 : φ ⟨u, hu.1⟩ ∈ g.part 1 := by
      have := Submodule.sub_mem _ hy h1
      rwa [add_sub_cancel_right] at this
    rw [g.eq_zero_of_mem_part_zero_of_mem_part_one h0 hu1, zero_add]

/-- Two Lie superalgebras that are subquotients of the same data are isomorphic. -/
theorem IsSubquotientOf.isIsomorphic {g : LieSuperalgebraB R L} {g' : LieSuperalgebraB R L'}
    {p : ZMod 2 → Submodule R M} {b : M → M → M} {S Z : Submodule R M}
    (h : g.IsSubquotientOf p b S Z) (h' : g'.IsSubquotientOf p b S Z) : g.IsIsomorphic g' := by
  obtain ⟨hcl, hgr, φ, hφs, hφk, hφp, hφb⟩ := h
  obtain ⟨-, -, ψ, hψs, hψk, hψp, hψb⟩ := h'
  have hker : LinearMap.ker φ = LinearMap.ker ψ := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hφk, hψk]
  let e : L ≃ₗ[R] L' := (φ.quotKerEquivOfSurjective hφs).symm ≪≫ₗ
    (Submodule.quotEquivOfEq _ _ hker ≪≫ₗ ψ.quotKerEquivOfSurjective hψs)
  have he : ∀ x : S, e (φ x) = ψ x := by
    intro x
    simp only [e, LinearEquiv.trans_apply]
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
  refine ⟨e, ?_, ?_⟩
  · intro i y hy
    obtain ⟨x, hx, rfl⟩ := g.exists_homogeneous_preimage hgr hφs hφp hy
    rw [he]
    exact hψp i x hx
  · intro y₁ y₂
    obtain ⟨x₁, rfl⟩ := hφs y₁
    obtain ⟨x₂, rfl⟩ := hφs y₂
    rw [← hφb x₁ x₂ ⟨b x₁ x₂, hcl x₁ x₁.2 x₂ x₂.2⟩ rfl, he, he, he]
    exact hψb x₁ x₂ _ rfl

/-- A Lie superalgebra isomorphic to a subquotient is a subquotient of the same data. -/
theorem IsSubquotientOf.of_isIsomorphic {g : LieSuperalgebraB R L} {g' : LieSuperalgebraB R L'}
    {p : ZMod 2 → Submodule R M} {b : M → M → M} {S Z : Submodule R M}
    (h : g.IsSubquotientOf p b S Z) (hiso : g.IsIsomorphic g') : g'.IsSubquotientOf p b S Z := by
  obtain ⟨hcl, hgr, φ, hφs, hφk, hφp, hφb⟩ := h
  obtain ⟨e, hep, heb⟩ := hiso
  refine ⟨hcl, hgr, (e : L →ₗ[R] L') ∘ₗ φ, e.surjective.comp hφs, ?_, ?_, ?_⟩
  · intro x
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
    exact hφk x
  · intro i x hx
    exact hep i _ (hφp i x hx)
  · intro x y z hz
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hφb x y z hz, heb]
    rfl

/-- A Lie superalgebra is the subquotient of itself by zero. -/
theorem isSubquotientOf_self (g : LieSuperalgebraB R L) :
    g.IsSubquotientOf g.part (fun x y => g.bracket x y) ⊤ ⊥ := by
  refine ⟨fun _ _ _ _ => Submodule.mem_top, ?_, (⊤ : Submodule R L).subtype, ?_, ?_, ?_, ?_⟩
  · rw [top_inf_eq, top_inf_eq, g.isCompl.sup_eq_top]
  · intro y
    exact ⟨⟨y, Submodule.mem_top⟩, rfl⟩
  · intro x
    rw [Submodule.mem_bot]
    exact Iff.rfl
  · intro i x hx
    exact hx
  · intro x y z hz
    exact hz

/-- Being the subquotient of a Lie superalgebra `g'` by zero is being isomorphic to `g'`. -/
theorem isSubquotientOf_top_bot_iff (g : LieSuperalgebraB R L) (g' : LieSuperalgebraB R L') :
    g.IsSubquotientOf g'.part (fun x y => g'.bracket x y) ⊤ ⊥ ↔ g'.IsIsomorphic g :=
  ⟨fun h => g'.isSubquotientOf_self.isIsomorphic h, fun h => g'.isSubquotientOf_self.of_isIsomorphic h⟩

/-- A subquotient by zero is linearly equivalent to the subspace. -/
noncomputable def IsSubquotientOf.linearEquiv {g : LieSuperalgebraB R L}
    {p : ZMod 2 → Submodule R M} {b : M → M → M} {S : Submodule R M}
    (h : g.IsSubquotientOf p b S ⊥) : S ≃ₗ[R] L :=
  LinearEquiv.ofBijective h.2.2.choose
    ⟨(injective_iff_map_eq_zero _).2 fun x hx =>
        Subtype.ext ((Submodule.mem_bot R).1 ((h.2.2.choose_spec.2.1 x).1 hx)),
      h.2.2.choose_spec.1⟩

/-- A subquotient by zero has the dimension of the subspace. -/
theorem IsSubquotientOf.finrank_eq {g : LieSuperalgebraB R L}
    {p : ZMod 2 → Submodule R M} {b : M → M → M} {S : Submodule R M}
    (h : g.IsSubquotientOf p b S ⊥) : Module.finrank R L = Module.finrank R S :=
  h.linearEquiv.finrank_eq.symm

/-- The bracket of a subquotient satisfies the super Jacobi identity on the homogeneous elements
of the subspace, up to the subspace that is divided out. -/
theorem IsSubquotientOf.jacobi_mem {g : LieSuperalgebraB R L} {p : ZMod 2 → Submodule R M}
    {b : M → M → M} {S Z : Submodule R M} (h : g.IsSubquotientOf p b S Z) {i j k : ZMod 2}
    {x y z : M} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxi : x ∈ p i) (hyj : y ∈ p j)
    (hzk : z ∈ p k) :
    (-1 : R) ^ (k.val * i.val) • b x (b y z) + (-1 : R) ^ (j.val * k.val) • b z (b x y) +
      (-1 : R) ^ (i.val * j.val) • b y (b z x) ∈ Z := by
  obtain ⟨hcl, -, φ, -, hφk, hφp, hφb⟩ := h
  exact g.jacobi_mem_of_map hcl φ hφk hφp hφb hx hy hz hxi hyj hzk

/-- The Lie superalgebra `ofSubspace` is the subquotient of `S` by zero. -/
theorem ofSubspace_isSubquotientOf (p : ZMod 2 → Submodule R M) (b : M → M → M) (S : Submodule R M)
    (hadd_left : ∀ x x' y, b (x + x') y = b x y + b x' y)
    (hsmul_left : ∀ (c : R) x y, b (c • x) y = c • b x y)
    (hadd_right : ∀ x y y', b x (y + y') = b x y + b x y')
    (hsmul_right : ∀ (c : R) x y, b x (c • y) = c • b x y)
    (hcl : ∀ x ∈ S, ∀ y ∈ S, b x y ∈ S)
    (hdisj : ∀ x, x ∈ p 0 → x ∈ p 1 → x = 0)
    (hgr : S ≤ (S ⊓ p 0) ⊔ (S ⊓ p 1))
    (hmem : ∀ (i j : ZMod 2) (x y : M), x ∈ S → y ∈ S → x ∈ p i → y ∈ p j → b x y ∈ p (i + j))
    (hskew : ∀ (i j : ZMod 2) (x y : M), x ∈ S → y ∈ S → x ∈ p i → y ∈ p j →
      b x y = -((-1 : R) ^ (i.val * j.val) • b y x))
    (hjac : ∀ (i j k : ZMod 2) (x y z : M), x ∈ S → y ∈ S → z ∈ S → x ∈ p i → y ∈ p j → z ∈ p k →
      (-1 : R) ^ (k.val * i.val) • b x (b y z) + (-1 : R) ^ (j.val * k.val) • b z (b x y) +
        (-1 : R) ^ (i.val * j.val) • b y (b z x) = 0) :
    (ofSubspace p b S hadd_left hsmul_left hadd_right hsmul_right hcl hdisj hgr hmem hskew
      hjac).IsSubquotientOf p b S ⊥ :=
  ⟨hcl, hgr, LinearMap.id, Function.surjective_id,
    fun x => by rw [Submodule.mem_bot]; exact Submodule.coe_eq_zero.symm,
    fun _ _ hx => hx, fun _ _ _ hz => Subtype.ext hz⟩

/-! ### Graded subspaces closed under the supercommutator -/

section OfSubmodule

variable {A : Type*} [Ring A] [Algebra R A] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

/-- The Lie superalgebra `ofSubmodule` is the subquotient of `S` by zero. -/
theorem ofSubmodule_isSubquotientOf (S : Submodule R A)
    (hcl : ∀ x ∈ S, ∀ y ∈ S, LieSuper.superCommutator 𝒜 x y ∈ S)
    (hgr : S ≤ (S ⊓ 𝒜 0) ⊔ (S ⊓ 𝒜 1)) :
    (ofSubmodule 𝒜 S hcl hgr).IsSubquotientOf 𝒜 (fun x y => LieSuper.superCommutator 𝒜 x y) S ⊥ :=
  ⟨hcl, hgr, LinearMap.id, Function.surjective_id,
    fun x => by rw [Submodule.mem_bot]; exact Submodule.coe_eq_zero.symm,
    fun _ _ hx => hx, fun _ _ _ hz => Subtype.ext hz⟩

end OfSubmodule

/-! ### The family `D(2,1;α)` -/

section DTwoOne

set_option linter.unusedSimpArgs false

variable {R : Type*} [CommRing R]

/-- The action of a matrix on the first index of a tensor, in terms of the entries. -/
theorem actFirst_apply (A : Matrix (Fin 2) (Fin 2) R) (T : Tensor₃ R) (i j k : Fin 2) :
    actFirst A T i j k = A i 0 * T 0 j k + A i 1 * T 1 j k := by
  simp [actFirst, Fin.sum_univ_two]

/-- The contraction of two tensors by the symplectic form, in terms of the entries. -/
theorem contractFirst_apply (T U : Tensor₃ R) (i i' : Fin 2) :
    contractFirst T U i i' =
      T i 0 0 * U i' 1 1 - T i 0 1 * U i' 1 0 - T i 1 0 * U i' 0 1 + T i 1 1 * U i' 0 0 := by
  simp [contractFirst, symplecticTwo, Fin.sum_univ_two]
  ring

/-- The first column of the pairing of two tensors. -/
theorem pairFirst_apply_zero (T U : Tensor₃ R) (i : Fin 2) :
    pairFirst T U i 0 = -(contractFirst T U i 1 + contractFirst T U 1 i) := by
  simp [pairFirst, symplecticTwo, Matrix.mul_apply, Fin.sum_univ_two]

/-- The second column of the pairing of two tensors. -/
theorem pairFirst_apply_one (T U : Tensor₃ R) (i : Fin 2) :
    pairFirst T U i 1 = contractFirst T U i 0 + contractFirst T U 0 i := by
  simp [pairFirst, symplecticTwo, Matrix.mul_apply, Fin.sum_univ_two]

/-- The even elements of `DTwoOneSpace` are those whose tensor is zero. -/
theorem mem_dTwoOnePart_zero {X : DTwoOneSpace R} : X ∈ dTwoOnePart R 0 ↔ X.2 = 0 := by
  simp [dTwoOnePart, Submodule.mem_prod]

/-- The odd elements of `DTwoOneSpace` are those whose matrices are zero. -/
theorem mem_dTwoOnePart_one {X : DTwoOneSpace R} : X ∈ dTwoOnePart R 1 ↔ X.1 = 0 := by
  have h : (1 : ZMod 2) ≠ 0 := by decide
  simp [dTwoOnePart, Submodule.mem_prod, h]

/-- The elements of `dTwoOneSubmodule` are those whose three matrices have trace zero. -/
theorem mem_dTwoOneSubmodule {X : DTwoOneSpace R} :
    X ∈ dTwoOneSubmodule R ↔ X.1.1 0 0 + X.1.1 1 1 = 0 ∧ X.1.2.1 0 0 + X.1.2.1 1 1 = 0 ∧
      X.1.2.2 0 0 + X.1.2.2 1 1 = 0 := by
  simp [dTwoOneSubmodule, Submodule.mem_prod, Matrix.trace_fin_two]


set_option maxHeartbeats 1000000 in
/-- The bracket of `D(2,1;α)` is additive in the first argument. -/
theorem dTwoOneBracket_add_left (σ₁ σ₂ σ₃ : R) (X X' Y : DTwoOneSpace R) :
    dTwoOneBracket σ₁ σ₂ σ₃ (X + X') Y = dTwoOneBracket σ₁ σ₂ σ₃ X Y + dTwoOneBracket σ₁ σ₂ σ₃ X' Y := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring


set_option maxHeartbeats 1000000 in
/-- The bracket of `D(2,1;α)` is homogeneous in the first argument. -/
theorem dTwoOneBracket_smul_left (σ₁ σ₂ σ₃ : R) (c : R) (X Y : DTwoOneSpace R) :
    dTwoOneBracket σ₁ σ₂ σ₃ (c • X) Y = c • dTwoOneBracket σ₁ σ₂ σ₃ X Y := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring


set_option maxHeartbeats 1000000 in
/-- The bracket of `D(2,1;α)` is additive in the second argument. -/
theorem dTwoOneBracket_add_right (σ₁ σ₂ σ₃ : R) (X Y Y' : DTwoOneSpace R) :
    dTwoOneBracket σ₁ σ₂ σ₃ X (Y + Y') = dTwoOneBracket σ₁ σ₂ σ₃ X Y + dTwoOneBracket σ₁ σ₂ σ₃ X Y' := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring


set_option maxHeartbeats 1000000 in
/-- The bracket of `D(2,1;α)` is homogeneous in the second argument. -/
theorem dTwoOneBracket_smul_right (σ₁ σ₂ σ₃ : R) (c : R) (X Y : DTwoOneSpace R) :
    dTwoOneBracket σ₁ σ₂ σ₃ X (c • Y) = c • dTwoOneBracket σ₁ σ₂ σ₃ X Y := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring


set_option maxHeartbeats 1000000 in
/-- The matrices of a bracket in `DTwoOneSpace` have trace zero. -/
theorem dTwoOneBracket_mem (σ₁ σ₂ σ₃ : R) (X Y : DTwoOneSpace R) :
    dTwoOneBracket σ₁ σ₂ σ₃ X Y ∈ dTwoOneSubmodule R := by
  rw [mem_dTwoOneSubmodule]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
      actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

set_option maxHeartbeats 1000000 in
/-- The bracket of two even elements is even, and so is the bracket of two odd elements. -/
theorem dTwoOneBracket_snd_eq_zero (σ₁ σ₂ σ₃ : R) (X Y : DTwoOneSpace R)
    (h : X.2 = 0 ∧ Y.2 = 0 ∨ X.1 = 0 ∧ Y.1 = 0) : (dTwoOneBracket σ₁ σ₂ σ₃ X Y).2 = 0 := by
  obtain ⟨⟨A₁, A₂, A₃⟩, T⟩ := X
  obtain ⟨⟨B₁, B₂, B₃⟩, U⟩ := Y
  simp only [Prod.mk_eq_zero] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩ <;>
  · funext i j k
    simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
      actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two]

set_option maxHeartbeats 1000000 in
/-- The bracket of an even and an odd element is odd. -/
theorem dTwoOneBracket_fst_eq_zero (σ₁ σ₂ σ₃ : R) (X Y : DTwoOneSpace R)
    (h : X.2 = 0 ∧ Y.1 = 0 ∨ X.1 = 0 ∧ Y.2 = 0) : (dTwoOneBracket σ₁ σ₂ σ₃ X Y).1 = 0 := by
  obtain ⟨⟨A₁, A₂, A₃⟩, T⟩ := X
  obtain ⟨⟨B₁, B₂, B₃⟩, U⟩ := Y
  simp only [Prod.mk_eq_zero] at h
  rcases h with ⟨rfl, ⟨rfl, rfl, rfl⟩⟩ | ⟨⟨rfl, rfl, rfl⟩, rfl⟩ <;>
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
          actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two]

set_option maxHeartbeats 2000000 in
/-- The bracket is antisymmetric when one of the elements is even. -/
theorem dTwoOneBracket_skew (σ₁ σ₂ σ₃ : R) (X Y : DTwoOneSpace R)
    (h : X.2 = 0 ∨ Y.2 = 0) : dTwoOneBracket σ₁ σ₂ σ₃ X Y = -dTwoOneBracket σ₁ σ₂ σ₃ Y X := by
  obtain ⟨⟨A₁, A₂, A₃⟩, T⟩ := X
  obtain ⟨⟨B₁, B₂, B₃⟩, U⟩ := Y
  rcases h with h | h
  · simp only at h
    subst h
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
          actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
          actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
          actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two]
    · funext i j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
          actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only at h
    subst h
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
          actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
          actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
          actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two]
    · funext i j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
          actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two]

set_option maxHeartbeats 2000000 in
/-- The bracket of two odd elements is symmetric. -/
theorem dTwoOneBracket_symm (σ₁ σ₂ σ₃ : R) (X Y : DTwoOneSpace R)
    (hX : X.1 = 0) (hY : Y.1 = 0) : dTwoOneBracket σ₁ σ₂ σ₃ X Y = dTwoOneBracket σ₁ σ₂ σ₃ Y X := by
  obtain ⟨⟨A₁, A₂, A₃⟩, T⟩ := X
  obtain ⟨⟨B₁, B₂, B₃⟩, U⟩ := Y
  simp only [Prod.mk_eq_zero] at hX hY
  obtain ⟨rfl, rfl, rfl⟩ := hX
  obtain ⟨rfl, rfl, rfl⟩ := hY
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two]


set_option maxHeartbeats 4000000 in
/-- The Jacobi identity for three even elements. -/
theorem dTwoOneBracket_jacobi_even (σ₁ σ₂ σ₃ : R) (X Y Z : DTwoOneSpace R)
    (hX : X.2 = 0) (hY : Y.2 = 0) (hZ : Z.2 = 0) :
    dTwoOneBracket σ₁ σ₂ σ₃ X (dTwoOneBracket σ₁ σ₂ σ₃ Y Z) +
      dTwoOneBracket σ₁ σ₂ σ₃ Z (dTwoOneBracket σ₁ σ₂ σ₃ X Y) +
      dTwoOneBracket σ₁ σ₂ σ₃ Y (dTwoOneBracket σ₁ σ₂ σ₃ Z X) = 0 := by
  obtain ⟨⟨A₁, A₂, A₃⟩, T⟩ := X
  obtain ⟨⟨B₁, B₂, B₃⟩, U⟩ := Y
  obtain ⟨⟨C₁, C₂, C₃⟩, W⟩ := Z
  simp only at hX hY hZ
  subst hX hY hZ
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two]


set_option maxHeartbeats 4000000 in
/-- The Jacobi identity for two even elements and an odd element. -/
theorem dTwoOneBracket_jacobi_even_even_odd (σ₁ σ₂ σ₃ : R) (X Y Z : DTwoOneSpace R)
    (hX : X.2 = 0) (hY : Y.2 = 0) (hZ : Z.1 = 0) :
    dTwoOneBracket σ₁ σ₂ σ₃ X (dTwoOneBracket σ₁ σ₂ σ₃ Y Z) +
      dTwoOneBracket σ₁ σ₂ σ₃ Z (dTwoOneBracket σ₁ σ₂ σ₃ X Y) +
      dTwoOneBracket σ₁ σ₂ σ₃ Y (dTwoOneBracket σ₁ σ₂ σ₃ Z X) = 0 := by
  obtain ⟨⟨A₁, A₂, A₃⟩, T⟩ := X
  obtain ⟨⟨B₁, B₂, B₃⟩, U⟩ := Y
  obtain ⟨⟨C₁, C₂, C₃⟩, W⟩ := Z
  simp only [Prod.mk_eq_zero] at hX hY hZ
  obtain ⟨rfl, rfl, rfl⟩ := hZ
  subst hX hY
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two]
  · funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring


set_option maxHeartbeats 4000000 in
/-- The Jacobi identity for an even element with matrices of trace zero and two odd elements. -/
theorem dTwoOneBracket_jacobi_even_odd_odd (σ₁ σ₂ σ₃ : R) (X Y Z : DTwoOneSpace R)
    (hX : X.2 = 0) (hY : Y.1 = 0) (hZ : Z.1 = 0) (hS : X ∈ dTwoOneSubmodule R) :
    dTwoOneBracket σ₁ σ₂ σ₃ X (dTwoOneBracket σ₁ σ₂ σ₃ Y Z) -
      dTwoOneBracket σ₁ σ₂ σ₃ Z (dTwoOneBracket σ₁ σ₂ σ₃ X Y) +
      dTwoOneBracket σ₁ σ₂ σ₃ Y (dTwoOneBracket σ₁ σ₂ σ₃ Z X) = 0 := by
  obtain ⟨⟨A₁, A₂, A₃⟩, T⟩ := X
  obtain ⟨⟨B₁, B₂, B₃⟩, U⟩ := Y
  obtain ⟨⟨C₁, C₂, C₃⟩, W⟩ := Z
  simp only [Prod.mk_eq_zero] at hX hY hZ
  obtain ⟨rfl, rfl, rfl⟩ := hY
  obtain ⟨rfl, rfl, rfl⟩ := hZ
  subst hX
  obtain ⟨h1, h2, h3⟩ := mem_dTwoOneSubmodule.1 hS
  simp only at h1 h2 h3
  have e1 : A₁ 1 1 = -A₁ 0 0 := by linear_combination h1
  have e2 : A₂ 1 1 = -A₂ 0 0 := by linear_combination h2
  have e3 : A₃ 1 1 = -A₃ 0 0 := by linear_combination h3
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two, e1, e2, e3] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two, e1, e2, e3] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two, e1, e2, e3] <;> ring
  · funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two, e1, e2, e3]


set_option maxHeartbeats 4000000 in
/-- The Jacobi identity for three odd elements, when the parameters add up to zero. -/
theorem dTwoOneBracket_jacobi_odd (σ₁ σ₂ σ₃ : R) (hσ : σ₁ + σ₂ + σ₃ = 0)
    (X Y Z : DTwoOneSpace R) (hX : X.1 = 0) (hY : Y.1 = 0) (hZ : Z.1 = 0) :
    dTwoOneBracket σ₁ σ₂ σ₃ X (dTwoOneBracket σ₁ σ₂ σ₃ Y Z) +
      dTwoOneBracket σ₁ σ₂ σ₃ Z (dTwoOneBracket σ₁ σ₂ σ₃ X Y) +
      dTwoOneBracket σ₁ σ₂ σ₃ Y (dTwoOneBracket σ₁ σ₂ σ₃ Z X) = 0 := by
  obtain ⟨⟨A₁, A₂, A₃⟩, T⟩ := X
  obtain ⟨⟨B₁, B₂, B₃⟩, U⟩ := Y
  obtain ⟨⟨C₁, C₂, C₃⟩, W⟩ := Z
  simp only [Prod.mk_eq_zero] at hX hY hZ
  obtain ⟨rfl, rfl, rfl⟩ := hX
  obtain ⟨rfl, rfl, rfl⟩ := hY
  obtain ⟨rfl, rfl, rfl⟩ := hZ
  have e3 : σ₃ = -σ₁ - σ₂ := by linear_combination hσ
  subst e3
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two]
  · funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring


/-- The degree of a bracket in `DTwoOneSpace` is the sum of the degrees. -/
theorem dTwoOneBracket_mem_part (σ₁ σ₂ σ₃ : R) (i j : ZMod 2) (X Y : DTwoOneSpace R)
    (hX : X ∈ dTwoOnePart R i) (hY : Y ∈ dTwoOnePart R j) :
    dTwoOneBracket σ₁ σ₂ σ₃ X Y ∈ dTwoOnePart R (i + j) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl
  · rw [add_zero]
    exact mem_dTwoOnePart_zero.2 (dTwoOneBracket_snd_eq_zero σ₁ σ₂ σ₃ X Y
      (Or.inl ⟨mem_dTwoOnePart_zero.1 hX, mem_dTwoOnePart_zero.1 hY⟩))
  · rw [zero_add]
    exact mem_dTwoOnePart_one.2 (dTwoOneBracket_fst_eq_zero σ₁ σ₂ σ₃ X Y
      (Or.inl ⟨mem_dTwoOnePart_zero.1 hX, mem_dTwoOnePart_one.1 hY⟩))
  · rw [add_zero]
    exact mem_dTwoOnePart_one.2 (dTwoOneBracket_fst_eq_zero σ₁ σ₂ σ₃ X Y
      (Or.inr ⟨mem_dTwoOnePart_one.1 hX, mem_dTwoOnePart_zero.1 hY⟩))
  · rw [h11]
    exact mem_dTwoOnePart_zero.2 (dTwoOneBracket_snd_eq_zero σ₁ σ₂ σ₃ X Y
      (Or.inr ⟨mem_dTwoOnePart_one.1 hX, mem_dTwoOnePart_one.1 hY⟩))

/-- The bracket of `DTwoOneSpace` is super-antisymmetric. -/
theorem dTwoOneBracket_super_skew (σ₁ σ₂ σ₃ : R) (i j : ZMod 2) (X Y : DTwoOneSpace R)
    (hX : X ∈ dTwoOnePart R i) (hY : Y ∈ dTwoOnePart R j) :
    dTwoOneBracket σ₁ σ₂ σ₃ X Y =
      -((-1 : R) ^ (i.val * j.val) • dTwoOneBracket σ₁ σ₂ σ₃ Y X) := by
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl
  · simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul]
    exact dTwoOneBracket_skew σ₁ σ₂ σ₃ X Y (Or.inl (mem_dTwoOnePart_zero.1 hX))
  · simp only [ZMod.val_zero, zero_mul, pow_zero, one_smul]
    exact dTwoOneBracket_skew σ₁ σ₂ σ₃ X Y (Or.inl (mem_dTwoOnePart_zero.1 hX))
  · simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul]
    exact dTwoOneBracket_skew σ₁ σ₂ σ₃ X Y (Or.inr (mem_dTwoOnePart_zero.1 hY))
  · simp only [ZMod.val_one, mul_one, pow_one, neg_smul, one_smul, neg_neg]
    exact dTwoOneBracket_symm σ₁ σ₂ σ₃ X Y (mem_dTwoOnePart_one.1 hX) (mem_dTwoOnePart_one.1 hY)

/-- The bracket of `DTwoOneSpace` satisfies the super Jacobi identity on elements whose matrices
have trace zero, when the parameters add up to zero. -/
theorem dTwoOneBracket_super_jacobi (σ₁ σ₂ σ₃ : R) (hσ : σ₁ + σ₂ + σ₃ = 0) (i j k : ZMod 2)
    (X Y Z : DTwoOneSpace R) (hXS : X ∈ dTwoOneSubmodule R) (hYS : Y ∈ dTwoOneSubmodule R)
    (hZS : Z ∈ dTwoOneSubmodule R) (hX : X ∈ dTwoOnePart R i) (hY : Y ∈ dTwoOnePart R j)
    (hZ : Z ∈ dTwoOnePart R k) :
    (-1 : R) ^ (k.val * i.val) • dTwoOneBracket σ₁ σ₂ σ₃ X (dTwoOneBracket σ₁ σ₂ σ₃ Y Z) +
      (-1 : R) ^ (j.val * k.val) • dTwoOneBracket σ₁ σ₂ σ₃ Z (dTwoOneBracket σ₁ σ₂ σ₃ X Y) +
      (-1 : R) ^ (i.val * j.val) • dTwoOneBracket σ₁ σ₂ σ₃ Y (dTwoOneBracket σ₁ σ₂ σ₃ Z X) = 0 := by
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one k with rfl | rfl
  · simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul]
    exact dTwoOneBracket_jacobi_even σ₁ σ₂ σ₃ X Y Z (mem_dTwoOnePart_zero.1 hX)
      (mem_dTwoOnePart_zero.1 hY) (mem_dTwoOnePart_zero.1 hZ)
  · simp only [ZMod.val_zero, mul_zero, zero_mul, pow_zero, one_smul]
    exact dTwoOneBracket_jacobi_even_even_odd σ₁ σ₂ σ₃ X Y Z (mem_dTwoOnePart_zero.1 hX)
      (mem_dTwoOnePart_zero.1 hY) (mem_dTwoOnePart_one.1 hZ)
  · simp only [ZMod.val_zero, mul_zero, zero_mul, pow_zero, one_smul]
    exact (add_rotate _ _ _).trans (dTwoOneBracket_jacobi_even_even_odd σ₁ σ₂ σ₃ Z X Y
      (mem_dTwoOnePart_zero.1 hZ) (mem_dTwoOnePart_zero.1 hX) (mem_dTwoOnePart_one.1 hY))
  · simp only [ZMod.val_zero, ZMod.val_one, mul_zero, mul_one, pow_zero, pow_one, one_smul,
      neg_smul, ← sub_eq_add_neg]
    exact dTwoOneBracket_jacobi_even_odd_odd σ₁ σ₂ σ₃ X Y Z (mem_dTwoOnePart_zero.1 hX)
      (mem_dTwoOnePart_one.1 hY) (mem_dTwoOnePart_one.1 hZ) hXS
  · simp only [ZMod.val_zero, mul_zero, zero_mul, pow_zero, one_smul]
    exact (add_rotate _ _ _).symm.trans (dTwoOneBracket_jacobi_even_even_odd σ₁ σ₂ σ₃ Y Z X
      (mem_dTwoOnePart_zero.1 hY) (mem_dTwoOnePart_zero.1 hZ) (mem_dTwoOnePart_one.1 hX))
  · have key := dTwoOneBracket_jacobi_even_odd_odd σ₁ σ₂ σ₃ Y Z X (mem_dTwoOnePart_zero.1 hY)
      (mem_dTwoOnePart_one.1 hZ) (mem_dTwoOnePart_one.1 hX) hYS
    simp only [ZMod.val_zero, ZMod.val_one, mul_zero, zero_mul, mul_one, pow_zero, pow_one,
      one_smul, neg_smul]
    rw [← key]
    abel
  · have key := dTwoOneBracket_jacobi_even_odd_odd σ₁ σ₂ σ₃ Z X Y (mem_dTwoOnePart_zero.1 hZ)
      (mem_dTwoOnePart_one.1 hX) (mem_dTwoOnePart_one.1 hY) hZS
    simp only [ZMod.val_zero, ZMod.val_one, mul_zero, zero_mul, mul_one, pow_zero, pow_one,
      one_smul, neg_smul]
    rw [← key]
    abel
  · have key := dTwoOneBracket_jacobi_odd σ₁ σ₂ σ₃ hσ X Y Z (mem_dTwoOnePart_one.1 hX)
      (mem_dTwoOnePart_one.1 hY) (mem_dTwoOnePart_one.1 hZ)
    simp only [ZMod.val_one, mul_one, pow_one, neg_smul, one_smul]
    rw [← neg_add, ← neg_add, key, neg_zero]

/-- Every element of `dTwoOneSubmodule` is the sum of an even and an odd element of it. -/
theorem dTwoOneSubmodule_graded :
    dTwoOneSubmodule R ≤ (dTwoOneSubmodule R ⊓ dTwoOnePart R 0) ⊔
      (dTwoOneSubmodule R ⊓ dTwoOnePart R 1) := by
  intro x hx
  have hu : (x.1, (0 : Tensor₃ R)) ∈ dTwoOneSubmodule R :=
    mem_dTwoOneSubmodule.2 (mem_dTwoOneSubmodule.1 hx)
  have hv : ((0 : Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R ×
      Matrix (Fin 2) (Fin 2) R), x.2) ∈ dTwoOneSubmodule R :=
    mem_dTwoOneSubmodule.2 (by simp)
  have hsum : x = (x.1, (0 : Tensor₃ R)) + (0, x.2) := by simp
  rw [hsum]
  exact Submodule.add_mem_sup ⟨hu, mem_dTwoOnePart_zero.2 rfl⟩ ⟨hv, mem_dTwoOnePart_one.2 rfl⟩

/-- The Lie superalgebra on `sl(2) × sl(2) × sl(2) × (k² ⊗ k² ⊗ k²)` with the bracket
`dTwoOneBracket σ₁ σ₂ σ₃`, for parameters that add up to zero. -/
def dTwoOne (σ₁ σ₂ σ₃ : R) (hσ : σ₁ + σ₂ + σ₃ = 0) : LieSuperalgebraB R (dTwoOneSubmodule R) :=
  ofSubspace (dTwoOnePart R) (dTwoOneBracket σ₁ σ₂ σ₃) (dTwoOneSubmodule R)
    (dTwoOneBracket_add_left σ₁ σ₂ σ₃) (dTwoOneBracket_smul_left σ₁ σ₂ σ₃)
    (dTwoOneBracket_add_right σ₁ σ₂ σ₃) (dTwoOneBracket_smul_right σ₁ σ₂ σ₃)
    (fun x _ y _ => dTwoOneBracket_mem σ₁ σ₂ σ₃ x y)
    (fun _ h0 h1 => Prod.ext (mem_dTwoOnePart_one.1 h1) (mem_dTwoOnePart_zero.1 h0))
    dTwoOneSubmodule_graded
    (fun i j x y _ _ hx hy => dTwoOneBracket_mem_part σ₁ σ₂ σ₃ i j x y hx hy)
    (fun i j x y _ _ hx hy => dTwoOneBracket_super_skew σ₁ σ₂ σ₃ i j x y hx hy)
    (fun i j k x y z hxS hyS hzS hx hy hz =>
      dTwoOneBracket_super_jacobi σ₁ σ₂ σ₃ hσ i j k x y z hxS hyS hzS hx hy hz)

/-- The Lie superalgebra `dTwoOne` is the subquotient of `dTwoOneSubmodule` by zero. -/
theorem dTwoOne_isSubquotientOf (σ₁ σ₂ σ₃ : R) (hσ : σ₁ + σ₂ + σ₃ = 0) :
    (dTwoOne σ₁ σ₂ σ₃ hσ).IsSubquotientOf (dTwoOnePart R) (dTwoOneBracket σ₁ σ₂ σ₃)
      (dTwoOneSubmodule R) ⊥ :=
  ofSubspace_isSubquotientOf _ _ _ _ _ _ _ _ _ _ _ _ _


end DTwoOne

/-! ### The family `osp(m|2n)` -/

section Osp

open Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ZMod 2)

/-- The diagonal matrix of the signs `(-1)^(i ε a)`. -/
def paritySign (R : Type*) [CommRing R] (ε : ι → ZMod 2) (i : ZMod 2) : Matrix ι ι R :=
  Matrix.diagonal fun a => (-1 : R) ^ (i.val * (ε a).val)

/-- The sign matrices multiply as the degrees add. -/
theorem paritySign_mul (i j : ZMod 2) :
    paritySign R ε i * paritySign R ε j = paritySign R ε (i + j) := by
  rw [paritySign, paritySign, Matrix.diagonal_mul_diagonal, paritySign]
  congr 1
  funext a
  rw [← pow_add]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one (ε a) with h | h <;> simp [h, h11, ZMod.val_one]

/-- A sign matrix commutes with the transpose of a homogeneous matrix up to a sign. -/
theorem transpose_mul_paritySign {j : ZMod 2} {Y : Matrix ι ι R} (hY : Y ∈ parityPart ε j)
    (i : ZMod 2) :
    Yᵀ * paritySign R ε i = (-1 : R) ^ (i.val * j.val) • (paritySign R ε i * Yᵀ) := by
  ext a c
  rw [paritySign, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul,
    Matrix.transpose_apply, smul_eq_mul]
  by_cases h : ε c + ε a = j
  · subst h
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one (ε a) with ha | ha <;>
      rcases ZMod.two_eq_zero_or_one (ε c) with hc | hc <;> simp [ha, hc, h11, ZMod.val_one]
  · rw [hY c a h]
    simp

/-- For a homogeneous matrix `X` of degree `i` and an even form `G`, the condition
`(Xᵀ G) a b + (-1)^((ε a + ε b) (ε a)) (G X) a b = 0` on the entries says that
`Xᵀ G + P G X = 0`, where `P` is the sign matrix of degree `i`. -/
theorem superSkew_iff {G : Matrix ι ι R} (hG : ∀ a b, ε a ≠ ε b → G a b = 0) {i : ZMod 2}
    {X : Matrix ι ι R} (hX : X ∈ parityPart ε i) :
    (∀ a b, (Xᵀ * G) a b + (-1 : R) ^ ((ε a + ε b).val * (ε a).val) * (G * X) a b = 0) ↔
      Xᵀ * G + paritySign R ε i * G * X = 0 := by
  have key : ∀ a b, ε a + ε b ≠ i → (G * X) a b = 0 := by
    intro a b hab
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hac : ε a = ε c
    · rw [hX c b (by rw [← hac]; exact hab), mul_zero]
    · rw [hG a c hac, zero_mul]
  have entry : ∀ a b, (Xᵀ * G + paritySign R ε i * G * X) a b =
      (Xᵀ * G) a b + (-1 : R) ^ ((ε a + ε b).val * (ε a).val) * (G * X) a b := by
    intro a b
    rw [Matrix.add_apply, Matrix.mul_assoc, paritySign, Matrix.diagonal_mul]
    by_cases hab : ε a + ε b = i
    · rw [hab]
    · rw [key a b hab, mul_zero, mul_zero]
  constructor
  · intro h
    ext a b
    rw [entry]
    exact h a b
  · intro h a b
    rw [← entry, h]
    rfl

/-- The supercommutator of two homogeneous matrices that are skew for a form in the graded sense
is skew in the graded sense. -/
theorem superSkew_superCommutator {G : Matrix ι ι R} {i j : ZMod 2} {X Y : Matrix ι ι R}
    (hXm : X ∈ parityPart ε i) (hYm : Y ∈ parityPart ε j)
    (hX : Xᵀ * G + paritySign R ε i * G * X = 0) (hY : Yᵀ * G + paritySign R ε j * G * Y = 0) :
    (X * Y - (-1 : R) ^ (i.val * j.val) • (Y * X))ᵀ * G +
      paritySign R ε (i + j) * G * (X * Y - (-1 : R) ^ (i.val * j.val) • (Y * X)) = 0 := by
  have eX : Xᵀ * G = -(paritySign R ε i * G * X) := eq_neg_of_add_eq_zero_left hX
  have eY : Yᵀ * G = -(paritySign R ε j * G * Y) := eq_neg_of_add_eq_zero_left hY
  have cY : Yᵀ * paritySign R ε i = (-1 : R) ^ (i.val * j.val) • (paritySign R ε i * Yᵀ) :=
    transpose_mul_paritySign ε hYm i
  have cX : Xᵀ * paritySign R ε j = (-1 : R) ^ (i.val * j.val) • (paritySign R ε j * Xᵀ) := by
    rw [mul_comm i.val j.val]
    exact transpose_mul_paritySign ε hXm j
  have hs : ((-1 : R) ^ (i.val * j.val)) * ((-1 : R) ^ (i.val * j.val)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  have h1 : (X * Y)ᵀ * G =
      (-1 : R) ^ (i.val * j.val) • (paritySign R ε (i + j) * G * (Y * X)) := by
    calc (X * Y)ᵀ * G = Yᵀ * (Xᵀ * G) := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = -(Yᵀ * paritySign R ε i * (G * X)) := by
        rw [eX, Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = -((-1 : R) ^ (i.val * j.val) • (paritySign R ε i * (Yᵀ * G) * X)) := by
        rw [cY, Matrix.smul_mul]
        simp only [Matrix.mul_assoc]
      _ = (-1 : R) ^ (i.val * j.val) • (paritySign R ε i * paritySign R ε j * G * Y * X) := by
        rw [eY, Matrix.mul_neg, Matrix.neg_mul, smul_neg, neg_neg]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [paritySign_mul]
        simp only [Matrix.mul_assoc]
  have h2 : (Y * X)ᵀ * G =
      (-1 : R) ^ (i.val * j.val) • (paritySign R ε (i + j) * G * (X * Y)) := by
    calc (Y * X)ᵀ * G = Xᵀ * (Yᵀ * G) := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = -(Xᵀ * paritySign R ε j * (G * Y)) := by
        rw [eY, Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = -((-1 : R) ^ (i.val * j.val) • (paritySign R ε j * (Xᵀ * G) * Y)) := by
        rw [cX, Matrix.smul_mul]
        simp only [Matrix.mul_assoc]
      _ = (-1 : R) ^ (i.val * j.val) • (paritySign R ε j * paritySign R ε i * G * X * Y) := by
        rw [eX, Matrix.mul_neg, Matrix.neg_mul, smul_neg, neg_neg]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [paritySign_mul, add_comm j i]
        simp only [Matrix.mul_assoc]
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.sub_mul, Matrix.smul_mul, h1, h2,
    Matrix.mul_sub, Matrix.mul_smul, smul_smul, hs, one_smul]
  abel

/-- The component of degree `i` of a matrix: the entries at `(a, b)` with `ε a + ε b = i`. -/
def parityComponent (ε : ι → ZMod 2) (i : ZMod 2) (X : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun a b => if ε a + ε b = i then X a b else 0

omit [Fintype ι] [DecidableEq ι] in
/-- The component of degree `i` is homogeneous of degree `i`. -/
theorem parityComponent_mem (i : ZMod 2) (X : Matrix ι ι R) :
    parityComponent ε i X ∈ parityPart ε i := by
  intro a b hab
  simp [parityComponent, hab]

omit [Fintype ι] [DecidableEq ι] in
/-- A matrix is the sum of its even and its odd component. -/
theorem parityComponent_zero_add_one (X : Matrix ι ι R) :
    parityComponent ε 0 X + parityComponent ε 1 X = X := by
  ext a b
  rcases ZMod.two_eq_zero_or_one (ε a + ε b) with h | h <;> simp [parityComponent, h]

omit [DecidableEq ι] in
/-- The components of a matrix that is skew for an even form in the graded sense are skew in the
graded sense. -/
theorem superSkew_parityComponent {G : Matrix ι ι R} (hG : ∀ a b, ε a ≠ ε b → G a b = 0)
    {X : Matrix ι ι R}
    (hX : ∀ a b, (Xᵀ * G) a b + (-1 : R) ^ ((ε a + ε b).val * (ε a).val) * (G * X) a b = 0)
    (i : ZMod 2) (a b : ι) :
    ((parityComponent ε i X)ᵀ * G) a b +
      (-1 : R) ^ ((ε a + ε b).val * (ε a).val) * (G * parityComponent ε i X) a b = 0 := by
  by_cases hab : ε a + ε b = i
  · have e1 : ((parityComponent ε i X)ᵀ * G) a b = (Xᵀ * G) a b := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hcb : ε c = ε b
      · have : ε c + ε a = i := by rw [hcb, add_comm]; exact hab
        simp [parityComponent, this]
      · rw [hG c b hcb, mul_zero, mul_zero]
    have e2 : (G * parityComponent ε i X) a b = (G * X) a b := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hac : ε a = ε c
      · have : ε c + ε b = i := by rw [← hac]; exact hab
        simp [parityComponent, this]
      · rw [hG a c hac, zero_mul, zero_mul]
    rw [e1, e2]
    exact hX a b
  · have e1 : ((parityComponent ε i X)ᵀ * G) a b = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hcb : ε c = ε b
      · have : ε c + ε a ≠ i := by rw [hcb, add_comm]; exact hab
        simp [parityComponent, this]
      · rw [hG c b hcb, mul_zero]
    have e2 : (G * parityComponent ε i X) a b = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hac : ε a = ε c
      · have : ε c + ε b ≠ i := by rw [← hac]; exact hab
        simp [parityComponent, this]
      · rw [hG a c hac, zero_mul]
    rw [e1, e2, mul_zero, add_zero]

/-- The entries of the supercommutator of two matrices. -/
theorem superCommutator_matrix_apply (X Y : Matrix ι ι R) (a b : ι) :
    LieSuper.superCommutator (parityPart (R := R) ε) X Y a b =
      ∑ c, (X a c * Y c b -
        (-1 : R) ^ ((ε a + ε c).val * (ε c + ε b).val) * (Y a c * X c b)) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hom : ∀ i j : ZMod 2,
      LieSuper.superCommutator (parityPart (R := R) ε) (parityComponent ε i X)
          (parityComponent ε j Y) =
        parityComponent ε i X * parityComponent ε j Y -
          (-1 : R) ^ (i.val * j.val) • (parityComponent ε j Y * parityComponent ε i X) :=
    fun i j => LieSuper.superCommutator_of_mem (parityComponent_mem ε i X)
      (parityComponent_mem ε j Y)
  have e : LieSuper.superCommutator (parityPart (R := R) ε) X Y =
      LieSuper.superCommutator (parityPart (R := R) ε) (parityComponent ε 0 X)
          (parityComponent ε 0 Y) +
        LieSuper.superCommutator (parityPart (R := R) ε) (parityComponent ε 0 X)
          (parityComponent ε 1 Y) +
        (LieSuper.superCommutator (parityPart (R := R) ε) (parityComponent ε 1 X)
          (parityComponent ε 0 Y) +
        LieSuper.superCommutator (parityPart (R := R) ε) (parityComponent ε 1 X)
          (parityComponent ε 1 Y)) := by
    conv_lhs => rw [← parityComponent_zero_add_one ε X, ← parityComponent_zero_add_one ε Y]
    simp only [map_add, LinearMap.add_apply]
    abel
  rw [e, hom 0 0, hom 0 1, hom 1 0, hom 1 1]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases ZMod.two_eq_zero_or_one (ε a) with ha | ha <;>
    rcases ZMod.two_eq_zero_or_one (ε b) with hb | hb <;>
    rcases ZMod.two_eq_zero_or_one (ε c) with hc | hc <;>
    simp [parityComponent, ha, hb, hc, h11, ZMod.val_one] <;> ring

/-- The supercommutator of two matrices that are skew for an even form in the graded sense is
skew in the graded sense. -/
theorem superSkew_closed {G : Matrix ι ι R} (hG : ∀ a b, ε a ≠ ε b → G a b = 0)
    {X Y : Matrix ι ι R}
    (hX : ∀ a b, (Xᵀ * G) a b + (-1 : R) ^ ((ε a + ε b).val * (ε a).val) * (G * X) a b = 0)
    (hY : ∀ a b, (Yᵀ * G) a b + (-1 : R) ^ ((ε a + ε b).val * (ε a).val) * (G * Y) a b = 0)
    (a b : ι) :
    ((LieSuper.superCommutator (parityPart (R := R) ε) X Y)ᵀ * G) a b +
      (-1 : R) ^ ((ε a + ε b).val * (ε a).val) *
        (G * LieSuper.superCommutator (parityPart (R := R) ε) X Y) a b = 0 := by
  have hom : ∀ i j : ZMod 2, ∀ a b,
      ((LieSuper.superCommutator (parityPart (R := R) ε) (parityComponent ε i X)
          (parityComponent ε j Y))ᵀ * G) a b +
        (-1 : R) ^ ((ε a + ε b).val * (ε a).val) *
          (G * LieSuper.superCommutator (parityPart (R := R) ε) (parityComponent ε i X)
            (parityComponent ε j Y)) a b = 0 := by
    intro i j
    have hXi := parityComponent_mem (R := R) ε i X
    have hYj := parityComponent_mem (R := R) ε j Y
    rw [LieSuper.superCommutator_of_mem hXi hYj]
    have hm : parityComponent ε i X * parityComponent ε j Y -
        (-1 : R) ^ (i.val * j.val) • (parityComponent ε j Y * parityComponent ε i X) ∈
          parityPart ε (i + j) := by
      refine Submodule.sub_mem _ (SetLike.mul_mem_graded hXi hYj) (Submodule.smul_mem _ _ ?_)
      rw [add_comm]
      exact SetLike.mul_mem_graded hYj hXi
    exact (superSkew_iff ε hG hm).2 (superSkew_superCommutator ε hXi hYj
      ((superSkew_iff ε hG hXi).1 (superSkew_parityComponent ε hG hX i))
      ((superSkew_iff ε hG hYj).1 (superSkew_parityComponent ε hG hY j)))
  have h00 := hom 0 0 a b
  have h01 := hom 0 1 a b
  have h10 := hom 1 0 a b
  have h11 := hom 1 1 a b
  have e : LieSuper.superCommutator (parityPart (R := R) ε) X Y =
      LieSuper.superCommutator (parityPart (R := R) ε) (parityComponent ε 0 X)
          (parityComponent ε 0 Y) +
        LieSuper.superCommutator (parityPart (R := R) ε) (parityComponent ε 0 X)
          (parityComponent ε 1 Y) +
        (LieSuper.superCommutator (parityPart (R := R) ε) (parityComponent ε 1 X)
          (parityComponent ε 0 Y) +
        LieSuper.superCommutator (parityPart (R := R) ε) (parityComponent ε 1 X)
          (parityComponent ε 1 Y)) := by
    conv_lhs => rw [← parityComponent_zero_add_one ε X, ← parityComponent_zero_add_one ε Y]
    simp only [map_add, LinearMap.add_apply]
    abel
  rw [e]
  simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply]
  linear_combination h00 + h01 + h10 + h11

/-- The form of `osp(m|2n)` is even: its entries between an even and an odd basis vector are
zero. -/
theorem ospForm_apply_of_ne (R : Type*) [CommRing R] (m n : ℕ) (a b : Fin m ⊕ (Fin n ⊕ Fin n))
    (h : blockParity (Fin m) (Fin n ⊕ Fin n) a ≠ blockParity (Fin m) (Fin n ⊕ Fin n) b) :
    ospForm R m n a b = 0 := by
  rcases a with a | a <;> rcases b with b | b
  · exact absurd rfl h
  · rfl
  · rfl
  · exact absurd rfl h

/-- The matrices that preserve the form of `osp(m|2n)` in the graded sense are closed under the
supercommutator. -/
theorem ospSubmodule_closed (R : Type*) [CommRing R] (m n : ℕ)
    (X : Matrix (Fin m ⊕ (Fin n ⊕ Fin n)) (Fin m ⊕ (Fin n ⊕ Fin n)) R) (hX : X ∈ ospSubmodule R m n)
    (Y : Matrix (Fin m ⊕ (Fin n ⊕ Fin n)) (Fin m ⊕ (Fin n ⊕ Fin n)) R)
    (hY : Y ∈ ospSubmodule R m n) :
    LieSuper.superCommutator (parityPart (R := R) (blockParity (Fin m) (Fin n ⊕ Fin n))) X Y ∈
      ospSubmodule R m n :=
  superSkew_closed (blockParity (Fin m) (Fin n ⊕ Fin n)) (ospForm_apply_of_ne R m n) hX hY

/-- The matrices that preserve the form of `osp(m|2n)` in the graded sense form a graded
subspace. -/
theorem ospSubmodule_graded (R : Type*) [CommRing R] (m n : ℕ) :
    ospSubmodule R m n ≤
      (ospSubmodule R m n ⊓ parityPart (blockParity (Fin m) (Fin n ⊕ Fin n)) 0) ⊔
        (ospSubmodule R m n ⊓ parityPart (blockParity (Fin m) (Fin n ⊕ Fin n)) 1) := by
  intro X hX
  rw [← parityComponent_zero_add_one (blockParity (Fin m) (Fin n ⊕ Fin n)) X]
  exact Submodule.add_mem_sup
    ⟨superSkew_parityComponent _ (ospForm_apply_of_ne R m n) hX 0, parityComponent_mem _ 0 X⟩
    ⟨superSkew_parityComponent _ (ospForm_apply_of_ne R m n) hX 1, parityComponent_mem _ 1 X⟩

/-- A Lie superalgebra is `osp(m|2n)` exactly when it is isomorphic to the matrices of size
`m + 2n` that preserve the standard form in the graded sense. -/
theorem isOsp_two_mul_iff {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (g : LieSuperalgebraB R L) (m n : ℕ) :
    g.IsOsp m (2 * n) ↔
      g.IsSubquotientOf (parityPart (blockParity (Fin m) (Fin n ⊕ Fin n)))
        (fun X Y =>
          LieSuper.superCommutator (parityPart (R := R) (blockParity (Fin m) (Fin n ⊕ Fin n))) X Y)
        (ospSubmodule R m n) ⊥ := by
  refine ⟨?_, fun h => ⟨n, rfl, h⟩⟩
  rintro ⟨k, hk, h⟩
  obtain rfl : n = k := by omega
  exact h

/-- Two Lie superalgebras that are both `osp(m|n)` are isomorphic. -/
theorem IsOsp.isIsomorphic {R L L' : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup L'] [Module R L'] {g : LieSuperalgebraB R L} {g' : LieSuperalgebraB R L'}
    {m n : ℕ} (h : g.IsOsp m n) (h' : g'.IsOsp m n) : g.IsIsomorphic g' := by
  obtain ⟨k, hk, h⟩ := h
  obtain ⟨k', hk', h'⟩ := h'
  obtain rfl : k = k' := by omega
  exact IsSubquotientOf.isIsomorphic h h'

/-- A Lie superalgebra isomorphic to `osp(m|n)` is `osp(m|n)`. -/
theorem IsOsp.of_isIsomorphic {R L L' : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup L'] [Module R L'] {g : LieSuperalgebraB R L} {g' : LieSuperalgebraB R L'}
    {m n : ℕ} (h : g.IsOsp m n) (hiso : g.IsIsomorphic g') : g'.IsOsp m n := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨k, hk, IsSubquotientOf.of_isIsomorphic h hiso⟩

/-- No Lie superalgebra is `osp(m|n)` for odd `n`. -/
theorem not_isOsp_of_odd {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (g : LieSuperalgebraB R L) (m n : ℕ) (hn : Odd n) : ¬g.IsOsp m n := by
  rintro ⟨k, rfl, -⟩
  exact (Nat.not_odd_iff_even.2 (even_two_mul k)) hn

end Osp

/-! ### The quotient by a central element, and `psl(n|n)` -/

section ModCentral

variable {A : Type*} [Ring A] [Algebra R A] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

/-- The supercommutator followed by the projection `x ↦ x - τ(x) c` along an element `c`. -/
noncomputable def centralBracket (c : A) (τ : A →ₗ[R] R) (x y : A) : A :=
  LieSuper.superCommutator 𝒜 x y - τ (LieSuper.superCommutator 𝒜 x y) • c

/-- The supercommutator of homogeneous elements is super-antisymmetric. -/
theorem _root_.LieSuper.superCommutator_skew {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i)
    (hy : y ∈ 𝒜 j) :
    LieSuper.superCommutator 𝒜 x y =
      -((-1 : R) ^ (i.val * j.val) • LieSuper.superCommutator 𝒜 y x) :=
  superBracket_skew (p := 𝒜) (b := LieSuper.superCommutator 𝒜)
    (fun _ _ _ _ hx hy => LieSuper.superCommutator_of_mem hx hy) hx hy

/-- The supercommutator of homogeneous elements satisfies the super Jacobi identity. -/
theorem _root_.LieSuper.superCommutator_jacobi {i j k : ZMod 2} {x y z : A} (hx : x ∈ 𝒜 i)
    (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    (-1 : R) ^ (k.val * i.val) • LieSuper.superCommutator 𝒜 x (LieSuper.superCommutator 𝒜 y z) +
        (-1 : R) ^ (j.val * k.val) •
          LieSuper.superCommutator 𝒜 z (LieSuper.superCommutator 𝒜 x y) +
      (-1 : R) ^ (i.val * j.val) • LieSuper.superCommutator 𝒜 y (LieSuper.superCommutator 𝒜 z x) =
        0 :=
  superBracket_jacobi (p := 𝒜) (b := LieSuper.superCommutator 𝒜)
    (fun _ _ _ _ hx hy => SetLike.mul_mem_graded hx hy)
    (fun _ _ _ _ hx hy => LieSuper.superCommutator_of_mem hx hy) hx hy hz

/-- The supercommutator with the unit on the left vanishes. -/
theorem _root_.LieSuper.superCommutator_one_left (x : A) :
    LieSuper.superCommutator 𝒜 1 x = 0 := by
  rw [← LieSuper.proj_zero_add_proj_one 𝒜 x, map_add,
    LieSuper.superCommutator_skew 𝒜 (SetLike.GradedOne.one_mem : (1 : A) ∈ 𝒜 0)
      (LieSuper.proj_mem 𝒜 0 x),
    LieSuper.superCommutator_skew 𝒜 (SetLike.GradedOne.one_mem : (1 : A) ∈ 𝒜 0)
      (LieSuper.proj_mem 𝒜 1 x), LieSuper.superCommutator_one_right,
    LieSuper.superCommutator_one_right]
  simp

variable (S : Submodule R A) (c : A) (τ : A →ₗ[R] R)

/-- The quotient of a graded subspace `S` closed under the supercommutator by an even element `c`
of `S` whose supercommutators vanish, realised on the kernel in `S` of a linear form `τ` with
`τ c = 1` that vanishes on the odd elements: the bracket is the supercommutator followed by the
projection `x ↦ x - τ(x) c`. -/
noncomputable def modCentral (hcl : ∀ x ∈ S, ∀ y ∈ S, LieSuper.superCommutator 𝒜 x y ∈ S)
    (hgr : S ≤ (S ⊓ 𝒜 0) ⊔ (S ⊓ 𝒜 1)) (hcS : c ∈ S) (hc0 : c ∈ 𝒜 0)
    (hcr : ∀ x, LieSuper.superCommutator 𝒜 x c = 0) (hτc : τ c = 1)
    (hτ : ∀ x ∈ 𝒜 1, τ x = 0) : LieSuperalgebraB R (S ⊓ LinearMap.ker τ : Submodule R A) :=
  ofSubspace 𝒜 (centralBracket 𝒜 c τ) (S ⊓ LinearMap.ker τ)
    (fun x x' y => by simp only [centralBracket, map_add, LinearMap.add_apply, add_smul]; abel)
    (fun a x y => by
      simp only [centralBracket, map_smul, LinearMap.smul_apply, smul_sub, smul_smul, smul_eq_mul])
    (fun x y y' => by simp only [centralBracket, map_add, add_smul]; abel)
    (fun a x y => by
      simp only [centralBracket, map_smul, smul_sub, smul_smul, smul_eq_mul])
    (fun x hx y hy => ⟨S.sub_mem (hcl x hx.1 y hy.1) (S.smul_mem _ hcS), LinearMap.mem_ker.2 (by
      rw [centralBracket, map_sub, map_smul, hτc, smul_eq_mul, mul_one, sub_self])⟩)
    (fun _ h0 h1 => LieSuper.eq_zero_of_mem_zero_of_mem_one 𝒜 h0 h1)
    (fun x hx => by
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hgr hx.1)
      have hτv : τ v = 0 := hτ v hv.2
      have hτu : τ u = 0 := by
        have h := LinearMap.mem_ker.1 hx.2
        rwa [← huv, map_add, hτv, add_zero] at h
      rw [← huv]
      exact Submodule.add_mem_sup ⟨⟨hu.1, LinearMap.mem_ker.2 hτu⟩, hu.2⟩
        ⟨⟨hv.1, LinearMap.mem_ker.2 hτv⟩, hv.2⟩)
    (fun i j x y _ _ hx hy => by
      have hm := LieSuper.superCommutator_mem 𝒜 hx hy
      rcases ZMod.two_eq_zero_or_one (i + j) with h | h
      · rw [h] at hm ⊢
        exact Submodule.sub_mem _ hm (Submodule.smul_mem _ _ hc0)
      · rw [h] at hm ⊢
        rw [centralBracket, hτ _ hm, zero_smul, sub_zero]
        exact hm)
    (fun i j x y _ _ hx hy => by
      rw [centralBracket, centralBracket, LieSuper.superCommutator_skew 𝒜 hx hy]
      simp only [map_neg, map_smul, smul_eq_mul, neg_smul, smul_sub, smul_smul, neg_sub_neg]
      abel)
    (fun i j k x y z _ _ _ hx hy hz => by
      have key : ∀ u v w : A, centralBracket 𝒜 c τ u (centralBracket 𝒜 c τ v w) =
          LieSuper.superCommutator 𝒜 u (LieSuper.superCommutator 𝒜 v w) -
            τ (LieSuper.superCommutator 𝒜 u (LieSuper.superCommutator 𝒜 v w)) • c := by
        intro u v w
        have e : LieSuper.superCommutator 𝒜 u (centralBracket 𝒜 c τ v w) =
            LieSuper.superCommutator 𝒜 u (LieSuper.superCommutator 𝒜 v w) := by
          rw [centralBracket, map_sub, map_smul, hcr, smul_zero, sub_zero]
        rw [centralBracket, e]
      have hj := LieSuper.superCommutator_jacobi 𝒜 hx hy hz
      have hτj := congrArg τ hj
      simp only [map_add, map_smul, map_zero, smul_eq_mul] at hτj
      rw [key, key, key]
      simp only [smul_sub, smul_smul]
      calc _ = ((-1 : R) ^ (k.val * i.val) •
              LieSuper.superCommutator 𝒜 x (LieSuper.superCommutator 𝒜 y z) +
            (-1 : R) ^ (j.val * k.val) •
              LieSuper.superCommutator 𝒜 z (LieSuper.superCommutator 𝒜 x y) +
            (-1 : R) ^ (i.val * j.val) •
              LieSuper.superCommutator 𝒜 y (LieSuper.superCommutator 𝒜 z x)) -
          ((-1 : R) ^ (k.val * i.val) *
              τ (LieSuper.superCommutator 𝒜 x (LieSuper.superCommutator 𝒜 y z)) +
            (-1 : R) ^ (j.val * k.val) *
              τ (LieSuper.superCommutator 𝒜 z (LieSuper.superCommutator 𝒜 x y)) +
            (-1 : R) ^ (i.val * j.val) *
              τ (LieSuper.superCommutator 𝒜 y (LieSuper.superCommutator 𝒜 z x))) • c := by
            simp only [add_smul]
            abel
        _ = 0 := by rw [hj, hτj, zero_smul, sub_zero])

/-- The Lie superalgebra `modCentral` is the subquotient of `S` by the span of `c`. -/
theorem modCentral_isSubquotientOf (hcl : ∀ x ∈ S, ∀ y ∈ S, LieSuper.superCommutator 𝒜 x y ∈ S)
    (hgr : S ≤ (S ⊓ 𝒜 0) ⊔ (S ⊓ 𝒜 1)) (hcS : c ∈ S) (hc0 : c ∈ 𝒜 0)
    (hcr : ∀ x, LieSuper.superCommutator 𝒜 x c = 0)
    (hcl' : ∀ x, LieSuper.superCommutator 𝒜 c x = 0) (hτc : τ c = 1)
    (hτ : ∀ x ∈ 𝒜 1, τ x = 0) :
    (modCentral 𝒜 S c τ hcl hgr hcS hc0 hcr hτc hτ).IsSubquotientOf 𝒜
      (fun x y => LieSuper.superCommutator 𝒜 x y) S (Submodule.span R {c}) := by
  have hmem : ∀ x : S, ((LinearMap.id - (LinearMap.toSpanSingleton R A c).comp τ).comp S.subtype) x ∈
      S ⊓ LinearMap.ker τ := by
    intro x
    refine ⟨S.sub_mem x.2 (S.smul_mem _ hcS), LinearMap.mem_ker.2 ?_⟩
    simp [hτc]
  refine ⟨hcl, hgr, LinearMap.codRestrict (S ⊓ LinearMap.ker τ)
    ((LinearMap.id - (LinearMap.toSpanSingleton R A c).comp τ).comp S.subtype) hmem, ?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨⟨t.1, t.2.1⟩, Subtype.ext ?_⟩
    simp [LinearMap.mem_ker.1 t.2.2]
  · intro x
    rw [Submodule.mem_span_singleton]
    constructor
    · intro h
      have h' := congrArg Subtype.val h
      simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.sub_apply, LinearMap.id_apply, LinearMap.toSpanSingleton_apply,
        ZeroMemClass.coe_zero] at h'
      exact ⟨τ x, (sub_eq_zero.1 h').symm⟩
    · rintro ⟨a, ha⟩
      refine Subtype.ext ?_
      simp [← ha, hτc]
  · intro i x hx
    change (x : A) - τ x • c ∈ 𝒜 i
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · exact Submodule.sub_mem _ hx (Submodule.smul_mem _ _ hc0)
    · rw [hτ _ hx, zero_smul, sub_zero]
      exact hx
  · intro x y z hz
    refine Subtype.ext ?_
    change (z : A) - τ z • c = centralBracket 𝒜 c τ ((x : A) - τ x • c) ((y : A) - τ y • c)
    have e : LieSuper.superCommutator 𝒜 ((x : A) - τ x • c) ((y : A) - τ y • c) =
        LieSuper.superCommutator 𝒜 x y := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hcr, hcl',
        smul_zero, sub_zero]
    rw [centralBracket, e, hz]

end ModCentral

section Psl

open Matrix

/-- The trace of an odd matrix is zero. -/
theorem trace_of_mem_parityPart_one {ι : Type*} [Fintype ι] (ε : ι → ZMod 2) {X : Matrix ι ι R}
    (hX : X ∈ parityPart ε 1) : Matrix.trace X = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h : ε a + ε a ≠ 1 := by
    rcases ZMod.two_eq_zero_or_one (ε a) with h | h <;> rw [h] <;> decide
  rw [Matrix.diag_apply, hX a a h]

/-- The identity matrix has supertrace zero when there are as many even as odd basis vectors. -/
theorem supertrace_blockParity_one (n : ℕ) :
    supertrace (R := R) (blockParity (Fin n) (Fin n)) 1 = 0 := by
  rw [supertrace_apply, Fintype.sum_sum_type]
  simp [blockParity, ZMod.val_one]

/-- The scalar matrix `(2n)⁻¹` of size `2n` has trace one. -/
theorem trace_inv_smul_one {F : Type*} [Field F] [CharZero F] (n : ℕ) (hn : 0 < n) :
    Matrix.traceLinearMap (Fin n ⊕ Fin n) F F
      ((2 * (n : F))⁻¹ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F)) = 1 := by
  have hn' : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [map_smul, Matrix.traceLinearMap_apply, Matrix.trace_one, Fintype.card_sum,
    Fintype.card_fin, smul_eq_mul]
  push_cast
  field_simp
  ring

end Psl

/-! ### The even part as a Lie algebra -/

/-- The even part of `g`, with the bracket of `g`, is a copy of the Lie algebra `K`: there is an
injective linear map from `K` onto the even part of `g` that preserves brackets. -/
def EvenPartIs {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] (g : LieSuperalgebraB R L)
    (K : Type*) [LieRing K] [LieAlgebra R K] : Prop :=
  ∃ f : K →ₗ[R] L, Function.Injective f ∧ LinearMap.range f = g.part 0 ∧
    ∀ a b : K, f ⁅a, b⁆ = g.bracket (f a) (f b)

/-! ### Lie superalgebras from a Lie algebra, a module and a pairing -/

section OfPairing

variable {R : Type*} [CommRing R] {G M : Type*} [LieRing G] [LieAlgebra R G] [AddCommGroup M]
  [Module R M]

/-- The degrees of `G × M`: the elements of `G` are even and those of `M` are odd. -/
def pairingPart (R : Type*) [CommRing R] (G M : Type*) [AddCommGroup G] [Module R G]
    [AddCommGroup M] [Module R M] (i : ZMod 2) : Submodule R (G × M) :=
  if i = 0 then Submodule.prod ⊤ ⊥ else Submodule.prod ⊥ ⊤

/-- The even elements of `G × M` are those with no component in `M`. -/
theorem mem_pairingPart_zero {x : G × M} : x ∈ pairingPart R G M 0 ↔ x.2 = 0 := by
  simp [pairingPart, Submodule.mem_prod]

/-- The odd elements of `G × M` are those with no component in `G`. -/
theorem mem_pairingPart_one {x : G × M} : x ∈ pairingPart R G M 1 ↔ x.1 = 0 := by
  simp [pairingPart, Submodule.mem_prod]

variable (act : G →ₗ[R] M →ₗ[R] M) (P : M →ₗ[R] M →ₗ[R] G)

/-- The bracket on `G × M` made of the bracket of the Lie algebra `G`, an action of `G` on `M`
and a pairing of `M` with values in `G`. -/
def pairingBracket : G × M →ₗ[R] G × M →ₗ[R] G × M :=
  LinearMap.mk₂ R (fun x y => (⁅x.1, y.1⁆ + P x.2 y.2, act x.1 y.2 - act y.1 x.2))
    (fun x x' y => by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.snd_add, add_lie, map_add, LinearMap.add_apply]
        abel
      · simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
        abel)
    (fun c x y => by
      refine Prod.ext ?_ ?_
      · simp only [Prod.smul_fst, Prod.smul_snd, smul_lie, map_smul, LinearMap.smul_apply,
          smul_add]
      · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_sub])
    (fun x y y' => by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.snd_add, lie_add, map_add]
        abel
      · simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
        abel)
    (fun c x y => by
      refine Prod.ext ?_ ?_
      · simp only [Prod.smul_fst, Prod.smul_snd, lie_smul, map_smul, smul_add]
      · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_sub])

/-- The formula for `pairingBracket`. -/
theorem pairingBracket_apply (x y : G × M) :
    pairingBracket act P x y = (⁅x.1, y.1⁆ + P x.2 y.2, act x.1 y.2 - act y.1 x.2) :=
  rfl

/-- The Lie superalgebra `G ⊕ M` with even part a Lie algebra `G` and odd part a module `M`
over it, from a symmetric `G`-equivariant pairing `P : M × M → G` such that
`P(m, n) l + P(n, l) m + P(l, m) n = 0`. -/
def ofPairing (hact : ∀ a b m, act ⁅a, b⁆ m = act a (act b m) - act b (act a m))
    (hsymm : ∀ m n, P m n = P n m)
    (hequi : ∀ a m n, ⁅a, P m n⁆ = P (act a m) n + P m (act a n))
    (hcub : ∀ l m n, act (P m n) l + act (P n l) m + act (P l m) n = 0) :
    LieSuperalgebraB R (G × M) where
  part := pairingPart R G M
  isCompl := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x h0 h1
      exact Prod.ext (mem_pairingPart_one.1 h1) (mem_pairingPart_zero.1 h0)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : x = (x.1, 0) + (0, x.2) := by simp
      rw [hx]
      exact Submodule.add_mem_sup (mem_pairingPart_zero.2 rfl) (mem_pairingPart_one.2 rfl)
  bracket := pairingBracket act P
  bracket_mem := by
    intro i j x y hx hy
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl
    · rw [add_zero, mem_pairingPart_zero, pairingBracket_apply]
      simp [mem_pairingPart_zero.1 hx, mem_pairingPart_zero.1 hy]
    · rw [zero_add, mem_pairingPart_one, pairingBracket_apply]
      simp [mem_pairingPart_zero.1 hx, mem_pairingPart_one.1 hy]
    · rw [add_zero, mem_pairingPart_one, pairingBracket_apply]
      simp [mem_pairingPart_one.1 hx, mem_pairingPart_zero.1 hy]
    · rw [h11, mem_pairingPart_zero, pairingBracket_apply]
      simp [mem_pairingPart_one.1 hx, mem_pairingPart_one.1 hy]
  bracket_skew := by
    intro i j x y hx hy
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl
    · simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul, pairingBracket_apply,
        mem_pairingPart_zero.1 hx, mem_pairingPart_zero.1 hy, map_zero]
      refine Prod.ext ?_ ?_
      · simp
      · simp
    · simp only [ZMod.val_zero, zero_mul, pow_zero, one_smul, pairingBracket_apply,
        mem_pairingPart_zero.1 hx, mem_pairingPart_one.1 hy, map_zero, LinearMap.zero_apply]
      refine Prod.ext ?_ ?_
      · simp
      · simp
    · simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul, pairingBracket_apply,
        mem_pairingPart_one.1 hx, mem_pairingPart_zero.1 hy, map_zero, LinearMap.zero_apply]
      refine Prod.ext ?_ ?_
      · simp
      · simp
    · simp only [ZMod.val_one, mul_one, pow_one, neg_smul, one_smul, neg_neg, pairingBracket_apply,
        mem_pairingPart_one.1 hx, mem_pairingPart_one.1 hy, map_zero, LinearMap.zero_apply]
      refine Prod.ext ?_ ?_
      · simp [hsymm x.2 y.2]
      · simp
  jacobi := by
    intro i j k x y z hx hy hz
    obtain ⟨a, l⟩ := x
    obtain ⟨b, m⟩ := y
    obtain ⟨c, n⟩ := z
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one k with rfl | rfl
    · obtain rfl : l = 0 := mem_pairingPart_zero.1 hx
      obtain rfl : m = 0 := mem_pairingPart_zero.1 hy
      obtain rfl : n = 0 := mem_pairingPart_zero.1 hz
      simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul, pairingBracket_apply, map_zero,
        add_zero, sub_zero]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.fst_zero]
        rw [← lie_jacobi a b c]
        abel
      · simp
    · obtain rfl : l = 0 := mem_pairingPart_zero.1 hx
      obtain rfl : m = 0 := mem_pairingPart_zero.1 hy
      obtain rfl : c = 0 := mem_pairingPart_one.1 hz
      simp only [ZMod.val_zero, mul_zero, zero_mul, pow_zero, one_smul, pairingBracket_apply,
        map_zero, LinearMap.zero_apply, add_zero, sub_zero, zero_sub, lie_zero, zero_lie,
        map_neg, neg_zero]
      refine Prod.ext ?_ ?_
      · simp
      · simp [hact a b n]
    · obtain rfl : l = 0 := mem_pairingPart_zero.1 hx
      obtain rfl : b = 0 := mem_pairingPart_one.1 hy
      obtain rfl : n = 0 := mem_pairingPart_zero.1 hz
      simp only [ZMod.val_zero, mul_zero, zero_mul, pow_zero, one_smul, pairingBracket_apply,
        map_zero, LinearMap.zero_apply, add_zero, sub_zero, zero_sub, lie_zero, zero_lie,
        map_neg, neg_zero]
      refine Prod.ext ?_ ?_
      · simp
      · simp [hact c a m]
    · obtain rfl : l = 0 := mem_pairingPart_zero.1 hx
      obtain rfl : b = 0 := mem_pairingPart_one.1 hy
      obtain rfl : c = 0 := mem_pairingPart_one.1 hz
      simp only [ZMod.val_zero, ZMod.val_one, mul_zero, mul_one, pow_zero, pow_one, one_smul,
        neg_smul, pairingBracket_apply, map_zero, LinearMap.zero_apply, add_zero, sub_zero,
        zero_sub, lie_zero, zero_lie, map_neg, zero_add, neg_zero]
      refine Prod.ext ?_ ?_
      · simp [hequi a m n, hsymm n (act a m)]
      · simp
    · obtain rfl : a = 0 := mem_pairingPart_one.1 hx
      obtain rfl : m = 0 := mem_pairingPart_zero.1 hy
      obtain rfl : n = 0 := mem_pairingPart_zero.1 hz
      simp only [ZMod.val_zero, mul_zero, zero_mul, pow_zero, one_smul, pairingBracket_apply,
        map_zero, LinearMap.zero_apply, add_zero, sub_zero, zero_sub, lie_zero, zero_lie,
        map_neg, neg_zero]
      refine Prod.ext ?_ ?_
      · simp
      · simp only [Prod.snd_add, Prod.snd_zero, hact b c l]
        abel
    · obtain rfl : a = 0 := mem_pairingPart_one.1 hx
      obtain rfl : m = 0 := mem_pairingPart_zero.1 hy
      obtain rfl : c = 0 := mem_pairingPart_one.1 hz
      simp only [ZMod.val_zero, ZMod.val_one, mul_zero, mul_one, pow_zero, pow_one,
        one_smul, neg_smul, pairingBracket_apply, map_zero, LinearMap.zero_apply, add_zero,
        sub_zero, zero_sub, lie_zero, zero_lie, map_neg, zero_add, neg_zero]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.fst_neg, Prod.fst_zero, hequi b n l, hsymm l (act b n)]
        abel
      · simp
    · obtain rfl : a = 0 := mem_pairingPart_one.1 hx
      obtain rfl : b = 0 := mem_pairingPart_one.1 hy
      obtain rfl : n = 0 := mem_pairingPart_zero.1 hz
      simp only [ZMod.val_zero, ZMod.val_one, mul_zero, mul_one, pow_zero, pow_one,
        one_smul, neg_smul, pairingBracket_apply, map_zero, LinearMap.zero_apply, add_zero,
        sub_zero, zero_sub, lie_zero, zero_lie, map_neg, zero_add, neg_zero]
      refine Prod.ext ?_ ?_
      · simp [hequi c l m, hsymm m (act c l)]
      · simp
    · obtain rfl : a = 0 := mem_pairingPart_one.1 hx
      obtain rfl : b = 0 := mem_pairingPart_one.1 hy
      obtain rfl : c = 0 := mem_pairingPart_one.1 hz
      simp only [ZMod.val_one, mul_one, pow_one, neg_smul, one_smul, pairingBracket_apply,
        map_zero, LinearMap.zero_apply, add_zero, sub_zero, zero_sub, lie_zero, zero_lie,
        zero_add]
      refine Prod.ext ?_ ?_
      · simp
      · have h := hcub l m n
        simp only [Prod.snd_add, Prod.snd_neg, Prod.snd_zero]
        rw [← h]
        abel

variable {act P}

section Properties

variable (hact : ∀ a b m, act ⁅a, b⁆ m = act a (act b m) - act b (act a m))
  (hsymm : ∀ m n, P m n = P n m)
  (hequi : ∀ a m n, ⁅a, P m n⁆ = P (act a m) n + P m (act a n))
  (hcub : ∀ l m n, act (P m n) l + act (P n l) m + act (P l m) n = 0)

/-- The bracket of `ofPairing`. -/
theorem ofPairing_bracket (x y : G × M) :
    (ofPairing act P hact hsymm hequi hcub).bracket x y =
      (⁅x.1, y.1⁆ + P x.2 y.2, act x.1 y.2 - act y.1 x.2) :=
  rfl

/-- The even part of `ofPairing` is `G`. -/
theorem mem_ofPairing_part_zero {x : G × M} :
    x ∈ (ofPairing act P hact hsymm hequi hcub).part 0 ↔ x.2 = 0 :=
  mem_pairingPart_zero

/-- The odd part of `ofPairing` is `M`. -/
theorem mem_ofPairing_part_one {x : G × M} :
    x ∈ (ofPairing act P hact hsymm hequi hcub).part 1 ↔ x.1 = 0 :=
  mem_pairingPart_one

/-- The even part of `ofPairing` is the Lie algebra `G`. -/
theorem ofPairing_evenPartIs : (ofPairing act P hact hsymm hequi hcub).EvenPartIs G := by
  refine ⟨LinearMap.inl R G M, LinearMap.inl_injective, ?_, fun a b => ?_⟩
  · ext x
    rw [mem_ofPairing_part_zero]
    constructor
    · rintro ⟨a, rfl⟩
      rfl
    · intro hx
      exact ⟨x.1, Prod.ext rfl hx.symm⟩
  · rw [ofPairing_bracket]
    simp

/-- The odd part of `ofPairing` has the dimension of the module `M`. -/
theorem finrank_ofPairing_part_one :
    Module.finrank R ((ofPairing act P hact hsymm hequi hcub).part 1) = Module.finrank R M := by
  let f : M →ₗ[R] (ofPairing act P hact hsymm hequi hcub).part 1 :=
    (LinearMap.inr R G M).codRestrict _ fun m => mem_pairingPart_one.2 rfl
  have hf : Function.Bijective f := by
    refine ⟨fun m n h => ?_, fun x => ⟨x.1.2, Subtype.ext (Prod.ext ?_ rfl)⟩⟩
    · exact congrArg (fun x => x.1.2) h
    · exact (mem_pairingPart_one.1 x.2).symm
  exact (LinearEquiv.ofBijective f hf).finrank_eq.symm

/-- `ofPairing` is simple if its bracket is not zero and every pair of a subspace `J` of `G` and
a subspace `N` of `M` that is stable under all the operations is `(0, 0)` or `(G, M)`. -/
theorem ofPairing_isSimple (hne : ∃ x y : G × M, pairingBracket act P x y ≠ 0)
    (h : ∀ (J : Submodule R G) (N : Submodule R M), (∀ a b : G, b ∈ J → ⁅a, b⁆ ∈ J) →
      (∀ (a : G) (n : M), n ∈ N → act a n ∈ N) → (∀ m n : M, n ∈ N → P m n ∈ J) →
      (∀ (a : G) (m : M), a ∈ J → act a m ∈ N) → (J = ⊥ ∧ N = ⊥) ∨ (J = ⊤ ∧ N = ⊤)) :
    (ofPairing act P hact hsymm hequi hcub).IsSimple := by
  refine ⟨hne, fun I hI => ?_⟩
  obtain ⟨hgr, hid⟩ := hI
  have hsplit : ∀ x : G × M, x ∈ I → (x.1, (0 : M)) ∈ I ∧ ((0 : G), x.2) ∈ I := by
    intro x hx
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hgr hx)
    have hu2 : u.2 = 0 := mem_pairingPart_zero.1 hu.2
    have hv1 : v.1 = 0 := mem_pairingPart_one.1 hv.2
    have h1 : (x.1, (0 : M)) = u := by
      rw [← huv]
      exact Prod.ext (by simp [hv1]) hu2.symm
    have h2 : ((0 : G), x.2) = v := by
      rw [← huv]
      exact Prod.ext hv1.symm (by simp [hu2])
    rw [h1, h2]
    exact ⟨hu.1, hv.1⟩
  have hmem : ∀ x : G × M, x ∈ I ↔
      x.1 ∈ I.comap (LinearMap.inl R G M) ∧ x.2 ∈ I.comap (LinearMap.inr R G M) := by
    intro x
    refine ⟨fun hx => hsplit x hx, fun hx => ?_⟩
    have : x = (x.1, 0) + (0, x.2) := by simp
    rw [this]
    exact I.add_mem hx.1 hx.2
  have hbr : ∀ x y : G × M, y ∈ I →
      (⁅x.1, y.1⁆ + P x.2 y.2, act x.1 y.2 - act y.1 x.2) ∈ I := hid
  rcases h (I.comap (LinearMap.inl R G M)) (I.comap (LinearMap.inr R G M))
      (fun a b hb => by
        have := hbr (a, 0) (b, 0) hb
        simpa using this)
      (fun a n hn => by
        have := hbr (a, 0) (0, n) hn
        simpa using this)
      (fun m n hn => by
        have := hbr (0, m) (0, n) hn
        simpa using this)
      (fun a m ha => by
        have := I.neg_mem (hbr (0, m) (a, 0) ha)
        simpa using this) with ⟨hJ, hN⟩ | ⟨hJ, hN⟩
  · left
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have hx' := (hmem x).1 hx
    rw [hJ, hN] at hx'
    exact Prod.ext ((Submodule.mem_bot R).1 hx'.1) ((Submodule.mem_bot R).1 hx'.2)
  · right
    refine eq_top_iff.2 fun x _ => (hmem x).2 ?_
    rw [hJ, hN]
    exact ⟨Submodule.mem_top, Submodule.mem_top⟩

end Properties

end OfPairing

/-! ### The Lie superalgebra `sl(2) ⊕ K ⊕ (k² ⊗ V)` -/

section Plane

open Matrix LieAlgebra.SpecialLinear

variable {R : Type*} [CommRing R] {K V : Type*} [LieRing K] [LieAlgebra R K] [AddCommGroup V]
  [Module R V]

/-- The diagonal entries of a `2 × 2` matrix of trace zero are opposite. -/
theorem sl_two_apply_one_one (A : sl (Fin 2) R) :
    (A : Matrix (Fin 2) (Fin 2) R) 1 1 = -(A : Matrix (Fin 2) (Fin 2) R) 0 0 := by
  have h : Matrix.trace (A : Matrix (Fin 2) (Fin 2) R) = 0 := A.2
  rw [Matrix.trace_fin_two] at h
  exact eq_neg_of_add_eq_zero_right h

variable (ρ : K →ₗ[R] V →ₗ[R] V) (B : V →ₗ[R] V →ₗ[R] R) (Φ : V →ₗ[R] V →ₗ[R] K) (c : R)

/-- The action of `sl(2) × K` on `k² ⊗ V`, written as `V × V`: a matrix acts on the pair and `K`
acts on each member. -/
def planeAct : (sl (Fin 2) R × K) →ₗ[R] (V × V) →ₗ[R] (V × V) :=
  LinearMap.mk₂ R
    (fun a T => ((a.1 : Matrix (Fin 2) (Fin 2) R) 0 0 • T.1 +
        (a.1 : Matrix (Fin 2) (Fin 2) R) 0 1 • T.2 + ρ a.2 T.1,
      (a.1 : Matrix (Fin 2) (Fin 2) R) 1 0 • T.1 + (a.1 : Matrix (Fin 2) (Fin 2) R) 1 1 • T.2 +
        ρ a.2 T.2))
    (fun a a' T => by
      refine Prod.ext ?_ ?_ <;>
        simp only [Prod.fst_add, Prod.snd_add, AddMemClass.coe_add, Matrix.add_apply, map_add,
          LinearMap.add_apply] <;> module)
    (fun r a T => by
      refine Prod.ext ?_ ?_ <;>
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, Matrix.smul_apply,
          map_smul, LinearMap.smul_apply, smul_eq_mul] <;> module)
    (fun a T T' => by
      refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> module)
    (fun r a T => by
      refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul] <;> module)

/-- The formula for `planeAct`. -/
theorem planeAct_apply (a : sl (Fin 2) R × K) (T : V × V) :
    planeAct ρ a T = ((a.1 : Matrix (Fin 2) (Fin 2) R) 0 0 • T.1 +
        (a.1 : Matrix (Fin 2) (Fin 2) R) 0 1 • T.2 + ρ a.2 T.1,
      (a.1 : Matrix (Fin 2) (Fin 2) R) 1 0 • T.1 + (a.1 : Matrix (Fin 2) (Fin 2) R) 1 1 • T.2 +
        ρ a.2 T.2) :=
  rfl

/-- The `sl(2)`-valued pairing on `k² ⊗ V` from a bilinear form `B` on `V`: on `x ⊗ s` and
`y ⊗ t` it is `B(s, t)` times the traceless matrix `w ↦ ω(y, w) x + ω(x, w) y`. -/
def planeMoment : (V × V) →ₗ[R] (V × V) →ₗ[R] sl (Fin 2) R :=
  LinearMap.mk₂ R
    (fun T T' => ⟨!![-(B T.1 T'.2 + B T.2 T'.1), 2 * B T.1 T'.1;
        -(2 * B T.2 T'.2), B T.1 T'.2 + B T.2 T'.1],
      LinearMap.mem_ker.2 (by simp [Matrix.trace_fin_two])⟩)
    (fun T₁ T₂ T' => Subtype.ext (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring))
    (fun r T T' => Subtype.ext (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring))
    (fun T T₁ T₂ => Subtype.ext (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring))
    (fun r T T' => Subtype.ext (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring))

/-- The matrix of `planeMoment`. -/
theorem planeMoment_apply (T T' : V × V) :
    (planeMoment B T T' : Matrix (Fin 2) (Fin 2) R) =
      !![-(B T.1 T'.2 + B T.2 T'.1), 2 * B T.1 T'.1;
        -(2 * B T.2 T'.2), B T.1 T'.2 + B T.2 T'.1] :=
  rfl

/-- The pairing on `k² ⊗ V` with values in `sl(2) × K`: `c` times the `sl(2)`-valued pairing of
`B`, and the `K`-valued pairing `ω ⊗ Φ`. -/
def planePair : (V × V) →ₗ[R] (V × V) →ₗ[R] (sl (Fin 2) R × K) :=
  LinearMap.mk₂ R (fun T T' => (c • planeMoment B T T', Φ T.1 T'.2 - Φ T.2 T'.1))
    (fun T₁ T₂ T' => by
      refine Prod.ext ?_ ?_
      · simp only [map_add, LinearMap.add_apply, smul_add, Prod.fst_add]
      · simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
        abel)
    (fun r T T' => by
      refine Prod.ext ?_ ?_
      · simp only [map_smul, LinearMap.smul_apply, Prod.smul_fst, smul_comm c r]
      · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_sub])
    (fun T T₁ T₂ => by
      refine Prod.ext ?_ ?_
      · simp only [map_add, smul_add, Prod.fst_add]
      · simp only [Prod.fst_add, Prod.snd_add, map_add]
        abel)
    (fun r T T' => by
      refine Prod.ext ?_ ?_
      · simp only [map_smul, Prod.smul_fst, smul_comm c r]
      · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_sub])

/-- The formula for `planePair`. -/
theorem planePair_apply (T T' : V × V) :
    planePair B Φ c T T' = (c • planeMoment B T T', Φ T.1 T'.2 - Φ T.2 T'.1) :=
  rfl

variable {ρ B Φ c}

/-- `planeAct` is an action of the Lie algebra `sl(2) × K` if `ρ` is one of `K`. -/
theorem planeAct_lie (hρ : ∀ X Y v, ρ ⁅X, Y⁆ v = ρ X (ρ Y v) - ρ Y (ρ X v))
    (a b : sl (Fin 2) R × K) (T : V × V) :
    planeAct ρ ⁅a, b⁆ T = planeAct ρ a (planeAct ρ b T) - planeAct ρ b (planeAct ρ a T) := by
  refine Prod.ext ?_ ?_ <;>
    simp only [planeAct_apply, LieAlgebra.Prod.bracket_apply, sl_bracket, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_two, hρ, map_add, map_smul, Prod.fst_sub, Prod.snd_sub] <;>
    module

/-- `planePair` is symmetric if `B` is symmetric and `Φ` is antisymmetric. -/
theorem planePair_symm (hBs : ∀ s t, B s t = B t s) (hΦa : ∀ s t, Φ s t = -Φ t s)
    (T T' : V × V) : planePair B Φ c T T' = planePair B Φ c T' T := by
  refine Prod.ext ?_ ?_
  · simp only [planePair_apply]
    congr 1
    refine Subtype.ext ?_
    rw [planeMoment_apply, planeMoment_apply, hBs T'.1 T.2, hBs T'.2 T.1, hBs T'.1 T.1,
      hBs T'.2 T.2, add_comm]
  · simp only [planePair_apply]
    rw [hΦa T'.1 T.2, hΦa T'.2 T.1]
    abel

/-- `planePair` is equivariant under `sl(2) × K` if `B` is invariant and `Φ` is equivariant
under `K`. -/
theorem planePair_equivariant (hBρ : ∀ X s t, B (ρ X s) t + B s (ρ X t) = 0)
    (hΦρ : ∀ X s t, ⁅X, Φ s t⁆ = Φ (ρ X s) t + Φ s (ρ X t)) (a : sl (Fin 2) R × K)
    (T T' : V × V) :
    ⁅a, planePair B Φ c T T'⁆ =
      planePair B Φ c (planeAct ρ a T) T' + planePair B Φ c T (planeAct ρ a T') := by
  have h1 : ∀ X s t, B (ρ X s) t = -B s (ρ X t) := fun X s t =>
    eq_neg_of_add_eq_zero_left (hBρ X s t)
  have htr := sl_two_apply_one_one a.1
  refine Prod.ext ?_ ?_
  · refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [planePair_apply, planeAct_apply, planeMoment_apply, Ring.lie_def, Matrix.mul_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two, h1, htr] <;> ring
  · simp only [planePair_apply, planeAct_apply, LieAlgebra.Prod.bracket_apply, lie_sub, hΦρ,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Prod.snd_add, htr]
    module

/-- The odd Jacobi identity for `planeAct` and `planePair` follows from the identity
`Φ(t, u) s + Φ(s, u) t = c (B(t, u) s + B(s, u) t - 2 B(s, t) u)`. -/
theorem planePair_cubic (hBs : ∀ s t, B s t = B t s) (hΦa : ∀ s t, Φ s t = -Φ t s)
    (hF : ∀ s t u, ρ (Φ t u) s + ρ (Φ s u) t =
      c • (B t u • s + B s u • t - (2 * B s t) • u)) (T T' T'' : V × V) :
    planeAct ρ (planePair B Φ c T' T'') T + planeAct ρ (planePair B Φ c T'' T) T' +
      planeAct ρ (planePair B Φ c T T') T'' = 0 := by
  refine Prod.ext ?_ ?_
  · have e1 := hF T.1 T'.1 T''.2
    have e2 := hF T'.1 T''.1 T.2
    have e3 := hF T''.1 T.1 T'.2
    simp only [planePair_apply, planeAct_apply, planeMoment_apply, SetLike.val_smul,
      Matrix.smul_apply, smul_eq_mul, Prod.fst_add, Prod.fst_zero, map_sub, LinearMap.sub_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [hΦa T''.2 T.1, hΦa T.2 T'.1, hΦa T'.2 T''.1, hBs T'.2 T''.1, hBs T''.2 T.1, hBs T.2 T'.1]
    simp only [map_neg, LinearMap.neg_apply]
    linear_combination (norm := module) e1 + e2 + e3
  · have e1 := hF T'.2 T''.2 T.1
    have e2 := hF T''.2 T.2 T'.1
    have e3 := hF T.2 T'.2 T''.1
    simp only [planePair_apply, planeAct_apply, planeMoment_apply, SetLike.val_smul,
      Matrix.smul_apply, smul_eq_mul, Prod.snd_add, Prod.snd_zero, map_sub, LinearMap.sub_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [hΦa T'.1 T''.2, hΦa T''.1 T.2, hΦa T.1 T'.2, hBs T'.1 T''.2, hBs T''.1 T.2, hBs T.1 T'.2]
    simp only [map_neg, LinearMap.neg_apply]
    linear_combination (norm := module) -e1 - e2 - e3

section PlaneExtension

variable (hρ : ∀ X Y v, ρ ⁅X, Y⁆ v = ρ X (ρ Y v) - ρ Y (ρ X v))
  (hBs : ∀ s t, B s t = B t s) (hBρ : ∀ X s t, B (ρ X s) t + B s (ρ X t) = 0)
  (hΦa : ∀ s t, Φ s t = -Φ t s)
  (hΦρ : ∀ X s t, ⁅X, Φ s t⁆ = Φ (ρ X s) t + Φ s (ρ X t))
  (hF : ∀ s t u, ρ (Φ t u) s + ρ (Φ s u) t = c • (B t u • s + B s u • t - (2 * B s t) • u))

/-- The Lie superalgebra `sl(2) ⊕ K ⊕ (k² ⊗ V)` with even part `sl(2) × K` and odd part
`k² ⊗ V`, for a Lie algebra `K`, a `K`-module `V` with an invariant symmetric bilinear form `B`
and an antisymmetric equivariant pairing `Φ : V × V → K` such that
`Φ(t, u) s + Φ(s, u) t = c (B(t, u) s + B(s, u) t - 2 B(s, t) u)`. -/
def planeExtension : LieSuperalgebraB R ((sl (Fin 2) R × K) × (V × V)) :=
  ofPairing (planeAct ρ) (planePair B Φ c) (planeAct_lie hρ) (planePair_symm hBs hΦa)
    (planePair_equivariant hBρ hΦρ) (planePair_cubic hBs hΦa hF)

/-- The even part of `planeExtension` is `sl(2) × K`. -/
theorem planeExtension_evenPartIs :
    (planeExtension hρ hBs hBρ hΦa hΦρ hF).EvenPartIs (sl (Fin 2) R × K) :=
  ofPairing_evenPartIs _ _ _ _

/-- The odd part of `planeExtension` has the dimension of `V × V`. -/
theorem finrank_planeExtension_part_one :
    Module.finrank R ((planeExtension hρ hBs hBρ hΦa hΦρ hF).part 1) = Module.finrank R (V × V) :=
  finrank_ofPairing_part_one _ _ _ _

end PlaneExtension

end Plane

section PlaneSimple

open Matrix LieAlgebra.SpecialLinear

variable {F : Type*} [Field F] {K V : Type*} [LieRing K] [LieAlgebra F K] [AddCommGroup V]
  [Module F V]

/-- A subspace of `sl(2) × K` that is stable under brackets and contains the matrix unit
`E₀₁` contains `sl(2)`. -/
theorem sl_two_mem_of_single_mem (h2 : (2 : F) ≠ 0) (J : Submodule F (sl (Fin 2) F × K))
    (hJ : ∀ a b : sl (Fin 2) F × K, b ∈ J → ⁅a, b⁆ ∈ J)
    (hE : (single (0 : Fin 2) 1 (by decide) (1 : F), (0 : K)) ∈ J) (A : sl (Fin 2) F) :
    (A, (0 : K)) ∈ J := by
  have hH : (singleSubSingle (0 : Fin 2) 1 (1 : F), (0 : K)) ∈ J := by
    have h := J.neg_mem (hJ (single (1 : Fin 2) 0 (by decide) (1 : F), 0) _ hE)
    convert h using 1
    refine Prod.ext (Subtype.ext ?_) (by simp)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ring.lie_def]
  have hF : (single (1 : Fin 2) 0 (by decide) (1 : F), (0 : K)) ∈ J := by
    have h := J.smul_mem (2 : F)⁻¹ (hJ (single (1 : Fin 2) 0 (by decide) (1 : F), 0) _ hH)
    convert h using 1
    refine Prod.ext (Subtype.ext ?_) (by simp)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]
    rw [← two_mul, mul_one, inv_mul_cancel₀ h2]
  have hA : (A, (0 : K)) = (A : Matrix (Fin 2) (Fin 2) F) 0 0 •
        (singleSubSingle (0 : Fin 2) 1 (1 : F), (0 : K)) +
      (A : Matrix (Fin 2) (Fin 2) F) 0 1 • (single (0 : Fin 2) 1 (by decide) (1 : F), (0 : K)) +
      (A : Matrix (Fin 2) (Fin 2) F) 1 0 • (single (1 : Fin 2) 0 (by decide) (1 : F), (0 : K)) := by
    refine Prod.ext (Subtype.ext ?_) (by simp)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl_two_apply_one_one]
  rw [hA]
  exact J.add_mem (J.add_mem (J.smul_mem _ hH) (J.smul_mem _ hE)) (J.smul_mem _ hF)

/-- The Lie algebra `sl(2)` has dimension `3`. -/
theorem finrank_sl_two (F : Type*) [Field F] : Module.finrank F (sl (Fin 2) F) = 3 := by
  have hne : Matrix.traceLinearMap (Fin 2) F F ≠ 0 := fun h => by
    have h1 := congrArg (fun φ : Matrix (Fin 2) (Fin 2) F →ₗ[F] F => φ (Matrix.single 0 0 1)) h
    simp at h1
  have h3 := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  rw [Module.finrank_matrix] at h3
  have h4 : Module.finrank F (sl (Fin 2) F) =
      Module.finrank F (LinearMap.ker (Matrix.traceLinearMap (Fin 2) F F)) := rfl
  simp at h3
  omega

variable {ρ : K →ₗ[F] V →ₗ[F] V} {B : V →ₗ[F] V →ₗ[F] F} {Φ : V →ₗ[F] V →ₗ[F] K} {c : F}

/-- The action of `sl(2) × K` on `k² ⊗ V` is faithful if that of `K` on `V ≠ 0` is. -/
theorem planeAct_faithful [Nontrivial V] (h2 : (2 : F) ≠ 0)
    (hρf : ∀ X, (∀ v, ρ X v = 0) → X = 0) (a : sl (Fin 2) F × K)
    (ha : ∀ T, planeAct ρ a T = 0) : a = 0 := by
  have h1 : ∀ v : V, (a.1 : Matrix (Fin 2) (Fin 2) F) 0 0 • v + ρ a.2 v = 0 ∧
      (a.1 : Matrix (Fin 2) (Fin 2) F) 1 0 • v = 0 := by
    intro v
    have h := ha (v, 0)
    rw [planeAct_apply] at h
    simpa using Prod.ext_iff.1 h
  have h2' : ∀ v : V, (a.1 : Matrix (Fin 2) (Fin 2) F) 0 1 • v = 0 ∧
      -(a.1 : Matrix (Fin 2) (Fin 2) F) 0 0 • v + ρ a.2 v = 0 := by
    intro v
    have h := ha (0, v)
    rw [planeAct_apply, sl_two_apply_one_one] at h
    simpa using Prod.ext_iff.1 h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h00 : (a.1 : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 := by
    have h : (2 * (a.1 : Matrix (Fin 2) (Fin 2) F) 0 0) • v = 0 := by
      linear_combination (norm := module) (h1 v).1 - (h2' v).2
    rcases smul_eq_zero.1 h with h | h
    · exact (mul_eq_zero.1 h).resolve_left h2
    · exact absurd h hv
  have h10 : (a.1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 :=
    (smul_eq_zero.1 (h1 v).2).resolve_right hv
  have h01 : (a.1 : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 :=
    (smul_eq_zero.1 (h2' v).1).resolve_right hv
  have hX : a.2 = 0 := hρf a.2 fun w => by
    have h := (h1 w).1
    rwa [h00, zero_smul, zero_add] at h
  refine Prod.ext (Subtype.ext ?_) hX
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h10, h01, sl_two_apply_one_one]

variable (hρ : ∀ X Y v, ρ ⁅X, Y⁆ v = ρ X (ρ Y v) - ρ Y (ρ X v))
  (hBs : ∀ s t, B s t = B t s) (hBρ : ∀ X s t, B (ρ X s) t + B s (ρ X t) = 0)
  (hΦa : ∀ s t, Φ s t = -Φ t s)
  (hΦρ : ∀ X s t, ⁅X, Φ s t⁆ = Φ (ρ X s) t + Φ s (ρ X t))
  (hF : ∀ s t u, ρ (Φ t u) s + ρ (Φ s u) t = c • (B t u • s + B s u • t - (2 * B s t) • u))

/-- Over a field of characteristic not two, `planeExtension` is simple if `c ≠ 0`, the form `B`
is non-degenerate, `K` acts faithfully on `V ≠ 0`, and the only subspace of `K` that is stable
under brackets with `K` and contains the values of `Φ` is `K`. -/
theorem planeExtension_isSimple [Nontrivial V] (h2 : (2 : F) ≠ 0) (hc : c ≠ 0)
    (hB : ∀ v, (∀ t, B v t = 0) → v = 0) (hρf : ∀ X, (∀ v, ρ X v = 0) → X = 0)
    (hΦs : ∀ J : Submodule F K, (∀ X Y : K, Y ∈ J → ⁅X, Y⁆ ∈ J) → (∀ s t, Φ s t ∈ J) → J = ⊤) :
    (planeExtension hρ hBs hBρ hΦa hΦρ hF).IsSimple := by
  refine ofPairing_isSimple _ _ _ _ ?_ ?_
  · refine ⟨((singleSubSingle (0 : Fin 2) 1 (1 : F), 0), 0),
      ((single (0 : Fin 2) 1 (by decide) (1 : F), 0), 0), fun h => ?_⟩
    rw [pairingBracket_apply] at h
    have h' := congrArg (fun x : (sl (Fin 2) F × K) × (V × V) =>
      (x.1.1 : Matrix (Fin 2) (Fin 2) F) 0 1) h
    simp [Ring.lie_def, Matrix.mul_apply, Matrix.single_apply] at h'
    exact h2 (by linear_combination h')
  · intro J N hJJ hJN hNJ hJN'
    by_cases hN : N = ⊥
    · refine Or.inl ⟨(Submodule.eq_bot_iff _).2 fun a ha => ?_, hN⟩
      refine planeAct_faithful h2 hρf a fun T => ?_
      have h := hJN' a T ha
      rwa [hN, Submodule.mem_bot] at h
    · obtain ⟨T, hTN, hT0⟩ := (Submodule.ne_bot_iff _).1 hN
      have hE : (single (0 : Fin 2) 1 (by decide) (1 : F), (0 : K)) ∈ J := by
        by_cases hT2 : T.2 = 0
        · have hT1 : T.1 ≠ 0 := fun h => hT0 (Prod.ext h hT2)
          obtain ⟨t, ht⟩ : ∃ t, B T.1 t ≠ 0 := by
            by_contra hcon
            push Not at hcon
            exact hT1 (hB _ hcon)
          have hm : planePair B Φ c (t, 0) T =
              (2 * c * B T.1 t) • (single (0 : Fin 2) 1 (by decide) (1 : F), (0 : K)) := by
            rw [planePair_apply]
            refine Prod.ext (Subtype.ext ?_) (by simp [hT2])
            ext i j
            fin_cases i <;> fin_cases j <;> simp [planeMoment_apply, hT2, hBs t T.1]
            ring
          have h := J.smul_mem (2 * c * B T.1 t)⁻¹ (hNJ (t, 0) T hTN)
          rwa [hm, inv_smul_smul₀ (mul_ne_zero (mul_ne_zero h2 hc) ht)] at h
        · obtain ⟨t, ht⟩ : ∃ t, B T.2 t ≠ 0 := by
            by_contra hcon
            push Not at hcon
            exact hT2 (hB _ hcon)
          have hm : ⁅(single (0 : Fin 2) 1 (by decide) (1 : F), (0 : K)),
                planePair B Φ c (t, 0) T⁆ =
              (2 * c * B T.2 t) • (single (0 : Fin 2) 1 (by decide) (1 : F), (0 : K)) := by
            rw [planePair_apply]
            refine Prod.ext (Subtype.ext ?_) (by simp)
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [planeMoment_apply, Matrix.single_apply, Ring.lie_def, Matrix.mul_apply,
                Matrix.vecMul, dotProduct, hBs t T.2]
            ring
          have h := J.smul_mem (2 * c * B T.2 t)⁻¹
            (hJJ (single (0 : Fin 2) 1 (by decide) (1 : F), 0) _ (hNJ (t, 0) T hTN))
          rwa [hm, inv_smul_smul₀ (mul_ne_zero (mul_ne_zero h2 hc) ht)] at h
      have hsl := sl_two_mem_of_single_mem h2 J hJJ hE
      have hNtop : N = ⊤ := by
        refine eq_top_iff.2 fun T' _ => ?_
        have h := hJN' _ (T'.1, -T'.2) (hsl (singleSubSingle (0 : Fin 2) 1 (1 : F)))
        convert h using 1
        rw [planeAct_apply]
        refine Prod.ext ?_ ?_ <;> simp []
      have hΦJ : ∀ s t, ((0 : sl (Fin 2) F), Φ s t) ∈ J := by
        intro s t
        have h := J.sub_mem (hNJ (s, 0) (0, t) (hNtop ▸ Submodule.mem_top))
          (hsl (c • planeMoment B (s, 0) (0, t)))
        convert h using 1
        rw [planePair_apply]
        simp
      have hK : J.comap (LinearMap.inr F (sl (Fin 2) F) K) = ⊤ :=
        hΦs _ (fun X Y hY => by
          have h := hJJ (0, X) (0, Y) hY
          simpa using h) hΦJ
      refine Or.inr ⟨eq_top_iff.2 fun a _ => ?_, hNtop⟩
      have ha : a = (a.1, 0) + (0, a.2) := by simp
      rw [ha]
      refine J.add_mem (hsl a.1) ?_
      have h : a.2 ∈ J.comap (LinearMap.inr F (sl (Fin 2) F) K) := hK ▸ Submodule.mem_top
      exact h

end PlaneSimple

/-! ### `planeExtension` of a Lie algebra of matrices as a subquotient -/

section PlaneSubquotient

open Matrix LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type*} [Field F] {n d : ℕ} (G : LieSubalgebra F (Matrix (Fin n) (Fin n) F))
  {ρ : G →ₗ[F] (Fin d → F) →ₗ[F] (Fin d → F)}
  {Φ : (Fin d → F) →ₗ[F] (Fin d → F) →ₗ[F] G} {c : F}
  (ρm : Matrix (Fin n) (Fin n) F → Matrix (Fin d) (Fin d) F)
  (Φm : (Fin d → F) → (Fin d → F) → Matrix (Fin n) (Fin n) F)
  (hρm : ∀ (X : G) v, ρ X v = ρm X *ᵥ v) (hΦm : ∀ s t, (Φ s t : Matrix (Fin n) (Fin n) F) = Φm s t)
  (hρ : ∀ X Y v, ρ ⁅X, Y⁆ v = ρ X (ρ Y v) - ρ Y (ρ X v))
  (hBs : ∀ s t : Fin d → F, dotProductBilin F F s t = dotProductBilin F F t s)
  (hBρ : ∀ X s t, dotProductBilin F F (ρ X s) t + dotProductBilin F F s (ρ X t) = 0)
  (hΦa : ∀ s t, Φ s t = -Φ t s)
  (hΦρ : ∀ X s t, ⁅X, Φ s t⁆ = Φ (ρ X s) t + Φ s (ρ X t))
  (hF : ∀ s t u, ρ (Φ t u) s + ρ (Φ s u) t =
    c • (dotProductBilin F F t u • s + dotProductBilin F F s u • t -
      (2 * dotProductBilin F F s t) • u))

/-- Membership in `planePart`, even degree. -/
theorem mem_planePart_zero {x : PlaneSpace F n d} : x ∈ planePart F n d 0 ↔ x.2 = 0 := by
  simp [planePart, Submodule.mem_prod]

/-- Membership in `planePart`, odd degree. -/
theorem mem_planePart_one {x : PlaneSpace F n d} : x ∈ planePart F n d 1 ↔ x.1 = 0 := by
  simp [planePart, Submodule.mem_prod]

/-- Membership in `planeSubmodule`. -/
theorem mem_planeSubmodule {S : Submodule F (Matrix (Fin n) (Fin n) F)} {x : PlaneSpace F n d} :
    x ∈ planeSubmodule F S d ↔ Matrix.trace x.1.1 = 0 ∧ x.1.2 ∈ S := by
  have h : x.1.1 ∈ sl (Fin 2) F ↔ Matrix.trace x.1.1 = 0 := Iff.rfl
  simp [planeSubmodule, Submodule.mem_prod, h]

include hΦm in
/-- The space `planeSubmodule` of a Lie algebra of matrices is closed under `planeBracket`. -/
theorem planeBracket_mem (c : F) (x : PlaneSpace F n d)
    (hx : x ∈ planeSubmodule F G.toSubmodule d) (y : PlaneSpace F n d)
    (hy : y ∈ planeSubmodule F G.toSubmodule d) :
    planeBracket ρm Φm c x y ∈ planeSubmodule F G.toSubmodule d := by
  rw [mem_planeSubmodule] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · simp only [planeBracket, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_mul_comm y.1.1,
      sub_self, zero_add, Matrix.trace_smul, Matrix.trace_fin_two_of]
    simp
  · simp only [planeBracket]
    refine G.toSubmodule.add_mem ?_ (G.toSubmodule.sub_mem ?_ ?_)
    · exact G.lie_mem hx.2 hy.2
    · rw [← hΦm]; exact (Φ _ _).2
    · rw [← hΦm]; exact (Φ _ _).2

/-- The linear map from `planeSubmodule` to `(sl(2) × G) × (k^d × k^d)`. -/
def planeMap : planeSubmodule F G.toSubmodule d →ₗ[F] (sl (Fin 2) F × G) × ((Fin d → F) × (Fin d → F))
    where
  toFun x := ((⟨x.1.1.1, (mem_planeSubmodule.1 x.2).1⟩, ⟨x.1.1.2, (mem_planeSubmodule.1 x.2).2⟩),
    x.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hρm hΦm in
/-- The Lie superalgebra `planeExtension` of a Lie algebra `G` of matrices is the subquotient by
zero of `planeSubmodule` under `planeBracket`. -/
theorem planeExtension_isSubquotientOf :
    (planeExtension hρ hBs hBρ hΦa hΦρ hF).IsSubquotientOf (planePart F n d)
      (planeBracket ρm Φm c) (planeSubmodule F G.toSubmodule d) ⊥ := by
  refine ⟨planeBracket_mem G ρm Φm hΦm c, ?_, planeMap G, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x = (x.1, 0) + (0, x.2) := by simp
    rw [hx']
    refine Submodule.add_mem_sup ⟨?_, mem_planePart_zero.2 rfl⟩ ⟨?_, mem_planePart_one.2 rfl⟩
    · exact mem_planeSubmodule.2 (mem_planeSubmodule.1 hx)
    · exact mem_planeSubmodule.2 ⟨by simp, G.toSubmodule.zero_mem⟩
  · intro y
    exact ⟨⟨((y.1.1.1, y.1.2.1), y.2), mem_planeSubmodule.2 ⟨y.1.1.2, y.1.2.2⟩⟩, rfl⟩
  · intro x
    rw [Submodule.mem_bot]
    constructor
    · intro h
      have h1 := congrArg (fun z : (sl (Fin 2) F × G) × ((Fin d → F) × (Fin d → F)) =>
        ((z.1.1 : Matrix (Fin 2) (Fin 2) F), (z.1.2 : Matrix (Fin n) (Fin n) F))) h
      have h2 := congrArg Prod.snd h
      exact Prod.ext h1 h2
    · intro h
      have hx : x = 0 := Subtype.ext h
      rw [hx, map_zero]
  · intro i x hx
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · exact (mem_ofPairing_part_zero _ _ _ _).2 (mem_planePart_zero.1 hx)
    · refine (mem_ofPairing_part_one _ _ _ _).2 ?_
      have h := mem_planePart_one.1 hx
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · intro x y z hz
    change planeMap G z = pairingBracket (planeAct ρ) (planePair (dotProductBilin F F) Φ c)
      (planeMap G x) (planeMap G y)
    rw [pairingBracket_apply]
    refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) (Prod.ext ?_ ?_)
    · have h := congrArg (fun w : PlaneSpace F n d => w.1.1) hz
      simp only [planeBracket] at h
      simp only [Prod.fst_add, planePair_apply]
      rw [AddMemClass.coe_add, SetLike.val_smul, planeMoment_apply]
      simp only [dotProductBilin_apply_apply]
      exact h
    · have h := congrArg (fun w : PlaneSpace F n d => w.1.2) hz
      simp only [planeBracket] at h
      simp only [Prod.snd_add, planePair_apply]
      rw [AddMemClass.coe_add, AddSubgroupClass.coe_sub, hΦm, hΦm]
      exact h
    · have h := congrArg (fun w : PlaneSpace F n d => w.2.1) hz
      simp only [planeBracket] at h
      simp only [Prod.fst_sub, planeAct_apply]
      rw [hρm, hρm]
      exact h
    · have h := congrArg (fun w : PlaneSpace F n d => w.2.2) hz
      simp only [planeBracket] at h
      simp only [Prod.snd_sub, planeAct_apply]
      rw [hρm, hρm]
      exact h

end PlaneSubquotient

end LieSuperalgebraB
