import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.StepRoots
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.ChainRestrictions

/-!
# Maps of roots of two steps over the root of their union

Two systems of roots on a chain with two steps over a local algebra whose units are squares are
isomorphic, by an isomorphism with any given map of the roots of the union that keeps the squares:
the root of the first step follows up to a sign and that of the second step is the quotient.  So
two such systems with maps to roots of the union of one target are isomorphic over it.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.UnitAssociative.exists_stepRoot_equiv`: the root of the second step.
* `LanglandsTheory.UnitAssociative.exists_twoStepHom`: the isomorphism over the target.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral LanglandsStatement.FactorisationOperation
open scoped TensorProduct

namespace LanglandsTheory.UnitAssociative

section Lines

variable {R : Type u} [CommRing R] {M M' D : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup D] [Module R D]

/-- Two generators of a free line differ by a unit. -/
theorem exists_isUnit_smul_eq (a b : R ≃ₗ[R] D) : ∃ c : R, IsUnit c ∧ a 1 = c • b 1 := by
  have h : ∀ (e : R ≃ₗ[R] D) z, z = e.symm z • e 1 := fun e z => by
    rw [← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
  refine ⟨b.symm (a 1), IsUnit.of_mul_eq_one (a.symm (b 1)) ?_, h b _⟩
  rw [← smul_eq_mul, ← map_smul, ← h b, a.symm_apply_apply]

/-- **Free roots of one line are isomorphic** when the units are squares. -/
theorem exists_rootEquiv (e : M ≃ₗ[R] R) (e' : M' ≃ₗ[R] R) {sq : M ⊗[R] M →ₗ[R] D}
    (hs : Function.Bijective sq) {sq' : M' ⊗[R] M' →ₗ[R] D} (hs' : Function.Bijective sq')
    (hsqr : ∀ c : R, IsUnit c → IsSquare c) :
    ∃ r : M' ≃ₗ[R] M, ∀ x y, sq (r x ⊗ₜ r y) = sq' (x ⊗ₜ y) := by
  let a : R ≃ₗ[R] D := (TensorProduct.lid R R).symm.trans
    ((TensorProduct.congr e'.symm e'.symm).trans (LinearEquiv.ofBijective sq' hs'))
  let b : R ≃ₗ[R] D := (TensorProduct.lid R R).symm.trans
    ((TensorProduct.congr e.symm e.symm).trans (LinearEquiv.ofBijective sq hs))
  obtain ⟨c, hc, habc⟩ := exists_isUnit_smul_eq a b
  obtain ⟨d, rfl⟩ := hsqr c hc
  refine ⟨e'.trans ((LinearEquiv.smulOfUnit (isUnit_of_mul_isUnit_left hc).unit).trans e.symm),
    fun x y => ?_⟩
  have hx : ∀ x, x = e' x • e'.symm 1 := fun x => by simp [← map_smul]
  have hr : ∀ x, e.symm (d * e' x) = (d * e' x) • e.symm 1 := fun x => by simp [← map_smul]
  change sq (e.symm (d * e' x) ⊗ₜ e.symm (d * e' y)) = _
  conv_rhs => rw [hx x, hx y]
  rw [hr, hr, TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, map_smul, map_smul,
    show sq' (e'.symm 1 ⊗ₜ e'.symm 1) = (d * d) • sq (e.symm 1 ⊗ₜ e.symm 1) from habc, smul_smul]
  exact congrArg (· • _) (by ring)

variable {M₂ M₂' M₃ M₃' D₁ D₂ D₃ : Type u} [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₂']
  [Module R M₂'] [AddCommGroup M₃] [Module R M₃] [AddCommGroup M₃'] [Module R M₃']
  [AddCommGroup D₁] [Module R D₁] [AddCommGroup D₂] [Module R D₂] [AddCommGroup D₃] [Module R D₃]

/-- **The root of the second step follows**: it is the quotient of that of the union by that of
the first, with its square. -/
theorem exists_stepRoot_equiv (e : M' ≃ₗ[R] R) {μ : M ⊗[R] M₂ →ₗ[R] M₃}
    (hμ : Function.Bijective μ) {μ' : M' ⊗[R] M₂' →ₗ[R] M₃'} (hμ' : Function.Bijective μ')
    {c : D₁ ⊗[R] D₂ →ₗ[R] D₃} (hc : Function.Bijective c)
    {s₁ : M ⊗[R] M →ₗ[R] D₁} {s₁' : M' ⊗[R] M' →ₗ[R] D₁} (hs₁' : Function.Bijective s₁')
    {s₂ : M₂ ⊗[R] M₂ →ₗ[R] D₂} {s₂' : M₂' ⊗[R] M₂' →ₗ[R] D₂}
    {s₃ : M₃ ⊗[R] M₃ →ₗ[R] D₃} {s₃' : M₃' ⊗[R] M₃' →ₗ[R] D₃}
    (h : ∀ x₁ y₁ x₂ y₂, s₃ (μ (x₁ ⊗ₜ x₂) ⊗ₜ μ (y₁ ⊗ₜ y₂)) = c (s₁ (x₁ ⊗ₜ y₁) ⊗ₜ s₂ (x₂ ⊗ₜ y₂)))
    (h' : ∀ x₁ y₁ x₂ y₂,
      s₃' (μ' (x₁ ⊗ₜ x₂) ⊗ₜ μ' (y₁ ⊗ₜ y₂)) = c (s₁' (x₁ ⊗ₜ y₁) ⊗ₜ s₂' (x₂ ⊗ₜ y₂)))
    (r₁ : M' ≃ₗ[R] M) (hr₁ : ∀ x y, s₁ (r₁ x ⊗ₜ r₁ y) = s₁' (x ⊗ₜ y))
    (r₃ : M₃' ≃ₗ[R] M₃) (hr₃ : ∀ x y, s₃ (r₃ x ⊗ₜ r₃ y) = s₃' (x ⊗ₜ y)) :
    ∃ r₂ : M₂' ≃ₗ[R] M₂, (∀ x y, s₂ (r₂ x ⊗ₜ r₂ y) = s₂' (x ⊗ₜ y)) ∧
      ∀ x y, μ (r₁ x ⊗ₜ r₂ y) = r₃ (μ' (x ⊗ₜ y)) := by
  let T' : M₂' ≃ₗ[R] M₃' := (TensorProduct.lid R M₂').symm.trans
    ((TensorProduct.congr e.symm (LinearEquiv.refl R M₂')).trans (LinearEquiv.ofBijective μ' hμ'))
  let T : M₂ ≃ₗ[R] M₃ := (TensorProduct.lid R M₂).symm.trans
    ((TensorProduct.congr (e.symm.trans r₁) (LinearEquiv.refl R M₂)).trans
      (LinearEquiv.ofBijective μ hμ))
  let r₂ := T'.trans (r₃.trans T.symm)
  let g := e.symm 1
  have hg : ∀ x, x = e x • g := fun x => by simp [g, ← map_smul]
  have hgy : ∀ y, μ (r₁ g ⊗ₜ r₂ y) = r₃ (μ' (g ⊗ₜ y)) := fun y =>
    T.apply_symm_apply (r₃ (T' y))
  refine ⟨r₂, fun y z => ?_, fun x y => ?_⟩
  · let w : R ≃ₗ[R] D₁ := (TensorProduct.lid R R).symm.trans
      ((TensorProduct.congr e.symm e.symm).trans (LinearEquiv.ofBijective s₁' hs₁'))
    let S : D₂ ≃ₗ[R] D₃ := (TensorProduct.lid R D₂).symm.trans
      ((TensorProduct.congr w (LinearEquiv.refl R D₂)).trans (LinearEquiv.ofBijective c hc))
    apply S.injective
    change c (s₁' (g ⊗ₜ g) ⊗ₜ s₂ (r₂ y ⊗ₜ r₂ z)) = c (s₁' (g ⊗ₜ g) ⊗ₜ s₂' (y ⊗ₜ z))
    rw [← h', ← hr₁, ← h, hgy, hgy, hr₃]
  · rw [hg x, map_smul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_smul, map_smul,
      map_smul, hgy]

variable {S : Type u} [CommRing S] {σ : R →+* S} {N : Type u} [AddCommGroup N] [Module S N]

/-- A spanning semilinear map of free lines is given by a unit at the generator. -/
theorem isUnit_image_generator (a : M ≃ₗ[R] R) (eN : N ≃ₗ[S] S) (φ : M →ₛₗ[σ] N)
    (hφ : Submodule.span S (Set.range φ) = ⊤) :
    IsUnit (eN (φ (a.symm 1))) ∧ ∀ x, φ x = σ (a x) • φ (a.symm 1) := by
  have hx : ∀ x, φ x = σ (a x) • φ (a.symm 1) := fun x => by
    rw [← map_smulₛₗ, ← map_smul, smul_eq_mul, mul_one, a.symm_apply_apply]
  have hle : Submodule.span S (Set.range φ) ≤ Submodule.span S {φ (a.symm 1)} :=
    Submodule.span_le.2 (by
      rintro _ ⟨x, rfl⟩
      exact hx x ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1
    (hle (hφ ▸ Submodule.mem_top (x := eN.symm 1)))
  refine ⟨IsUnit.of_mul_eq_one t ?_, hx⟩
  rw [mul_comm, ← smul_eq_mul, ← map_smul, ht, eN.apply_symm_apply]

/-- A spanning semilinear map of free lines over an injection of rings is injective. -/
theorem injective_of_span_range (hσ : Function.Injective σ) (a : M ≃ₗ[R] R) (eN : N ≃ₗ[S] S)
    (φ : M →ₛₗ[σ] N) (hφ : Submodule.span S (Set.range φ) = ⊤) : Function.Injective φ := by
  obtain ⟨hu, hx⟩ := isUnit_image_generator a eN φ hφ
  intro x y h
  rw [hx x, hx y] at h
  have h' := congrArg eN h
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h'
  exact a.injective (hσ (hu.mul_right_cancel h'))

/-- Spanning semilinear maps of free lines over a bijection of rings differ by an isomorphism. -/
theorem exists_linearEquiv_of_semilinear (hσ : Function.Bijective σ) (e : M ≃ₗ[R] R)
    (e' : M' ≃ₗ[R] R) (eN : N ≃ₗ[S] S) (f : M →ₛₗ[σ] N) (f' : M' →ₛₗ[σ] N)
    (hf : Submodule.span S (Set.range f) = ⊤) (hf' : Submodule.span S (Set.range f') = ⊤) :
    ∃ r : M' ≃ₗ[R] M, ∀ x, f (r x) = f' x := by
  obtain ⟨hu, hf₁⟩ := isUnit_image_generator e eN f hf
  obtain ⟨hu', hf₁'⟩ := isUnit_image_generator e' eN f' hf'
  obtain ⟨a, ha⟩ := hσ.surjective ((hu'.unit * hu.unit⁻¹ : Sˣ) : S)
  have haS : IsUnit (σ a) := ha ▸ Units.isUnit _
  have hau : IsUnit a :=
    (isUnit_map_iff (RingEquiv.ofBijective σ hσ) a).1 haS
  refine ⟨e'.trans ((LinearEquiv.smulOfUnit hau.unit).trans e.symm), fun x => eN.injective ?_⟩
  change eN (f (e.symm (a * e' x))) = _
  rw [hf₁, e.apply_symm_apply, hf₁' x, map_smul, map_smul, map_mul, ha, smul_eq_mul, smul_eq_mul,
    Units.val_mul, mul_right_comm, mul_assoc (hu'.unit : S)]
  simp [mul_comm]

end Lines

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hmul : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet A.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ m : A.RunDet D₁ ⊗[A.algebra] A.RunDet D₂ →ₗ[A.algebra] A.RunDet D₃,
      Function.Bijective m ∧ ∀ x₁ x₂ x₃, A.IsRunComposite h x₁ x₂ x₃ ↔ x₃ = m (x₁ ⊗ₜ x₂))

/-- Elements of free relative determinants with one image along a bijection of algebras agree. -/
theorem eq_of_isRunPushed
    (hpush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D : RootSet P.operation} {E : RootSet Q.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
        Submodule.span Q.algebra (Set.range p) = ⊤ ∧
          ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
    {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    (hf : Function.Bijective f.map.hom) {D : RootSet P.operation} {E : RootSet Q.operation}
    (h : RootSet.IsComap f.operation D E) {M : ModuleCat.{u} P.algebra}
    {N : ModuleCat.{u} Q.algebra} (s : P.SquareMap D M) (hs : Function.Bijective s)
    (t : Q.SquareMap E N) (ht : Function.Bijective t) (e : M ≃ₗ[P.algebra] P.algebra)
    (e' : N ≃ₗ[Q.algebra] Q.algebra) {x x' : P.RunDet D} {y : Q.RunDet E}
    (hx : ChainPoint.IsRunPushed f h x y) (hx' : ChainPoint.IsRunPushed f h x' y) : x = x' := by
  obtain ⟨p, hp, hp'⟩ := hpush f h
  exact injective_of_span_range (σ := f.map.hom.toRingHom) hf.injective
    ((LinearEquiv.ofBijective s hs).symm ≪≫ₗ
      (TensorProduct.congr e e ≪≫ₗ TensorProduct.lid P.algebra P.algebra))
    ((LinearEquiv.ofBijective t ht).symm ≪≫ₗ
      (TensorProduct.congr e' e' ≪≫ₗ TensorProduct.lid Q.algebra Q.algebra))
    p hp (((hp' x y).1 hx).symm.trans ((hp' x' y).1 hx'))

/-- Isomorphisms of the roots on one chain that keep squares and products are maps of chains with
roots over the identity. -/
theorem exists_hom_of_rootEquivs {C : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    {root root' : RootSet C.operation → ModuleCat.{u} C.algebra}
    {hi : ∀ D, Module.Invertible C.algebra (root D)} {hi' : ∀ D, Module.Invertible C.algebra (root' D)}
    {sq : ∀ D, C.SquareMap D (root D)} {sq' : ∀ D, C.SquareMap D (root' D)}
    {hb : ∀ D, Function.Bijective (sq D)} {hb' : ∀ D, Function.Bijective (sq' D)}
    {mul : ∀ {D₁ D₂ D₃ : RootSet C.operation}, RootSet.IsSplit D₁ D₂ D₃ →
      root D₁ ⊗[C.algebra] root D₂ →ₗ[C.algebra] root D₃}
    {mul' : ∀ {D₁ D₂ D₃ : RootSet C.operation}, RootSet.IsSplit D₁ D₂ D₃ →
      root' D₁ ⊗[C.algebra] root' D₂ →ₗ[C.algebra] root' D₃}
    {m₁ m₂ m₃ m₄ m₁' m₂' m₃' m₄'} (r : ∀ D, root' D ≃ₗ[C.algebra] root D)
    (hr : ∀ D x y, sq D (r D x ⊗ₜ r D y) = sq' D (x ⊗ₜ y))
    (hrm : ∀ {D₁ D₂ D₃ : RootSet C.operation} (h : RootSet.IsSplit D₁ D₂ D₃) x y,
      mul h (r D₁ x ⊗ₜ r D₂ y) = r D₃ (mul' h (x ⊗ₜ y))) :
    let Z : RootedChainPoint.{u, u + 1} k H X := ⟨C, root, hi, sq, hb, @mul, m₁, m₂, m₃, m₄⟩
    let Z' : RootedChainPoint.{u, u + 1} k H X :=
      ⟨C, root', hi', sq', hb', @mul', m₁', m₂', m₃', m₄'⟩
    ∃ χ : Z' ⟶ Z, RootedChainPoint.Hom.chain χ = ChainPoint.Hom.id C ∧
      ∀ D (h : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation D D) x,
        RootedChainPoint.Hom.root χ h x = r D x := by
  intro Z Z'
  refine ⟨{
    chain := ChainPoint.Hom.id C
    root := fun {D D'} h =>
      { toFun := fun x => r D' (Z'.rootCast (RootSet.isComap_id_iff.1 h) x)
        map_add' := fun x y => by rw [map_add, map_add]
        map_smul' := fun a x =>
          ((congrArg (r D') ((Z'.rootCast _).map_smul a x)).trans ((r D').map_smul a _) :) }
    span_root := fun {D D'} h => by
      obtain rfl := RootSet.isComap_id_iff.1 h
      exact top_unique fun x _ => Submodule.subset_span ⟨(r D).symm x, (r D).apply_symm_apply x⟩
    root_square := fun {D D'} h => by
      obtain rfl := RootSet.isComap_id_iff.1 h
      intro x y
      exact Eq.mpr (congrArg (ChainPoint.IsRunPushed _ h _) (hr D x y))
        (ChainPoint.isRunPushed_self h _)
    root_mul := fun h₁ h₂ h₃ h h' x y => by
      obtain rfl := RootSet.isComap_id_iff.1 h₁
      obtain rfl := RootSet.isComap_id_iff.1 h₂
      obtain rfl := RootSet.isComap_id_iff.1 h₃
      exact (hrm h x y).symm }, rfl, fun D h x => rfl⟩

include hmul in
/-- **Two systems of roots on a chain of two steps with maps over one map to a chain with one run
are isomorphic over it.** -/
theorem exists_twoStepHom
    (hpush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D : RootSet P.operation} {E : RootSet Q.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
        Submodule.span Q.algebra (Set.range p) = ⊤ ∧
          ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
    {Z Z' W : RootedChainPoint.{u, u + 1} k H X}
    {C : ChainPoint.{u, u + 1} X (hopfGroup k H)} (hZ : Z.chain = C) (hZ' : Z'.chain = C)
    [IsLocalRing C.algebra] (hsqr : ∀ c : C.algebra, IsUnit c → IsSquare c)
    {D₁ D₂ D₃ : RootSet C.operation} (hD : RootSet.IsSplit D₁ D₂ D₃)
    (hall : ∀ D, D = D₁ ∨ D = D₂ ∨ D = D₃)
    (honly : ∀ {a b c : RootSet C.operation}, RootSet.IsSplit a b c → a = D₁ ∧ b = D₂ ∧ c = D₃)
    (g : C ⟶ W.chain) (hg : Function.Bijective (ChainPoint.Hom.map g).hom)
    {E : RootSet W.chain.operation} (hE : RootSet.IsComap (ChainPoint.Hom.operation g) D₃ E)
    (hone : ∀ p, p = E) (n : Z ⟶ W) (n' : Z' ⟶ W)
    (hn : (RootedChainPoint.Hom.chain n : Z.chain ⟶ W.chain) = eqToHom hZ ≫ g)
    (hn' : (RootedChainPoint.Hom.chain n' : Z'.chain ⟶ W.chain) = eqToHom hZ' ≫ g) :
    ∃ χ : Z' ⟶ Z, Hecke.IsMapOver (RootedChainPoint.toBase k H X) (𝟙 C.operation) χ ∧
      χ ≫ n = n' := by
  obtain ⟨C₀, root, hi, sq, hb, mul, m₁, m₂, m₃, m₄⟩ := Z
  dsimp only at hZ
  subst hZ
  obtain ⟨C, root', hi', sq', hb', mul', m₁', m₂', m₃', m₄'⟩ := Z'
  dsimp only at hZ'
  subst hZ'
  simp only [eqToHom_refl, Category.id_comp] at hn hn'
  subst hn
  obtain ⟨nc', nr', nspan', nsq', nmul'⟩ := n'
  dsimp only at hn'
  subst hn'
  obtain ⟨nc, nr, nspan, nsq, nmul⟩ := n
  let A := C.algebra
  have : IsLocalRing W.chain.algebra :=
    (RingEquiv.ofBijective (ChainPoint.Hom.map nc).hom.toRingHom hg).isLocalRing
  have free : ∀ {R : Type u} [CommRing R] [IsLocalRing R] (M : Type u) [AddCommGroup M]
      [Module R M] [Module.Invertible R M], Nonempty (M ≃ₗ[R] R) := fun M _ _ _ =>
    Module.Invertible.free_iff_linearEquiv.1 Module.free_of_flat_of_isLocalRing
  have := W.invertible E
  obtain ⟨eN⟩ := free (R := W.chain.algebra) (W.root E)
  have hE' : RootSet.IsComap nc.operation D₃ E := hE
  obtain ⟨e₃⟩ := free (R := C.algebra) (root D₃)
  obtain ⟨e₃'⟩ := free (R := C.algebra) (root' D₃)
  obtain ⟨r₃, hr₃⟩ := exists_linearEquiv_of_semilinear hg e₃ e₃' eN (nr hE') (nr' hE')
    (nspan hE') (nspan' hE')
  have hq₃ : ∀ x y, sq D₃ (r₃ x ⊗ₜ r₃ y) = sq' D₃ (x ⊗ₜ y) := fun x y => by
    have h₁ := nsq hE' (r₃ x) (r₃ y)
    have h₂ := nsq' hE' x y
    rw [hr₃, hr₃] at h₁
    exact eq_of_isRunPushed (P := C) hpush nc hg hE' (sq D₃) (hb D₃) (W.square E)
      (W.square_bijective E) e₃ eN h₁ h₂
  obtain ⟨e₁⟩ := free (R := C.algebra) (root D₁)
  obtain ⟨e₁'⟩ := free (R := C.algebra) (root' D₁)
  obtain ⟨r₁, hr₁⟩ := exists_rootEquiv e₁ e₁' (hb D₁) (hb' D₁) hsqr
  obtain ⟨c, hc, hc'⟩ := hmul C hD
  obtain ⟨r₂, hr₂, hr₁₂⟩ := exists_stepRoot_equiv e₁' (m₁ hD) (m₁' hD) hc (hb' D₁)
    (fun a b a' b' => (hc' _ _ _).1 (m₂ hD a b a' b'))
    (fun a b a' b' => (hc' _ _ _).1 (m₂' hD a b a' b')) r₁ hr₁ r₃ hq₃
  obtain ⟨r, h₁, h₂, h₃⟩ := Hecke.exists_family_of_three hD
    (F := fun D => {r : root' D ≃ₗ[C.algebra] root D //
      ∀ x y, sq D (r x ⊗ₜ r y) = sq' D (x ⊗ₜ y)}) hall ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ⟨r₃, hq₃⟩
  obtain ⟨χ, hχ, hχr⟩ := exists_hom_of_rootEquivs (hi := hi) (hi' := hi') (hb := hb) (hb' := hb')
    (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (m₄ := m₄) (m₁' := m₁') (m₂' := m₂') (m₃' := m₃')
    (m₄' := m₄') (fun D => (r D).1) (fun D => (r D).2) (fun h x y => by
      obtain ⟨rfl, rfl, rfl⟩ := honly h
      rw [h₁, h₂, h₃]
      exact hr₁₂ x y)
  refine ⟨χ, ?_, RootedChainPoint.Hom.ext' (by
    change ChainPoint.Hom.comp (RootedChainPoint.Hom.chain χ) nc = nc
    rw [hχ]
    exact ChainPoint.Hom.id_comp nc) fun {D F} h h' x => ?_⟩
  · refine Hecke.IsMapOver.congr (f := (ChainPoint.Hom.id C).operation) rfl
      (isMapOver_of_chain (C := C) (D := C) rfl rfl (m := χ) (g := 𝟙 C) ?_ rfl rfl)
    exact ((Category.comp_id _).trans hχ).trans (Category.id_comp (𝟙 C)).symm
  obtain rfl := hone F
  obtain rfl : D = D₃ := h'.eq_comap.trans hE'.eq_comap.symm
  have hid : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation D D := by
    rw [hχ]
    exact RootSet.isComap_id_iff.2 rfl
  refine (RootedChainPoint.Hom.comp_root χ _ h hid hE' x).trans ?_
  rw [hχr, h₃]
  exact hr₃ x

end LanglandsTheory.UnitAssociative

end
