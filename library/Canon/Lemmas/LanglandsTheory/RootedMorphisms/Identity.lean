import Canon.LanglandsStatement.SatakeFunctor.RootedChainPoint

/-!
# Automorphisms of roots over the identity of a chain

Where the identity of a chain pulls a relative determinant back to itself alone, a morphism from a
chain with roots to itself over the identity of the chain is a sign for every run, that is a square
root of one, multiplicative in split runs; composing morphisms multiplies the signs.

## Main results

* `LanglandsTheory.RootedMorphisms.signEquiv`: morphisms over the identity are the systems of signs.
* `LanglandsTheory.RootedMorphisms.signEquiv_comp`: composing multiplies the signs.
* `LanglandsTheory.RootedMorphisms.isIso_of_chain_eq_id`: they are all isomorphisms.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands TensorProduct

namespace LanglandsTheory.RootedMorphisms

open LanglandsStatement LanglandsStatement.RelativeDet

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] (A : RootedChainPoint.{u, w} k H X)

/-- A square root of one for every run, multiplicative in split runs. -/
def IsSigns (ε : RootSet A.chain.operation → A.chain.algebra) : Prop :=
  (∀ D, ε D * ε D = 1) ∧ ∀ {D₁ D₂ D₃}, RootSet.IsSplit D₁ D₂ D₃ → ε D₃ = ε D₁ * ε D₂

variable {A} in
/-- Multiplying the root of every run by its sign. -/
def signHom {ε : RootSet A.chain.operation → A.chain.algebra} (hε : IsSigns A ε) : A ⟶ A where
  chain := ChainPoint.Hom.id A.chain
  root {D D'} h :=
    { toFun := fun x => ε D' • A.rootCast (RootSet.isComap_id_iff.1 h) x
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun r x => by
        rw [map_smul, smul_comm]
        rfl }
  span_root {D D'} h := by
    obtain rfl := RootSet.isComap_id_iff.1 h
    refine top_unique fun x _ => Submodule.subset_span ⟨ε D • x, ?_⟩
    change ε D • ε D • x = x
    rw [smul_smul, hε.1, one_smul]
  root_square {D D'} h := by
    obtain rfl := RootSet.isComap_id_iff.1 h
    intro x y
    have e : (ε D • x) ⊗ₜ[A.chain.algebra] (ε D • y) = x ⊗ₜ y := by
      rw [smul_tmul_smul, hε.1, one_smul]
    exact Eq.mpr (congrArg (ChainPoint.IsRunPushed _ h _) (congrArg (A.square D) e))
      (ChainPoint.isRunPushed_self h _)
  root_mul {D₁ D₂ D₃ E₁ E₂ E₃} h₁ h₂ h₃ h h' x y := by
    obtain rfl := RootSet.isComap_id_iff.1 h₁
    obtain rfl := RootSet.isComap_id_iff.1 h₂
    obtain rfl := RootSet.isComap_id_iff.1 h₃
    change ε D₃ • A.mul h (x ⊗ₜ y) = A.mul h ((ε D₁ • x) ⊗ₜ (ε D₂ • y))
    rw [smul_tmul_smul, map_smul, hε.2 h]

variable {A}

/-- The relative determinant of a run with a root is invertible. -/
theorem invertible_runDet (D : RootSet A.chain.operation) :
    Module.Invertible A.chain.algebra (A.chain.RunDet D) :=
  have := A.invertible D
  .congr (LinearEquiv.ofBijective (A.square D) (A.square_bijective D))

/-- The identity of the chain pulls every relative determinant back to itself alone. -/
abbrev IsRigid (P : ChainPoint.{u, w} X (hopfGroup k H)) : Prop :=
  ∀ (D : RootSet P.operation) (h : RootSet.IsComap (ChainPoint.Hom.id P).operation D D)
    (ω ω' : P.RunDet D), ChainPoint.IsRunPushed (ChainPoint.Hom.id P) h ω ω' → ω = ω'

/-- A square root of one is what a map of lines multiplies by when it respects the squares over
the identity of the chain. -/
theorem existsUnique_scalar (hA : IsRigid A.chain) {D : RootSet A.chain.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.id A.chain).operation D D)
    (φ : A.root D →ₛₗ[(ChainPoint.Hom.id A.chain).map.hom.toRingHom] A.root D)
    (hsq : ChainPoint.IsRootSquare (ChainPoint.Hom.id A.chain) h (A.isRoot D) (A.isRoot D) φ) :
    ∃! c : A.chain.algebra, (∀ x, φ x = c • x) ∧ c * c = 1 := by
  have := A.invertible D
  have := invertible_runDet (A := A) D
  let ψ : Module.End A.chain.algebra (A.root D) :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := φ.map_smulₛₗ }
  obtain ⟨c, hc⟩ := (Module.Invertible.toModuleEnd_bijective A.chain.algebra (A.root D)).2 ψ
  have hφ : ∀ x, φ x = c • x := fun x => (LinearMap.congr_fun hc x).symm
  refine ⟨c, ⟨hφ, ?_⟩, fun c' hc' => (Module.Invertible.toModuleEnd_bijective A.chain.algebra
    (A.root D)).1 ((LinearMap.ext fun x => (hc'.1 x).symm : _ = ψ).trans hc.symm)⟩
  refine FaithfulSMul.eq_of_smul_eq_smul (α := A.chain.RunDet D) fun ω => ?_
  obtain ⟨t, rfl⟩ := (A.square_bijective D).2 ω
  rw [one_smul]
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | add a b ha hb => rw [map_add, smul_add, ha, hb]
  | tmul x y =>
    have e : φ x ⊗ₜ[A.chain.algebra] φ y = (c * c) • (x ⊗ₜ y) := by
      rw [hφ, hφ, smul_tmul_smul]
    exact ((map_smul (A.square D) (c * c) (x ⊗ₜ y)).symm.trans (congrArg (A.square D) e.symm)).trans
      (hA D h _ _ (hsq x y)).symm

/-- A morphism over the identity of the chain multiplies every root by a sign. -/
theorem exists_signs (hA : IsRigid A.chain) {f : A ⟶ A} (hf : f.chain = ChainPoint.Hom.id A.chain) :
    ∃ ε : {ε : RootSet A.chain.operation → A.chain.algebra // IsSigns A ε}, signHom ε.2 = f := by
  obtain ⟨c, r, hspan, hsq, hmul⟩ := f
  obtain rfl : c = ChainPoint.Hom.id A.chain := hf
  choose ε hε using fun D => (existsUnique_scalar hA (RootSet.isComap_id_iff.2 rfl)
    (r (D := D) (D' := D) (RootSet.isComap_id_iff.2 rfl)) (hsq (RootSet.isComap_id_iff.2 rfl))).exists
  have hsigns : IsSigns A ε := by
    refine ⟨fun D => (hε D).2, fun {D₁ D₂ D₃} h => ?_⟩
    have := A.invertible D₃
    refine FaithfulSMul.eq_of_smul_eq_smul (α := A.root D₃) fun z => ?_
    obtain ⟨t, rfl⟩ := (A.mul_bijective h).2 z
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, smul_zero, smul_zero]
    | add a b ha hb => rw [map_add, smul_add, smul_add, ha, hb]
    | tmul x y =>
      have key := hmul (RootSet.isComap_id_iff.2 rfl) (RootSet.isComap_id_iff.2 rfl)
        (RootSet.isComap_id_iff.2 rfl) h h x y
      rw [(hε D₁).1, (hε D₂).1, (hε D₃).1, smul_tmul_smul, map_smul] at key
      exact key
  refine ⟨⟨ε, hsigns⟩, RootedChainPoint.Hom.ext' rfl fun {D D'} h h' x => ?_⟩
  obtain rfl := RootSet.isComap_id_iff.1 h
  exact ((hε D).1 x).symm

/-- The signs determine the morphism and are determined by it. -/
theorem signHom_injective {ε ε' : RootSet A.chain.operation → A.chain.algebra}
    (hε : IsSigns A ε) (hε' : IsSigns A ε') (h : signHom hε = signHom hε') : ε = ε' := by
  funext D
  have := A.invertible D
  refine FaithfulSMul.eq_of_smul_eq_smul (α := A.root D) fun x => ?_
  have key : ∀ {f g : A ⟶ A}, f = g → ∀ {D : RootSet A.chain.operation}
      (hf : RootSet.IsComap f.chain.operation D D) (hg : RootSet.IsComap g.chain.operation D D)
      (x : A.root D), f.root hf x = g.root hg x := fun e => by subst e; intros; rfl
  exact key h (RootSet.isComap_id_iff.2 rfl) (RootSet.isComap_id_iff.2 rfl) x

/-- Composing two morphisms over the identity multiplies their signs. -/
theorem signHom_comp {ε ε' : RootSet A.chain.operation → A.chain.algebra} (hε : IsSigns A ε)
    (hε' : IsSigns A ε') (h : IsSigns A (ε * ε')) : signHom hε ≫ signHom hε' = signHom h := by
  refine RootedChainPoint.Hom.ext' (ChainPoint.Hom.id_comp _) fun {D D'} e e' x => ?_
  obtain rfl := RootSet.isComap_id_iff.1 e'
  refine (RootedChainPoint.Hom.comp_root (signHom hε) (signHom hε') e
    (RootSet.isComap_id_iff.2 rfl) (RootSet.isComap_id_iff.2 rfl) x).trans ?_
  change ε' D • ε D • x = (ε D * ε' D) • x
  rw [smul_smul, mul_comm]

/-- The trivial signs give the identity. -/
theorem signHom_one (h : IsSigns A 1) : signHom h = 𝟙 A :=
  RootedChainPoint.Hom.ext' rfl fun _ _ _ => one_smul _ _

/-- Systems of signs and morphisms over the identity of the chain are one thing. -/
def signEquiv (hA : IsRigid A.chain) :
    {ε : RootSet A.chain.operation → A.chain.algebra // IsSigns A ε} ≃
      {f : A ⟶ A // f.chain = ChainPoint.Hom.id A.chain} :=
  Equiv.ofBijective (fun ε => ⟨signHom ε.2, rfl⟩)
    ⟨fun ε ε' h => Subtype.ext (signHom_injective ε.2 ε'.2 (congrArg Subtype.val h)),
      fun f => (exists_signs hA f.2).imp fun _ h => Subtype.ext h⟩

/-- Products of signs are signs. -/
theorem IsSigns.mul {ε ε' : RootSet A.chain.operation → A.chain.algebra} (hε : IsSigns A ε)
    (hε' : IsSigns A ε') : IsSigns A (ε * ε') :=
  ⟨fun D => by
    simp only [Pi.mul_apply]
    rw [mul_mul_mul_comm, hε.1, hε'.1, one_mul],
  fun {D₁ D₂ D₃} h => by
    simp only [Pi.mul_apply]
    rw [hε.2 h, hε'.2 h, mul_mul_mul_comm]⟩

/-- Composing morphisms over the identity is multiplying signs. -/
theorem signEquiv_comp (hA : IsRigid A.chain)
    (ε ε' : {ε : RootSet A.chain.operation → A.chain.algebra // IsSigns A ε}) :
    (signEquiv hA ε).1 ≫ (signEquiv hA ε').1 = (signEquiv hA ⟨ε.1 * ε'.1, ε.2.mul ε'.2⟩).1 :=
  signHom_comp ε.2 ε'.2 (ε.2.mul ε'.2)

/-- Every morphism over the identity of the chain undoes itself, so it is an isomorphism. -/
theorem isIso_of_chain_eq_id (hA : IsRigid A.chain) {f : A ⟶ A} (hf : f.chain = ChainPoint.Hom.id A.chain) : IsIso f := by
  obtain ⟨⟨ε, hε⟩, rfl⟩ := exists_signs hA hf
  have h1 : ε * ε = 1 := funext hε.1
  have hh : IsSigns A 1 := h1 ▸ hε.mul hε
  have e : signHom hε ≫ signHom hε = 𝟙 A := by
    rw [signHom_comp hε hε (hε.mul hε), ← signHom_one hh]
    congr 1
  exact ⟨signHom hε, e, e⟩

end LanglandsTheory.RootedMorphisms
