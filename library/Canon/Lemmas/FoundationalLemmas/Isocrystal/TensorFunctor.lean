import Canon.Lemmas.FoundationalLemmas.Isocrystal.GeneralLinear
import Canon.Lemmas.FoundationalLemmas.Isocrystal.GIsocrystalLaws

/-!
# Properties of an exact tensor functor to isocrystals

Every two representations have a tensor product, so the tensor law of a `G`-isocrystal is never
empty; and the three axioms give the further properties of an exact tensor functor
`Rep G → Isoc`: subrepresentations and kernels are stable, direct sums, the symmetry and invariant
pairings are respected, the unit law follows from the other two, and the construction is functorial
in `G`.
-/

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory TensorProduct WittVector
open scoped Isocrystal

namespace FoundationalLemmas.Isocrystal

section Representation

variable {F : Type} [Field F] {G : CommAlgCat.{0} F ⥤ GrpCat.{0}} {V W : Type} [AddCommGroup V]
  [Module F V] [AddCommGroup W] [Module F W]

/-- The action of `g` on both factors of `(R ⊗ V) ⊗ (R ⊗ W)`, moved to `R ⊗ (V ⊗ W)`. -/
def tensorActHom (ρ : AlgebraicGroup.Representation G V) (ρ' : AlgebraicGroup.Representation G W)
    (R : CommAlgCat.{0} F) : G.obj R →* Module.End R (R ⊗[F] (V ⊗[F] W)) where
  toFun g := (AlgebraTensorModule.distribBaseChange F R V W).symm.toLinearMap ∘ₗ
    TensorProduct.map (ρ.act R g).1 (ρ'.act R g).1 ∘ₗ
      (AlgebraTensorModule.distribBaseChange F R V W).toLinearMap
  map_one' := by
    refine LinearMap.ext fun x => ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun x => ?_
    simp [TensorProduct.map_mul]

/-- The tensor product of two representations. -/
def tensorRepresentation (ρ : AlgebraicGroup.Representation G V)
    (ρ' : AlgebraicGroup.Representation G W) : AlgebraicGroup.Representation G (V ⊗[F] W) where
  act R := (tensorActHom ρ ρ' R).toHomUnits
  natural {R S} f g x := by
    change (AlgebraTensorModule.distribBaseChange F S V W).symm
        (TensorProduct.map (ρ.act S ((G.map f).hom g)).1 (ρ'.act S ((G.map f).hom g)).1
          (AlgebraTensorModule.distribBaseChange F S V W (f.hom.toLinearMap.rTensor _ x))) =
      f.hom.toLinearMap.rTensor _ ((AlgebraTensorModule.distribBaseChange F R V W).symm
        (TensorProduct.map (ρ.act R g).1 (ρ'.act R g).1
          (AlgebraTensorModule.distribBaseChange F R V W x)))
    obtain ⟨y, rfl⟩ := (AlgebraTensorModule.distribBaseChange F R V W).symm.surjective x
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul a b =>
      rw [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul]
      have key : ∀ (a : R ⊗[F] V) (b : R ⊗[F] W),
          AlgebraTensorModule.distribBaseChange F S V W
            (f.hom.toLinearMap.rTensor _
              ((AlgebraTensorModule.distribBaseChange F R V W).symm (a ⊗ₜ b))) =
          f.hom.toLinearMap.rTensor V a ⊗ₜ f.hom.toLinearMap.rTensor W b := fun a b => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | add a a' ha ha' => simp only [TensorProduct.add_tmul, map_add, ha, ha']
        | tmul r v =>
          induction b using TensorProduct.induction_on with
          | zero => simp
          | add b b' hb hb' => simp only [TensorProduct.tmul_add, map_add, hb, hb']
          | tmul s w =>
            rw [AlgebraTensorModule.distribBaseChange_symm_tmul, LinearMap.rTensor_tmul,
              ← LinearEquiv.eq_symm_apply, LinearMap.rTensor_tmul,
              LinearMap.rTensor_tmul, AlgebraTensorModule.distribBaseChange_symm_tmul]
            simp
      rw [key, TensorProduct.map_tmul, ρ.natural, ρ'.natural, LinearEquiv.symm_apply_eq, key]

/-- The tensor product of representations acts on each factor: the tensor law of a
`G`-isocrystal applies to it. -/
theorem tensorRepresentation_act (ρ : AlgebraicGroup.Representation G V)
    (ρ' : AlgebraicGroup.Representation G W) (R : CommAlgCat.{0} F) (g : G.obj R) (v : V) (w : W) :
    AlgebraTensorModule.distribBaseChange F R V W
        (((tensorRepresentation ρ ρ').act R g).1 (1 ⊗ₜ (v ⊗ₜ w))) =
      (ρ.act R g).1 (1 ⊗ₜ v) ⊗ₜ (ρ'.act R g).1 (1 ⊗ₜ w) :=
  (AlgebraTensorModule.distribBaseChange F R V W).apply_symm_apply _

/-- The representation of `G` obtained from one of `H` along a map of group functors. -/
def restrictRepresentation {H : CommAlgCat.{0} F ⥤ GrpCat.{0}} (η : G ⟶ H)
    (ρ : AlgebraicGroup.Representation H V) : AlgebraicGroup.Representation G V where
  act R := (ρ.act R).comp (η.app R).hom
  natural {R S} f g x := by
    change (ρ.act S ((η.app S).hom ((G.map f).hom g))).1 _ = _
    rw [show (η.app S).hom ((G.map f).hom g) = (H.map f).hom ((η.app R).hom g) from
      congrArg (fun φ : G.obj R ⟶ H.obj S => φ.hom g) (η.naturality f)]
    exact ρ.natural f _ x

end Representation

section Isocrystal

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}}
  {V W : Type} [AddCommGroup V] [Module (FixedField p k) V] [FiniteDimensional (FixedField p k) V]
  [AddCommGroup W] [Module (FixedField p k) W] [FiniteDimensional (FixedField p k) W]

/-- The tensor law on all of `(L ⊗ V) ⊗ (L ⊗ W)`: the Frobenius of a tensor product is the
tensor product of the two Frobenius maps. -/
theorem frob_tensorRepresentation (N : GIsocrystal p k G)
    (ρ : AlgebraicGroup.Representation G V) (ρ' : AlgebraicGroup.Representation G W)
    (x : K(p, k) ⊗[FixedField p k] V) (y : K(p, k) ⊗[FixedField p k] W) :
    AlgebraTensorModule.distribBaseChange (FixedField p k) K(p, k) V W
        (N.frob (tensorRepresentation ρ ρ')
          ((AlgebraTensorModule.distribBaseChange (FixedField p k) K(p, k) V W).symm (x ⊗ₜ y))) =
      N.frob ρ x ⊗ₜ N.frob ρ' y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
    | tmul b w =>
      have h1 : ∀ {U : Type} [AddCommGroup U] [Module (FixedField p k) U] (c : K(p, k)) (u : U),
          (c ⊗ₜ[FixedField p k] u : K(p, k) ⊗[FixedField p k] U) = c • (1 ⊗ₜ u) := fun c u => by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [AlgebraTensorModule.distribBaseChange_symm_tmul, h1 (a * b), map_smulₛₗ,
        LinearEquiv.map_smul, N.tensor ρ ρ' _ (tensorRepresentation_act ρ ρ'), h1 a v, h1 b w,
        map_smulₛₗ, map_smulₛₗ, TensorProduct.smul_tmul_smul, map_mul]

/-- The unit law is forced by the other two: a natural family of Frobenius maps that respects
tensor products fixes `1 ⊗ 1` on a trivial line. -/
theorem unit_of_natural_tensor
    (frob : ∀ {V : Type} [AddCommGroup V] [Module (FixedField p k) V]
      [FiniteDimensional (FixedField p k) V], AlgebraicGroup.Representation G V →
        (K(p, k) ⊗[FixedField p k] V) ≃ᶠˡ[p, k] (K(p, k) ⊗[FixedField p k] V))
    (natural : ∀ {V W : Type} [AddCommGroup V] [Module (FixedField p k) V]
      [FiniteDimensional (FixedField p k) V] [AddCommGroup W] [Module (FixedField p k) W]
      [FiniteDimensional (FixedField p k) W] (ρ : AlgebraicGroup.Representation G V)
      (ρ' : AlgebraicGroup.Representation G W) (f : V →ₗ[FixedField p k] W),
      (∀ R g x, (ρ'.act R g).1 (f.lTensor R x) = f.lTensor R ((ρ.act R g).1 x)) →
        ∀ x, frob ρ' (f.lTensor _ x) = f.lTensor _ (frob ρ x))
    (tensor : ∀ {V W : Type} [AddCommGroup V] [Module (FixedField p k) V]
      [FiniteDimensional (FixedField p k) V] [AddCommGroup W] [Module (FixedField p k) W]
      [FiniteDimensional (FixedField p k) W] (ρ : AlgebraicGroup.Representation G V)
      (ρ' : AlgebraicGroup.Representation G W)
      (τ : AlgebraicGroup.Representation G (V ⊗[FixedField p k] W)),
      (∀ (R : CommAlgCat.{0} (FixedField p k)) g v w,
        AlgebraTensorModule.distribBaseChange (FixedField p k) R V W
            ((τ.act R g).1 (1 ⊗ₜ (v ⊗ₜ w))) =
          (ρ.act R g).1 (1 ⊗ₜ v) ⊗ₜ (ρ'.act R g).1 (1 ⊗ₜ w)) → ∀ v w,
      AlgebraTensorModule.distribBaseChange (FixedField p k) _ V W (frob τ (1 ⊗ₜ (v ⊗ₜ w))) =
        frob ρ (1 ⊗ₜ v) ⊗ₜ frob ρ' (1 ⊗ₜ w))
    (τ : AlgebraicGroup.Representation G (FixedField p k)) (hτ : ∀ R, τ.act R = 1) :
    frob τ (1 ⊗ₜ 1) = 1 ⊗ₜ 1 := by
  let r := AlgebraTensorModule.rid (FixedField p k) K(p, k) K(p, k)
  let c := r (frob τ (1 ⊗ₜ 1))
  have hc : frob τ (1 ⊗ₜ 1) = c ⊗ₜ 1 := r.injective (by simp [c, r])
  let e : FixedField p k →ₗ[FixedField p k] FixedField p k ⊗[FixedField p k] FixedField p k :=
    (TensorProduct.mk (FixedField p k) (FixedField p k) (FixedField p k)).flip 1
  have ht := tensor τ τ (tensorRepresentation τ τ) (tensorRepresentation_act τ τ) 1 1
  have hn := natural τ (tensorRepresentation τ τ) e (fun R g x => by
    change (tensorActHom τ τ R g) (e.lTensor R x) = e.lTensor R ((τ.act R g).1 x)
    simp [tensorActHom, hτ]) (1 ⊗ₜ 1)
  rw [LinearMap.lTensor_tmul, hc, LinearMap.lTensor_tmul,
    show e 1 = (1 : FixedField p k) ⊗ₜ[FixedField p k] (1 : FixedField p k) from rfl] at hn
  rw [hn, hc, AlgebraTensorModule.distribBaseChange_tmul] at ht
  have h := congrArg (fun z => LinearMap.mul' K(p, k) K(p, k)
    (TensorProduct.map r.toLinearMap r.toLinearMap z)) ht
  simp [r] at h
  have hc0 : c ≠ 0 := fun h0 => by
    rw [h0, TensorProduct.zero_tmul, LinearEquiv.map_eq_zero_iff] at hc
    simpa [r] using congrArg r hc
  rw [hc, show c = 1 from mul_left_cancel₀ hc0 (by rw [mul_one]; exact h.symm)]

/-- Exactness: the image of an equivariant map is stable, and the Frobenius of the source
preserves its kernel. -/
theorem frob_range_ker (N : GIsocrystal p k G) (ρ : AlgebraicGroup.Representation G V)
    (ρ' : AlgebraicGroup.Representation G W) (f : V →ₗ[FixedField p k] W)
    (hf : ∀ R g x, (ρ'.act R g).1 (f.lTensor R x) = f.lTensor R ((ρ.act R g).1 x)) :
    N.frob ρ' '' Set.range (f.lTensor K(p, k)) = Set.range (f.lTensor K(p, k)) ∧
      ∀ x, f.lTensor K(p, k) (N.frob ρ x) = 0 ↔ f.lTensor K(p, k) x = 0 := by
  refine ⟨?_, fun x => ?_⟩
  · rw [← Set.range_comp]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨N.frob ρ x, (N.natural ρ ρ' f hf x).symm⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := (N.frob ρ).surjective x
      exact ⟨x, N.natural ρ ρ' f hf x⟩
  · rw [← N.natural ρ ρ' f hf x]
    exact LinearEquiv.map_eq_zero_iff _

/-- Direct sums: on a representation with equivariant projections to two others, which are
jointly injective, the Frobenius is the pair of theirs. -/
theorem frob_eq_pair {U : Type} [AddCommGroup U] [Module (FixedField p k) U]
    [FiniteDimensional (FixedField p k) U] (N : GIsocrystal p k G)
    (μ : AlgebraicGroup.Representation G U) (ρ : AlgebraicGroup.Representation G V)
    (ρ' : AlgebraicGroup.Representation G W) (a : U →ₗ[FixedField p k] V)
    (b : U →ₗ[FixedField p k] W)
    (ha : ∀ R g x, (ρ.act R g).1 (a.lTensor R x) = a.lTensor R ((μ.act R g).1 x))
    (hb : ∀ R g x, (ρ'.act R g).1 (b.lTensor R x) = b.lTensor R ((μ.act R g).1 x))
    (x : K(p, k) ⊗[FixedField p k] U) :
    (a.lTensor K(p, k) (N.frob μ x), b.lTensor K(p, k) (N.frob μ x)) =
      (N.frob ρ (a.lTensor K(p, k) x), N.frob ρ' (b.lTensor K(p, k) x)) :=
  Prod.ext (N.natural μ ρ a ha x).symm (N.natural μ ρ' b hb x).symm

/-- The Frobenius respects the symmetry `V ⊗ W → W ⊗ V`. -/
theorem frob_tensor_comm (N : GIsocrystal p k G) (ρ : AlgebraicGroup.Representation G V)
    (ρ' : AlgebraicGroup.Representation G W) (x : K(p, k) ⊗[FixedField p k]
        (V ⊗[FixedField p k] W)) :
    N.frob (tensorRepresentation ρ' ρ)
        ((TensorProduct.comm (FixedField p k) V W).toLinearMap.lTensor _ x) =
      (TensorProduct.comm (FixedField p k) V W).toLinearMap.lTensor _
        (N.frob (tensorRepresentation ρ ρ') x) := by
  refine N.natural _ _ _ (fun R g y => ?_) x
  have key : ∀ (a : R ⊗[FixedField p k] V) (b : R ⊗[FixedField p k] W),
      (TensorProduct.comm (FixedField p k) V W).toLinearMap.lTensor R
          ((AlgebraTensorModule.distribBaseChange (FixedField p k) R V W).symm (a ⊗ₜ b)) =
        (AlgebraTensorModule.distribBaseChange (FixedField p k) R W V).symm (b ⊗ₜ a) :=
    fun a b => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a a' ha ha' => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
        ha, ha']
    | tmul r v =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add b b' hb hb' => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
          hb, hb']
      | tmul s w =>
        rw [AlgebraTensorModule.distribBaseChange_symm_tmul,
          AlgebraTensorModule.distribBaseChange_symm_tmul, mul_comm s r]
        rfl
  obtain ⟨z, rfl⟩ :=
    (AlgebraTensorModule.distribBaseChange (FixedField p k) R V W).symm.surjective y
  change tensorActHom ρ' ρ R g _ =
    (TensorProduct.comm (FixedField p k) V W).toLinearMap.lTensor R (tensorActHom ρ ρ' R g _)
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    simp only [tensorActHom, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, key]

/-- Invariant pairings, and so duals: the Frobenius maps of two representations carry an
invariant pairing to its `σ`-twist. -/
theorem frob_pairing (N : GIsocrystal p k G) (ρ : AlgebraicGroup.Representation G V)
    (ρ' : AlgebraicGroup.Representation G W)
    (e : V ⊗[FixedField p k] W →ₗ[FixedField p k] FixedField p k)
    (he : ∀ (R : CommAlgCat.{0} (FixedField p k)) g z, e.lTensor R
        (((tensorRepresentation ρ ρ').act R g).1 z) = e.lTensor R z)
    (x : K(p, k) ⊗[FixedField p k] V) (y : K(p, k) ⊗[FixedField p k] W) :
    e.lTensor K(p, k) ((AlgebraTensorModule.distribBaseChange (FixedField p k) K(p, k) V W).symm
        (N.frob ρ x ⊗ₜ N.frob ρ' y)) =
      FractionRing.frobeniusBaseChange p k (FixedField p k) (e.lTensor K(p, k)
        ((AlgebraTensorModule.distribBaseChange (FixedField p k) K(p, k) V W).symm (x ⊗ₜ y))) := by
  rw [← frob_tensorRepresentation N ρ ρ' x y, LinearEquiv.symm_apply_apply,
    ← N.natural (tensorRepresentation ρ ρ') (trivialRepresentation (FixedField p k) G _) e
      fun R g z => (he R g z).symm]
  exact frob_eq_baseChange_of_trivial N _ (fun _ => rfl) _

/-- `G`-isocrystals push forward along maps of group functors, taking `b σ` to `η(b) σ`. -/
theorem exists_pushforward {H : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}} (η : G ⟶ H) :
    ∃ T : GIsocrystal p k G → GIsocrystal p k H,
      ∀ (b : G.obj (fieldL p k)), T (GIsocrystal.ofElement b) =
        GIsocrystal.ofElement ((η.app (fieldL p k)).hom b) :=
  ⟨fun N =>
    { frob := fun ρ => N.frob (restrictRepresentation η ρ)
      natural := fun ρ ρ' f hf =>
        N.natural _ _ f fun R g x => hf R ((η.app R).hom g) x
      tensor := fun ρ ρ' τ hτ => N.tensor _ _ _ fun R g v w => hτ R ((η.app R).hom g) v w
      unit := fun τ hτ => N.unit _ fun R => MonoidHom.ext fun g => by
        change (τ.act R) ((η.app R).hom g) = 1
        rw [hτ, MonoidHom.one_apply] },
    fun _ => rfl⟩

end Isocrystal

end FoundationalLemmas.Isocrystal
