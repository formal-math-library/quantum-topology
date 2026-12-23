import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.Grothendieck.Transitive
import Canon.Lemmas.Semisimple.Projective
import Canon.Lemmas.TensorCat.SimpleDual

/-!
# Duality on the Grothendieck ring and the dimension of a dual object

In a rigid monoidal category, sending an object to its dual reverses tensor products. When the
category is abelian and semisimple, duality is additive on short exact sequences: a short exact
sequence splits, and the mates of the structure maps of a direct sum exhibit the dual of the
middle term as the direct sum of the duals of the ends. Hence duality induces a ring
homomorphism from the Grothendieck ring to its opposite ring (`dualHom`), sending `[X]` to the
class of a dual of `X`.

For a fusion category this anti-automorphism permutes the classes of the simple objects, and
the invariance of Frobenius–Perron dimensions under such maps gives
`perronEigenvalue [X] = perronEigenvalue [Y]` for every exact pairing of `X` with `Y`: an
object and its duals have the same Frobenius–Perron dimension.
-/

namespace TensorCat

namespace GrothendieckRing

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module ZPlusRingB Pivotal

universe w v u

section Bicone

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The mates of the structure maps of a binary bicone form a binary bicone on the duals of the
two summands, whose point is the dual of the point. -/
def mateBinaryBicone {X Z : C} (b : BinaryBicone X Z) (X' Z' Y' : C) [ExactPairing X X']
    [ExactPairing Z Z'] [ExactPairing b.pt Y'] : BinaryBicone X' Z' where
  pt := Y'
  fst := rightMate X X' b.pt Y' b.inl
  snd := rightMate Z Z' b.pt Y' b.inr
  inl := rightMate b.pt Y' X X' b.fst
  inr := rightMate b.pt Y' Z Z' b.snd
  inl_fst := by
    rw [← CenterInduction.rightMate_comp, b.inl_fst, CenterInduction.rightMate_id]
  inl_snd := by
    rw [← CenterInduction.rightMate_comp, b.inr_fst, CenterInduction.rightMate_zero]
  inr_fst := by
    rw [← CenterInduction.rightMate_comp, b.inl_snd, CenterInduction.rightMate_zero]
  inr_snd := by
    rw [← CenterInduction.rightMate_comp, b.inr_snd, CenterInduction.rightMate_id]

/-- The duals of the summands of a binary direct sum, with the mates of its structure maps,
form a binary direct sum. -/
theorem nonempty_isBilimit_mateBinaryBicone {X Z : C} (b : BinaryBicone X Z) (hb : b.IsBilimit)
    (X' Z' Y' : C) [ExactPairing X X'] [ExactPairing Z Z'] [ExactPairing b.pt Y'] :
    Nonempty (mateBinaryBicone b X' Z' Y').IsBilimit := by
  refine ⟨isBinaryBilimitOfTotal _ ?_⟩
  change rightMate X X' b.pt Y' b.inl ≫ rightMate b.pt Y' X X' b.fst +
    rightMate Z Z' b.pt Y' b.inr ≫ rightMate b.pt Y' Z Z' b.snd = 𝟙 Y'
  rw [← CenterInduction.rightMate_comp, ← CenterInduction.rightMate_comp,
    ← CenterInduction.rightMate_add, IsBilimit.binary_total hb, CenterInduction.rightMate_id]

end Bicone

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]

omit [MonoidalPreadditive C] in
/-- Two right duals of the same object have the same class. -/
theorem mk_eq_of_exactPairing (X Y₁ Y₂ : C) (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂) :
    (mk Y₁ : GrothendieckRing C) = mk Y₂ :=
  mk_eq_of_iso (rightDualIso p₁ p₂)

/-- Duality is additive on direct sums in the Grothendieck ring: the class of a dual of a
binary direct sum is the sum of the classes of duals of the summands. -/
theorem mk_eq_add_of_exactPairing_binaryBicone {X Z : C} (b : BinaryBicone X Z)
    (hb : b.IsBilimit) (X' Z' Y' : C) [ExactPairing X X'] [ExactPairing Z Z']
    [ExactPairing b.pt Y'] : (mk Y' : GrothendieckRing C) = mk X' + mk Z' := by
  obtain ⟨hb'⟩ := nonempty_isBilimit_mateBinaryBicone b hb X' Z' Y'
  exact mk_shortExact (ShortComplex.shortExact_of_binaryBicone _ hb')

/-- In a semisimple abelian monoidal category, duality is additive on short exact sequences in
the Grothendieck ring. -/
theorem mk_eq_add_of_exactPairing_shortExact [IsSemisimple C] {T : ShortComplex C}
    (hT : T.ShortExact) (X' Y' Z' : C) [ExactPairing T.X₁ X'] [p : ExactPairing T.X₂ Y']
    [ExactPairing T.X₃ Z'] : (mk Y' : GrothendieckRing C) = mk X' + mk Z' := by
  obtain ⟨s⟩ := CategoryTheory.Semisimple.nonempty_splitting_of_shortExact
    IsSemisimple.isSemisimpleObject T hT
  let b : BinaryBicone T.X₁ T.X₃ :=
    { pt := T.X₂
      fst := s.r
      snd := T.g
      inl := T.f
      inr := s.s
      inl_fst := s.f_r
      inl_snd := T.zero
      inr_fst := s.s_r
      inr_snd := s.s_g }
  have hb : b.IsBilimit := isBinaryBilimitOfTotal b s.id
  exact @mk_eq_add_of_exactPairing_binaryBicone C _ _ _ _ _ _ b hb X' Z' Y' _ _ p

variable [RightRigidCategory C] [IsSemisimple C]

/-- Duality as a multiplicative map from isomorphism classes to the opposite of the
Grothendieck ring. -/
noncomputable def dualMonoidHom : Skeleton C →* (GrothendieckRing C)ᵐᵒᵖ where
  toFun g := MulOpposite.op (mk (((fromSkeleton C).obj g)ᘁ))
  map_one' := by
    have e : (fromSkeleton C).obj (1 : Skeleton C) ≅ 𝟙_ C := fromSkeletonToSkeletonIso (𝟙_ C)
    have p : ExactPairing ((fromSkeleton C).obj (1 : Skeleton C)) (𝟙_ C) :=
      exactPairingCongrLeft e
    rw [mk_eq_of_exactPairing _ _ _ inferInstance p, mk_unit, MulOpposite.op_one]
  map_mul' X Y := by
    have e : (fromSkeleton C).obj (X * Y) ≅ (fromSkeleton C).obj X ⊗ (fromSkeleton C).obj Y :=
      fromSkeletonToSkeletonIso _
    have p : ExactPairing ((fromSkeleton C).obj (X * Y))
        (((fromSkeleton C).obj Y)ᘁ ⊗ ((fromSkeleton C).obj X)ᘁ) :=
      exactPairingCongrLeft e
    rw [mk_eq_of_exactPairing _ _ _ inferInstance p, mk_tensor, MulOpposite.op_mul]

omit [MonoidalPreadditive C] [IsSemisimple C] in
/-- The value of the duality map on the class of an object. -/
theorem dualMonoidHom_toSkeleton (X : C) :
    dualMonoidHom (toSkeleton X) = MulOpposite.op (mk (Xᘁ : C)) := by
  have p : ExactPairing ((fromSkeleton C).obj (toSkeleton X)) (Xᘁ) :=
    exactPairingCongrLeft (fromSkeletonToSkeletonIso X)
  exact congrArg MulOpposite.op (mk_eq_of_exactPairing _ _ _ inferInstance p)

/-- Duality as a ring homomorphism from the Grothendieck ring of a semisimple abelian rigid
monoidal category to its opposite ring: it sends the class of `X` to the class of the dual
of `X`. -/
noncomputable def dualHom : GrothendieckRing C →+* (GrothendieckRing C)ᵐᵒᵖ :=
  liftRingHom dualMonoidHom fun T hT => by
    rw [dualMonoidHom_toSkeleton, dualMonoidHom_toSkeleton, dualMonoidHom_toSkeleton,
      ← MulOpposite.op_add]
    exact congrArg MulOpposite.op (mk_eq_add_of_exactPairing_shortExact hT _ _ _)

/-- The duality homomorphism sends the class of `X` to the class of the dual of `X`. -/
theorem dualHom_mk (X : C) : dualHom (mk X) = MulOpposite.op (mk (Xᘁ : C)) := by
  rw [dualHom, liftRingHom_mk, dualMonoidHom_toSkeleton]

end Abelian

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] {ι : Type*} (b : Basis ι ℤ (GrothendieckRing C))
  (hb : Set.range b = simpleClasses C)

include k hb

/-- **An object and its dual have the same Frobenius–Perron dimension.** In a fusion category
whose Grothendieck ring has a basis formed by the classes of the simple objects, if `Y` is a
dual of `X` then the largest non-negative real eigenvalues of left multiplication by `[X]` and
by `[Y]` coincide. -/
theorem perronEigenvalue_mk_eq_of_exactPairing (X Y : C) [p : ExactPairing X Y] :
    perronEigenvalue (mk Y : GrothendieckRing C) = perronEigenvalue (mk X) := by
  have hfin := finite_of_isFusion k b hb
  have hZ := isZPlusBasis_of_isFusion k b hb
  have hT := isTransitiveZPlusRing_of_isFusion k b hb
  have hmp := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hss : IsSemisimple C := inferInstance
  have hsimple : ∀ (Z Z' : C) [ExactPairing Z Z'] [Simple Z], Simple Z' := fun Z Z' =>
    IsMultitensor.simple_of_exactPairing k Z Z'
  have hFP := perronEigenvalue_mk_eq_FPdim k b hb
  obtain ⟨r⟩ := IsMultitensor.rigid (k := k) (C := C)
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  let σ : GrothendieckRing C →+ GrothendieckRing C :=
    (MulOpposite.opAddEquiv (α := GrothendieckRing C)).symm.toAddMonoidHom.comp
      (dualHom (C := C)).toAddMonoidHom
  have hσ : ∀ x, σ x = MulOpposite.unop (dualHom x) := fun x => rfl
  have hσmk : ∀ Z : C, σ (mk Z) = mk (Zᘁ : C) := fun Z => by
    rw [hσ, dualHom_mk, MulOpposite.unop_op]
  have h1 : σ 1 = 1 := by rw [hσ, map_one, MulOpposite.unop_one]
  have hmul : ∀ x y, σ (x * y) = σ y * σ x := fun x y => by
    rw [hσ, hσ, hσ, map_mul, MulOpposite.unop_mul]
  have hbasis : ∀ i, ∃ j, σ (b i) = b j := fun i => by
    obtain ⟨Z, hZs, hZ'⟩ : b i ∈ simpleClasses C := hb ▸ Set.mem_range_self i
    have : (mk (Zᘁ : C) : GrothendieckRing C) ∈ Set.range b :=
      hb ▸ ⟨Zᘁ, hsimple Z Zᘁ, rfl⟩
    obtain ⟨j, hj⟩ := this
    exact ⟨j, by rw [hZ', hσmk, hj]⟩
  have h := FPdim_antiHom b hZ hT σ h1 hmul hbasis (mk X)
  rw [hσmk] at h
  rw [hFP, hFP, mk_eq_of_exactPairing X Y (Xᘁ) p inferInstance, h]

end Fusion

end GrothendieckRing

end TensorCat
