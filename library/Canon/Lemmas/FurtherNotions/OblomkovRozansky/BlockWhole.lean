import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.TwistAdjoints

/-!
# The block of all strands

If the block is that of all strands, then restricting to it, or taking the block of a point, changes
nothing.

## Main results

* `FurtherTheory.nonempty_wholeBlock`: the pullback and the push-forward are the identity.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

section Carrier

variable {a r n : ℕ} (h : a + r ≤ n)
  {X Y : MixedFactorization (reducedSpace r) fun z => -reducedPotential r z}

variable (X) in
/-- The vector space of a pullback is that of the factorization. -/
def blockCarrier : (blockPullbackObj h X).carrier ≃ₗ[ℂ] X.carrier :=
  LinearEquiv.refl ℂ X.carrier

theorem blockCarrier_rep (g : EquivGroup Unit n 2) (v : (blockPullbackObj h X).carrier) :
    blockCarrier h X ((blockPullbackObj h X).rep g v) =
      X.rep (blockHom Unit 2 h g) (blockCarrier h X v) :=
  rfl

theorem blockCarrier_sign (v : (blockPullbackObj h X).carrier) :
    blockCarrier h X ((blockPullbackObj h X).sign v) = X.sign (blockCarrier h X v) :=
  rfl

theorem blockCarrier_total (v : (blockPullbackObj h X).carrier) (T : Finset (Root n 2))
    (z : (blockSpace a r n).Point) :
    blockCarrier h X ((blockPullbackObj h X).total (Forms.single ∅ fun _ => v) T z) =
      inflateForm h (X.total (Forms.single ∅ fun _ => blockCarrier h X v)) T (blockPoint h z) :=
  (congrFun (congrFun (total_blockPullbackObj h X v) T) z).trans
    (comap_apply (W := X.carrier) (blockProjection h) _ T z)

theorem blockCarrier_map (f : X ⟶ Y) (T : Finset (Root n 2)) (z : (blockSpace a r n).Point)
    (v : (blockPullbackObj h X).carrier) :
    blockCarrier h Y (((inflateFactorization h ⋙ (blockProjection h).pullback ⋙
      EquivariantFactorization.ofPotentialEq fun z =>
        congrArg Neg.neg (reducedPotential_blockPoint h z).symm).map f).field T z v) =
      inflateForm h f.field T (blockPoint h z) (blockCarrier h X v) :=
  congrArg (fun k : X.carrier →ₗ[ℂ] Y.carrier => k v)
    (comap_apply (blockProjection h) (inflateForm h f.field) T z)

end Carrier

variable {n ℓ : ℕ} (h : 0 + n ≤ n)

theorem blockIndex_self (i : Fin n) : blockIndex h i = i :=
  Fin.ext (Nat.zero_add _)

theorem blockBorel_self (b : borelSubgroup n) : blockBorel h b = b :=
  Subtype.ext (Units.ext (Matrix.ext fun i j => by
    rw [coe_blockBorel, Matrix.submatrix_apply, blockIndex_self, blockIndex_self]))

theorem blockHom_self (G : Type) [Group G] (g : EquivGroup G n ℓ) : blockHom G ℓ h g = g :=
  Prod.ext rfl (Prod.ext (funext fun _ => blockBorel_self h _) rfl)

theorem blockRoot_self : blockRoot (ℓ := ℓ) h = Function.Embedding.refl _ :=
  Function.Embedding.ext fun _ => Root.ext rfl (blockIndex_self h _) (blockIndex_self h _)

theorem blockPoint_self (z : (blockSpace 0 n n).Point) : blockPoint h z = z.1 :=
  ReducedPoint.ext (Matrix.ext fun i j => by
      show (ReducedPoint.X z.1) (blockIndex h i) (blockIndex h j) = _
      rw [blockIndex_self, blockIndex_self])
    (Units.ext (Matrix.ext fun i j => by
      show (ReducedPoint.g z.1).val (blockIndex h i) (blockIndex h j) = _
      rw [blockIndex_self, blockIndex_self]))
    (Matrix.ext fun i j => by
      show (ReducedPoint.Y z.1) (blockIndex h i) (blockIndex h j) = _
      rw [blockIndex_self, blockIndex_self])

theorem mem_blockLocus_self (z : (reducedSpace n).Point) : z ∈ blockLocus 0 n n := by
  intro i j hij
  have hl : ∀ k : Fin n, blockLabel 0 n k = 0 := fun k => if_pos ⟨k.1.zero_le, by omega⟩
  rw [hl, hl] at hij
  exact absurd hij (lt_irrefl _)

theorem inflateForm_self {Z W : Type*} [AddCommGroup W] (m : Finset (Root n ℓ) → Z → W)
    (T : Finset (Root n ℓ)) : inflateForm h m T = m T := by
  conv_lhs => rw [← Finset.map_refl (s := T), ← blockRoot_self h]
  exact Forms.comap_apply_map id m T

/-- The pullback along the projection is the restriction. -/
def wholeBlock (X : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z) :
    ConstantIso (blockPullbackObj h X)
      (((reducedSpace n).inclusion (blockLocus 0 n n)).pullbackObj X) where
  toEquiv := blockCarrier h X
  isConstant :=
    { map_rep := fun g v => (blockCarrier_rep h g v).trans
        (congrArg (fun g => X.rep g (blockCarrier h X v)) (blockHom_self h Unit g))
      map_sign := fun v => blockCarrier_sign h v
      map_total := fun v T z => by
        refine (blockCarrier_total h v T z).trans ((congrFun (inflateForm_self h _ T) _).trans
          ((congrArg _ (blockPoint_self h z)).trans ?_))
        refine Eq.trans ?_ (congrFun (congrFun (total_pullbackObj
          ((reducedSpace n).inclusion (blockLocus 0 n n)) X (blockCarrier h X v)) T) z).symm
        exact (comap_apply (W := X.carrier) ((reducedSpace n).inclusion (blockLocus 0 n n)) _ T
          z).symm }

theorem natural_wholeBlock {X Y : MixedFactorization (reducedSpace n) fun z =>
    -reducedPotential n z} (f : X ⟶ Y) : (wholeBlock h X).Natural (wholeBlock h Y)
      ((inflateFactorization h ⋙ (blockProjection h).pullback ⋙
        EquivariantFactorization.ofPotentialEq fun z =>
          congrArg Neg.neg (reducedPotential_blockPoint h z).symm).map f)
      (((reducedSpace n).inclusion (blockLocus 0 n n)).pullback.map f) := fun T z v => by
  refine (blockCarrier_map h f T z v).trans ?_
  exact (congrArg (fun k : X.carrier →ₗ[ℂ] Y.carrier => k (blockCarrier h X v))
    ((congrFun (inflateForm_self h f.field T) _).trans
      (congrArg (f.field T) (blockPoint_self h z)))).trans
    (congrArg (fun k : X.carrier →ₗ[ℂ] Y.carrier => k (blockCarrier h X v))
      (comap_apply ((reducedSpace n).inclusion (blockLocus 0 n n)) f.field T z).symm)

theorem nonempty_wholeBlock {L : LargeHomotopyCategory (split := false) (blockSpace 0 n n)
      (fun z => -reducedPotential n z.1) ⥤
        LargeHomotopyCategory (split := false) (reducedSpace n) fun z => -reducedPotential n z}
    (adj : L ⊣ ((reducedSpace n).inclusion (blockLocus 0 n n)).pullbackHomotopy) :
    Nonempty (blockPullback h ⋙ L ≅ 𝟭 _) := by
  let S := reducedSpace n
  let V := blockLocus 0 n n
  let F : S.Point → ℂ := fun z => -reducedPotential n z
  let e := wholeEquivalence S (V := V) mem_blockLocus_self F
  have a : blockPullback h ≅ e.functor :=
    CategoryTheory.Quotient.natIsoLift _ (homotopyNatIso
      (A := inflateFactorization h ⋙ (blockProjection h).pullback ⋙
        EquivariantFactorization.ofPotentialEq _)
      (B := (S.inclusion V).pullback) (wholeBlock h) (natural_wholeBlock h))
  have b := Adjunction.leftAdjointUniq adj e.symm.toAdjunction
  exact ⟨Functor.isoWhiskerRight a _ ≪≫ Functor.isoWhiskerLeft e.functor b ≪≫ e.unitIso.symm⟩

end FurtherTheory
