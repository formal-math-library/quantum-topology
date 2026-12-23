import Canon.Lemmas.FoundationalLemmas.SymmetricRing.MonoidRing

/-!
# A monoid for the smash product that commutes only in level `0`

In the spherical monoid ring `S[G]` keep in level `0` only the summand of `1 ∈ G`.  This is again a
monoid for the smash product.  Its product in level `0` commutes, and its product in bidegree
`(1, 1)` commutes with the twist only if `G` is commutative.

## Main results

* `FoundationalLemmas.SymmetricRing.exists_commutes_in_level_zero_only`: commutativity in level `0`
  does not make a monoid for the smash product commutative.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  SSet.SymmetricSpectrum SSet.OpenCube Equiv Equiv.Perm

namespace FoundationalLemmas.SymmetricRing

noncomputable section

variable (G : Type u) [Monoid G]

/-- The elements of `G` allowed in level `n`: only `1` in level `0`. -/
abbrev LevelElement (n : ℕ) : Type u := {g : G // n = 0 → g = 1}

variable {G}

/-- A simplex of the graded monoid ring as one of `S[G]`. -/
def toMonoidLevel {n : ℕ} {α : Type u} (x : Option (LevelElement G n × α)) : Option (G × α) :=
  x.map fun gv => (gv.1.1, gv.2)

/-- Forgetting the condition on level `0` is injective. -/
theorem toMonoidLevel_injective {n : ℕ} {α : Type u} :
    Function.Injective (toMonoidLevel (G := G) (n := n) (α := α)) :=
  Option.map_injective fun _ _ h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :)

/-- Forgetting the condition commutes with based functions on the sphere. -/
theorem toMonoidLevel_tagMap {n : ℕ} {α β : Type u} (f : Option α → Option β)
    (x : Option (LevelElement G n × α)) :
    toMonoidLevel (tagMap f x) = tagMap f (toMonoidLevel x) := by
  cases x with
  | none => rfl
  | some gv =>
    change toMonoidLevel (tag gv.1 (f (some gv.2))) = tag gv.1.1 (f (some gv.2))
    cases f (some gv.2) <;> rfl

/-- Forgetting the condition on a tagged simplex. -/
theorem toMonoidLevel_tag {n : ℕ} {α : Type u} (a : LevelElement G n) (o : Option α) :
    toMonoidLevel (tag a o) = tag a.1 o := by
  cases o <;> rfl

/-- The product of the graded monoid ring. -/
def gradedMulFun {n m p : ℕ} (e : n + m = p) {j : SimplexCategoryᵒᵖ}
    (x : Option (LevelElement G n × OpenCube.{u} n j))
    (y : Option (LevelElement G m × OpenCube.{u} m j)) :
    Option (LevelElement G p × OpenCube.{u} p j) :=
  x.bind fun gv => y.bind fun hw =>
    tag ⟨gv.1.1 * hw.1.1, fun hp => by
      rw [gv.1.2 (by omega), hw.1.2 (by omega), mul_one]⟩
      (OpenCube.mul e (some gv.2) (some hw.2))

/-- The product is the one of `S[G]`. -/
theorem toMonoidLevel_gradedMulFun {n m p : ℕ} (e : n + m = p) {j : SimplexCategoryᵒᵖ}
    (x : Option (LevelElement G n × OpenCube.{u} n j))
    (y : Option (LevelElement G m × OpenCube.{u} m j)) :
    toMonoidLevel (gradedMulFun e x y) =
      monoidMulFun e (toMonoidLevel x) (toMonoidLevel y) := by
  cases x <;> cases y <;> rfl

variable (G)

/-- The multiplication of the graded monoid ring. -/
def gradedMul (n m p : ℕ) (e : n + m = p) :
    monoidLevel (LevelElement G n) n ⊗ monoidLevel (LevelElement G m) m ⟶
      monoidLevel (LevelElement G p) p where
  app _ := TypeCat.ofHom fun xy => gradedMulFun e xy.1 xy.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => toMonoidLevel_injective
    ((toMonoidLevel_gradedMulFun e _ _).trans
      (((congrArg₂ (monoidMulFun e) (toMonoidLevel_tagMap _ x) (toMonoidLevel_tagMap _ y)).trans
        (NatTrans.naturality_apply (monoidMul G n m p e) θ
          ⟨toMonoidLevel x, toMonoidLevel y⟩)).trans
        ((congrArg (tagMap _) (toMonoidLevel_gradedMulFun e x y)).symm.trans
          (toMonoidLevel_tagMap _ _).symm)))

/-- `S[G]` with only the summand of `1` in level `0`. -/
def gradedMonoidRing : SSet.SymmetricRingSpectrum.{u} where
  R n := monoidLevel (LevelElement G n) n
  base n := { app _ := TypeCat.ofHom fun _ => none }
  act n :=
    { toFun γ := { hom := monoidPerm _ n γ, inv := monoidPerm _ n γ⁻¹
                   hom_inv_id := by rw [monoidPerm_mul, inv_mul_cancel, monoidPerm_one]
                   inv_hom_id := by rw [monoidPerm_mul, mul_inv_cancel, monoidPerm_one] }
      map_one' := Iso.ext (monoidPerm_one n)
      map_mul' γ δ := Iso.ext (monoidPerm_mul n γ δ).symm }
  act_base _ _ := rfl
  μ := gradedMul G
  μ_base_left _ _ _ _ := rfl
  μ_base_right n m k e := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, _⟩ =>
    by cases x <;> rfl)
  μ_equivariant n m k e γ τ := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _
    fun ⟨x, y⟩ => toMonoidLevel_injective
      ((toMonoidLevel_gradedMulFun e _ _).trans
        (((congrArg₂ (monoidMulFun e) (toMonoidLevel_tagMap _ x) (toMonoidLevel_tagMap _ y)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            ((monoidRing G).μ_equivariant n m k e γ τ) j)
              ⟨toMonoidLevel x, toMonoidLevel y⟩)).trans
          ((congrArg (tagMap _) (toMonoidLevel_gradedMulFun e x y)).symm.trans
            (toMonoidLevel_tagMap _ _).symm))))
  ι₀ :=
    { app j := TypeCat.ofHom fun _ => tag ⟨1, fun _ => rfl⟩ ((sphereLevelι₀.{u}).app j PUnit.unit)
      naturality j j' θ := ConcreteCategory.hom_ext _ _ fun _ =>
        (congrArg (tag _) (NatTrans.naturality_apply sphereLevelι₀.{u} θ PUnit.unit)).trans
          (tagMap_tag _ rfl _ _).symm }
  ι₁ :=
    { app j := TypeCat.ofHom fun t => tag ⟨1, fun _ => rfl⟩ ((sphereLevelι₁.{u}).app j t)
      naturality j j' θ := ConcreteCategory.hom_ext _ _ fun t =>
        (congrArg (tag _) (NatTrans.naturality_apply sphereLevelι₁.{u} θ t)).trans
          (tagMap_tag _ rfl _ _).symm }
  ι₁_boundary := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun t =>
    congrArg (tag (⟨1, fun _ => rfl⟩ : LevelElement G 1)) (dif_neg fun h => h 0 t.2 :
      normalize (fun _ : Fin 1 => t.1) = none))
  μ_assoc n m p := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _
    fun ⟨⟨x, y⟩, z⟩ => toMonoidLevel_injective
      (((toMonoidLevel_gradedMulFun rfl _ _).trans
          (congrArg (monoidMulFun rfl · (toMonoidLevel z))
              (toMonoidLevel_gradedMulFun rfl x y))).trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app ((monoidRing G).μ_assoc n m p) j)
            ⟨⟨toMonoidLevel x, toMonoidLevel y⟩, toMonoidLevel z⟩).trans
          ((congrArg (monoidMulFun _ (toMonoidLevel x) ·)
              (toMonoidLevel_gradedMulFun rfl y z)).symm.trans
            (toMonoidLevel_gradedMulFun _ _ _).symm))))
  μ_unit_left n := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨_, x⟩ =>
    toMonoidLevel_injective (by
      change toMonoidLevel (gradedMulFun (Nat.zero_add n)
        (tag ⟨1, fun _ => rfl⟩ ((sphereLevelι₀.{u}).app j PUnit.unit)) x) = toMonoidLevel x
      exact (toMonoidLevel_gradedMulFun _ _ _).trans
        ((congrArg (monoidMulFun _ · (toMonoidLevel x)) (toMonoidLevel_tag _ _)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app ((monoidRing G).μ_unit_left n) j)
            ⟨PUnit.unit, toMonoidLevel x⟩))))
  μ_unit_right n := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, _⟩ =>
    toMonoidLevel_injective (by
      change toMonoidLevel (gradedMulFun (rfl : n + 0 = n) x
        (tag ⟨1, fun _ => rfl⟩ ((sphereLevelι₀.{u}).app j PUnit.unit))) = toMonoidLevel x
      exact (toMonoidLevel_gradedMulFun _ _ _).trans
        ((congrArg (monoidMulFun _ (toMonoidLevel x) ·) (toMonoidLevel_tag _ _)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app ((monoidRing G).μ_unit_right n) j)
            ⟨toMonoidLevel x, PUnit.unit⟩))))
  μ_central n := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ =>
    toMonoidLevel_injective (by
      let unit₁ : Option (LevelElement G 1 × OpenCube.{u} 1 j) :=
        tag ⟨1, fun _ => rfl⟩ ((sphereLevelι₁.{u}).app j t)
      change toMonoidLevel (tagMap ((sphereSpectrum.{u}.act (n + 1) (blockShuffle n 1)).hom.app j)
          (gradedMulFun rfl x unit₁)) =
        toMonoidLevel (gradedMulFun (Nat.add_comm 1 n) unit₁ x)
      exact (toMonoidLevel_tagMap _ _).trans
        ((congrArg (tagMap _) ((toMonoidLevel_gradedMulFun rfl x unit₁).trans
            (congrArg (monoidMulFun rfl (toMonoidLevel x) ·) (toMonoidLevel_tag _ _)))).trans
          ((ConcreteCategory.congr_hom (NatTrans.congr_app ((monoidRing G).μ_central n) j)
              ⟨toMonoidLevel x, t⟩).trans
            ((toMonoidLevel_gradedMulFun _ unit₁ x).trans
              (congrArg (monoidMulFun _ · (toMonoidLevel x)) (toMonoidLevel_tag _ _))).symm))))

variable {G}

/-- The products of level `0` commute. -/
theorem gradedMonoidRing_mul_comm_zero (j : SimplexCategoryᵒᵖ)
    (x y : ((toSmashMonoid (gradedMonoidRing G)).X.X 0).obj j) :
    ((toSmashMonoid (gradedMonoidRing G)).mul.b 0 0 0 rfl).app j ⟨x, y⟩ =
      ((toSmashMonoid (gradedMonoidRing G)).mul.b 0 0 0 rfl).app j ⟨y, x⟩ := by
  change gradedMulFun rfl (x : Option (LevelElement G 0 × OpenCube.{u} 0 j))
      (y : Option (LevelElement G 0 × OpenCube.{u} 0 j)) = gradedMulFun rfl y x
  change Option (LevelElement G 0 × OpenCube.{u} 0 j) at x y
  have : Subsingleton (LevelElement G 0 × OpenCube.{u} 0 j) :=
    ⟨fun a b => Prod.ext (Subtype.ext ((a.1.2 rfl).trans (b.1.2 rfl).symm))
      (Subtype.ext (funext fun i => i.elim0))⟩
  cases x <;> cases y <;> first
    | rfl
    | exact congrArg₂ (fun a b => gradedMulFun rfl (some a) (some b))
        (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- Elements of `G` that do not commute keep bidegree `(1, 1)` from commuting with the twist. -/
theorem gradedMonoidRing_not_mul_comm {g h : G} (hgh : g * h ≠ h * g) :
    ¬ ∀ p q, lift (snd _ _) (fst _ _) ≫
        (toSmashMonoid (gradedMonoidRing G)).mul.b q p (p + q) (Nat.add_comm q p) =
      (toSmashMonoid (gradedMonoidRing G)).mul.b p q (p + q) rfl ≫
        ((toSmashMonoid (gradedMonoidRing G)).X.act (p + q) (blockShuffle p q)).hom := by
  intro hc
  let t : (Δ[1] : SSet.{u}).obj (op ⦋1⦌) := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let v : OpenCube.{u} 1 (op ⦋1⦌) := ⟨fun _ => t, fun _ => SSet.stdSimplex.notMem_boundary 1⟩
  let tagged (a : G) : Option (LevelElement G 1 × OpenCube.{u} 1 (op ⦋1⦌)) :=
    some (⟨a, fun h => absurd h one_ne_zero⟩, v)
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (hc 1 1) (op ⦋1⦌))
    ⟨tagged g, tagged h⟩
  have e' := congrArg (fun z : Option (LevelElement G 2 × OpenCube.{u} 2 (op ⦋1⦌)) =>
    (toMonoidLevel z).map Prod.fst) e
  let pair := OpenCube.mul (n := 1) (m := 1) (p := 2) rfl (Option.some v) (Option.some v)
  have key : ∀ i : Fin (1 + 1), (OpenCube.append rfl v v).1 i = t := fun i =>
    Fin.addCases (motive := fun i => Fin.append v.1 v.1 i = t)
      (fun a => Fin.append_left _ _ a) (fun b => Fin.append_right _ _ b) i
  have hl : ((sphereSpectrum.{u}.act 2 (blockShuffle 1 1)).hom.app (op ⦋1⦌)) pair = pair := by
    have hv : (fun i => (OpenCube.append rfl v v).1 ((blockShuffle 1 1).symm i)) =
        (OpenCube.append rfl v v).1 := funext fun i => (key _).trans (key i).symm
    exact (congrArg OpenCube.normalize hv).trans (dif_pos (OpenCube.append rfl v v).2)
  have e₁ : toMonoidLevel (tagMap ((sphereSpectrum.{u}.act 2 (blockShuffle 1 1)).hom.app (op ⦋1⦌))
      (gradedMulFun rfl (tagged g) (tagged h))) = tag (g * h) pair :=
    (toMonoidLevel_tagMap _ _).trans
      ((congrArg (tagMap _) (toMonoidLevel_gradedMulFun rfl _ _)).trans
        ((tagMap_tag _ rfl (g * h) pair).trans (congrArg (tag (g * h)) hl)))
  have hr : (toMonoidLevel (tagMap ((sphereSpectrum.{u}.act 2 (blockShuffle 1 1)).hom.app (op ⦋1⦌))
      (gradedMulFun rfl (tagged g) (tagged h)))).map Prod.fst = some (g * h) :=
    (congrArg (Option.map Prod.fst) e₁).trans rfl
  exact hgh (Option.some.inj (hr.symm.trans e'.symm))

/-- Commutativity in level `0` does not make a monoid for the smash product commutative. -/
theorem exists_commutes_in_level_zero_only :
    ∃ M : SmashMonoid.{0},
      (∀ (j : SimplexCategoryᵒᵖ) (x y : (M.X.X 0).obj j),
        (M.mul.b 0 0 0 rfl).app j ⟨x, y⟩ = (M.mul.b 0 0 0 rfl).app j ⟨y, x⟩) ∧
      ∀ C : CommSmashMonoid.{0}, C.toSmashMonoid ≠ M := by
  refine ⟨toSmashMonoid (gradedMonoidRing (Equiv.Perm (Fin 3))), gradedMonoidRing_mul_comm_zero,
    fun C hC => ?_⟩
  have hc := C.mul_comm
  rw [hC] at hc
  exact gradedMonoidRing_not_mul_comm (g := Equiv.swap 0 1) (h := Equiv.swap 1 2) (by decide) hc

end

end FoundationalLemmas.SymmetricRing
