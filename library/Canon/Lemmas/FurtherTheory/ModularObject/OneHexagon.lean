/-
Graded vector spaces with a braiding that satisfies only the first hexagon equation.
-/
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.HexagonWitness.Cells
import Canon.Lemmas.FurtherTheory.ModularObject.Pointed
import Canon.Lemmas.TensorCat.VecG.DegreeScalar
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecG.TwistedHexagon

/-!
# One hexagon equation on graded vector spaces

Let `G` be a finite abelian group and let the lines of degrees `g` and `h` be exchanged by the
scalar `s g h`, while the line of degree `g` is twisted by `t g`.  When `s` is multiplicative in
its second argument, and `t (g * h) = s g h * s h g * t g * t h`, `t 1 = 1` and `t g⁻¹ = t g`, these
cells satisfy every relation of a ribbon object but the second hexagon.  That one holds only when
`s` is multiplicative in its first argument as well.

* `FurtherTheory.ModularObject.exists_oneHexagon`: this object.
* `FurtherTheory.ModularObject.exists_oneHexagon_cubic`: signs on `(ℤ/2)³` for which the second
  hexagon fails.
-/

open CategoryTheory MonoidalCategory groupCohomology
open groupCohomology.mulAbelianCocycles₃

namespace FurtherTheory

namespace ModularObject

open BordismPresentation BordismPresentation.ModularObjectOfCategory
open BordismPresentation.RibbonWeights FinSemisimpleLinCat DeligneSymMonBicat
open TensorCat (VecG UnitFactor IsFusion IsMultifusion IsMultitensor IsLocallyFinite)

namespace OneHexagon

variable (G : Type) [CommGroup G]

/-- The trivial abelian 3-cocycle of a group. -/
def cocycle : mulAbelianCocycles₃ G ℂˣ :=
  ofBicharacter (fun _ _ => 1) (fun _ _ _ => (one_mul 1).symm) fun _ _ _ => (one_mul 1).symm

/-- The vector spaces graded by a group, with the trivial associator. -/
abbrev Graded : Type 1 := VecG ℂ (toCocycle (cocycle G))

variable {G} (s : G → G → ℂˣ) (t : G → ℂˣ)

/-- The exchange of two graded vector spaces by the scalars `s`. -/
noncomputable def exchange (X Y : Graded G) : X ⊗ Y ≅ Y ⊗ X :=
  VecG.braidingIso s X Y

theorem exchange_naturality {X₁ Y₁ X₂ Y₂ : Graded G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g) ≫ (exchange s Y₁ Y₂).hom = (exchange s X₁ X₂).hom ≫ (g ⊗ₘ f) :=
  VecG.braidingIso_naturality _ f g

variable {s} in
/-- Scalars which are multiplicative in the second argument satisfy the first hexagon equation. -/
theorem exchange_hexagon (hs : ∀ f g h, s f (g * h) = s f g * s f h) (X Y Z : Graded G) :
    (α_ X Y Z).hom ≫ (exchange s X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (exchange s X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (exchange s X Z).hom := by
  rw [exchange, exchange, exchange, VecG.braidingIso_hom s X (Y ⊗ Z),
    VecG.braidingIso_hom s X Y, VecG.braidingIso_hom s X Z,
    VecG.associator_hom_eq X Y Z, VecG.associator_hom_eq Y Z X, VecG.associator_hom_eq Y X Z,
    VecG.mono_whiskerRight, VecG.whiskerLeft_mono, VecG.mono_comp_mono, VecG.mono_comp_mono,
    VecG.mono_comp_mono, VecG.mono_comp_mono]
  refine VecG.mono_congr (fun _ => rfl) fun ⟨⟨x, y⟩, z⟩ => ?_
  change (1 : ℂ) * ((s (X.deg x) (Y.deg y * Z.deg z) : ℂ) * 1) =
    (s (X.deg x) (Y.deg y) : ℂ) * (1 * (s (X.deg x) (Z.deg z) : ℂ))
  rw [hs, Units.val_mul]; ring

variable {s} in
/-- The second hexagon equation makes the scalars multiplicative in the first argument. -/
theorem mul_left_of_exchange_hexagon'
    (h : ∀ X Y Z : Graded G, (α_ X Y Z).inv ≫ (exchange s (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (exchange s Y Z).hom ≫ (α_ X Z Y).inv ≫ (exchange s X Z).hom ▷ Y) (f g l : G) :
    s (f * g) l = s f l * s g l := by
  let δ (g : G) : Graded G := VecG.single ℂ _ g
  have h0 := h (δ f) (δ g) (δ l)
  rw [exchange, exchange, exchange, VecG.braidingIso_hom s (δ f ⊗ δ g) (δ l),
    VecG.braidingIso_hom s (δ g) (δ l), VecG.braidingIso_hom s (δ f) (δ l),
    VecG.associator_inv_eq (δ f) (δ g) (δ l), VecG.associator_inv_eq (δ l) (δ f) (δ g),
    VecG.associator_inv_eq (δ f) (δ l) (δ g), VecG.mono_whiskerRight, VecG.whiskerLeft_mono,
    VecG.mono_comp_mono, VecG.mono_comp_mono, VecG.mono_comp_mono, VecG.mono_comp_mono] at h0
  have h1 := (VecG.mono_eq_mono_iff (fun _ => rfl) _ _).1 h0
    (PUnit.unit, (PUnit.unit, PUnit.unit))
  change ((1 : ℂˣ)⁻¹ : ℂˣ).val * ((s (f * g) l).val * ((1 : ℂˣ)⁻¹ : ℂˣ).val) =
    (s g l).val * (((1 : ℂˣ)⁻¹ : ℂˣ).val * (s f l).val) at h1
  refine Units.ext ?_
  rw [Units.val_mul]
  simpa [mul_comm] using h1

/-- The automorphism of the identity by the scalars `t`. -/
noncomputable def twist : 𝟭 (Graded G) ≅ 𝟭 (Graded G) :=
  NatIso.ofComponents
    (fun X => VecG.monoIso (Equiv.refl X.ι) (VecG.Obj.DegPreserving.refl X) fun i => t (X.deg i))
    fun f => (VecG.degreeScalar fun g => (t g : ℂ)).naturality f

theorem twist_app (X : Graded G) :
    (twist t).hom.app X = VecG.mono (Equiv.refl X.ι) (VecG.Obj.DegPreserving.refl X)
      (fun i => (t (X.deg i) : ℂ)) := rfl

variable {s t}

/-- The balance equation. -/
theorem twist_tensor (ht : ∀ g h, t (g * h) = s g h * (s h g * (t g * t h))) (X Y : Graded G) :
    (twist t).hom.app (X ⊗ Y) = (exchange s X Y).hom ≫ (exchange s Y X).hom ≫
      ((twist t).hom.app X ⊗ₘ (twist t).hom.app Y) := by
  rw [twist_app, twist_app, twist_app, exchange, exchange, VecG.braidingIso_hom,
    VecG.braidingIso_hom, VecG.tensorHom_mono, VecG.mono_comp_mono, VecG.mono_comp_mono]
  refine VecG.mono_congr (fun _ => rfl) fun ⟨x, y⟩ => ?_
  change (t (X.deg x * Y.deg y) : ℂ) = (s (X.deg x) (Y.deg y) : ℂ) *
    ((s (Y.deg y) (X.deg x) : ℂ) * ((t (X.deg x) : ℂ) * (t (Y.deg y) : ℂ)))
  simp only [ht, Units.val_mul]

/-- The twist is trivial on the unit object. -/
theorem twist_unit (h : t 1 = 1) : (twist t).hom.app (𝟙_ (Graded G)) = 𝟙 (𝟙_ (Graded G)) := by
  rw [twist_app]
  refine (VecG.mono_refl_eq_id_iff _ _).2 fun _ => ?_
  change (t 1 : ℂ) = 1
  rw [h, Units.val_one]

/-- Out of the unit object the twist passes from one factor of a product to the other. -/
theorem comp_twist_whiskerRight (h : ∀ g, t g⁻¹ = t g) {X Y : Graded G}
    (r : 𝟙_ (Graded G) ⟶ X ⊗ Y) :
    r ≫ (twist t).hom.app X ▷ Y = r ≫ X ◁ (twist t).hom.app Y := by
  rw [twist_app, twist_app, VecG.mono_whiskerRight, VecG.whiskerLeft_mono]
  refine VecG.hom_ext fun i p => ?_
  obtain ⟨x, y⟩ := p
  rw [VecG.mat_comp_mono, VecG.mat_comp_mono]
  change VecG.mat r i (x, y) * (t (X.deg x) : ℂ) = VecG.mat r i (x, y) * (t (Y.deg y) : ℂ)
  by_cases h0 : X.deg x * Y.deg y = 1
  · rw [eq_inv_of_mul_eq_one_right h0, h]
  · rw [VecG.mat_eq_zero r (Ne.symm h0)]; ring

/-- The twist acts on the simple object of a degree by its scalar. -/
theorem twistScalar_twist [Fintype G] (t : G → ℂˣ) (g : G) :
    TensorCat.twistScalar ℂ (twist t) (degreeClass (cocycle G) g).out = t g := by
  have := (VecG.isPremodular_twist (cocycle G)).1
  obtain ⟨e⟩ := VecG.nonempty_out_simpleClassEquiv_iso ℂ (toCocycle (cocycle G)) g
  rw [TensorCat.twistScalar_eq_of_iso ℂ (twist t) e, TensorCat.twistScalar]
  have h : (twist t).hom.app (VecG.single ℂ _ g : Graded G) =
      (t g : ℂ) • 𝟙 (VecG.single ℂ _ g : Graded G) := by
    rw [twist_app]
    refine VecG.hom_ext fun i j => ?_
    cases i; cases j
    rw [VecG.mat_mono_apply, VecG.mat_smul_id_single, if_pos rfl]
  rw [h, TensorCat.endScalar_smul_id ℂ (VecG.id_single_ne_zero g)]

end OneHexagon

open OneHexagon

variable {G : Type} [CommGroup G] [Fintype G]

/-- Lines graded by a finite abelian group `G`, exchanged by the scalars `s` and twisted by the
scalars `t`, satisfy every law of a ribbon object but the second hexagon, when `s` is
multiplicative in its second argument and `t` is balanced for `s`, trivial at `1` and even.  The
second hexagon makes `s` multiplicative in its first argument. -/
theorem exists_oneHexagon (V : DeligneSymMonBicat.{0, 0, 1} ℂ) {s : G → G → ℂˣ} {t : G → ℂˣ}
    (hs : ∀ f g h, s f (g * h) = s f g * s f h)
    (ht : ∀ g h, t (g * h) = s g h * (s h g * (t g * t h))) (h1 : t 1 = 1)
    (hinv : ∀ g, t g⁻¹ = t g) :
    ∃ (D : Bicategory.ModularObjectData V.toSymMonBicat) (scalar : (𝟙 D.obj ⟶ 𝟙 D.obj) → G → ℂ),
      Function.Injective scalar ∧ (scalar D.twist.hom = fun g => (t g : ℂ)) ∧
      Bicategory.Pseudomonoid.PentagonLaw V.monoidal.pentagonator D.mul D.assoc ∧
      Bicategory.Pseudomonoid.TriangleLaw V.monoidal.twoUnitors D.mul D.unit D.assoc D.leftUnit
        D.rightUnit ∧
      Bicategory.BalancedPseudomonoid.HexagonLaw V.symmetric.hexagonators D.mul D.assoc D.braid ∧
      Bicategory.BalancedPseudomonoid.BalanceLaw V.symmetric.syllepsis D.mul D.braid D.twist ∧
      Bicategory.whiskerLeft D.unit D.twist.hom = 𝟙 _ ∧ D.RigidityLaw ∧ D.RibbonLaw ∧
      D.BiadjointLaw ∧ D.PivotalityLaw ∧
      (Bicategory.BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators D.mul D.assoc D.braid →
        ∀ f g h, s (f * g) h = s f h * s g h) := by
  have := (VecG.isPremodular_twist (cocycle G)).1
  let A := ofMultifusion ℂ (Graded G)
  let _ : MonoidalCategory A.carrier := (inferInstance : MonoidalCategory (Graded G))
  let _ : BraidedCategory A.carrier := (inferInstance : BraidedCategory (Graded G))
  let _ : RightRigidCategory A.carrier := (inferInstance : RightRigidCategory (Graded G))
  have : IsFusion ℂ A.carrier := (inferInstance : IsFusion ℂ (Graded G))
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := A.carrier)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := A.carrier)
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian ℂ A.carrier
  have := Fintype.ofFinite (TensorCat.SimpleClass A.carrier)
  have := IsLocallyFinite.hasKernels ℂ A.carrier
  have := UnitFactor.finite (C := A.carrier) (TensorCat.exists_bicone_simple ℂ _)
  have := Fintype.ofFinite (UnitFactor A.carrier)
  let θ : 𝟭 A.carrier ≅ 𝟭 A.carrier := VecG.twist (cocycle G)
  have hθ : TensorCat.IsRibbon θ := VecG.isRibbon_twist (cocycle G)
  have hw : ∀ i : TensorCat.SimpleClass A.carrier, weight ℂ θ (fun _ => 1) i.out ≠ 0 := fun i => by
    rw [weight_eq_mul_ribbonScalarDim, inv_one, one_mul]
    exact TensorCat.ribbonScalarDim_ne_zero ℂ θ i.out
  obtain ⟨K⟩ := nonempty_braidedCells V A
  obtain ⟨Δ, cap, adjm, adje, tA, t₂, t₁, hR, -⟩ :=
    exists_isRibbon_bubble (A := A) K hθ (fun _ => 1) hw
  obtain ⟨c, hc⟩ := ExchangeCell.exists_cell K (exchange s) (exchange_naturality s)
  refine ⟨{ data K (twist t) adjm adje tA t₂ t₁ with braid := c },
    fun a g => cellScalar (A := A) a (degreeClass (cocycle G) g), ?_, ?_,
    (pentagonLaw_of_isRibbon hR :), (triangleLaw_of_isRibbon hR :),
    ExchangeCell.hexagonLaw K (exchange s) (exchange_naturality s) hc (exchange_hexagon hs),
    ExchangeCell.balanceLaw K (exchange s) (exchange_naturality s) hc (twist t) (twist_tensor ht),
    ExchangeCell.twistUnitLaw K (twist t) (twist_unit h1), (rigidityLaw_of_isRibbon hR :),
    ribbonLaw_of_comp_whiskerRight K (twist t) adjm adje tA t₂ t₁
      fun q => comp_twist_whiskerRight hinv q,
    (biadjointLaw_of_isRibbon hR :), (pivotalityLaw_of_isRibbon hR :), fun h => ?_⟩
  · exact fun a b h =>
      cell_ext (A := A) ((degreeClass (cocycle G)).surjective.injective_comp_right h)
  · exact funext fun g => (congrFun (cellScalar_twistCell (k := ℂ) (A := A) (twist t)).1 _).trans
      (twistScalar_twist t g)
  · exact mul_left_of_exchange_hexagon' fun X Y Z =>
      ExchangeCell.hexagon_of_hexagonLaw' K (exchange s) (exchange_naturality s) hc h X Y Z

/-- On lines graded by `(ℤ/2)³` the signs `(-1)^(a₀a₁b₂ + a₁a₂b₀ + a₂a₀b₁)` for the exchange and
`(-1)^(a₀a₁a₂)` for the twist satisfy every law of a ribbon object but the second hexagon. -/
theorem exists_oneHexagon_cubic (V : DeligneSymMonBicat.{0, 0, 1} ℂ) :
    ∃ (D : Bicategory.ModularObjectData V.toSymMonBicat)
      (scalar : (𝟙 D.obj ⟶ 𝟙 D.obj) → Multiplicative (Fin 3 → ZMod 2) → ℂ),
      Function.Injective scalar ∧
      (∀ a, scalar D.twist.hom (.ofAdd a) = (-1) ^ (a 0 * a 1 * a 2).val) ∧
      Bicategory.Pseudomonoid.PentagonLaw V.monoidal.pentagonator D.mul D.assoc ∧
      Bicategory.Pseudomonoid.TriangleLaw V.monoidal.twoUnitors D.mul D.unit D.assoc D.leftUnit
        D.rightUnit ∧
      Bicategory.BalancedPseudomonoid.HexagonLaw V.symmetric.hexagonators D.mul D.assoc D.braid ∧
      Bicategory.BalancedPseudomonoid.BalanceLaw V.symmetric.syllepsis D.mul D.braid D.twist ∧
      Bicategory.whiskerLeft D.unit D.twist.hom = 𝟙 _ ∧ D.RigidityLaw ∧ D.RibbonLaw ∧
      D.BiadjointLaw ∧ D.PivotalityLaw ∧
      ¬ Bicategory.BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators D.mul D.assoc
        D.braid := by
  let q : (Fin 3 → ZMod 2) → ZMod 2 := fun a => a 0 * a 1 * a 2
  let d : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) → ZMod 2 := fun a b =>
    a 0 * a 1 * b 2 + a 1 * a 2 * b 0 + a 2 * a 0 * b 1
  let sgn : ZMod 2 → ℂˣ := VecG.zsign ℂ
  obtain ⟨D, s, hs, hθ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h⟩ :=
    exists_oneHexagon V (s := fun a b : Multiplicative (Fin 3 → ZMod 2) => sgn (d a.toAdd b.toAdd))
    (t := fun a => sgn (q a.toAdd))
    (fun a b c => by
      rw [← VecG.zsign_add]
      exact congrArg sgn (by simp only [d, toAdd_mul, Pi.add_apply]; ring))
    (fun a b => by
      simp only [sgn, ← VecG.zsign_add]
      exact congrArg sgn (by simp only [d, q, toAdd_mul, Pi.add_apply]; ring))
    (by simp [sgn, q, VecG.zsign_zero])
    (fun a => congrArg sgn (by
      simp only [q, toAdd_inv, Pi.neg_apply, ZMod.neg_eq_self_mod_two]))
  have key : ∀ x : ZMod 2, (sgn x : ℂ) = (-1) ^ x.val := fun x => by
    rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) x with rfl | rfl
    · simp [sgn, VecG.zsign_zero]
    · simp [sgn, VecG.zsign_one, show (1 : ZMod 2).val = 1 from rfl]
  refine ⟨D, s, hs, fun a => (congrFun hθ _).trans (key (q a)), h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉,
    fun hR => ?_⟩
  have h' : sgn (d (![1, 0, 0] + ![0, 1, 0]) ![0, 0, 1]) =
      sgn (d ![1, 0, 0] ![0, 0, 1]) * sgn (d ![0, 1, 0] ![0, 0, 1]) :=
    h hR (.ofAdd ![1, 0, 0]) (.ofAdd ![0, 1, 0]) (.ofAdd ![0, 0, 1])
  rw [show d (![1, 0, 0] + ![0, 1, 0]) ![0, 0, 1] = 1 by decide,
    show d ![1, 0, 0] ![0, 0, 1] = 0 by decide, show d ![0, 1, 0] ![0, 0, 1] = 0 by decide] at h'
  have h'' := congrArg Units.val h'
  rw [Units.val_mul, key, key] at h''
  norm_num [show (1 : ZMod 2).val = 1 from rfl] at h''

end ModularObject

end FurtherTheory
