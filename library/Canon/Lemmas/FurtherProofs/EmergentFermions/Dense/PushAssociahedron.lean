/-
The associahedron axiom passes forward along a dense local equivalence.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.CoverImage
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.PushUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Reflect.PentagonatorOver

/-!
# The associahedron axiom passes forward

Let `J` be a pseudofunctor that is an equivalence on every category of 1-morphisms and whose values
cover all objects, and let tensor products, associators and pentagonators correspond along `J`. If
the source satisfies the associahedron axiom, so does the target
(`FurtherProofs.EmergentFermions.pushed_associahedron`).
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits TensorComparison
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {MB : MonoidalBicategory B}
  {N : Type u₂} [Bicategory.{w₂, v₂} N] [∀ a b : N, Preadditive (a ⟶ b)]
  {k : Type w} [Field k] [∀ a b : N, Linear k (a ⟶ b)] {MN₀ : MonoidalBicategory N}
  (hN : MN₀.IsLinear k)

section Cover

variable {J : B ⥤ᵖ N} (χ : Bicategory.Equivalence ((J.prod J).comp MN₀.tensor) (MB.tensor.comp J))
  {X Y : N} (c : ObjectCover J.obj X) (d : ObjectCover J.obj Y)

/-- The cover of a tensor product by values of `J`. -/
def tensorCover : ObjectCover J.obj (MN₀.tensorObj X Y) :=
  ((c.prod d).map MN₀.tensor).replace (fun p => MB.tensorObj p.1 p.2)
    fun p => (isEquivalence_app χ p).1

include hN in
/-- The covers of a tensor product split. -/
theorem sum_tensorCover_part (hc : ∑ i, c.part i = 𝟙 (𝟙 X)) (hd : ∑ i, d.part i = 𝟙 (𝟙 Y)) :
    ∑ i, (tensorCover χ c d).part i = 𝟙 (𝟙 (MN₀.tensorObj X Y)) := by
  have h := ObjectCover.sum_map_part (c.prod d) (F := MN₀.tensor)
    (ObjectCover.Splits.tensor (F := Pseudofunctor.id N) (F' := Pseudofunctor.id N) hN hc hd)
  exact (Finset.sum_congr rfl fun i _ => ObjectCover.replace_part _ _ _ i).trans h

end Cover

variable (hid : ∀ a b : N, IsIdempotentComplete (a ⟶ b)) [∀ a b : N, HasFiniteBiproducts (a ⟶ b)]
  {J : B ⥤ᵖ N} [∀ a b, (J.mapFunctor a b).IsEquivalence]
  (hJ : ∀ X, ∃ c : ObjectCover J.obj X, ∑ i, c.part i = 𝟙 (𝟙 X))
  (χ : Bicategory.Equivalence ((J.prod J).comp MN₀.tensor) (MB.tensor.comp J))
  {a : Bicategory.Equivalence (tensorLeftAssoc MN₀.tensor) (tensorRightAssoc MN₀.tensor)}
  {ω : ∀ x y z, AssocCell (S := MB.toTensorAssociator) (S' := ⟨MN₀.tensor, a⟩) χ.hom x y z}
  (hω : AssocCellNatural (S := MB.toTensorAssociator) (S' := ⟨MN₀.tensor, a⟩) χ.hom ω)

include hN hid hJ hω

/-- **The associahedron axiom passes forward.** -/
theorem pushed_associahedron {π : Pentagonator ⟨MN₀.tensor, a⟩}
    (hπ : HTA1 (S := MB.toTensorAssociator) (S' := ⟨MN₀.tensor, a⟩) χ.hom ω MB.pentagonator π) :
    π.Associahedron := by
  have := hN.toLocallyLinear
  obtain ⟨ι⟩ := exists_unit_image hN hid hJ χ
  let U : TensorUnit (⟨MN₀.tensor, a⟩ : TensorAssociator N) :=
    ⟨MN₀.tensorUnit.unit, MN₀.tensorUnit.leftUnitor, MN₀.tensorUnit.rightUnitor⟩
  obtain ⟨l, r, γ, δ, hγ, hδ⟩ := exists_unitOver (SA := MB.toTensorAssociator) U J χ _ ι
  let H : MonoidalHomomorphismData (⟨_, l, r⟩ : TensorUnit MB.toTensorAssociator) U :=
    { toPseudofunctor := J
      χ := χ
      ι := ι
      ω := ω
      ω_naturality := hω
      γ := γ
      γ_naturality := hγ
      δ := δ
      δ_naturality := hδ }
  have e : MB.pentagonator = pentagonatorOver H π := eq_pentagonatorOver (H := H) hπ
  intro A B C D E
  obtain ⟨a, ha⟩ := hJ A
  obtain ⟨b, hb⟩ := hJ B
  obtain ⟨c, hc⟩ := hJ C
  obtain ⟨d, hd⟩ := hJ D
  obtain ⟨f, hf⟩ := hJ E
  have s := sum_tensorCover_part hN χ a _ ha (sum_tensorCover_part hN χ b _ hb
    (sum_tensorCover_part hN χ c _ hc (sum_tensorCover_part hN χ d f hd hf)))
  exact ObjectCover.hom_ext_back _ k s fun i => associahedron_whiskerRight (H := H) (a.back i.1)
    (b.back i.2.1) (c.back i.2.2.1) (d.back i.2.2.2.1) (f.back i.2.2.2.2) (e ▸ MB.associahedron)

end FurtherProofs.EmergentFermions

end
