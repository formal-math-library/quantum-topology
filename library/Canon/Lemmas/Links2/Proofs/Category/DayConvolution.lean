import Canon.Lemmas.CategoryTheory.Linear.DayTensor.Monoidal
import Canon.Published2.DayConvolution.Braided

/-!
# Day convolution

For a small linear monoidal category the proofs construct the Day convolution of two linear
presheaves by generators and relations. This is an official Day convolution, and for it the monoidal
structure, the unitors and the braiding of the proofs are the official ones.

## Main results

* `convolution`: the Day convolution of the proofs as an official one.
* `monoidalStruct_eq`, `monoidal_eq`: the monoidal structures agree.
* `leftUnit_eq`, `rightUnitHom_eq`, `braid_eq`, `braidHom_eq`: the unitors and the braidings agree.
-/

universe w

noncomputable section

namespace Published2.Links.Category

open CategoryTheory MonoidalCategory Opposite
open CategoryTheory.Linear (DayConvolution LeftModule yonedaModule)
open CategoryTheory.Linear.DayTensor (conv)
open Published2.DayConvolution (IsBilinear)

variable {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A]
  [MonoidalCategory A]

/-- The products of the proofs are linear in each factor and respect restrictions. -/
theorem isBilinear_tmul (F G : LeftModule k A) :
    IsBilinear (F := F) (G := G) (P := conv F G) fun _ _ a b => Linear.DayTensor.tmul a b :=
  .of (fun _ _ _ => by rw [map_add, LinearMap.add_apply])
    (fun _ _ _ => by rw [map_smul, LinearMap.smul_apply])
    (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _)
    fun x y f g => Linear.DayTensor.tmul_restr x y f g

/-- The convolution of the proofs is an official Day convolution, for any two linear presheaves. -/
abbrev convolution (F G : LeftModule k A) : DayConvolution k F G where
  obj := conv F G
  unit := (isBilinear_tmul F G).natTrans
  existsUnique_desc := (isBilinear_tmul F G).existsUnique_desc fun Q ψ hψ => by
    obtain ⟨α, hα⟩ : ∃ α : conv F G ⟶ Q, ∀ (X Y : A) (a : F.obj.obj (op X)) (b : G.obj.obj (op Y)),
        Linear.comp' α (X ⊗ Y) (Linear.DayTensor.tmul a b) = ψ a b :=
      ⟨Linear.DayTensor.desc (fun X Y => LinearMap.mk₂ k (fun a b => ψ a b)
        (fun a a' b => (hψ.1 b).map_add a a') (fun r a b => (hψ.1 b).map_smul r a)
        (fun a => (hψ.2.1 a).map_add) fun r a => (hψ.2.1 a).map_smul r)
        fun X X' Y Y' x y a b => hψ.2.2 x y a b, fun X Y a b => Linear.DayTensor.desc_tmul _ _ a b⟩
    exact ⟨α, hα, fun φ hφ => Linear.DayTensor.hom_ext fun X Y a b =>
      (hφ X Y a b).trans (hα X Y a b).symm⟩

/-- The products of elements agree. -/
theorem tmul_convolution {F G : LeftModule k A} {X Y : A} (a : F.obj.obj (op X))
    (b : G.obj.obj (op Y)) :
    Published2.DayConvolution.tmul (convolution F G) a b = Linear.DayTensor.tmul a b :=
  (isBilinear_tmul F G).natTrans_tmul a b

/-- The convolutions of morphisms agree. -/
theorem map_eq {F F' G G' : LeftModule k A} (φ : F ⟶ F') (ψ : G ⟶ G') :
    Linear.DayTensor.map φ ψ =
      Published2.DayConvolution.map (convolution F G) (convolution F' G') φ ψ :=
  Published2.DayConvolution.hom_ext (convolution F G) fun X Y a b => by
    refine Eq.trans ?_ (Published2.DayConvolution.ap_map (convolution F G) (convolution F' G') φ ψ
      a b).symm
    rw [tmul_convolution, tmul_convolution]
    exact Linear.DayTensor.map_tmul φ ψ a b

section Braiding

variable [BraidedCategory A] (F G : LeftModule k A)

/-- The braiding of the proofs is the official one. -/
theorem braid_eq : Linear.DayTensor.braid F G =
    Published2.DayConvolution.braiding (convolution F G) (convolution G F) := by
  refine Iso.ext (Published2.DayConvolution.hom_ext (convolution F G) fun X Y a b => ?_)
  refine Eq.trans ?_ (Published2.DayConvolution.lift_tmul _ _ a b).symm
  rw [tmul_convolution, tmul_convolution]
  exact Linear.DayTensor.braidHom_tmul F G a b

/-- The morphism of the braiding of the proofs is that of the official braiding. -/
theorem braidHom_eq : Linear.DayTensor.braidHom F G =
    (Published2.DayConvolution.braiding (convolution F G) (convolution G F)).hom :=
  congrArg Iso.hom (braid_eq F G)

end Braiding

variable [MonoidalPreadditive A] [MonoidalLinear k A]

/-- The left unitor of the proofs is the official one. -/
theorem leftUnit_eq (F : LeftModule k A) : Linear.DayTensor.leftUnit F =
    Published2.DayConvolution.leftUnitor (convolution ((yonedaModule k A).obj (𝟙_ A)) F) := by
  refine Iso.ext (Published2.DayConvolution.hom_ext (convolution _ F) fun X Y u a => ?_)
  refine Eq.trans ?_ (Published2.DayConvolution.lift_tmul _ _ u a).symm
  rw [tmul_convolution]
  exact Linear.DayTensor.leftUnitHom_tmul u a

/-- The right unitor of the proofs is the official one. -/
theorem rightUnit_eq (F : LeftModule k A) : Linear.DayTensor.rightUnit F =
    Published2.DayConvolution.rightUnitor (convolution F ((yonedaModule k A).obj (𝟙_ A))) := by
  refine Iso.ext (Published2.DayConvolution.hom_ext (convolution F _) fun X Y a u => ?_)
  refine Eq.trans ?_ (Published2.DayConvolution.lift_tmul _ _ a u).symm
  rw [tmul_convolution]
  exact Linear.DayTensor.rightUnitHom_tmul a u

/-- The morphism of the right unitor of the proofs is that of the official one. -/
theorem rightUnitHom_eq (F : LeftModule k A) : Linear.DayTensor.rightUnitHom F =
    (Published2.DayConvolution.rightUnitor
      (convolution F ((yonedaModule k A).obj (𝟙_ A)))).hom :=
  congrArg Iso.hom (rightUnit_eq F)

/-- The associator of the proofs is the official one. -/
theorem assoc_eq (F G H : LeftModule k A) : Linear.DayTensor.assoc F G H =
    Published2.DayConvolution.associator (convolution F G) (convolution (conv F G) H)
      (convolution G H) (convolution F (conv G H)) := by
  refine Iso.ext (Published2.DayConvolution.hom_ext_left (convolution F G)
    (convolution (conv F G) H) fun X Y Z a b c => ?_)
  refine Eq.trans ?_ (Published2.DayConvolution.liftLeft_tmul (convolution F G)
    (convolution (conv F G) H) _ a b c).symm
  rw [tmul_convolution, tmul_convolution, tmul_convolution, tmul_convolution]
  exact Linear.DayTensor.assocHom_tmul a b c

/-- The tensor product, the unit, the associator and the unitors of the proofs are those of the
official monoidal structure. -/
theorem monoidalStruct_eq : Linear.DayTensor.monoidalStruct k A =
    (Published2.DayConvolution.monoidalCategory
      (convolution (k := k) (A := A))).toMonoidalCategoryStruct := by
  change MonoidalCategoryStruct.mk conv _ _ _ _ _ _ _ =
    MonoidalCategoryStruct.mk conv _ _ _ _ _ _ _
  congr 1
  · exact funext fun F => funext fun _ => funext fun _ => funext fun ψ => map_eq (𝟙 F) ψ
  · exact funext fun _ => funext fun _ => funext fun φ => funext fun G => map_eq φ (𝟙 G)
  · exact funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun φ =>
      funext fun ψ => map_eq φ ψ
  · exact funext fun F => funext fun G => funext fun H => assoc_eq F G H
  · exact funext leftUnit_eq
  · exact funext rightUnit_eq

/-- For every small linear monoidal category, the monoidal category of linear presheaves of the
proofs is the official one. -/
theorem monoidal_eq : Linear.DayTensor.monoidal k A =
    Published2.DayConvolution.monoidalCategory (convolution (k := k) (A := A)) := by
  have h {M N : MonoidalCategory (LeftModule k A)}
      (h : M.toMonoidalCategoryStruct = N.toMonoidalCategoryStruct) : M = N := by
    cases M
    cases N
    cases h
    rfl
  exact h monoidalStruct_eq

end Published2.Links.Category
