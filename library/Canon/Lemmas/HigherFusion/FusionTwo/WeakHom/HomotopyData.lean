import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.HomotopyAgree
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.HomotopyCells

/-!
# The squares of a monoidal transformation of strict functors

A monoidal transformation of strict functors with equivalences as components has vertical squares
between equivalences that compare its components at units and at tensor products.  The axioms of a
monoidal transformation say that they are natural, associative and unital.
-/

universe w u

open CategoryTheory Bicategory
open HigherFusion hiding idCell
open LinearTwoCat FurtherProofs.MultifusionClassification
open AdditionalLemmas.EndUnit FurtherNotions.CentralEnd
open FurtherNotions FurtherNotions.PathGray
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.LinearGrayCat

variable {k : Type w} [Field k] {C D : LinearGrayCat.{w, u} k (Fin 1)} {Φ Ψ : C ⟶ D}
  (θ : MonoidalTransformation (strictHom Φ) (strictHom Ψ))
  (hθ : ∀ a, Bicategory.IsEquivalence (θ.app a))

/-- The component of a monoidal transformation at an object, as an equivalence. -/
abbrev compPath (a : C.hom 0 0) : Path (D.hom 0 0) :=
  transObj (F := Functor.fn Φ 0 0) (G := Functor.fn Ψ 0 0) θ.toStrongTrans hθ a

/-- The square of a monoidal transformation at a 1-morphism. -/
abbrev compHom {a b : C.hom 0 0} (f : a ⟶ b) : compPath θ hθ a ⟶ compPath θ hθ b :=
  ((transFun (F := Functor.fn Φ 0 0) (G := Functor.fn Ψ 0 0) θ.toStrongTrans hθ).map a b).obj f

/-- The comparison of the component at a tensor product. -/
def tensorSquare (a b : C.hom 0 0) :
    tensorPath D (compPath θ hθ a) (compPath θ hθ b) ⟶ compPath θ hθ (C.tensor a b) :=
  ofSquare (tensorPath D (compPath θ hθ a) (compPath θ hθ b)) (compPath θ hθ (C.tensor a b))
    (θ.tensorMod a b)

/-- The sides of the comparison at a tensor product are identities. -/
theorem tensorSquare_vertical (a b : C.hom 0 0) : IsVertical (tensorSquare θ hθ a b) :=
  ⟨arr_strictHom_χ Φ a b, arr_strictHom_χ Ψ a b⟩

/-- The sides of the comparison at the unit are identities. -/
theorem unitSquare_vertical : IsVertical (unitSquare θ hθ) :=
  ⟨arr_strictHom_ι Φ, arr_strictHom_ι Ψ⟩

/-- The comparison at tensor products is natural. -/
theorem tensorSquare_natural {a a' b b' : C.hom 0 0} (f : a ⟶ a') (g : b ⟶ b') :
    (rightHom (compPath θ hθ b) (compHom θ hθ f) ≫ leftHom (compPath θ hθ a') (compHom θ hθ g)) ≫
        tensorSquare θ hθ a' b' =
      tensorSquare θ hθ a b ≫ compHom θ hθ ((C.monoidalBicategory 0).tensorHom f g) := by
  refine (congrArg (· ≫ _) (ofSquare_tensorNat (x := compPath θ hθ a) (y := compPath θ hθ a')
    (x' := compPath θ hθ b) (y' := compPath θ hθ b') (θ.naturality f).symm
      (θ.naturality g).symm)).symm.trans ?_
  refine (ofSquare_pasteNat (x := tensorPath D (compPath θ hθ a) (compPath θ hθ b))
    (y := tensorPath D (compPath θ hθ a') (compPath θ hθ b'))
    (z := compPath θ hθ (C.tensor a' b')) _ (θ.tensorMod a' b')).symm.trans
      (Eq.trans ?_ (ofSquare_pasteNat
      (x := tensorPath D (compPath θ hθ a) (compPath θ hθ b)) (y := compPath θ hθ (C.tensor a b))
      (z := compPath θ hθ (C.tensor a' b')) (θ.tensorMod a b)
      (θ.naturality ((C.monoidalBicategory 0).tensorHom f g)).symm))
  exact ofSquare_eq (x := tensorPath D (compPath θ hθ a) (compPath θ hθ b))
    (y := compPath θ hθ (C.tensor a' b')) (θ.toMonoidalTransformationData.χCube f g)
      (exists_strictHom_χNat Φ f g) (exists_strictHom_χNat Ψ f g)

/-- The square at an identity 1-morphism is an identity. -/
theorem compHom_id (a : C.hom 0 0) : compHom θ hθ (𝟙 a) = 𝟙 (compPath θ hθ a) :=
  (transFun (F := Functor.fn Φ 0 0) (G := Functor.fn Ψ 0 0) θ.toStrongTrans hθ).map_id a

/-- The comparison at tensor products is natural in the second factor. -/
theorem tensorSquare_left (a : C.hom 0 0) {x y : C.hom 0 0} (f : x ⟶ y) :
    tensorSquare θ hθ a x ≫ compHom θ hθ (((C.left a).map x y).obj f) =
      leftHom (compPath θ hθ a) (compHom θ hθ f) ≫ tensorSquare θ hθ a y := by
  have h := tensorSquare_natural θ hθ (𝟙 a) f
  rw [compHom_id, rightHom_id, Strict.id_comp] at h
  refine Eq.trans (congrArg (fun p => _ ≫ compHom θ hθ p) ?_) h.symm
  exact (eq_of_arr (arr_id_tensorHom C 0 a f)).symm

/-- The comparison at tensor products is natural in the first factor. -/
theorem tensorSquare_right (b : C.hom 0 0) {x y : C.hom 0 0} (f : x ⟶ y) :
    tensorSquare θ hθ x b ≫ compHom θ hθ (((C.right b).map x y).obj f) =
      rightHom (compPath θ hθ b) (compHom θ hθ f) ≫ tensorSquare θ hθ y b := by
  have h := tensorSquare_natural θ hθ f (𝟙 b)
  rw [compHom_id, leftHom_id, Strict.comp_id] at h
  refine Eq.trans (congrArg (fun p => _ ≫ compHom θ hθ p) ?_) h.symm
  exact (eq_of_arr (arr_tensorHom_id C 0 f b)).symm

/-- The square at a 1-morphism that is an identity, with its ends, is an identity. -/
theorem arr_compHom {a b : C.hom 0 0} {f : a ⟶ b} (h : arr f = idArr a) :
    arr (compHom θ hθ f) = idArr (compPath θ hθ a) := by
  cases h
  exact congrArg arr (compHom_id θ hθ a)

/-- A square of equalities is an identity, with its ends. -/
theorem arr_ofSquare {B : LinearTwoCat.{w, u} k} {x y : Path B} {s : x.src ⟶ y.src}
    {t : x.tgt ⟶ y.tgt} {n : x.mor ≫ t ≅ s ≫ y.mor} (h : ∃ e, n.hom = eqToHom e)
    (hs : arr s = idArr x.src) (ht : arr t = idArr x.tgt) : arr (ofSquare x y n) = idArr x := by
  obtain ⟨x₀, x₁, f, hf⟩ := x
  obtain ⟨y₀, y₁, g, hg⟩ := y
  cases hs
  cases ht
  obtain ⟨e, h⟩ := h
  obtain rfl : f = g := (Strict.comp_id f).symm.trans (e.trans (Strict.id_comp g))
  have h' : n.symm = λ_ f ≪≫ (ρ_ f).symm := Iso.ext <| by
    obtain ⟨e', h'⟩ := exists_inv_eqToHom ⟨e, h⟩
    refine Eq.trans h' ?_
    rw [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
    exact (eqToHom_trans (Strict.id_comp f) (Strict.comp_id f).symm).symm
  exact congrArg (fun j => arr (B := pathTwoCat B) (a := PathGray.Path.mk x₀ x₁ f hf)
    (b := PathGray.Path.mk x₀ x₁ f hg) (Path.Hom.mk (𝟙 x₀) (𝟙 x₁) j)) h'

/-- A composite with an identity is the other factor. -/
theorem arr_comp_of_id {B : Type*} [Bicategory B] [Strict B] {a b c : B} (p : a ⟶ b) {q : b ⟶ c}
    (h : arr q = idArr b) : arr (p ≫ q) = arr p := by
  rw [arr_comp_eq, h, hcomp_id]

/-- The comparison at tensor products is associative. -/
theorem tensorSquare_assoc (x y z : C.hom 0 0) :
    arr (rightHom (compPath θ hθ z) (tensorSquare θ hθ x y) ≫
        tensorSquare θ hθ (C.tensor x y) z) =
      arr (leftHom (compPath θ hθ x) (tensorSquare θ hθ y z) ≫
        tensorSquare θ hθ x (C.tensor y z)) := by
  let X := compPath θ hθ x
  let Y := compPath θ hθ y
  let Z := compPath θ hθ z
  let L := tensorPath D (tensorPath D X Y) Z
  let R := tensorPath D X (tensorPath D Y Z)
  let W := compPath θ hθ (C.tensor (C.tensor x y) z)
  let W' := compPath θ hθ (C.tensor x (C.tensor y z))
  let T := D.monoidalBicategory 0
  have h := ofSquare_eq (x := L) (y := W')
    (MonoidalTransformationData.mbta1_iff_assocCube θ.toMonoidalTransformationData |>.1 θ.mbta1
      x y z) (exists_strictHom_ωSquare Φ x y z) (exists_strictHom_ωSquare Ψ x y z)
  have h₁ := ofSquare_pasteNat (x := L) (y := R) (z := W') (T.assocNat X.mor Y.mor Z.mor)
    (θ.toMonoidalTransformationData.faceRight x y z)
  have h₂ := ofSquare_pasteNat (x := L) (y := W) (z := W')
    (θ.toMonoidalTransformationData.faceLeft x y z) (θ.naturality (C.monoidalBicategory 0
      |>.assocApp x y z)).symm
  have h₃ := ofSquare_pasteNat (x := R) (y := tensorPath D X (compPath θ hθ (C.tensor y z)))
    (z := W') (T.tensorNat (idNat X.mor) (θ.tensorMod y z)) (θ.tensorMod x (C.tensor y z))
  have h₄ := ofSquare_pasteNat (x := L) (y := tensorPath D (compPath θ hθ (C.tensor x y)) Z)
    (z := W) (T.tensorNat (θ.tensorMod x y) (idNat Z.mor)) (θ.tensorMod (C.tensor x y) z)
  have h₅ := ofSquare_idNat_tensorNat X (x := tensorPath D Y Z) (y := compPath θ hθ (C.tensor y z))
    (θ.tensorMod y z)
  have h₆ := ofSquare_tensorNat_idNat Z (x := tensorPath D X Y) (y := compPath θ hθ (C.tensor x y))
    (θ.tensorMod x y)
  have h₇ : arr (ofSquare L R (T.assocNat X.mor Y.mor Z.mor)) = idArr L :=
    arr_ofSquare (exists_equalityCell _ _ _) (arr_eqToHom (D.tensor_assoc _ _ _))
      (arr_eqToHom (D.tensor_assoc _ _ _))
  have h₈ : arr (compHom θ hθ ((C.monoidalBicategory 0).assocApp x y z)) = idArr W :=
    arr_compHom θ hθ (arr_eqToHom (C.tensor_assoc _ _ _))
  exact (congrArg arr (h₄.trans (congrArg (· ≫ _) h₆))).symm.trans
    ((arr_comp_of_id _ h₈).symm.trans ((congrArg arr ((h₂.symm.trans h.symm).trans h₁)).trans
      ((arr_comp_of_eq_id h₇).trans (congrArg arr (h₃.trans (congrArg (· ≫ _) h₅))))))

/-- The comparison at tensor products is left unital. -/
theorem unitSquare_left (x : C.hom 0 0) :
    arr (rightHom (compPath θ hθ x) (unitSquare θ hθ) ≫ tensorSquare θ hθ (C.unit 0) x) =
      idArr (compPath θ hθ x) := by
  let X := compPath θ hθ x
  let I := compPath θ hθ (C.unit 0)
  let L := tensorPath D (unitPath D 0) X
  let W := compPath θ hθ (C.tensor (C.unit 0) x)
  let T := D.monoidalBicategory 0
  let u := (θ.unitMod ≪≫ (λ_ _).symm).symm
  have h := ofSquare_eq (x := L) (y := X)
    (MonoidalTransformationData.mbta2_iff_leftUnitCube θ.toMonoidalTransformationData |>.1 θ.mbta2
      x) (exists_strictHom_γSquare Φ x) (exists_strictHom_γSquare Ψ x)
  simp only [SymBicatGeneral.unitSquareL, TensorAssociator.tensorNat_symm] at h
  have h₁ := ofSquare_pasteNat (x := L) (y := X) (z := X) (T.tensorUnit.lNat X.mor) (idNat X.mor)
  have h₂ := ofSquare_pasteNat (x := L) (y := W) (z := X)
    (pasteNat (T.tensorNat u (idNat X.mor)) (θ.tensorMod (C.unit 0) x))
    (θ.naturality ((C.monoidalBicategory 0).tensorUnit.lApp x)).symm
  have h₄ := ofSquare_pasteNat (x := L) (y := tensorPath D I X) (z := W)
    (T.tensorNat u (idNat X.mor)) (θ.tensorMod (C.unit 0) x)
  have h₆ := ofSquare_tensorNat_idNat X (x := unitPath D 0) (y := I) u
  have h₇ : arr (ofSquare L X (T.tensorUnit.lNat X.mor)) = idArr L :=
    arr_ofSquare (exists_equalityCell _ _ _) (arr_eqToHom (D.unit_tensor _))
      (arr_eqToHom (D.unit_tensor _))
  have h₈ : arr (compHom θ hθ ((C.monoidalBicategory 0).tensorUnit.lApp x)) = idArr W :=
    arr_compHom θ hθ (arr_eqToHom (C.unit_tensor _))
  exact (congrArg arr (h₄.trans (congrArg (· ≫ _) h₆))).symm.trans
    ((arr_comp_of_id _ h₈).symm.trans ((congrArg arr ((h₂.symm.trans h.symm).trans h₁)).trans
      (arr_comp_of_eq_id h₇)))

/-- The comparison at tensor products is right unital. -/
theorem unitSquare_right (x : C.hom 0 0) :
    arr (leftHom (compPath θ hθ x) (unitSquare θ hθ) ≫ tensorSquare θ hθ x (C.unit 0)) =
      idArr (compPath θ hθ x) := by
  let X := compPath θ hθ x
  let I := compPath θ hθ (C.unit 0)
  let L := tensorPath D X (unitPath D 0)
  let W := compPath θ hθ (C.tensor x (C.unit 0))
  let T := D.monoidalBicategory 0
  let u := (θ.unitMod ≪≫ (λ_ _).symm).symm
  have h := ofSquare_eq (x := L) (y := X)
    (MonoidalTransformationData.mbta3_iff_rightUnitCube θ.toMonoidalTransformationData |>.1 θ.mbta3
      x) (exists_strictHom_δSquare Φ x) (exists_strictHom_δSquare Ψ x)
  simp only [SymBicatGeneral.unitSquareR, TensorAssociator.tensorNat_symm] at h
  have h₁ := ofSquare_pasteNat (x := L) (y := X) (z := X) (T.tensorUnit.rNat X.mor) (idNat X.mor)
  have h₂ := ofSquare_pasteNat (x := L) (y := W) (z := X)
    (pasteNat (T.tensorNat (idNat X.mor) u) (θ.tensorMod x (C.unit 0)))
    (θ.naturality ((C.monoidalBicategory 0).tensorUnit.rApp x)).symm
  have h₄ := ofSquare_pasteNat (x := L) (y := tensorPath D X I) (z := W)
    (T.tensorNat (idNat X.mor) u) (θ.tensorMod x (C.unit 0))
  have h₆ := ofSquare_idNat_tensorNat X (x := unitPath D 0) (y := I) u
  have h₇ : arr (ofSquare L X (T.tensorUnit.rNat X.mor)) = idArr L :=
    arr_ofSquare (exists_equalityCell _ _ _) (arr_eqToHom (D.tensor_unit _))
      (arr_eqToHom (D.tensor_unit _))
  have h₈ : arr (compHom θ hθ ((C.monoidalBicategory 0).tensorUnit.rApp x)) = idArr W :=
    arr_compHom θ hθ (arr_eqToHom (C.tensor_unit _))
  exact (congrArg arr (h₄.trans (congrArg (· ≫ _) h₆))).symm.trans
    ((arr_comp_of_id _ h₈).symm.trans ((congrArg arr ((h₂.symm.trans h.symm).trans h₁)).trans
      (arr_comp_of_eq_id h₇)))

end HigherFusion.LinearGrayCat
