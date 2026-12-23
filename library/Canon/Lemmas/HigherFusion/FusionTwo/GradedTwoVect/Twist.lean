/-
Monoidal equivalences of graded 2-vector spaces twisted by cohomologous cocycles.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.Lemmas.Bicategory.IdentityHomomorphism
import Canon.Lemmas.Bicategory.IdentityHomomorphismHTA2
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Scaled

/-!
# Twists by a coboundary

If the 4-cocycle `ω'` differs from `ω` by the coboundary of a normalised 3-cochain `ψ`, the
identity of the graded 2-vector spaces is a monoidal homomorphism from `2Vect_G^ω` to
`2Vect_G^ω'`, whose associativity cell multiplies the summands of degrees `a`, `b`, `c` by
`ψ (a, b, c)`.

## Main definitions

* `HigherFusion.GradedTwoVect.twistHomomorphism`: that homomorphism.
-/

universe u v

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v} [Group G] {X Y : GradedTwoVect k G}

/-- Multiplication of the vectors from the summand `x` by `w x`. -/
def scaleIso (f : X ⟶ Y) (w : X.ι → kˣ) : f ≅ f :=
  monoIso (Equiv.refl f.basis) (fun b => w (f.src b)) (refl_src f) (refl_tgt f)

omit [Group G] in
theorem scalesBy_scaleIso (f : X ⟶ Y) (w : X.ι → kˣ) :
    ScalesBy (scaleIso f w).hom fun x => (w x : k) :=
  ⟨_, refl_src f, refl_tgt f, rfl⟩

omit [Group G] in
theorem scaleIso_eq_refl (f : X ⟶ Y) (w : X.ι → kˣ) (hw : ∀ x, w x = 1) :
    scaleIso f w = Iso.refl f := by
  apply Iso.ext
  rw [Iso.refl_hom, id_eq_monoHom, scaleIso, monoIso_hom]
  exact monoHom_congr (fun _ => rfl) fun _ => (congrArg Units.val (hw _)).trans Units.val_one

omit [Group G] in
/-- Multiplication by a weight of the source summands commutes with every 2-morphism. -/
theorem scaleIso_comm {f g : X ⟶ Y} (η : f ⟶ g) (w : X.ι → kˣ) :
    (scaleIso f w).hom ≫ η = η ≫ (scaleIso g w).hom := by
  ext b d
  rw [scaleIso, scaleIso, monoIso_hom, monoIso_hom, monoHom_comp_mat, comp_monoHom_mat]
  change (w (f.src b) : k) * η.mat b d = η.mat b d * (w (g.src d) : k)
  by_cases h : η.mat b d = 0
  · rw [h, mul_zero, zero_mul]
  · rw [(η.ends h).1, mul_comm]

omit [Group G] in
theorem scaleIso_whiskerRight {Z : GradedTwoVect k G} (f : X ⟶ Y) (g : Y ⟶ Z) (w : X.ι → kˣ) :
    (scaleIso f w).hom ▷ g = (scaleIso (f ≫ g) w).hom := by
  simp only [scaleIso, monoIso_hom, monoHom_whiskerRight]
  exact monoHom_congr (fun _ => rfl) fun _ => rfl

omit [Group G] in
theorem whiskerLeft_scaleIso {Z : GradedTwoVect k G} (f : X ⟶ Y) (g : Y ⟶ Z) (w : Y.ι → kˣ)
    (v : X.ι → kˣ) (h : ∀ b, w (f.tgt b) = v (f.src b)) :
    f ◁ (scaleIso g w).hom = (scaleIso (f ≫ g) v).hom := by
  simp only [scaleIso, monoIso_hom, whiskerLeft_monoHom]
  exact monoHom_congr (fun _ => rfl) fun p =>
    congrArg Units.val ((congrArg w p.meet.symm).trans (h p.fst))

omit [Group G] in
/-- Scaling keeps a modification law. -/
theorem whisker_scaleIso_law {X' Y' : GradedTwoVect k G} (p : X ⟶ X') (q : Y ⟶ Y')
    {a t : X ⟶ Y} {a' t' : X' ⟶ Y'} {o : a ≅ t} {o' : a' ≅ t'} {n : p ≫ t' ⟶ t ≫ q}
    {m : p ≫ a' ⟶ a ≫ q} (h₀ : p ◁ o'.hom ≫ n = m ≫ o.hom ▷ q) (w : X'.ι → kˣ) (v : X.ι → kˣ)
    (h : ∀ b, w (p.tgt b) = v (p.src b)) :
    p ◁ (o' ≪≫ scaleIso t' w).hom ≫ n =
      m ≫ (o ≪≫ scaleIso t v).hom ▷ q := by
  simp only [Iso.trans_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    whiskerLeft_scaleIso p t' w v h, scaleIso_whiskerRight, scaleIso_comm]
  rw [reassoc_of% h₀]

variable (ψ : G → G → G → kˣ)

/-- The weight `ψ` of the degrees of a triple of summands. -/
abbrev tripleWeight (A B C : GradedTwoVect k G)
    (x : ((tensorAssociator k G).tensorObj ((tensorAssociator k G).tensorObj A B) C).ι) : kˣ :=
  ψ (A.deg x.1.1) (B.deg x.1.2) (C.deg x.2)

/-- The associativity cell of the twist: that of the identity, scaled by `ψ`. -/
def twistOmega (A B C : GradedTwoVect k G) :
    (tensorAssociator k G).tensorHom (𝟙 ((tensorAssociator k G).tensorObj A B)) (𝟙 C) ≫
        𝟙 _ ≫ (tensorAssociator k G).assocApp A B C ≅
      (tensorAssociator k G).assocApp A B C ≫
        (tensorAssociator k G).tensorHom (𝟙 A) (𝟙 ((tensorAssociator k G).tensorObj B C)) ≫ 𝟙 _ :=
  SymBicatId.omega A B C ≪≫ scaleIso _ (tripleWeight ψ A B C)

theorem isPlain_omega (A B C : GradedTwoVect k G) :
    IsPlain (SymBicatId.omega (S := tensorAssociator k G) A B C).hom := by
  unfold SymBicatId.omega
  infer_instance

theorem scalesBy_twistOmega (A B C : GradedTwoVect k G) :
    ScalesBy (twistOmega ψ A B C).hom fun x => (tripleWeight ψ A B C x : k) :=
  ((@ScalesBy.of_isPlain _ _ _ _ _ _ _ _ (isPlain_omega A B C)).trans
    (scalesBy_scaleIso _ _)).congr fun _ => one_mul _

theorem tripleWeight_map {A B C A' B' C' : GradedTwoVect k G} (f : A ⟶ A') (g : B ⟶ B')
    (h : C ⟶ C') (b : ((tensorAssociator k G).tensorHom
      ((tensorAssociator k G).tensorHom f g) h).basis) :
    tripleWeight ψ A' B' C' (((tensorAssociator k G).tensorHom
        ((tensorAssociator k G).tensorHom f g) h).tgt b) =
      tripleWeight ψ A B C (((tensorAssociator k G).tensorHom
        ((tensorAssociator k G).tensorHom f g) h).src b) := by
  change ψ (A'.deg (f.tgt b.1.1)) (B'.deg (g.tgt b.1.2)) (C'.deg (h.tgt b.2)) =
    ψ (A.deg (f.src b.1.1)) (B.deg (g.src b.1.2)) (C.deg (h.src b.2))
  rw [deg_eq f, deg_eq g, deg_eq h]

theorem twistOmega_naturality :
    TensorComparison.AssocCellNatural (F := Pseudofunctor.id (GradedTwoVect k G))
      (SymBicatId.chiHom (tensorAssociator k G)) (twistOmega ψ) := by
  intro A B C A' B' C' f g h
  exact whisker_scaleIso_law _ _ (SymBicatId.law_omega_naturality f g h)
    (tripleWeight ψ A' B' C') (tripleWeight ψ A B C) (tripleWeight_map ψ f g h)

theorem scalesBy_pentagonator (θ : (Fin 4 → G) → kˣ) (A B C D : GradedTwoVect k G) :
    ScalesBy ((pentagonator θ).app A B C D).hom fun x => (θ (quadDeg A B C D x) : k) :=
  ⟨pentagonEquiv A B C D, pentagonEquiv_src A B C D, pentagonEquiv_tgt A B C D, rfl⟩

theorem scalesBy_tensorHomIso {A B A' B' : GradedTwoVect k G} {f f' : A ⟶ A'} {g g' : B ⟶ B'}
    {e : f ≅ f'} {e' : g ≅ g'} {w : A.ι → k} {w' : B.ι → k} (h : ScalesBy e.hom w)
    (h' : ScalesBy e'.hom w') :
    ScalesBy ((tensorAssociator k G).tensorHomIso e e').hom fun x => w x.1 * w' x.2 :=
  h.tensor₂ h'

omit [Group G] in
theorem scalesBy_whiskerRightIso {Z : GradedTwoVect k G} {f f' : X ⟶ Y} {e : f ≅ f'}
    {w : X.ι → k} (h : ScalesBy e.hom w) (l : Y ⟶ Z) : ScalesBy (whiskerRightIso e l).hom w :=
  h.whiskerRight l

theorem moves_tensorHom {A B A' B' : GradedTwoVect k G} {f : A ⟶ A'} {g : B ⟶ B'}
    {φ : A.ι → A'.ι} {χ : B.ι → B'.ι} (hf : Moves f φ) (hg : Moves g χ) :
    Moves ((tensorAssociator k G).tensorHom f g) fun x => Prod.map φ χ x :=
  hf.tensorHom hg rfl

omit [Group G] in
theorem scalesBy_whiskerLeftIso {Z : GradedTwoVect k G} (l : X ⟶ Y) {φ : X.ι → Y.ι}
    {g g' : Y ⟶ Z} {e : g ≅ g'} {w : Y.ι → k} (h : ScalesBy e.hom w) (hl : Moves l φ) :
    ScalesBy (whiskerLeftIso l e).hom fun x => w (φ x) :=
  h.whiskerLeft l hl

variable {ω ω' : (Fin 4 → G) → kˣ} (hω : IsNormalizedCocycle ω) (hω' : IsNormalizedCocycle ω')

/-- The data of the twist. -/
def twistData : MonoidalHomomorphismData (monoidal ω hω).tensorUnit (monoidal ω' hω').tensorUnit :=
  { SymBicatId.monoidalId (tensorUnit k G) with
    ω := twistOmega ψ
    ω_naturality := twistOmega_naturality ψ }

theorem twistData_hta2 (hψ : ∀ a b, ψ a 1 b = 1) :
    (twistData ψ hω hω').HTA2 (monoidal ω hω) (monoidal ω' hω') := by
  intro A B
  have e : twistOmega ψ A (unitObj k G) B = SymBicatId.omega A (unitObj k G) B := by
    apply Iso.ext
    rw [twistOmega, scaleIso_eq_refl _ (tripleWeight ψ A (unitObj k G) B) fun x => hψ _ _,
      Iso.trans_hom, Iso.refl_hom]
    exact Category.comp_id _
  have h := SymBicatId.monoidalId_hta2 (monoidal ω hω) A B
  unfold TensorComparison.hta2Left at h ⊢
  unfold TensorComparison.ωFig at h ⊢
  have e' : (twistData ψ hω hω').ω A (monoidal ω hω).tensorUnit.unit B =
      (SymBicatId.monoidalId (monoidal ω hω).tensorUnit).ω A (monoidal ω hω).tensorUnit.unit B := e
  rw [e']
  exact h

-- The two pastings of (HTA1) are weighed cell by cell.
set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The axiom (HTA1) of the twist is the coboundary equation. -/
theorem twistData_hta1
    (h : ∀ a b c d, ψ a b c * ψ a (b * c) d * ψ b c d * ω' ![a, b, c, d] =
      ψ (a * b) c d * ψ a b (c * d) * ω ![a, b, c, d]) :
    (twistData ψ hω hω').HTA1 (monoidal ω hω) (monoidal ω' hω') := by
  intro A B C D
  unfold TensorComparison.hta1Left TensorComparison.hta1Right TensorComparison.ωFig
    TensorComparison.χNat TensorComparison.χApp Pseudofunctor.mapComp₃
    TensorAssociator.tensorIso33 TensorAssociator.tensorNat TensorComparison.hta1Source
    TensorComparison.hta1Target TensorComparison.χApp idNat
  dsimp only [twistData, SymBicatId.monoidalId, SymBicatId.chi,
    SymBicatId.chiHom, SymBicatId.lhs, SymBicatId.rhs, monoidal, Pseudofunctor.id,
    Pseudofunctor.comp, Pseudofunctor.prod, PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id,
    PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.map₂Iso,
    PrelaxFunctor.mapFunctor, Functor.mapIso, tensorComparisonNat]
  unfold bicategoricalComp
  apply ScalesBy.eq
  case hg =>
    repeat' first
      | exact Function.injective_id
      | apply injective_src_comp
  case hη =>
    repeat' first
      | with_reducible exact scalesBy_twistOmega ψ _ _ _
      | with_reducible exact scalesBy_pentagonator _ _ _ _ _
      | with_reducible apply ScalesBy.comp
      | with_reducible apply ScalesBy.whiskerRight
      | with_reducible apply ScalesBy.whiskerLeft
      | with_reducible apply ScalesBy.trans
      | with_reducible apply ScalesBy.symm
      | with_reducible apply ScalesBy.inv
      | with_reducible apply scalesBy_tensorHomIso
      | with_reducible apply scalesBy_whiskerLeftIso
      | exact ScalesBy.of_isPlain _
      | exact moves_id _
      | exact moves_assocApp _ _ _ rfl
      | apply Moves.comp
      | apply moves_tensorHom
  case hθ =>
    repeat' first
      | with_reducible exact scalesBy_twistOmega ψ _ _ _
      | with_reducible exact scalesBy_pentagonator _ _ _ _ _
      | with_reducible apply ScalesBy.comp
      | with_reducible apply ScalesBy.whiskerRight
      | with_reducible apply ScalesBy.whiskerLeft
      | with_reducible apply ScalesBy.trans
      | with_reducible apply ScalesBy.symm
      | with_reducible apply ScalesBy.inv
      | with_reducible apply scalesBy_tensorHomIso
      | with_reducible apply scalesBy_whiskerLeftIso
      | exact ScalesBy.of_isPlain _
      | exact moves_id _
      | exact moves_assocApp _ _ _ rfl
      | apply Moves.comp
      | apply moves_tensorHom
  rintro ⟨⟨⟨a, b⟩, c⟩, d⟩
  simp only [inv_one, one_mul, mul_one, inv_inv]
  have hc := congrArg Units.val (h (A.deg a) (B.deg b) (C.deg c) (D.deg d))
  simp only [Units.val_mul, mul_assoc] at hc
  exact hc.trans ((mul_assoc _ _ _).symm.trans (mul_comm _ _))

/-- If `ω'` is `ω` times the coboundary of a normalised cochain `ψ`, the identity with the
associativity cell scaled by `ψ` is a monoidal homomorphism from `2Vect_G^ω` to `2Vect_G^ω'`. -/
def twistHomomorphism (hψ : ∀ a b, ψ a 1 b = 1)
    (h : ∀ a b c d, ψ a b c * ψ a (b * c) d * ψ b c d * ω' ![a, b, c, d] =
      ψ (a * b) c d * ψ a b (c * d) * ω ![a, b, c, d]) :
    MonoidalHomomorphism (monoidal ω hω) (monoidal ω' hω') :=
  MonoidalHomomorphism.ofData (twistData ψ hω hω') (twistData_hta1 ψ hω hω' h)
    (twistData_hta2 ψ hω hω' hψ)

/-- The twist does nothing to objects, functors and natural transformations. -/
theorem twistHomomorphism_toPseudofunctor (hψ : ∀ a b, ψ a 1 b = 1) (h) :
    (twistHomomorphism ψ hω hω' hψ h).toPseudofunctor = Pseudofunctor.id (GradedTwoVect k G) :=
  rfl

end HigherFusion.GradedTwoVect

end
