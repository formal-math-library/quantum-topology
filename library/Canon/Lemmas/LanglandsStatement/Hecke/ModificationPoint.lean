import Canon.Lemmas.LanglandsStatement.Hecke.DiscModel

/-!
# A modification on the discs

Let `P` be a torsor on `X_R` and `x` an `R`-point of `X^I`.  A torsor `N` on `X_A`, for an algebra
`A` under `R`, with an identification with `P` off the graphs is mapped to, on the punctured disc,
by the restriction of `P`.  So its restriction to the disc is an affine modification of that of
`P`, compatibly with changes of parameters.

## Main definitions

* `ClassicalLanglands.IsAffineModel`: an affine modification describes a modification.

## Main results

* `ClassicalLanglands.exists_isAffineModel`
* `ClassicalLanglands.IsAffineModel.exists_change`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra
open LanglandsStatement (offMap offMap_hom_fst complementMap)

namespace ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : Type u} [CommRing A] [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}

/-- The punctured disc maps to the product as it does through the disc. -/
theorem puncturedToComplement_comp_offToBase (f : R →ₐ[k] A) :
    puncturedToComplement (paramTuple x f) ≫ offToBase x f =
      puncturedι (paramTuple x f) ≫ discToBase x f := by
  rw [offToBase, puncturedToComplement_ι_assoc, discToBase]

variable {f : R →ₐ[k] A}
  {N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}

variable (x P f) in
/-- The restriction of the torsor to the punctured disc maps to that off the graphs. -/
def puncturedLift : MapOver (puncturedToComplement (paramTuple x f))
    (P.pullback (puncturedι (paramTuple x f) ≫ discToBase x f)) (P.pullback (offToBase x f)) :=
  (MapOver.ofPullback P (offToBase x f)).lift (MapOver.ofPullback P _)
    (puncturedToComplement (paramTuple x f)) (puncturedToComplement_comp_offToBase f)

variable (x P f) in
/-- The point over the punctured disc of the torsor off the graphs. -/
def complementPoint : (Spec (.of (puncturedTorsor x P f).A)).asOver (Spec (.of k)) ⟶
    (P.pullback (offToBase x f)).tot :=
  (puncturedRestriction x P f).iso.inv ≫ (puncturedLift x P f).hom

theorem complementPoint_fst :
    complementPoint x P f ≫ P.pullbackFst (offToBase x f) = (puncturedRestriction x P f).point := by
  rw [complementPoint, Category.assoc, puncturedLift]
  exact congrArg (_ ≫ ·) (MapOver.lift_hom_fst (MapOver.ofPullback P _)
    (MapOver.ofPullback P _) _ (puncturedToComplement_comp_offToBase f))

theorem complementPoint_proj :
    complementPoint x P f ≫ (P.pullback (offToBase x f)).proj =
      algHomEquivSpec (IsScalarTower.toAlgHom k (puncturedRing (paramTuple x f))
          (puncturedTorsor x P f).A) ≫ puncturedToComplement (paramTuple x f) := by
  rw [complementPoint, Category.assoc, (puncturedLift x P f).isPullback.w,
    reassoc_of% (puncturedRestriction x P f).isModel.inv_proj]

/-- An affine modification on the disc describes the torsor `N` with its identification `off`. -/
def IsAffineModel (off : MapOver (graphsComplementι (paramTuple x f))
      (P.pullback (offToBase x f)) N)
    (r : AffineRestriction N (discι (paramTuple x f)))
    (φ : AffineTorsor.Hom (IsScalarTower.toAlgHom k (discRing (paramTuple x f))
      (puncturedRing (paramTuple x f))) r.torsor (puncturedTorsor x P f)) : Prop :=
  algHomEquivSpec φ.toAlgHom ≫ r.point = complementPoint x P f ≫ off.hom

/-- A restriction to the disc is an affine modification of that of the torsor. -/
theorem exists_isAffineModel (off : MapOver (graphsComplementι (paramTuple x f))
      (P.pullback (offToBase x f)) N) (r : AffineRestriction N (discι (paramTuple x f))) :
    ∃ φ, IsAffineModel off r φ := by
  obtain ⟨φ, hφ⟩ := r.exists_hom_of_mapOver (puncturedRestriction x P f)
    ((puncturedLift x P f).compOver off (puncturedToComplement_ι _)) rfl
  exact ⟨φ, hφ.trans (Category.assoc _ _ _).symm⟩

variable {g : A →ₐ[k] B} {f' : R →ₐ[k] B}
  {N' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of B)).asOver (Spec (.of k)))}
  {off : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N}
  {off' : MapOver (graphsComplementι (paramTuple x f')) (P.pullback (offToBase x f')) N'}

/-- The changes of parameters commute with the points over the complements. -/
theorem puncturedChange_comp_complementPoint (hg : g.comp f = f') :
    algHomEquivSpec (puncturedChange x P hg).toAlgHom ≫ complementPoint x P f =
      complementPoint x P f' ≫ (offMap x P hg).hom := by
  set Φ := algHomEquivSpec (puncturedChange x P hg).toAlgHom with hΦ
  refine (P.isPullback_pullbackFst (offToBase x f)).hom_ext ?_ ?_
  · refine (Category.assoc Φ (complementPoint x P f) (P.pullbackFst (offToBase x f))).trans
      (Eq.trans ?_ (Category.assoc (complementPoint x P f') (offMap x P hg).hom
        (P.pullbackFst (offToBase x f))).symm)
    exact (congrArg (Φ ≫ ·) complementPoint_fst).trans ((puncturedChange_point x P hg).trans
      ((congrArg (complementPoint x P f' ≫ ·) (offMap_hom_fst hg)).trans complementPoint_fst).symm)
  · have hΦproj : Φ ≫ algHomEquivSpec (IsScalarTower.toAlgHom k
          (puncturedRing (paramTuple x f)) (puncturedTorsor x P f).A) =
        algHomEquivSpec (IsScalarTower.toAlgHom k (puncturedRing (paramTuple x f'))
          (puncturedTorsor x P f').A) ≫
            algHomEquivSpec (puncturedHom (paramTuple_comp hg)) := by
      rw [hΦ, ← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
      exact congrArg algHomEquivSpec (AlgHom.ext fun s =>
        (puncturedChange x P hg).map_algebraMap s)
    let π := algHomEquivSpec (IsScalarTower.toAlgHom k (puncturedRing (paramTuple x f))
      (puncturedTorsor x P f).A)
    let π' := algHomEquivSpec (IsScalarTower.toAlgHom k (puncturedRing (paramTuple x f'))
      (puncturedTorsor x P f').A)
    let ψ := algHomEquivSpec (puncturedHom (paramTuple_comp (x := x) hg))
    let γ := complementMap x hg
    refine (Category.assoc Φ (complementPoint x P f) (P.pullback (offToBase x f)).proj).trans
      (Eq.trans ?_ (Category.assoc (complementPoint x P f') (offMap x P hg).hom
        (P.pullback (offToBase x f)).proj).symm)
    refine (congrArg (Φ ≫ ·) complementPoint_proj).trans ?_
    refine (Category.assoc Φ π (puncturedToComplement (paramTuple x f))).symm.trans
      ((congrArg (· ≫ puncturedToComplement (paramTuple x f)) hΦproj).trans ?_)
    refine (Category.assoc π' ψ (puncturedToComplement (paramTuple x f))).trans
      ((congrArg (π' ≫ ·) (puncturedHom_comp_puncturedToComplement _)).trans ?_)
    refine Eq.trans ?_ (congrArg (complementPoint x P f' ≫ ·) (offMap x P hg).isPullback.w).symm
    refine (Category.assoc π' (puncturedToComplement (paramTuple x f')) γ).symm.trans
      ((congrArg (· ≫ γ) complementPoint_proj.symm).trans ?_)
    exact Category.assoc (complementPoint x P f') (P.pullback (offToBase x f')).proj γ

/-- **Changes of parameters act on affine modifications.** -/
theorem IsAffineModel.exists_change (hg : g.comp f = f')
    (m : MapOver (X ◁ algHomEquivSpec g) N' N)
    (hm : off'.hom ≫ m.hom = (offMap x P hg).hom ≫ off.hom)
    {r : AffineRestriction N (discι (paramTuple x f))} {φ} (h : IsAffineModel off r φ)
    {r' : AffineRestriction N' (discι (paramTuple x f'))} {φ'} (h' : IsAffineModel off' r' φ') :
    ∃ G : AffineTorsor.Hom (discHom (paramTuple_comp hg)) r.torsor r'.torsor,
      ∀ a, φ'.toAlgHom (G.toAlgHom a) = (puncturedChange x P hg).toAlgHom (φ.toAlgHom a) := by
  obtain ⟨G, hG⟩ := r.exists_hom r' m (discHom_comp_discι (paramTuple_comp hg))
  refine ⟨G, fun a => ?_⟩
  set Φ := algHomEquivSpec (puncturedChange x P hg).toAlgHom
  have key : Φ ≫ complementPoint x P f = complementPoint x P f' ≫ (offMap x P hg).hom :=
    puncturedChange_comp_complementPoint hg
  let χ := (IsScalarTower.toAlgHom k (discRing (paramTuple x f'))
    (puncturedRing (paramTuple x f'))).comp (discHom (paramTuple_comp hg))
  have e := r.hom_ext (puncturedRestriction x P f')
    (φ := φ'.comp G (χ := χ) fun _ => rfl)
    (φ' := (puncturedChange x P hg).comp φ (χ := χ) fun b =>
      (puncturedHom_algebraMap (paramTuple_comp hg) b).symm)
    (by
      refine (congrArg (· ≫ r.point) (algHomEquivSpec_comp φ'.toAlgHom G.toAlgHom)).trans ?_
      refine Eq.trans ?_ (congrArg (· ≫ r.point)
        (algHomEquivSpec_comp (puncturedChange x P hg).toAlgHom φ.toAlgHom)).symm
      refine (Category.assoc (algHomEquivSpec φ'.toAlgHom) (algHomEquivSpec G.toAlgHom)
        r.point).trans (Eq.trans ?_ (Category.assoc Φ (algHomEquivSpec φ.toAlgHom) r.point).symm)
      exact (congrArg (algHomEquivSpec φ'.toAlgHom ≫ ·) hG).trans
        ((Category.assoc (algHomEquivSpec φ'.toAlgHom) r'.point m.hom).symm.trans
        ((congrArg (· ≫ m.hom) h').trans
        ((Category.assoc (complementPoint x P f') off'.hom m.hom).trans
        ((congrArg (complementPoint x P f' ≫ ·) hm).trans
        ((Category.assoc (complementPoint x P f') (offMap x P hg).hom off.hom).symm.trans
        ((congrArg (· ≫ off.hom) key.symm).trans
        ((Category.assoc Φ (complementPoint x P f) off.hom).trans
        (congrArg (Φ ≫ ·) h.symm)))))))))
  exact DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom e) a

end ClassicalLanglands
