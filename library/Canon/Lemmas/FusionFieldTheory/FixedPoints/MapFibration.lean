/-
The map of homotopy fixed points given by an equivariant Kan fibration.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FixedComparison
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Relative

/-!
# Homotopy fixed points along an equivariant fibration

For a free action on `P`, a map of orbits of products with `P` lifts against the inclusion of a
subcomplex of a simplex as soon as the map of second factors does: over a simplex the orbits are
the second factor. So an equivariant Kan fibration gives a Kan fibration of the simplicial sets of
equivariant maps out of `P`, and of homotopy fixed points.

## Main results

* `FusionFieldTheory.hasLiftingProperty_orbitMap`: lifting on orbits.
* `FusionFieldTheory.fibration_mapFixedPoints`: **the fibration of fixed points.**
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

open CobordismLow (equivariantPostcomp)

variable {G P Z R : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G Z] [ModObj G R]
  (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
    Function.Injective fun g : G.obj c => smulApp G P g p)
  (f : Z ⟶ R) [IsModHom G f]

include hfree

/-- For a free action, the map of orbits lifts against a subcomplex of a simplex when the map of
second factors does. -/
theorem hasLiftingProperty_orbitMap {n : ℕ} (A : (Δ[n] : SSet.{u}).Subcomplex)
    [HasLiftingProperty A.ι f] : HasLiftingProperty A.ι (orbitMap (G := G) P f) := by
  refine ⟨fun {F b} sq => ?_⟩
  obtain ⟨p, hp⟩ := Quot.exists_rep ((orbitFst G P R).app _ (SSet.yonedaEquiv b))
  obtain ⟨r, hr, -⟩ := existsUnique_orbitPair hfree p (SSet.yonedaEquiv b) hp.symm
  let face : ∀ c, (Δ[n] : SSet.{u}).obj c → P.obj c := fun c s =>
    P.map (SSet.stdSimplex.objEquiv s).op p
  let ρ : Δ[n] ⟶ R := SSet.yonedaEquiv.symm r
  have hb : ∀ c s, b.app c s = orbitPair G P R (face c s) (ρ.app c s) := fun c s => by
    conv_lhs => rw [← Equiv.symm_apply_apply SSet.yonedaEquiv b, hr]
    rfl
  have hw : ∀ c (s : (A : SSet.{u}).obj c),
      (orbitMap (G := G) P f).app c (F.app c s) = b.app c s.1 := fun c s =>
    congrArg (fun ψ => ψ.app c s) sq.w
  have hex : ∀ c (s : (A : SSet.{u}).obj c), ∃! y : Z.obj c,
      F.app c s = orbitPair G P Z (face c s.1) y := fun c s =>
    existsUnique_orbitPair hfree _ _ (by
      rw [← orbitMap_orbitFst (G := G) (P := P) f, NatTrans.comp_app_apply, hw, hb]
      rfl)
  choose y hy huniq using hex
  let F' : (A : SSet.{u}) ⟶ Z :=
    { app := fun c => ↾fun s => y c s
      naturality := fun c d θ => by
        ext s
        refine (huniq d _ _ ?_).symm
        refine ((NatTrans.naturality_apply F θ s).trans
          ((congrArg ((orbitProd G P Z).map θ) (hy c s)).trans
            (map_orbitPair G P Z θ _ _))).trans ?_
        exact congrArg (fun z => orbitPair G P Z z _) (Functor.map_comp_apply P _ θ p).symm }
  have hF : F' ≫ f = A.ι ≫ ρ := by
    ext c s
    obtain ⟨z, -, hz⟩ := existsUnique_orbitPair hfree (face c s.1)
      (orbitPair G P R (face c s.1) (ρ.app c s.1)) rfl
    refine (hz _ ?_).trans (hz _ rfl).symm
    exact (hb c s.1).symm.trans ((hw c s).symm.trans
      ((congrArg ((orbitMap (G := G) P f).app c) (hy c s)).trans (orbitMap_app_orbitPair f _ _)))
  have sq' : CommSq F' A.ι f ρ := ⟨hF⟩
  refine CommSq.HasLift.mk'
    { l := SSet.yonedaEquiv.symm (orbitPair G P Z p (SSet.yonedaEquiv sq'.lift))
      fac_left := ?_
      fac_right := ?_ }
  · ext c s
    refine (map_orbitPair G P Z _ p (SSet.yonedaEquiv sq'.lift)).trans ?_
    refine Eq.trans (congrArg (orbitPair G P Z _) ?_) (hy c s).symm
    refine Eq.trans ?_ (congrArg (fun ψ => ψ.app c s) sq'.fac_left)
    conv_rhs => rw [← Equiv.symm_apply_apply SSet.yonedaEquiv sq'.lift]
    rfl
  · ext c s
    refine Eq.trans ?_ (hb c s).symm
    refine ((congrArg ((orbitMap (G := G) P f).app c) (map_orbitPair G P Z _ p
      (SSet.yonedaEquiv sq'.lift))).trans (orbitMap_app_orbitPair f _ _)).trans ?_
    refine congrArg (orbitPair G P R _) ?_
    refine Eq.trans (congrArg (f.app c) ?_) (congrArg (fun ψ => ψ.app c s) sq'.fac_right)
    conv_rhs => rw [← Equiv.symm_apply_apply SSet.yonedaEquiv sq'.lift]
    rfl

/-- An equivariant Kan fibration gives a Kan fibration of equivariant maps out of a free
simplicial set. -/
theorem fibration_equivariantPostcomp [Fibration f] :
    Fibration (equivariantPostcomp (G := G) P f) := by
  rw [fibration_iff]
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨m, ⟨i⟩⟩ := hj
  refine ⟨fun {F b} sq => ?_⟩
  let O := orbitSSet G P
  let s : (Λ[m + 1, i] : SSet.{u}) ⊗ O ⟶ orbitProd G P Z :=
    { app := fun c => ↾fun x => Quot.lift
        (fun p => orbitPair G P Z p ((F.app c x.1).1.app c (𝟙 c) p))
        (by
          rintro p _ ⟨g, rfl⟩
          rw [(F.app c x.1).2 c (𝟙 c) g p, orbitPair_smul]) x.2
      naturality := fun c d θ => by
        ext ⟨v, x⟩
        induction x using Quot.ind with
        | _ p =>
          refine Eq.trans ?_ (map_orbitPair G P Z θ _ _).symm
          refine congrArg (orbitPair G P Z (P.map θ p)) ?_
          refine Eq.trans ?_ (ihom_app_map_id (F.app c v).1 θ p)
          refine Eq.trans ?_ (congrArg (fun b' => (F.app c v).1.app d b' _) (Category.comp_id θ))
          exact congrArg (fun a : (equivariantHom G P Z).toSSet.obj d =>
            a.1.app d (𝟙 d) (P.map θ p)) (NatTrans.naturality_apply F θ v) }
  let t : (Δ[m + 1] : SSet.{u}) ⊗ O ⟶ orbitProd G P R :=
    { app := fun c => ↾fun x => Quot.lift
        (fun p => orbitPair G P R p ((b.app c x.1).1.app c (𝟙 c) p))
        (by
          rintro p _ ⟨g, rfl⟩
          rw [(b.app c x.1).2 c (𝟙 c) g p, orbitPair_smul]) x.2
      naturality := fun c d θ => by
        ext ⟨v, x⟩
        induction x using Quot.ind with
        | _ p =>
          refine Eq.trans ?_ (map_orbitPair G P R θ _ _).symm
          refine congrArg (orbitPair G P R (P.map θ p)) ?_
          refine Eq.trans ?_ (ihom_app_map_id (b.app c v).1 θ p)
          refine Eq.trans ?_ (congrArg (fun b' => (b.app c v).1.app d b' _) (Category.comp_id θ))
          exact congrArg (fun a : (equivariantHom G P R).toSSet.obj d =>
            a.1.app d (𝟙 d) (P.map θ p)) (NatTrans.naturality_apply b θ v) }
  have : Fibration (orbitMap (G := G) P f) := by
    rw [fibration_iff]
    intro A' B' j' hj'
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj'
    obtain ⟨k, ⟨l⟩⟩ := hj'
    have : HasLiftingProperty Λ[k + 1, l].ι f :=
      (SSet.anodyneExtensions.horn_ι l) f ((fibration_iff f).1 inferInstance)
    exact hasLiftingProperty_orbitMap hfree f _
  have : HasLiftingProperty ((Λ[m + 1, i]).ι ▷ O) (orbitMap (G := G) P f) :=
    ((SSet.anodyneExtensions.horn_ι i).whiskerRight O) _ ((fibration_iff _).1 inferInstance)
  have hsq : CommSq s ((Λ[m + 1, i]).ι ▷ O) (orbitMap (G := G) P f) t := ⟨by
    ext c ⟨v, x⟩
    induction x using Quot.ind with
    | _ p =>
      refine (orbitMap_app_orbitPair f _ _).trans ?_
      exact congrArg (fun a : (equivariantHom G P R).toSSet.obj c =>
        orbitPair G P R p (a.1.app c (𝟙 c) p)) (congrArg (fun ψ => ψ.app c v) sq.w)⟩
  obtain ⟨a, ha⟩ := exists_equivariantHom_of_section hfree hsq.lift (by
    rw [← orbitMap_orbitFst (G := G) (P := P) f, ← Category.assoc, hsq.fac_right]
    ext c ⟨v, x⟩
    induction x using Quot.ind with
    | _ p => rfl)
  refine CommSq.HasLift.mk' { l := SSet.yonedaEquiv.symm a, fac_left := ?_, fac_right := ?_ }
  · ext k v
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun θ => ?_))
    ext p
    let v' := (Λ[m + 1, i] : SSet.{u}).map θ v
    let q : op ⦋m + 1⦌ ⟶ c := (SSet.stdSimplex.objEquiv v.1).op ≫ θ
    obtain ⟨z, -, huniq⟩ := existsUnique_orbitPair hfree p
      (orbitPair G P Z p ((F.app c v').1.app c (𝟙 c) p)) rfl
    have h₁ := congrArg (fun ψ => ψ.app c (v', Quot.mk (orbitRel G P c) p)) hsq.fac_left
    have h₂ : orbitPair G P Z p ((F.app c v').1.app c (𝟙 c) p) =
        orbitPair G P Z p (a.1.app c q p) := h₁.symm.trans (ha c q p)
    refine ((huniq _ h₂).trans (huniq _ rfl).symm).trans ?_
    refine (congrArg (fun y : (equivariantHom G P Z).toSSet.obj c => y.1.app c (𝟙 c) p)
      (NatTrans.naturality_apply F θ v)).trans ?_
    exact congrArg (fun b' => (F.app k v).1.app c b' p) (Category.comp_id θ)
  · ext k v
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun θ => ?_))
    ext p
    let v' := (Δ[m + 1] : SSet.{u}).map θ v
    let q : op ⦋m + 1⦌ ⟶ c := (SSet.stdSimplex.objEquiv v).op ≫ θ
    obtain ⟨z, -, huniq⟩ := existsUnique_orbitPair hfree p
      (orbitPair G P R p ((b.app c v').1.app c (𝟙 c) p)) rfl
    have h₁ := congrArg (fun ψ => ψ.app c (v', Quot.mk (orbitRel G P c) p)) hsq.fac_right
    have h₂ : orbitPair G P R p ((b.app c v').1.app c (𝟙 c) p) =
        orbitPair G P R p (f.app c (a.1.app c q p)) :=
      h₁.symm.trans ((congrArg ((orbitMap (G := G) P f).app c) (ha c q p)).trans
        (orbitMap_app_orbitPair f _ _))
    refine ((huniq _ h₂).trans (huniq _ rfl).symm).trans ?_
    refine (congrArg (fun y : (equivariantHom G P R).toSSet.obj c => y.1.app c (𝟙 c) p)
      (NatTrans.naturality_apply b θ v)).trans ?_
    exact congrArg (fun b' => (b.app k v).1.app c b' p) (Category.comp_id θ)

omit hfree in
/-- An equivariant Kan fibration gives a Kan fibration of homotopy fixed points. -/
theorem fibration_mapFixedPoints [Fibration f] : Fibration (mapFixedPoints (G := G) f) :=
  fibration_equivariantPostcomp (fun _ p => smulApp_universalSpace_injective G p) f

end FusionFieldTheory
