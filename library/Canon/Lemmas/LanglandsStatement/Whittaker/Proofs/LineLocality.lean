import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.ResolutionLocality
import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.SliceCofinal
import Canon.DerivedGeometry.AffineLinePrestack
import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.NegatedSheaves
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.ReducedPoints.RanIndexContractible
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.FamilyMemberTransport
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Sheaves on the de Rham prestack of the line are given on the resolutions

An element of a reduced algebra lies in a subalgebra of finite type, uniquely there.  So left
fibrations over dg algebras are local along the restriction of the dg points of the de Rham
prestack of the line to the resolutions of algebras of finite type, restriction of coCartesian
sections along it is an equivalence, and a coCartesian section on the resolved points is the
restriction of a sheaf up to an invertible homotopy over the algebras.

## Main results

* `InfinityCat.exists_restrict_transformation`: sections over an equivalence of restriction.
* `DerivedGeometry.DeRhamLine.isLocalAlong_resolvedPoints`: locality.
* `DerivedGeometry.DeRhamLine.isEquivalence_restrict_resolvedPoints`: restriction of sections.
* `DerivedGeometry.DeRhamLine.exists_sheaf_of_resolvedSection`: extension of a section.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
open InfinityCat

namespace InfinityCat

/-- A pointed set isomorphic to `{*, 1}` is `{*, 1}`. -/
theorem FinPtd.eq_of_iso_one {m : FinPtd.{u}} (e : m ≅ FinPtd.of 1) : m = FinPtd.of 1 := by
  obtain ⟨n⟩ := m
  refine congrArg ULift.up (le_antisymm ?_ ?_)
  · by_contra h
    have key : ∀ i : Fin n, (some i : Option (Fin n)) = e.inv (0 : Fin 1) := fun i => by
      have hi : (e.hom i).bind e.inv = some i := congrFun e.hom_inv_id i
      rcases hf : e.hom i with _ | j
      · simp [hf] at hi
      · rw [hf] at hi
        exact hi.symm.trans (congrArg e.inv (Subsingleton.elim (α := Fin 1) j 0))
    have := Option.some.inj ((key ⟨0, by omega⟩).trans (key ⟨1, by omega⟩).symm)
    exact absurd (congrArg Fin.val this) (by simp)
  · by_contra h
    have hi : (e.inv (0 : Fin 1)).bind e.hom = some (0 : Fin 1) :=
      congrFun e.inv_hom_id (0 : Fin 1)
    rcases hf : e.inv (0 : Fin 1) with _ | j
    · simp [hf] at hi
    · exact absurd (show (j : ℕ) < n from j.2) (by omega)

variable {X S K L : SSet.{u}} {q : X ⟶ S}

/-- If restriction of coCartesian sections along `a` is an equivalence, a coCartesian section on
the domain of `a` at one position is the restriction of one on the codomain, up to an invertible
homotopy over the base. -/
theorem exists_restrict_transformation {g : L ⊗ NFin.{u} ⟶ S} (a : K ⟶ L)
    (hE : IsEquivalence (coCartesianSectionsRestrict q g a)) (σ : K ⟶ X)
    (hσ : σ ≫ q = a ≫ lift (𝟙 L) (SSet.const (NFin.pt.{u} 1)) ≫ g)
    (he : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (σ.app _ e)) :
    ∃ (w : (fibre (coCartesianSectionsProj q g) (NFin.pt.{u} 1) : SSet.{u}) _⦋0⦌)
      (h : K ⊗ Δ[1] ⟶ X),
      ι₀ ≫ h = a ≫ (homVertexEquiv L X).symm w.1.1.1 ∧ ι₁ ≫ h = σ ∧
        h ≫ q = fst _ _ ≫ a ≫ lift (𝟙 L) (SSet.const (NFin.pt.{u} 1)) ≫ g ∧
        IsInvertibleTransformation h := by
  obtain ⟨h₀, hh₁, hh₂⟩ := exists_hom_coCartesianFamilies (q := q) (g := a ▷ NFin.{u} ≫ g)
    (fst K Δ[0] ≫ σ) (SSet.const (NFin.pt.{u} 1))
    (by
      rw [Category.assoc, hσ, ← Category.assoc (K ◁ _)]
      simp only [← Category.assoc]
      congr 1)
    fun e _ => he e
  let x : (coCartesianSections q (a ▷ NFin.{u} ≫ g) : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv h₀
  have hx₂ : x.1.2 = NFin.pt.{u} 1 :=
    (congrArg (fun f => SSet.yonedaEquiv f) hh₂).trans
      (SSet.yonedaEquiv_const _)
  have hx₁ : (homVertexEquiv K X).symm x.1.1 = σ := by
    have e : x.1.1 = (h₀ ≫ (coCartesianSections q (a ▷ NFin.{u} ≫ g)).ι ≫ fst _ _).app _
        (stdSimplex.obj₀Equiv.symm 0) := by
      refine congrArg (fun t => ((h₀.app (op ⦋0⦌) t).1).1) ?_
      exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    rw [e, homVertexEquiv_symm_app_eq_lift_comp_uncurry, hh₁, lift_fst_assoc, Category.id_comp]
  obtain ⟨-, -, G, -, hG⟩ := id hE
  obtain ⟨j, hj⟩ := hG.exists_edge x
  let z := G.app _ x
  let F := coCartesianSectionsRestrict q g a
  -- the position of the sheaf
  let j₂ := j.map (coCartesianSectionsProj q (a ▷ NFin.{u} ≫ g))
  have hj₂ : IsInvertibleEdge j₂ := IsInvertibleEdge.map hj _
  have hz₀ : (coCartesianSectionsProj q (a ▷ NFin.{u} ≫ g)).app _ (F.app _ z) = z.1.2 :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (coCartesianSectionsRestrict_proj q g a) _) z
  have hz₂ : z.1.2 = NFin.pt.{u} 1 := by
    have hi := (isInvertibleEdge_iff_isIso_homEquiv (B := FinPtd.{u}) j₂).1 hj₂
    refine hz₀.symm.trans (nerveEquiv.injective ?_)
    refine (FinPtd.eq_of_iso_one ?_).trans (Equiv.apply_symm_apply _ _).symm
    exact (asIso (nerve.homEquiv j₂)).trans (eqToIso
      ((congrArg nerveEquiv hx₂).trans (Equiv.apply_symm_apply _ _)))
  have hj₂' : j₂.edge = NFin.{u}.σ 0 (NFin.pt.{u} 1) :=
    NFin.eq_σ_pt_one_of_invertible j₂ (hz₀.trans hz₂) hx₂ hj₂
  refine ⟨⟨z, (vertex_mem_fibre_iff _ _ _).2 hz₂⟩, MonoidalClosed.uncurry
    (SSet.yonedaEquiv.symm j.edge ≫ (coCartesianSections q (a ▷ NFin.{u} ≫ g)).ι ≫ fst _ _),
    ?_, ?_, ?_, fun v => ?_⟩
  · refine Eq.trans ?_ (homVertexEquiv_symm_pre_app a z.1.1)
    change lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ _ = _
    rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      NatTrans.comp_app_apply, yonedaEquiv_symm_app_zero, j.src_eq]
    rfl
  · refine Eq.trans ?_ hx₁
    change lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ _ = _
    rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      NatTrans.comp_app_apply, yonedaEquiv_symm_app_one, j.tgt_eq]
    rfl
  · have hc : SSet.yonedaEquiv.symm j.edge ≫
        (coCartesianSections q (a ▷ NFin.{u} ≫ g)).ι ≫ snd _ _ =
          SSet.const (NFin.pt.{u} 1) := by
      refine (yonedaEquiv_symm_app (q := coCartesianSectionsProj q (a ▷ NFin.{u} ≫ g))
        j.edge).trans ((congrArg SSet.yonedaEquiv.symm hj₂').trans ?_)
      exact SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
        (congrArg (fun t : ⦋1⦌ ⟶ ⦋0⦌ => NFin.{u}.map t.op (NFin.pt.{u} 1))
          (Subsingleton.elim _ _)))
    rw [uncurry_coCartesianFamilies_comp, hc]
    simp only [← Category.assoc]
    congr 1
  · refine isInvertibleEdge_of_edge_eq ?_ (IsInvertibleEdge.map hj
      (coCartesianSectionsEval q (a ▷ NFin.{u} ≫ g) v))
    change _ = SSet.yonedaEquiv _
    rw [MonoidalClosed.uncurry_natural_left, ← comp_lift_const_assoc, ← coCartesianSectionsEval,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

end InfinityCat

namespace DerivedGeometry.DeRhamLine

variable (k : Type u) [Field k] [CharZero k]

/-- The inclusion of the dg points over the resolutions. -/
abbrev resolvedInclusion :
    pullback (Prestack.dgPoints.algebra (ClassicalPrestack.affineLine k).deRham)
        (RanContractible.resolutionPoints k) ⟶
      (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) :=
  pullback.fst _ _

/-- **Locality along the resolved points.**  Left fibrations over dg algebras are local along the
restriction of the dg points of the de Rham prestack of the line to the resolutions. -/
theorem isLocalAlong_resolvedPoints {V : Over (DGAlgebra k)} (hV : leftFibrations V.hom) :
    IsLocalAlong (Over.homMk (resolvedInclusion k) :
      Over.mk (resolvedInclusion k ≫
          Prestack.dgPoints.algebra (ClassicalPrestack.affineLine k).deRham) ⟶
        Over.mk (Prestack.dgPoints.algebra (ClassicalPrestack.affineLine k).deRham)) V :=
  ReducedPoints.isLocalAlong_resolutionPoints
    (ClassicalPrestack.affineLine k).leftFibrations_pointsProjection (𝟙 _)
    (by
      rw [Category.comp_id]
      exact ((Prestack.isPullback_dgPoints _).paste_horiz
        (isPullback_fibreProduct _ (animatedAlgebras.reducedPiZero k))).flip)
    ReducedPoints.isCofinal_sliceToIndex
    (fun S y hy => by
      rw [Category.comp_id]
      exact ReducedPoints.isContractible_conePoints_of_descends (forget (CommAlgCat.{u} k))
        (ReducedPoints.sliceTarget S)
        (fun t => ⟨⟨Algebra.adjoin k {t}, ⟨{t}, by simp⟩⟩,
          ⟨t, Algebra.self_mem_adjoin_singleton k t⟩, rfl⟩)
        (fun _ => Subtype.val_injective) hy)
    hV

/-- Restriction of coCartesian sections of modules to the resolved points is an equivalence. -/
theorem isEquivalence_restrict_resolvedPoints :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (ClassicalPrestack.affineLine k).deRham ▷ NFin.{u + 1})
      (resolvedInclusion k)) := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have h := isEquivalence_coCartesianSectionsRestrict_of_isLocalAlong (χ := 𝟙 _)
    (isCoCartesianFibration_moduleFamilyProj (k := k))
    (Prestack.dgPoints.algebra (ClassicalPrestack.affineLine k).deRham) (resolvedInclusion k)
    fun z T => isLocalAlong_resolvedPoints k
      (leftFibrations_markedFamiliesProj (isCoCartesianFibration_moduleFamilyProj (k := k)) _ T)
  rwa [Category.comp_id] at h

/-- **Extension from the resolved points.**  A coCartesian section of single modules on the
resolved points is the restriction of a sheaf, up to a homotopy over the algebras whose components
are invertible. -/
theorem exists_sheaf_of_resolvedSection
    (σ : pullback (Prestack.dgPoints.algebra (ClassicalPrestack.affineLine k).deRham)
        (RanContractible.resolutionPoints k) ⟶ moduleFamily k)
    (hσ : σ ≫ moduleFamilyProj k = lift (resolvedInclusion k ≫
        Prestack.dgPoints.algebra (ClassicalPrestack.affineLine k).deRham)
      (SSet.const (NFin.pt.{u + 1} 1)))
    (he : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (σ.app _ e)) :
    ∃ (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
      (h : pullback (Prestack.dgPoints.algebra (ClassicalPrestack.affineLine k).deRham)
        (RanContractible.resolutionPoints k) ⊗ Δ[1] ⟶ moduleFamily k),
      ι₀ ≫ h = resolvedInclusion k ≫ Prestack.sectionMap _ e ∧ ι₁ ≫ h = σ ∧
        h ≫ moduleFamilyProj k = fst _ _ ≫ lift (resolvedInclusion k ≫
            Prestack.dgPoints.algebra (ClassicalPrestack.affineLine k).deRham)
          (SSet.const (NFin.pt.{u + 1} 1)) ∧
        IsInvertibleTransformation h := by
  have hg : resolvedInclusion k ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) ≫
      Prestack.dgPoints.algebra (ClassicalPrestack.affineLine k).deRham ▷ NFin.{u + 1} =
        lift (resolvedInclusion k ≫
          Prestack.dgPoints.algebra (ClassicalPrestack.affineLine k).deRham)
          (SSet.const (NFin.pt.{u + 1} 1)) := by
    rw [lift_whiskerRight, Category.id_comp, comp_lift, SSet.comp_const]
  obtain ⟨w, h, h₀, h₁, h₂, h₃⟩ := exists_restrict_transformation (resolvedInclusion k)
    (isEquivalence_restrict_resolvedPoints k) σ (hσ.trans hg.symm) he
  exact ⟨w, h, h₀, h₁, h₂.trans (congrArg (fst _ _ ≫ ·) hg), h₃⟩

end DerivedGeometry.DeRhamLine

end
