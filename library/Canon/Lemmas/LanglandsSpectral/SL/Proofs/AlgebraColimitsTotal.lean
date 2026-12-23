import Canon.Lemmas.DerivedGeometry.BaseChange.ModuleFinalObjects
import Canon.Lemmas.DerivedGeometry.BaseChange.TransportAdjoints
import Canon.Lemmas.InfinityCat.CartesianEdgeOp
import Canon.Lemmas.InfinityCat.Proofs.TerminalColimit
import Canon.Lemmas.InfinityCat.Stable.JointlyConservative
import Canon.Lemmas.LanglandsSpectral.SL.AlgebraAdjunction
import Canon.Lemmas.LanglandsSpectral.SL.AlgebraCartesianCriterion
import Canon.Lemmas.LanglandsSpectral.SL.CoreflectionUnique
import Canon.Lemmas.LanglandsSpectral.SL.FibreColimitTotal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AlgebraFibreColimits
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.UnderlyingPushforward

/-!
# Sifted colimits of algebras over one semifree algebra, in the family of all algebras

The family of algebras over semifree algebras is a Cartesian and coCartesian fibration, so small
sifted colimits of algebras over one semifree algebra are colimits in the whole family.
Restriction to the ground ring keeps them: on underlying modules it is restriction of scalars,
which keeps colimits, and forgetting to modules is conservative (Lurie, *Higher algebra*,
Corollary 3.2.3.2, and *Higher topos theory*, Proposition 4.3.1.10).

## Main results

* `LanglandsSpectral.isColimitCocone_comp_algebraFamilyFibre`.
* `LanglandsSpectral.isColimitCocone_comp_groundRestriction`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- The underlying single module of an algebra of the family. -/
abbrev algebraForgetOne :
    (algebraFamily k : SSet.{u + 1}) ⟶
      (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
  (isPullback_moduleOneProj (k := k)).lift (algebraFamilyForget k) (algebraFamilyProj k)
    (algebraFamilyForget_comp k)

omit [Algebra ℚ k] in
/-- It is the underlying module. -/
theorem algebraForgetOne_ι :
    algebraForgetOne k ≫ (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι =
      algebraFamilyForget k :=
  IsPullback.lift_fst _ _ _ _

omit [Algebra ℚ k] in
/-- It keeps the scalars. -/
theorem algebraForgetOne_proj :
    algebraForgetOne k ≫ moduleOneProj k = algebraFamilyProj k :=
  IsPullback.lift_snd _ _ _ _

/-- The underlying single modules of the algebras over one semifree algebra. -/
abbrev algebraForgetAt (v : (DGAlgebra k) _⦋0⦌) :
    (InfinityCat.fibre (algebraFamilyProj k) v : SSet.{u + 1}) ⟶
      (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1}) :=
  Subcomplex.lift ((InfinityCat.fibre (algebraFamilyProj k) v).ι ≫ algebraForgetOne k)
    (range_le_fibre _ _ _ (by rw [Category.assoc, algebraForgetOne_proj, fibre_ι_comp]))

/-- The underlying single modules are those of the commutative algebras. -/
theorem algebraForgetAt_eq (v : (DGAlgebra k) _⦋0⦌) :
    algebraForgetAt k v =
      (algebraFamilyFibreIso v).hom ≫ commutativeAlgebraForget (modProj v) ≫
        (moduleFibreIso v).inv := by
  rw [← cancel_mono (InfinityCat.fibre (moduleOneProj k) v).ι,
    ← cancel_mono (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι,
    Subcomplex.lift_ι, Category.assoc, algebraForgetOne_ι, ← algebraFamilyFibreIso_forget]
  simp only [Category.assoc]
  refine congrArg (fun φ => (algebraFamilyFibreIso v).hom ≫
    commutativeAlgebraForget (modProj v) ≫ φ) ?_
  ext d y
  rfl

/-- **Forgetting to modules is conservative on the algebras over one semifree algebra.** -/
theorem isInvertibleEdge_of_algebraForgetAt (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    {x y : (InfinityCat.fibre (algebraFamilyProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌}
    (e : Edge x y) (h : IsInvertibleEdge (e.map (algebraForgetAt k (algebraVertex R)))) :
    IsInvertibleEdge e := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, modProj (algebraVertex R), isSymmetricMonoidal_modProj R⟩
  have : InnerFibration C.proj := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have := quasicategory_commutativeAlgebras (q := C.proj)
  let Φ := algebraFamilyFibreIso (algebraVertex R)
  let μ := moduleFibreIso (algebraVertex R)
  have h₁ : IsInvertibleEdge ((e.map Φ.hom).map (commutativeAlgebraForget C.proj)) := by
    refine isInvertibleEdge_of_edge_eq
      (f := (e.map (algebraForgetAt k (algebraVertex R))).map μ.hom) ?_
      (IsInvertibleEdge.map h μ.hom)
    show μ.hom.app _ ((algebraForgetAt k (algebraVertex R)).app _ e.edge) =
      (commutativeAlgebraForget (modProj (algebraVertex R))).app _ (Φ.hom.app _ e.edge)
    rw [algebraForgetAt_eq]
    exact Iso.inv_hom_id_app_apply μ _ _
  have h₂ : IsInvertibleEdge (e.map Φ.hom) :=
    (InfinityCat.isInvertibleEdge_iff_isIso_class _).2
      (isIso_of_isIso_forget C _ ((InfinityCat.isInvertibleEdge_iff_isIso_class _).1 h₁))
  exact isInvertibleEdge_of_edge_eq (f := (e.map Φ.hom).map Φ.inv)
    (Iso.hom_inv_id_app_apply Φ _ _) (IsInvertibleEdge.map h₂ Φ.inv)

end LanglandsSpectral

namespace LanglandsSpectral

/-- A constant map sends an edge to the degenerate edge at its value. -/
private theorem const_app_one {A K : SSet.{u}} (z : K _⦋0⦌) (e : A _⦋1⦌) :
    (SSet.const z : A ⟶ K).app _ e = K.σ 0 z :=
  congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => K.map r.op z) (Subsingleton.elim _ _)

variable {k : Type u} [Field k] [CharZero k]

/-- Forgetting to modules keeps small sifted colimits. -/
theorem preservesColimitsOfShape_algebraForgetAt (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    {L : SSet.{u + 1}} (hL : ∀ n, Small.{u} (L.obj n)) (hs : IsSifted L) :
    PreservesColimitsOfShape L (algebraForgetAt k (algebraVertex R)) := by
  rw [algebraForgetAt_eq, ← Category.assoc]
  have h := (algebraFamilyFibre_siftedColimits R hL hs).2.iso_comp_iso (Iso.refl _)
    (moduleFibreIso (algebraVertex R)).symm
  rwa [Iso.refl_hom, Category.id_comp] at h

/-- The transports of algebras keep small colimits. -/
theorem exists_preservesColimitsOfShape_transport {s t : (DGAlgebra k) _⦋0⦌} (f : Edge s t)
    {L : SSet.{u + 1}} (hL : ∀ n, Small.{u} (L.obj n)) :
    ∃ T, IsAssociatedFunctor (algebraFamilyProj k) f T ∧ PreservesColimitsOfShape L T := by
  have := innerFibration_algebraFamilyProj k
  have := quasicategory_dgAlgebra k
  obtain ⟨T, hT⟩ := (isCoCartesianFibration_algebraFamilyProj k).exists_isAssociatedFunctor f
  have hs := quasicategory_fibre (algebraFamilyProj k) s
  have ht := quasicategory_fibre (algebraFamilyProj k) t
  refine ⟨T, hT, (preservesSmallColimits_iff _).1
    (preservesSmallColimits_associatedFunctor.{u} f hs ht T hT fun y hy => ?_) L hL⟩
  obtain ⟨e, h₀, hp, hc, -⟩ := exists_pointwise_cartesianEdge k y f.edge (f.tgt_eq.trans hy.symm)
  exact ⟨e, h₀, hp, hc⟩

/-- **Small sifted colimits of algebras over one semifree algebra are colimits of algebras.** -/
theorem isColimitCocone_comp_algebraFamilyFibre {v : (DGAlgebra k) _⦋0⦌}
    {L : SSet.{u + 1}} (hL : ∀ n, Small.{u} (L.obj n)) (hs : IsSifted L)
    {c : L ⊗ Δ[1] ⟶ (InfinityCat.fibre (algebraFamilyProj k) v : SSet.{u + 1})}
    {x : (InfinityCat.fibre (algebraFamilyProj k) v : SSet.{u + 1}) _⦋0⦌}
    (hc : IsColimitCocone c x) :
    IsColimitCocone (c ≫ (InfinityCat.fibre (algebraFamilyProj k) v).ι) x.1 := by
  have := quasicategory_dgAlgebra k
  exact isColimitCocone_comp_fibreInclusion (isCoCartesianFibration_algebraFamilyProj k)
    (fun f => exists_preservesColimitsOfShape_transport f hL)
    (isColimitCocone_iff_isColimitCylinder.2 (SSet.IsSifted_o.isColimitCylinder_const
      ⟨hs.1, (Export.isCofinal_iff_o _).1 hs.2⟩ v)) hc

/-- Restriction of scalars to the ground ring keeps small colimits of modules, and has
Cartesian transformations to the modules. -/
theorem exists_groundRestriction_modules (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    {L : SSet.{u + 1}} (hL : ∀ n, Small.{u} (L.obj n)) :
    ∃ (G : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) ⟶
        InfinityCat.fibre (moduleOneProj k) (algebraVertex (groundSemifree k)))
      (h : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) ⊗ Δ[1] ⟶
        (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1})),
      ι₀ ≫ h = G ≫ (InfinityCat.fibre (moduleOneProj k) _).ι ∧
        ι₁ ≫ h = (InfinityCat.fibre (moduleOneProj k) _).ι ∧
        (∀ d, SSet.IsCartesianEdge (moduleOneProj k) (homotopyTrace h d)) ∧
        PreservesColimitsOfShape L G := by
  have := quasicategory_dgAlgebra k
  let s := algebraVertex (groundSemifree k)
  let t := algebraVertex R
  let f : Edge s t := algebraEdge (R := groundSemifree k) (fromGround R.1)
  have hp : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  have := hp.1
  have hC := quasicategory_fibre (moduleOneProj k) s
  have hD := quasicategory_fibre (moduleOneProj k) t
  obtain ⟨F', G', hF', ⟨adj'⟩, hG'⟩ := exists_adjunction_transport_moduleOne f hC hD
  obtain ⟨h, hh, hh₀, hh₁⟩ := id hF'
  let e : (Δ[1] : SSet.{u + 1}) ⟶ DGAlgebra k := SSet.yonedaEquiv.symm f.edge
  have he₀ : e.app _ (stdSimplex.obj₀Equiv.symm 0) = s :=
    (yonedaEquiv_symm_app_zero _).trans f.src_eq
  have he₁ : e.app _ (stdSimplex.obj₀Equiv.symm 1) = t :=
    (yonedaEquiv_symm_app_one _).trans f.tgt_eq
  choose q hqp hq₀ hq using fun d :
      (InfinityCat.fibre (moduleOneProj k) t : SSet.{u + 1}) _⦋0⦌ =>
    exists_cartesianEdge_moduleOneProj f.edge d.1
      (((vertex_mem_fibre_iff _ _ _).1 d.2).trans f.tgt_eq.symm)
  obtain ⟨G, h', ⟨adj⟩, -, h'₀, h'₁, h'q⟩ := exists_adjunction_of_isCartesianEdge
    (p := moduleOneProj k) (C := ⟨_, hC⟩) (D := ⟨_, hD⟩) e
    (InfinityCat.fibre (moduleOneProj k) s).ι
    (fun g hg => ⟨Subcomplex.lift g (range_le_fibre _ _ _ (hg.trans (congrArg SSet.const he₀))),
      Subcomplex.lift_ι _ _⟩)
    (InfinityCat.fibre (moduleOneProj k) t).ι
    ((fibre_ι_comp _ t).trans (congrArg SSet.const he₁.symm))
    (fun g hg => ⟨Subcomplex.lift g (range_le_fibre _ _ _ (hg.trans (congrArg SSet.const he₁))),
      Subcomplex.lift_ι _ _⟩)
    F' h (by rw [Equiv.apply_symm_apply]; exact hh) hh₀ hh₁
    q (fun d => (hqp d).trans (Equiv.apply_symm_apply _ _).symm) hq₀ hq
  refine ⟨G.hom, h', h'₀, h'₁, fun d => ?_, fun c x hc => ?_⟩
  · rw [homotopyTrace, h'q]
    exact hq d
  exact (IsColimitCocone.comp_iff_of_areNaturallyEquivalent
    (adj.areNaturallyEquivalent_right adj' (areNaturallyEquivalent_refl _)) hc.1).2
    (hG' L hL c x hc)

/-- The components of the restriction of algebras are Cartesian on underlying modules. -/
theorem isCartesianEdge_algebraForgetOne {e : (algebraFamily k : SSet.{u + 1}) _⦋1⦌}
    (he : IsQuasiIsoEdge ((algebraFamilyForget k).app _ e)) :
    SSet.IsCartesianEdge (moduleOneProj k) ((algebraForgetOne k).app _ e) := by
  have hcomp : algebraFamilyForget k ≫ moduleFamilyToNFin k =
      SSet.const (NFin.pt.{u + 1} 1) := by
    have h : algebraFamilyForget k ≫ moduleFamilyToNFin k =
        (algebraFamilyForget k ≫ moduleFamilyProj k) ≫ snd _ _ :=
      (congrArg (algebraFamilyForget k ≫ ·) (lift_snd _ _).symm).trans
        (Category.assoc _ _ _).symm
    rw [h, algebraFamilyForget_comp, Category.assoc, lift_snd, comp_const]
  have hval : (moduleFamilyToNFin k).app _ ((algebraFamilyForget k).app _ e) =
      NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1) := by
    rw [← NatTrans.comp_app_apply, hcomp, LanglandsSpectral.const_app_one]
  have hC := (isCartesianEdge_single_iff k hval).2 he
  rw [← algebraForgetOne_ι, NatTrans.comp_app_apply] at hC
  rw [isCartesianEdge_iff_isCoCartesianEdge_op] at hC ⊢
  have : (opFunctor.{u + 1}).IsEquivalence := opEquivalence.isEquivalence_functor
  exact IsCoCartesianEdge.of_isPullback ((isPullback_moduleOneProj (k := k)).map opFunctor) hC

/-- Restriction of algebras to the ground ring is restriction of scalars on underlying
modules. -/
theorem areNaturallyEquivalent_groundRestriction_forget
    {U : (algebraFamily k : SSet.{u + 1}) ⟶ (groundAlgebras k : SSet.{u + 1})}
    {K : (algebraFamily k : SSet.{u + 1}) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1})}
    (hK₀ : ι₀ ≫ K = U ≫ (groundAlgebras k).ι) (hK₁ : ι₁ ≫ K = 𝟙 _)
    (hK : ∀ B, IsQuasiIsoEdge ((algebraFamilyForget k).app _ (homotopyTrace K B)))
    (v : (DGAlgebra k) _⦋0⦌)
    {G : (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1}) ⟶
      InfinityCat.fibre (moduleOneProj k) (algebraVertex (groundSemifree k))}
    {h : (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1})}
    (h₀ : ι₀ ≫ h = G ≫ (InfinityCat.fibre (moduleOneProj k) _).ι)
    (h₁ : ι₁ ≫ h = (InfinityCat.fibre (moduleOneProj k) _).ι)
    (hh : ∀ d, SSet.IsCartesianEdge (moduleOneProj k) (homotopyTrace h d)) :
    AreNaturallyEquivalent ((InfinityCat.fibre (algebraFamilyProj k) v).ι ≫ U ≫
        algebraForgetAt k (algebraVertex (groundSemifree k)))
      (algebraForgetAt k v ≫ G) := by
  have := quasicategory_dgAlgebra k
  have hp : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  have := hp.1
  have : Quasicategory
      (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (moduleOneProj k)
  let ι := (InfinityCat.fibre (algebraFamilyProj k) v).ι
  have e₁ : ι₀ ≫ ι ▷ Δ[1] ≫ K ≫ algebraForgetOne k =
      (ι ≫ U ≫ algebraForgetAt k (algebraVertex (groundSemifree k))) ≫
        (InfinityCat.fibre (moduleOneProj k) _).ι := by
    rw [ι₀_comp_assoc, reassoc_of% hK₀, Category.assoc, Category.assoc, Subcomplex.lift_ι]
  have e₂ : ι₀ ≫ algebraForgetAt k v ▷ Δ[1] ≫ h =
      (algebraForgetAt k v ≫ G) ≫ (InfinityCat.fibre (moduleOneProj k) _).ι := by
    rw [ι₀_comp_assoc, h₀, Category.assoc]
  have hm : ι₁ ≫ ι ▷ Δ[1] ≫ K ≫ algebraForgetOne k = ι₁ ≫ algebraForgetAt k v ▷ Δ[1] ≫ h := by
    rw [ι₁_comp_assoc, reassoc_of% hK₁, ι₁_comp_assoc, h₁, Subcomplex.lift_ι]
  refine areNaturallyEquivalent_of_cartesian_coreflection (isStronglyInitial_groundSemifree k)
    e₁ e₂ hm (fun z => ?_) fun z => ?_
  · rw [homotopyTrace_whiskerRight, homotopyTrace, ← Category.assoc, SSet.yonedaEquiv_comp]
    exact isCartesianEdge_algebraForgetOne (hK _)
  · rw [homotopyTrace_whiskerRight]
    exact hh _

/-- **Restriction to the ground ring keeps small sifted colimits of algebras over one semifree
algebra.** -/
theorem isColimitCocone_comp_groundRestriction
    {U : (algebraFamily k : SSet.{u + 1}) ⟶ (groundAlgebras k : SSet.{u + 1})}
    {K : (algebraFamily k : SSet.{u + 1}) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1})}
    (hK₀ : ι₀ ≫ K = U ≫ (groundAlgebras k).ι) (hK₁ : ι₁ ≫ K = 𝟙 _)
    (hK : ∀ B, IsQuasiIsoEdge ((algebraFamilyForget k).app _ (homotopyTrace K B)))
    {v : (DGAlgebra k) _⦋0⦌} {L : SSet.{u + 1}} (hL : ∀ n, Small.{u} (L.obj n))
    (hs : IsSifted L)
    {c : L ⊗ Δ[1] ⟶ (InfinityCat.fibre (algebraFamilyProj k) v : SSet.{u + 1})}
    {x : (InfinityCat.fibre (algebraFamilyProj k) v : SSet.{u + 1}) _⦋0⦌}
    (hc : IsColimitCocone c x) :
    IsColimitCocone ((c ≫ (InfinityCat.fibre (algebraFamilyProj k) v).ι) ≫ U)
      (U.app _ x.1) := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleOneProj k) :=
    ((isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj).1
  have : Quasicategory
      (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (moduleOneProj k)
  have := quasicategory_groundAlgebras k
  let g := algebraVertex (groundSemifree k)
  have : Quasicategory (InfinityCat.fibre (moduleOneProj k) g : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  let ι := (InfinityCat.fibre (algebraFamilyProj k) (algebraVertex R)).ι
  let fg := algebraForgetAt k g
  obtain ⟨G, h, h₀, h₁, hh, hG⟩ := exists_groundRestriction_modules R hL
  -- restriction of algebras is restriction of modules
  have hne : AreNaturallyEquivalent (ι ≫ U ≫ fg) (algebraForgetAt k (algebraVertex R) ≫ G) :=
    areNaturallyEquivalent_groundRestriction_forget hK₀ hK₁ hK _ h₀ h₁ hh
  have hforget := preservesColimitsOfShape_algebraForgetAt R hL hs c x hc
  have hR := hG _ _ hforget
  rw [Category.assoc] at hR
  have hfg : IsColimitCocone (c ≫ ι ≫ U ≫ fg) ((ι ≫ U ≫ fg).app _ x) :=
    (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hne hc.1).2 hR
  -- forgetting is conservative
  obtain ⟨d, y, hd, hy⟩ :=
    (algebraFamilyFibre_siftedColimits (groundSemifree k) hL hs).1 (ι₀ ≫ (c ≫ ι) ≫ U)
  refine (IsColimitCocone.iff_forall_comp (ι := Unit) (G := fun _ => fg)
    (fun e he => isInvertibleEdge_of_algebraForgetAt k (groundSemifree k) e (he ())) hy
    (fun _ => preservesColimitsOfShape_algebraForgetAt (groundSemifree k) hL hs d y hy)
    hd.symm ?_).2 fun _ => ?_
  · rw [← Category.assoc, ← Category.assoc, hc.1, const_comp, const_comp]
    rfl
  · rw [Category.assoc, Category.assoc]
    exact hfg

end LanglandsSpectral

end
