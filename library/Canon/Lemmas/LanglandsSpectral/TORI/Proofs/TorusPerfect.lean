import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.PerfectArtinInvariance
import Canon.Lemmas.DerivedGeometry.Proofs.PointPerfect
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Pushforward
import Canon.Lemmas.LanglandsSpectral.TORI.Proofs.ClassifyingProduct
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpTorusSupport

/-!
# Local systems of a split torus

Local systems with values in a product are pairs of local systems, so those of a split torus are a
power of those of the multiplicative group; if the latter form a perfect Artin stack, so do the
former, and those of every group isomorphic to a split torus.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `LanglandsSpectral.localSystemsProdIso`: local systems with values in a product.
* `LanglandsSpectral.isPerfectArtinStack_localSystems_torus`: the torus from the multiplicative
  group.
-/

universe u

open CategoryTheory Limits Simplicial SSet AlgebraicGeometry DerivedGeometry InfinityCat
  LanglandsStatement InfinityCat.mappingFibration

noncomputable section

namespace LanglandsSpectral

variable {k : Type u}

section Base

variable {S : SSet.{u}} (N W W' : Over S)

/-- Maps into a product over the base are pairs of maps. -/
def mappingFibrationProdIso :
    mappingFibration N (baseProd W W') ≅
      baseProd (mappingFibration N W) (mappingFibration N W') where
  hom := baseProd.lift (postcomp N (baseProd.fst W W')) (postcomp N (baseProd.snd W W'))
  inv := ofAdjunct (baseProd.lift (adjunct (baseProd.fst _ _)) (adjunct (baseProd.snd _ _)))
  hom_inv_id := (homEquiv (N := N)).injective (by
    change adjunct _ = adjunct _
    rw [adjunct_comp, adjunct_ofAdjunct, baseProd.comp_lift, ← adjunct_comp, ← adjunct_comp,
      baseProd.lift_fst, baseProd.lift_snd]
    refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
    · refine (pullback.lift_fst _ _ _).trans
        (congrArg CommaMorphism.left ((congrArg adjunct (Category.id_comp _).symm).trans
          (adjunct_postcomp (𝟙 _) (baseProd.fst W W'))))
    · refine (pullback.lift_snd _ _ _).trans
        (congrArg CommaMorphism.left ((congrArg adjunct (Category.id_comp _).symm).trans
          (adjunct_postcomp (𝟙 _) (baseProd.snd W W')))))
  inv_hom_id := by
    rw [baseProd.comp_lift, ofAdjunct_postcomp, ofAdjunct_postcomp, baseProd.lift_fst,
      baseProd.lift_snd, ofAdjunct_adjunct, ofAdjunct_adjunct]
    exact Over.OverMorphism.ext (pullback.hom_ext
      ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
      ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm))

/-- Maps into the base form the base. -/
def mappingFibrationBaseIso : mappingFibration N (Over.mk (𝟙 S)) ≅ Over.mk (𝟙 S) where
  hom := Over.homMk (mappingFibration N (Over.mk (𝟙 S))).hom (Category.comp_id _)
  inv := ofAdjunct (Over.homMk ((arrowsOut N).obj _).hom (Category.comp_id _))
  hom_inv_id := (homEquiv (N := N)).injective
    (Over.OverMorphism.ext ((Category.comp_id _).symm.trans ((Over.w _).trans
      ((Over.w _).symm.trans (Category.comp_id _)))))
  inv_hom_id := Over.OverMorphism.ext ((Category.comp_id _).symm.trans ((Over.w _).trans
    ((Over.w _).symm.trans (Category.comp_id _))))

end Base

section Product

variable [CommRing k] (X : Over (Spec (CommRingCat.of k))) (Z Z' : Prestack k)

/-- **Local systems with values in a product are pairs of local systems.** -/
def localSystemsProdIso :
    localSystems X (Prestack.prod Z Z') ≅ Prestack.prod (localSystems X Z) (localSystems X Z') :=
  ObjectProperty.isoMk _ (mappingFibrationProdIso (schemeDeRham X).obj Z.obj Z'.obj)

/-- **Local systems with values in the point are the point.** -/
def localSystemsPointIso : localSystems X (Prestack.point k) ≅ Prestack.point k :=
  ObjectProperty.isoMk _ (mappingFibrationBaseIso (schemeDeRham X).obj)

end Product

variable [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))

/-- An isomorphism carries perfect Artin stacks to perfect Artin stacks. -/
theorem isPerfectArtinStack_of_iso {Y Y' : Prestack k} (e : Y ≅ Y')
    (h : Prestack.IsPerfectArtinStack Y) : Prestack.IsPerfectArtinStack Y' := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.obj.left := quasicategory_of_leftFibrations Y.property
  have : Quasicategory Y'.obj.left := quasicategory_of_leftFibrations Y'.property
  have : IsIso (Prestack.Hom.points e.hom) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map e.hom))
  exact h.map_of_isEquivalence e.hom (isEquivalence_of_isIso_map (Prestack.Hom.points e.hom))

/-- **Local systems of isomorphic groups are perfect together.** -/
theorem isPerfectArtinStack_localSystems_of_bialgEquiv [IsAlgClosed k] {H H' : Type u} [CommRing H]
    [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] {Z Z' : Prestack k}
    {η : classifyingPoints k H ⟶ Z.obj} {η' : classifyingPoints k H' ⟶ Z'.obj}
    (hη : IsClassifyingStack k H η) (hη' : IsClassifyingStack k H' η') (e : H ≃ₐc[k] H')
    (h : Prestack.IsPerfectArtinStack (localSystems X Z')) :
    Prestack.IsPerfectArtinStack (localSystems X Z) := by
  obtain ⟨f₀, hf⟩ := SSet.IsLocalAlong.exists_comp_areNaturallyEquivalentOver
    (hη'.2.2 Z.obj Z.property hη.2.1) Z.property (classifyingPointsMap (e : H →ₐc[k] H') ≫ η)
  let f : Z' ⟶ Z := ObjectProperty.homMk f₀
  obtain ⟨g, h₁, h₂⟩ := exists_inverse_of_isInducedClassifyingMap (f := f) hη hη'
    (π := (e : H →ₐc[k] H')) e.bijective hf
  exact h.map_of_isEquivalence _ (isEquivalence_localSystemsMap X h₁ h₂)

/-- **Local systems of a split torus form a perfect Artin stack** if those of the multiplicative
group do. -/
theorem exists_isPerfectArtinStack_localSystems_splitTorus
    (hGm : ∃ (Z : Prestack k) (η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj),
      IsClassifyingStack k (AddMonoidAlgebra k ℤ) η ∧
        Prestack.IsPerfectArtinStack (localSystems X Z)) (r : ℕ) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : M ≃+ (Fin r → ℤ)) (Z : Prestack k)
      (η : classifyingPoints k (AddMonoidAlgebra k M) ⟶ Z.obj),
      IsClassifyingStack k (AddMonoidAlgebra k M) η ∧
        Prestack.IsPerfectArtinStack (localSystems X Z) := by
  induction r with
  | zero =>
    obtain ⟨η, hη⟩ := exists_isClassifyingStack_point (k := k)
      (H := AddMonoidAlgebra k (Fin 0 → ℤ)) fun R => ⟨fun p q => Units.ext
        (WithConv.ofConv_injective (AddMonoidAlgebra.algHom_ext (fun m => by
          rw [show m = 0 from Subsingleton.elim _ _, ← AddMonoidAlgebra.one_def, map_one, map_one])
          (Subsingleton.elim _ _)))⟩
    exact ⟨_, inferInstance, AddEquiv.refl _, _, η, hη, isPerfectArtinStack_of_iso
      (localSystemsPointIso X).symm (Prestack.isPerfectArtinStack_pointPrestack k)⟩
  | succ r ih =>
    obtain ⟨Z₁, η₁, hη₁, hp₁⟩ := hGm
    obtain ⟨M, _, eM, Z₂, η₂, hη₂, hp₂⟩ := ih
    obtain ⟨e⟩ := exists_affineGroupFunctor_prod_iso k ℤ M
    obtain ⟨η, hη⟩ := exists_isClassifyingStack_prod hη₁ hη₂ e
    exact ⟨ℤ × M, inferInstance,
      (AddEquiv.prodCongr (AddEquiv.refl ℤ) eM).trans
        (Fin.consLinearEquiv ℤ fun _ : Fin (r + 1) => ℤ).toAddEquiv,
      _, η, hη, isPerfectArtinStack_of_iso (localSystemsProdIso X Z₁ Z₂).symm
        (Prestack.isPerfectArtinStack_prod hp₁ hp₂)⟩

/-- **Local systems of a group isomorphic to a split torus form a perfect Artin stack** if those
of the multiplicative group do. -/
theorem isPerfectArtinStack_localSystems_torus [IsAlgClosed k]
    (hGm : ∃ (Z : Prestack k) (η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj),
      IsClassifyingStack k (AddMonoidAlgebra k ℤ) η ∧
        Prestack.IsPerfectArtinStack (localSystems X Z))
    {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η) {r : ℕ}
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) :
    Prestack.IsPerfectArtinStack (localSystems X BG) := by
  obtain ⟨M, _, eM, Z, η', hη', hp⟩ :=
    exists_isPerfectArtinStack_localSystems_splitTorus X hGm r
  exact isPerfectArtinStack_localSystems_of_bialgEquiv X hη hη'
    (e.trans (BialgEquiv.ofBijective (AddMonoidAlgebra.mapDomainBialgHom k eM.symm.toAddMonoidHom)
      ⟨AddMonoidAlgebra.mapDomain_injective eM.symm.injective,
        fun y => ⟨AddMonoidAlgebra.mapDomain eM y, by
          induction y using AddMonoidAlgebra.induction_linear with
          | zero => simp
          | add _ _ h h' => rw [AddMonoidAlgebra.mapDomain_add, map_add, h, h']
          | single a b => simp⟩⟩)) hp

end LanglandsSpectral

end
