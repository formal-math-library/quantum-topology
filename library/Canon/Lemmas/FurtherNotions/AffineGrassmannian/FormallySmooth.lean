import Canon.Lemmas.AffineGroup.TorsorLifting.Lift
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.OfAlgebra
import Canon.Lemmas.FurtherNotions.LoopTests.EtaleLoops

/-!
# The affine Grassmannian is formally smooth

A torsor under a smooth linearly reductive group on the disc over `R₀` lifts to the disc over a
nilpotent thickening `R` of `R₀`, and so does its trivialisation on the punctured disc.

See more: X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Corollary 1.3.9.

## Main results

* `AlgebraicGeometry.torsorGrassmannian_map_surjective`: points lift along nilpotent thickenings.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory WithConv HopfAlgebra RightComodule
open scoped MonObj PowerSeries TensorProduct

namespace AlgebraicGeometry

/-- An equivariant map of the algebras of two torsors commutes with the actions. -/
theorem SchemeTorsor.IsModel.act_comp_of_isEquivariant {k H S S' A A' : Type u} [CommRing k]
    [CommRing H] [HopfAlgebra k H] [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
    [CommRing A] [Algebra k A] [Algebra S A] [IsScalarTower k S A]
    [CommRing A'] [Algebra k A'] [Algebra S' A'] [IsScalarTower k S' A']
    {ρ : RightComodule k H A} {hρ : ρ.IsAlgebraCoaction} {ρ' : RightComodule k H A'}
    {hρ' : ρ'.IsAlgebraCoaction}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) ((Spec (.of S)).asOver (Spec (.of k)))}
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      ((Spec (.of S')).asOver (Spec (.of k)))}
    {e : P.tot ≅ (Spec (.of A)).asOver (Spec (.of k))}
    {e' : Q.tot ≅ (Spec (.of A')).asOver (Spec (.of k))} (h : IsModel P hρ e)
    (h' : IsModel Q hρ' e') (f : A' →ₐ[k] A) (hf : ρ'.IsEquivariant ρ f.toLinearMap) :
    P.act ≫ e.hom ≫ algHomEquivSpec f ≫ e'.inv =
      lift (fst _ _ ≫ e.hom ≫ algHomEquivSpec f ≫ e'.inv) (snd _ _) ≫ Q.act := by
  have : IsIso (lift (fst ((Spec (.of A)).asOver (Spec (.of k)))
      ((Spec (.of H)).asOver (Spec (.of k))) ≫ e.inv) (snd _ _)) :=
    ⟨lift (fst _ _ ≫ e.hom) (snd _ _),
      by apply CartesianMonoidalCategory.hom_ext <;> simp,
      by apply CartesianMonoidalCategory.hom_ext <;> simp⟩
  rw [← cancel_epi ((specTensorIso A H).hom ≫ lift (fst _ _ ≫ e.inv) (snd _ _)),
    ← Category.assoc _ P.act, Category.assoc (specTensorIso A H).hom
      (lift (fst _ _ ≫ e.inv) (snd _ _)) P.act, h.act_eq]
  simp only [Category.assoc, comp_lift_assoc, lift_fst_assoc, lift_snd,
    specTensorIso_hom_fst_assoc, Iso.inv_hom_id_assoc, specTensorIso_hom_snd]
  rw [← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc]
  refine Eq.trans ?_ (h'.lift_act
    ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H).comp f)
    (toConv Algebra.TensorProduct.includeRight)).symm
  rw [← hρ'.act_comp_of_isEquivariant hρ hf, ← RightComodule.IsAlgebraCoaction.algHom_eq_act]

/-- The map of Laurent series given by a map with nilpotent kernel has nilpotent kernel. -/
theorem isNilpotent_ker_mapCoeff {k R S : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] {φ : R →ₐ[k] S} (h : IsNilpotent (RingHom.ker φ.toRingHom)) :
    IsNilpotent (RingHom.ker (LaurentSeries.mapCoeffAlgHom φ).toRingHom) := by
  obtain ⟨n, hn⟩ := h
  have key : ∀ m, ∀ f ∈ RingHom.ker (LaurentSeries.mapCoeffAlgHom φ).toRingHom ^ m, ∀ i,
      f.coeff i ∈ RingHom.ker φ.toRingHom ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      intro f hf
      rw [pow_succ] at hf ⊢
      refine Submodule.mul_induction_on hf (fun a ha b hb i => ?_) fun a b ha hb i => ?_
      · rw [HahnSeries.coeff_mul]
        exact sum_mem fun p _ => Ideal.mul_mem_mul (ih a ha _)
          (congrArg (fun u : LaurentSeries S => u.coeff p.2) hb)
      · rw [HahnSeries.coeff_add]
        exact add_mem (ha i) (hb i)
  refine ⟨n, eq_bot_iff.2 fun f hf => HahnSeries.ext (funext fun i => ?_)⟩
  have h := key n f hf i
  rwa [hn] at h

/-- The map of Laurent series given by a surjective map is surjective. -/
theorem mapCoeff_surjective {k R S : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] {φ : R →ₐ[k] S} (hφ : Function.Surjective φ) :
    Function.Surjective (LaurentSeries.mapCoeffAlgHom φ) := fun f => by
  classical
  choose g hg using hφ
  refine ⟨⟨fun i => if f.coeff i = 0 then 0 else g (f.coeff i), f.isPWO_support.mono fun i hi h0 =>
    hi (if_pos h0)⟩, HahnSeries.ext (funext fun i => ?_)⟩
  change φ (if f.coeff i = 0 then 0 else g (f.coeff i)) = f.coeff i
  split_ifs with h0
  · rw [map_zero, h0]
  · exact hg _

/-- **The affine Grassmannian of a smooth linearly reductive group is formally smooth.** -/
theorem torsorGrassmannian_map_surjective {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.Smooth k H] {ν : H →ₗ[k] k} (hν : IsNormalizedIntegral ν) {R R₀ : CommAlgCat.{u} k}
    (φ : R ⟶ R₀) (hφ : Function.Surjective φ.hom)
    (hn : IsNilpotent (RingHom.ker φ.hom.toRingHom)) :
    Function.Surjective ((torsorGrassmannian
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).map φ) := by
  intro c₀
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c₀
  let m : (R : Type u)⟦X⟧ →ₐ[k] (R₀ : Type u)⟦X⟧ := PowerSeries.mapAlgHom φ.hom
  let l : LaurentSeries R →ₐ[k] LaurentSeries R₀ := LaurentSeries.mapCoeffAlgHom φ.hom
  have hl : Function.Surjective l := mapCoeff_surjective hφ
  obtain ⟨A, _, _, _, _, ρ, hρ, e, h⟩ :=
    SchemeTorsor.exists_isModel (S := (R₀ : Type u)⟦X⟧) a.torsor
  obtain ⟨A', _, _, _, _, ρ', hρ', f, hT, -, hf, hfb, -⟩ := h.isTorsor.exists_lift hν m
    (PowerSeries.map_surjective _ hφ) (FurtherNotions.LoopTests.isNilpotent_ker_map hn)
  have := hT.smooth
  let x₀ : A →ₐ[k] LaurentSeries R₀ := algHomEquivSpec.symm (a.triv ≫ e.hom)
  have hx₀ : algHomEquivSpec x₀ ≫ e.inv = a.triv :=
    (congrArg (· ≫ e.inv) (algHomEquivSpec.apply_symm_apply _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (a.triv ≫ ·) e.hom_inv_id).trans (Category.comp_id _)))
  have hx₀' : x₀.comp (IsScalarTower.toAlgHom k (R₀ : Type u)⟦X⟧ A) =
      LaurentSeries.ofPowerSeriesAlgHom k R₀ := by
    refine algHomEquivSpec.injective ((algHomEquivSpec_comp _ _).trans ?_)
    rw [← h.inv_proj]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.torsor.proj) hx₀).trans ?_)
    exact a.triv_proj
  let _ : Algebra (R : Type u)⟦X⟧ (LaurentSeries R₀) :=
    (l.toRingHom.comp (algebraMap (R : Type u)⟦X⟧ (LaurentSeries R))).toAlgebra
  let l' : LaurentSeries R →ₐ[(R : Type u)⟦X⟧] LaurentSeries R₀ :=
    { l with commutes' := fun _ => rfl }
  let y₀ : A' →ₐ[(R : Type u)⟦X⟧] LaurentSeries R₀ :=
    { x₀.comp f with
      commutes' := fun s => (congrArg x₀ (hfb s)).trans ((DFunLike.congr_fun hx₀' (m s)).trans
        (DFunLike.congr_fun (ofPowerSeriesAlgHom_mapAlgHom k φ) s).symm) }
  let x : A' →ₐ[(R : Type u)⟦X⟧] LaurentSeries R := Algebra.FormallySmooth.liftOfSurjective y₀ l' hl
    (isNilpotent_ker_mapCoeff hn)
  have hx : l.comp (x.restrictScalars k) = x₀.comp f := AlgHom.ext fun b =>
    Algebra.FormallySmooth.liftOfSurjective_apply y₀ l' hl (isNilpotent_ker_mapCoeff hn) b
  let b : TrivialisedTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (puncturedDiscInclusion k R) :=
    { torsor := SchemeTorsor.ofAlgebra hρ' hT
      triv := algHomEquivSpec (x.restrictScalars k)
      triv_proj := (algHomEquivSpec_comp _ _).symm.trans
        (congrArg algHomEquivSpec (AlgHom.ext x.commutes)) }
  let q : a.torsor.tot ⟶ b.torsor.tot := e.hom ≫ algHomEquivSpec f ≫ 𝟙 _
  have hact : a.torsor.act ≫ q = lift (fst _ _ ≫ q) (snd _ _) ≫ b.torsor.act :=
    h.act_comp_of_isEquivariant (SchemeTorsor.isModel_ofAlgebra hρ' hT) f hf
  have hproj : q ≫ b.torsor.proj = a.torsor.proj ≫ discOverMap φ := by
    have hp : a.torsor.proj = e.hom ≫ algHomEquivSpec (IsScalarTower.toAlgHom k _ A) :=
      (e.hom_inv_id_assoc _).symm.trans (congrArg (e.hom ≫ ·) h.inv_proj)
    refine Eq.trans ?_ ((congrArg (· ≫ discOverMap φ) hp).trans (Category.assoc _ _ _)).symm
    refine (Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) ?_)
    refine (congrArg (· ≫ b.torsor.proj) (Category.comp_id _)).trans ?_
    exact (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec
      (AlgHom.ext hfb)).trans (algHomEquivSpec_comp _ m))
  have htriv : a.triv ≫ q = puncturedDiscOverMap φ ≫ b.triv := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg₂ (· ≫ ·)
      (algHomEquivSpec.apply_symm_apply (a.triv ≫ e.hom)).symm (Category.comp_id _)).trans ?_)
    exact (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec hx.symm).trans
      (algHomEquivSpec_comp l _))
  exact ⟨b.toClass, (TrivialisedTorsor.toClass_eq_pullback (a := b) (b := a)
    (puncturedDiscOverMap_comp φ) q (SchemeTorsor.isPullback_of_equivariant q hproj hact) hact
      htriv).symm⟩

end AlgebraicGeometry
