import Canon.Lemmas.AffineGroup.Cohomological.Localization
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Along

/-!
# The shear of a reduction

A reduction of a torsor to a subgroup trivialises the torsor, so its functions embed faithfully
flatly in those of the reduction times the group, and functions of the group that are constant on
the subgroup give functions on the torsor.

## Main results

* `LanglandsSpectral.HomAlong.shearHom`, `LanglandsSpectral.HomAlong.faithfullyFlat_shearHom`
* `LanglandsSpectral.HomAlong.exists_shearHom_eq`: functions constant on the subgroup descend.
-/

noncomputable section

universe u

open TensorProduct Coalgebra WithConv RightComodule RightComodule.IsAlgebraCoaction HopfAlgebra

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'}

/-- A finite-dimensional stable subspace has a basis with a comatrix of coefficients. -/
theorem exists_basis_comatrix_of_isStable {V : Submodule k H} [Module.Finite k V]
    (hV : (RightComodule.self k H).IsStable V) :
    ∃ (b : Module.Basis (Fin (Module.finrank k V)) k V)
      (d : Fin (Module.finrank k V) → Fin (Module.finrank k V) → H),
      FDComod.IsComatrix (k := k) d ∧
        ∀ j, comul (R := k) (b j : H) = ∑ i, (b i : H) ⊗ₜ[k] d i j := by
  classical
  let b := Module.finBasis k V
  choose y hy using fun j ↦ hV _ (b j).2
  let d : Fin (Module.finrank k V) → Fin (Module.finrank k V) → H := fun i j ↦
    TensorProduct.equivFinsuppOfBasisLeft b (y j) i
  have hd : ∀ j, comul (R := k) (b j : H) = ∑ i, (b i : H) ⊗ₜ[k] d i j := fun j ↦ by
    have h := (TensorProduct.equivFinsuppOfBasisLeft (N := H) b).symm_apply_apply (y j)
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    refine (show comul (R := k) (b j : H) = V.subtype.rTensor H (y j) from (hy j).symm).trans ?_
    rw [← h, map_sum]
    rfl
  have hsep : ∀ {N : Type u} [AddCommGroup N] [Module k N]
      (a a' : Fin (Module.finrank k V) → N),
      ∑ i, (b i : H) ⊗ₜ[k] a i = ∑ i, (b i : H) ⊗ₜ[k] a' i → a = a' := by
    intro N _ _ a a' haa
    have hw : ∑ i, b i ⊗ₜ[k] a i = ∑ i, b i ⊗ₜ[k] a' i := by
      refine Module.Flat.rTensor_preserves_injective_linearMap (M := N) V.subtype
        Subtype.val_injective ?_
      simpa [map_sum] using haa
    funext l
    simpa [map_sum, Finsupp.single_apply] using congrArg
      (fun z ↦ TensorProduct.equivFinsuppOfBasisLeft b z l) hw
  refine ⟨b, d, ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, hd⟩
  · refine congrFun (hsep (fun i ↦ comul (R := k) (d i j)) (fun i ↦ ∑ s, d i s ⊗ₜ d s j) ?_) i
    have h := Coalgebra.coassoc_apply (R := k) (b j : H)
    rw [hd] at h
    simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, hd, tmul_sum, sum_tmul,
      TensorProduct.assoc_tmul] at h ⊢
    rw [← h, Finset.sum_comm]
  · refine congrFun (hsep (fun i ↦ counit (R := k) (d i j))
      (fun i ↦ if i = j then (1 : k) else 0) ?_) i
    have h := Coalgebra.lTensor_counit_comul (R := k) (b j : H)
    rw [hd] at h
    simp only [map_sum, LinearMap.lTensor_tmul] at h
    rw [h]
    simp [tmul_ite]

namespace HomAlong

variable {B : Type u} [CommRing B] [Algebra k B] {T : AffineTorsor k H B}
  {U : AffineTorsor k H' B} (r : HomAlong π (AlgHom.id k B) T U)

/-- The functions of a torsor on a reduction times the group. -/
def shearHom : T.A →ₐ[k] U.A ⊗[k] H :=
  (Algebra.TensorProduct.map r.toAlgHom (AlgHom.id k H)).comp T.isAlgebraCoaction.algHom

/-- The value of the shear. -/
theorem shearHom_apply (a : T.A) :
    r.shearHom a = r.toAlgHom.toLinearMap.rTensor H (T.coaction.coact a) := by
  rw [shearHom, AlgHom.comp_apply, RightComodule.IsAlgebraCoaction.algHom_apply]
  rfl

/-- The shear of a reduction over the base. -/
def relShearHom : U.A ⊗[B] T.A →ₐ[B] U.A ⊗[k] H :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    { r.shearHom.toRingHom with
      commutes' := fun b ↦ by
        show r.shearHom (algebraMap B T.A b) = algebraMap B (U.A ⊗[k] H) b
        rw [shearHom_apply, RightComodule.mem_invariants.mp (T.isTorsor.isInvariantOver b),
          LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, r.map_algebraMap, AlgHom.id_apply,
          Algebra.TensorProduct.algebraMap_apply] }
    fun _ _ ↦ Commute.all _ _

/-- The value of the shear on pure tensors. -/
theorem relShearHom_tmul (u : U.A) (t : T.A) :
    r.relShearHom (u ⊗ₜ t) = (u ⊗ₜ 1) * r.shearHom t :=
  Algebra.TensorProduct.lift_tmul ..

/-- The shear of a reduction is an isomorphism. -/
theorem bijective_relShearHom : Function.Bijective r.relShearHom := by
  let x : U.A →ₐ[k] U.A ⊗[B] T.A :=
    (Algebra.TensorProduct.includeLeft (S := B)).restrictScalars k
  let y : T.A →ₐ[k] U.A ⊗[B] T.A :=
    (Algebra.TensorProduct.includeRight (R := B) (A := U.A)).restrictScalars k
  have hxy : ∀ b, (x.comp r.toAlgHom) (algebraMap B T.A b) = y (algebraMap B T.A b) := fun b ↦ by
    simp [x, y, r.map_algebraMap, Algebra.TensorProduct.algebraMap_apply]
  let g := T.isTorsor.translation (x.comp r.toAlgHom) y hxy
  have hg : T.isAlgebraCoaction.act (x.comp r.toAlgHom) g = y := T.isTorsor.act_translation _ _ hxy
  let L := r.relShearHom.restrictScalars k
  let Ψ : U.A ⊗[k] H →ₐ[k] U.A ⊗[B] T.A :=
    Algebra.TensorProduct.lift x g.ofConv fun _ _ ↦ Commute.all _ _
  have hLx : L.comp x = Algebra.TensorProduct.includeLeft := AlgHom.ext fun u ↦ by
    simp [L, x, relShearHom_tmul]
  have hLy : L.comp y = r.shearHom := AlgHom.ext fun t ↦ by
    simp [L, y, relShearHom_tmul, ← Algebra.TensorProduct.one_def]
  have hΨ : Ψ.comp r.shearHom = y := AlgHom.ext fun t ↦ by
    rw [AlgHom.comp_apply, shearHom_apply]
    conv_rhs => rw [← hg, T.isAlgebraCoaction.act_apply]
    induction T.coaction.coact t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a h => simp [Ψ]
  have hLg : L.comp g.ofConv = Algebra.TensorProduct.includeRight := by
    refine congrArg WithConv.ofConv
      (a₁ := toConv (L.comp g.ofConv)) (a₂ := toConv Algebra.TensorProduct.includeRight) ?_
    refine (T.isTorsor.existsUnique_act_eq ((L.comp x).comp r.toAlgHom) (L.comp y) fun b ↦
      congrArg L (hxy b)).unique ?_ ?_
    · rw [AlgHom.comp_assoc, ← T.isAlgebraCoaction.comp_act, hg]
    · refine AlgHom.ext fun t ↦ ?_
      rw [T.isAlgebraCoaction.act_apply, hLx, hLy, shearHom_apply]
      induction T.coaction.coact t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a h => simp
  have h₁ : Ψ.comp L = AlgHom.id k _ := by
    refine IsAlgebraCoaction.algHom_relTensor_ext (fun u ↦ ?_) fun t ↦ ?_
    · show Ψ (L (x u)) = x u
      rw [show L (x u) = u ⊗ₜ 1 from DFunLike.congr_fun hLx u]
      simp [Ψ]
    · show Ψ (L (y t)) = y t
      rw [show L (y t) = r.shearHom t from DFunLike.congr_fun hLy t]
      exact DFunLike.congr_fun hΨ t
  have h₂ : L.comp Ψ = AlgHom.id k _ := by
    refine Algebra.TensorProduct.ext ?_ ?_
    · refine AlgHom.ext fun u ↦ ?_
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, AlgHom.id_apply,
        Ψ, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      exact DFunLike.congr_fun hLx u
    · refine AlgHom.ext fun h ↦ ?_
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Ψ,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul, map_one,
        one_mul, AlgHom.id_apply]
      exact DFunLike.congr_fun hLg h
  exact Function.bijective_iff_has_inverse.mpr
    ⟨Ψ, DFunLike.congr_fun h₁, DFunLike.congr_fun h₂⟩

/-- The functions of a torsor embed faithfully flatly in those of a reduction times the group. -/
theorem faithfullyFlat_shearHom : r.shearHom.toRingHom.FaithfullyFlat := by
  have := U.isTorsor.faithfullyFlat
  have h₁ : (Algebra.TensorProduct.includeRight :
      T.A →ₐ[B] U.A ⊗[B] T.A).toRingHom.FaithfullyFlat := by
    let _ : Algebra T.A (U.A ⊗[B] T.A) := Algebra.TensorProduct.rightAlgebra
    have : Module.FaithfullyFlat T.A (U.A ⊗[B] T.A) :=
      Module.FaithfullyFlat.of_linearEquiv T.A (T.A ⊗[B] U.A)
        { __ := (Algebra.TensorProduct.comm B U.A T.A).toAddEquiv
          map_smul' := fun a z ↦ by
            induction z using TensorProduct.induction_on with
            | zero => simp
            | add u v hu hv => simp_all [smul_add]
            | tmul u t => simp [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
                RingHom.algebraMap_toAlgebra] }
    exact RingHom.faithfullyFlat_algebraMap_iff.2 this
  have h₂ := RingHom.FaithfullyFlat.stableUnderComposition _ _ h₁
    (RingHom.FaithfullyFlat.of_bijective (f := r.relShearHom.toRingHom) r.bijective_relShearHom)
  convert h₂ using 1
  refine RingHom.ext fun t ↦ ?_
  show r.shearHom t = r.relShearHom (1 ⊗ₜ t)
  rw [relShearHom_tmul, ← Algebra.TensorProduct.one_def, one_mul]

/-- The shear is injective. -/
theorem injective_shearHom : Function.Injective r.shearHom :=
  r.faithfullyFlat_shearHom.injective

/-- Functions of the group that are constant on the subgroup descend to the torsor. -/
theorem exists_shearHom_eq (Q : Subalgebra k H)
    (hQ : (RightComodule.self k H).IsStable (Subalgebra.toSubmodule Q))
    (hπ : ∀ x ∈ Q, π x = algebraMap k H' (counit (R := k) x)) :
    ∃ ψ : Q →ₐ[k] T.A, ∀ x : Q, r.shearHom (ψ x) = (1 : U.A) ⊗ₜ[k] (x : H) := by
  classical
  have key : ∀ x : Q, ∃ a, r.shearHom a = (1 : U.A) ⊗ₜ[k] (x : H) := fun x ↦ by
    obtain ⟨W, hxW, hWfin, hW⟩ := (RightComodule.self k H).exists_finite_stable (x : H)
    let V := W ⊓ Subalgebra.toSubmodule Q
    have : Module.Finite k V := Submodule.finiteDimensional_of_le (inf_le_left (a := W))
    obtain ⟨b, d, hd, hbd⟩ := exists_basis_comatrix_of_isStable (hW.inf hQ)
    have hrow : (fun j ↦ algebraMap k U.A (counit (R := k) (b j : H))) ∈
        U.rows fun i j ↦ π (d i j) := by
      refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_
      have h0 := congrArg (fun z ↦ TensorProduct.lid k H'
        ((counit (R := k) (A := H)).rTensor H'
          (Algebra.TensorProduct.map (AlgHom.id k H) (π : H →ₐ[k] H') z))) (hbd j)
      simp only [map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul] at h0
      have hnat : ∀ z : H ⊗[k] H, TensorProduct.lid k H' ((counit (R := k) (A := H)).rTensor H'
          (Algebra.TensorProduct.map (AlgHom.id k H) (π : H →ₐ[k] H') z)) =
          π (TensorProduct.lid k H ((counit (R := k) (A := H)).rTensor H z)) := fun z ↦ by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul a c => simp
      rw [hnat, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul,
        hπ _ (b j).2.2] at h0
      rw [Algebra.algebraMap_eq_smul_one, map_smul, U.isAlgebraCoaction.coact_one,
        Algebra.TensorProduct.one_def, ← TensorProduct.tmul_smul, ← Algebra.algebraMap_eq_smul_one,
        h0, tmul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [tmul_smul, smul_tmul', Algebra.algebraMap_eq_smul_one]
        rfl
    obtain ⟨v, hv⟩ := (r.bijective_mapRows hd).2 ⟨_, hrow⟩
    have hb : ∀ j, r.shearHom ((v : _ → T.A) j) = (1 : U.A) ⊗ₜ[k] (b j : H) := fun j ↦ by
      rw [shearHom_apply, (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 v.2 j,
        map_sum, show (b j : H) = ∑ i, counit (R := k) (b i : H) • d i j by
          have h := congrArg (TensorProduct.lid k H)
            (Coalgebra.rTensor_counit_comul (R := k) (b j : H))
          rw [hbd, map_sum, map_sum, TensorProduct.lid_tmul, one_smul] at h
          simpa using h.symm, tmul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, ← r.mapRows_apply, hv, tmul_smul,
        smul_tmul', ← Algebra.algebraMap_eq_smul_one]
    refine ⟨∑ j, b.repr ⟨x, hxW, x.2⟩ j • (v : _ → T.A) j, ?_⟩
    simp only [map_sum, map_smul, hb, ← tmul_smul, ← tmul_sum]
    congr 1
    have h := congrArg V.subtype (b.sum_repr ⟨(x : H), hxW, x.2⟩)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at h
    exact h
  choose a ha using key
  let f : Q →ₐ[k] U.A ⊗[k] H := Algebra.TensorProduct.includeRight.comp Q.val
  have hinj := r.injective_shearHom
  refine ⟨{
    toFun := a
    map_one' := hinj (by rw [ha, map_one]; rfl)
    map_mul' := fun x y ↦ hinj (by rw [ha, map_mul, ha, ha]; simp)
    map_zero' := hinj (by rw [ha, map_zero]; simp)
    map_add' := fun x y ↦ hinj (by rw [ha, map_add, ha, ha, ← tmul_add]; rfl)
    commutes' := fun l ↦ hinj (by rw [ha, AlgHom.commutes]; exact f.commutes l) }, ha⟩

end HomAlong

end LanglandsSpectral
