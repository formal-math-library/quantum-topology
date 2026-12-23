import Canon.Lemmas.AffineGroup.Torsor.Frame
import Canon.Lemmas.ClassicalLanglands.BunG.Family
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Gram

/-!
# Maps of torsors along a map of groups

A map of a torsor of `Spec H'` into one of `Spec H` that is equivariant along a map of Hopf
algebras `H → H'`.  Over one base such a map identifies the bundles of rows of a comatrix and of
its image.

## Main definitions and results

* `LanglandsSpectral.HomAlong`: these maps, with compositions.
* `LanglandsSpectral.algHom_ext_of_hom`: maps out of the target of a map of torsors are determined
  on the base and on the image.
* `LanglandsSpectral.HomAlong.bijective_mapRows`: the identification of the rows.
* `LanglandsSpectral.HomAlong.existsUnique_extend`: these maps extend along maps of torsors.
-/

noncomputable section

universe u

open TensorProduct Coalgebra RightComodule RightComodule.IsAlgebraCoaction HopfAlgebra

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'}

/-- The image of a comatrix under a map of Hopf algebras is a comatrix. -/
theorem isComatrix_comp (π : H →ₐc[k] H') {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) : FDComod.IsComatrix (k := k) fun i j ↦ π (c i j) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ (CoalgHomClass.counit_comp_apply π (c i j)).trans (hc.2 i j)⟩
  refine (CoalgHomClass.map_comp_comul_apply π (c i j)).symm.trans ?_
  rw [hc.1, map_sum]
  rfl

/-- The image of a self-paired matrix is self-paired. -/
theorem isSelfPairing_comp (π : H →ₐc[k] H') {n : ℕ} {c : Fin n → Fin n → H}
    {σ : Equiv.Perm (Fin n)} (hσ : IsSelfPairing c σ) :
    IsSelfPairing (fun i j ↦ π (c i j)) σ := fun i j ↦ by
  have := congrArg (π : H →ₐ[k] H') (hσ i j)
  simpa [map_sum, apply_ite] using this

/-- A map of torsors along a map of groups over a map of bases. -/
@[ext]
structure HomAlong (π : H →ₐc[k] H') {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
    [Algebra k B'] (ψ : B →ₐ[k] B') (T : AffineTorsor k H B) (T' : AffineTorsor k H' B') where
  /-- The map of functions. -/
  toAlgHom : T.A →ₐ[k] T'.A
  coact_apply : ∀ a, T'.coaction.coact (toAlgHom a) =
    Algebra.TensorProduct.map toAlgHom (π : H →ₐ[k] H') (T.coaction.coact a)
  map_algebraMap : ∀ b, toAlgHom (algebraMap B T.A b) = algebraMap B' T'.A (ψ b)

variable {B B' B'' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  [CommRing B''] [Algebra k B''] {T : AffineTorsor k H B} {T' : AffineTorsor k H B'}

/-- Maps out of the target of a map of torsors are determined on the base and on the image. -/
theorem algHom_ext_of_hom {ψ : B →ₐ[k] B'} (f : AffineTorsor.Hom ψ T T') {C : Type u}
    [CommRing C] [Algebra k C] {u v : T'.A →ₐ[k] C}
    (hb : ∀ b, u (algebraMap B' T'.A b) = v (algebraMap B' T'.A b))
    (hf : u.comp f.toAlgHom = v.comp f.toAlgHom) : u = v := by
  let _ : Algebra B B' := ψ.toAlgebra
  have : IsScalarTower k B B' := .of_algebraMap_eq fun x ↦ (ψ.commutes x).symm
  obtain ⟨e, he, -⟩ := (T.baseChangeHom ψ).existsUnique_extend (χ := AlgHom.id k B') (χ' := ψ)
    (fun _ ↦ rfl) f
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := (e.bijective fun _ ↦ rfl).2 x
  refine DFunLike.congr_fun (f := u.comp e.toAlgHom) (g := v.comp e.toAlgHom)
    (IsAlgebraCoaction.algHom_relTensor_ext (fun b ↦ ?_) fun a ↦ ?_) z
  · have h : e.toAlgHom (b ⊗ₜ[B] (1 : T.A) : B' ⊗[B] T.A) = algebraMap B' T'.A b := by
      have h1 : algebraMap B' (T.baseChange ψ).A b = (b ⊗ₜ[B] (1 : T.A) : B' ⊗[B] T.A) := by
        show algebraMap B' (B' ⊗[B] T.A) b = _
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
      rw [← h1, e.map_algebraMap, AlgHom.id_apply]
    show u (e.toAlgHom _) = v (e.toAlgHom _)
    exact (congrArg u h).trans ((hb b).trans (congrArg v h).symm)
  · have h : e.toAlgHom ((1 : B') ⊗ₜ[B] a : B' ⊗[B] T.A) = f.toAlgHom a := DFunLike.congr_fun he a
    show u (e.toAlgHom _) = v (e.toAlgHom _)
    exact (congrArg u h).trans ((DFunLike.congr_fun hf a).trans (congrArg v h).symm)

namespace HomAlong

/-- A map along a map of groups after a map of torsors. -/
def compHom {ψ : B →ₐ[k] B'} {ψ' : B' →ₐ[k] B''} {T'' : AffineTorsor k H' B''}
    (r : HomAlong π ψ' T' T'') (f : AffineTorsor.Hom ψ T T') {χ : B →ₐ[k] B''}
    (hχ : ∀ b, χ b = ψ' (ψ b)) : HomAlong π χ T T'' where
  toAlgHom := r.toAlgHom.comp f.toAlgHom
  coact_apply a := by
    rw [AlgHom.comp_apply, r.coact_apply, ← AlgHom.toLinearMap_apply f.toAlgHom,
      ← f.isEquivariant.apply a]
    induction T.coaction.coact a using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x h => simp
  map_algebraMap b := by
    rw [AlgHom.comp_apply, f.map_algebraMap, r.map_algebraMap, hχ]

/-- A map of torsors after a map along a map of groups. -/
def homComp {ψ : B →ₐ[k] B'} {ψ' : B' →ₐ[k] B''} {U : AffineTorsor k H' B'}
    {U' : AffineTorsor k H' B''} (f : AffineTorsor.Hom ψ' U U') (r : HomAlong π ψ T U)
    {χ : B →ₐ[k] B''} (hχ : ∀ b, χ b = ψ' (ψ b)) : HomAlong π χ T U' where
  toAlgHom := f.toAlgHom.comp r.toAlgHom
  coact_apply a := by
    rw [AlgHom.comp_apply, ← AlgHom.toLinearMap_apply, ← f.isEquivariant.apply, r.coact_apply]
    induction T.coaction.coact a using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x h => simp
  map_algebraMap b := by
    rw [AlgHom.comp_apply, r.map_algebraMap, f.map_algebraMap, hχ]

/-- The algebra map of a composite with a map of torsors. -/
@[simp]
theorem compHom_toAlgHom {ψ : B →ₐ[k] B'} {ψ' : B' →ₐ[k] B''} {T'' : AffineTorsor k H' B''}
    (r : HomAlong π ψ' T' T'') (f : AffineTorsor.Hom ψ T T') {χ : B →ₐ[k] B''}
    (hχ : ∀ b, χ b = ψ' (ψ b)) : (r.compHom f hχ).toAlgHom = r.toAlgHom.comp f.toAlgHom :=
  rfl

/-- The algebra map of a map of torsors after a map along. -/
@[simp]
theorem homComp_toAlgHom {ψ : B →ₐ[k] B'} {ψ' : B' →ₐ[k] B''} {U : AffineTorsor k H' B'}
    {U' : AffineTorsor k H' B''} (f : AffineTorsor.Hom ψ' U U') (r : HomAlong π ψ T U)
    {χ : B →ₐ[k] B''} (hχ : ∀ b, χ b = ψ' (ψ b)) :
    (r.homComp f hχ).toAlgHom = f.toAlgHom.comp r.toAlgHom :=
  rfl

variable {n : ℕ} {c : Fin n → Fin n → H}

/-- A map along a map of groups carries rows to rows of the image comatrix. -/
theorem comp_mem_rows {ψ : B →ₐ[k] B'} {U : AffineTorsor k H' B'} (r : HomAlong π ψ T U)
    {v : Fin n → T.A} (hv : v ∈ T.rows c) :
    r.toAlgHom ∘ v ∈ U.rows fun i j ↦ π (c i j) := by
  refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_
  rw [Function.comp_apply, r.coact_apply,
    (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 hv j, map_sum]
  rfl

variable {U : AffineTorsor k H' B} (r : HomAlong π (AlgHom.id k B) T U)

/-- The map of rows over one base. -/
def mapRows : T.rows c →ₗ[B] U.rows fun i j ↦ π (c i j) where
  toFun v := ⟨r.toAlgHom ∘ v, r.comp_mem_rows v.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add r.toAlgHom _ _)
  map_smul' b v := Subtype.ext (funext fun j ↦ by
    simp [Algebra.smul_def, r.map_algebraMap])

/-- Rows are mapped entry by entry. -/
@[simp]
theorem mapRows_apply (v : T.rows c) (j : Fin n) :
    (r.mapRows v : Fin n → U.A) j = r.toAlgHom ((v : Fin n → T.A) j) :=
  rfl

/-- The map of functions over the base. -/
def toBaseAlgHom : T.A →ₐ[B] U.A :=
  { r.toAlgHom.toRingHom with commutes' := r.map_algebraMap }

/-- A map along a map of groups over one base identifies the rows. -/
theorem bijective_mapRows (hc : FDComod.IsComatrix (k := k) c) :
    Function.Bijective (r.mapRows (c := c)) := by
  classical
  have := U.isTorsor.faithfullyFlat
  let E := T.rows c
  let rT : T.A ⊗[B] E →ₗ[B] U.A ⊗[B] E := r.toBaseAlgHom.toLinearMap.rTensor E
  have hrT : ∀ (a : T.A) z, rT (a • z) = r.toAlgHom a • rT z := fun a z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [smul_add, map_add, hu, hv]
    | tmul b v => simp [rT, toBaseAlgHom, TensorProduct.smul_tmul']
  let Φ : U.A ⊗[B] E →ₗ[U.A] Fin n → U.A := LinearMap.liftBaseChange U.A
    ((U.rows fun i j ↦ π (c i j)).subtype ∘ₗ r.mapRows)
  have hΦ : ∀ a (v : E), Φ (a ⊗ₜ v) = a • (r.toAlgHom ∘ (v : Fin n → T.A)) := fun a v ↦
    LinearMap.liftBaseChange_tmul ..
  let R : T.A ⊗[B] E →ₗ[T.A] Fin n → T.A := T.isTorsor.rowsMap c
  have hR : ∀ a (v : E), R (a ⊗ₜ v) = a • (v : Fin n → T.A) := T.isTorsor.rowsMap_tmul
  have hΦr : ∀ z : T.A ⊗[B] E, Φ (rT z) = r.toAlgHom ∘ R z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => funext j; simp
    | add u v hu hv => funext j; simp [hu, hv]
    | tmul a v =>
      funext j
      rw [hR, show rT (a ⊗ₜ v) = r.toAlgHom a ⊗ₜ v from rfl, hΦ]
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul]
  let eT := LinearEquiv.ofBijective R (T.isTorsor.bijective_rowsMap hc)
  let W : Fin n → T.A ⊗[B] E := fun i ↦ eT.symm (Pi.single i 1)
  have hΦbij : Function.Bijective Φ := by
    let Ψ : (Fin n → U.A) →ₗ[U.A] U.A ⊗[B] E := Fintype.linearCombination U.A fun i ↦ rT (W i)
    refine Function.bijective_iff_has_inverse.2 ⟨Ψ, fun z ↦ ?_, fun w ↦ ?_⟩
    · induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => rw [map_add, map_add, hu, hv]
      | tmul a v =>
        have hv : ∑ i, (v : Fin n → T.A) i • W i = (1 : T.A) ⊗ₜ[B] v := by
          refine eT.injective ?_
          rw [map_sum]
          simp only [map_smul, W, LinearEquiv.apply_symm_apply]
          rw [show eT ((1 : T.A) ⊗ₜ[B] v) = (1 : T.A) • (v : Fin n → T.A) from hR 1 v, one_smul]
          funext j
          simp [Pi.single_apply]
        rw [hΦ, map_smul, Fintype.linearCombination_apply]
        simp only [Function.comp_apply, ← hrT, ← map_sum, hv]
        simp [rT, TensorProduct.smul_tmul', toBaseAlgHom]
    · rw [Fintype.linearCombination_apply, map_sum]
      simp only [map_smul, hΦr, W]
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply]
      simp only [show ∀ i, R (eT.symm (Pi.single i 1)) = Pi.single i 1 from
        fun i ↦ eT.apply_symm_apply _, Pi.single_apply]
      simp
  have hfac : Φ.restrictScalars B = (U.isTorsor.rowsMap (fun i j ↦ π (c i j))).restrictScalars B ∘ₗ
      r.mapRows.lTensor U.A :=
    TensorProduct.ext' fun a v ↦ (hΦ a v).trans (U.isTorsor.rowsMap_tmul a (r.mapRows v)).symm
  have hb := U.isTorsor.bijective_rowsMap (isComatrix_comp π hc)
  have hl : Function.Bijective ((r.mapRows (c := c)).lTensor U.A) := by
    refine (Function.Bijective.of_comp_iff' hb _).1 ?_
    have := hΦbij
    rw [show ⇑Φ = ⇑(Φ.restrictScalars B) from rfl, hfac] at this
    exact this
  exact ⟨(Module.FaithfullyFlat.lTensor_injective_iff_injective (R := B) (M := U.A) _).1 hl.1,
    (Module.FaithfullyFlat.lTensor_surjective_iff_surjective (R := B) (M := U.A) _).1 hl.2⟩

/-- Maps along a map of groups extend uniquely along maps of torsors. -/
theorem existsUnique_extend {ψ : B →ₐ[k] B'} (f : AffineTorsor.Hom ψ T T') {χ : B' →ₐ[k] B''}
    {χ' : B →ₐ[k] B''} (hχ : ∀ b, χ' b = χ (ψ b)) {U : AffineTorsor k H' B''}
    (g : HomAlong π χ' T U) :
    ∃! e : HomAlong π χ T' U, e.toAlgHom.comp f.toAlgHom = g.toAlgHom := by
  let _ : Algebra B B' := ψ.toAlgebra
  have : IsScalarTower k B B' := .of_algebraMap_eq fun x ↦ (ψ.commutes x).symm
  let _ : Algebra B U.A := ((algebraMap B'' U.A).comp χ'.toRingHom).toAlgebra
  let l : B' →ₐ[B] U.A :=
    { ((algebraMap B'' U.A).comp χ.toRingHom) with
      commutes' := fun b ↦ (congrArg (algebraMap B'' U.A) (hχ b)).symm }
  let rr : T.A →ₐ[B] U.A := { g.toAlgHom.toRingHom with commutes' := g.map_algebraMap }
  let L : B' ⊗[B] T.A →ₐ[B] U.A := Algebra.TensorProduct.lift l rr fun _ _ ↦ Commute.all _ _
  have : IsScalarTower k B U.A := .of_algebraMap_eq fun x ↦ by
    show algebraMap k U.A x = algebraMap B'' U.A (χ' (algebraMap k B x))
    rw [χ'.commutes, ← IsScalarTower.algebraMap_apply k B'' U.A]
  obtain ⟨e₀, he₀, -⟩ := (T.baseChangeHom ψ).existsUnique_extend (χ := AlgHom.id k B') (χ' := ψ)
    (fun _ ↦ rfl) f
  let j := e₀.inv fun _ ↦ rfl
  let e : T'.A →ₐ[k] U.A := (L.restrictScalars k).comp j.toAlgHom
  have heb : ∀ b, e (algebraMap B' T'.A b) = algebraMap B'' U.A (χ b) := fun b ↦ by
    show L (j.toAlgHom (algebraMap B' T'.A b)) = _
    rw [j.map_algebraMap]
    show L (algebraMap B' (B' ⊗[B] T.A) b) = _
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
      show L (b ⊗ₜ[B] (1 : T.A)) = l b * rr 1 from Algebra.TensorProduct.lift_tmul .., map_one,
      mul_one]
    rfl
  have hef : e.comp f.toAlgHom = g.toAlgHom := AlgHom.ext fun a ↦ by
    show L (j.toAlgHom (f.toAlgHom a)) = _
    have h : e₀.toAlgHom ((1 : B') ⊗ₜ[B] a : B' ⊗[B] T.A) = f.toAlgHom a :=
      DFunLike.congr_fun he₀ a
    rw [← h]
    refine (congrArg L (AffineTorsor.Hom.inv_apply_apply (fun _ ↦ rfl) e₀ _)).trans ?_
    show L ((1 : B') ⊗ₜ[B] a) = _
    rw [show L ((1 : B') ⊗ₜ[B] a) = l 1 * rr a from Algebra.TensorProduct.lift_tmul .., map_one,
      one_mul]
    rfl
  refine ⟨⟨e, fun x ↦ ?_, heb⟩, hef, fun e' he' ↦ HomAlong.ext (algHom_ext_of_hom f
    (fun b ↦ (e'.map_algebraMap b).trans (heb b).symm) (he'.trans hef.symm))⟩
  refine DFunLike.congr_fun (f := U.isAlgebraCoaction.algHom.comp e)
    (g := (Algebra.TensorProduct.map e (π : H →ₐ[k] H')).comp T'.isAlgebraCoaction.algHom)
    (algHom_ext_of_hom f (fun b ↦ ?_) (AlgHom.ext fun a ↦ ?_)) x
  · simp only [AlgHom.comp_apply, RightComodule.IsAlgebraCoaction.algHom_apply, heb]
    rw [RightComodule.mem_invariants.mp (U.isTorsor.isInvariantOver (χ b)),
      RightComodule.mem_invariants.mp (T'.isTorsor.isInvariantOver b)]
    simp [heb]
  · simp only [AlgHom.comp_apply, RightComodule.IsAlgebraCoaction.algHom_apply]
    rw [show e (f.toAlgHom a) = g.toAlgHom a from DFunLike.congr_fun hef a, g.coact_apply,
      ← AlgHom.toLinearMap_apply f.toAlgHom, ← f.isEquivariant.apply a]
    induction T.coaction.coact a using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul y h => simp [show e (f.toAlgHom y) = g.toAlgHom y from DFunLike.congr_fun hef y]

end HomAlong

end LanglandsSpectral
