import Canon.Lemmas.ClassicalLanglands.BunG.Frames.RowsBaseChange
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.RowLifts

/-!
# Rows over a split square-zero extension of the parameters

Let `R'` be the extension of `R` by a module `V`, split by `ι`, and `E` the base change along `ι`
of a torsor `T` on a chart.  The rows of `E` that the retraction kills are the rows of `T`
tensored with `V`, compatibly with derivatives, with maps of modules and with restrictions.

## Main definitions

* `LanglandsSpectral.IsSplitExtension`: the data of a split extension.
* `LanglandsSpectral.rowsDerivativeLinear`: the derivative of rows, over the parameters.
* `LanglandsSpectral.splitRows`: the rows of a tensor.

## Main results

* `LanglandsSpectral.splitRows_injective`, `LanglandsSpectral.exists_splitRows_eq`.
* `LanglandsSpectral.rowsDerivative_splitRows`, `LanglandsSpectral.mapRows_splitRows`,
  `LanglandsSpectral.mapRows_splitRows_restrict`.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)

universe u

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule

namespace LanglandsSpectral

variable {k H R R' R'' S : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R]
  [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R''] [Algebra k R''] [CommRing S]
  [Algebra k S] {V V' : Type u} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']

/-- `R'` is the square-zero extension of `R` by `V`, split by `ι` with retraction `p`. -/
structure IsSplitExtension (ι : R →ₐ[k] R') (p : R' →ₐ[k] R) (z : V →+ R') : Prop where
  /-- The retraction. -/
  retract : ∀ r, p (ι r) = r
  /-- The module is killed. -/
  map_zero : ∀ v, p (z v) = 0
  /-- The action. -/
  map_smul : ∀ r v, z (r • v) = ι r * z v
  /-- The product is zero. -/
  mul_eq_zero : ∀ v w, z v * z w = 0
  /-- Every element is a sum. -/
  exists_eq : ∀ x, ∃ v, x = ι (p x) + z v
  /-- The inclusion is injective. -/
  injective : Function.Injective z

variable {T : AffineTorsor k H (R ⊗[k] S)} {E : AffineTorsor k H (R' ⊗[k] S)} {n : ℕ}
  {m : Fin n → Fin n → H} {D : Derivation k S S} {δ : Derivation k T.A T.A}

/-- The derivative of rows is linear over the parameters. -/
def rowsDerivativeLinear (hδ : T.IsConnectionOver (baseDerivation R D) δ) :
    T.rows m →ₗ[R] T.rows m where
  toFun := rowsDerivative δ hδ.isEquivariant
  map_add' := map_add _
  map_smul' r v := by
    refine Subtype.ext (funext fun i ↦ ?_)
    show δ ((algebraMap R (R ⊗[k] S) r) • (v : Fin n → T.A) i) =
      (algebraMap R (R ⊗[k] S) r) • δ ((v : Fin n → T.A) i)
    rw [Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, hδ.apply_algebraMap,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, baseDerivation_tmul]
    simp

/-- The entries of the linear derivative. -/
theorem rowsDerivativeLinear_apply (hδ : T.IsConnectionOver (baseDerivation R D) δ) (v : T.rows m) :
    rowsDerivativeLinear hδ v = rowsDerivative δ hδ.isEquivariant v :=
  rfl

variable {ι : R →ₐ[k] R'} {p : R' →ₐ[k] R} {z : V →+ R'} (hz : IsSplitExtension ι p z)
  (c : AffineTorsor.Hom (Algebra.TensorProduct.map ι (AlgHom.id k S)) T E)

/-- The row of a tensor. -/
def splitRows : T.rows m ⊗[R] V →+ E.rows m :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk'
        (fun v ↦ (z v ⊗ₜ[k] (1 : S)) • c.mapRows x) fun v w ↦ by rw [map_add, add_tmul, add_smul])
      fun x y ↦ AddMonoidHom.ext fun v ↦ by simp [smul_add])
    fun r x v ↦ by
      show (z v ⊗ₜ[k] (1 : S)) • c.mapRows (algebraMap R (R ⊗[k] S) r • x) =
        (z (r • v) ⊗ₜ[k] (1 : S)) • c.mapRows x
      rw [c.mapRows_smul, smul_smul, hz.map_smul, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self_apply, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, map_one, mul_one, mul_comm]

/-- The row of a pure tensor. -/
@[simp]
theorem splitRows_tmul (x : T.rows m) (v : V) :
    splitRows hz c (x ⊗ₜ v) = (z v ⊗ₜ[k] (1 : S)) • c.mapRows x :=
  rfl

/-- The retraction kills the rows of tensors. -/
theorem mapRows_splitRows_eq_zero
    (q : AffineTorsor.Hom (Algebra.TensorProduct.map p (AlgHom.id k S)) E T) (t : T.rows m ⊗[R] V) :
    q.mapRows (splitRows hz c t) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul x v =>
    rw [splitRows_tmul, q.mapRows_smul, Algebra.TensorProduct.map_tmul, hz.map_zero, zero_tmul,
      zero_smul]

/-- The extension is the sum of the parameters and the module. -/
theorem IsSplitExtension.bijective (hz : IsSplitExtension ι p z) :
    Function.Bijective fun a : R × V ↦ ι a.1 + z a.2 := by
  refine ⟨fun a b h ↦ ?_, fun x ↦ ?_⟩
  · have h₁ : a.1 = b.1 := by simpa [hz.retract, hz.map_zero] using congrArg p h
    exact Prod.ext h₁ (hz.injective (by simpa [h₁] using h))
  · obtain ⟨v, hv⟩ := hz.exists_eq x
    exact ⟨(p x, v), hv.symm⟩

include hz in
/-- The rows of the base change are rows plus rows of tensors. -/
theorem existsUnique_splitRows (hm : FDComod.IsComatrix (k := k) m) (y : E.rows m) :
    ∃! a : T.rows m × T.rows m ⊗[R] V, c.mapRows a.1 + splitRows hz c a.2 = y := by
  let _ : Algebra R R' := ι.toAlgebra
  have : IsScalarTower k R R' := IsScalarTower.of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  obtain ⟨e, he⟩ := HopfAlgebra.AffineTorsor.Hom.exists_rowsEquiv (R := R) (R' := R') c hm
  let σ : (R × V) ≃ₗ[R] R' := LinearEquiv.ofBijective
    { toFun := fun a ↦ ι a.1 + z a.2
      map_add' := fun a b ↦ by simp [add_add_add_comm]
      map_smul' := fun r a ↦ by
        show ι (r * a.1) + z (r • a.2) = ι r * (ι a.1 + z a.2)
        rw [map_mul, hz.map_smul, mul_add] } hz.bijective
  let Φ : T.rows m × T.rows m ⊗[R] V ≃+ E.rows m :=
    (((LinearEquiv.prodCongr (TensorProduct.lid R (T.rows m)).symm
      (TensorProduct.comm R (T.rows m) V)).trans
        (TensorProduct.prodLeft R R R V (T.rows m)).symm).trans
      (LinearEquiv.rTensor (T.rows m) σ)).toAddEquiv.trans e.toAddEquiv
  have hΦ : ∀ a, Φ a = c.mapRows a.1 + splitRows hz c a.2 := by
    intro a
    have hp : ∀ (r : R) (v : V) x, (TensorProduct.prodLeft R R R V (T.rows m)).symm
        (r ⊗ₜ x, v ⊗ₜ x) = (r, v) ⊗ₜ x :=
      fun r v x ↦ (LinearEquiv.symm_apply_eq _).2 (by simp)
    have h₁ : ∀ x, Φ (x, 0) = c.mapRows x := fun x ↦ by
      show e (σ.rTensor _ ((TensorProduct.prodLeft R R R V (T.rows m)).symm
        ((TensorProduct.lid R (T.rows m)).symm x, TensorProduct.comm R _ V 0))) = _
      rw [map_zero, TensorProduct.lid_symm_apply, ← TensorProduct.zero_tmul V x, hp]
      simp [σ, he, ← Algebra.TensorProduct.one_def]
      rfl
    have h₂ : ∀ t, Φ (0, t) = splitRows hz c t := fun t ↦ by
      induction t using TensorProduct.induction_on with
      | zero => simp [Prod.mk_zero_zero]
      | add x y hx hy => rw [map_add, ← hx, ← hy, ← map_add Φ, Prod.mk_add_mk, add_zero]
      | tmul x v =>
        show e (σ.rTensor _ ((TensorProduct.prodLeft R R R V (T.rows m)).symm
          ((TensorProduct.lid R (T.rows m)).symm 0, TensorProduct.comm R _ V (x ⊗ₜ v)))) = _
        rw [map_zero, TensorProduct.comm_tmul, ← TensorProduct.zero_tmul R x, hp]
        simp [σ, he]
        rfl
    rw [← h₁, ← h₂, ← map_add Φ, Prod.mk_add_mk, add_zero, zero_add]
  exact ⟨Φ.symm y, (hΦ _).symm.trans (Φ.apply_symm_apply y),
    fun a ha ↦ (Φ.symm_apply_eq.2 (ha.symm.trans (hΦ a).symm)).symm⟩

include hz in
/-- **Tensors are determined by their rows.** -/
theorem splitRows_injective (hm : FDComod.IsComatrix (k := k) m) :
    Function.Injective (splitRows (m := m) hz c) := fun t t' h ↦
  congrArg Prod.snd ((existsUnique_splitRows hz c hm (splitRows hz c t)).unique
    (y₁ := ((0 : T.rows m), t)) (y₂ := ((0 : T.rows m), t'))
    (by simp) (by simp [h]))

include hz in
/-- **The killed rows are those of tensors.** -/
theorem exists_splitRows_eq (hm : FDComod.IsComatrix (k := k) m)
    (q : AffineTorsor.Hom (Algebra.TensorProduct.map p (AlgHom.id k S)) E T)
    (hqc : ∀ a, q.toAlgHom (c.toAlgHom a) = a) {y : E.rows m} (hy : q.mapRows y = 0) :
    ∃ t, splitRows hz c t = y := by
  obtain ⟨⟨x, t⟩, rfl⟩ := (existsUnique_splitRows hz c hm y).exists
  have hx : q.mapRows (c.mapRows x) = x := Subtype.ext (funext fun i ↦ hqc _)
  rw [map_add, hx, mapRows_splitRows_eq_zero hz c q, add_zero] at hy
  exact ⟨t, by rw [hy, map_zero, zero_add]⟩

/-- **Derivatives act on the first factor.** -/
theorem rowsDerivative_splitRows (hδ : T.IsConnectionOver (baseDerivation R D) δ)
    {δE : Derivation k E.A E.A} (hδE : E.IsConnectionOver (baseDerivation R' D) δE)
    (hc : c.IsRestriction 1 δ δE) (t : T.rows m ⊗[R] V) :
    rowsDerivative δE hδE.isEquivariant (splitRows hz c t) =
      splitRows hz c ((rowsDerivativeLinear hδ).rTensor V t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x v =>
    refine Subtype.ext (funext fun i ↦ ?_)
    show δE ((z v ⊗ₜ[k] (1 : S)) • c.toAlgHom ((x : Fin n → T.A) i)) =
      (z v ⊗ₜ[k] (1 : S)) • c.toAlgHom (δ ((x : Fin n → T.A) i))
    rw [Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, hδE.apply_algebraMap, hc,
      baseDerivation_tmul]
    simp

/-- **Naturality in the module.** -/
theorem mapRows_splitRows {ι' : R →ₐ[k] R''} {p' : R'' →ₐ[k] R} {z' : V' →+ R''}
    (hz' : IsSplitExtension ι' p' z') {E' : AffineTorsor k H (R'' ⊗[k] S)}
    (c' : AffineTorsor.Hom (Algebra.TensorProduct.map ι' (AlgHom.id k S)) T E')
    {g : R' →ₐ[k] R''} (f : V →ₗ[R] V') (hg : ∀ v, g (z v) = z' (f v))
    (φ : AffineTorsor.Hom (Algebra.TensorProduct.map g (AlgHom.id k S)) E E')
    (hφ : ∀ a, φ.toAlgHom (c.toAlgHom a) = c'.toAlgHom a) (t : T.rows m ⊗[R] V) :
    φ.mapRows (splitRows hz c t) = splitRows hz' c' (f.lTensor (T.rows m) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x v =>
    rw [splitRows_tmul, φ.mapRows_smul, LinearMap.lTensor_tmul, splitRows_tmul,
      Algebra.TensorProduct.map_tmul, hg, map_one]
    exact congrArg (_ • ·) (Subtype.ext (funext fun i ↦ hφ _))

/-- **Naturality in the chart.** -/
theorem mapRows_splitRows_restrict {S' : Type u} [CommRing S'] [Algebra k S'] {h : S →ₐ[k] S'}
    {T' : AffineTorsor k H (R ⊗[k] S')} {E' : AffineTorsor k H (R' ⊗[k] S')}
    (c' : AffineTorsor.Hom (Algebra.TensorProduct.map ι (AlgHom.id k S')) T' E')
    (F : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) h) T T')
    (G : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R') h) E E')
    (hG : ∀ a, G.toAlgHom (c.toAlgHom a) = c'.toAlgHom (F.toAlgHom a))
    (ρ : T.rows m →ₗ[R] T'.rows m) (e : S') (hρ : ∀ x, ρ x = ((1 : R) ⊗ₜ[k] e) • F.mapRows x)
    (t : T.rows m ⊗[R] V) :
    ((1 : R') ⊗ₜ[k] e) • G.mapRows (splitRows hz c t) = splitRows hz c' (ρ.rTensor V t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul x v =>
    rw [splitRows_tmul, G.mapRows_smul, LinearMap.rTensor_tmul, splitRows_tmul, hρ,
      c'.mapRows_smul, smul_smul, smul_smul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one, map_one,
      show G.mapRows (c.mapRows x) = c'.mapRows (F.mapRows x) from
        Subtype.ext (funext fun i ↦ hG _), AlgHom.id_apply, AlgHom.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      mul_one, one_mul]

end LanglandsSpectral

end
