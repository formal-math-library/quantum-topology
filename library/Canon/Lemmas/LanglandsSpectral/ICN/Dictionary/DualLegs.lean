import Canon.Lemmas.AffineGroup.Torsor.EquivariantDerivation
import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionDerivation
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections
import Canon.Lemmas.LanglandsSpectral.ICN.PoleDiagram

/-!
# Two legs into the dual numbers and derivations

Let `s : E ≃ A[ε]` carry two maps `g, g' : A → E` to the inclusion and to `a ↦ a + D a ε`.  A
torsor over `R ⊗ E` with maps from torsors over `R ⊗ A` along both is the trivial deformation of
the first, so the second is the first moved by an equivariant derivation over `D`, and maps
between such pairs are those that intertwine the derivations.

## Main definitions and results

* `LanglandsSpectral.dualSplit`, `dualJoin`: `R ⊗ E` and `(R ⊗ A)[ε]`.
* `LanglandsSpectral.intertwines_of_legs`, `LanglandsSpectral.exists_derivation_of_legs`.
-/

noncomputable section

universe u

open TrivSqZeroExt HopfAlgebra
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)
open scoped TensorProduct

namespace LanglandsSpectral

variable {k : Type u} [Field k] {R A E : Type u} [CommRing R] [Algebra k R] [CommRing A]
  [Algebra k A] [CommRing E] [Algebra k E]

variable (R) in
/-- An algebra of dual numbers over the parameters, as the dual numbers of the product. -/
def dualSplit (s : E ≃ₐ[k] DualNumber A) : R ⊗[k] E →ₐ[k] DualNumber (R ⊗[k] A) :=
  Algebra.TensorProduct.lift
    ((inlAlgHom k (R ⊗[k] A) (R ⊗[k] A)).comp Algebra.TensorProduct.includeLeft)
    ((DualNumber.mapAlgHom (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A) 1).comp
      s.toAlgHom)
    fun _ _ => Commute.all _ _

/-- Its value on a product. -/
theorem dualSplit_tmul (s : E ≃ₐ[k] DualNumber A) (r : R) (x : E) :
    dualSplit R s (r ⊗ₜ x) = inl (r ⊗ₜ (s x).fst) + inr (r ⊗ₜ (s x).snd) := by
  ext <;> simp [dualSplit, inlAlgHom, -DualNumber.inr_eq_smul_eps]

variable (R) in
/-- The unit of nilpotence over the parameters. -/
abbrev dualEps (s : E ≃ₐ[k] DualNumber A) : R ⊗[k] E :=
  (1 : R) ⊗ₜ s.symm (inr 1)

/-- The unit of nilpotence goes to itself. -/
theorem dualSplit_dualEps (s : E ≃ₐ[k] DualNumber A) :
    dualSplit R s (dualEps R s) = inr 1 := by
  rw [dualSplit_tmul, AlgEquiv.apply_symm_apply]
  ext <;> simp [← Algebra.TensorProduct.one_def, -DualNumber.inr_eq_smul_eps]

/-- It squares to zero. -/
theorem dualEps_mul_self (s : E ≃ₐ[k] DualNumber A) : dualEps R s * dualEps R s = 0 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, inr_mul_inr, map_zero,
    TensorProduct.tmul_zero]

variable (R) in
/-- The dual numbers of the product, in the algebra over the parameters. -/
def dualJoin (s : E ≃ₐ[k] DualNumber A) (g : A →ₐ[k] E) :
    DualNumber (R ⊗[k] A) →ₐ[k] R ⊗[k] E :=
  DualNumber.lift ⟨(Algebra.TensorProduct.map (AlgHom.id k R) g, dualEps R s),
    dualEps_mul_self s, fun _ => Commute.all _ _⟩

variable {s : E ≃ₐ[k] DualNumber A} {g : A →ₐ[k] E} (hg : ∀ a, s (g a) = inl a)

include hg

/-- The inclusion goes to the inclusion. -/
theorem dualSplit_map (b : R ⊗[k] A) :
    dualSplit R s (Algebra.TensorProduct.map (AlgHom.id k R) g b) = inl b := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, inl_add]
  | tmul r a => simp [dualSplit_tmul, hg, -DualNumber.inr_eq_smul_eps]

omit hg in
/-- The map of the field goes to the map of the field. -/
theorem dualSplit_map_twist {D : Derivation k A A} {g' : A →ₐ[k] E}
    (hg' : ∀ a, s (g' a) = inl a + inr (D a)) (b : R ⊗[k] A) :
    dualSplit R s (Algebra.TensorProduct.map (AlgHom.id k R) g' b) =
      inl b + inr (baseDerivation R D b) := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, inl_add, inr_add]; abel
  | tmul r a => simp [dualSplit_tmul, hg', -DualNumber.inr_eq_smul_eps]

/-- Every element is split into two on the first copy of the chart. -/
theorem eq_add_eps_mul (x : E) : g (s x).fst + s.symm (inr 1) * g (s x).snd = x := by
  refine s.injective ?_
  simp only [map_add, map_mul, AlgEquiv.apply_symm_apply, hg]
  ext <;> simp [-DualNumber.inr_eq_smul_eps]

/-- Joining undoes splitting. -/
theorem dualJoin_dualSplit (y : R ⊗[k] E) : dualJoin R s g (dualSplit R s y) = y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r x =>
    simp [dualJoin, dualSplit_tmul, DualNumber.lift_apply_apply, -DualNumber.inr_eq_smul_eps,
      Algebra.TensorProduct.tmul_mul_tmul, mul_comm (g _), ← TensorProduct.tmul_add,
      eq_add_eps_mul hg]

/-- The inclusion is joined to the inclusion. -/
theorem dualJoin_inl (b : R ⊗[k] A) :
    dualJoin R s g (inl b) = Algebra.TensorProduct.map (AlgHom.id k R) g b := by
  rw [← dualSplit_map hg b, dualJoin_dualSplit hg]

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {T : AffineTorsor k H (R ⊗[k] A)}
  {Tz : AffineTorsor k H (R ⊗[k] E)}

/-- **A torsor with a map along the inclusion is the trivial deformation.** -/
theorem exists_toDualTarget (G : AffineTorsor.Hom
    (Algebra.TensorProduct.map (AlgHom.id k R) g) T Tz) :
    ∃ q : AffineTorsor.Hom (dualSplit R s) Tz T.dualTarget,
      (∀ a, q.toAlgHom (G.toAlgHom a) = T.dualHom.toAlgHom a) ∧ Function.Injective q.toAlgHom := by
  obtain ⟨q, hq, -⟩ := G.existsUnique_extend (χ := dualSplit R s)
    (χ' := inlAlgHom k (R ⊗[k] A) (R ⊗[k] A)) (fun b => (dualSplit_map hg b).symm) T.dualHom
  obtain ⟨p, ⟨hp₁, hp₂⟩, -⟩ := T.dualHom.existsUnique_algHom G.toAlgHom
    ((IsScalarTower.toAlgHom k (R ⊗[k] E) Tz.A).comp (dualJoin R s g))
    fun b => (G.map_algebraMap b).trans (congrArg _ (dualJoin_inl hg b).symm)
  have hpq : p.comp q.toAlgHom = AlgHom.id k Tz.A := G.algHom_ext
    (fun a => (congrArg p (DFunLike.congr_fun hq a)).trans (DFunLike.congr_fun hp₁ a)) fun b => by
      rw [AlgHom.comp_apply, q.map_algebraMap]
      exact (DFunLike.congr_fun hp₂ _).trans (congrArg _ (dualJoin_dualSplit hg b))
  exact ⟨q, fun a => DFunLike.congr_fun hq a,
    Function.LeftInverse.injective (g := p) (DFunLike.congr_fun hpq)⟩

variable {R' : Type u} [CommRing R'] [Algebra k R'] {T' : AffineTorsor k H (R' ⊗[k] A)}
  {Tz' : AffineTorsor k H (R' ⊗[k] E)} {ψ : R ⊗[k] A →ₐ[k] R' ⊗[k] A}

/-- **Maps carrying both legs intertwine the derivations.** -/
theorem intertwines_of_legs
    (G : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) g) T Tz)
    (G₂ : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R') g) T' Tz')
    {χ : R →ₐ[k] R'} {φ : AffineTorsor.Hom ψ T T'}
    (θ : AffineTorsor.Hom (Algebra.TensorProduct.map χ (AlgHom.id k E)) Tz Tz')
    (hθ : ∀ a, θ.toAlgHom (G.toAlgHom a) = G₂.toAlgHom (φ.toAlgHom a))
    {δ : Derivation k T.A T.A} {δ' : Derivation k T'.A T'.A}
    {ℓ : T.A → Tz.A} {ℓ₂ : T'.A → Tz'.A}
    (hℓ : ∀ a, ℓ a = G.toAlgHom a + algebraMap _ Tz.A (dualEps R s) * G.toAlgHom (δ a))
    (hℓ₂ : ∀ a, ℓ₂ a = G₂.toAlgHom a + algebraMap _ Tz'.A (dualEps R' s) * G₂.toAlgHom (δ' a))
    (hθℓ : ∀ a, θ.toAlgHom (ℓ a) = ℓ₂ (φ.toAlgHom a)) (a : T.A) :
    δ' (φ.toAlgHom a) = φ.toAlgHom (δ a) := by
  obtain ⟨q, hq, -⟩ := exists_toDualTarget hg G₂
  have h := congrArg q.toAlgHom (hθℓ a)
  rw [hℓ, hℓ₂, map_add, map_mul, θ.map_algebraMap, hθ, hθ,
    show Algebra.TensorProduct.map χ (AlgHom.id k E) (dualEps R s) = dualEps R' s by
      simp [dualEps, Algebra.TensorProduct.map_tmul, -DualNumber.inr_eq_smul_eps]] at h
  simp only [map_add, map_mul, q.map_algebraMap, hq, dualSplit_dualEps, add_right_inj] at h
  have := congrArg T'.dualPart h
  rwa [T'.dualPart_eps_mul, T'.dualPart_eps_mul, eq_comm] at this

/-- **Two legs give a derivation.** -/
theorem exists_derivation_of_legs {D : Derivation k A A} {g' : A →ₐ[k] E}
    (hg' : ∀ a, s (g' a) = inl a + inr (D a)) {T₂ : AffineTorsor k H (R ⊗[k] A)}
    (G : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) g) T Tz)
    (G' : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) g') T₂ Tz) :
    ∃ (φ : AffineTorsor.Hom (AlgHom.id k (R ⊗[k] A)) T T₂) (δ : Derivation k T.A T.A),
      T.IsConnectionOver (baseDerivation R D) δ ∧
        ∀ a, G'.toAlgHom (φ.toAlgHom a) =
          G.toAlgHom a + algebraMap _ Tz.A (dualEps R s) * G.toAlgHom (δ a) := by
  obtain ⟨q, hq, hinj⟩ := exists_toDualTarget hg G
  let v : R ⊗[k] A →ₐ[k] DualNumber (R ⊗[k] A) :=
    (dualSplit R s).comp (Algebra.TensorProduct.map (AlgHom.id k R) g')
  have hv : ∀ b, v b = inl b + inr (baseDerivation R D b) := fun b =>
    dualSplit_map_twist hg' b
  let L : AffineTorsor.Hom v T₂ T.dualTarget := q.comp G' fun _ => rfl
  let π : AffineTorsor.Hom (AlgHom.id k (R ⊗[k] A)) T₂ T :=
    T.dualRetract.comp L fun b => by simp [hv, -DualNumber.inr_eq_smul_eps]
  let φ := π.inv fun _ => rfl
  let f : AffineTorsor.Hom v T T.dualTarget := L.comp φ fun _ => rfl
  have hf : ∀ a, T.dualRetract.toAlgHom (f.toAlgHom a) = a := fun a =>
    π.apply_inv_apply (fun _ => rfl) a
  obtain ⟨δ, hδ, hd, hδf⟩ := AffineTorsor.exists_derivation_of_dualHom hv f hf
  refine ⟨φ, δ, ⟨hδ, hd⟩, fun a => hinj ?_⟩
  rw [map_add, map_mul, q.map_algebraMap, dualSplit_dualEps, hq, hq]
  refine (T.dual_decomp (f.toAlgHom a)).trans ?_
  rw [hf, hδf]

end LanglandsSpectral

end
