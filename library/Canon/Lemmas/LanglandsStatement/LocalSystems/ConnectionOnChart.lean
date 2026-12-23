import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Affine
import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionDerivation
import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionRows

/-!
# A connection in the coordinates of a chart

Let `P` be a torsor with connection on `X`, let a torsor algebra over `B` describe it over
`Spec B → X` and let `B` sit in a field `K` with a derivation `δ`. The connection gives an
operator `∇` on coordinates in `K ^ n` with the Leibniz rule for `δ`, and on every chart inside
`Spec B` multiplication by `h` followed by `∇` preserves the sections whenever `h δ` preserves the
functions.

## Main results

* `BeilinsonDrinfeldGrassmannian.IsBaseChange.exists_isModel`: a base change to a torsor algebra
  gives a model.
* `HopfAlgebra.AffineTorsor.exists_connection_coords_of_connection`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian TrivSqZeroExt
open HopfAlgebra (AffineTorsor)
open scoped MonObj TensorProduct

/-- A derivation preserving a subalgebra restricts to it. -/
theorem Derivation.exists_comp_eq {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (D : Derivation R B B) (f : A →ₐ[R] B)
    (hf : Function.Injective f) (h : ∀ a, D (f a) ∈ f.range) :
    ∃ d : Derivation R A A, ∀ a, f (d a) = D (f a) := by
  choose g hg using h
  replace hg : ∀ a, f (g a) = D (f a) := hg
  exact ⟨Derivation.mk'
    { toFun := g
      map_add' := fun a b => hf (by simp [hg])
      map_smul' := fun r a => hf (by simp [hg]) }
    fun a b => hf (by simp [hg]), hg⟩

namespace BeilinsonDrinfeldGrassmannian

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [CommRing B] [Algebra k B]
  {X : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) X} {T : AffineTorsor k H B}
  {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ X} {q : T.torsor.tot ⟶ P.tot}

/-- A base change to the torsor of an algebra makes the algebra a model. -/
theorem IsBaseChange.exists_isModel (h : IsBaseChange T.torsor P j q) :
    ∃ e : (P.pullback j).tot ≅ (Spec (.of T.A)).asOver (Spec (.of k)),
      SchemeTorsor.IsModel (P.pullback j) T.isAlgebraCoaction e ∧
        e.inv ≫ P.pullbackFst j = q := by
  let e : T.torsor.tot ≅ (P.pullback j).tot :=
    h.isPullback.isoIsPullback _ _ (P.isPullback_pullbackFst j)
  have h₁ : e.hom ≫ P.pullbackFst j = q := IsPullback.isoIsPullback_hom_fst ..
  have h₂ : e.hom ≫ (P.pullback j).proj = T.torsor.proj := IsPullback.isoIsPullback_hom_snd ..
  have hact : T.torsor.act ≫ e.hom =
      lift (fst _ _ ≫ e.hom) (snd _ _) ≫ (P.pullback j).act := by
    refine (P.isPullback_pullbackFst j).hom_ext ?_ ?_
    · rw [Category.assoc, h₁, h.act, Category.assoc, SchemeTorsor.act_pullbackFst,
        comp_lift_assoc, lift_snd, lift_fst_assoc, Category.assoc, h₁]
    · rw [Category.assoc, h₂, T.torsor.act_proj, Category.assoc, (P.pullback j).act_proj,
        lift_fst_assoc, Category.assoc, h₂]
  refine ⟨e.symm, ⟨T.isTorsor, h₂, ?_⟩, h₁⟩
  refine (congrArg ((specTensorIso T.A H).hom ≫ ·) hact.symm).trans ?_
  exact ((congrArg ((specTensorIso T.A H).hom ≫ ·) (Category.assoc _ _ e.hom)).trans
    (Iso.hom_inv_id_assoc _ _) :)

end BeilinsonDrinfeldGrassmannian

namespace HopfAlgebra.AffineTorsor

variable {k H B K : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [CommRing B] [Algebra k B] [Field K] [Algebra k K]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) X}
  {T : AffineTorsor k H B} {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ X}
  {q : T.torsor.tot ⟶ P.tot} {n : ℕ} {c : Fin n → Fin n → H}
  (hdet : (Matrix.of c).det = 1) {v : Fin n → T.rows c} {ψ : B →ₐ[k] K}

/-- **A connection in coordinates, compatible with every chart.** -/
theorem exists_connection_coords_of_connection (C : P.Connection)
    (hT : IsBaseChange T.torsor P j q) (hv : ψ (T.volume hdet v) ≠ 0)
    (hψ : Function.Injective ψ) (hfrac : ∀ z, ∃ a b, ψ b ≠ 0 ∧ z = ψ a / ψ b)
    {δ : Derivation k K K} {g₀ : K} (hg₀ : g₀ ≠ 0) {d : Derivation k B B}
    (hd : ∀ b, ψ (d b) = g₀ * δ (ψ b)) :
    ∃ nabla : (Fin n → K) →+ Fin n → K,
      (∀ (a : K) (x : Fin n → K), nabla (a • x) = δ a • x + a • nabla x) ∧
      ∀ {B₀ : Type u} [CommRing B₀] [Algebra k B₀] {T₀ : AffineTorsor k H B₀}
        {φ₀ : B₀ →ₐ[k] B} (f : Hom φ₀ T₀ T)
        {j₀ : (Spec (.of B₀)).asOver (Spec (.of k)) ⟶ X} {q₀ : T₀.torsor.tot ⟶ P.tot},
        IsBaseChange T₀.torsor P j₀ q₀ → algHomEquivSpec φ₀ ≫ j₀ = j → f.specMap ≫ q₀ = q →
        Function.Injective φ₀ → ∀ h : K, (∀ s, h * δ (ψ (φ₀ s)) ∈ Set.range (ψ.comp φ₀)) →
          ∀ e ∈ LinearMap.range (T.coords hdet v ψ ∘ₗ f.mapRows),
            h • nabla e ∈ LinearMap.range (T.coords hdet v ψ ∘ₗ f.mapRows) := by
  obtain ⟨i, hM, hi⟩ := hT.exists_isModel
  obtain ⟨E, hEd, hEρ, hEt⟩ := C.exists_derivation hM d
  obtain ⟨nabla, hnabla, hcoord⟩ :=
    exists_connection_coords (P := T) (hE := hEρ) hdet v ψ hv hEd hg₀ hd
  refine ⟨nabla, hnabla, fun {B₀} _ _ {T₀ φ₀} f {j₀ q₀} hT₀ hj hq hφ h hh => ?_⟩
  obtain ⟨i₀, hM₀, hi₀⟩ := hT₀.exists_isModel
  obtain ⟨d₀, hd₀⟩ := Derivation.exists_comp_eq (h • δ) (ψ.comp φ₀) (hψ.comp hφ) hh
  replace hd₀ : ∀ s, ψ (φ₀ (d₀ s)) = h * δ (ψ (φ₀ s)) := hd₀
  obtain ⟨E₀, hE₀d, hE₀ρ, hE₀t⟩ := C.exists_derivation hM₀ d₀
  obtain ⟨a, b, hb, hab⟩ := hfrac (h / g₀)
  obtain ⟨E₁, hE₁d, -, hE₁t⟩ := C.exists_derivation hM (a • d)
  obtain ⟨g, hg⟩ := E.exists_algHom_dualNumber
  obtain ⟨g', hg'⟩ := E₀.exists_algHom_dualNumber
  obtain ⟨g'', hg''⟩ := E₁.exists_algHom_dualNumber
  have hab' : ψ a * g₀ = ψ b * h := by
    rw [eq_div_iff hb] at hab
    field_simp at hab
    linear_combination -hab
  have h₁ : ∀ x, E₁ x = E x * algebraMap B T a := fun x => by
    have := SchemeTorsor.Connection.derivation_map_eq C hM hM hg hg'' (hEt g hg) (hE₁t g'' hg'')
      (φ₀ := AlgHom.id k B) (φ := AlgHom.id k T.A)
      (by rw [algHomEquivSpec_id, Category.id_comp]) (fun _ => rfl)
      (by rw [algHomEquivSpec_id, Category.id_comp]) (h := a)
      (fun s => by simp [mul_comm]) x
    simpa using this
  have h₂ : ∀ x, E₁ (f.toAlgHom x) = f.toAlgHom (E₀ x) * algebraMap B T b :=
    SchemeTorsor.Connection.derivation_map_eq C hM₀ hM hg' hg'' (hE₀t g' hg') (hE₁t g'' hg'')
      hj f.map_algebraMap (by rw [hi₀, hi]; exact hq) (h := b)
      (fun s => hψ (by
        rw [Derivation.smul_apply, smul_eq_mul, map_mul, map_mul, hd, hd₀]
        linear_combination δ (ψ (φ₀ s)) * hab'))
  have hrows : ∀ w : T₀.rows c, b • f.mapRows (T₀.derivationRows c E₀ hE₀ρ w) =
      a • T.derivationRows c E hEρ (f.mapRows w) := fun w => Subtype.ext (funext fun l => by
    simp only [Submodule.coe_smul, Pi.smul_apply, derivationRows_apply]
    change b • f.toAlgHom (E₀ (w.1 l)) = a • E (f.toAlgHom (w.1 l))
    rw [Algebra.smul_def, Algebra.smul_def, mul_comm, ← h₂, h₁, mul_comm])
  rintro _ ⟨w, rfl⟩
  refine ⟨T₀.derivationRows c E₀ hE₀ρ w, smul_right_injective _ hb ?_⟩
  simp only [LinearMap.comp_apply]
  rw [← coords_smul, hrows, coords_smul, ← hcoord, smul_smul, smul_smul, hab']

end HopfAlgebra.AffineTorsor
