import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.DualShifts
import Canon.Lemmas.LanglandsSpectral.ICN.PoleDiagram
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Rows

/-!
# Shifts on the overlap come from the charts when the scaled Čech map is surjective

For a family of torsors on two charts with a retraction to a family over a quotient of the
parameters, let the trivial deformations over the dual numbers of the charts and of the overlap
be linked by maps scaling `ε` by `g` and by `1`.  If the scaled Čech map of the adjoint rows is
surjective, an automorphism of the overlap's deformation that reduces to the identity on both
sides is the composite of the images of two such automorphisms on the charts.

## Main results

* `LanglandsSpectral.DualShift.exists_shifts_of_surjective`
-/

noncomputable section

universe u

open TrivSqZeroExt HopfAlgebra
open HopfAlgebra.AffineTorsor (Hom)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open scoped TensorProduct

namespace LanglandsSpectral.DualShift

attribute [local instance] AffineTorsor.rowsModule

variable {k : Type u} [Field k]

/-- The dual numbers as dual numbers. -/
abbrev dualRefl (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] :
    DualNumber A ≃ₐ[k] DualNumber A :=
  AlgEquiv.refl

variable {R R₀ H : Type u} [CommRing R] [Algebra k R] [CommRing R₀] [Algebra k R₀] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {n : ℕ} {d : Fin n → Fin n → H}
  {b : Module.Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) {π : R →ₐ[k] R₀}

section Chart

variable {A : Type u} [CommRing A] [Algebra k A] {T : AffineTorsor k H (R ⊗[k] A)}
  {T₀ : AffineTorsor k H (R₀ ⊗[k] A)}
  {Tz : AffineTorsor k H (R ⊗[k] DualNumber A)} {Az : AffineTorsor k H (R₀ ⊗[k] DualNumber A)}
  {G : Hom (Algebra.TensorProduct.map (AlgHom.id k R) (inlAlgHom k A A)) T Tz}
  {G₀ : Hom (Algebra.TensorProduct.map (AlgHom.id k R₀) (inlAlgHom k A A)) T₀ Az}
  (i : Hom (Algebra.TensorProduct.map π (AlgHom.id k A)) T T₀)
  (ρ : Hom (Algebra.TensorProduct.map π (AlgHom.id k (DualNumber A))) Tz Az)
  (hρ : ∀ a, ρ.toAlgHom (G.toAlgHom a) = G₀.toAlgHom (i.toAlgHom a))

include hρ in
/-- A shift by a row that vanishes on the quotient reduces to the identity there. -/
theorem apply_eq_of_mapRows_eq_zero {v : T.rows (fun i l ↦ antipode k (d l i))}
    {γ : Hom (AlgHom.id k (R ⊗[k] DualNumber A)) Tz Tz}
    (hv : IsShift (dualRefl k A) hb G v γ) (h : i.mapRows v = 0) :
    ρ.toAlgHom.comp γ.toAlgHom = ρ.toAlgHom := by
  refine G.algHom_ext (fun a ↦ ?_) fun x ↦ ?_
  · rw [AlgHom.comp_apply, hv, map_add, map_mul, hρ, hρ, i.apply_rowDerivation hb, h, map_zero,
      Derivation.zero_apply, map_zero, mul_zero, add_zero]
  · rw [AlgHom.comp_apply, apply_algebraMap]

include hρ in
/-- A shift that reduces to the identity on the quotient is by a row vanishing there. -/
theorem mapRows_eq_zero_of_apply_eq (hπ : Function.Surjective π)
    {v : T.rows (fun i l ↦ antipode k (d l i))}
    {γ : Hom (AlgHom.id k (R ⊗[k] DualNumber A)) Tz Tz}
    (hv : IsShift (dualRefl k A) hb G v γ)
    (h : ρ.toAlgHom.comp γ.toAlgHom = ρ.toAlgHom) : i.mapRows v = 0 := by
  obtain ⟨γ', hv'⟩ := exists_isShift (s := dualRefl k A) (fun _ ↦ rfl) hb G₀ (i.mapRows v)
  have hε : Algebra.TensorProduct.map π (AlgHom.id k (DualNumber A)) (dualEps R (dualRefl k A)) =
      Algebra.TensorProduct.map (AlgHom.id k R₀) (inlAlgHom k A A) 1 *
        dualEps R₀ (dualRefl k A) := by
    simp [dualEps, -DualNumber.inr_eq_smul_eps]
  have hn := IsShift.natural (G' := G₀) i ρ 1 hε hρ hv (γ' := γ') (by rwa [one_smul])
  refine IsShift.eq_row (s := dualRefl k A) (fun _ ↦ rfl) hb G₀ (γ := γ') hv' fun a ↦ ?_
  obtain ⟨a, rfl⟩ := i.surjective (TensorProduct.map_surjective (g := π.toLinearMap)
    (g' := (LinearMap.id : A →ₗ[k] A)) hπ Function.surjective_id) a
  rw [← hρ, ← AlgHom.comp_apply γ'.toAlgHom, ← hn, h, map_zero, Derivation.zero_apply, map_zero,
    mul_zero, add_zero]

end Chart

variable {C : TwoChartCurve k} {T : TwoChartTorsor H C R} {T₀ : TwoChartTorsor H C R₀}
  {ι : R₀ →ₐ[k] R} (p : TwoChartTorsor.Hom π T T₀) (σ : TwoChartTorsor.Hom ι T₀ T)
  {Z₀ : AffineTorsor k H (R ⊗[k] DualNumber C.A₀)} {Z₁ : AffineTorsor k H (R ⊗[k] DualNumber C.A₁)}
  {Z : AffineTorsor k H (R ⊗[k] DualNumber C.A)}
  {Y₀ : AffineTorsor k H (R₀ ⊗[k] DualNumber C.A₀)}
  {Y₁ : AffineTorsor k H (R₀ ⊗[k] DualNumber C.A₁)}
  {Y : AffineTorsor k H (R₀ ⊗[k] DualNumber C.A)}
  {G₀ : Hom (Algebra.TensorProduct.map (AlgHom.id k R) (inlAlgHom k C.A₀ C.A₀)) T.P₀ Z₀}
  {G₁ : Hom (Algebra.TensorProduct.map (AlgHom.id k R) (inlAlgHom k C.A₁ C.A₁)) T.P₁ Z₁}
  {G : Hom (Algebra.TensorProduct.map (AlgHom.id k R) (inlAlgHom k C.A C.A)) T.P Z}
  {G₀' : Hom (Algebra.TensorProduct.map (AlgHom.id k R₀) (inlAlgHom k C.A₀ C.A₀)) T₀.P₀ Y₀}
  {G₁' : Hom (Algebra.TensorProduct.map (AlgHom.id k R₀) (inlAlgHom k C.A₁ C.A₁)) T₀.P₁ Y₁}
  {G' : Hom (Algebra.TensorProduct.map (AlgHom.id k R₀) (inlAlgHom k C.A C.A)) T₀.P Y}
  (ρ₀ : Hom (Algebra.TensorProduct.map π (AlgHom.id k (DualNumber C.A₀))) Z₀ Y₀)
  (ρ₁ : Hom (Algebra.TensorProduct.map π (AlgHom.id k (DualNumber C.A₁))) Z₁ Y₁)
  (ρ : Hom (Algebra.TensorProduct.map π (AlgHom.id k (DualNumber C.A))) Z Y)
  {g : C.Aˣ}
  (s₀ : Hom (Algebra.TensorProduct.map (AlgHom.id k R) (scaledHom C.i₀ (g : C.A))) Z₀ Z)
  (s₁ : Hom (Algebra.TensorProduct.map (AlgHom.id k R) (scaledHom C.i₁ 1)) Z₁ Z)

/-- **Shifts on the overlap are composites of those of the charts.** -/
theorem exists_shifts_of_surjective (hπ : Function.Surjective π)
    (hσ : ∀ x : T₀.P₀.rows (fun i l ↦ antipode k (d l i)) ×
      T₀.P₁.rows (fun i l ↦ antipode k (d l i)), p.mapPair (σ.mapPair x) = x)
    (hsurj : Function.Surjective (T.scaledCech (fun i l ↦ antipode k (d l i)) g))
    (hρ₀ : ∀ a, ρ₀.toAlgHom (G₀.toAlgHom a) = G₀'.toAlgHom (p.hom₀.toAlgHom a))
    (hρ₁ : ∀ a, ρ₁.toAlgHom (G₁.toAlgHom a) = G₁'.toAlgHom (p.hom₁.toAlgHom a))
    (hρ : ∀ a, ρ.toAlgHom (G.toAlgHom a) = G'.toAlgHom (p.homOverlap.toAlgHom a))
    (hs₀ : ∀ a, s₀.toAlgHom (G₀.toAlgHom a) = G.toAlgHom (T.ι₀.toAlgHom a))
    (hs₁ : ∀ a, s₁.toAlgHom (G₁.toAlgHom a) = G.toAlgHom (T.ι₁.toAlgHom a))
    {v : T.P.rows (fun i l ↦ antipode k (d l i))}
    {γ : Hom (AlgHom.id k (R ⊗[k] DualNumber C.A)) Z Z}
    (hv : IsShift (dualRefl k C.A) hb G v γ) (hγ : ρ.toAlgHom.comp γ.toAlgHom = ρ.toAlgHom) :
    ∃ (η₀ : Hom (AlgHom.id k (R ⊗[k] DualNumber C.A₀)) Z₀ Z₀)
      (μ₁ : Hom (AlgHom.id k (R ⊗[k] DualNumber C.A₁)) Z₁ Z₁)
      (η μ : Hom (AlgHom.id k (R ⊗[k] DualNumber C.A)) Z Z),
      s₀.toAlgHom.comp η₀.toAlgHom = η.toAlgHom.comp s₀.toAlgHom ∧
      s₁.toAlgHom.comp μ₁.toAlgHom = μ.toAlgHom.comp s₁.toAlgHom ∧
      μ.toAlgHom.comp η.toAlgHom = γ.toAlgHom ∧
      ρ₀.toAlgHom.comp η₀.toAlgHom = ρ₀.toAlgHom ∧
      ρ₁.toAlgHom.comp μ₁.toAlgHom = ρ₁.toAlgHom ∧
      ρ.toAlgHom.comp η.toAlgHom = ρ.toAlgHom ∧
      ρ.toAlgHom.comp μ.toAlgHom = ρ.toAlgHom := by
  have hv₀ : p.homOverlap.mapRows v = 0 := mapRows_eq_zero_of_apply_eq hb _ ρ hρ hπ hv hγ
  -- two rows on the charts with that difference, vanishing on the quotient
  obtain ⟨y, hy⟩ := hsurj v
  let x := y - σ.mapPair (p.mapPair y)
  have hpx : p.mapPair x = 0 := by
    rw [map_sub, hσ, sub_self]
  have hx : T.scaledCech _ g x = v := by
    rw [map_sub, σ.scaledCech_mapPair, p.scaledCech_mapPair, hy, hv₀, map_zero, sub_zero]
  rw [TwoChartTorsor.scaledCech_apply] at hx
  let c : R ⊗[k] C.A := ClassicalLanglands.BunG.overlapUnit C R g
  obtain ⟨η₀, hη₀⟩ := exists_isShift (s := dualRefl k C.A₀) (fun _ ↦ rfl) hb G₀ x.1
  obtain ⟨μ₁, hμ₁⟩ := exists_isShift (s := dualRefl k C.A₁) (fun _ ↦ rfl) hb G₁ (-x.2)
  obtain ⟨η, hη⟩ := exists_isShift (s := dualRefl k C.A) (fun _ ↦ rfl) hb G
    (c • T.ι₀.mapRows x.1)
  obtain ⟨μ, hμ⟩ := exists_isShift (s := dualRefl k C.A) (fun _ ↦ rfl) hb G
    ((1 : R ⊗[k] C.A) • T.ι₁.mapRows (-x.2))
  refine ⟨η₀, μ₁, η, μ, IsShift.natural T.ι₀ s₀ c ?_ hs₀ hη₀ hη,
    IsShift.natural T.ι₁ s₁ 1 ?_ hs₁ hμ₁ hμ, ?_,
    apply_eq_of_mapRows_eq_zero hb _ ρ₀ hρ₀ hη₀ (congrArg Prod.fst hpx),
    apply_eq_of_mapRows_eq_zero hb _ ρ₁ hρ₁ hμ₁ ?_,
    apply_eq_of_mapRows_eq_zero hb _ ρ hρ hη ?_, apply_eq_of_mapRows_eq_zero hb _ ρ hρ hμ ?_⟩
  · have e : scaledHom C.i₀ (g : C.A) (inr 1) = inl (g : C.A) * inr 1 := by
      ext <;> simp [scaledHom]
    simp [c, dualEps, e, Algebra.TensorProduct.tmul_mul_tmul, -DualNumber.inr_eq_smul_eps]
  · have e : scaledHom C.i₁ 1 (inr 1) = inr 1 := by
      ext <;> simp [scaledHom]
    simp [dualEps, e, -DualNumber.inr_eq_smul_eps]
  · refine congrArg Hom.toAlgHom ((hμ.comp hη).unique (γ' := γ) ?_)
    rwa [one_smul, map_neg, neg_add_eq_sub, hx]
  · rw [map_neg, show p.hom₁.mapRows x.2 = 0 from congrArg Prod.snd hpx, neg_zero]
  · rw [p.homOverlap.mapRows_smul, show p.homOverlap.mapRows (T.ι₀.mapRows x.1) =
        T₀.ι₀.mapRows (p.hom₀.mapRows x.1) from
          Subtype.ext (funext fun j ↦ DFunLike.congr_fun p.comm₀ _),
      show p.hom₀.mapRows x.1 = 0 from congrArg Prod.fst hpx, map_zero, smul_zero]
  · rw [one_smul, show p.homOverlap.mapRows (T.ι₁.mapRows (-x.2)) =
        T₀.ι₁.mapRows (p.hom₁.mapRows (-x.2)) from
          Subtype.ext (funext fun j ↦ DFunLike.congr_fun p.comm₁ _), map_neg,
      show p.hom₁.mapRows x.2 = 0 from congrArg Prod.snd hpx, neg_zero, map_zero]

end LanglandsSpectral.DualShift

end
