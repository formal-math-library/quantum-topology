/-
Every class is a Kodaira–Spencer class on a smooth chart of the stack of bundles.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.FirstOrder.BundleLift
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.KodairaSpencer
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.DualFamily
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-!
# Kodaira–Spencer classes on smooth charts

A row `κ` of the adjoint bundle on the overlap glues the trivial deformations of the two charts to a
deformation over the dual numbers.  If the parameters of a family are a chart smooth over the stack
of bundles, then this deformation is pulled back from the family, and `κ` is a Kodaira–Spencer
class.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_deformation`: the deformation with a given class.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.exists_isKodairaSpencer`: every class is a
  Kodaira–Spencer class on a smooth chart.
-/

noncomputable section

open CategoryTheory Module TensorProduct TrivSqZeroExt AlgebraicGeometry
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open SatakeTheory.CoarseFunctor

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

section Deformation

variable {k H R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {n : ℕ} {d : Fin n → Fin n → H}
  {b : Basis (Fin n) k (PointDerivation k H)}

/-- **The deformation with a given class.** The derivations of the parameters that come from maps to
it have this Kodaira–Spencer class. -/
theorem exists_deformation (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    (T' : TwoChartTorsor H C R') (κ : T'.P.rows fun i l ↦ antipode k (d l i)) :
    ∃ (D : TwoChartTorsor H C (TrivSqZeroExt R' R')) (q : Hom (fstHom k R' R') D T'),
      ∀ {R : Type u} [CommRing R] [Algebra k R] {f : R →ₐ[k] R'} {T : TwoChartTorsor H C R}
        (h : Hom f T T') {g : R →ₐ[k] TrivSqZeroExt R' R'} (F : Hom g T D),
        (q.comp F).maps = h.maps →
          h.IsKodairaSpencer hb ((sndHom R' R').restrictScalars k ∘ₗ g.toLinearMap) κ := by
  obtain ⟨E, s, r, hrs⟩ := exists_dualFamily T'
  simp only [Hom.maps, Prod.mk.injEq] at hrs
  have hE := isDualBase_tensorProduct k R' C.A
  -- The automorphism `1 + ε κ` of the overlap.
  have hκ : IsTorsorDerivation (AffineTorsor.Hom.id T'.P) 0 (T'.P.rowDerivation hb κ).toLinearMap :=
    ⟨(T'.P.rowDerivation hb κ).leibniz, T'.P.isEquivariant_formDerivation _,
      fun x ↦ (AffineTorsor.formDerivation_algebraMap _ x).trans (map_zero _).symm⟩
  obtain ⟨G, hG⟩ := hE.exists_hom s.homOverlap hκ
    (v := Algebra.TensorProduct.map (inlAlgHom k R' R') (AlgHom.id k C.A)) fun b ↦ by simp
  let θ : AffineTorsor.Hom (AlgHom.id k _) E.P E.P := s.homOverlap.extend (fun _ ↦ rfl) G
  have hθ (a) : θ.toAlgHom (s.map a) =
      s.map a + paramHom E.P (inr 1) * s.map (T'.P.rowDerivation hb κ a) :=
    (s.homOverlap.extend_apply _ G a).trans (hG a)
  have hr (a) : r.map (θ.toAlgHom a) = r.map a :=
    DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom (s.homOverlap.ext_of_apply
      (e := r.homOverlap.comp θ fun _ ↦ rfl) (e' := r.homOverlap) fun a ↦ by
        have hε : r.map (paramHom E.P (inr 1)) = 0 :=
          (r.homOverlap.apply_paramHom _).trans (by simp)
        show r.map (θ.toAlgHom (s.map a)) = r.map (s.map a)
        rw [hθ, map_add, map_mul, hε, zero_mul, add_zero])) a
  refine ⟨⟨E.P₀, E.P₁, E.P, E.ι₀, θ.comp E.ι₁ fun _ ↦ rfl⟩, ⟨r.map₀, r.map₁, r.map,
    r.map_algebraMap₀, r.map_algebraMap₁, r.map_algebraMap, r.isEquivariant₀, r.isEquivariant₁,
    r.isEquivariant, r.comm₀, AlgHom.ext fun a ↦ (hr _).trans (hom_map_ι₁ r a)⟩,
    fun {R _ _ f T} h {g} F hF ↦ ?_⟩
  simp only [Hom.maps, Prod.mk.injEq] at hF
  obtain ⟨δ₀, h₀, e₀⟩ := exists_isTorsorDerivation (g := h.hom₀) (r := r.hom₀) (s := s.hom₀)
    (DFunLike.congr_fun hrs.1) F.hom₀ (DFunLike.congr_fun hF.1)
  obtain ⟨δ₁, h₁, e₁⟩ := exists_isTorsorDerivation (g := h.hom₁) (r := r.hom₁) (s := s.hom₁)
    (DFunLike.congr_fun hrs.2.1) F.hom₁ (DFunLike.congr_fun hF.2.1)
  obtain ⟨δ, h₂, e₂⟩ := exists_isTorsorDerivation (g := h.homOverlap) (r := r.homOverlap)
    (s := s.homOverlap) (DFunLike.congr_fun hrs.2.2) F.homOverlap (DFunLike.congr_fun hF.2.2)
  have h₃ := h₂.sub (hκ.precomp (g := h.homOverlap) (e := h.homOverlap) fun _ ↦ rfl)
  rw [LinearMap.zero_comp, sub_zero] at h₃
  refine ⟨δ₀, δ₁, δ, _, h₀, h₁, h₂, h₃, fun a ↦ ?_, fun a ↦ ?_, fun a ↦ (sub_add_cancel _ _).symm⟩
  · refine hE.eq_of_epsilon_mul_eq s.homOverlap (add_left_cancel
      ((e₂ (T.ι₀.toAlgHom a)).symm.trans ((hom_map_ι₀ F a).trans ?_)))
    rw [show F.map₀ a = _ from e₀ a, map_add, map_mul]
    exact congrArg₂ (· + ·) ((hom_map_ι₀ s _).symm.trans (congrArg s.map (hom_map_ι₀ h a).symm))
      (congrArg₂ (· * ·) (ι₀_paramHom E _) (hom_map_ι₀ s _).symm)
  · refine sub_eq_iff_eq_add.2 (hE.eq_of_epsilon_mul_eq s.homOverlap (add_left_cancel
      ((e₂ (T.ι₁.toAlgHom a)).symm.trans ((hom_map_ι₁ F a).trans ?_))))
    have h₄ (x) : θ.toAlgHom (E.ι₁.toAlgHom (s.map₁ x)) = s.map (T'.ι₁.toAlgHom x) +
        paramHom E.P (inr 1) * s.map (T'.P.rowDerivation hb κ (T'.ι₁.toAlgHom x)) := by
      rw [← hom_map_ι₁ s, hθ]
    have h₅ : θ.toAlgHom (paramHom E.P (inr 1)) = paramHom E.P (inr 1) := θ.map_algebraMap _
    have h₆ : paramHom E.P (inr 1) * paramHom E.P (inr 1) = 0 := by
      rw [← map_mul, inr_mul_inr, map_zero]
    show θ.toAlgHom (E.ι₁.toAlgHom (F.map₁ a)) = s.map (h.map (T.ι₁.toAlgHom a)) +
      paramHom E.P (inr 1) * s.map (T'.ι₁.toAlgHom (δ₁ a) +
        T'.P.rowDerivation hb κ (h.map (T.ι₁.toAlgHom a)))
    rw [show F.map₁ a = s.map₁ (h.map₁ a) + paramHom E.P₁ (inr 1) * s.map₁ (δ₁ a) from e₁ a,
      map_add, map_mul, map_add, map_mul, ι₁_paramHom, h₅, h₄, h₄, hom_map_ι₁ h, map_add]
    linear_combination (s.map (T'.P.rowDerivation hb κ (T'.ι₁.toAlgHom (δ₁ a)))) * h₆

end Deformation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {S R : Type u} [CommRing S]
  [Algebra k S] [CommRing R] [Algebra k R] {n : ℕ} {d : Fin n → Fin n → H}
  {b : Basis (Fin n) k (PointDerivation k H)}

/-- **Every class is a Kodaira–Spencer class** on a chart smooth over the stack of bundles. -/
theorem Hom.exists_isKodairaSpencer {T : TwoChartTorsor H C.toTwoChartCurve S} (M : Model T)
    {z : Bun X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hz : Bun.toBase.IsSchematicAt (@IsAffineHom ⊓ @Smooth) z) (u : M.obj ⟶ z) [IsIso u]
    {f : S →ₐ[k] R} {T' : TwoChartTorsor H C.toTwoChartCurve R} (h : Hom f T T')
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    (κ : T'.P.rows fun i l ↦ antipode k (d l i)) :
    ∃ w : S →ₗ[k] R, (∀ r s, w (r * s) = f r * w s + f s * w r) ∧ h.IsKodairaSpencer hb w κ := by
  obtain ⟨D, q, hD⟩ := exists_deformation hb T' κ
  have h1 : Function.Surjective (fstHom k R R) := fun x ↦ ⟨inl x, rfl⟩
  have h2 : IsNilpotent (RingHom.ker (fstHom k R R)) := ⟨2, kerIdeal_sq R R⟩
  obtain ⟨g, F, hg, hF⟩ := M.exists_hom_lift hz u h1 h2 h q
  refine ⟨_, fun a b ↦ ?_, hD h F hF⟩
  show (g (a * b)).snd = f a * (g b).snd + f b * (g a).snd
  simp [← hg, mul_comm]

end ClassicalLanglands.BunG.TwoChartTorsor
