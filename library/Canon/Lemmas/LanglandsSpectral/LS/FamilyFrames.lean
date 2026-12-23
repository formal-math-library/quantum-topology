import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Model
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.HomMaps
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.ConnectionDescent
import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionFamily

/-!
# Frames of bundles with connection over fields

A family of torsors whose inverse images at close points are identified after a map of parameters
has a connection at each rational point of the new parameters. So, where families descend to
parameters of finite type, bundles with connection over fields have frames at one twist.

## Main results

* `LanglandsSpectral.exists_connection_of_iso`
* `LanglandsSpectral.exists_forall_localSystem_frame_of_descend`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open ReducedPoints Function
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- A family over `R` whose inverse images at close points are identified after `f : R →ₐ[k] R'`
has, at every rational point of `R'`, a fibre with a connection. -/
theorem exists_connection_of_iso {C : TwoChartCover X.hom} {R R' : Type u} [CommRing R]
    [Algebra k R] [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
    {T : TwoChartTorsor H C.toTwoChartCurve R} (M : Model T)
    (ε : (M.E.pullback (firstSnd X ▷ _)).pullback (firstOver X ◁ algHomEquivSpec f) ≅
      (M.E.pullback (firstFst X ▷ _)).pullback (firstOver X ◁ algHomEquivSpec f))
    {T' : TwoChartTorsor H C.toTwoChartCurve R'} (hf : TwoChartTorsor.Hom f T T')
    (x : R' →ₐ[k] k) :
    ∃ (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) X) (_ : P.Connection)
      (Tx : TwoChartTorsor H C.toTwoChartCurve k) (q₀ : _) (q₁ : _),
      IsRealisation (P.pullback (fst X ((Spec (.of k)).asOver (Spec (.of k))))) Tx q₀ q₁ ∧
        Nonempty (TwoChartTorsor.Hom x T' Tx) := by
  let K := (Spec (.of k)).asOver (Spec (.of k))
  have : IsIso K.hom := inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of k))))
  have : IsIso (toUnit K) := by
    have : IsIso ((Over.forget _).map (toUnit K)) := inferInstanceAs (IsIso K.hom)
    exact isIso_of_reflects_iso _ (Over.forget _)
  have : IsIso (fst X K) := by
    rw [← whiskerLeft_fst X (toUnit K), ← rightUnitor_hom]
    infer_instance
  let j := CategoryTheory.inv (fst X K) ≫ X ◁ (algHomEquivSpec x ≫ algHomEquivSpec f)
  obtain ⟨c⟩ := SchemeTorsor.nonempty_connection_pullback_point (algHomEquivSpec f) ε
    (algHomEquivSpec x)
  obtain ⟨Tx, q₀, q₁, h⟩ := exists_isRealisation_family C ((M.E.pullback j).pullback (fst X K))
  let v : (⟨_, q₀, q₁, h⟩ : Model Tx).obj ⟶ M.obj :=
    { base := algHomEquivSpec x ≫ algHomEquivSpec f
      map := (SchemeTorsor.MapOver.ofPullback _ (fst X K)).compOver
        (SchemeTorsor.MapOver.ofPullback M.E j) (IsIso.hom_inv_id_assoc _ _) }
  obtain ⟨g, φ, hφ⟩ := M.exists_map _ v
  obtain rfl : g = x.comp f := algHomEquivSpec.injective
    ((congrArg Bun.Hom.base hφ).trans (algHomEquivSpec_comp x f).symm)
  obtain ⟨hx, -⟩ := hf.exists_factor rfl φ
  exact ⟨_, c, Tx, q₀, q₁, h, ⟨hx⟩⟩

/-- For a group whose families descend to parameters of finite type, bundles with connection over
all fields have frames at one twist. -/
theorem exists_forall_localSystem_frame_of_descend [CharZero k] (C : TwoChartCover X.hom) {n : ℕ}
    {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) (hdet : (Matrix.of c).det = 1)
    (hdesc : ∀ (L : Type u) [CommRing L] [Algebra k L]
      (T : TwoChartTorsor H C.toTwoChartCurve L),
      ∃ (S : Subalgebra k L) (T₀ : TwoChartTorsor H C.toTwoChartCurve S), S.FG ∧
        Nonempty (TwoChartTorsor.Hom S.val T₀ T)) :
    ∃ (m : ℤ) (a : ℕ), ∀ (L : CommAlgCat.{u} k)
      (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (X ⊗ (algSpec (CommRingCat.of k)).obj (op L))), E.ConnectionAlongFst → IsField L →
      ∃ (T : TwoChartTorsor H C.toTwoChartCurve L) (M : Model T)
        (_ : (⟨(Spec (.of L)).asOver (Spec (.of k)), E⟩ :
          Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ M.obj)
        (w : Fin a → T.P₀.rows c × T.P₁.rows c),
        Surjective (T.cech c (m - 1)) ∧ T.IsFrame c m w := by
  obtain ⟨m, a, b, hfr⟩ := exists_forall_frames_of_connection C hc hdet
  refine ⟨m, a, fun L E c hL ↦ ?_⟩
  have : IsAffineHom ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  -- the bundle is a model over `L`; its family and connection descend
  obtain ⟨TL, q₀, q₁, h⟩ := exists_isRealisation_family C (R := L) E
  obtain ⟨S, T₀, hS, ⟨h₀⟩⟩ := hdesc L TL
  obtain ⟨M₀⟩ := nonempty_model T₀
  obtain ⟨S', hS', ⟨ε⟩⟩ := c.exists_subalgebra_iso (S₀ := ⟨S, hS⟩)
    (M₀.map ⟨E, q₀, q₁, h⟩ h₀).map
  let ι : S →ₐ[k] S'.1 := Subalgebra.inclusion hS'
  obtain ⟨T', ⟨hι⟩⟩ := T₀.exists_hom ι
  obtain ⟨hL', -⟩ := hι.exists_factor (χ := S'.1.val) (χ' := S.val) rfl h₀
  have : Algebra.FiniteType k S'.1 := (Subalgebra.fg_iff_finiteType _).mp S'.2
  have : IsDomain L := hL.isDomain
  obtain ⟨g, hg, hgood⟩ := hfr S'.1 T' (exists_connection_of_iso ι M₀ ε hι) (⊥ : Ideal S'.1)
  obtain ⟨y, hy⟩ := hL.mul_inv_cancel (a := S'.1.val g) fun e ↦
    hg (Ideal.mem_bot.2 (Subtype.ext e))
  obtain ⟨hs, ⟨w, hw⟩, -⟩ := hgood L S'.1.val TL hL' (IsUnit.of_mul_eq_one _ hy)
  exact ⟨TL, ⟨E, q₀, q₁, h⟩, 𝟙 _, w, hs, hw⟩

end LanglandsSpectral

end
