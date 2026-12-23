/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.DeterminantRoot
import Canon.Lemmas.FurtherProofs.BasicBundle.AtlasFrames
import Canon.Lemmas.FurtherProofs.BasicBundle.AtlasSections
import Canon.Lemmas.FurtherProofs.BasicBundle.CoefficientDet
import Canon.Lemmas.FurtherProofs.BasicBundle.DynkinIndex
import Canon.Lemmas.FurtherProofs.BasicBundle.Reductive
import Canon.Lemmas.FurtherProofs.BasicBundle.SectionsAreVacua
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.DeterminantVacuum
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.LineCover
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.TwistClass
import Canon.Lemmas.FurtherProofs.BasicBundle.ThetaFrames
import Canon.Lemmas.FurtherProofs.BasicBundle.TransitionFactor
import Canon.Lemmas.FurtherProofs.BasicBundle.VacuumModule
import Canon.Lemmas.FurtherProofs.BasicBundle.WordAtlas
import Canon.Lemmas.FurtherProofs.BasicBundle.WordZeros

/-!
# Roots of determinant bundles on the stack of bundles

On a curve with a vacuum of level one the stack of bundles of a simply connected simple group has a
root of determinant bundles, and the sections of its powers are the vacua.

## Main results

* `HopfAlgebra.CellDatum.exists_isDeterminantRoot`: the line bundle, from an atlas of words.
* `FurtherProofs.VerlindeRow.exists_isDeterminantRoot`: **the line bundle of a curve.**
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct
open LieAlgebra LieAlgebra.AffineLaurent
open ClassicalLanglands ClassicalLanglands.BunG StackVerlinde.Bridge
open ClassicalLanglands.Picard (TwoChartCover)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum ℂ H ι X Y}
  {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom] {C : TwoChartCover Z.hom}
  [ConnectedSpace (PrimeSpectrum H)] [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)]
  [Module.Finite ℤ X] (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)
  {I : Type} [Fintype I] [DecidableEq I] {A : AffineDatum I (PointDerivation ℂ H)}
  (hA : ∀ a, ∃ c : I → ℤ, c ≠ 0 ∧ ∀ i, ⁅A.gen.h i, D.rootVector a⁆ = c i • D.rootVector a)
  {hκ : A.form.lieInvariant (PointDerivation ℂ H)} {hκs : A.form.IsSymm}
  (E : C.toTwoChartCurve.Disc)

include hD hA in
/-- **Roots of determinant bundles.** If there is a vacuum of level one, then the stack of bundles
has a root of determinant bundles with the vacua of all levels for the sections of its powers. The
section of a vacuum is zero at the bundle of a word exactly if its value at the word is. -/
theorem exists_isDeterminantRoot {L : Z.left.Modules}
    (hL : Scheme.Modules.IsLocallyFreeOfRank 1 L) {l : Γ(L, C.U₁)}
    (hl : Scheme.Modules.IsGenerator L l)
    (hLC : ∀ s : Γ(L, C.U₀ ⊓ C.U₁), ∃! c : Γ(L, C.U₀) × Γ(L, C.U₁),
      L.res inf_le_left c.1 + L.res inf_le_right c.2 = s)
    (N₁ : D.VacuumModule hκ hκs 1) {φ : Module.Dual ℂ N₁.V} (hφ : φ ∈ N₁.vacua E) (hφ₀ : φ ≠ 0) :
    ∃ ℒ : StackModule (Bun.toBase (C := Z)
        (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of ℂ)))),
      FurtherNotions.IsDeterminantRoot Z A.form ℒ ∧
      ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), ∃ e : (ℒ.tensorPow ℓ).sections ≃+ N.vacua E,
        (∀ (c : ℂ) s, e ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c • s) = c • e s) ∧
        ∀ {T : TwoChartTorsor H C.toTwoChartCurve ℂ} (M : Model T) {w}, T.IsGluedBy (D.word w) →
          ∀ s, s.1 M.obj = 0 ↔ N.value E (e s) w = 0 := by
  have hfac (w w' : List (ι × ℂ ⊗[ℂ] C.toTwoChartCurve.A))
      (h : C.toTwoChartCurve.GluesSame (D.word w) (D.word w')) :=
    D.exists_factor hD (fun a => by
      obtain ⟨c, -, hc⟩ := hA a
      exact ⟨fun i => c i, fun i => by rw [hc, Int.cast_smul_eq_zsmul]⟩) E N₁ h
  have h1 := exists_wordAtlas (C := C) (isReductive_of_isKilling (k := ℂ) (H := H)) hD E hfac
  obtain ⟨a, J, W, m, v, ha, hsm, hne, hm, hv, hvW, hreg⟩ := h1
  have h2 := A.exists_traceForm_eq
  obtain ⟨V₀, m₀, hm₀, hV₀⟩ := h2
  have h3 := D.nonempty_vacuumModule (hκ := hκ) (hκs := hκs) hA rfl m₀
  obtain ⟨N₀⟩ := h3
  have h4 := exists_theta E hL hl hLC V₀ hV₀ N₀
  obtain ⟨ψ, hψ, hψ₁, e, he, he'⟩ := h4
  have hψ₀ : ψ ≠ 0 := fun h => one_ne_zero (hψ₁.symm.trans (by rw [h]; rfl))
  have hθ : N₀.IsTheta E ψ := VacuumModule.isTheta_of_frames hψ fun W W' z _ g g' =>
    (he' W W' z g g').imp fun u hu => hu.2
  have h5 := exists_frameCocycle hfac ha hv N₁ hφ (hreg _ _ _ hφ hφ₀) hm₀ N₀ hθ
    (hreg _ _ _ hψ hψ₀)
  obtain ⟨c, hc⟩ := h5
  have hDet (V : FDComod ℂ H) : (Bun.detCohomologyModule V L).IsLineBundle := by
    rw [Bun.detCohomologyModule_eq V hL.isVectorBundle]
    exact (Bun.repFamily V hL.isVectorBundle).isLineBundle_detModule _
  refine ⟨c.line ha, ⟨c.isLineBundle_line ha, fun V n hV => ?_⟩, fun ℓ N => ?_⟩
  · have h6 := D.nonempty_vacuumModule (hκ := hκ) (hκs := hκs) hA rfl n
    obtain ⟨N⟩ := h6
    have h7 := exists_theta E hL hl hLC V hV N
    obtain ⟨χ, hχ, hχ₁, e, he, he'⟩ := h7
    have hχ₀ : χ ≠ 0 := fun h => one_ne_zero (hχ₁.symm.trans (by rw [h]; rfl))
    have h8 := exists_isGenerator ha W m hm (hreg _ _ _ hχ hχ₀) (fun i => hvW i n N χ)
      (fun z g g' => hc z g g' n N χ hχ) (hDet V) e he he'
    obtain ⟨e₁, he₁, he₁'⟩ := h8
    exact (Bun.nonempty_iso_normalisedDet_iff hL V (Module.finBasis ℂ V)
      (D.det_coeff_eq_one hD V _) ((c.isLineBundle_line ha).tensorPow n)).2
      (c.nonempty_iso_const ha (hDet V) he₁ fun g g' => he₁' _ g g')
  · have h10 (F) (hF : F ∈ (c ^ ℓ).functions) : ∃ χ ∈ N.vacua E, F = v ℓ N χ := by
      obtain ⟨G, hG, hG'⟩ := exists_wordFunction hfac ha hv N₁ hφ hm₀ N₀ hθ hc hF
        (hreg _ _ _ hφ hφ₀) (hreg _ _ _ hψ hψ₀) N
      obtain ⟨χ, hχ, hχ'⟩ := exists_mem_vacua hD E N₁ hφ hφ₀ N₀ hψ hψ₀ N G hG
      exact ⟨χ, hχ, hG' χ hχ'⟩
    have h11 := exists_sections_addEquiv ha hm N (fun i => hvW i ℓ N) (hreg ℓ N)
      (fun z g g' => hc z g g' ℓ N) h10
    obtain ⟨e, he, he'⟩ := h11
    refine ⟨e, he, fun M w hw s => ?_⟩
    obtain ⟨g⟩ := M.nonempty_hom_atlas ha
    exact (he' g s).trans (hv.appTop_eq_zero_iff hfac g hw (e s).2)

end HopfAlgebra.CellDatum

namespace FurtherProofs.VerlindeRow

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] [LieAlgebra.IsSimple ℂ (PointDerivation ℂ B)]
  {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum ℂ B ι X Y)
  {I : Type} [Fintype I] [DecidableEq I] {A : AffineDatum I (PointDerivation ℂ B)}
  (hA : ∀ a, ∃ c : I → ℤ, c ≠ 0 ∧ ∀ i, ⁅A.gen.h i, D.rootVector a⁆ = c i • D.rootVector a)
  {C : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve C.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ C} {t : _} (ht : IsUniformizerAt x t)

/-- The vacua of the first chart are those of the curve at the point. -/
theorem vacua_vacuumModule [FiniteDimensional ℂ (PointDerivation ℂ B)] {P : TwoChartCover C.hom}
    (hP : P.U₀ = puncture x) {E : P.toTwoChartCurve.Disc}
    (hE : ∀ a : Γ(C.left, P.U₀ ⊓ P.U₁),
      E.exp a = ht.laurentExpansion (@toRational C _ (P.U₀ ⊓ P.U₁) P.nonempty_inf a))
    {K : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : A.LevelModule (K : ℂ) V} {v : V}
    (h : A.IsIntegrable ρ 0 v) : (h.vacuumModule D hA (hκ := A.form_inv)
      (hκs := A.form_symm)).vacua E = curveVacua ht ρ := by
  have := P.nonempty_inf
  have : Nonempty P.U₀ := P.nonempty_inf.map fun x => ⟨x.1, x.2.1⟩
  have key {s : Γ(C.left, puncture x)} {a : Γ(C.left, P.U₀)}
      (h : toRational (puncture x) s = toRational P.U₀ a) :
      E.exp (P.toTwoChartCurve.i₀ a) = ht.laurentExpansion (toRational (puncture x) s) :=
    (hE _).trans (congrArg _ ((toRational_map (homOfLE inf_le_left) a).trans h.symm))
  let f (φ : Module.Dual ℂ V) (y : PointDerivation ℂ B) (u : V) (c : LaurentSeries ℂ) : ℂ :=
    φ (ρ.toLieHom (loop A.form_inv A.form_symm (c ⊗ₜ y)) u)
  exact Submodule.ext fun φ => ⟨fun h y s u =>
    (congrArg (f φ y u) (key (toRational_map (eqToHom hP) s).symm)).symm.trans (h _ y u),
    fun h a y u => (congrArg (f φ y u) (key (toRational_map (eqToHom hP.symm) a))).trans (h y _ u)⟩

include hA in
/-- **Roots of determinant bundles.** On a curve with a vacuum of level one there is a root of
determinant bundles, and the sections of its powers are the vacua. -/
theorem exists_isDeterminantRoot [Algebra.FiniteType ℂ B] [ConnectedSpace (PrimeSpectrum B)]
    [Module.Finite ℤ X] (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)
    {V₁ : Type} [AddCommGroup V₁] [Module ℂ V₁] {ρ₁ : A.LevelModule ((1 : ℕ) : ℂ) V₁} {v₁ : V₁}
    (h₁ : A.IsIntegrable ρ₁ 0 v₁) (hvac : curveVacua ht ρ₁ ≠ ⊥) :
    ∃ ℒ : StackModule (Bun.toBase (C := C)
        (G := (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of ℂ)))),
      FurtherNotions.IsDeterminantRoot C A.form ℒ ∧
      ∀ (h : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : A.LevelModule (h : ℂ) V) (v : V),
        A.IsIntegrable ρ 0 v →
        ∃ e : (ℒ.tensorPow h).sections ≃+ curveVacua ht ρ,
          ∀ (c : ℂ) s, e ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c • s) = c • e s := by
  have : Algebra.FinitePresentation ℂ B := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have h1 := BasicBundle.Theta.exists_twoChartCover_line x
  obtain ⟨P, L, l, hP, hL, hl, hLC⟩ := h1
  have h2 := exists_disc ht hP
  obtain ⟨E, hE⟩ := h2
  obtain ⟨φ, hφ, hφ₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hvac
  have h3 := CellDatum.exists_isDeterminantRoot hD hA E hL hl hLC
    (h₁.vacuumModule D hA (hκ := A.form_inv) (hκs := A.form_symm))
    ((vacua_vacuumModule D hA ht hP hE h₁).ge hφ) hφ₀
  obtain ⟨ℒ, hℒ, hsec⟩ := h3
  refine ⟨ℒ, hℒ, fun h V _ _ ρ v hv => ?_⟩
  exact vacua_vacuumModule D hA ht hP hE hv ▸ (hsec h (hv.vacuumModule D hA)).imp fun _ he => he.1

end FurtherProofs.VerlindeRow
