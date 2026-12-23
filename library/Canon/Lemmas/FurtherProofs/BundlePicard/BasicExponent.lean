/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.DeterminantRoot
import Canon.Lemmas.FurtherProofs.BasicBundle.CoefficientDet
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.FrameTensor
import Canon.Lemmas.FurtherProofs.BasicBundle.DynkinIndex
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.DeterminantVacuum
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.TwistClass
import Canon.Lemmas.FurtherProofs.BasicBundle.VacuumModule
import Canon.Lemmas.FurtherProofs.BundlePicard.CocycleExponent
import Canon.Lemmas.FurtherProofs.BundlePicard.LineFrames
import Canon.Lemmas.FurtherProofs.BundlePicard.LongRootForm
import Canon.Lemmas.FurtherProofs.BundlePicard.VacuumExponent

/-!
# The exponent of a root of determinant bundles

A power of a root of determinant bundles is inverse to the determinant of cohomology of a
representation.  So the units that compare its frames over the bundles glued by words are, up to
this power, inverse to the values of a vacuum, and these are known for the words whose simple pole
cancels.

## Main results

* `HopfAlgebra.CellDatum.WordCocycle.IsFrame.exists_vacuum`: the units and the values of a vacuum.
* `HopfAlgebra.CellDatum.WordCocycle.IsFrame.coe_exponent`: **the exponent at a root** is the value
  of the form, so `1` or `-1` at a long one.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct StatementNotions
open AlgebraicGeometry.Scheme.Modules (IsGenerator structureModule)
open LieAlgebra.AffineLaurent (evalForm)
open scoped Polynomial
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace AlgebraicGeometry.StackModule

/-- A module that is isomorphic to the structure sheaf has generators that agree. -/
theorem exists_isGenerator_of_iso {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {p : Y ⥤ Over B}
    {L : StackModule p} (φ : L ≅ const p (structureModule B)) :
    ∃ σ : ∀ y, Γ(L.obj y, ⊤), (∀ y, IsGenerator _ (σ y)) ∧
      ∀ {y' y : Y} (f : y' ⟶ y), restrictSection L f (σ y) = σ y' := by
  refine ⟨fun y => (φ.inv.app y).app ⊤
    (Scheme.Modules.pullbackSectionHom (p.obj y).hom _ (V := ⊤) le_rfl (oneSection B)), fun y => ?_,
    fun {y' y} f => ?_⟩
  · have : IsIso (φ.inv.app y) :=
      ⟨φ.hom.app y, congr(($φ.inv_hom_id).app y), congr(($φ.hom_inv_id).app y)⟩
    exact isGenerator_app _ ((isGenerator_oneSection B).pullback_top _)
  · exact (restrictSection_naturality f φ.inv _).trans
      (congrArg ((φ.inv.app y').app ⊤) (restrictSection_const f _ _))

end AlgebraicGeometry.StackModule

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {R : Type u} [CommRing R] [Algebra k R]
  {g : Points k H (R ⊗[k] C.toTwoChartCurve.A)}
  {M L : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of k))))}

/-- The powers of the multiple of a section by a parameter. -/
theorem powSection_paramSmul (r : R) (x : Γ(L.obj (gluedBundle C g), ⊤)) (m : ℕ) :
    L.powSection (paramSmul r x) m = paramSmul (r ^ m) (L.powSection x m) :=
  (StackModule.powSection_smul _ x m).trans (congrArg (· • L.powSection x m) (map_pow _ r m).symm)

/-- Products of multiples of sections by parameters. -/
theorem tmul_paramSmul (r s : R) (x : Γ(L.obj (gluedBundle C g), ⊤))
    (y : Γ(M.obj (gluedBundle C g), ⊤)) :
    Scheme.Modules.tmul (paramSmul r x) (paramSmul s y) =
      paramSmul (M := L.tensor M) (r * s) (Scheme.Modules.tmul x y) := by
  refine (Scheme.Modules.smul_tmul_left _ _ _).trans ((congrArg _
    (Scheme.Modules.tmul_smul_right _ _ _)).trans ((smul_smul _ _ _).trans ?_))
  exact congrArg (· • Scheme.Modules.tmul x y) (map_mul _ r s).symm

end ClassicalLanglands.BunG

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {ℓ : ℕ}

/-- The value of a linear form at a word whose letters vanish. -/
theorem VacuumModule.value_eq_of_forall_eq_zero (N : D.VacuumModule hκ hκs ℓ)
    (ψ : Module.Dual ℂ N.V) {C : TwoChartCurve ℂ} (E : C.Disc) {w : List (ι × ℂ ⊗[ℂ] C.A)}
    (hw : ∀ p ∈ w, p.2 = 0) : N.value E ψ w = ψ N.v₀ := by
  rw [N.value_eq_wordApply]
  congr 1
  induction w with
  | nil => rfl
  | cons p w ih =>
    refine Eq.trans ?_ (ih fun q hq => hw q (List.mem_cons_of_mem _ hq))
    refine (LieAlgebra.expSum_eq_sum (N := 1) (by simp [hw p List.mem_cons_self])).trans ?_
    simp
    rfl

variable [Algebra.FinitePresentation ℂ H] {Z : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve Z.hom] {C : TwoChartCover Z.hom}
  {M L : StackModule (Bun.toBase (C := Z) (G := (Spec (.of H)).asOver (Spec (.of ℂ))))}

/-- The units that compare the frames of a line bundle with the values of a vacuum. -/
theorem WordCocycle.IsFrame.exists_units (N : D.VacuumModule hκ hκs ℓ) (ψ : Module.Dual ℂ N.V)
    (E : C.toTwoChartCurve.Disc) {m : ℕ} (φ : (L.tensorPow m).tensor M ≅
      StackModule.const _ (structureModule (Spec (CommRingCat.of ℂ))))
    (hM : M.IsLineBundle)
    {e' : ∀ W : D.WordBundle C, Γ(M.obj W.M.obj, ⊤)} (he' : ∀ W, IsGenerator _ (e' W))
    (h' : ∀ (W W' : D.WordBundle C) (z : Bun Z _) [IsAffine z.base.left] (g : z ⟶ W.M.obj)
      (g' : z ⟶ W'.M.obj), ∃ u : Γ(z.base.left, ⊤)ˣ,
        restrictSection _ g (e' W) =
          (show Γ((Bun.toBase.obj z).left, ⊤) from u.val) • restrictSection _ g' (e' W') ∧
        g.base.left.appTop (W.function E N ψ) = u.val * g'.base.left.appTop (W'.function E N ψ))
    {τ : D.WordCocycle C.toTwoChartCurve}
    {e : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
      Γ(L.obj (gluedBundle C (D.word w)), ⊤)} (h : τ.IsFrame L e) :
    ∃ F : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (_ : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)), Rˣ,
      ∀ {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R'] (f : R →ₐ[ℂ] R')
        {w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)} {w' : List (ι × R' ⊗[ℂ] C.toTwoChartCurve.A)}
        {u₀ u₁}, C.toTwoChartCurve.Carries u₀ u₁ (paramMap H _ f (D.word w)) (D.word w') →
        f (F w) * N.value E ψ w' =
          τ.unit (mapWord _ f w) w' u₀ u₁ ^ m * F w' * f (N.value E ψ w) := by
  obtain ⟨σ, hσ, hσ'⟩ := StackModule.exists_isGenerator_of_iso φ
  let W {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)) :
    D.WordBundle C := ⟨R, w, _, TwoChartTorsor.isGluedBy_iff.2
      ⟨_, _, TwoChartTorsor.isTransition_glue (D.word w)⟩, gluedModel C (D.word w)⟩
  let e₁ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)) :
    Γ(M.obj (gluedBundle C (D.word w)), ⊤) := e' (W w)
  let s {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)) :
      Γ(((L.tensorPow m).tensor M).obj (gluedBundle C (D.word w)), ⊤) :=
    Scheme.Modules.tmul (L.powSection (e w) m) (e₁ w)
  have hs {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)) :
      IsGenerator _ (s w) :=
    (StackModule.isGenerator_powSection (h.isGenerator w) m).tmul (he' (W w))
  refine ⟨fun w => (exists_paramSmul_eq (hσ _) (hs w)).choose,
    fun {R R'} _ _ _ _ f {w w' u₀ u₁} hf => ?_⟩
  have hF := (exists_paramSmul_eq (hσ _) (hs w)).choose_spec
  have hF' := (exists_paramSmul_eq (hσ _) (hs w')).choose_spec
  set F := (exists_paramSmul_eq (hσ _) (hs w)).choose
  set F' := (exists_paramSmul_eq (hσ _) (hs w')).choose
  have : IsAffine (gluedBundle C (D.word w')).base.left :=
    inferInstanceAs (IsAffine (Spec (.of R')))
  obtain ⟨u, hu, hu'⟩ := h' (W w) (W w') (gluedBundle C (D.word w')) (gluedMap C f hf) (𝟙 _)
  obtain ⟨r, hr⟩ : ∃ r : R', (gluedModel C (D.word w')).function r = u.val :=
    (Scheme.ΓSpecIso (CommRingCat.of R')).symm.commRingCatIsoToRingEquiv.surjective u.val
  set t := τ.unit (mapWord _ f w) w' u₀ u₁ with ht
  have hu₁ : restrictSection M (gluedMap C f hf) (e₁ w) = paramSmul r (e₁ w') :=
    hu.trans ((congrArg _ (restrictSection_id hM (e₁ w'))).trans
      (congrArg (fun x : Γ((Bun.toBase.obj (gluedBundle C (D.word w'))).left, ⊤) => x • e₁ w')
        hr.symm))
  have h1 : restrictSection _ (gluedMap C f hf) (s w) = paramSmul (t.val ^ m * r) (s w') := by
    refine (restrictSection_tmul _ _ _).trans ?_
    rw [hu₁, StackModule.restrictSection_powSection]
    refine (congrArg (Scheme.Modules.tmul · (paramSmul r (e₁ w'))) ((congrArg (L.powSection · m)
      (h.restrict_eq f hf)).trans (powSection_paramSmul _ _ m))).trans ?_
    exact tmul_paramSmul _ _ _ _
  have h2 : f F = t.val ^ m * r * F' := by
    refine paramSmul_injective (hσ (gluedBundle C (D.word w'))) ?_
    dsimp only
    rw [mul_paramSmul, hF', ← h1, ← hF, restrictSection_paramSmul, hσ']
  have h3 : f (N.value E ψ w) = r * N.value E ψ w' := by
    have h4 := (gluedModel C (D.word w)).appTop_function (gluedModel C (D.word w'))
      ((TwoChartTorsor.isTransition_glue (D.word w)).exists_hom
        (TwoChartTorsor.isTransition_glue (D.word w')) f u₀ u₁ hf).choose (N.value E ψ w)
    refine (Scheme.ΓSpecIso (CommRingCat.of R')).symm.commRingCatIsoToRingEquiv.injective
      (h4.symm.trans (hu'.trans ?_))
    rw [← hr]
    exact (map_mul (gluedModel C (D.word w')).function r _).symm
  rw [h2, h3]
  ring

variable [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)] [Module.Finite ℤ X]
  (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) {I : Type} [Fintype I] [DecidableEq I]
  {A : LieAlgebra.AffineDatum I (PointDerivation ℂ H)}
  (hA : ∀ a, ∃ c : I → ℤ, c ≠ 0 ∧ ∀ i, ⁅A.gen.h i, D.rootVector a⁆ = c i • D.rootVector a)

include hD hA in
/-- The units of a root of determinant bundles are inverse to the values of a vacuum. -/
theorem WordCocycle.IsFrame.exists_vacuum (hL : FurtherNotions.IsDeterminantRoot Z A.form L)
    {L₀ : Z.left.Modules} (hL₀ : Scheme.Modules.IsLocallyFreeOfRank 1 L₀) {l : Γ(L₀, C.U₁)}
    (hl : Scheme.Modules.IsGenerator L₀ l)
    (hLC : ∀ s : Γ(L₀, C.U₀ ⊓ C.U₁), ∃! c : Γ(L₀, C.U₀) × Γ(L₀, C.U₁),
      L₀.res inf_le_left c.1 + L₀.res inf_le_right c.2 = s)
    {τ : D.WordCocycle C.toTwoChartCurve}
    {e : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
      Γ(L.obj (gluedBundle C (D.word w)), ⊤)}
    (h : τ.IsFrame L e) (E : C.toTwoChartCurve.Disc) :
    ∃ m ≠ 0, ∃ (N : D.VacuumModule A.form_inv A.form_symm m) (ψ : Module.Dual ℂ N.V), ψ N.v₀ = 1 ∧
      ∀ {w : List (ι × ℂ ⊗[ℂ] C.toTwoChartCurve.A)} {u₀ u₁},
        C.toTwoChartCurve.Carries u₀ u₁ (D.word w) (D.word []) →
          (τ.unit w [] u₀ u₁ : ℂ) ^ m * N.value E ψ w = 1 := by
  obtain ⟨V, m, hm, hV⟩ := A.exists_traceForm_eq
  have h3 := D.nonempty_vacuumModule (hκ := A.form_inv) (hκs := A.form_symm) hA rfl m
  obtain ⟨N⟩ := h3
  have h4 := exists_theta E hL₀ hl hLC V hV N
  obtain ⟨ψ, -, hψ₀, e', he', h'⟩ := h4
  have h5 := (Bun.nonempty_iso_normalisedDet_iff hL₀ V (Module.finBasis ℂ V)
    (D.det_coeff_eq_one hD V _) (hL.1.tensorPow m)).1 (hL.2 V m hV)
  have hDet : (Bun.detCohomologyModule V L₀).IsLineBundle := by
    rw [Bun.detCohomologyModule_eq V hL₀.isVectorBundle]
    exact (Bun.repFamily V hL₀.isVectorBundle).isLineBundle_detModule _
  have h6 := h.exists_units N ψ E h5.some hDet he' h'
  obtain ⟨F, hF⟩ := h6
  refine ⟨m, hm, N, ψ, hψ₀, fun {w u₀ u₁} hw => ?_⟩
  have hval : N.value E ψ ([] : List (ι × ℂ ⊗[ℂ] C.toTwoChartCurve.A)) = 1 :=
    (N.value_eq_of_forall_eq_zero ψ E (by simp)).trans hψ₀
  let v := w.map (Prod.map id (Algebra.TensorProduct.lid ℂ C.toTwoChartCurve.A))
  let W : List (ι × ℂ[X] ⊗[ℂ] C.toTwoChartCurve.A) := paramWord Polynomial.X v
  have hW₀ : mapWord C.toTwoChartCurve.A (Polynomial.aeval (0 : ℂ)) W = paramWord 0 v := by
    rw [mapWord_paramWord, Polynomial.aeval_X]
  have hW₁ : mapWord C.toTwoChartCurve.A (Polynomial.aeval (1 : ℂ)) W = w := by
    rw [mapWord_paramWord, Polynomial.aeval_X, paramWord_map_lid]
  have hz (p) (hp : p ∈ mapWord C.toTwoChartCurve.A (Polynomial.aeval (0 : ℂ)) W) : p.2 = 0 :=
    eq_zero_of_mem_paramWord_zero (hW₀ ▸ hp)
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.1 (F W).isUnit
  have h₀ := hF (Polynomial.aeval (0 : ℂ)) (w := W) (w' := []) (u₀ := 1) (u₁ := 1)
    (ClassicalLanglands.Picard.TwoChartCurve.carries_one
      ((D.map_word _ W).trans (D.word_eq_one hz)))
  have h₁ := hF (Polynomial.aeval (1 : ℂ)) (w := W) (w' := []) (u₀ := u₀) (u₁ := u₁)
    ((congrArg (C.toTwoChartCurve.Carries u₀ u₁ · (D.word []))
      ((D.map_word _ W).trans (congrArg D.word hW₁))).mpr hw)
  have hv : Polynomial.aeval (1 : ℂ) (N.value E ψ W) = N.value E ψ w :=
    (N.value_map E _ ψ W).symm.trans (congrArg (N.value E ψ) hW₁)
  rw [← hc, Polynomial.aeval_C, ← N.value_map, hval, τ.unit_zero hz (by simp),
    N.value_eq_of_forall_eq_zero ψ E hz, hψ₀, Units.val_one, one_pow, one_mul] at h₀
  rw [← hc, Polynomial.aeval_C, hval, h₀, hv, hW₁, mul_one, mul_right_comm] at h₁
  exact mul_right_cancel₀ (F _).ne_zero (h₁.symm.trans (one_mul _).symm)

include hD hA in
/-- **The exponent of a root of determinant bundles** is the value of the form at the root vectors.
-/
theorem WordCocycle.IsFrame.coe_exponent (hL : FurtherNotions.IsDeterminantRoot Z A.form L)
    {L₀ : Z.left.Modules} (hL₀ : Scheme.Modules.IsLocallyFreeOfRank 1 L₀) {l : Γ(L₀, C.U₁)}
    (hl : Scheme.Modules.IsGenerator L₀ l)
    (hLC : ∀ s : Γ(L₀, C.U₀ ⊓ C.U₁), ∃! c : Γ(L₀, C.U₀) × Γ(L₀, C.U₁),
      L₀.res inf_le_left c.1 + L₀.res inf_le_right c.2 = s)
    {τ : D.WordCocycle C.toTwoChartCurve}
    {e : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
      Γ(L.obj (gluedBundle C (D.word w)), ⊤)}
    (h : τ.IsFrame L e) {E : C.toTwoChartCurve.Disc} {i : ι} {n : ℤ} (hn : τ.HasExponent E i n)
    {p z : C.toTwoChartCurve.A} (hpz : IsDualPair (fun _ : Unit => E.exp) () p z) :
    (n : ℂ) = A.form (D.rootVector i) (D.rootVector (D.opp i)) := by
  obtain ⟨m, hm, N, ψ, hψ, hN⟩ := h.exists_vacuum hD hA hL hL₀ hl hLC E
  have h1 := N.eq_of_value_poleWord E hψ hpz (i := i) (k := -(n * m)) fun α β h0 => by
    have hP : D.poleWord i ((1 : ℂ) ⊗ₜ[ℂ] p) ((1 : ℂ) ⊗ₜ[ℂ] z) α β =
        paramWord 1 (D.poleWord i p z α β) := by
      simp [poleWord, paramWord, tmul_smul, tmul_neg]
    obtain ⟨u₁, hu₁⟩ := WordCocycle.exists_carries_nil E (D := D)
      (w := D.poleWord i ((1 : ℂ) ⊗ₜ[ℂ] p) ((1 : ℂ) ⊗ₜ[ℂ] z) α β) fun s => by
        rw [hP, WordCocycle.expand_word_paramWord]
        exact isRegularWord_poleWord hpz i h0 s
    have h2 := hN hu₁
    rw [hn hpz α β h0 u₁ hu₁, Units.val_zpow_eq_zpow_val, Units.val_mk0, ← zpow_natCast,
      ← zpow_mul] at h2
    rw [zpow_neg, eq_inv_of_mul_eq_one_right h2]
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hm : (m : ℂ) ≠ 0) ?_
  push_cast at h1
  linear_combination -h1

include hD hA in
/-- The exponent of a root of determinant bundles at a long root is `1` or `-1`. -/
theorem WordCocycle.IsFrame.hasExponent (hL : FurtherNotions.IsDeterminantRoot Z A.form L)
    {L₀ : Z.left.Modules} (hL₀ : Scheme.Modules.IsLocallyFreeOfRank 1 L₀) {l : Γ(L₀, C.U₁)}
    (hl : Scheme.Modules.IsGenerator L₀ l)
    (hLC : ∀ s : Γ(L₀, C.U₀ ⊓ C.U₁), ∃! c : Γ(L₀, C.U₀) × Γ(L₀, C.U₁),
      L₀.res inf_le_left c.1 + L₀.res inf_le_right c.2 = s)
    {τ : D.WordCocycle C.toTwoChartCurve}
    {e : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
      Γ(L.obj (gluedBundle C (D.word w)), ⊤)}
    (h : τ.IsFrame L e) (E : C.toTwoChartCurve.Disc) {i : ι}
    (hi : ∀ j, j ≠ D.opp i → -1 ≤ D.P.pairing j i) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧ τ.HasExponent E i n := by
  obtain ⟨n, hn⟩ := τ.exists_hasExponent E i
  by_cases hpz : ∃ p z, IsDualPair (fun _ : Unit => E.exp) () p z
  swap
  · exact ⟨1, .inl rfl, fun h => (hpz ⟨_, _, h⟩).elim⟩
  obtain ⟨p, z, hpz⟩ := hpz
  refine ⟨n, ?_, hn⟩
  obtain ⟨k, hk⟩ := D.exists_mul_form_eq_one (A := A) (fun a => by
    obtain ⟨c, -, hc⟩ := hA a
    exact ⟨fun i => c i, fun i => by rw [hc, Int.cast_smul_eq_zsmul]⟩) hi
  rw [← h.coe_exponent hD hA hL hL₀ hl hLC hn hpz] at hk
  exact Int.isUnit_iff.1 (.of_mul_eq_one k (by rw [mul_comm]; exact_mod_cast hk))

end HopfAlgebra.CellDatum
