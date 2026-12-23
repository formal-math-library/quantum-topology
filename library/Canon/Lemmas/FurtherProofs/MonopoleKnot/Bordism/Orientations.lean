/-
Orientations of the linearised monopole equations on all bordisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SeveralEquations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.ClosureMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.CompositeMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.CylinderComposite
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.OfficialMaps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Commutes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Functions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.Homology
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Winding.Square

/-!
# Orientations on all bordisms

The monopoles on bordisms are counted with signs, which come from orientations of the linearised
equations.  The structure `Orientations` lists what these have to satisfy, so that the maps of
bordisms and the map `U` have their laws.

## Main definitions

* `FurtherProofs.MonopoleKnot.Orientations`: orientations and their laws.
* `FurtherProofs.MonopoleKnot.Orientations.numbers`: the maps of bordisms.

## Main results

* `FurtherProofs.MonopoleKnot.Orientations.commute_of_isCutMatrix`: the map `U` commutes with the
  differential.
* `FurtherProofs.MonopoleKnot.Orientations.cutLaw`: the same, up to a sign.
-/

open scoped Manifold ContDiff
open Set Manifold Module
open MonopoleFloer (matrixEndomorphism)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot Bordism

/-- **Orientations of the linearised monopole equations** on all bordisms, and their laws. -/
structure Orientations where
  /-- The signs over the cylinders. -/
  cylinder : ∀ {Y : FramedSlice} (N : Y.FloerData), N.toSliceDatum.Signs
  isCoherent : ∀ {Y : FramedSlice} (N : Y.FloerData), SliceDatum.IsCoherent N.parity (cylinder N)
  /-- They are those of the differential. -/
  hasOfficialSigns : ∀ {Y : FramedSlice} (N : Y.FloerData),
    N.toSliceDatum.HasOfficialSigns N.orientation (cylinder N)
  /-- They are those of the map `U`. -/
  hasOfficialCutSigns : ∀ {Y : FramedSlice} (N : Y.FloerData) {p : Y.Slice}
    {χ : (Y.Slice → ℂ) → ℂ} {τ f g : MonopoleFloer.Field Y.Slice → ℂ},
    N.toSliceDatum.IsBasepointFactor p χ τ → N.toSliceDatum.IsEquivariantFunction χ f →
      N.toSliceDatum.IsEquivariantFunction χ g → N.toSliceDatum.IsCutFunction f g 3 →
        N.toSliceDatum.HasOfficialCutSigns N.orientation (cylinder N) τ f g
          (frameSign Complex.basisOneI)
  /-- The signs over bordisms. -/
  bordism : ∀ {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} (X : Bordism Y Y'),
    X.SignSystem
  isOfficial_bordism : ∀ {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
    (X : Bordism Y Y'), (bordism X).IsOfficial cylinder
  agreesAlong_refl : ∀ {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
    (X : Bordism Y Y'), (bordism X).AgreesAlong (bordism X) (.refl X.Space) 1
  exists_agreesAlong : ∀ {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
    {X X' : Bordism Y Y'} {i}, X.IsDiffeomorphism X' i →
      ∃ ε : ℤˣ, (bordism X).AgreesAlong (bordism X') i ε
  exists_hasGluedSigns_isComposite : ∀ {l m n : ℕ} {Y : Fin l → FramedSlice}
    {Y' : Fin m → FramedSlice} {Y'' : Fin n → FramedSlice} {X : Bordism Y Y''} {L : Bordism Y Y'}
    {R : Bordism Y' Y''} {j j'} (h : X.IsComposite L R j j'),
      ∃ ε : ℤˣ, h.HasGluedSigns (bordism X) (bordism L) (bordism R) ε
  exists_hasGluedSigns_isClosure : ∀ {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
    {K : FramedSlice} {X : Bordism Y Y'} {L : Bordism (Fin.cons K Y) (Fin.cons K Y')}
    {R : Bordism (fun _ : Fin 1 => K) fun _ : Fin 1 => K} {j j'} (h : X.IsClosure L R j j')
    {D : K.FloerData} (s : D.CriticalClass), (∀ a, a = s) →
      ∃ ε : ℤˣ, h.HasGluedSigns (bordism X) (bordism L) (bordism R) s ε

namespace Orientations

variable (σ : Orientations)
include σ

/-- The signs are those of the complex. -/
theorem isOfficial {Y : FramedSlice} (N : Y.FloerData) : N.IsOfficial (σ.cylinder N) :=
  N.isOfficial (σ.hasOfficialSigns N) (σ.isCoherent N)

/-- **The square of the differential** is zero. -/
theorem boundary_comp_boundary {m : ℕ} {Y : Fin m → FramedSlice} (N : ∀ i, (Y i).FloerData) :
    boundary N ∘ₗ boundary N = 0 :=
  Bordism.boundary_comp_boundary N fun i => ⟨_, σ.hasOfficialSigns (N i), σ.isCoherent (N i)⟩

section Numbers

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {X X' : Bordism Y Y'}

variable (X) in
private theorem isCoherent_bordism : (σ.bordism X).IsCoherent :=
  SignSystem.IsOfficial.isCoherent (σ.isOfficial_bordism X)

variable {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData} {S : X.Structure N N'}
  {f g : Chains N →ₗ[ℤ] Chains N'}

/-- The maps of bordisms commute with the differentials. -/
private theorem boundary_comp (hf : S.IsMap (σ.bordism X) f) :
    boundary N' ∘ₗ f = (1 : ℤˣ) • f ∘ₗ boundary N :=
  (hf.boundary_comp (σ.isOfficial_bordism X) σ.isOfficial (σ.boundary_comp_boundary N)
    (σ.boundary_comp_boundary N')).trans (one_smul _ _).symm

/-- Different choices have the same effect on homology. -/
private theorem agreeOnHomology (hf : S.IsMap (σ.bordism X) f) (hg : S.IsMap (σ.bordism X) g) :
    AgreeOnHomology (boundary N) (boundary N') f g :=
  hf.agreeOnHomology Model.exists_isRegularOver
    (fun hi M _ hP => SignSystem.IsCoherent.isInvariant (σ.isCoherent_bordism X) hi M
      hP.isCylindrical) (σ.agreesAlong_refl X)
    (SignSystem.IsOfficial.agreeOnHomology (σ.isOfficial_bordism X) σ.isOfficial) hg

/-- Diffeomorphisms carry the choices along. -/
private theorem exists_isMap_of_isDiffeomorphism {j} (hj : X.IsDiffeomorphism X' j) : ∃ ε : ℤˣ,
    ∀ {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData} (S : X.Structure N N')
      (S' : X'.Structure N N'), S.bundle.AgreesAlong S'.bundle j →
        ∃ f, S.IsMap (σ.bordism X) f ∧ S'.IsMap (σ.bordism X') (ε • f) :=
  hj.exists_isMap Model.exists_isRegularOver (fun hi _ _ M _ hP =>
    SignSystem.IsCoherent.isInvariant (σ.isCoherent_bordism _) hi M hP.isCylindrical)
      σ.exists_agreesAlong

end Numbers

/-- **The maps of bordisms** and their laws. -/
def numbers : Numbers where
  IsMap {_ _ _ _ X _ _} S f := S.IsMap (σ.bordism X) f
  exists_isMap S := S.exists_isMap _
  boundary_comp_boundary := σ.boundary_comp_boundary
  boundary_comp _ := ⟨1, σ.boundary_comp⟩
  agreeOnHomology := σ.agreeOnHomology
  agreeOnHomology_of_isCylinder {_ _ X _} h := by
    obtain ⟨Z, j, j', i, hZ, hi⟩ := h.exists_isComposite
    obtain ⟨ε, hε⟩ := σ.exists_hasGluedSigns_isComposite hZ
    refine h.exists_agreeOnHomology (IsMap := fun {X _} S f => S.IsMap (σ.bordism X) f) hi
      σ.boundary_comp_boundary ⟨1, σ.boundary_comp⟩ σ.agreeOnHomology
        ((σ.exists_isMap_of_isDiffeomorphism hi).imp fun _ h => h) ⟨ε, fun {N} S => ?_⟩
          fun {N} S => h.exists_isMap (σ.isOfficial_bordism X) σ.isOfficial S
    obtain ⟨f₁, f₂, h₁, h₂, k, S', f, hS, hne, hsum, -⟩ := IsComposite.exists_isMap (h := hZ) hε
      (σ.isCoherent_bordism _) (σ.isCoherent_bordism _) (σ.isCoherent_bordism _)
        (σ.agreesAlong_refl _) S S
    exact ⟨f₁, f₂, h₁, h₂, k, S', f, fun a => (hS a).2, hne, hsum⟩
  exists_isMap_of_isDiffeomorphism := σ.exists_isMap_of_isDiffeomorphism
  exists_isMap_of_isComposite h := (σ.exists_hasGluedSigns_isComposite h).imp
    fun _ hε _ _ _ S₁ S₂ => IsComposite.exists_isMap (h := h) hε (σ.isCoherent_bordism _)
      (σ.isCoherent_bordism _) (σ.isCoherent_bordism _) (σ.agreesAlong_refl _) S₁ S₂
  exists_isMap_of_isClosure h D N N' s hs S₁ S₂ := by
    obtain ⟨ε, hε⟩ := σ.exists_hasGluedSigns_isClosure h s hs
    obtain ⟨f₁, f₂, h₁, h₂, h₃⟩ := IsClosure.exists_isMap (h := h) hs hε (σ.isCoherent_bordism _)
      (σ.isCoherent_bordism _) (σ.isCoherent_bordism _) (σ.agreesAlong_refl _) S₁ S₂
    exact ⟨f₁, f₂, h₁, h₂, ε, h₃⟩
  isMap_zero h _ _ hD _ _ _ _ _ hS := h.isMap_zero (σ.isCoherent_bordism _) hD hS

/-- **The map `U`** commutes with the differential. -/
theorem commute_of_isCutMatrix {K : FramedSlice} (N : K.FloerData)
    {m : N.CriticalClass → N.CriticalClass → ℤ} (hm : N.IsCutMatrix m) :
    Commute (matrixEndomorphism m) (matrixEndomorphism N.count) := by
  obtain ⟨p, s, rfl⟩ := hm
  obtain ⟨P⟩ := nonempty_phaseAtlas N.toSliceDatum.isLocalFrameOn
  obtain ⟨τ, f, g, hτ, hf, hg, h, h1⟩ := N.isRegular.exists_integralCut_eq N.orientation s P
  have h2 := (σ.isCoherent N).withParameter
  have h3 (s) : N.count s s = 0 := by
    by_contra h
    exact absurd (FramedSlice.FloerData.parity_of_count_ne_zero h) (by simp)
  have h4 : -(-1) ^ finrank ℝ (Unit × ℝ) * productSign (ℂ × ℝ) ℝ = productSign (ℂ × ℝ) ℝ := by
    simp [finrank_zero_of_subsingleton]
  have h5 : (-1) ^ finrank ℝ (ℂ × ℝ) * productSign (ℂ × ℝ) ℝ = -productSign (ℂ × ℝ) ℝ := by
    simp [pow_succ]
  have h6 : IsUnit (productSign (ℂ × ℝ) ℝ) := .of_mul_eq_one _ productSign_mul_self
  rw [h1]
  refine h.commute N.isRegular hτ hf hg (.of_mul_eq_one _ (frameSign_mul_self _))
    (σ.hasOfficialCutSigns N hτ hf hg h) h2.isInvariant
    (δ := fun | .inl _ => N.parity | .inr _ => N.parity) h6 fun x k => ?_
  have h7 := (σ.isOfficial N).toIsCount.hasLoss h3 (σ.isCoherent N).isInvariant h2
    (U := {l | 2 * l.2 ^ 2 - 1 < 0})
    (h.isRegularOver N.isRegular hτ hf hg (isOpen_lt (by fun_prop) continuous_const) (by norm_num)
      fun l hl => abs_le.1 ((sq_le_one_iff_abs_le_one l.2).1
        (by linarith [show 2 * l.2 ^ 2 - 1 < 0 from hl]))) x k
  rwa [h4, h5] at h7

/-- The map `U` commutes with the differential, up to a sign. -/
theorem cutLaw : CutLaw :=
  fun N _ hm => ⟨1, (σ.commute_of_isCutMatrix N hm).eq.symm.trans (one_smul _ _).symm⟩

end Orientations

end FurtherProofs.MonopoleKnot
