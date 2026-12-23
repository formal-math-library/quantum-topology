/-
The operators of surfaces and of a point on the instanton complex.
-/
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.HomologyMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.ClassChains
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.OperatorMatrices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SliceClock
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Better
import Canon.Lemmas.FurtherProofs.InstantonKnot.Laws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Commutators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Matrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Operators

/-!
# Laws of the operators on the instanton homology

The operators of surfaces and of a point are given by integrals over the trajectories.  So they
commute with the differential, and with each other up to homotopy, and those of surfaces depend
additively on the class of the surface.

## Main results

* `FurtherProofs.InstantonKnot.FloerSlice.HasOfficialSigns.commute_surfaceMatrix`,
  `FurtherProofs.InstantonKnot.FloerSlice.commute_pointMatrix`: the differential.
* `FurtherProofs.InstantonKnot.FloerSlice.HasOfficialSigns.commute_mu`,
  `FurtherProofs.InstantonKnot.FloerSlice.commute_muPoint`: each other.
* `FurtherProofs.InstantonKnot.FloerSlice.HasOfficialSigns.isAdditive_mu`: sums of surfaces.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Module InstantonWeb GaugeAnalysis InstantonFloer.Admissible
open FurtherProofs.AdmissibleFloer
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace FloerSlice

variable {N : FloerSlice} {o : N.datum.Signs}

/-- **Official signs** count the trajectories. -/
theorem IsOfficial.isCounted (h : N.IsOfficial o) : SliceDatum.IsCounted N.datum o fun s t =>
    N.differential (N.classEquiv s) (N.classEquiv t) where
  toIsCount := h.toIsCount
  isSmoothTerm := N.isSmoothTerm_term.perturbation _ _
  isInvariant s t := h.isCoherent.isInvariant _
  apply_self s := by
    by_contra h1
    exact absurd (parity_of_differential_ne_zero h1) (by simp)
  exists_isClock s := by
    obtain ⟨e⟩ := N.nonempty_orientedFrame
    obtain ⟨S, h1, h2⟩ := N.exists_isSmoothTerm_isClock e s
    exact ⟨S, h2, h1⟩

variable (N) in
/-- Numbers for pairs of critical classes as a matrix on the chains. -/
def classMatrix (n : N.datum.CriticalClass → N.datum.CriticalClass → ℂ) :
    Matrix N.Generator N.Generator ℂ := fun s t => n (N.classEquiv.symm s) (N.classEquiv.symm t)

variable {n n' : N.datum.CriticalClass → N.datum.CriticalClass → ℂ}

theorem classMatrix_eq {A : Matrix N.Generator N.Generator ℂ}
    (h : ∀ s t, A (N.classEquiv s) (N.classEquiv t) = n s t) : A = N.classMatrix n :=
  Matrix.ext fun s t => by rw [classMatrix, ← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem classMatrix_mul :
    N.classMatrix n * N.classMatrix n' = N.classMatrix fun s t => ∑ᶠ u, n s u * n' u t := by
  ext s t
  rw [Matrix.mul_apply, ← finsum_eq_sum_of_fintype]
  exact finsum_comp_equiv N.classEquiv.symm (f := fun u => n _ u * n' u _)

variable {m : ℕ} {k : ℕ} {Ψ : SectionForm N.datum.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) k}

/-- **Closed forms of even degree** have integrals which commute with the differential. -/
theorem IsOfficial.commute_classMatrix (h : N.IsOfficial o)
    (hm : N.datum.cylinder.IsRegularUpTo N.datum.perturbation m) (hm' : m ≤ 7) (hk : Even k)
    (hkm : k + 1 ≤ m) (hΨ : N.datum.bundle.forms.IsExtDeriv N.datum.bundle.irreducibles Ψ 0)
    (hΨb : N.datum.bundle.IsBasic N.datum.bundle.irreducibles Ψ) :
    Commute N.differential (N.classMatrix (N.datum.integral o Ψ)) := by
  rw [classMatrix_eq (N := N) (A := N.differential) fun _ _ => rfl]
  refine classMatrix_mul.trans (Eq.trans ?_ classMatrix_mul.symm)
  exact congrArg N.classMatrix (funext₂ fun s t =>
    h.isCounted.finsum_mul_integral h.isCoherent hm (by simp) hm' hk hkm hΨ hΨb s t)

/-- **The integrals for surfaces** commute with those of closed forms up to homotopy. -/
theorem IsOfficial.exists_classMatrix_surfaceForm (h : N.IsOfficial o)
    (hm : N.datum.cylinder.IsRegularUpTo N.datum.perturbation m) (hm' : m ≤ 7) (hk : Even k)
    (hkm : k + 2 ≤ m) (hΨ : N.datum.bundle.forms.IsExtDeriv N.datum.bundle.irreducibles Ψ 0)
    (hΨb : N.datum.bundle.IsBasic N.datum.bundle.irreducibles Ψ) {θ : N.Space → ℂ}
    (hθ : IsCircleMap θ) : ∃ Φ : Matrix N.Generator N.Generator ℂ,
      N.classMatrix (N.datum.integral o Ψ) *
          N.classMatrix (N.datum.integral o (N.datum.surfaceForm θ)) -
        N.classMatrix (N.datum.integral o (N.datum.surfaceForm θ)) *
          N.classMatrix (N.datum.integral o Ψ) = N.differential * Φ + Φ * N.differential := by
  obtain ⟨φ, hφ⟩ := h.isCounted.exists_integral_surfaceForm h.isCoherent hm (by simp) hm' hk hkm
    hΨ hΨb hθ.contMDiff hθ.norm_eq_one
  refine ⟨N.classMatrix φ, ?_⟩
  rw [classMatrix_eq (N := N) (A := N.differential) fun _ _ => rfl, classMatrix_mul,
    classMatrix_mul, classMatrix_mul, classMatrix_mul]
  exact Matrix.ext fun s t => hφ _ _

/-- Matrices belong to maps of the chains. -/
private theorem exists_matrix_eq (Φ : Matrix N.Generator N.Generator ℂ) : ∃ H, N.matrix H = Φ :=
  ⟨mapOfMatrix Φ, Matrix.ext fun _ _ => (mapOfMatrix_single_apply _ _ _ _).trans (one_mul _)⟩

section Induced

variable {T S : (N.Generator →₀ ℂ) →ₗ[ℂ] N.Generator →₀ ℂ} {Φ : Matrix N.Generator N.Generator ℂ}

/-- Maps whose matrices commute with the differential are chain maps. -/
theorem comp_eq_of_commute (hT : Commute N.differential (N.matrix T)) :
    N.orientation.differential ∘ₗ T = T ∘ₗ N.orientation.differential :=
  N.matrix_injective ((N.matrix_mul_matrix _ _).symm.trans (hT.symm.eq.trans
    (N.matrix_mul_matrix _ _)))

variable (hT : Commute N.differential (N.matrix T)) (hS : Commute N.differential (N.matrix S))
include hT

/-- Maps of the chains which are homotopic to zero. -/
private theorem inducedMap_eq_zero (h : N.matrix T = N.differential * Φ + Φ * N.differential) :
    N.orientation.inducedMap T = 0 := by
  obtain ⟨H, rfl⟩ := N.exists_matrix_eq Φ
  rw [differential, N.matrix_mul_matrix, N.matrix_mul_matrix] at h
  refine (inducedEndomorphism_eq (comp_eq_of_commute hT)).trans ((homologyMap_eq_of_homotopic _
    (g := 0) (by rw [LinearMap.comp_zero, LinearMap.zero_comp]) ⟨H, ?_⟩).trans ?_)
  · exact (sub_zero T).trans ((N.matrix_injective h).trans (add_comm _ _))
  · refine LinearMap.ext fun c => ?_
    obtain ⟨x, rfl⟩ := (boundariesIn _).mkQ_surjective c
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.zero_mem _)

include hS

/-- Sums of maps of the chains. -/
private theorem inducedMap_add : N.orientation.inducedMap (T + S) =
    N.orientation.inducedMap T + N.orientation.inducedMap S := by
  have h1 := comp_eq_of_commute hT
  have h2 := comp_eq_of_commute hS
  have h3 : N.orientation.differential ∘ₗ (T + S) = (T + S) ∘ₗ N.orientation.differential := by
    rw [LinearMap.comp_add, h1, h2, LinearMap.add_comp]
  refine (inducedEndomorphism_eq h3).trans (Eq.trans ?_ (congrArg₂ (· + ·)
    (inducedEndomorphism_eq h1) (inducedEndomorphism_eq h2)).symm)
  refine LinearMap.ext fun c => ?_
  obtain ⟨x, rfl⟩ := (boundariesIn _).mkQ_surjective c
  rfl

/-- Maps of the chains which commute up to homotopy commute on the homology. -/
private theorem commute_inducedMap (h : N.matrix T * N.matrix S - N.matrix S * N.matrix T =
      N.differential * Φ + Φ * N.differential) :
    Commute (N.orientation.inducedMap T : End ℂ N.homology) (N.orientation.inducedMap S) := by
  obtain ⟨H, rfl⟩ := N.exists_matrix_eq Φ
  refine (commute_inducedEndomorphism (comp_eq_of_commute hS) (comp_eq_of_commute hT)
    ⟨H, N.matrix_injective ?_⟩).symm
  rw [differential, N.matrix_mul_matrix, N.matrix_mul_matrix, N.matrix_mul_matrix,
    N.matrix_mul_matrix] at h
  exact h.trans (add_comm _ _)

end Induced

section Laws

variable {η : ℤ} {d : OrientationData N.data}
  {τ : N.data.CriticalClass → FrameZeroForm N.data.atlas} (ho : N.HasOfficialSigns η d o)
  (hc : Official.IsCarried N.orientation d τ) (h : N.IsOfficial o)
  {θ θ' : N.Space → ℂ} (hθ : IsCircleMap θ)
include ho hc h

theorem HasOfficialSigns.surfaceMatrix_eq_smul (hθ : IsCircleMap θ) : N.surfaceMatrix θ =
    (surfaceFactor : ℂ) • N.classMatrix (N.datum.integral o (N.datum.surfaceForm θ)) :=
  classMatrix_eq fun s t => ho.surfaceMatrix_eq hc h.isCoherent.isInvariant hθ s t

theorem HasOfficialSigns.pointMatrix_eq_smul : N.pointMatrix =
    (pointFactor : ℂ) • N.classMatrix (N.datum.integral o N.datum.pointForm) :=
  classMatrix_eq fun s t => ho.pointMatrix_eq hc h.isCoherent.isInvariant s t

/-- **The operators of surfaces** are chain maps. -/
theorem HasOfficialSigns.commute_surfaceMatrix (hθ : IsCircleMap θ) :
    Commute N.differential (N.surfaceMatrix θ) := by
  have h1 : N.datum.cylinder.IsRegularUpTo N.datum.perturbation (4 : ℕ) := N.isRegularUpTo
  rw [ho.surfaceMatrix_eq_smul hc h hθ]
  exact (h.commute_classMatrix h1 (by norm_num) even_two (by norm_num)
    (SliceDatum.isExtDeriv_surfaceForm hθ.contMDiff hθ.norm_eq_one)
    (SliceDatum.isBasic_surfaceForm hθ.contMDiff hθ.norm_eq_one)).smul_right _

/-- **The operator of a point** is a chain map, for good data. -/
theorem HasOfficialSigns.commute_pointMatrix
    (h7 : IsGoodUpTo N.data.metric N.data.perturbation 7) :
    Commute N.differential N.pointMatrix := by
  have h1 : N.datum.cylinder.IsRegularUpTo N.datum.perturbation (7 : ℕ) :=
    N.isRegularUpTo_of_isGoodUpTo h7
  have : ConnectedSpace N.datum.Slice := N.isMorse.connectedSpace
  rw [ho.pointMatrix_eq_smul hc h]
  exact (h.commute_classMatrix h1 le_rfl (by decide) (by norm_num)
    SliceDatum.isExtDeriv_pointForm SliceDatum.isBasic_pointForm).smul_right _

/-- **The operators of surfaces** commute. -/
theorem HasOfficialSigns.commute_mu (hθ : IsCircleMap θ) (hθ' : IsCircleMap θ') :
    Commute (N.orientation.muOfMap θ : End ℂ N.homology) (N.orientation.muOfMap θ') := by
  have h1 : N.datum.cylinder.IsRegularUpTo N.datum.perturbation (4 : ℕ) := N.isRegularUpTo
  obtain ⟨Φ, hΦ⟩ := h.exists_classMatrix_surfaceForm h1 (by norm_num) even_two (by norm_num)
    (SliceDatum.isExtDeriv_surfaceForm hθ.contMDiff hθ.norm_eq_one)
    (SliceDatum.isBasic_surfaceForm hθ.contMDiff hθ.norm_eq_one) hθ'
  refine commute_inducedMap (ho.commute_surfaceMatrix hc h hθ) (ho.commute_surfaceMatrix hc h hθ')
    (Φ := (surfaceFactor * surfaceFactor : ℂ) • Φ) ?_
  change N.surfaceMatrix θ * N.surfaceMatrix θ' - N.surfaceMatrix θ' * N.surfaceMatrix θ = _
  rw [ho.surfaceMatrix_eq_smul hc h hθ, ho.surfaceMatrix_eq_smul hc h hθ', smul_mul_smul_comm,
    smul_mul_smul_comm, ← smul_sub, hΦ, smul_add, mul_smul_comm, smul_mul_assoc]

/-- **The operators of surfaces commute with that of a point**, for good data. -/
theorem HasOfficialSigns.commute_muPoint (h7 : IsGoodUpTo N.data.metric N.data.perturbation 7)
    (hθ : IsCircleMap θ) :
    Commute (N.orientation.muOfMap θ : End ℂ N.homology) N.orientation.muPoint := by
  have h1 : N.datum.cylinder.IsRegularUpTo N.datum.perturbation (7 : ℕ) :=
    N.isRegularUpTo_of_isGoodUpTo h7
  have : ConnectedSpace N.datum.Slice := N.isMorse.connectedSpace
  obtain ⟨Φ, hΦ⟩ := h.exists_classMatrix_surfaceForm h1 le_rfl (k := 4) (by decide) (by norm_num)
    SliceDatum.isExtDeriv_pointForm SliceDatum.isBasic_pointForm hθ
  refine (commute_inducedMap (ho.commute_pointMatrix hc h h7) (ho.commute_surfaceMatrix hc h hθ)
    (Φ := (pointFactor * surfaceFactor : ℂ) • Φ) ?_).symm
  change N.pointMatrix * N.surfaceMatrix θ - N.surfaceMatrix θ * N.pointMatrix = _
  rw [ho.surfaceMatrix_eq_smul hc h hθ, ho.pointMatrix_eq_smul hc h, smul_mul_smul_comm,
    smul_mul_smul_comm, mul_comm (surfaceFactor : ℂ), ← smul_sub, hΦ, smul_add, mul_smul_comm,
    smul_mul_assoc]

/-- **The operator of a surface** depends additively on its class. -/
theorem HasOfficialSigns.isAdditive_mu : IsAdditive N.orientation.muOfMap where
  mul {E E'} hE hE' := by
    have h1 : N.datum.cylinder.IsRegularUpTo N.datum.perturbation (4 : ℕ) := N.isRegularUpTo
    have h2 := hE.mul hE'
    refine (congrArg N.orientation.inducedMap (N.matrix_injective ?_)).trans
      (inducedMap_add (ho.commute_surfaceMatrix hc h hE) (ho.commute_surfaceMatrix hc h hE'))
    change N.surfaceMatrix _ = N.surfaceMatrix E + N.surfaceMatrix E'
    rw [ho.surfaceMatrix_eq_smul hc h hE, ho.surfaceMatrix_eq_smul hc h hE',
      ho.surfaceMatrix_eq_smul hc h h2, ← smul_add]
    refine congrArg _ (Matrix.ext fun s t => ?_)
    refine (congrArg (fun Ψ => N.datum.integral o Ψ (N.classEquiv.symm s) (N.classEquiv.symm t))
      (N.datum.surfaceForm_mul hE.contMDiff hE.norm_eq_one hE'.contMDiff hE'.norm_eq_one)).trans ?_
    exact h.isCounted.integral_add h1 (by simp) (by norm_num) (by norm_num)
      (SliceDatum.isExtDeriv_surfaceForm hE.contMDiff hE.norm_eq_one)
      (SliceDatum.isBasic_surfaceForm hE.contMDiff hE.norm_eq_one)
      (SliceDatum.isExtDeriv_surfaceForm hE'.contMDiff hE'.norm_eq_one)
      (SliceDatum.isBasic_surfaceForm hE'.contMDiff hE'.norm_eq_one) _ _
  exp {f} hf := by
    have h1 : N.datum.cylinder.IsRegularUpTo N.datum.perturbation (4 : ℕ) := N.isRegularUpTo
    have h2 := IsCircleMap.exp hf
    obtain ⟨φ, hφ⟩ := h.isCounted.exists_integral_surfaceForm_exp h.isCoherent h1 (by simp)
      (by norm_num) (by norm_num) hf
    refine inducedMap_eq_zero (ho.commute_surfaceMatrix hc h h2)
      (Φ := (surfaceFactor : ℂ) • N.classMatrix φ) ?_
    change N.surfaceMatrix _ = _
    rw [ho.surfaceMatrix_eq_smul hc h h2, mul_smul_comm, smul_mul_assoc, ← smul_add,
      classMatrix_eq (N := N) (A := N.differential) fun _ _ => rfl, classMatrix_mul,
      classMatrix_mul]
    exact congrArg _ (Matrix.ext fun s t => hφ _ _)

end Laws

end FloerSlice

section Laws

variable (hs : ∀ N : FloerSlice, ∃ (η : ℤ) (d : OrientationData N.data)
    (τ : N.data.CriticalClass → FrameZeroForm N.data.atlas) (o : N.datum.Signs),
      N.HasOfficialSigns η d o ∧ Official.IsCarried N.orientation d τ ∧ N.IsOfficial o)
include hs

namespace FloerSlice

/-- **The operator of a point** is a chain map, for all data. -/
theorem commute_pointMatrix (N : FloerSlice) : Commute N.differential N.pointMatrix :=
  N.commute_pointMatrix_of_forall fun N h7 => by
    obtain ⟨η, d, τ, o, h1, h2, h3⟩ := hs N
    exact h1.commute_pointMatrix h2 h3 h7

/-- **The operators of surfaces commute with that of a point**, for all data. -/
theorem commute_muPoint (N : FloerSlice) {θ : N.Space → ℂ} (hθ : IsCircleMap θ) :
    Commute (N.orientation.muOfMap θ : End ℂ N.homology) N.orientation.muPoint :=
  N.commute_muPoint_of_forall (fun N _ h7 hθ => by
    obtain ⟨η, d, τ, o, h1, h2, h3⟩ := hs N
    exact h1.commute_muPoint h2 h3 h7 hθ) hθ

end FloerSlice

end Laws

end FurtherProofs.InstantonKnot
