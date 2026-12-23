/-
Paths in Teichmüller space with a given velocity.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.HarmonicPrimitive
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.MarkingArea
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupIso
import Canon.Lemmas.FurtherNotions.HitchinFormula.InvariantField
import Canon.Lemmas.FurtherNotions.HitchinFormula.UnitPath

/-!
# Paths in Teichmüller space

Every cocycle of the surface group in the matrices of trace zero is the velocity of a smooth path in
Teichmüller space through a given point.

## Main result

* `FurtherNotions.HitchinFormula.exists_markingCurve`
-/

open FurtherTheory.Faithful FlatConnection FockGoncharov GarsideBaxter.HigherTeichmuller
open LowDimensionalTopology.TwistedHodge Goldman Matrix QuantumRep.SUn Topology
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherNotions.HitchinFormula

/-- The two presentations of the group of a closed surface. -/
theorem nonempty_relatorGroup_mulEquiv (g : ℕ) : Nonempty (RelatorGroup g ≃* SurfaceGroup g) := by
  obtain ⟨e⟩ : Nonempty (PresentedGroup {Surface.surfaceRelator g} ≃*
      PresentedGroup {FreeGroup.mk (surfaceWord g)}) := by
    rw [← Surface.PunctureMarking.congr_surfaceRelator, ← Set.image_singleton
      (f := FreeGroup.freeGroupCongr (Surface.PunctureMarking.pairIndex g))
      (a := Surface.surfaceRelator g)]
    exact ⟨PresentedGroup.equivPresentedGroup _ _⟩
  rw [surfaceRelator_eq_relator] at e
  exact ⟨e.symm⟩

/-- A representation with positive determinants, divided by their roots. -/
theorem exists_specialLinear {π : Type*} [Group π] {φ : π →* GL (Fin 2) ℝ}
    (h : ∀ γ, 0 < (φ γ).1.det) : ∃ κ : π →* SL(2, ℝ),
      (∀ γ, (κ γ).1 = (√(φ γ).1.det)⁻¹ • (φ γ).1) ∧
        ∀ γ, pslToPGL (κ γ : SL(2, ℝ)) = ProjGenLinGroup.mk (φ γ) := by
  have h1 : ∀ γ, ((√(φ γ).1.det)⁻¹ • (φ γ).1).det = 1 := fun γ => by
    rw [det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt (h γ).le, inv_mul_cancel₀ (h γ).ne']
  refine ⟨MonoidHom.mk' (fun γ => ⟨_, h1 γ⟩) fun γ δ => Subtype.ext ?_, fun γ => rfl, fun γ => ?_⟩
  · change (√(φ (γ * δ)).1.det)⁻¹ • (φ (γ * δ)).1 =
      (√(φ γ).1.det)⁻¹ • (φ γ).1 * ((√(φ δ).1.det)⁻¹ • (φ δ).1)
    rw [map_mul, Units.val_mul, det_mul, Real.sqrt_mul (h γ).le, mul_inv, smul_mul_smul_comm]
  · refine ProjGenLinGroup.mk_eq_mk_iff.2 ⟨Units.mk0 _ (Real.sqrt_pos.2 (h γ)).ne', ?_⟩
    refine Units.ext ?_
    change (√(φ γ).1.det)⁻¹ • (φ γ).1 * scalar (Fin 2) √(φ γ).1.det = _
    rw [scalar_apply, ← smul_one_eq_diagonal, smul_mul_smul_comm, mul_one,
      inv_mul_cancel₀ (Real.sqrt_pos.2 (h γ)).ne', one_smul]

/-- The representations that are positive in the projective group form an open set. -/
theorem isOpen_setOf_isPositiveRep_comp {r : ℕ} (M : PolygonModel r)
    (e : CellGroup r ≃* RelatorGroup (r + 2)) :
    IsOpen[homTopology (RelatorGroup (r + 2)) (GL (Fin 2) ℝ)]
      {φ : RelatorGroup (r + 2) →* GL (Fin 2) ℝ |
        IsPositiveRep M.hol ((ProjGenLinGroup.mk.comp φ).comp e.toMonoidHom)} := by
  obtain ⟨C, hC, hcov⟩ := isCocompactRep_cellGroup M.isDiscreteFaithful
  let := homTopology (RelatorGroup (r + 2)) (GL (Fin 2) ℝ)
  let F (φ : RelatorGroup (r + 2) →* GL (Fin 2) ℝ) :
      RepSubspace fun _ : CellGroup r →* RealPGL 2 => True :=
    ⟨_, (ProjGenLinGroup.mk.comp φ).comp e.toMonoidHom, trivial, rfl⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk (continuous_pi fun γ => ?_) _
    exact (QuotientGroup.continuous_mk).comp
      ((continuous_apply (e γ)).comp continuous_induced_dom)
  convert (isOpen_setOf_isPositiveRep M.isDiscreteFaithful hC hcov).preimage hF using 1
  ext φ
  refine ⟨fun h => ⟨_, h, rfl⟩, fun ⟨ρ, h, hρ⟩ => ?_⟩
  rwa [DFunLike.coe_injective hρ] at h

/-- The entry of a matrix as a continuous linear map. -/
def entryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j)

/-- The derivative of a path of matrices divided by the roots of the determinants, when the velocity
has trace zero. -/
theorem hasDerivAt_inv_sqrt_det_mul {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {η : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} (hη : η.trace = 0) (hdet : (A t).det = 1)
    (hA : HasDerivAt A (η * A t) t) (i j : Fin 2) :
    HasDerivAt (fun τ => (√(A τ).det)⁻¹ * A τ i j) ((η * A t) i j) t := by
  have h1 : ∀ i j, HasDerivAt (fun τ => A τ i j) ((η * A t) i j) t := fun i j =>
    (entryCLM i j).hasFDerivAt.comp_hasDerivAt t hA
  have h2 : HasDerivAt (fun τ => (A τ).det) 0 t := by
    simp only [det_fin_two]
    refine (((h1 0 0).mul (h1 1 1)).sub ((h1 0 1).mul (h1 1 0))).congr_deriv ?_
    rw [trace_fin_two] at hη
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (A t 0 0 * A t 1 1 - A t 0 1 * A t 1 0) * hη
  have h3 := ((h2.sqrt (by simp [hdet])).inv (by simp [hdet])).mul (h1 i j)
  refine h3.congr_deriv ?_
  simp [hdet]

/-- **Paths in Teichmüller space**: every cocycle of matrices of trace zero is the velocity of a
smooth path through a given point. -/
theorem exists_markingCurve {g : ℕ} (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {η : RelatorGroup g → Matrix (Fin 2) (Fin 2) ℝ}
    (htr : ∀ γ, (η γ).trace = 0) (hη : ∀ γ δ, η (γ * δ) =
      η γ + (markingHom h γ).1 * η δ * (markingHom h γ)⁻¹.1) :
    ∃ c, IsSmoothMarkingCurve c ∧ c 0 = h ∧
      ∀ x, markingVelocity c 0 x = η (PresentedGroup.of x) * (markedGenerator h x).1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hg
  obtain ⟨e⟩ := nonempty_cellGroup_mulEquiv_relatorGroup r
  obtain ⟨M⟩ := nonempty_polygonModel r
  obtain ⟨e'⟩ := nonempty_relatorGroup_mulEquiv (r + 2)
  obtain ⟨ι, rfl⟩ := exists_inflate_eq hh.1
  have hι : markingHom (inflate ι) = ι := PresentedGroup.ext fun x => by
    rw [markingHom_of hg hh, markedGenerator_inflate]
  have hp := isProperCocompact_markingHom hg hh
  rw [hι] at hη hp
  have hφ : IsPositiveRep M.hol ((ProjGenLinGroup.mk.comp
      (SpecialLinearGroup.toGL.comp ι)).comp e.toMonoidHom) :=
    isPositiveRep_pslToPGL_comp M
      (isDiscreteFaithful_comp_mulEquiv (isTeichmullerPoint_inflate_iff.1 hh).1 e)
  have hιι : ∀ γ, (ι γ).1 * (ι γ)⁻¹.1 = 1 := fun γ => congrArg Subtype.val (mul_inv_cancel (ι γ))
  obtain ⟨c, hcU, hc0, hcs, hcd⟩ := exists_path_units e' (T := traceLinearMap (Fin 2) ℝ ℝ)
    (fun a b => trace_mul_comm a b)
    (fun a ha => ext_iff_trace_mul_right.2 fun b => by simpa using ha b)
    (isOpen_setOf_isPositiveRep_comp M e) hφ
    (fun X hX Y => by
      rw [eq_smul_one_of_conj_eq hg hp (X := X) fun γ => ?_]
      · exact (Commute.one_right Y).smul_right _
      · refine (congrArg (· * (ι γ)⁻¹.1) (hX γ).eq).trans ?_
        exact (mul_assoc _ _ _).trans ((congrArg (X * ·) (hιι γ)).trans (mul_one X))) (u := η) hη
  have hcdet : ∀ γ, Continuous fun t => (c t γ).1.det := fun γ => (hcs γ).continuous.matrix_det
  have hc0' : ∀ γ, (c 0 γ).1 = (ι γ).1 := fun γ => by rw [hc0]; rfl
  have hc0d : ∀ γ, (c 0 γ).1.det = 1 := fun γ => (congrArg det (hc0' γ)).trans (ι γ).2
  have hdet : ∀ t γ, 0 < (c t γ).1.det := fun t γ => lt_of_not_ge fun hn => by
    obtain ⟨s, hs⟩ := intermediate_value_univ t 0 (hcdet γ) ⟨hn, by simp [hc0d]⟩
    exact ((isUnit_iff_isUnit_det _).1 (c s γ).isUnit).ne_zero hs
  choose κ hκ hκ' using fun t => exists_specialLinear (hdet t)
  have hκ0 : κ 0 = ι := MonoidHom.ext fun γ => Subtype.ext <| by
    rw [hκ, hc0d, Real.sqrt_one, inv_one, one_smul, hc0']
  have hκs : ∀ γ i j, ContDiff ℝ ∞ fun t => (κ t γ).1 i j := fun γ i j => by
    have h1 : ∀ i j, ContDiff ℝ ∞ fun t => (c t γ).1 i j := fun i j =>
      (entryCLM i j).contDiff.comp (hcs γ)
    have h2 : ContDiff ℝ ∞ fun t => (c t γ).1.det := by
      simp only [det_fin_two]
      exact ((h1 0 0).mul (h1 1 1)).sub ((h1 0 1).mul (h1 1 0))
    simp only [hκ]
    exact ((h2.sqrt fun t => (hdet t γ).ne').inv fun t => (Real.sqrt_pos.2 (hdet t γ)).ne').mul
      (h1 i j)
  have hκd : ∀ t, IsDiscreteFaithful (projectivise (κ t)) := fun t => by
    obtain ⟨ρ, h1, h2⟩ := exists_pslToPGL_comp_eq_cellGroup
      ((isPositiveRep_iff_isDiscreteFaithful M).1 (hcU t))
    have h3 : projectivise (κ t) = ρ.comp e.symm.toMonoidHom := MonoidHom.ext fun γ =>
      ProjectiveSpecialLinearGroup.toPGL_injective <| (hκ' t γ).trans <|
        (congrArg (fun δ => ProjGenLinGroup.mk (c t δ)) (e.apply_symm_apply γ)).symm.trans
          (DFunLike.congr_fun h1 (e.symm γ)).symm
    rw [h3]
    exact isDiscreteFaithful_comp_mulEquiv h2 e.symm
  refine ⟨fun t => inflate (κ t), ⟨isTeichmullerPoint_of_connected hg (fun x => ?_) hκd (y₀ := 0)
    (hκ0 ▸ hh), fun x i j => ?_⟩, congrArg inflate hκ0, fun x => ?_⟩
  · exact Continuous.subtype_mk (continuous_matrix fun i j => (hκs _ i j).continuous) _
  · simpa only [markedGenerator_inflate] using hκs (PresentedGroup.of x) i j
  · ext i j
    have h1 := hasDerivAt_inv_sqrt_det_mul (A := fun t => (c t (PresentedGroup.of x)).1)
      (htr (PresentedGroup.of x)) (hc0d _) ((hcd _).congr_deriv (by rw [hc0])) i j
    simp only [markingVelocity, of_apply, markedGenerator_inflate, hκ]
    refine h1.deriv.trans ?_
    rw [hc0']

end FurtherNotions.HitchinFormula
