/-
The Chern–Simons class of a cusped structure does not depend on the gauge or the domain.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Conjugate
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Existence
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.CellIntegral
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.DevelopedCells
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.ImaginaryPart
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.StraightTiling
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.TupleValue
import Canon.Lemmas.FiniteTypeFoundations.RefinedBlochInvariant.FlattenedClass
import Canon.Lemmas.FurtherTheory.ChernSimons.CuspFrame
import Canon.Lemmas.FurtherTheory.ChernSimons.RogersHom

/-!
# Independence of the gauge and of the fundamental domain

For smooth straight data of a cusped structure the integral of every gauge over every fundamental
domain is the signed sum of the extended Rogers dilogarithms of a strong flattening, modulo `π²`.
The class of the flattenings depends on the group alone, so every map of degree one computes that
integral, and all gauges and domains give one class.

## Main results

* `FurtherTheory.ChernSimons.sum_extendedRogers_eq_chernSimonsIntegral`
* `FurtherTheory.ChernSimons.chernSimonsClass_eq_of_isGauge`
-/

set_option maxSynthPendingDepth 3

noncomputable section

open Set Topology Finsupp CuspChains SingularSubdivision DecoratedSimplex MeasureTheory
  FiniteTypeFoundations Hyperbolic.UpperHalfSpace
open scoped MatrixGroups Real ContDiff

namespace FurtherTheory.ChernSimons

open Hyperbolic Hyperbolic.AdmissibleData Hyperbolic.AdmissibleData.IsSmooth

section

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} {hΓ : S.IsOriented} {h : S.IsCuspCoordinates m l g a b}
  {D : AdmissibleData S.Γ} {Ω : Fin D.gluing.numTet → Set (Fin 4 → ℝ)}
  {Λ : Fin D.gluing.numTet → (Fin 4 → ℝ) → ℂ × ℝ}

/-- A point of affine space with all barycentric coordinates positive is interior to the affine
simplex. -/
theorem ofLp_mem_interior {u : E3} (hu : u ∈ openSimplex) :
    u.ofLp ∈ interior (Manifold.affineSimplex 3) := by
  refine interior_maximal (t := WithLp.toLp 2 ⁻¹' openSimplex) (fun x hx => ?_)
    (isOpen_openSimplex.preimage (PiLp.continuous_toLp 2 _)) hu
  have h := fun k => mem_openSimplex_iff.1 hx k
  refine ⟨fun i => ?_, ?_⟩
  · simpa [Hyperbolic.bary] using (h i.succ).le
  · simpa [Hyperbolic.bary] using (h 0).le

/-- The image of the open simplex is the cell. -/
theorem image_interior_eq_coords_image_cell (hD : D.IsSmooth hΓ h Ω Λ) (t : Fin D.gluing.numTet) :
    (Λ t ∘ Manifold.barycentric) '' interior (Manifold.affineSimplex 3) =
      coords '' D.cell t := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨_, (toLp_mem_openSimplex hx).1, rfl⟩, (hD.cell_eq_coords t hx).2.symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u.ofLp, ofLp_mem_interior hu, (hD.cell_eq_coords t (ofLp_mem_interior hu)).2⟩

/-- The signed sum of the integrals over the tetrahedra is the integral over the union of the
cells. -/
theorem sum_setIntegral_eq (hD : D.IsSmooth hΓ h Ω Λ) (f : ℂ × ℝ → ℂ)
    (hf : IntegrableOn f (coords '' ⋃ t, D.cell t)) :
    ∑ t, (D.sign t : ℂ) * ∫ x in interior (Manifold.affineSimplex 3),
        ((cellJacobian (Λ t ∘ Manifold.barycentric) x).det : ℂ) *
          f (Λ t (Manifold.barycentric x)) =
      ∫ y in coords '' ⋃ t, D.cell t, f y := by
  rw [image_iUnion] at hf ⊢
  simp only [hD.setIntegral_cell _ f, image_interior_eq_coords_image_cell hD]
  refine (integral_iUnion_fintype (fun t => (isOpenEmbedding_coords.isOpenMap _
      (isOpen_cell D t)).measurableSet) (fun t t' hne => disjoint_left.2 ?_)
    fun t => hf.mono_set (subset_iUnion (fun t => coords '' D.cell t) t)).symm
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  obtain rfl := coords_injective e
  exact hne (D.eq_of_mem_cell (γ := 1) (one_mem _) hp hq).1.symm

end

open Hyperbolic.CompleteStructure

section Gauge

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}
  {f : UpperHalfSpace → SL(2, ℂ)} {F₀ : Set UpperHalfSpace}

/-- **The Rogers sum is the integral of the gauge**, modulo `π²`. -/
theorem sum_extendedRogers_eq_chernSimonsIntegral (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (hvol : S.volume ≠ ⊤) (hf : S.IsGauge f)
    (hF₀ : IsFundamentalDomain S.Γ F₀) {K : OrderedGluing} {ε : Fin K.numTet → ℤ}
    {φ : C(K.Space, CuspCompactification S.Γ)} (hφ : HasDegreeOne K ε φ)
    (I : IdealizationData S.Γ K φ) {Fl : Fin K.numTet → FlattenedBloch.Flattening}
    (hFl : ∀ t, (Fl t).z = I.shape t) (hstr : FlattenedBloch.IsStrongFlattening K ε Fl) :
    ∑ t, ε t • extendedRogers (Fl t) =
      QuotientAddGroup.mk (chernSimonsIntegral f F₀) := by
  let _ := cuspAction hΓ
  obtain ⟨D, Ω, Λ, hD⟩ := CompleteStructure.exists_smoothData hΓ h
  obtain ⟨v, hv, hvp⟩ := h.exists_vectors hΓ
  obtain ⟨T, hT, F, hFs, hFρ, hFv, hFint⟩ := exists_frame_with_cosets hΓ h hvol hf hv hvp
  have hT1 : 1 ≤ T := one_le_two.trans hT
  let Fc : C(UpperHalfSpace, SL(3, ℂ)) := ⟨F, Continuous.subtype_mk (continuous_matrix fun i j =>
    ((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_comp_coords hFs.continuousOn))).congr fun p => by
        simp only [Function.comp_apply, matrixEntries_coords]) _⟩
  have hε := D.isOrientation_sign
  obtain ⟨G, hGz, hGs, hG⟩ := h.exists_scaleFour_sum_eq_chainCocycle hΓ v hv hvp hT1 Fc hFρ hFv
    D.homeo.continuous D.idealization hε
  obtain ⟨W, -, -, hW⟩ := h.exists_refined_value hΓ
  obtain ⟨-, -, hcyc⟩ :=
    hW D.gluing D.homeo D.homeo.continuous D.idealization D.sign hε G hGz hGs
  have ha : ∀ p, ∀ x ∈ (h.ballsAbove hΓ T hT1).ball p,
      ((symCoset (v p)).out)⁻¹ * Fc x ∈ Ptolemy.unipotentSubgroup 3 := fun p x hx =>
    QuotientGroup.eq.1 (((symCoset (v p)).out_eq).trans (hFv p x hx).symm)
  have hdev := chainCocycle_push_eq_sum_integral (h.ballsAbove hΓ T hT1) (symHom hΓ) Fc hFs hFρ
    (fun p => (symCoset (v p)).out) ha (h.hatLift hΓ D.homeo.continuous D.idealization) D.sign
    (fun t x hx => ⟨_, congrArg (h.hatHomeomorph hΓ).symm (h.closedLift_eq hΓ _ _ t x hx).symm⟩)
    hD.isOpen hD.contDiffOn hD.pos (fun t x y hxy => hD.eq_lift t x y hxy) hcyc
  obtain ⟨hint, hval⟩ := hFint _ hD.isFundamentalDomain
  rw [sum_setIntegral_eq hD (cubicDensity Fc) hint] at hdev
  have key : ∑ t, D.sign t • extendedRogers (G t) =
      QuotientAddGroup.mk (chernSimonsIntegral f F₀) := by
    refine scaleFour_injective (hG.trans (hdev.trans ?_))
    rw [scaleFour_mk, chernSimonsIntegral_eq_of_isFundamentalDomain hΓ hf hF₀
      hD.isFundamentalDomain, ← hval]
    rfl
  rw [← key, ← rogersHom_flatteningClass, ← rogersHom_flatteningClass]
  exact congrArg rogersHom (hφ.flatteningClass_eq (D.hasDegreeOne hΓ h) hΓ h D I D.idealization hFl
    hGz hstr hGs)

end Gauge

/-- Integrals congruent modulo `π²` give one class. -/
theorem chernSimonsClass_eq_of_mk_eq {g g' : UpperHalfSpace → SL(2, ℂ)}
    {F F' : Set UpperHalfSpace}
    (h : (QuotientAddGroup.mk (chernSimonsIntegral g F) :
        ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2)) =
      QuotientAddGroup.mk (chernSimonsIntegral g' F')) :
    chernSimonsClass g F = chernSimonsClass g' F' := by
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-n, ?_⟩)
  have e := congrArg Complex.re hn
  simp only [zsmul_eq_mul, ← Complex.ofReal_pow, ← Complex.ofReal_intCast,
    ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.add_re, Complex.neg_re] at e
  rw [zsmul_eq_mul, Int.cast_neg]
  linarith

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}
  {f f' : UpperHalfSpace → SL(2, ℂ)} {F F' : Set UpperHalfSpace}

/-- **Independence of gauge and domain.** All gauges and fundamental domains of an oriented cusped
structure of finite volume give one class. -/
theorem chernSimonsClass_eq_of_isGauge (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (hvol : S.volume ≠ ⊤) (hf : S.IsGauge f)
    (hF : IsFundamentalDomain S.Γ F) (hf' : S.IsGauge f') (hF' : IsFundamentalDomain S.Γ F') :
    chernSimonsClass f F = chernSimonsClass f' F' := by
  obtain ⟨D⟩ := exists_admissibleData hΓ h
  obtain ⟨G, hG, hGs⟩ := D.exists_strongFlattening hΓ h
  have hD := D.hasDegreeOne hΓ h
  exact chernSimonsClass_eq_of_mk_eq
    ((sum_extendedRogers_eq_chernSimonsIntegral hΓ h hvol hf hF hD D.idealization hG hGs).symm.trans
      (sum_extendedRogers_eq_chernSimonsIntegral hΓ h hvol hf' hF' hD D.idealization hG hGs))

end FurtherTheory.ChernSimons

end
