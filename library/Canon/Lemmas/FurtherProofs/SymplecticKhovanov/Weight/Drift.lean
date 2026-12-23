/-
Structures on a product in coordinates of the fibres that move along a vector field.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Coordinates
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ShearValues
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ShearedFamily
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckTerm

/-!
# Structures with a drift

Let a vector field `Y` be given on the fibres of a product and a function `φ` on the base.  The
endomorphism `E = dφ ⊗ Y` sends the vectors of the base to the fibres, so with a structure `A` that
covers multiplication by `i` on the base `(1 + E) A (1 - E)` also is such a structure, with the same
parts on the fibres.  The parts in the fibre of its discs solve Floer's equation with a term.

The parts of a structure on the fibres may also be exchanged for others, where it is not sheared.

## Main definitions

* `SeidelSmith.drift φ Y A`: the structure `(1 + E) A (1 - E)`.
* `SeidelSmith.changeFibres J J' A`: the structure `A` with the parts `J'` instead of `J` on the
  fibres.

## Main results

* `SeidelSmith.IsSheared.drift`, `SeidelSmith.IsSheared.changeFibres`: they are sheared structures.
* `SeidelSmith.IsSheared.isTermSolution_drift`: the parts in the fibre of the discs solve Floer's
  equation with a term.
* `SeidelSmith.IsSheared.isStripSolution_of_drift`: where `φ` is constant along a disc, the drift
  does not change its equation.
-/

open Set HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open FloerAnalysis.GLUB (flatPath)
open FloerAnalysis.PathSpace (chartDomain)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

/-- The product of a differential and a vector field is a smooth field of endomorphisms. -/
theorem contDiffOn_coefficients_smulRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Type*} [TopologicalSpace T] [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T] {f : T → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) {Y : ∀ p : T, TangentSpace 𝓘(ℝ, E) p}
    (hY : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun p => (⟨p, Y p⟩ : TangentBundle 𝓘(ℝ, E) T))
    (x₀ : T) :
    ContDiffOn ℝ ∞ (coefficients (fun _ p => (derivAt f p).smulRight (Y p)) x₀)
      (univ ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) := by
  have : IsManifold 𝓘(ℝ, E) 1 T := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set c := extChartAt 𝓘(ℝ, E) x₀ with hc
  have hsym := contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀
  have hsrc : ∀ z ∈ c.target, c.symm z ∈ (chartAt E x₀).source := fun z hz => by
    simpa [hc, extChartAt_source] using c.map_target hz
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (f ∘ c.symm)) c.target :=
    (hf.comp_contMDiffOn hsym).contDiffOn.fderiv_of_isOpen (isOpen_extChartAt_target x₀) le_rfl
  have h2 : ContDiffOn ℝ ∞ (fun z => (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
      (⟨c.symm z, Y (c.symm z)⟩ : TangentBundle 𝓘(ℝ, E) T)).2) c.target :=
    (contMDiff_snd.comp_contMDiffOn ((Bundle.Trivialization.contMDiffOn _).comp
      (hY.comp_contMDiffOn hsym) fun z hz => by
        rw [mem_preimage, Bundle.Trivialization.mem_source]
        exact hsrc z hz)).contDiffOn
  refine (((h1.comp contDiff_snd.contDiffOn fun q hq => hq.2).smulRight
    (h2.comp contDiff_snd.contDiffOn fun q hq => hq.2)) : ContDiffOn ℝ ∞ (fun q : ℝ × E => _)
      (univ ×ˢ c.target)).congr fun q hq => ?_
  have hs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm q.2 :=
    (hsym.contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hq.2)).mdifferentiableAt (by simp)
  refine ContinuousLinearMap.ext fun v => ?_
  have h3 : fderiv ℝ (f ∘ c.symm) q.2 v =
      derivAt f (c.symm q.2) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm q.2 v) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp q.2 (hf.mdifferentiableAt (by simp)) hs]
    rfl
  have h4 := (trivializationAt E (TangentSpace 𝓘(ℝ, E) : T → Type _)
    x₀).continuousLinearMapAt_apply_of_mem (R := ℝ) (hsrc q.2 hq.2) (Y (c.symm q.2))
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (hsrc q.2 hq.2)] at h4
  simp only [ContinuousLinearMap.smulRight_apply, Function.comp_apply, h3, ← h4]
  exact (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm q.2)).map_smul _ _

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B] {φ : B → ℝ} {Y : M → Fin d → ℂ}
  {J J' : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × B)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)}

/-- The differential of a function of the base. -/
def timeDeriv (φ : B → ℝ) (ζ : B) : (Fin n → ℂ) →L[ℝ] ℝ := derivAt (E := Fin n → ℂ) φ ζ

/-- The product of the differential of `φ` and the vector field `Y` on the fibres. -/
def driftField (φ : B → ℝ) (Y : M → Fin d → ℂ) :
    EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B) := fun _ p =>
  shearMap ((timeDeriv φ p.2).smulRight (Y p.1))

/-- The structure `A` in the coordinates of the fibres that move with the velocity `Y` for the time
`φ`: with `E = dφ ⊗ Y` it is `(1 + E) A (1 - E)`. -/
def drift (φ : B → ℝ) (Y : M → Fin d → ℂ)
    (A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)) :
    EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B) := fun s p =>
  (flatPath A s p + (flatPath (driftField φ Y) s p * flatPath A s p -
    flatPath A s p * flatPath (driftField φ Y) s p) : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ))

/-- The structure `A` with the parts `J'` on the fibres in place of `J`. -/
def changeFibres (J J' : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)
    (A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)) :
    EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B) := fun s p =>
  (flatPath A s p + (flatPath (shearedPath J') s p - flatPath (shearedPath J) s p) :
    (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ))

theorem changeFibres_of_eq {s : ℝ} {p : M × B} (h : J' p.2 s p.1 = J p.2 s p.1) :
    changeFibres J J' A s p = A s p := by
  change flatPath A s p + (shearedMap (flatPath (J' p.2) s p.1) 0 -
    shearedMap (flatPath (J p.2) s p.1) 0) = flatPath A s p
  rw [show flatPath (J' p.2) s p.1 = flatPath (J p.2) s p.1 from h, sub_self, add_zero]

/-- The values of the structure with a drift. -/
theorem drift_eq {s : ℝ} {p : M × B} {T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {b : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)} (h : flatPath A s p = shearedMap T b) :
    ∃ c : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ), flatPath (drift φ Y A) s p = shearedMap T (b + c) ∧
      ∀ t, c t = timeDeriv φ p.2 (Complex.I • t) • Y p.1 - timeDeriv φ p.2 t • T (Y p.1) := by
  set D : (Fin n → ℂ) →L[ℝ] ℝ := timeDeriv φ p.2 with hD
  refine ⟨(D.comp (FloerAnalysis.Scaling.mulI (Fin n → ℂ))).smulRight (Y p.1) -
    D.smulRight (T (Y p.1)), ContinuousLinearMap.ext fun v => ?_, fun t => rfl⟩
  obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d n).surjective v
  have hE : ∀ a t, flatPath (driftField φ Y) s p (joinEquiv d n (a, t)) =
      joinEquiv d n (D t • Y p.1, 0) := fun a t => shearMap_joinEquiv _ a t
  change flatPath A s p _ + (flatPath (driftField φ Y) s p (flatPath A s p _) -
    flatPath A s p (flatPath (driftField φ Y) s p _)) = _
  rw [h, hE, shearedMap_joinEquiv, hE, shearedMap_joinEquiv, shearedMap_joinEquiv, ← map_sub,
    ← map_add]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.fst_sub, map_smul, map_zero, add_zero, add_apply]
    exact add_assoc _ _ _
  · simp

/-- The order of two drifts does not matter. -/
theorem drift_comm {φ' : B → ℝ} {Y' : M → Fin d → ℂ} {s : ℝ} {p : M × B}
    (h : ∃ (T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (b : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)),
      flatPath A s p = shearedMap T b) :
    drift φ Y (drift φ' Y' A) s p = drift φ' Y' (drift φ Y A) s p := by
  obtain ⟨T, b, h⟩ := h
  obtain ⟨c, hc, hct⟩ := drift_eq (φ := φ) (Y := Y) h
  obtain ⟨c', hc', hct'⟩ := drift_eq (φ := φ') (Y := Y') h
  obtain ⟨e, he, het⟩ := drift_eq (φ := φ) (Y := Y) hc'
  obtain ⟨e', he', het'⟩ := drift_eq (φ := φ') (Y := Y') hc
  have h1 : e = c := ContinuousLinearMap.ext fun t => (het t).trans (hct t).symm
  have h2 : e' = c' := ContinuousLinearMap.ext fun t => (het' t).trans (hct' t).symm
  exact he.trans (Eq.trans (by rw [h1, h2, add_right_comm]) he'.symm)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B]

/-- The coefficients of the structure with a drift. -/
theorem coefficients_drift (x₀ : M × B) {q : ℝ × (Fin (d + n) → ℂ)}
    (hq : q.2 ∈ (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x₀).target) :
    coefficients (drift φ Y A) x₀ q = coefficients A x₀ q +
      ((coefficients (driftField φ Y) x₀ q).comp (coefficients A x₀ q) -
        (coefficients A x₀ q).comp (coefficients (driftField φ Y) x₀ q)) := by
  obtain ⟨u, -, hu⟩ := exists_unit_coefficients x₀ hq
  have h4 : ∀ a e : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ),
      ↑u * (a + (e * a - a * e)) * ↑u⁻¹ = ↑u * a * ↑u⁻¹ +
        (↑u * e * ↑u⁻¹ * (↑u * a * ↑u⁻¹) - ↑u * a * ↑u⁻¹ * (↑u * e * ↑u⁻¹)) := fun a e => by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left]
  rw [hu, hu, hu]
  exact h4 _ _

/-- The field `dφ ⊗ Y` is smooth. -/
theorem contDiffOn_driftField (hφ : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ φ)
    (hY : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      fun x => (⟨x, Y x⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) M)) (x₀ : M × B) :
    ContDiffOn ℝ ∞ (coefficients (driftField φ Y) x₀) (chartDomain (Fin (d + n) → ℂ) x₀) := by
  have hY' : ContMDiff 𝓘(ℝ, Fin (d + n) → ℂ) 𝓘(ℝ, Fin (d + n) → ℂ).tangent ∞ fun p : M × B =>
      (⟨p, joinEquiv d n (Y p.1, 0)⟩ : TangentBundle 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)) := by
    have h3 := (((contMDiff_toJoined (d := d) (n := n) (M := M) (B := B)).contMDiff_tangentMap
      (m := ∞) (by simp)).comp (contMDiff_equivTangentBundleProd_symm.comp
        ((hY.comp (contMDiff_fst (N := B) (J := 𝓘(ℝ, Fin n → ℂ)))).prodMk
          ((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, Fin n → ℂ) : B → Type _)).comp
            (contMDiff_snd (M := M) (I := 𝓘(ℝ, Fin d → ℂ))))))).comp contMDiff_ofJoined
    exact h3.congr fun p => congrArg (Bundle.TotalSpace.mk p)
      (congrArg (fun L : (Fin d → ℂ) × (Fin n → ℂ) →L[ℝ] Fin (d + n) → ℂ => L (Y p.1, 0))
        (hasMFDerivAt_toJoined p).mfderiv.symm)
  have hE : driftField φ Y = fun _ p => (derivAt (fun p : M × B => φ p.2) p).smulRight
      (joinEquiv d n (Y p.1, 0)) := funext fun _ => funext fun p => by
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d n).surjective v
    refine (shearMap_joinEquiv _ a t).trans ?_
    refine Eq.trans ?_ (congrArg (· • joinEquiv d n (Y p.1, (0 : Fin n → ℂ)))
      (derivAt_comp_snd a t (hφ.mdifferentiableAt (by simp))).symm)
    rw [← map_smul, Prod.smul_mk, smul_zero]
    rfl
  rw [hE]
  exact (contDiffOn_coefficients_smulRight (hφ.comp (contMDiff_snd.comp contMDiff_ofJoined)) hY'
    x₀).mono (prod_mono (subset_univ _) subset_rfl)

/-- **Structures with a drift** are sheared structures with the same parts on the fibres. -/
theorem IsSheared.drift (hA : IsSheared (d := d) (n := n) J O A)
    (hφ : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ φ)
    (hY : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      fun x => (⟨x, Y x⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) M))
    (hO : ∀ p ∉ O, Y p.1 = 0 ∨ timeDeriv (n := n) φ p.2 = 0) :
    IsSheared J O (drift φ Y A) := by
  obtain ⟨h1, h2⟩ := isSheared_iff.1 hA
  refine isSheared_iff.2 ⟨fun x₀ => ?_, fun s hs p => ?_⟩
  · have h3 := contDiffOn_driftField hφ hY x₀
    exact ((h1 x₀).add ((h3.clm_comp (h1 x₀)).sub ((h1 x₀).clm_comp h3))).congr
      fun q hq => coefficients_drift x₀ hq.2
  · obtain ⟨h3, ⟨b, hb⟩, h4⟩ := h2 s hs p
    obtain ⟨c, hc, hct⟩ := drift_eq (φ := φ) (Y := Y) hb
    have hb' : ∀ v, shearedMap (flatPath (J p.2) s p.1) b
        (shearedMap (flatPath (J p.2) s p.1) b v) = -v := fun v => by rw [← hb]; exact h3 v
    change flatPath (SeidelSmith.drift φ Y A) s p ∈ shearedValues J O s p
    rw [hc]
    refine ⟨shearedMap_add_apply_apply hb' fun t => ?_, ⟨b + c, rfl⟩, fun hp => ?_⟩
    · rw [hct, hct, map_sub, (flatPath (J p.2) s p.1).map_smul, (flatPath (J p.2) s p.1).map_smul,
        (shearedMap_apply_apply_iff.1 hb').1, ← mul_smul, Complex.I_mul_I, neg_one_smul, map_neg,
        smul_neg, neg_smul]
      abel
    · have h0 : c = 0 := ContinuousLinearMap.ext fun t => by
        rw [hct]
        rcases hO p hp with h | h <;> simp [h]
      rw [h0, add_zero, ← hb]
      exact h4 hp

/-- **The parts on the fibres** of a sheared structure may be changed where it is not sheared. -/
theorem IsSheared.changeFibres (hA : IsSheared (d := d) (n := n) J O A)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (d + n) → ℂ) (shearedPath (n := n) J))
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin (d + n) → ℂ) (shearedPath (n := n) J'))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ O, flatPath (J' p.2) s p.1 = flatPath (J p.2) s p.1) :
    IsSheared J' O (changeFibres J J' A) := by
  obtain ⟨h1, h2⟩ := isSheared_iff.1 hA
  have h3 := (isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ).2
  obtain ⟨h5, h4⟩ := isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ'
  refine isSheared_iff.2 ⟨fun x₀ => ((h1 x₀).add ((h4 x₀).sub (h3 x₀))).congr fun q hq => ?_,
    fun s hs p => ?_⟩
  · obtain ⟨u, -, hu⟩ := exists_unit_coefficients x₀ hq.2
    have h6 : ∀ a b c : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ),
        ↑u * (a + (b - c)) * ↑u⁻¹ = ↑u * a * ↑u⁻¹ + (↑u * b * ↑u⁻¹ - ↑u * c * ↑u⁻¹) :=
      fun a b c => by simp only [mul_add, add_mul, mul_sub, sub_mul]
    rw [hu, hu, hu, hu]
    exact h6 _ _ _
  · change flatPath A s p + (shearedMap (flatPath (J' p.2) s p.1) 0 -
      shearedMap (flatPath (J p.2) s p.1) 0) ∈ shearedValues J' O s p
    by_cases hp : p ∈ O
    · rw [h s hs p hp, sub_self, add_zero]
      exact ⟨(h2 s hs p).1, (h s hs p hp).symm ▸ (h2 s hs p).2.1, fun h => absurd hp h⟩
    · rw [show flatPath A s p = _ from (h2 s hs p).2.2 hp, add_sub_cancel]
      exact ⟨h5 s hs p, ⟨0, rfl⟩, fun _ => rfl⟩

variable {T₀ T₁ : Set (M × B)} {L₀ L₁ : Set M} {D : Set (ℝ × ℝ)} {w : ℝ × ℝ → M × B}

/-- The equation for two tangent vectors of the product in components. -/
private theorem add_shearedMap_eq_zero {T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {b : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)} {W W' : Fin (d + n) → ℂ} {a a' : Fin d → ℂ}
    {t t' : Fin n → ℂ} (h : W = joinEquiv d n (a, t)) (h' : W' = joinEquiv d n (a', t'))
    (hW : W + shearedMap T b W' = 0) : a + (T a' + b t') = 0 ∧ Complex.I • t' = -t := by
  rw [h, h', shearedMap_joinEquiv, ← map_add, map_eq_zero_iff _ (joinEquiv d n).injective,
    Prod.mk_add_mk, Prod.mk_eq_zero] at hW
  exact ⟨hW.1, eq_neg_of_add_eq_zero_right hW.2⟩

/-- The equation of a strip in the components of the product. -/
private theorem exists_parts {𝒜 : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)}
    (hφ : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ φ)
    (hw : IsStripSolution T₀ T₁ (fun z => 𝒜 z.1) D w) {z : ℝ × ℝ}
    (hz : z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ) {T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {b : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)} (h : flatPath 𝒜 z.1 (w z) = shearedMap T b) :
    ∃ (a : ℝ × ℝ →L[ℝ] (Fin d → ℂ)) (t : ℝ × ℝ →L[ℝ] (Fin n → ℂ)),
      a = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (fun z => (w z).1) z ∧
      (∀ ξ, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + n) → ℂ) w z ξ = joinEquiv d n (a ξ, t ξ)) ∧
      (∀ ξ, fderiv ℝ (fun z => φ (w z).2) z ξ = timeDeriv φ (w z).2 (t ξ)) ∧
      a (1, 0) + (T (a (0, 1)) + b (t (0, 1))) = 0 ∧ Complex.I • t (0, 1) = -t (1, 0) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + n) → ℂ) w z :=
    (hw.contMDiffOn.contMDiffAt (Filter.mem_of_superset ((hw.isOpen.inter (isOpen_Ioo.prod
      isOpen_univ)).mem_nhds hz) (inter_subset_inter_right _
        (prod_mono Ioo_subset_Icc_self subset_rfl)))).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin n → ℂ) (fun z => (w z).2) z :=
    (hasMFDerivAt_joinSnd (d := d) (w z)).mdifferentiableAt.comp z hd
  have h1 (ξ : ℝ × ℝ) := (joinEquiv d n).symm_apply_eq.1 (mfderiv_joined hd ξ)
  refine ⟨_, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin n → ℂ) (fun z => (w z).2) z, rfl, h1, fun ξ => ?_, ?_⟩
  · rw [← mfderiv_eq_fderiv]
    exact congrArg (· ξ) (mfderiv_comp z (hφ.mdifferentiableAt (by simp)) hd2)
  · exact add_shearedMap_eq_zero (h1 _) (h1 _) (by rw [← h]; exact hw.equation z hz)

/-- **The parts in the fibre** of the strips for the structure with a drift solve Floer's equation
with a term, where the structure without it is a product. -/
theorem IsSheared.isTermSolution_drift (hA : IsSheared (d := d) (n := n) J O A)
    (hφ : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ φ)
    (hw : IsStripSolution T₀ T₁ (fun z => SeidelSmith.drift φ Y A z.1) D w)
    (hO : ∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, w z ∉ O) (h₀ : ∀ p ∈ T₀, p.1 ∈ L₀)
    (h₁ : ∀ p ∈ T₁, p.1 ∈ L₁) :
    IsTermSolution L₀ L₁ (fun z => J (w z).2 z.1) Y (fun z => φ (w z).2) D fun z => (w z).1 where
  isOpen := hw.isOpen
  contMDiffOn := contMDiff_fst.comp_contMDiffOn (contMDiff_ofJoined.comp_contMDiffOn hw.contMDiffOn)
  contDiffOn_term := (hφ.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn
    (contMDiff_ofJoined.comp_contMDiffOn hw.contMDiffOn))).contDiffOn
  edge_zero t ht := h₀ _ (hw.edge_zero t ht)
  edge_one t ht := h₁ _ (hw.edge_one t ht)
  equation z hz := by
    obtain ⟨c, hc, hct⟩ := drift_eq (φ := φ) (Y := Y)
      (hA.eq_product z.1 (Ioo_subset_Icc_self hz.2.1) _ (hO z hz))
    obtain ⟨a, t, ha, -, hκ, h1, h2⟩ := exists_parts hφ hw hz hc
    rw [hκ, hκ, ← ha]
    rw [zero_add, hct, h2, map_neg] at h1
    refine Eq.trans ?_ h1
    have h3 (T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x x' y : Fin d → ℂ) (r r' : ℝ) :
        (x - r • y) + T (x' - r' • y) = x + (T x' + (-r • y - r' • T y)) := by
      rw [map_sub, map_smul]
      module
    exact h3 _ _ _ _ _ _

/-- Where the function is constant along a strip, the drift does not change its equation. -/
theorem IsSheared.isStripSolution_of_drift {A' : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)}
    (hA : IsSheared (d := d) (n := n) J O A) (hφ : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ φ)
    (hw : IsStripSolution T₀ T₁ (fun z => SeidelSmith.drift φ Y A z.1) D w)
    (hD : ∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
      fderiv ℝ (fun z => φ (w z).2) z = 0 ∧ A' z.1 (w z) = A z.1 (w z)) :
    IsStripSolution T₀ T₁ (fun z => A' z.1) D w where
  isOpen := hw.isOpen
  contMDiffOn := hw.contMDiffOn
  edge_zero := hw.edge_zero
  edge_one := hw.edge_one
  equation z hz := by
    obtain ⟨b, hb⟩ := hA.exists_shear z.1 (Ioo_subset_Icc_self hz.2.1) (w z)
    obtain ⟨c, hc, hct⟩ := drift_eq (φ := φ) (Y := Y) hb
    obtain ⟨a, t, -, hat, hκ, -, h2⟩ := exists_parts hφ hw hz hc
    have h3 : c (t (0, 1)) = 0 := by
      rw [hct, h2, map_neg, ← hκ, ← hκ, (hD z hz).1]
      simp
    refine Eq.trans (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + n) → ℂ) w z (1, 0) + ·) ?_)
      (hw.equation z hz)
    rw [(hD z hz).2]
    have h4 (T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (W : Fin (d + n) → ℂ)
        (hW : W = joinEquiv d n (a (0, 1), t (0, 1))) :
        shearedMap T b W = shearedMap T (b + c) W := by
      rw [hW, shearedMap_joinEquiv, shearedMap_joinEquiv, add_apply, h3, add_zero]
    exact ((congrArg (fun L : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ) => L _) hb).trans
      (h4 _ _ (hat _))).trans
        (congrArg (fun L : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ) => L _) hc.symm)

end SeidelSmith
