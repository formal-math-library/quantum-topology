/-
The complex structure of a deformation of analytic data cannot jump.
-/
import Canon.Lemmas.FurtherTheory.VectorBundleCharts
import Canon.Lemmas.FloerTheory.MovingStructure.Deformation
import Canon.Lemmas.FloerTheory.MovingStructure.Torus

/-!
# Jumps of the complex structure

A family of records of one embedded diagram that is one diagram for negative times and, at time
zero, its twist by a diffeomorphism that is not holomorphic is not a deformation, whatever the
sets of fields, the trivialisations and the family of endomorphisms are: its complex structure,
seen in the tangent bundle of the manifold, jumps at time zero.

## Main results

* `FloerTheory.MovingStructure.not_isDeformationFamily_jump`: no deformation has such diagrams.
* `FloerTheory.MovingStructure.exists_twistDeriv_smul_ne`: a nontrivial twist of the torus is such
  a diffeomorphism.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer FloerAnalysis FloerTheory.TorusTwist

noncomputable section

namespace FloerTheory.MovingStructure

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}

/-- The value at a tangent vector of the complex structure of a record `C` of the surface of `D`,
in the tangent bundle of the manifold. -/
private def seenI (C : AnalyticDiagram X.orientation) (h : D.Surface → C.Surface) (p : D.Surface)
    (v : ℂ) : TangentBundle (𝓡 3) X.carrier :=
  ⟨D.inclusion p, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) C.inclusion (h p)
    (Complex.I • (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p v))⟩

/-- In the record `D` itself the complex structure is multiplication by `i`. -/
private theorem seenI_self (C : AnalyticDiagram X.orientation) (hC : C = D)
    (h : D.Surface → C.Surface) (hh : C.inclusion ∘ h = D.inclusion) (p : D.Surface) (v : ℂ) :
    seenI C h p v = ⟨D.inclusion p, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.inclusion p (Complex.I • v)⟩ := by
  subst hC
  obtain rfl : h = id := funext fun q =>
    C.isDiagram.complexStructure.isEmbedding.injective (congrFun hh q)
  rw [seenI, mfderiv_id]
  rfl

/-- In a twisted record it is the complex structure carried by the twist. -/
private theorem seenI_twisted (f : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (hf : IsTwist D f)
    (C : AnalyticDiagram X.orientation) (hC : C = twistedDiagram D f hf)
    (h : D.Surface → C.Surface) (hh : C.inclusion ∘ h = D.inclusion) (q : D.Surface) (w : ℂ) :
    seenI C h (f q) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f q w) = ⟨D.inclusion (f q),
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.inclusion (f q)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f q (Complex.I • w))⟩ := by
  subst hC
  obtain rfl : h = f.symm := funext fun p => f.injective
    ((D.isDiagram.complexStructure.isEmbedding.injective (congrFun hh p)).trans
      (f.apply_symm_apply p).symm)
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm (f q) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f q w) = w := by
    have hc := mfderiv_comp q (f.symm.mdifferentiable (by simp) (f q))
      (f.mdifferentiable (by simp) q)
    rw [show ⇑f.symm ∘ ⇑f = id from funext f.symm_apply_apply, mfderiv_id] at hc
    exact (DFunLike.congr_fun hc w).symm
  have hι : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) D.inclusion (f q) :=
    D.isDiagram.complexStructure.contMDiff.mdifferentiable (by simp) _
  have hc := DFunLike.congr_fun (mfderiv_comp q hι (f.mdifferentiable (by simp) q))
    (Complex.I • w)
  change (Bundle.TotalSpace.mk _ _ : TangentBundle (𝓡 3) X.carrier) = _
  refine congrArg (Bundle.TotalSpace.mk _) ?_
  rw [hd, f.symm_apply_apply]
  exact hc

/-- **The complex structure does not jump.**  Let `f` be a diffeomorphism of the surface that
fixes the circles and the basepoint and whose derivative at some point does not commute with
multiplication by `i`.  No deformation has diagrams that are `D` at negative times and the
twist of `D` by `f` at time zero. -/
theorem not_isDeformationFamily_jump (f : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface)
    (hf : IsTwist D f)
    (hne : ∃ (q : D.Surface) (w : ℂ),
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f q (Complex.I • w)) ≠
        Complex.I • (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f q w))
    {E : ℝ → AnalyticDiagram X.orientation} (hneg : ∀ t < 0, E t = D)
    (hzero : E 0 = twistedDiagram D f hf) (J : D.StructurePath)
    (D' : AnalyticDiagram X.orientation) (J' : D'.StructurePath) (T : ℝ)
    (U : ∀ t, Set (EndomorphismField 𝓘(ℝ, Fin ((E t).genus + 1 - 1) → ℂ) (E t).SymProduct))
    (F : ∀ t, D.SymProduct → (E t).SymProduct) (F' : D.SymProduct → D'.SymProduct)
    (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct) :
    ¬ IsDeformationFamily D J D' J' T E U F F' K := by
  rintro ⟨-, -, -, h, himage, -, hcont, -⟩
  obtain ⟨q, w, hne⟩ := hne
  set v : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f q w
  have hh : ∀ t, (E t).inclusion ∘ h t = D.inclusion := fun t => by
    obtain ⟨e, he, -, -, -, he', -⟩ := himage t
    rw [← he]
    exact he'
  have hγ : Continuous fun t : ℝ => seenI (E t) (h t) (f q) v :=
    (hcont.comp (continuous_id.prodMk (continuous_const
      (y := (⟨f q, v⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface)))) : _)
  have : T2Space (TangentBundle (𝓡 3) X.carrier) :=
    FurtherTheory.VectorBundleCharts.t2Space_totalSpace (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) : X.carrier → Type _)
  have hlim := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (f₂ := fun t : ℝ => seenI (E t) (h t) (f q) v)
      (eventually_nhdsWithin_of_forall (s := Iio 0) fun t ht =>
        (seenI_self (E t) (hneg t ht) (h t) (hh t) (f q) v).symm))
    ((hγ.tendsto 0).mono_left nhdsWithin_le_nhds)
  rw [seenI_twisted f hf (E 0) hzero (h 0) (hh 0) q w] at hlim
  exact hne ((D.isDiagram.complexStructure.injective_mfderiv (f q)
    (Bundle.TotalSpace.mk_inj.1 hlim)).symm)

/-- The derivative of a nontrivial twist of the torus does not commute with multiplication by `i`
everywhere. -/
theorem exists_twistDeriv_smul_ne {a : ℝ} (ha : a ≠ 0) :
    ∃ (p : AngleTorus) (w : ℂ),
      twistDeriv a p (Complex.I • w) ≠ Complex.I • twistDeriv a p w := by
  obtain ⟨h1, hI⟩ := twistDeriv_mk_exp a
  refine ⟨AngleTorus.mk (Circle.exp (2 * π / 3)) 1, 1, fun h => ?_⟩
  rw [smul_eq_mul, mul_one, hI] at h
  have him := congrArg Complex.im h
  simp only [smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, mul_one, zero_add, one_mul, mul_zero, add_zero] at him
  replace him := him.trans h1
  have hprof : profile (-(1 / 2)) ≠ 0 :=
    mul_ne_zero (expNegInvGlue.pos_of_pos (by norm_num)).ne'
      (expNegInvGlue.pos_of_pos (by norm_num)).ne'
  have hs : 0 < (a * profile (-(1 / 2))) ^ 2 := by positivity
  rw [inv_eq_one] at him
  linarith

end FloerTheory.MovingStructure
