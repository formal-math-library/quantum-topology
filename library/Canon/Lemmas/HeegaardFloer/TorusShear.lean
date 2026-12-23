/-
Sheared almost complex structures on the first symmetric product of the torus of two angles.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.HeegaardFloer.AngleTorusMetric
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Canon.Lemmas.HeegaardFloer.TorusModel
import Canon.Lemmas.RiemannSurface.AngleTorusSquare
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-!
# Nearly symmetric structures on the torus diagram of the three-sphere

The meridian and the longitude through `(1, 1)` of the torus of two angles cut it into one
region, which contains the marked point `(-1, -1)`.  On the first symmetric product the classes
of the pairs of angles with both cosines less than `-1/2` form an open set `cornerSet` that
contains the marked point, and with the flat metric it gives data for nearly symmetric almost
complex structures.  A field of nilpotent endomorphisms that vanishes on this set and is
`x + i y ↦ y` at the crossing gives shears of area `1`; conjugation by them keeps every smooth
path of nearly symmetric structures nearly symmetric, and moves the complex structure at the
crossing.

## Main results

* `HeegaardFloer.TorusShear.isNearlySymmetricPathFor_shearedPath`: the conjugates of a nearly
  symmetric path by the shears are nearly symmetric.
* `HeegaardFloer.TorusShear.shearedPath_ne`: at the crossing such a conjugate of the complex
  structure is another structure.
-/

open scoped Manifold ContDiff Topology Real

open Bundle Complex

namespace HeegaardFloer
namespace TorusShear

open TorusModel ModuliTransport

/-! ### Trivialisations and Hermitian metrics -/

/-- The change of coordinates of the tangent bundle of the first power of the torus between its
preferred charts is the identity: the charts differ by translations. -/
theorem trivializationAt_apply_of_mem {x₀ x : Fin 1 → AngleTorus}
    (hx : x ∈ (chartAt (Fin 1 → ℂ) x₀).source) (w : Fin 1 → ℂ) :
    (trivializationAt (Fin 1 → ℂ) (TangentSpace 𝓘(ℝ, Fin 1 → ℂ)) x₀
      (⟨x, w⟩ : TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → AngleTorus))).2 = w := by
  have hx0 : x 0 ∈ (chartAt ℂ (x₀ 0)).source := hx 0 (Set.mem_univ 0)
  obtain ⟨c, hc⟩ := eventually_chartAt_chartAt_symm (x 0) (x₀ 0) (x 0) (mem_chart_source _ _) hx0
  rw [TangentBundle.trivializationAt_apply]
  simp only [OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, Set.range_id,
    fderivWithin_univ]
  have hev : (chartAt (Fin 1 → ℂ) x₀ ∘ (chartAt (Fin 1 → ℂ) x).symm) =ᶠ[𝓝
      (chartAt (Fin 1 → ℂ) x x)] fun e => e + fun _ => c := by
    have hcont : ContinuousAt (fun e : Fin 1 → ℂ => e 0) (chartAt (Fin 1 → ℂ) x x) :=
      (continuous_apply 0).continuousAt
    filter_upwards [hcont.eventually hc] with e he
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact he
  have h : HasFDerivAt (chartAt (Fin 1 → ℂ) x₀ ∘ (chartAt (Fin 1 → ℂ) x).symm)
      (ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) (chartAt (Fin 1 → ℂ) x x) :=
    ((hasFDerivAt_id _).add_const _).congr_of_eventuallyEq hev
  change fderiv ℝ (chartAt (Fin 1 → ℂ) x₀ ∘ (chartAt (Fin 1 → ℂ) x).symm)
    (chartAt (Fin 1 → ℂ) x x) w = w
  rw [h.fderiv]
  rfl

/-- For a Hermitian metric on a Riemann surface the pairing of `i v` with `w` is a multiple of
the imaginary part of `conj v * w`: the Kähler form is a multiple of the area form. -/
theorem inner_I_mul_eq {L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hsymm : ∀ v w, L v w = L w v)
    (hI : ∀ v w, L (I * v) (I * w) = L v w) (v w : ℂ) :
    L (I * v) w = L 1 1 * ((starRingEnd ℂ) v * w).im := by
  have h1I : L 1 I = 0 := by
    have h := hI 1 I
    rw [mul_one, Complex.I_mul_I, map_neg, hsymm I 1] at h
    linarith
  have hII : L I I = L 1 1 := by
    have h := hI 1 1
    rwa [mul_one] at h
  have hexp : ∀ z : ℂ, z = z.re • (1 : ℂ) + z.im • I := fun z => by
    simp [Complex.real_smul, Complex.re_add_im]
  conv_lhs => rw [hexp (I * v), hexp w]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, hsymm I 1, h1I, hII]
  simp
  ring

/-! ### The diagram -/

/-- The crossing `(1, 1)` of the meridian and the longitude, in the symmetric product. -/
noncomputable def crossing : SymmetricProductSpace AngleTorus 1 :=
  SymmetricProductSpace.mk fun _ : Fin 1 => AngleTorus.mk 1 1

/-- The meridian through `(1, 1)`. -/
abbrev alphaCurve : Fin 1 → Set AngleTorus := meridian 1

/-- The longitude through `(1, 1)`. -/
abbrev betaCurve : Fin 1 → Set AngleTorus := longitude 1

/-- The marked point `(-1, -1)`. -/
noncomputable def markedPoint : Set AngleTorus := {AngleTorus.mk (-1) (-1)}

/-- The classes of the pairs of angles whose cosines are both less than `-1/2`. -/
def cornerSet : Set (SymmetricProductSpace AngleTorus 1) :=
  (SymmetricProductSpace.mk : (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1) ''
    {p | ((p 0).1 : ℂ).re < -1 / 2 ∧ ((p 0).2 : ℂ).re < -1 / 2}

/-- The set `cornerSet` is open. -/
theorem isOpen_cornerSet : IsOpen cornerSet := by
  refine symmDiffeomorph.toHomeomorph.isOpenMap _ ?_
  exact (isOpen_lt (Complex.continuous_re.comp (continuous_subtype_val.comp
      (AngleTorus.continuous_fst.comp (continuous_apply 0)))) continuous_const).inter
    (isOpen_lt (Complex.continuous_re.comp (continuous_subtype_val.comp
      (AngleTorus.continuous_snd.comp (continuous_apply 0)))) continuous_const)

/-- On the first symmetric product of the torus the corner set and the flat metric are data for
nearly symmetric almost complex structures, for the meridian, the longitude and the marked
point. -/
theorem isNearlySymmetricData_cornerSet :
    IsNearlySymmetricData
      (SymmetricProductSpace.mk : (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1)
      markedPoint (torus.model SymmetricProductSpace.mk alphaCurve ∪
        torus.model SymmetricProductSpace.mk betaCurve) cornerSet AngleTorus.flatMetric := by
  refine ⟨isOpen_cornerSet, ?_, ?_, Set.disjoint_left.mpr ?_, AngleTorus.flatMetric_mul_I⟩
  · rintro x ⟨p, hp, rfl⟩
    exact absurd (Function.injective_of_subsingleton p) hp
  · rintro x ⟨p, ⟨k, hk⟩, rfl⟩
    rw [Subsingleton.elim k 0] at hk
    refine ⟨p, ?_, rfl⟩
    have hk' : p 0 = AngleTorus.mk (-1) (-1) := hk
    show ((p 0).1 : ℂ).re < -1 / 2 ∧ ((p 0).2 : ℂ).re < -1 / 2
    rw [hk']
    norm_num [AngleTorus.mk]
  · rintro x ⟨p, ⟨h1, h2⟩, rfl⟩ (⟨r, hr, he⟩ | ⟨r, hr, he⟩)
    · rw [← mk_injective he] at h2
      have h0 : (r 0).2 = 1 := hr 0
      rw [h0] at h2
      norm_num at h2
    · rw [← mk_injective he] at h1
      have h0 : (r 0).1 = 1 := hr 0
      rw [h0] at h1
      norm_num at h1

/-- The marked point lies off the curves. -/
theorem disjoint_markedPoint :
    Disjoint markedPoint (⋃ k, alphaCurve k ∪ betaCurve k) := by
  have h : ((-1 : Circle) : ℂ) ≠ ((1 : Circle) : ℂ) := by norm_num
  rw [markedPoint, Set.disjoint_singleton_left, Set.mem_iUnion]
  rintro ⟨k, he | he⟩
  · exact h (congrArg Subtype.val he)
  · exact h (congrArg Subtype.val he)

/-- The one region of the diagram contains the marked point. -/
theorem marked_mem_connectedComponentIn {x : AngleTorus}
    (hx : x ∉ ⋃ k, alphaCurve k ∪ betaCurve k) :
    ∃ z ∈ markedPoint, z ∈ connectedComponentIn (⋃ k, alphaCurve k ∪ betaCurve k)ᶜ x := by
  have hset : (⋃ k, alphaCurve k ∪ betaCurve k)ᶜ = {q : AngleTorus | q.1 = 1 ∨ q.2 = 1}ᶜ := by
    ext q
    simp [and_comm]
  refine ⟨AngleTorus.mk (-1) (-1), rfl, ?_⟩
  rw [hset]
  have hx' : x ∈ {q : AngleTorus | q.1 = 1 ∨ q.2 = 1}ᶜ := by
    rw [← hset]
    exact hx
  refine AngleTorus.isConnected_compl_circles.isPreconnected.subset_connectedComponentIn hx'
    subset_rfl ?_
  have h : ((-1 : Circle) : ℂ) ≠ ((1 : Circle) : ℂ) := by norm_num
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or]
  exact ⟨fun he => h (congrArg Subtype.val he), fun he => h (congrArg Subtype.val he)⟩

/-! ### The shears -/

/-- The weight of the shear at a point of the torus: the smooth transition at the cosine of the
first angle, `1` on the longitude through `(1, 1)` and `0` where this cosine is not positive. -/
noncomputable def weight (p : Fin 1 → AngleTorus) : ℝ := Real.smoothTransition ((p 0).1 : ℂ).re

/-- The weight is smooth. -/
theorem contMDiff_weight : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℝ) ∞ weight := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨(Real.smoothTransition.continuous.comp (Complex.continuous_re.comp
    (continuous_subtype_val.comp (AngleTorus.continuous_fst.comp
      (continuous_apply 0))))).continuousAt, ?_⟩
  have h : ContDiff ℝ ∞ fun e : Fin 1 → ℂ => Real.smoothTransition
      ((((p 0).1 : ℂ)) * Complex.exp ((((e 0).re : ℝ) : ℂ) * I)).re :=
    Real.smoothTransition.contDiff.comp (Complex.reCLM.contDiff.comp
      (contDiff_const.mul (Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ 0))).mul
          contDiff_const))))
  refine h.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ (by simp)
  refine Filter.Eventually.of_forall fun e => ?_
  rfl

/-- The nilpotent endomorphism `x + i y ↦ y` of the plane. -/
noncomputable def nilMap : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  ContinuousLinearMap.pi fun _ =>
    Complex.ofRealCLM.comp (Complex.imCLM.comp (ContinuousLinearMap.proj 0))

/-- The value of the nilpotent endomorphism. -/
theorem nilMap_apply (v : Fin 1 → ℂ) (k : Fin 1) : nilMap v k = ((v 0).im : ℂ) :=
  rfl

/-- The weighted nilpotent endomorphism at a point of the first power of the torus. -/
noncomputable def torusNil (p : Fin 1 → AngleTorus) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  weight p • nilMap

/-- The map `(s, w) ↦ c w + τ(s) ν(w)` of the tangent bundle of the first power of the torus is
smooth. -/
theorem contMDiff_torus_shear (c : ℝ) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ).tangent ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → AngleTorus) =>
        (⟨a.2.1, c • (show Fin 1 → ℂ from a.2.2) + τ a.1 • torusNil a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → AngleTorus))) := by
  intro a₀
  rw [Bundle.contMDiffAt_totalSpace]
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → AngleTorus) => a.2.1) :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin 1 → ℂ))).comp contMDiff_snd
  refine ⟨h1.contMDiffAt, ?_⟩
  have hv : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → AngleTorus) =>
        (trivializationAt (Fin 1 → ℂ) (TangentSpace 𝓘(ℝ, Fin 1 → ℂ)) a₀.2.1 a.2).2) a₀ :=
    (Bundle.contMDiffAt_totalSpace.1 contMDiff_snd.contMDiffAt).2
  have hsum := (contMDiffAt_const (I' := 𝓘(ℝ, ℝ)) (c := c)).smul hv |>.add
    (((hτ.contMDiff.comp contMDiff_fst).contMDiffAt).smul
      (((contMDiff_weight.comp h1).contMDiffAt).smul (nilMap.contMDiff.contMDiffAt.comp a₀ hv)))
  refine hsum.congr_of_eventuallyEq ?_
  have hopen : IsOpen ((fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → AngleTorus) => a.2.1) ⁻¹'
      (chartAt (Fin 1 → ℂ) a₀.2.1).source) :=
    (chartAt (Fin 1 → ℂ) a₀.2.1).open_source.preimage h1.continuous
  filter_upwards [hopen.mem_nhds (mem_chart_source (Fin 1 → ℂ) a₀.2.1)] with a ha
  rw [trivializationAt_apply_of_mem ha]
  have e : (trivializationAt (Fin 1 → ℂ) (TangentSpace 𝓘(ℝ, Fin 1 → ℂ)) a₀.2.1 a.2).2 =
      (a.2.2 : Fin 1 → ℂ) := trivializationAt_apply_of_mem ha a.2.2
  exact (congrArg (fun u : Fin 1 → ℂ => c • u + τ a.1 • (weight a.2.1 • nilMap u)) e).symm

/-- The quotient map onto the first symmetric product, as a diffeomorphism of smooth real
surfaces. -/
noncomputable def realMk :
    (Fin 1 → AngleTorus) ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin 1 → ℂ)⟯
      SymmetricProductSpace AngleTorus 1 :=
  realDiffeomorph symmDiffeomorph

/-- The derivative of the quotient map at `p`, in the preferred charts. -/
noncomputable def dMk (p : Fin 1 → AngleTorus) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) realMk p

/-- The derivative of the inverse of the quotient map at `x`, in the preferred charts. -/
noncomputable def dMkInv (x : SymmetricProductSpace AngleTorus 1) :
    (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) realMk.symm x

/-- The derivative of the quotient map after that of its inverse is the identity. -/
theorem dMk_dMkInv (x : SymmetricProductSpace AngleTorus 1) (v : Fin 1 → ℂ) :
    dMk (realMk.symm x) (dMkInv x v) = v :=
  mfderiv_mfderiv_symm realMk x v

/-- The derivative of the inverse after that of the quotient map is the identity. -/
theorem dMkInv_dMk (p : Fin 1 → AngleTorus) (v : Fin 1 → ℂ) :
    dMkInv (realMk p) (dMk p v) = v := by
  apply mfderiv_injective realMk p
  show dMk p (dMkInv (realMk p) (dMk p v)) = dMk p v
  have h := dMk_dMkInv (realMk p) (dMk p v)
  rwa [realMk.symm_apply_apply] at h

/-- The nilpotent field on the symmetric product, the image of the weighted nilpotent field of
the torus: it is `x + i y ↦ y` at the crossing and zero on the corner set. -/
noncomputable def shearGenerator (x : SymmetricProductSpace AngleTorus 1) :
    (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  ((dMk (realMk.symm x)).comp (torusNil (realMk.symm x))).comp (dMkInv x)

/-- The shear generator vanishes on the corner set. -/
theorem shearGenerator_eq_zero {x : SymmetricProductSpace AngleTorus 1} (hx : x ∈ cornerSet)
    (v : Fin 1 → ℂ) : shearGenerator x v = 0 := by
  obtain ⟨p, ⟨h1, -⟩, rfl⟩ := hx
  have hp : realMk.symm (SymmetricProductSpace.mk p) = p := realMk.symm_apply_apply p
  have hν : torusNil (realMk.symm (SymmetricProductSpace.mk p)) = 0 := by
    rw [hp, torusNil, weight, Real.smoothTransition.zero_of_nonpos (by linarith)]
    exact zero_smul ℝ nilMap
  show dMk _ (torusNil _ _) = _
  rw [hν]
  exact map_zero _

/-- The shear generator at the class of a point, in the coordinates of the torus. -/
theorem shearGenerator_realMk (p : Fin 1 → AngleTorus) (v : Fin 1 → ℂ) :
    shearGenerator (realMk p) (dMk p v) = dMk p (torusNil p v) := by
  show dMk (realMk.symm (realMk p))
    (torusNil (realMk.symm (realMk p)) (dMkInv (realMk p) (dMk p v))) = _
  rw [dMkInv_dMk, realMk.symm_apply_apply]

/-- The affine combination `c v + t N v` of a tangent vector and its image by the generator. -/
noncomputable def shearVector (c t : ℝ) (z : TangentBundle 𝓘(ℝ, Fin 1 → ℂ)
    (SymmetricProductSpace AngleTorus 1)) :
    TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) :=
  ⟨z.1, c • (show Fin 1 → ℂ from z.2) + t • shearGenerator z.1 z.2⟩

/-- The map `(s, v) ↦ c v + τ(s) N v` of the tangent bundle of the symmetric product is smooth. -/
theorem contMDiff_shearVector (c : ℝ) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ).tangent ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) =>
        shearVector c (τ a.1) a.2) := by
  have hS := (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, Fin 1 → ℂ).tangent)
      (M := ℝ) (N := TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))
      (n := ∞)).prodMk
    ((realMk.symm.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp contMDiff_snd)
  refine ((realMk.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp
    ((contMDiff_torus_shear c hτ).comp hS)).congr fun a => ?_
  obtain ⟨s, x, v⟩ := a
  have key : ∀ u : Fin 1 → ℂ, c • u + τ s • shearGenerator x u =
      dMk (realMk.symm x) (c • dMkInv x u + τ s • torusNil (realMk.symm x) (dMkInv x u)) :=
    fun u => by
    rw [map_add, map_smul, map_smul, dMk_dMkInv]
    rfl
  exact Bundle.TotalSpace.ext (realMk.apply_symm_apply x).symm (heq_of_eq (key v))

/-- The endomorphism `1 + t N` of the tangent space at `x`. -/
noncomputable def shearAt (t : ℝ) (x : SymmetricProductSpace AngleTorus 1) :
    (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  ContinuousLinearMap.id ℝ _ + t • shearGenerator x

/-- The shears in the coordinates of the torus. -/
theorem shearAt_dMk (t : ℝ) (p : Fin 1 → AngleTorus) (v : Fin 1 → ℂ) :
    shearAt t (realMk p) (dMk p v) = dMk p (v + t • torusNil p v) := by
  show dMk p v + t • shearGenerator (realMk p) (dMk p v) = _
  rw [map_add, map_smul, shearGenerator_realMk]

/-- The generator squares to zero, so the shears with opposite parameters are inverse. -/
theorem shearAt_neg_apply (t : ℝ) (x : SymmetricProductSpace AngleTorus 1) (v : Fin 1 → ℂ) :
    shearAt (-t) x (shearAt t x v) = v := by
  obtain ⟨p, rfl⟩ : ∃ p, realMk p = x := ⟨realMk.symm x, realMk.apply_symm_apply x⟩
  obtain ⟨u, rfl⟩ : ∃ u, dMk p u = v := mfderiv_surjective realMk p v
  rw [shearAt_dMk, shearAt_dMk]
  congr 1
  funext k
  simp [torusNil, nilMap_apply, Complex.real_smul]

/-- The conjugates `(1 + τ(s) N) ∘ J_s ∘ (1 - τ(s) N)` of a family by the shears. -/
noncomputable def shearedPath (τ : ℝ → ℝ)
    (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x) :
    ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
  fun s x => (shearAt (τ s) x).comp
    ((J s x : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)).comp (shearAt (-τ s) x))

/-- The conjugate of a smooth path of almost complex structures by the shears is one. -/
theorem isAlmostComplexPath_shearedPath {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ) J) :
    IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ) (shearedPath τ J) := by
  refine ⟨fun s hs x => ?_, ?_⟩
  · have h : ∀ (L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)), (∀ w, L (L w) = -w) → ∀ v : Fin 1 → ℂ,
        shearAt (τ s) x (L (shearAt (-τ s) x (shearAt (τ s) x (L (shearAt (-τ s) x v))))) = -v :=
      fun L hL v => by
      have h2 := shearAt_neg_apply (-τ s) x v
      rw [neg_neg] at h2
      rw [shearAt_neg_apply, hL, map_neg, h2]
    exact h (J s x) (hJ.1 s hs x)
  · have h1 := contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, Fin 1 → ℂ).tangent)
      (M := ℝ) (N := TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)) (n := ∞)
    have hin := h1.contMDiffOn.prodMk ((contMDiff_shearVector 1 hτ.neg).contMDiffOn
      (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    have hmid := hJ.2.comp hin fun a ha => ⟨ha.1, Set.mem_univ _⟩
    refine ((contMDiff_shearVector 1 hτ).comp_contMDiffOn
      (h1.contMDiffOn.prodMk hmid)).congr fun a ha => ?_
    have key : ∀ (L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (x : SymmetricProductSpace AngleTorus 1)
        (v : Fin 1 → ℂ) (t : ℝ),
        (shearAt t x).comp (L.comp (shearAt (-t) x)) v =
          (1 : ℝ) • L ((1 : ℝ) • v + (-t) • shearGenerator x v) +
            t • shearGenerator x (L ((1 : ℝ) • v + (-t) • shearGenerator x v)) :=
      fun L x v t => by
      simp [shearAt]
      abel
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (key _ _ _ _))

/-- For the real structures, the derivative of the quotient map from the product of one copy of
the torus is that of the diffeomorphism. -/
theorem mfderiv_mk_eq (p : Fin 1 → AngleTorus) (v : Fin 1 → ℂ) :
    mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 1 → ℂ)
        (SymmetricProductSpace.mk : (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1)
        p v = dMk p v := by
  have hc := (symmDiffeomorph.mdifferentiable (by simp) p).hasMFDerivAt
  set D : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ) :=
    mfderiv 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) symmDiffeomorph p with hD
  have h2 : HasFDerivWithinAt
      (writtenInExtChartAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) p symmDiffeomorph) D
      (Set.range 𝓘(ℂ, Fin 1 → ℂ)) (extChartAt 𝓘(ℂ, Fin 1 → ℂ) p p) := hc.2
  have hr : HasMFDerivAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) realMk p (D.restrictScalars ℝ) :=
    ⟨hc.1, h2.restrictScalars ℝ⟩
  rw [dMk, hr.mfderiv, ComplexStructurePath.mfderiv_mk_real]
  have hpi : mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℂ)) 𝓘(ℂ, Fin 1 → ℂ)
      (fun r : Fin 1 → AngleTorus => r) p = ContinuousLinearMap.id ℂ (Fin 1 → ℂ) :=
    TorusModel.mfderiv_pi_id p
  have hid : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℂ)) 𝓘(ℂ, Fin 1 → ℂ)
      (fun r : Fin 1 → AngleTorus => r) p :=
    mdifferentiableAt_of_isInvertible_mfderiv (hpi ▸ ⟨ContinuousLinearEquiv.refl ℂ _, rfl⟩)
  have hfun : (SymmetricProductSpace.mk : (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1)
      = symmDiffeomorph ∘ fun r : Fin 1 → AngleTorus => r :=
    funext fun r => (symmDiffeomorph_apply r).symm
  rw [hfun, mfderiv_comp p hc.mdifferentiableAt hid]
  exact congrArg (mfderiv 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) symmDiffeomorph p)
    (ContinuousLinearMap.ext_iff.1 hpi v)

/-- **The sheared paths are nearly symmetric.**  On the first symmetric product of the torus,
for a set `V` on which the generator vanishes and a Hermitian metric, the conjugate by the
shears of a path of nearly symmetric almost complex structures is one: the shears have
determinant `1` in the coordinate of the torus, so they preserve the Kähler form. -/
theorem isNearlySymmetricPathFor_shearedPath {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {V : Set (SymmetricProductSpace AngleTorus 1)}
    (hV : ∀ x ∈ V, ∀ v : Fin 1 → ℂ, shearGenerator x v = 0)
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) x}
    (hg : ∀ (p : AngleTorus) (v w : ℂ), g.inner p (I * v) (I * w) = g.inner p v w)
    {J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (shearedPath τ J) := by
  refine ⟨isAlmostComplexPath_shearedPath hτ hJ.1, fun s hs x hx v => ?_,
    fun s hs p hp v w hv hw => ?_⟩
  · have h : ∀ (t : ℝ) (u : Fin 1 → ℂ), shearAt t x u = u := fun t u => by
      show u + t • shearGenerator x u = u
      rw [hV x hx u, smul_zero, add_zero]
    show shearAt (τ s) x (J s x (shearAt (-τ s) x v)) = _
    rw [h (-τ s)]
    exact (h _ _).trans (hJ.2.1 s hs x hx v)
  · have hw' : dMk p w = shearAt (τ s) (realMk p)
        (J s (realMk p) (shearAt (-τ s) (realMk p) (dMk p v))) := by
      rw [← mfderiv_mk_eq p w, ← mfderiv_mk_eq p v]
      exact hw
    rw [shearAt_dMk] at hw'
    obtain ⟨z, hz⟩ : ∃ z, dMk p z = J s (realMk p) (dMk p (v + -τ s • torusNil p v)) :=
      mfderiv_surjective realMk p _
    have hw'' : w = z + τ s • torusNil p z := by
      refine mfderiv_injective realMk p ?_
      show dMk p w = dMk p _
      rw [← shearAt_dMk, hw', hz]
    set u : Fin 1 → ℂ := v + -τ s • torusNil p v with hu
    have hu0 : u ≠ 0 := fun h0 => hv (by
      funext k
      have h := congrFun h0 0
      rw [Subsingleton.elim k 0]
      rw [hu] at h
      simp [torusNil, nilMap_apply, Complex.ext_iff] at h ⊢
      obtain ⟨h1, h2⟩ := h
      exact ⟨by rw [h2] at h1; simpa using h1, h2⟩)
    have h1 := hJ.2.2 s hs p hp u z hu0
      (((mfderiv_mk_eq p z).trans hz).trans
        (congrArg (J s (realMk p)) (mfderiv_mk_eq p u)).symm)
    have key : ∀ a b : ℂ, g.inner (p 0) (I * a) b =
        g.inner (p 0) (1 : ℂ) (1 : ℂ) * ((starRingEnd ℂ) a * b).im :=
      fun a b => inner_I_mul_eq (fun a b => g.symm (p 0) a b) (hg (p 0)) a b
    rw [Fin.sum_univ_one, key] at h1 ⊢
    have hdet : ((starRingEnd ℂ) (v 0) * w 0).im = ((starRingEnd ℂ) (u 0) * z 0).im := by
      rw [hw'', hu]
      simp [torusNil, nilMap_apply, Complex.mul_im]
      ring
    rwa [hdet]

/-- The derivative of the quotient map commutes with multiplication by `i`. -/
theorem dMk_smul_I (p : Fin 1 → AngleTorus) (v : Fin 1 → ℂ) : dMk p (I • v) = I • dMk p v :=
  mfderiv_real_smul_I (symmDiffeomorph.mdifferentiable (by simp) p) v

/-- At the crossing, the conjugate of the complex structure by a shear with parameter
`τ(s) ≠ 0` is not the complex structure: in the coordinate of the torus it sends `1` to
`τ(s) + i`. -/
theorem shearedPath_ne {τ : ℝ → ℝ}
    {J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}
    {s : ℝ} (hτ : τ s ≠ 0) (hJ : ∀ v : Fin 1 → ℂ, J s crossing v = I • v) :
    ¬ ∀ v : Fin 1 → ℂ, shearedPath τ J s crossing v = I • v := by
  intro h
  set p : Fin 1 → AngleTorus := fun _ => AngleTorus.mk 1 1 with hp
  have hw : weight p = 1 := by
    simp [weight, hp, AngleTorus.mk]
  have h2 : (fun _ : Fin 1 => (1 : ℂ)) + -τ s • torusNil p (fun _ => 1) = fun _ => 1 := by
    funext k
    simp [torusNil, nilMap_apply]
  have h4 : shearAt (-τ s) crossing (dMk p fun _ => 1) = dMk p fun _ => 1 :=
    (shearAt_dMk _ p _).trans (congrArg _ h2)
  have h1 : shearAt (τ s) crossing
      (J s crossing (shearAt (-τ s) crossing (dMk p fun _ => 1))) = I • dMk p fun _ => 1 := h _
  have h6 : (J s crossing (dMk p fun _ => 1) : Fin 1 → ℂ) = I • dMk p fun _ => 1 := hJ _
  have h5 : dMk p (I • (fun _ => 1) + τ s • torusNil p (I • fun _ => 1)) =
      dMk p (I • fun _ => 1) := by
    have e1 : dMk p (I • fun _ => 1) = J s crossing (dMk p fun _ => 1) :=
      (dMk_smul_I p _).trans h6.symm
    refine ((shearAt_dMk (τ s) p _).symm.trans (congrArg (shearAt (τ s) crossing) e1)).trans ?_
    refine ((congrArg (fun u => shearAt (τ s) crossing (J s crossing u)) h4).symm.trans h1).trans ?_
    exact (dMk_smul_I p _).symm
  have h3 := congrFun (mfderiv_injective realMk p h5) 0
  simp [torusNil, nilMap_apply, hw] at h3
  exact hτ h3

end TorusShear
end HeegaardFloer
