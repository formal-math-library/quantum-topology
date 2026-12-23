/-
Conjugates of a family of almost complex structures on the torus of two angles by small shears.
-/
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients
import Canon.Lemmas.HeegaardFloer.TorusShear

/-!
# Sheared families on the torus

A family `J a` of almost complex structures on the first symmetric product of the torus, for `a` in a
subset `D` of a normed space, is conjugated by the shears whose parameter is a function of `a`.  The
conjugates are smooth and nearly symmetric when the family is, they tend to it when the parameter
tends to zero, and they change the image of the horizontal vector at the crossing.

## Main results

* `HeegaardFloer.TorusShear.contMDiffOn_shearedFamily`,
  `HeegaardFloer.TorusShear.isNearlySymmetric_shearedFamily`: the conjugates are such families.
* `HeegaardFloer.TorusShear.tendstoUniformlyOn_shearedFamily`: convergence of all derivatives.
* `HeegaardFloer.TorusShear.re_horizontalImage_shearedFamily`: with the right parameter the image of
  the horizontal vector has any given horizontal part.
-/

noncomputable section

namespace HeegaardFloer
namespace TorusShear

open Complex Set Filter ModuliTransport PathCoefficients
open scoped Manifold ContDiff Topology

variable {P : Type*}

/-- The conjugates of the structures `J a` by the shears with the parameters `τ a`. -/
def shearedFamily (τ : P → ℝ) (J : P → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x) :
    P → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
  fun a x => (shearAt (τ a) x).comp
    ((J a x : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)).comp (shearAt (-τ a) x))

variable {τ : P → ℝ} {J : P → ∀ x : SymmetricProductSpace AngleTorus 1,
  TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x} {D : Set P}

/-- Where the parameter is zero nothing changes. -/
theorem shearedFamily_of_eq_zero {a : P} (h : τ a = 0) : shearedFamily τ J a = J a := by
  have h0 : ∀ y, shearAt 0 y = ContinuousLinearMap.id ℝ (Fin 1 → ℂ) := fun y => by
    refine ContinuousLinearMap.ext fun v => ?_
    show v + (0 : ℝ) • shearGenerator y v = v
    simp
  have key : ∀ (L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (x : SymmetricProductSpace AngleTorus 1),
      (shearAt (τ a) x).comp (L.comp (shearAt (-τ a) x)) = L := fun L x => by
    rw [h, neg_zero, h0, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  funext x
  exact key _ x

/-- The conjugates of nearly symmetric structures are nearly symmetric. -/
theorem isNearlySymmetric_shearedFamily {α β : Fin 1 → Set AngleTorus} {B : Set AngleTorus} {a : P}
    (h : IsNearlySymmetric α β B cornerSet AngleTorus.flatMetric (J a)) :
    IsNearlySymmetric α β B cornerSet AngleTorus.flatMetric (shearedFamily τ J a) :=
  ⟨h.1, isNearlySymmetricPathFor_shearedPath (τ := fun _ => τ a) contDiff_const
    (fun _ hx v => shearGenerator_eq_zero hx v) AngleTorus.flatMetric_mul_I h.2⟩

/-! ### Values at the crossing -/

/-- The image of the horizontal unit vector at the crossing under an endomorphism of the tangent
space there, in the coordinate of the torus. -/
def horizontalImage (L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) : ℂ :=
  dMkInv crossing (L (dMk (fun _ => AngleTorus.mk 1 1) fun _ => 1)) 0

/-- The image of the horizontal vector depends continuously on the endomorphism. -/
theorem continuous_horizontalImage : Continuous horizontalImage :=
  (continuous_apply 0).comp ((dMkInv crossing).continuous.comp
    (ContinuousLinearMap.apply ℝ (Fin 1 → ℂ) _).continuous)

/-- A shear with parameter `t` moves the image `x + i y` of the horizontal vector to
`x + t y + i y`. -/
theorem horizontalImage_shearedFamily (a : P) :
    horizontalImage (shearedFamily τ J a crossing) =
      horizontalImage (J a crossing) + τ a * (horizontalImage (J a crossing)).im := by
  set p : Fin 1 → AngleTorus := fun _ => AngleTorus.mk 1 1 with hp
  set e : Fin 1 → ℂ := fun _ => 1 with he
  have hw : weight p = 1 := by
    simp [weight, hp, AngleTorus.mk]
  have h2 : e + -τ a • torusNil p e = e := by
    funext k
    simp [torusNil, nilMap_apply, he]
  have h4 : shearAt (-τ a) crossing (dMk p e) = dMk p e :=
    (shearAt_dMk _ p _).trans (congrArg _ h2)
  have hsym : realMk.symm crossing = p := realMk.symm_apply_apply p
  have key : ∀ L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ),
      dMkInv crossing (shearAt (τ a) crossing (L (shearAt (-τ a) crossing (dMk p e)))) 0 =
        dMkInv crossing (L (dMk p e)) 0 + τ a * (dMkInv crossing (L (dMk p e)) 0).im := fun L => by
    set u := dMkInv crossing (L (dMk p e)) with hu
    have h5 : dMk p u = L (dMk p e) := by
      have := dMk_dMkInv crossing (L (dMk p e))
      rwa [hsym] at this
    have h6 : shearAt (τ a) crossing (dMk p u) = dMk p (u + τ a • torusNil p u) :=
      shearAt_dMk _ p u
    have h7 : dMkInv crossing (dMk p (u + τ a • torusNil p u)) = u + τ a • torusNil p u :=
      dMkInv_dMk p _
    rw [h4, ← h5, h6, h7]
    simp [torusNil, nilMap_apply, hw]
  exact key _

/-- An almost complex structure does not send the horizontal vector to a multiple of itself. -/
theorem im_horizontalImage_ne_zero {L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)} (hL : ∀ v, L (L v) = -v) :
    (horizontalImage L).im ≠ 0 := fun h => by
  set p : Fin 1 → AngleTorus := fun _ => AngleTorus.mk 1 1 with hp
  set e : Fin 1 → ℂ := fun _ => 1 with he
  have hsym : realMk.symm crossing = p := realMk.symm_apply_apply p
  have h5 : dMk p (dMkInv crossing (L (dMk p e))) = L (dMk p e) := by
    have := dMk_dMkInv crossing (L (dMk p e))
    rwa [hsym] at this
  set r : ℝ := (horizontalImage L).re with hr
  have h6 : dMkInv crossing (L (dMk p e)) = r • e := by
    funext k
    rw [Subsingleton.elim k 0]
    refine Complex.ext ?_ ?_
    · simp [hr, he]
      rfl
    · simp [he]
      exact h
  rw [h6, map_smul] at h5
  have h7 := hL (dMk p e)
  rw [← h5, map_smul, ← h5, ← neg_one_smul ℝ, smul_smul] at h7
  have h8 : dMk p ((r * r) • e) = dMk p ((-1 : ℝ) • e) := by rw [map_smul, map_smul, h7]
  have h9 := congrArg Complex.re (congrFun (mfderiv_injective realMk p h8) 0)
  simp [he] at h9
  nlinarith [mul_self_nonneg r]

/-- With the parameter `(r - x) / y`, where `x + i y` is the image of the horizontal vector under an
almost complex structure, the conjugate sends this vector to one with horizontal part `r`. -/
theorem re_horizontalImage_shearedFamily {a : P}
    (h : ∀ v, (J a crossing : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (J a crossing v) = -v) {r : ℝ}
    (hτ : τ a = (r - (horizontalImage (J a crossing)).re) / (horizontalImage (J a crossing)).im) :
    (horizontalImage (shearedFamily τ J a crossing)).re = r := by
  rw [horizontalImage_shearedFamily, hτ]
  simp [im_horizontalImage_ne_zero h]

/-! ### Smoothness and convergence -/

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The conjugates of a smooth family are a smooth family. -/
theorem contMDiffOn_shearedFamily (hτ : ContDiff ℝ ∞ τ)
    (hJ : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ).tangent ∞
      (fun p : P × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) =>
        (⟨p.2.1, J p.1 p.2.1 p.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))) (D ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ).tangent ∞
      (fun p : P × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) =>
        (⟨p.2.1, shearedFamily τ J p.1 p.2.1 p.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))) (D ×ˢ univ) := by
  have h1 := contMDiff_fst (I := 𝓘(ℝ, P)) (J := 𝓘(ℝ, Fin 1 → ℂ).tangent)
    (M := P) (N := TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)) (n := ∞)
  have h2 := contMDiff_snd (I := 𝓘(ℝ, P)) (J := 𝓘(ℝ, Fin 1 → ℂ).tangent)
    (M := P) (N := TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)) (n := ∞)
  have hin := (contMDiff_shearVector 1 (τ := fun t : ℝ => -t) contDiff_id.neg).comp
    ((hτ.contMDiff.comp h1).prodMk h2)
  have hmid := hJ.comp ((h1.prodMk hin).contMDiffOn (s := D ×ˢ univ)) fun a ha =>
    ⟨ha.1, mem_univ _⟩
  refine ((contMDiff_shearVector 1 (τ := fun t : ℝ => t) contDiff_id).comp_contMDiffOn
    ((hτ.contMDiff.comp h1).contMDiffOn.prodMk hmid)).congr fun a _ => ?_
  have key : ∀ (L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (x : SymmetricProductSpace AngleTorus 1)
      (v : Fin 1 → ℂ) (t : ℝ),
      (shearAt t x).comp (L.comp (shearAt (-t) x)) v =
        (1 : ℝ) • L ((1 : ℝ) • v + (-t) • shearGenerator x v) +
          t • shearGenerator x (L ((1 : ℝ) • v + (-t) • shearGenerator x v)) :=
    fun L x v t => by
    simp [shearAt]
    abel
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (key _ _ _ _))

/-- When the parameter is a multiple `t b` of a smooth function, the derivatives of the coefficients
of the conjugates tend to those of the family, uniformly on compact sets, as `t` tends to zero. -/
theorem tendstoUniformlyOn_shearedFamily {b : P → ℝ} (hb : ContDiff ℝ ∞ b)
    (hD : UniqueDiffOn ℝ D)
    (hJ : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ).tangent ∞
      (fun p : P × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) =>
        (⟨p.2.1, J p.1 p.2.1 p.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))) (D ×ˢ univ))
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (x₀ : SymmetricProductSpace AngleTorus 1) (k : ℕ)
    {K : Set (P × (Fin 1 → ℂ))} (hK : IsCompact K)
    (hKs : K ⊆ D ×ˢ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target) :
    TendstoUniformlyOn
      (fun n => iteratedFDerivWithin ℝ k (fun p : P × (Fin 1 → ℂ) =>
          coefficients (E := Fin 1 → ℂ) (fun _ => shearedFamily (fun z => t n * b z) J p.1) x₀
            (0, p.2)) (D ×ˢ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target))
      (iteratedFDerivWithin ℝ k (fun p : P × (Fin 1 → ℂ) =>
          coefficients (E := Fin 1 → ℂ) (fun _ => J p.1) x₀ (0, p.2))
        (D ×ˢ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target)) atTop K := by
  set T := (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target with hT
  let N : P → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
    fun _ x => shearGenerator x
  set C := fun (F : P → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)
      (p : P × (Fin 1 → ℂ)) => coefficients (E := Fin 1 → ℂ) (fun _ => F p.1) x₀ (0, p.2) with hC
  have hCJ : ContDiffOn ℝ ∞ (C J) (D ×ˢ T) := FloerAnalysis.contDiffOn_coefficients_family hJ x₀
  have hCN : ContDiffOn ℝ ∞ (C N) (D ×ˢ T) := FloerAnalysis.contDiffOn_coefficients_family (by
    have h := ((contMDiff_shearVector 0 (τ := fun _ : ℝ => (1 : ℝ)) contDiff_const).comp
      ((contMDiff_const (c := (0 : ℝ))).prodMk (contMDiff_snd (I := 𝓘(ℝ, P))
        (J := 𝓘(ℝ, Fin 1 → ℂ).tangent) (M := P)
        (N := TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)))))
    refine (h.contMDiffOn (s := D ×ˢ univ)).congr fun a _ => ?_
    have key : ∀ (L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (v : Fin 1 → ℂ),
        L v = (0 : ℝ) • v + (1 : ℝ) • L v := fun L v => by simp
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (key _ _))) x₀
  have hbD : ContDiffOn ℝ ∞ (fun p : P × (Fin 1 → ℂ) => b p.1) (D ×ˢ T) :=
    (hb.comp contDiff_fst).contDiffOn
  set A : P × (Fin 1 → ℂ) → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := fun p =>
    b p.1 • ((C N p).comp (C J p) - (C J p).comp (C N p)) with hA
  set B : P × (Fin 1 → ℂ) → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := fun p =>
    -(b p.1 ^ 2) • (C N p).comp ((C J p).comp (C N p)) with hB
  have hval : ∀ s : ℝ, ∀ p ∈ D ×ˢ T,
      C (shearedFamily (fun z => s * b z) J) p = C J p + s • A p + s ^ 2 • B p := by
    intro s p hp
    have key : ∀ (r : ℝ) (L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (x : SymmetricProductSpace AngleTorus 1),
        (shearAt r x).comp (L.comp (shearAt (-r) x)) =
          (L + r • ((shearGenerator x).comp L + (-1 : ℝ) • L.comp (shearGenerator x))) +
            (-(r ^ 2)) • (shearGenerator x).comp (L.comp (shearGenerator x)) := fun r L x => by
      ext v
      simp [shearAt, sq]
      ring
    let J' : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
        TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x := fun _ => J p.1
    let N' : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
        TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x := fun _ => N p.1
    have hfield : (fun (_ : ℝ) => shearedFamily (fun z => s * b z) J p.1) =
        fun r x => (J' r x + (s * b p.1) • ((N' r x).comp (J' r x) +
          (-1 : ℝ) • (J' r x).comp (N' r x))) +
            (-((s * b p.1) ^ 2)) • (N' r x).comp ((J' r x).comp (N' r x)) := by
      funext r x
      exact key _ _ x
    have e1 : ∀ F G : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
        TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x,
        coefficients (E := Fin 1 → ℂ) (fun r x => (F r x).comp (G r x)) x₀ (0, p.2) =
          (coefficients F x₀ (0, p.2)).comp (coefficients G x₀ (0, p.2)) := fun F G =>
      coefficients_comp F G x₀ hp.2
    show coefficients (E := Fin 1 → ℂ) (fun _ => shearedFamily (fun z => s * b z) J p.1) x₀
      (0, p.2) = _
    rw [hfield, coefficients_add_smul (fun r x => J' r x + (s * b p.1) • ((N' r x).comp (J' r x) +
        (-1 : ℝ) • (J' r x).comp (N' r x))), coefficients_add_smul J',
      coefficients_add_smul (fun r x => (N' r x).comp (J' r x))]
    simp only [Pi.add_apply, Pi.smul_apply, e1]
    ext v
    simp [hA, hB, hC, J', N']
    ring
  have hle : ((k : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  refine (tendstoUniformlyOn_add_smul ht
    (hD.prod (isOpen_extChartAt_target x₀).uniqueDiffOn) (hCJ.of_le hle)
    ((hbD.smul ((hCN.clm_comp hCJ).sub (hCJ.clm_comp hCN))).of_le hle)
    (((hbD.pow 2).neg.smul (hCN.clm_comp (hCJ.clm_comp hCN))).of_le hle) hK hKs).congr
    (Eventually.of_forall fun n p hp => ?_)
  exact iteratedFDerivWithin_congr (fun q hq => (hval (t n) q hq).symm) (hKs hp) k

end TorusShear
end HeegaardFloer
