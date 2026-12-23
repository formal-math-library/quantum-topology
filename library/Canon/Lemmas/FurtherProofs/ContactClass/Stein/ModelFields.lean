/-
Vector fields along which a Lefschetz function is stretched.
-/
import Canon.Lemmas.Manifold.RegularLevelTube.Fields
import Canon.Lemmas.Manifold.VectorFieldThrough
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.LefschetzFlow

/-!
# Model fields for Lefschetz flows

Near the zero fibre of a Lefschetz function the flow stretches the discs of a product structure,
near a critical point it is a saddle.  Both flows have smooth vector fields, the images of linear
fields under the parametrisation of the discs and under the inverse of a chart.  Near the other
points the function is stretched along some smooth field.

## Main definitions

* `FurtherProofs.ContactClass.pushedField`: the image of a field under a map with a section.
* `FurtherProofs.ContactClass.ZeroFibreTube.field`: the field that stretches the discs.
* `FurtherProofs.ContactClass.saddleField`: the field of a saddle.

## Main results

* `FurtherProofs.ContactClass.exists_local_field_stretching`: a field near a regular point.
* `FurtherProofs.ContactClass.ZeroFibreTube.mfderiv_field`: the function is stretched with the
  discs.
* `FurtherProofs.ContactClass.ZeroFibreTube.mfderiv_field_pos`: at the boundary the field that
  stretches the discs points outward.
* `FurtherProofs.ContactClass.mfderiv_saddleField`: the function grows along a saddle.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set

noncomputable section

namespace FurtherProofs.ContactClass

/-- The norm of a number stretched by an exponential. -/
theorem norm_exp_mul (s : ℝ) (w : ℂ) : ‖(Real.exp s * w : ℂ)‖ = Real.exp s * ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le]

section Pushed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The image of the field `Y` under the map `P` at the points `x = P (r x)`. -/
def pushedField (P : N → M) (r : M → N) (Y : (y : N) → TangentSpace J y) (x : M) :
    TangentSpace I x :=
  mfderiv J I P (r x) (Y (r x))

variable {I J} {P : N → M} {r : M → N} {Y : (y : N) → TangentSpace J y}

/-- The image of a smooth field is smooth where the section is. -/
theorem contMDiffOn_pushedField [IsManifold I ∞ M] [IsManifold J ∞ N] {U : Set M} {O : Set N}
    (hO : IsOpen O) (hP : ContMDiffOn J I ∞ P O) (hr : ContMDiffOn I J ∞ r U)
    (hrO : MapsTo r U O) (hPr : ∀ x ∈ U, P (r x) = x)
    (hY : ContMDiff J J.tangent ∞ fun y => (⟨y, Y y⟩ : TangentBundle J N)) :
    ContMDiffOn I I.tangent ∞ (fun x => (⟨x, pushedField I J P r Y x⟩ : TangentBundle I M)) U := by
  refine ((hP.contMDiffOn_tangentMapWithin le_rfl hO.uniqueMDiffOn).comp
    (hY.comp_contMDiffOn hr) fun x hx => hrO hx).congr fun x hx => ?_
  rw [Function.comp_apply, Function.comp_apply, tangentMapWithin,
    mfderivWithin_of_isOpen hO (hrO hx)]
  exact Bundle.TotalSpace.ext (hPr x hx).symm HEq.rfl

/-- The image of a curve along a field is a curve along its image. -/
theorem hasMFDerivAt_pushedField {γ : ℝ → N} {t : ℝ} (hP : MDifferentiableAt J I P (γ t))
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) J γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (γ t))))
    (hr : r (P (γ t)) = γ t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (P ∘ γ) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (pushedField I J P r Y (P (γ t)))) := by
  have key : ∀ y, y = γ t → (mfderiv J I P y (Y y) : E) = mfderiv J I P (γ t) (Y (γ t)) := by
    rintro _ rfl
    rfl
  refine (hP.hasMFDerivAt.comp t hγ).congr_mfderiv (ContinuousLinearMap.ext fun (s : ℝ) => ?_)
  exact (map_smul (mfderiv J I P (γ t)) s (Y (γ t))).trans
    (congrArg (fun v : E => s • v) (key _ hr).symm)

/-- The derivative of a function along a curve. -/
theorem hasDerivAt_of_hasMFDerivAt {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : M → G} (hf : ContMDiff I 𝓘(ℝ, G) ∞ f) {γ : ℝ → M} {t : ℝ} {v : TangentSpace I (γ t)}
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    HasDerivAt (fun s => f (γ s)) (mfderiv I 𝓘(ℝ, G) f (γ t) v : G) t := by
  have h1 := (hf.mdifferentiable (by simp) (γ t)).hasMFDerivAt.comp t hγ
  have h2 := HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := G) (hasMFDerivAt_iff_hasFDerivAt.1 h1)
  exact h2.congr_deriv (congrArg (mfderiv I 𝓘(ℝ, G) f (γ t)) (one_smul ℝ v))

end Pushed

/-- Near a point where the function `F` is a submersion it is stretched along a field through a
given vector, if it is stretched along the vector. -/
theorem exists_local_field_stretching {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {F : M → ℂ}
    (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) {x₀ : M} (hs : Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) F x₀))
    {v : TangentSpace I x₀} (hv : (mfderiv I 𝓘(ℝ, ℂ) F x₀ v : ℂ) = F x₀) :
    ∃ U ∈ 𝓝 x₀, ∃ s : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle I M)) U ∧ s x₀ = v ∧
        ∀ y ∈ U, (mfderiv I 𝓘(ℝ, ℂ) F y (s y) : ℂ) = F y := by
  let L : Fin 2 → ℂ →L[ℝ] ℝ := ![Complex.reCLM, Complex.imCLM]
  have hf : ∀ l, ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => L l (F x) := fun l => (L l).contMDiff.comp hF
  have hL : ∀ l y (w : TangentSpace I y),
      (mfderiv I 𝓘(ℝ, ℝ) (fun x => L l (F x)) y w : ℝ) = L l (mfderiv I 𝓘(ℝ, ℂ) F y w) :=
    fun l y w => DFunLike.congr_fun
      ((L l).hasMFDerivAt.comp y (hF.mdifferentiable (by simp) y).hasMFDerivAt).mfderiv w
  obtain ⟨X, hX, hX0⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := I) x₀ v
  obtain ⟨U, hU, hZ⟩ := Manifold.exists_local_fields_mfderiv_eq_single hf (x₀ := x₀) fun w => by
    obtain ⟨u, hu⟩ := hs (⟨w 0, w 1⟩ : ℂ)
    refine ⟨u, fun l => (hL l x₀ u).trans ?_⟩
    rw [hu]
    fin_cases l <;> rfl
  choose Z hZs hZ using hZ
  let a : Fin 2 → M → ℝ := fun i y => mfderiv I 𝓘(ℝ, ℝ) (fun x => L i (F x)) y (X y)
  refine ⟨U, hU, fun y => X y + ∑ i, (L i (F y) - a i y) • Z i y,
    hX.contMDiffOn.add_section (ContMDiffOn.sum_section fun i _ => ContMDiffOn.smul_section
      ((hf i).contMDiffOn.sub (Manifold.contMDiffOn_mfderiv_apply_field (hf i) hX.contMDiffOn))
      (hZs i)), ?_, fun y hy => ?_⟩
  · have h : ∀ i, L i (F x₀) - a i x₀ = 0 := fun i => by
      rw [show a i x₀ = L i (mfderiv I 𝓘(ℝ, ℂ) F x₀ (X x₀)) from hL i x₀ (X x₀), hX0, sub_eq_zero]
      exact congrArg (L i) hv.symm
    simp [h, hX0]
  · have h : ∀ l, L l (mfderiv I 𝓘(ℝ, ℂ) F y (X y + ∑ i, (L i (F y) - a i y) • Z i y)) =
        L l (F y) := fun l => by
      have h1 : ∀ i, (mfderiv I 𝓘(ℝ, ℝ) (fun x => L l (F x)) y ((L i (F y) - a i y) • Z i y) : ℝ) =
          (L i (F y) - a i y) * (Pi.single i 1 : Fin 2 → ℝ) l := fun i => by
        rw [← hZ i y hy l]
        exact map_smul _ _ _
      rw [← hL l y, map_add, map_sum]
      refine (congrArg (a l y + ·) (Finset.sum_congr rfl fun i _ => h1 i)).trans ?_
      simp [Pi.single_apply]
    exact Complex.ext (h 0) (h 1)

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ} {F : V → ℂ}

namespace ZeroFibreTube

/-- The field that stretches the discs of a product structure. -/
def field (Z : ZeroFibreTube ρ c F) : (x : V) → TangentSpace 𝓘(ℝ, ℂ × ℂ) x :=
  pushedField 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) Z (fun x => (Z.centre x, F x))
    fun q => ((0 : ℂ × ℂ), q.2)

variable (Z : ZeroFibreTube ρ c F) {x : V}

/-- The field vanishes on the zero fibre. -/
theorem field_eq_zero (hx : F x = 0) : Z.field x = 0 := by
  have key : ∀ w : ℂ, w = 0 → (mfderiv (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) Z (Z.centre x, w)
      ((0 : ℂ × ℂ), w) : ℂ × ℂ) = 0 := by
    rintro _ rfl
    exact map_zero _
  exact key _ hx

/-- The field is smooth. -/
theorem contMDiffOn_field [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ V] (hF : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ F) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ).tangent ∞
      (fun x => (⟨x, Z.field x⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) V)) Z.domain := by
  refine contMDiffOn_pushedField isOpen_univ Z.contMDiff_toFun.contMDiffOn
    (Z.contMDiff_centre.prodMk hF).contMDiffOn (mapsTo_univ _ _) Z.toFun_centre ?_
  have h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ fun w : ℂ => (⟨w, w⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) :=
    fun w => contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_id
  exact contMDiff_equivTangentBundleProd_symm.comp
    (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℂ × ℂ))).comp contMDiff_fst).prodMk
      (h.comp contMDiff_snd))

/-- The points of a disc move along the field when the disc is stretched. -/
theorem hasMFDerivAt_field (hx : x ∈ Z.domain) {t : ℝ} (ht : ‖Real.exp t * F x‖ < Z.radius) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℂ) (fun s : ℝ => Z (Z.centre x, Real.exp s * F x)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Z.field (Z (Z.centre x, Real.exp t * F x)))) := by
  have hz := Z.centre_mem x hx
  have h0 := Z.apply_centre x hx
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s : ℝ => (Real.exp s * F x : ℂ)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Real.exp t * F x : ℂ)) :=
    ((Real.hasDerivAt_exp t).ofReal_comp.mul_const (F x)).hasFDerivAt.hasMFDerivAt
  have h2 := (hasMFDerivAt_const (Z.centre x) t :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℂ) _ t 0).prodMk h1
  exact hasMFDerivAt_pushedField (P := Z) (γ := fun s => (Z.centre x, (Real.exp s * F x : ℂ)))
    (Z.contMDiff_toFun.mdifferentiable (by simp) _)
    (h2.congr_mfderiv (ContinuousLinearMap.ext fun (s : ℝ) => Prod.ext (smul_zero s).symm rfl))
    (Prod.ext (Z.centre_toFun _ hz h0 _ ht) (Z.apply_toFun _ hz h0 _ ht))

/-- For small times the stretched coordinate is smaller than the radius. -/
theorem eventually_norm_lt (hx : x ∈ Z.domain) :
    ∀ᶠ s : ℝ in 𝓝 0, ‖Real.exp s * F x‖ < Z.radius := by
  have h : Continuous fun s : ℝ => ‖(Real.exp s * F x : ℂ)‖ := by fun_prop
  exact h.continuousAt.eventually (gt_mem_nhds (by simpa using Z.norm_lt x hx))

/-- The derivative of a function along the field is that along the stretched disc. -/
theorem mfderiv_field_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : V → G}
    (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, G) ∞ f) (hx : x ∈ Z.domain) {h : ℝ → G} {h' : G}
    (hh : HasDerivAt h h' 0) (hfh : ∀ s : ℝ, ‖Real.exp s * F x‖ < Z.radius →
      f (Z (Z.centre x, Real.exp s * F x)) = h s) :
    (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, G) f x (Z.field x) : G) = h' := by
  have h0 : Z (Z.centre x, Real.exp 0 * F x) = x := by simpa using Z.toFun_centre x hx
  have h1 := hasDerivAt_of_hasMFDerivAt hf
    (Z.hasMFDerivAt_field hx (t := 0) (by simpa using Z.norm_lt x hx))
  rw [h0] at h1
  exact h1.unique (hh.congr_of_eventuallyEq ((Z.eventually_norm_lt hx).mono hfh))

/-- The function is stretched with the discs. -/
theorem mfderiv_field (hF : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ F) (hx : x ∈ Z.domain) :
    (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x (Z.field x) : ℂ) = F x := by
  refine Z.mfderiv_field_eq hF hx (h := fun s => Real.exp s * F x) ?_
    fun s hs => Z.apply_toFun _ (Z.centre_mem x hx) (Z.apply_centre x hx) _ hs
  simpa using (Real.hasDerivAt_exp 0).ofReal_comp.mul_const (F x)

/-- The field points out of the domain, off the zero fibre. -/
theorem mfderiv_field_pos (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) (hx : x ∈ Z.domain)
    (hxc : ρ x = c) (hFx : F x ≠ 0) :
    0 < (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ x (Z.field x)) := by
  have hz := Z.centre_mem x hx
  have h0 := Z.apply_centre x hx
  have hcz : c - Z.depth < ρ (Z.centre x) := by
    by_contra! h
    have h1 := Z.level_toFun_lt _ hz h0 h _ (Z.norm_lt x hx)
    rw [Z.toFun_centre x hx, hxc] at h1
    exact h1.false
  have h : HasDerivAt (fun s => ρ (Z.centre x) + (Real.exp s * ‖F x‖) ^ 2 / 2) (‖F x‖ ^ 2) 0 := by
    refine (((((Real.hasDerivAt_exp 0).mul_const ‖F x‖).pow 2).div_const 2).const_add
      (ρ (Z.centre x))).congr_deriv ?_
    simp
    ring
  refine lt_of_lt_of_eq (by positivity) (Z.mfderiv_field_eq hρ hx h fun s hs => ?_).symm
  rw [Z.level_toFun _ hz h0 hcz _ hs, norm_exp_mul]

/-- The discs of the points of the domain lie in it up to the modulus of the point. -/
theorem level_le (hx : x ∈ Z.domain) (hxc : ρ x ≤ c) {w : ℂ} (hw : ‖w‖ ≤ ‖F x‖) :
    ρ (Z (Z.centre x, w)) ≤ c := by
  have hz := Z.centre_mem x hx
  have h0 := Z.apply_centre x hx
  have hwr := hw.trans_lt (Z.norm_lt x hx)
  rcases lt_or_ge (c - Z.depth) (ρ (Z.centre x)) with h | h
  · have h1 := Z.level_toFun _ hz h0 h _ (Z.norm_lt x hx)
    rw [Z.toFun_centre x hx] at h1
    rw [Z.level_toFun _ hz h0 h _ hwr]
    have h2 : ‖w‖ ^ 2 ≤ ‖F x‖ ^ 2 := by gcongr
    linarith
  · exact (Z.level_toFun_lt _ hz h0 h _ hwr).le

end ZeroFibreTube

/-- The field of a saddle in a chart. -/
def saddleField (φ : OpenPartialHomeomorph V (ℂ × ℂ)) : (x : V) → TangentSpace 𝓘(ℝ, ℂ × ℂ) x :=
  pushedField 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) φ.symm φ fun q => ((conj q.2, conj q.1) : ℂ × ℂ)

variable {φ : OpenPartialHomeomorph V (ℂ × ℂ)} {x : V}

/-- The field vanishes at the centre of the chart. -/
theorem saddleField_eq_zero (hx : φ x = 0) : saddleField φ x = 0 := by
  have key : ∀ q : ℂ × ℂ, q = 0 → (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) φ.symm q
      (conj q.2, conj q.1) : ℂ × ℂ) = 0 := by
    rintro _ rfl
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero]
    exact map_zero _
  exact key _ hx

/-- The velocity of the curves of a saddle. -/
theorem hasDerivAt_saddle (x y : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Real.exp s * x + Complex.I * (Real.exp (-s) * y),
        conj (Real.exp s * x) + Complex.I * conj (Real.exp (-s) * y)))
      (conj (conj (Real.exp t * x) + Complex.I * conj (Real.exp (-t) * y)),
        conj (Real.exp t * x + Complex.I * (Real.exp (-t) * y))) t := by
  have h1 : HasDerivAt (fun s : ℝ => (Real.exp s : ℂ)) (Real.exp t) t :=
    (Real.hasDerivAt_exp t).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => (Real.exp (-s) : ℂ)) (-Real.exp (-t) : ℂ) t := by
    simpa using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).ofReal_comp
  have h3 : ∀ u v : ℂ, HasDerivAt
      (fun s : ℝ => (Real.exp s * u + Complex.I * (Real.exp (-s) * v) : ℂ))
      (Real.exp t * u - Complex.I * (Real.exp (-t) * v)) t := fun u v =>
    ((h1.mul_const u).add ((h2.mul_const v).const_mul Complex.I)).congr_deriv (by ring)
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj, Complex.conj_I, neg_mul,
    ← sub_eq_add_neg]
  exact (h3 x y).prodMk (h3 (conj x) (conj y))

variable (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω V)

include hφ

/-- The inverse of a complex chart is smooth as a real map. -/
theorem contMDiffOn_chart_symm :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ φ.symm φ.target := fun x hx =>
  have h := contMDiffOn_symm_of_mem_maximalAtlas hφ x hx
  ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩

/-- The field is smooth. -/
theorem contMDiffOn_saddleField [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ V] :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ).tangent ∞
      (fun x => (⟨x, saddleField φ x⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) V)) φ.source := by
  have hs : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ φ φ.source := fun x hx =>
    have h := contMDiffOn_of_mem_maximalAtlas hφ x hx
    ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩
  refine contMDiffOn_pushedField φ.open_target (contMDiffOn_chart_symm hφ) hs φ.mapsTo
    (fun x hx => φ.left_inv hx) fun q => contMDiffAt_vectorSpace_iff_contDiffAt.2 ?_
  exact ((Complex.conjCLE.contDiff.comp contDiff_snd).prodMk
    (Complex.conjCLE.contDiff.comp contDiff_fst)).contDiffAt

/-- A curve of the chart with the velocity of a saddle is a curve along the field. -/
theorem hasMFDerivAt_saddleField [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ V] {γ : ℝ → ℂ × ℂ} {t : ℝ}
    (ht : γ t ∈ φ.target) (hγ : HasDerivAt γ (conj (γ t).2, conj (γ t).1) t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℂ) (φ.symm ∘ γ) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (saddleField φ (φ.symm (γ t)))) :=
  hasMFDerivAt_pushedField (((contMDiffOn_chart_symm hφ).contMDiffAt
    (φ.open_target.mem_nhds ht)).mdifferentiableAt (by simp)) hγ.hasFDerivAt.hasMFDerivAt
    (φ.right_inv ht)

/-- The exponential of the product of the coordinates grows along the saddle. -/
theorem mfderiv_saddleField [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ V]
    (hF : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ F) {a : ℂ}
    (ha : ∀ x ∈ φ.source, F x = a * Complex.exp ((φ x).1 * (φ x).2)) (hx : x ∈ φ.source) :
    (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x (saddleField φ x) : ℂ) =
      (‖(φ x).1‖ ^ 2 + ‖(φ x).2‖ ^ 2) • F x := by
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ φ.target, φ.symm q = x := ⟨φ x, φ.map_source hx, φ.left_inv hx⟩
  let γ : ℝ → ℂ × ℂ := fun s => (q.1 + s * conj q.2, q.2 + s * conj q.1)
  have h0 : γ 0 = q := by simp [γ]
  have hl : ∀ u v : ℂ, HasDerivAt (fun s : ℝ => u + s * v) v 0 := fun u v => by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const v).const_add u
  have hγ : HasDerivAt γ (conj q.2, conj q.1) 0 := (hl _ _).prodMk (hl _ _)
  have h1 := hasDerivAt_of_hasMFDerivAt hF (hasMFDerivAt_saddleField hφ (γ := γ) (t := 0)
    (by rwa [h0]) (by rwa [h0]))
  have h2 : HasDerivAt (fun s => a * Complex.exp ((γ s).1 * (γ s).2))
      (a * (Complex.exp (q.1 * q.2) * (conj q.2 * q.2 + q.1 * conj q.1))) 0 := by
    simpa [γ] using (((hl q.1 (conj q.2)).mul (hl q.2 (conj q.1))).cexp).const_mul a
  have h3 : ∀ᶠ s in 𝓝 0, F (φ.symm (γ s)) = a * Complex.exp ((γ s).1 * (γ s).2) := by
    filter_upwards [hγ.continuousAt.eventually (φ.open_target.mem_nhds (by rwa [h0]))] with s hs
    rw [ha _ (φ.map_target hs), φ.right_inv hs]
  have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
  rw [Function.comp_apply, h0] at h4
  refine h4.trans ?_
  rw [ha _ hx, φ.right_inv hq, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.conj_mul']
  ring

end FurtherProofs.ContactClass
