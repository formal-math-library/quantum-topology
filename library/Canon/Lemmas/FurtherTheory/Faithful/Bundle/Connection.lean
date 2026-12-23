/-
The connection form of the circle bundle over the irreducible locus.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.LiftedForm
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Smooth

/-!
# The connection form of the circle bundle

The connection of a `RelatorLine` descends to the circle bundle over the irreducible locus of the
moduli space: there is a one-form whose value on the velocity of the class of a smooth curve of
vectors is the connection form of the curve.

## Main definitions and results

* `FurtherTheory.Faithful.RelatorLine.vectorForm`: the connection form on the coordinates.
* `FurtherTheory.Faithful.RelatorLine.IsConnection`: the one-forms with this property.
* `FurtherTheory.Faithful.RelatorLine.IsBundleAtlas.exists_isConnection`: they exist.
-/

open FlatConnection QuantumRep.SUn Matrix
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- Through every point of a manifold passes a curve with a given velocity. -/
theorem exists_curve_velocity {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] (q : M)
    (X : EuclideanSpace ℝ (Fin m)) : ∃ c : ℝ → M, ContMDiffAt 𝓘(ℝ) (𝓡 m) ∞ c 0 ∧ c 0 = q ∧
      (mfderiv 𝓘(ℝ) (𝓡 m) c 0 (1 : ℝ) : EuclideanSpace ℝ (Fin m)) = X := by
  set l : ℝ → EuclideanSpace ℝ (Fin m) := fun s => extChartAt (𝓡 m) q q + s • X
  have hl : HasDerivAt l X 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const X).const_add _).congr_deriv (one_smul ℝ X)
  have h0 : l 0 = extChartAt (𝓡 m) q q := by simp [l]
  have ht := extChartAt_target_mem_nhds (I := 𝓡 m) q
  have hc : ContMDiffAt 𝓘(ℝ) (𝓡 m) ∞ (fun s => (extChartAt (𝓡 m) q).symm (l s)) 0 :=
    ((contMDiffOn_extChartAt_symm q).contMDiffAt ht).comp_of_eq
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt h0
  have hq : (extChartAt (𝓡 m) q).symm (l 0) = q := by rw [h0, extChartAt_to_inv]
  refine ⟨_, hc, hq, ?_⟩
  have h := mfderiv_comp_apply_of_eq (g := extChartAt (𝓡 m) q) (0 : ℝ)
    (mdifferentiableAt_extChartAt (mem_chart_source _ q)) (hc.mdifferentiableAt (by simp)) hq (1 : ℝ)
  have he : (extChartAt (𝓡 m) q ∘ fun s => (extChartAt (𝓡 m) q).symm (l s)) =ᶠ[𝓝 0] l := by
    filter_upwards [hl.continuousAt.preimage_mem_nhds (h0 ▸ ht)] with s hs
    exact (extChartAt (𝓡 m) q).right_inv hs
  rw [he.mfderiv_eq, mfderiv_extChartAt_self, mfderiv_eq_fderiv, hl.hasFDerivAt.fderiv] at h
  exact h.symm.trans (one_smul ℝ X)

variable {g n : ℕ} {d : ZMod n}

namespace RelatorLine

variable (L : RelatorLine g n d)

/-- The connection form at a vector as a linear form on the velocities of the coordinates. -/
def vectorForm (y : L.Coord) : L.Coord →L[ℝ] ℝ :=
  ∑ i, connectionForm L.form y.1 (Module.finBasis ℝ L.Coord i).1 y.2
    (Module.finBasis ℝ L.Coord i).2 •
      LinearMap.toContinuousLinearMap ((Module.finBasis ℝ L.Coord).coord i)

variable {L}

theorem vectorForm_coord (p : L.IrrVector) (z : L.Coord) :
    L.vectorForm p.coord z = connectionForm L.form p.coord.1 z.1 p.coord.2 z.2 := by
  have hf := L.isLinearMap_form p.1.1.1
  have h : IsLinearMap ℝ fun z : L.Coord =>
      connectionForm L.form p.coord.1 z.1 p.coord.2 z.2 := by
    refine ⟨fun z z' => ?_, fun r z => ?_⟩
    · simp only [connectionForm, Prod.fst_add, Prod.snd_add, dotProduct_add, Complex.add_im]
      rw [show L.form p.coord.1 (z.1 + z'.1) = _ from hf.map_add z.1 z'.1]
      exact add_add_add_comm _ _ _ _
    · simp only [connectionForm, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, Complex.smul_im]
      rw [show L.form p.coord.1 (r • z.1) = _ from hf.map_smul r z.1, smul_add]
      rfl
  have h₁ := congrArg h.mk' ((Module.finBasis ℝ L.Coord).sum_repr z)
  rw [map_sum] at h₁
  simp only [map_smul] at h₁
  simp only [vectorForm, _root_.sum_apply, _root_.smul_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h₁
  exact mul_comm _ _

/-- The connection form does not change under rotations. -/
theorem vectorForm_rotate (p : L.IrrVector) (c : Circle) (z : L.Coord) :
    L.vectorForm (p.rotate c).coord (z.1, (c : ℂ) • z.2) = L.vectorForm p.coord z := by
  rw [vectorForm_coord, vectorForm_coord]
  change (star ((c : ℂ) • p.coord.2) ⬝ᵥ (c : ℂ) • z.2).im + _ = _
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, Complex.star_def, Complex.conj_mul',
    Circle.norm_coe, Complex.ofReal_one, one_pow, one_smul]
  rfl

theorem contDiffAt_vectorForm (p : L.IrrVector) : ContDiffAt ℝ ∞ L.vectorForm p.coord := by
  refine ContDiffAt.sum fun i _ => ContDiffAt.fun_smul ?_ contDiffAt_const
  have h₁ : ContDiff ℝ ∞ fun y : L.Coord =>
      (star y.2 ⬝ᵥ (Module.finBasis ℝ L.Coord i).2).im := by
    simp only [dotProduct, Pi.star_apply]
    refine Complex.imCLM.contDiff.comp (ContDiff.sum fun j _ => ContDiff.mul ?_ contDiff_const)
    exact Complex.conjCLE.contDiff.comp (by fun_prop)
  have h₂ := L.contDiffAt_form p.1.1.1 (Module.finBasis ℝ L.Coord i).1
  exact h₁.contDiffAt.add (h₂.comp p.coord (contDiff_fst.prodMk contDiff_const).contDiffAt)

/-- The connection form of a curve of vectors does not change when the curve is conjugated. -/
theorem vectorForm_deriv_eq (hg : 0 < g) {f f' : ℝ → L.IrrVector} {t : ℝ}
    (hf : ContDiffAt ℝ ∞ (fun s => (f s).coord) t) (hf' : ContDiffAt ℝ ∞ (fun s => (f' s).coord) t)
    (h : ∀ᶠ s in 𝓝 t, (f s).toTotalIrr = (f' s).toTotalIrr) :
    L.vectorForm (f t).coord (deriv (fun s => (f s).coord) t) =
      L.vectorForm (f' t).coord (deriv (fun s => (f' s).coord) t) := by
  obtain ⟨k, hk, hkf⟩ := IrrVector.exists_conjugator hg (I := 𝓘(ℝ))
    (IrrVector.isSmoothFamilyAt_rep hf.contMDiffAt)
    (IrrVector.isSmoothFamilyAt_rep hf'.contMDiffAt) h
  have hfd := (hf.differentiableAt (by simp))
  have h₁ := L.basic (fun s => ConjAct.toConjAct (k s)) (fun s => (f s).1.1.1)
    (fun s => (f s).1.1.2) t (fun i j => (hk i j).contDiffAt.differentiableAt (by simp))
    hfd.fst hfd.snd
    (Filter.Eventually.of_forall fun s => (f s).1.2)
  have h₂ : ∀ {f : ℝ → L.IrrVector}, DifferentiableAt ℝ (fun s => (f s).coord) t →
      deriv (fun s => (f s).coord) t =
        (deriv (fun s => entries (f s).1.1.1) t, deriv (fun s => (f s).1.1.2) t) := fun h =>
    (h.fst.hasDerivAt.prodMk h.snd.hasDerivAt).deriv
  rw [vectorForm_coord, vectorForm_coord, h₂ hfd, h₂ (hf'.differentiableAt (by simp))]
  refine h₁.symm.trans ?_
  have h₃ : (fun s => entries (ConjAct.toConjAct (k s) • (f s).1.1.1)) =ᶠ[𝓝 t]
      fun s => entries (f' s).1.1.1 := hkf.mono fun s hs => congrArg (fun p => entries p.1.1) hs
  have h₄ : (fun s => L.act (ConjAct.ofConjAct (ConjAct.toConjAct (k s))).1 *ᵥ (f s).1.1.2) =ᶠ[𝓝 t]
      fun s => (f' s).1.1.2 := hkf.mono fun s hs => congrArg (fun p => p.1.2) hs
  rw [h₃.deriv_eq, h₄.deriv_eq]
  rw [show entries (ConjAct.toConjAct (k t) • (f t).1.1.1) = _ from h₃.eq_of_nhds,
    show L.act (ConjAct.ofConjAct (ConjAct.toConjAct (k t))).1 *ᵥ (f t).1.1.2 = _ from
      h₄.eq_of_nhds]
  rfl

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n + 1))) L.TotalIrr]

/-- A one-form on the bundle is the connection form when its value on the velocity of the class of
a smooth curve of vectors is the connection form of the curve. -/
def IsConnection (θ : Π q : L.TotalIrr, TangentSpace (𝓡 (moduliDim g n + 1)) q →L[ℝ] ℝ) : Prop :=
  ∀ (f : ℝ → L.IrrVector) (t : ℝ), ContDiffAt ℝ ∞ (fun s => (f s).coord) t →
    θ (f t).toTotalIrr
        (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) (fun s => (f s).toTotalIrr) t (1 : ℝ)) =
      L.vectorForm (f t).coord (deriv (fun s => (f s).coord) t)

namespace IsConnection

variable {θ : Π q : L.TotalIrr, TangentSpace (𝓡 (moduliDim g n + 1)) q →L[ℝ] ℝ}

/-- The connection form is the pullback of the connection form of the vectors along smooth
lifts. -/
theorem eq_of_lift [IsManifold (𝓡 (moduliDim g n + 1)) ∞ L.TotalIrr] (hθ : IsConnection θ)
    {Λ : L.TotalIrr → L.IrrVector} (hΛ : ∀ q, (Λ q).toTotalIrr = q) {q : L.TotalIrr}
    (hq : ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, L.Coord) ∞ (fun p => (Λ p).coord) q)
    (X : TangentSpace (𝓡 (moduliDim g n + 1)) q) :
    θ q X = L.vectorForm (Λ q).coord
      (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, L.Coord) (fun p => (Λ p).coord) q X) := by
  obtain ⟨c, hc, rfl, rfl⟩ := exists_curve_velocity (m := moduliDim g n + 1) q X
  have h₁ := hθ (fun s => Λ (c s)) 0
    (ContMDiffAt.comp (g := fun p => (Λ p).coord) 0 hq hc).contDiffAt
  have h₂ := hasDerivAt_comp_curve (f := fun p => (Λ p).coord) (c := c) (t := 0)
    (hq.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  rw [h₂.deriv] at h₁
  have h₃ : ∀ c' : ℝ → L.TotalIrr, c' = c →
      θ (c' 0) (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) c' 0 (1 : ℝ)) =
        θ (c 0) (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) c 0 (1 : ℝ)) := by
    rintro _ rfl
    rfl
  exact (h₃ _ (funext fun s => hΛ (c s))).symm.trans h₁

/-- The value of the connection form on the velocity of a curve with a smooth lift. -/
theorem apply_curve (hθ : IsConnection θ) {f : ℝ → L.IrrVector} {c : ℝ → L.TotalIrr} {t : ℝ}
    (hfc : ∀ s, (f s).toTotalIrr = c s) (hf : ContDiffAt ℝ ∞ (fun s => (f s).coord) t)
    {q : L.TotalIrr} (hq : c t = q) :
    θ q (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) c t (1 : ℝ) :
        EuclideanSpace ℝ (Fin (moduliDim g n + 1))) =
      L.vectorForm (f t).coord (deriv (fun s => (f s).coord) t) := by
  obtain rfl : (fun s => (f s).toTotalIrr) = c := funext hfc
  subst hq
  exact hθ f t hf

/-- The connection form of the rotations is one. -/
theorem apply_rotation (hθ : IsConnection θ) (q : L.TotalIrr) :
    θ q (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) (fun t : ℝ => q.rotate (Circle.exp t)) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin (moduliDim g n + 1))) = 1 := by
  obtain ⟨p, rfl⟩ := IrrVector.surjective_toTotalIrr q
  have h₁ : HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ)) Complex.I 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
    simpa using h
  have h₂ : HasDerivAt (fun t : ℝ => (p.rotate (Circle.exp t)).coord)
      ((0, Complex.I • p.coord.2) : L.Coord) 0 :=
    (hasDerivAt_const (0 : ℝ) p.coord.1).prodMk (h₁.smul_const p.coord.2)
  have h₃ : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, L.Coord) ∞ (fun t => (p.rotate (Circle.exp t)).coord) 0 :=
    IrrVector.contMDiffAt_rotate (f := fun _ => p) contMDiffAt_const
      (contMDiff_coe_circle.comp contMDiff_circleExp).contMDiffAt
  have h₄ : p.rotate (Circle.exp 0) = p := Subtype.ext (by
    rw [Circle.exp_zero]
    exact one_smul _ p.1)
  have h₅ : (star p.coord.2 ⬝ᵥ Complex.I • p.coord.2).im + L.form p.coord.1 0 = 1 := by
    rw [show L.form p.coord.1 0 = 0 from (L.isLinearMap_form p.1.1.1).map_zero, dotProduct_smul,
      p.star_dotProduct_coord]
    simp
  refine (hθ.apply_curve (f := fun t => p.rotate (Circle.exp t)) (fun _ => rfl) h₃.contDiffAt
    (congrArg IrrVector.toTotalIrr h₄)).trans ?_
  rw [h₂.deriv, h₄, vectorForm_coord]
  exact h₅

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]

/-- The connection form is smooth. -/
theorem contMDiff_apply [IsManifold (𝓡 (moduliDim g n + 1)) ∞ L.TotalIrr] (hθ : IsConnection θ)
    (hB : L.IsBundleAtlas) (hA : IsModuliAtlas g n d) (hg : 0 < g)
    {X : Π q : L.TotalIrr, TangentSpace (𝓡 (moduliDim g n + 1)) q}
    (hX : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)).tangent ∞
      fun q => (⟨q, X q⟩ : TangentBundle (𝓡 (moduliDim g n + 1)) L.TotalIrr)) :
    ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) ∞ fun q => θ q (X q) := fun q => by
  obtain ⟨Λ, hΛ, hΛs⟩ := hB.exists_lift hA hg q
  obtain ⟨Λ', hΛ', hΛΛ'⟩ := exists_contMDiff_eventuallyEq hΛs
  have h₁ : ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, L.Coord) ∞
      (Manifold.frameDeriv (fun _ : Unit => X) () Λ') :=
    Manifold.contMDiff_frameDeriv hX hΛ'
  have h₂ : ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, L.Coord →L[ℝ] ℝ) ∞
      (fun p => L.vectorForm (Λ' p)) q := by
    have h := contDiffAt_vectorForm (Λ q)
    rw [← hΛΛ'.eq_of_nhds] at h
    exact ContMDiffAt.comp (g := L.vectorForm) q h.contMDiffAt (hΛ' q)
  refine (h₂.clm_apply (h₁ q)).congr_of_eventuallyEq ?_
  filter_upwards [hΛs, hΛΛ'.eventuallyEq_nhds] with p hp hp'
  rw [hθ.eq_of_lift hΛ hp, hp'.eq_of_nhds, Manifold.frameDeriv, hp'.mfderiv_eq]
  rfl

/-- The connection form is invariant under the rotations. -/
theorem apply_mfderiv_rotate [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]
    [IsManifold (𝓡 (moduliDim g n + 1)) ∞ L.TotalIrr] (hθ : IsConnection θ)
    (hB : L.IsBundleAtlas) (hA : IsModuliAtlas g n d) (hg : 0 < g) (t : ℝ) (q : L.TotalIrr)
    (X : TangentSpace (𝓡 (moduliDim g n + 1)) q) :
    θ (q.rotate (Circle.exp t)) (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1))
      (fun p : L.TotalIrr => p.rotate (Circle.exp t)) q X) = θ q X := by
  obtain ⟨Λ, hΛ, hΛs⟩ := hB.exists_lift hA hg q
  obtain ⟨c, hc, rfl, rfl⟩ := exists_curve_velocity (m := moduliDim g n + 1) q X
  have h₁ : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, L.Coord) ∞ (fun s => (Λ (c s)).coord) 0 :=
    ContMDiffAt.comp (g := fun p => (Λ p).coord) 0 hΛs.self_of_nhds hc
  have h₂ := IrrVector.contMDiffAt_rotate (c := fun _ => Circle.exp t) h₁ contMDiffAt_const
  have h₃ := hθ.apply_curve (c := c) (fun s => hΛ (c s)) h₁.contDiffAt rfl
  have h₄ := hθ.apply_curve (c := fun s => (c s).rotate (Circle.exp t))
    (f := fun s => (Λ (c s)).rotate (Circle.exp t))
    (fun s => congrArg (TotalIrr.rotate (Circle.exp t)) (hΛ (c s))) h₂.contDiffAt rfl
  have h₅ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) ∞
      fun p : L.TotalIrr => p.rotate (Circle.exp t) :=
    (hB.contMDiff_rotate hA hg).comp (contMDiff_const.prodMk contMDiff_id)
  have h₆ := mfderiv_comp_apply (I := 𝓘(ℝ)) (I' := 𝓡 (moduliDim g n + 1))
    (I'' := 𝓡 (moduliDim g n + 1)) (0 : ℝ) (g := fun p : L.TotalIrr => p.rotate (Circle.exp t))
    (f := c) (h₅.mdifferentiable (by simp) _) (hc.mdifferentiableAt (by simp)) (1 : ℝ)
  have h₇ := (h₁.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have h₈ : HasDerivAt (fun s => ((Λ (c s)).rotate (Circle.exp t)).coord)
      ((deriv (fun s => (Λ (c s)).coord) 0).1,
        (Circle.exp t : ℂ) • (deriv (fun s => (Λ (c s)).coord) 0).2) 0 :=
    ((ContinuousLinearMap.fst ℝ _ _).prod ((Circle.exp t : ℂ) •
      ContinuousLinearMap.snd ℝ (Fin g × Fin 2 → Fin n → Fin n → ℂ)
        (L.ι → ℂ))).hasFDerivAt.comp_hasDerivAt 0 h₇
  rw [h₈.deriv, vectorForm_rotate] at h₄
  refine Eq.trans ?_ (h₄.trans h₃.symm)
  exact congrArg (θ ((c 0).rotate (Circle.exp t))) h₆.symm

end IsConnection

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]

/-- The connection form exists. -/
theorem IsBundleAtlas.exists_isConnection
    [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] (hB : L.IsBundleAtlas)
    (hA : IsModuliAtlas g n d) (hg : 0 < g) :
    ∃ θ : Π q : L.TotalIrr, TangentSpace (𝓡 (moduliDim g n + 1)) q →L[ℝ] ℝ, IsConnection θ := by
  choose Λ hΛ hΛs using hB.exists_lift hA hg
  refine ⟨fun q => (L.vectorForm (Λ q q).coord).comp
    (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, L.Coord) (fun p => (Λ q p).coord) q), fun f t hf => ?_⟩
  have hc : ContMDiffAt 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) ∞ (fun s => (f s).toTotalIrr) t :=
    hB.contMDiffAt_toTotalIrr hA hg hf.contMDiffAt
  set q := (f t).toTotalIrr with hq
  have hs : ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, L.Coord) ∞ (fun p => (Λ q p).coord) q :=
    (hΛs q).self_of_nhds
  have h₁ := hasDerivAt_comp_curve (f := fun p => (Λ q p).coord) (c := fun s => (f s).toTotalIrr)
    (t := t) (hs.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  have h₂ : ContDiffAt ℝ ∞ (fun s => (Λ q (f s).toTotalIrr).coord) t :=
    (ContMDiffAt.comp (g := fun p => (Λ q p).coord) t hs hc).contDiffAt
  rw [vectorForm_deriv_eq (f' := fun s => Λ q (f s).toTotalIrr) hg hf h₂
    (Filter.Eventually.of_forall fun s => (hΛ q _).symm), h₁.deriv]
  rfl

end RelatorLine

end FurtherTheory.Faithful
