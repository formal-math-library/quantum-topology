/-
Sums, duals and other operations on vector bundles over the moduli spaces of stable curves.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Basic

/-!
# Operations on curve bundles

The operations of linear algebra on the fibres of curve bundles are curve bundles again, with the
frames made in the same way.

* `GromovWitten.CurveBundle.trivial`: the trivial bundle with given weights.
* `GromovWitten.CurveBundle.sum`, `GromovWitten.CurveBundle.pi`: direct sums.
* `GromovWitten.CurveBundle.dual`: the dual bundle.
* `GromovWitten.CurveBundle.power`: the same bundle, the weights multiplied by a number.
* `GromovWitten.CurveBundle.Total.map`: the map of total spaces given by maps of the fibres;
  `GromovWitten.CurveBundle.Total.continuous_map`.
-/

open Set Filter Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

/-- If linear automorphisms of a coordinate space tend to one at every vector, then so do their
inverses. -/
theorem tendsto_symm_apply {ι α : Type*} [Finite ι] {l : Filter α} {A : α → (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)}
    {B : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)} (h : ∀ y, Tendsto (fun k => A k y) l (𝓝 (B y))) (y : ι → ℂ) :
    Tendsto (fun k => (A k).symm y) l (𝓝 (B.symm y)) := by
  classical
  have := Fintype.ofFinite ι
  have hinv : ∀ E : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ),
      E.symm y = (LinearMap.toMatrix' E.toLinearMap)⁻¹.mulVec y := by
    intro E
    have hE : (LinearMap.toMatrix' E.toLinearMap)⁻¹ = LinearMap.toMatrix' E.symm.toLinearMap := by
      refine Matrix.inv_eq_left_inv ?_
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    rw [hE, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix', LinearEquiv.coe_coe]
  simp only [hinv]
  have hM : Tendsto (fun k => LinearMap.toMatrix' (A k).toLinearMap) l
      (𝓝 (LinearMap.toMatrix' B.toLinearMap)) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
      simpa [LinearMap.toMatrix'_apply] using tendsto_pi_nhds.1 (h (Pi.single j 1)) i
  have hdet : (LinearMap.toMatrix' B.toLinearMap).det ≠ 0 := by
    rw [LinearMap.det_toMatrix']
    exact (LinearEquiv.isUnit_det' B).ne_zero
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  have hcont : ContinuousAt (fun M : Matrix ι ι ℂ => (M.det⁻¹ • M.adjugate).mulVec y)
      (LinearMap.toMatrix' B.toLinearMap) :=
    Continuous.continuousAt (f := fun N : Matrix ι ι ℂ => N.mulVec y)
      (continuous_id.matrix_mulVec continuous_const) |>.comp
      (((continuous_id.matrix_det.continuousAt).inv₀ hdet).smul
        continuous_id.matrix_adjugate.continuousAt)
  exact hcont.tendsto.comp hM

namespace CurveBundle

variable {g n : ℕ} {ι : Type} {w : ι → ℕ}

/-- The trivial bundle with given weights. -/
def trivial (g n : ℕ) (w : ι → ℕ) : CurveBundle g n w where
  fibre _ := ι → ℂ
  dilate _ t := LinearMap.pi fun i => t ^ w i • LinearMap.proj i
  map _ _ := .refl ℂ _
  map_trans _ _ _ _ _ := rfl
  map_dilate _ _ _ _ := rfl
  domain _ _ := univ
  isOpen_domain _ _ := isOpen_univ
  zero_mem_domain _ _ := mem_univ _
  frame _ _ _ := .refl ℂ _
  frame_dilate _ _ _ _ _ _ := rfl
  tendsto_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := tendsto_const_nhds

variable (V : CurveBundle g n w)

/-- The direct sum of two curve bundles. -/
def sum {ι' : Type} {w' : ι' → ℕ} (V' : CurveBundle g n w') :
    CurveBundle g n (Sum.elim w w') where
  fibre C := V.fibre C × V'.fibre C
  dilate C t := (V.dilate C t).prodMap (V'.dilate C t)
  map e he := (V.map e he).prodCongr (V'.map e he)
  map_trans e e' he he' v :=
    Prod.ext (V.map_trans e e' he he' v.1) (V'.map_trans e e' he he' v.2)
  map_dilate e he t v := Prod.ext (V.map_dilate e he t v.1) (V'.map_dilate e he t v.2)
  domain F hN := V.domain F hN ∩ V'.domain F hN
  isOpen_domain F hN := (V.isOpen_domain F hN).inter (V'.isOpen_domain F hN)
  zero_mem_domain F hN := ⟨V.zero_mem_domain F hN, V'.zero_mem_domain F hN⟩
  frame F hN a := ((V.frame F hN a).prodCongr (V'.frame F hN a)).trans
    (LinearEquiv.sumArrowLequivProdArrow ι ι' ℂ ℂ).symm
  frame_dilate F hN a t v i := by
    cases i with
    | inl i => exact V.frame_dilate F hN a t v.1 i
    | inr i => exact V'.frame_dilate F hN a t v.2 i
  tendsto_frame F hN F' hN' a ha a' ha' p p' h h' hp hp' e he γ hγ hlim y := by
    refine tendsto_pi_nhds.2 fun i => ?_
    cases i with
    | inl i =>
      exact tendsto_pi_nhds.1 (V.tendsto_frame F hN F' hN' a ha.1 a' ha'.1 p p' h h' hp hp' e he γ
        hγ hlim (fun j => y (.inl j))) i
    | inr i =>
      exact tendsto_pi_nhds.1 (V'.tendsto_frame F hN F' hN' a ha.2 a' ha'.2 p p' h h' hp hp' e he γ
        hγ hlim (fun j => y (.inr j))) i

/-- The direct sum of a finite family of curve bundles. -/
def pi {κ : Type} [Finite κ] {ι : κ → Type} {w : ∀ k, ι k → ℕ} (V : ∀ k, CurveBundle g n (w k)) :
    CurveBundle g n (fun i : Σ k, ι k => w i.1 i.2) where
  fibre C := ∀ k, (V k).fibre C
  dilate C t := LinearMap.pi fun k => (V k).dilate C t ∘ₗ LinearMap.proj k
  map e he := .piCongrRight fun k => (V k).map e he
  map_trans e e' he he' v := funext fun k => (V k).map_trans e e' he he' (v k)
  map_dilate e he t v := funext fun k => (V k).map_dilate e he t (v k)
  domain F hN := ⋂ k, (V k).domain F hN
  isOpen_domain F hN := isOpen_iInter_of_finite fun k => (V k).isOpen_domain F hN
  zero_mem_domain F hN := mem_iInter.2 fun k => (V k).zero_mem_domain F hN
  frame F hN a := (LinearEquiv.piCongrRight fun k => (V k).frame F hN a).trans
    (LinearEquiv.piCurry ℂ fun _ _ => ℂ).symm
  frame_dilate F hN a t v i := (V i.1).frame_dilate F hN a t (v i.1) i.2
  tendsto_frame F hN F' hN' a ha a' ha' p p' h h' hp hp' e he γ hγ hlim y :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.1 ((V i.1).tendsto_frame F hN F' hN' a
      (mem_iInter.1 ha i.1) a' (mem_iInter.1 ha' i.1) p p' h h' hp hp' e he γ hγ hlim
      fun j => y ⟨i.1, j⟩) i.2

/-- The dual bundle: linear forms on the fibres, with the transposed action of the scalars. -/
def dual [Finite ι] : CurveBundle g n w where
  fibre C := Module.Dual ℂ (V.fibre C)
  dilate C t := (V.dilate C t).dualMap
  map e he := (V.map e he).symm.dualMap
  map_trans e e' he he' φ := LinearMap.ext fun v => congrArg φ <| by
    change (V.map _ (he.trans he')).symm v = (V.map e he).symm ((V.map e' he').symm v)
    rw [LinearEquiv.symm_apply_eq, V.map_trans e e' he he', LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  map_dilate e he t φ := LinearMap.ext fun v => congrArg φ <| by
    change V.dilate _ t ((V.map e he).symm v) = (V.map e he).symm (V.dilate _ t v)
    rw [LinearEquiv.eq_symm_apply, V.map_dilate, LinearEquiv.apply_symm_apply]
  domain F hN := V.domain F hN
  isOpen_domain F hN := V.isOpen_domain F hN
  zero_mem_domain F hN := V.zero_mem_domain F hN
  frame F hN a := (V.frame F hN a).symm.dualMap.trans (Module.piEquiv ι ℂ ℂ).symm
  frame_dilate F hN a t φ i := by
    classical
    change φ (V.dilate _ t ((V.frame F hN a).symm (Pi.basisFun ℂ ι i))) =
      t ^ w i * φ ((V.frame F hN a).symm (Pi.basisFun ℂ ι i))
    rw [← smul_eq_mul, ← map_smul, ← map_smul]
    refine congrArg φ ((V.frame F hN a).injective (funext fun j => ?_))
    rw [V.frame_dilate, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    obtain rfl | h := eq_or_ne j i <;> simp [*]
  tendsto_frame F hN F' hN' a ha a' ha' p p' h h' hp hp' e he γ hγ hlim y :=
    tendsto_pi_nhds.2 fun i => ((Module.piEquiv ι ℂ ℂ y).continuous_of_finiteDimensional.tendsto
      _).comp (tendsto_symm_apply
        (A := fun k => (V.frame F hN (p k)).symm.trans ((V.map (e k) (he k)).trans
          (V.frame F' hN' (p' k))))
        (B := (V.frame F hN a).symm.trans ((V.map γ hγ).trans (V.frame F' hN' a')))
        (V.tendsto_frame F hN F' hN' a ha a' ha' p p' h h' hp hp' e he γ hγ hlim)
        (Pi.basisFun ℂ ι i))

/-- The same bundle with the scalar `t` acting as `t ^ m` did. -/
def power (m : ℕ) : CurveBundle g n (fun i => m * w i) where
  fibre := V.fibre
  addCommGroup := V.addCommGroup
  module := V.module
  dilate C t := V.dilate C (t ^ m)
  map := V.map
  map_trans := V.map_trans
  map_dilate e he t := V.map_dilate e he (t ^ m)
  domain := V.domain
  isOpen_domain := V.isOpen_domain
  zero_mem_domain := V.zero_mem_domain
  frame := V.frame
  frame_dilate F hN a t v i := by rw [V.frame_dilate, pow_mul]
  tendsto_frame := V.tendsto_frame

/-! ### Maps between total spaces -/

namespace Total

variable {V} {ι' : Type} {w' : ι' → ℕ} {V' : CurveBundle g n w'}

/-- The frames give continuous maps to the total space. -/
theorem continuousOn_ofFrame {C : StableNodalCurve g n} (F : CoverDiscs C)
    (hN : ∃ f P r, F.Normalises f P r) :
    ContinuousOn (ofFrame V F hN) (V.base F hN ×ˢ univ) :=
  continuous_iff.1 continuous_id C F hN

/-- Maps of the fibres which respect the isomorphisms of curves give a map of the total spaces. -/
def map (f : ∀ C, V.fibre C → V'.fibre C)
    (hf : ∀ (C C') (e) (he : IsNodalIso C C' e) (v), f C' (V.map e he v) = V'.map e he (f C v)) :
    V.Total → V'.Total :=
  Quotient.map (fun x => ⟨x.1, f x.1 x.2⟩) fun x y ⟨e, he, h⟩ => ⟨e, he, by
    rw [← h, hf x.1 y.1 e he]⟩

variable {f : ∀ C, V.fibre C → V'.fibre C}
  {hf : ∀ (C C') (e) (he : IsNodalIso C C' e) (v), f C' (V.map e he v) = V'.map e he (f C v)}

@[simp]
theorem map_mk {C : StableNodalCurve g n} (v : V.fibre C) : map f hf (mk v) = mk (f C v) :=
  rfl

@[simp]
theorem proj_map (x : V.Total) : proj (map f hf x) = proj x :=
  Quotient.inductionOn x fun _ => rfl

/-- A map of the total spaces is continuous when it is so in the frames. -/
theorem continuous_map (hd : ∀ {C} (F : CoverDiscs C) (hN), V.domain F hN ⊆ V'.domain F hN)
    (hc : ∀ {C} (F : CoverDiscs C) (hN), ContinuousOn (fun q : (Fin F.paramDim → ℂ) × (ι → ℂ) =>
      V'.frame F hN q.1 (f _ ((V.frame F hN q.1).symm q.2))) (V.base F hN ×ˢ univ)) :
    Continuous (map f hf) :=
  continuous_iff.2 fun _ F hN => ((continuousOn_ofFrame F hN).comp (continuousOn_fst.prodMk
    (hc F hN)) fun _ hq => ⟨⟨hd F hN hq.1.1, hq.1.2⟩, mem_univ _⟩).congr fun _ _ =>
      congrArg mk (LinearEquiv.symm_apply_apply _ _).symm

/-- The first component of a vector of a direct sum. -/
def fst : (V.sum V').Total → V.Total :=
  map (fun _ => Prod.fst) fun _ _ _ _ _ => rfl

/-- The second component of a vector of a direct sum. -/
def snd : (V.sum V').Total → V'.Total :=
  map (fun _ => Prod.snd) fun _ _ _ _ _ => rfl

theorem continuous_fst : Continuous (fst : (V.sum V').Total → V.Total) :=
  continuous_map (fun _ _ => inter_subset_left) fun F hN =>
    (by fun_prop : Continuous fun q : (Fin F.paramDim → ℂ) × (ι ⊕ ι' → ℂ) =>
      fun i => q.2 (.inl i)).continuousOn.congr fun q _ => (V.frame F hN q.1).apply_symm_apply _

theorem continuous_snd : Continuous (snd : (V.sum V').Total → V'.Total) :=
  continuous_map (fun _ _ => inter_subset_right) fun F hN =>
    (by fun_prop : Continuous fun q : (Fin F.paramDim → ℂ) × (ι ⊕ ι' → ℂ) =>
      fun i => q.2 (.inr i)).continuousOn.congr fun q _ => (V'.frame F hN q.1).apply_symm_apply _

/-- A component of a vector of a direct sum of a finite family. -/
def eval {κ : Type} [Finite κ] {ι : κ → Type} {w : ∀ k, ι k → ℕ}
    {V : ∀ k, CurveBundle g n (w k)} (k : κ) : (CurveBundle.pi V).Total → (V k).Total :=
  map (fun _ v => v k) fun _ _ _ _ _ => rfl

theorem continuous_eval {κ : Type} [Finite κ] {ι : κ → Type} {w : ∀ k, ι k → ℕ}
    {V : ∀ k, CurveBundle g n (w k)} (k : κ) :
    Continuous (eval k : (CurveBundle.pi V).Total → (V k).Total) :=
  continuous_map (fun _ _ => iInter_subset _ k) fun F hN =>
    (by fun_prop : Continuous fun q : (Fin F.paramDim → ℂ) × ((Σ k, ι k) → ℂ) =>
      fun i => q.2 ⟨k, i⟩).continuousOn.congr fun q _ => ((V k).frame F hN q.1).apply_symm_apply _

end Total

end CurveBundle

end GromovWitten
