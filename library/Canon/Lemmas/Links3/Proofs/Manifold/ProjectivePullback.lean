import Canon.Lemmas.Links3.Proofs.Manifold.GlobalDeRham
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Tower.PullbackClass
import Canon.Published3.Manifold.DeRhamPullback

/-!
# Forms of the base on a projective bundle: two versions that agree

The proof of the Hodge–Riemann relations pulls families of forms in charts back from a complex
manifold to a projective bundle on it. On the manifolds glued from the charts this is the official
pull-back along the projection of the bundle.

## Main definitions and results

* `Published3.Links.ProjectivePullback.projection`: the projection of the glued manifolds.
* `Published3.Links.ProjectivePullback.deRhamMap_pullbackClass`: the official isomorphisms of the
  families with the de Rham complexes carry the pull-back of the proofs to the official one.
-/

open HodgeRiemann HodgeRiemann.ChartAtlas HodgeRiemann.ChartAtlas.ProjectiveFrame
open Set Topology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published3.Links.ProjectivePullback

open GluedAtlas CoordinateForms KahlerHodgeStar

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {m : Type} [Fintype m] {r : ℕ}
  (F : ProjectiveFrame X m r)

/-- The base point of a point of the bundle. -/
def basePoint (x : Space F.step) : Space X :=
  param X (index x).1 (baseProj d r (chart F.step (index x) x))

/-- In the charts the projection forgets the coordinates of the fibre. -/
theorem basePoint_param (p : ι × Fin (r + 1)) (w : Fin (d + r) → ℂ) :
    basePoint F (param F.step p w) = param X p.1 (baseProj d r w) := by
  have h : w ∈ F.step.dom p (index (param F.step p w)) := mem_dom_index
  rw [basePoint, chart_param_of_mem h]
  exact (congrArg (param X _) (F.baseProj_stepTrans p _ w)).trans (param_trans h.1)

/-- The projection is smooth. -/
theorem contMDiff_basePoint :
    ContMDiff 𝓘(ℝ, Fin (d + r) → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (basePoint F) := by
  intro x
  obtain ⟨p, w, rfl⟩ := exists_param x
  have h1 := contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, Fin (d + r) → ℂ)) (n := ∞)
    (IsManifold.subset_maximalAtlas (chart_mem_atlas (X := F.step) (σ := p)))
  have h2 : ContMDiff 𝓘(ℝ, Fin (d + r) → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (baseProj d r) :=
    ((baseProj d r).contDiff.restrict_scalars ℝ).contMDiff
  refine ContMDiffOn.contMDiffAt (ContMDiffOn.congr
    ((contMDiff_param (σ := p.1)).comp_contMDiffOn (h2.comp_contMDiffOn h1)) ?_)
    ((chart F.step p).open_source.mem_nhds ⟨w, trivial, rfl⟩)
  rintro _ ⟨w, -, rfl⟩
  rw [basePoint_param]
  exact congrArg (fun w => param X p.1 (baseProj d r w)) chart_param.symm

/-- The projection of a projective bundle to its base. -/
def projection : C^∞⟮𝓘(ℝ, Fin (d + r) → ℂ), Space F.step; 𝓘(ℝ, Fin d → ℂ), Space X⟯ :=
  ⟨basePoint F, contMDiff_basePoint F⟩

variable {F}

/-- The forms of the pull-back of a family are the pull-backs of its forms. -/
theorem form_pullbackBase {f : ι → (Fin d → ℂ) → Form d} (hf : X.IsGlobal f) (q : ℕ) :
    form (X := F.step) (pullbackBase d r f) q =
      Manifold.pullback 𝓘(ℝ, Fin (d + r) → ℂ) 𝓘(ℝ, Fin d → ℂ) (projection F) (form f q) := by
  have hπ : ∀ p : ι × Fin (r + 1), projection F ∘ param F.step p = param X p.1 ∘ baseProj d r :=
    fun p => funext fun w => basePoint_param F p w
  have hb : MDifferentiable 𝓘(ℝ, Fin (d + r) → ℂ) 𝓘(ℝ, Fin d → ℂ) (baseProj d r) :=
    (((baseProj d r).contDiff (n := ∞)).restrict_scalars ℝ).contMDiff.mdifferentiable (by simp)
  funext x
  rw [apply_eq_pullback (Manifold.pullback _ _ (projection F) (form f q)) x,
    ← Manifold.pullback_comp ((projection F).contMDiff.mdifferentiable (by simp))
      (contMDiff_param.mdifferentiable (by simp)), hπ,
    Manifold.pullback_comp (contMDiff_param.mdifferentiable (by simp)) hb]
  have hd : ∀ w : Fin (d + r) → ℂ, mfderiv 𝓘(ℝ, Fin (d + r) → ℂ) 𝓘(ℝ, Fin d → ℂ) (baseProj d r) w =
      (baseProj d r).restrictScalars ℝ := fun w => by
    rw [mfderiv_eq_fderiv]
    exact ((baseProj d r).restrictScalars ℝ).fderiv
  have hv : ∀ (σ : ι) (w : Fin (d + r) → ℂ) (v : Fin q → TangentSpace 𝓘(ℝ, Fin (d + r) → ℂ) w),
      Manifold.pullback 𝓘(ℝ, Fin (d + r) → ℂ) 𝓘(ℝ, Fin d → ℂ) (baseProj d r)
        (Manifold.pullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X σ) (form f q)) w v =
      alternating q (f σ (baseProj d r w)) (baseProjReal d r ∘ v) := fun σ w v => by
    rw [Manifold.pullback_apply, pullback_form hf, hd]
    rfl
  exact ContinuousAlternatingMap.ext fun v =>
    (alternating_pullback (baseProjReal d r) _ v).trans (hv _ _ v).symm

/-- The parts of the official pull-back of a form. -/
theorem pullback_apply (η : DeRhamForms 𝓘(ℝ, Fin d → ℂ) (Space X)) (q : ℕ) :
    DeRhamForms.pullback (projection F) η q =
      DeRhamForms.pullbackForm (projection F) q (η q) := by
  induction η using DirectSum.induction_on with
  | zero => simp
  | add η θ hη hθ => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hη, hθ]
  | of p η =>
    refine (congrArg (fun θ : DeRhamForms 𝓘(ℝ, Fin (d + r) → ℂ) (Space F.step) => θ q)
      (DeRhamForms.pullback_of η)).trans ?_
    by_cases h : p = q
    · subst h
      exact (DeRhamForms.of_apply _).trans (congrArg _ (DeRhamForms.of_apply η).symm)
    · exact (formAlgebra_of_ne (Ne.symm h) _).trans
        ((congrArg _ (formAlgebra_of_ne (Ne.symm h) η)).trans (map_zero _)).symm

variable (F)

/-- **Pull-backs to a projective bundle agree.** A combination of products of closed forms of degree
two on the base and its pull-back in the proofs correspond to forms on the glued manifolds, and the
second of these is the official pull-back of the first along the projection. -/
theorem deRhamMap_pullbackClass (a : X.classForms) :
    deRhamMap F.step ⟨F.pullbackClass a, classForms_le_globalForms (F.pullbackClass a).2⟩ =
      (deRhamPullback (projection F)).hom.toAlgHom
        (deRhamMap X ⟨a, classForms_le_globalForms a.2⟩) := by
  refine DFinsupp.ext fun q => (deRhamMap_apply _ q).trans
    (Eq.trans ?_ (pullback_apply (F := F) _ q).symm)
  rw [deRhamMap_apply]
  exact Subtype.ext (form_pullbackBase (classForms_le_globalForms a.2) q)

end Published3.Links.ProjectivePullback
