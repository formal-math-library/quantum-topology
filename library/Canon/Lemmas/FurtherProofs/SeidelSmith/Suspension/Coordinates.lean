/-
A closed embedding of the suspension in a vector space, with two one-forms.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Kahler
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Liouville
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Bend
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Components
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Primitives

/-!
# Coordinates of the suspension

The suspension of a manifold in a Hermitian space is a closed submanifold of a vector space: its
coordinates are those of the fibre and of the planes, a function on it and the time.  There two
bilinear forms are given, the Liouville form of the fibre with a function times the differential of
the time, and the sum of the forms of the planes.

## Main definitions

* `SeidelSmith.suspensionMap ι a`: the coordinates.

## Main results

* `SeidelSmith.derivAt_suspensionMap`, `SeidelSmith.derivAt_suspensionMap_join`: their derivative.
* `SeidelSmith.taming_planesForm`, `SeidelSmith.taming_fibreForm`: the two forms on complex lines.
-/

open Set Metric HeegaardFloer EmbeddedKahler Function
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]

variable (E) in
/-- The vector space around the suspension. -/
abbrev SuspensionSpace : Type _ := (E × ((ℂ × ℂ) × (ℂ × ℂ))) × (ℝ × ℝ)

/-- The coordinates of the suspension: those of the fibre and of the planes, a function `a` and the
time. -/
def suspensionMap (ι : M → E) (a : M × PlanePair → ℝ) (p : M × PlanePair) : SuspensionSpace E :=
  ((ι p.1, (planeEmbedding p.2.1, planeEmbedding p.2.2)), (a p, bend p.2))

/-- The Liouville form of the fibre and the function `a` times the differential of the time. -/
theorem exists_fibreForm : ∃ θ : SuspensionSpace E →L[ℝ] SuspensionSpace E →L[ℝ] ℝ,
    ∀ v w, θ v w = liouvilleForm v.1.1 w.1.1 + v.2.1 * w.2.2 := by
  let p : SuspensionSpace E →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E ((ℂ × ℂ) × (ℂ × ℂ))).comp (ContinuousLinearMap.fst ℝ _ (ℝ × ℝ))
  let q : SuspensionSpace E →L[ℝ] ℝ × ℝ := ContinuousLinearMap.snd ℝ _ (ℝ × ℝ)
  refine ⟨((1 / 2 : ℝ) • imInner E).bilinearComp p p + (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp q) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp q),
    fun v w => ?_⟩
  simp [p, q, liouvilleForm, symplecticForm]
  ring

/-- The sum of the one-forms of the planes. -/
theorem exists_planesForm : ∃ θ : SuspensionSpace E →L[ℝ] SuspensionSpace E →L[ℝ] ℝ,
    ∀ v w, θ v w = planeForm v.1.2.1 w.1.2.1 + planeForm v.1.2.2 w.1.2.2 := by
  obtain ⟨P, hP⟩ : ∃ P : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ, planeForm = P := ⟨_, planeForm_eq⟩
  let q : SuspensionSpace E →L[ℝ] (ℂ × ℂ) × (ℂ × ℂ) :=
    (ContinuousLinearMap.snd ℝ E ((ℂ × ℂ) × (ℂ × ℂ))).comp (ContinuousLinearMap.fst ℝ _ (ℝ × ℝ))
  let q₁ := (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ)).comp q
  let q₂ := (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ)).comp q
  exact ⟨P.bilinearComp q₁ q₁ + P.bilinearComp q₂ q₂, fun v w => by rw [hP]; rfl⟩

section Joined

variable {n : ℕ} {B V : Type*} [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {p : M × B} (v : Fin d → ℂ) (w : Fin n → ℂ)

/-- The derivative of a function of the first component. -/
theorem derivAt_comp_fst {f : M → V} (hf : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) f p.1) :
    derivAt (fun p : M × B => f p.1) p (joinEquiv d n (v, w)) = derivAt f p.1 v :=
  (congrArg (fun L : (Fin (d + n) → ℂ) →L[ℝ] V => L (joinEquiv d n (v, w)))
    (hf.hasMFDerivAt.comp p (hasMFDerivAt_joinFst (n := n) p)).mfderiv).trans
      (congrArg (fun u : (Fin d → ℂ) × (Fin n → ℂ) => derivAt f p.1 u.1)
        ((joinEquiv d n).symm_apply_apply (v, w)))

/-- The derivative of a function of the second component. -/
theorem derivAt_comp_snd {f : B → V} (hf : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, V) f p.2) :
    derivAt (fun p : M × B => f p.2) p (joinEquiv d n (v, w)) = derivAt f p.2 w :=
  (congrArg (fun L : (Fin (d + n) → ℂ) →L[ℝ] V => L (joinEquiv d n (v, w)))
    (hf.hasMFDerivAt.comp p (hasMFDerivAt_joinSnd (d := d) p)).mfderiv).trans
      (congrArg (fun u : (Fin d → ℂ) × (Fin n → ℂ) => derivAt f p.2 u.2)
        ((joinEquiv d n).symm_apply_apply (v, w)))

end Joined

variable {ι : M → E} {a : M × PlanePair → ℝ}

/-- The components of the coordinates are smooth. -/
theorem contMDiff_components (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι) :
    ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, E) ∞ (fun p : M × PlanePair => ι p.1) ∧
      ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
        (fun p : M × PlanePair => planeEmbedding p.2.1) ∧
      ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
        (fun p : M × PlanePair => planeEmbedding p.2.2) ∧
      ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℝ) ∞ (fun p : M × PlanePair => bend p.2) := by
  have h1 := contMDiff_ofJoined (M := M) (B := PlanePair) (d := d) (n := 1 + 1)
  have h2 := (contMDiff_ofJoined (M := puncturedPlane) (B := puncturedPlane) (d := 1)
    (n := 1)).comp (contMDiff_snd.comp h1)
  exact ⟨hι.comp (contMDiff_fst.comp h1), contMDiff_planeEmbedding.comp (contMDiff_fst.comp h2),
    contMDiff_planeEmbedding.comp (contMDiff_snd.comp h2),
    contMDiff_bend.comp (contMDiff_snd.comp h1)⟩

/-- The coordinates are smooth. -/
theorem contMDiff_suspensionMap (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι)
    (ha : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℝ) ∞ a) :
    ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, SuspensionSpace E) ∞ (suspensionMap ι a) := by
  obtain ⟨h1, h2, h3, h4⟩ := contMDiff_components hι
  exact (h1.prodMk_space (h2.prodMk_space h3)).prodMk_space (ha.prodMk_space h4)

/-- The derivative of the coordinates. -/
theorem derivAt_suspensionMap (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι)
    (ha : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℝ) ∞ a) (p : M × PlanePair)
    (V : Fin (d + (1 + 1)) → ℂ) : derivAt (suspensionMap ι a) p V =
      ((derivAt (fun p : M × PlanePair => ι p.1) p V,
        (derivAt (fun p : M × PlanePair => planeEmbedding p.2.1) p V,
          derivAt (fun p : M × PlanePair => planeEmbedding p.2.2) p V)),
        (derivAt a p V, derivAt (fun p : M × PlanePair => bend p.2) p V)) := by
  obtain ⟨h1, h2, h3, h4⟩ := contMDiff_components hι
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  exact (derivAt_prodMk ((h1.prodMk_space (h2.prodMk_space h3)).mdifferentiableAt hne)
    ((ha.prodMk_space h4).mdifferentiableAt hne) V).trans (congrArg₂ Prod.mk
      ((derivAt_prodMk (h1.mdifferentiableAt hne)
        ((h2.prodMk_space h3).mdifferentiableAt hne) V).trans (congrArg (Prod.mk _)
          (derivAt_prodMk (h2.mdifferentiableAt hne) (h3.mdifferentiableAt hne) V)))
      (derivAt_prodMk (ha.mdifferentiableAt hne) (h4.mdifferentiableAt hne) V))

/-- The derivative of the coordinates on the components of a tangent vector. -/
theorem derivAt_suspensionMap_join (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι)
    (ha : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℝ) ∞ a) (p : M × PlanePair)
    (v : Fin d → ℂ) (t t' : Fin 1 → ℂ) :
    derivAt (suspensionMap ι a) p (joinEquiv d (1 + 1) (v, joinEquiv 1 1 (t, t'))) =
      ((derivAt ι p.1 v, (derivAt planeEmbedding p.2.1 t, derivAt planeEmbedding p.2.2 t')),
        (derivAt a p (joinEquiv d (1 + 1) (v, joinEquiv 1 1 (t, t'))),
          derivAt bend p.2 (joinEquiv 1 1 (t, t')))) := by
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hj := contMDiff_ofJoined (M := puncturedPlane) (B := puncturedPlane) (d := 1) (n := 1)
  have e1 := (derivAt_comp_snd (p := p) v (joinEquiv 1 1 (t, t'))
    ((contMDiff_planeEmbedding.comp (contMDiff_fst.comp hj)).mdifferentiableAt hne)).trans
      (derivAt_comp_fst (p := p.2) t t' (contMDiff_planeEmbedding.mdifferentiableAt hne))
  have e2 := (derivAt_comp_snd (p := p) v (joinEquiv 1 1 (t, t'))
    ((contMDiff_planeEmbedding.comp (contMDiff_snd.comp hj)).mdifferentiableAt hne)).trans
      (derivAt_comp_snd (p := p.2) t t' (contMDiff_planeEmbedding.mdifferentiableAt hne))
  exact (derivAt_suspensionMap hι ha p _).trans (congrArg₂ Prod.mk (congrArg₂ Prod.mk
    (derivAt_comp_fst _ _ (hι.mdifferentiableAt hne)) (congrArg₂ Prod.mk e1 e2))
      (congrArg (Prod.mk _) (derivAt_comp_snd _ _ (contMDiff_bend.mdifferentiableAt hne))))

/-- A tangent vector of the suspension in components. -/
theorem exists_eq_joinEquiv (V : Fin (d + (1 + 1)) → ℂ) :
    ∃ v t t', V = joinEquiv d (1 + 1) (v, joinEquiv 1 1 (t, t')) := by
  obtain ⟨⟨v, s⟩, rfl⟩ := (joinEquiv d (1 + 1)).surjective V
  obtain ⟨⟨t, t'⟩, rfl⟩ := (joinEquiv 1 1).surjective s
  exact ⟨v, t, t', rfl⟩

omit [InnerProductSpace ℂ E] in
/-- The coordinates are a closed embedding. -/
theorem isClosedEmbedding_suspensionMap (hι : Topology.IsClosedEmbedding ι) (ha : Continuous a) :
    Topology.IsClosedEmbedding (suspensionMap ι a) :=
  isClosedEmbedding_prodMk (hι.prodMap
    (isClosedEmbedding_planeEmbedding.prodMap isClosedEmbedding_planeEmbedding))
      (ha.prodMk (contMDiff_bend.continuous.comp continuous_snd))

/-- The derivative of the coordinates is injective. -/
theorem injective_mfderiv_suspensionMap (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x))
    (ha : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℝ) ∞ a) (p : M × PlanePair) :
    Injective (mfderiv 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, SuspensionSpace E)
      (suspensionMap ι a) p) := by
  intro V V' h
  obtain ⟨v, t, s, rfl⟩ := exists_eq_joinEquiv V
  obtain ⟨v', t', s', rfl⟩ := exists_eq_joinEquiv V'
  have h1 := congrArg Prod.fst ((derivAt_suspensionMap_join hι ha p v t s).symm.trans
    (h.trans (derivAt_suspensionMap_join hι ha p v' t' s')))
  have hp : ∀ {ζ : puncturedPlane} {t t' : Fin 1 → ℂ},
      derivAt planeEmbedding ζ t = derivAt planeEmbedding ζ t' → t = t' := fun {ζ t t'} h =>
    funext fun i => by
      rw [Subsingleton.elim i 0]
      exact (mfderiv_planeEmbedding_fst ζ t).symm.trans
        ((congrArg Prod.fst h).trans (mfderiv_planeEmbedding_fst ζ t'))
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  obtain ⟨h4, h5⟩ := Prod.mk.inj h3
  rw [hinj p.1 h2, hp h4, hp h5]

/-- An endomorphism of the suspension on the components of a tangent vector. -/
theorem shearedMap_join (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (b : (Fin (1 + 1) → ℂ) →L[ℝ] (Fin d → ℂ)) (v : Fin d → ℂ) (t t' : Fin 1 → ℂ) :
    shearedMap A b (joinEquiv d (1 + 1) (v, joinEquiv 1 1 (t, t'))) =
      joinEquiv d (1 + 1) (A v + b (joinEquiv 1 1 (t, t')),
        joinEquiv 1 1 (Complex.I • t, Complex.I • t')) := by
  refine (joinEquiv d (1 + 1)).symm.injective ((joinEquiv_symm_shearedMap A b _).trans ?_)
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply,
    ← joinEquiv_smul, Prod.smul_mk]

/-- A bilinear form on a tangent vector and its image. -/
theorem taming_bilinear {F X W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [ChartedSpace F X] [NormedAddCommGroup W] [NormedSpace ℝ W] {e : X → W}
    (θ : W →L[ℝ] W →L[ℝ] ℝ) {x : X} {A : TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x}
    {a : TangentSpace 𝓘(ℝ, F) x} {v w : W} (hv : derivAt e x a = v) (hw : derivAt e x (A a) = w) :
    taming e θ A a = θ v w - θ w v := by
  rw [taming, curl, θ.fderiv, hv, hw]

/-- The forms of the planes on a tangent vector and its image. -/
theorem taming_planesForm {θ : SuspensionSpace E →L[ℝ] SuspensionSpace E →L[ℝ] ℝ}
    (hθ : ∀ v w, θ v w = planeForm v.1.2.1 w.1.2.1 + planeForm v.1.2.2 w.1.2.2)
    (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι)
    (ha : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℝ) ∞ a) (p : M × PlanePair)
    (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (b : (Fin (1 + 1) → ℂ) →L[ℝ] (Fin d → ℂ)) (v : Fin d → ℂ)
    (t t' : Fin 1 → ℂ) :
    taming (suspensionMap ι a) θ (x := p) (shearedMap A b)
      (joinEquiv d (1 + 1) (v, joinEquiv 1 1 (t, t'))) = ‖t 0‖ ^ 2 + ‖t' 0‖ ^ 2 := by
  have hp : ∀ (ζ : puncturedPlane) (t : Fin 1 → ℂ), (derivAt planeEmbedding ζ t).1 = t 0 :=
    mfderiv_planeEmbedding_fst
  have h1 := derivAt_suspensionMap_join hι ha p v t t'
  have h2 := (congrArg (derivAt (suspensionMap ι a) p) (shearedMap_join A b v t t')).trans
    (derivAt_suspensionMap_join hι ha p _ _ _)
  refine (taming_bilinear θ h1 h2).trans ?_
  rw [hθ, hθ]
  simp only [planeForm, hp, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.coe_fst', Complex.imCLM_apply, Complex.reCLM_apply, smul_eq_mul,
    Pi.smul_apply, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sq_norm,
    Complex.normSq_apply]
  ring

/-- The form of the fibre on a vertical tangent vector and its image. -/
theorem taming_fibreForm {θ : SuspensionSpace E →L[ℝ] SuspensionSpace E →L[ℝ] ℝ}
    (hθ : ∀ v w, θ v w = liouvilleForm v.1.1 w.1.1 + v.2.1 * w.2.2)
    (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι)
    (ha : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℝ) ∞ a) (p : M × PlanePair)
    (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (b : (Fin (1 + 1) → ℂ) →L[ℝ] (Fin d → ℂ))
    (v : Fin d → ℂ) :
    taming (suspensionMap ι a) θ (x := p) (shearedMap A b)
      (joinEquiv d (1 + 1) (v, joinEquiv 1 1 (0, 0))) = inducedForm ι p.1 v (A v) := by
  have h1 := derivAt_suspensionMap_join hι ha p v 0 0
  have h2 := (congrArg (derivAt (suspensionMap ι a) p) (shearedMap_join A b v 0 0)).trans
    (derivAt_suspensionMap_join hι ha p _ _ _)
  have h0 : joinEquiv 1 1 (0, 0) = 0 := map_zero (joinEquiv 1 1)
  have h3 : derivAt bend p.2 (joinEquiv 1 1 (0, 0)) = 0 :=
    (congrArg (derivAt bend p.2) h0).trans (map_zero _)
  have h4 : A v + b (joinEquiv 1 1 (0, 0)) = A v := by rw [h0, map_zero, add_zero]
  refine (taming_bilinear θ h1 h2).trans ?_
  rw [hθ, hθ, smul_zero, h3, mul_zero, mul_zero, add_zero, add_zero, h4, liouvilleForm,
    liouvilleForm, symplecticForm, symplecticForm, im_inner_symm (derivAt ι p.1 v)]
  show _ = (⟪derivAt ι p.1 v, derivAt ι p.1 (A v)⟫_ℂ).im
  ring

end SeidelSmith
