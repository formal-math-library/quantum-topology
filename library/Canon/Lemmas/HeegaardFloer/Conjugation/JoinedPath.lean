/-
Paths built by an interpolation on connected sums, and their conjugates.
-/
import Canon.FloerAnalysis.Naturality.Stabilisation
import Canon.Lemmas.FloerAnalysis.Stab.SplitPath
import Canon.Lemmas.HeegaardFloer.Conjugation.LocalMaps
import Canon.Lemmas.HeegaardFloer.Conjugation.PathTransfer

/-!
# The path on a conjugate connected sum

Conjugating the two summands, the charts of the neck and the maps of a plumbing gives a plumbing
of the conjugate surfaces, as `z w = ε` is a real equation, and the conjugate of a path built from
an interpolation is built from the conjugate interpolation.

## Main results

* `HeegaardFloer.Conjugation.conjPartial e`: an open partial homeomorphism read on the conjugate
  surfaces.
* `HeegaardFloer.Conjugation.isPlumbing_conj`: conjugate plumbings.
* `HeegaardFloer.Conjugation.contMDiffOn_conjPath`: families of conjugate paths are smooth.
* `HeegaardFloer.Conjugation.isJoinedPath_conj`: conjugate paths built from interpolations.
-/

open Set Topology Filter
open scoped Manifold ContDiff ComplexConjugate

namespace HeegaardFloer
namespace Conjugation

open FloerAnalysis NearlySymmetricTransport ModuliTransport

section Partial

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- An open partial homeomorphism, read between the conjugate surfaces. -/
noncomputable def conjPartial (e : OpenPartialHomeomorph S T) :
    OpenPartialHomeomorph (ConjSurface S) (ConjSurface T) :=
  ((toConj S).symm.transOpenPartialHomeomorph e).transHomeomorph (toConj T)

/-- The values of a conjugated open partial homeomorphism. -/
@[simp] theorem conjPartial_apply (e : OpenPartialHomeomorph S T) (x : S) :
    conjPartial e (toConj S x) = toConj T (e x) := rfl

end Partial

variable {S T U : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [TopologicalSpace U]
  [ChartedSpace ℂ U] [RiemannSurface U]
  {z : OpenPartialHomeomorph S ℂ} {w : OpenPartialHomeomorph T ℂ} {ε : ℝ}
  {e₁ : OpenPartialHomeomorph S U} {e₂ : OpenPartialHomeomorph T U}

omit [RiemannSurface S] [RiemannSurface T] [RiemannSurface U] in
/-- The conjugates of the data of a plumbing are a plumbing. -/
theorem isPlumbing_conj (h : IsPlumbing z w ε e₁ e₂) :
    IsPlumbing (antiChart (toConj S).symm z) (antiChart (toConj T).symm w) ε
      (conjPartial e₁) (conjPartial e₂) := by
  obtain ⟨hs₁, hs₂, hd₁, hd₂, hu, hglue⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [antiChart_symm_image_closedBall, Homeomorph.symm_symm]
    show (toConj S).symm ⁻¹' e₁.source = _
    rw [hs₁, preimage_compl, ← Homeomorph.image_symm, Homeomorph.symm_symm]
  · rw [antiChart_symm_image_closedBall, Homeomorph.symm_symm]
    show (toConj T).symm ⁻¹' e₂.source = _
    rw [hs₂, preimage_compl, ← Homeomorph.image_symm, Homeomorph.symm_symm]
  · intro x hx
    exact (mdifferentiableAt_toConj_comp
      ((hd₁ _ hx).mdifferentiableAt (e₁.open_source.mem_nhds hx))).mdifferentiableWithinAt
  · intro x hx
    exact (mdifferentiableAt_toConj_comp
      ((hd₂ _ hx).mdifferentiableAt (e₂.open_source.mem_nhds hx))).mdifferentiableWithinAt
  · exact eq_univ_of_forall fun q => eq_univ_iff_forall.1 hu ((toConj U).symm q)
  · intro x hx y hy
    refine (hglue _ hx _ hy).trans ?_
    have e : ∀ a b : ℂ, conj a * conj b = (ε : ℂ) ↔ a * b = (ε : ℂ) := fun a b => by
      rw [← map_mul]
      exact ⟨fun h => by simpa using congrArg conj h, fun h => by rw [h, Complex.conj_ofReal]⟩
    simp only [antiChart_apply, antiChart_source, mem_preimage, Complex.norm_conj, e]
    exact Iff.rfl

section Smooth

variable [Nonempty S] [Nonempty T] {h : S ≃ₜ T} {d : ℕ} {P : Set ℝ}
  {G : ℝ → ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The conjugates of a smooth family of paths of almost complex structures form a smooth
family. -/
theorem contMDiffOn_conjPath (hh : IsAntiBiholomorphic h)
    (hJ : ∀ r ∈ P, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (G r))
    (hG : ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Fin d → ℂ).tangent)
      𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨a.2.1, G a.1.1 a.1.2 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
      ((P ×ˢ Icc (0 : ℝ) 1) ×ˢ univ)) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Fin d → ℂ).tangent)
      𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace T d) =>
        (⟨a.2.1, conjPath hh (G a.1.1) a.1.2 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace T d)))
      ((P ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) := by
  set Φ := symDiffeomorph hh d with hΦ
  set D : Set ((ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace T d)) :=
    (P ×ˢ Icc (0 : ℝ) 1) ×ˢ univ with hD
  set R : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace T d) →
      TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace T d) := fun a =>
    ⟨a.2.1, transport Φ (G a.1.1) (1 - a.1.2) a.2.1 a.2.2⟩ with hR
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hp : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun b : ℝ × ℝ => (b.1, 1 - b.2)) :=
    contMDiff_fst.prodMk ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_snd)
  have hRs : ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Fin d → ℂ).tangent)
      𝓘(ℝ, Fin d → ℂ).tangent ∞ R D := by
    have hT : ContMDiff 𝓘(ℝ, Fin d → ℂ).tangent 𝓘(ℝ, Fin d → ℂ).tangent ∞
        (tangentMap 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ) :=
      Φ.contMDiff.contMDiff_tangentMap le_rfl
    have hS := hp.prodMap (Φ.symm.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl)
    refine (hT.comp_contMDiffOn (hG.comp hS.contMDiffOn fun a ha => ?_)).congr fun a _ => ?_
    · exact ⟨⟨ha.1.1, hmem _ ha.1.2⟩, mem_univ _⟩
    · show (⟨a.2.1, transport Φ (G a.1.1) (1 - a.1.2) a.2.1 a.2.2⟩ : TangentBundle _ _) =
        ⟨Φ (Φ.symm a.2.1), transport Φ (G a.1.1) (1 - a.1.2) a.2.1 a.2.2⟩
      exact congrArg (fun y => (⟨y, transport Φ (G a.1.1) (1 - a.1.2) a.2.1 a.2.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace T d)))
        (Φ.apply_symm_apply a.2.1).symm
  have hpair : ∀ {f : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace T d) →
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace T d)},
      ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Fin d → ℂ).tangent)
        𝓘(ℝ, Fin d → ℂ).tangent ∞ f D →
      ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Fin d → ℂ).tangent)
        𝓘(ℝ, Fin d → ℂ).tangent ∞ (fun a => R (a.1, f a)) D := fun {f} hf =>
    hRs.comp (contMDiff_fst.contMDiffOn.prodMk hf) fun a ha => ⟨ha.1, mem_univ _⟩
  refine (hpair (hpair hRs)).congr fun a ha => ?_
  have hsq := (isAlmostComplexPath_of_intertwines (intertwines_transport Φ (G a.1.1))
    (hJ _ ha.1.1)).1 (1 - a.1.2) (hmem _ ha.1.2)
  show (⟨a.2.1, -transport Φ (G a.1.1) (1 - a.1.2) a.2.1 a.2.2⟩ : TangentBundle _ _) =
    ⟨a.2.1, transport Φ (G a.1.1) (1 - a.1.2) a.2.1 (transport Φ (G a.1.1) (1 - a.1.2) a.2.1
      (transport Φ (G a.1.1) (1 - a.1.2) a.2.1 a.2.2))⟩
  rw [hsq, ← map_neg]

end Smooth

section Joined

variable [Nonempty S] [Nonempty U] {d d' : ℕ}

omit [RiemannSurface T] [RiemannSurface U] [Nonempty U] [RiemannSurface S] [Nonempty S] in
/-- The differential of the map of tuples joined from two summands, for maps differentiable at
the entries. -/
theorem hasMFDerivAt_joinTuple {e₁ : S → U} {e₂ : T → U} (σ : Fin d' ≃ Option (Fin d))
    {p : Fin d → S} {y : T} {A : Fin d → ℂ →L[ℝ] ℂ} {B : ℂ →L[ℝ] ℂ}
    (hA : ∀ k, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₁ (p k) (A k))
    (hB : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₂ y B) :
    HasMFDerivAt ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
      (ModelWithCorners.pi fun _ : Fin d' => 𝓘(ℝ, ℂ))
      (fun a : (Fin d → S) × T => joinTuple e₁ e₂ σ a) (p, y)
      (ContinuousLinearMap.pi fun i => (σ i).elim
        (B.comp (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ℂ))
        fun k => (A k).comp ((ContinuousLinearMap.proj k).comp
          (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ℂ))) := by
  refine Stab.hasMFDerivAt_pi_iff.2 fun i => ?_
  refine HasMFDerivAt.congr_mfderiv
    (f' := (σ i).elim (B.comp (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ℂ))
      fun k => (A k).comp ((ContinuousLinearMap.proj k).comp
        (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ℂ))) ?_
    (ContinuousLinearMap.ext fun _ => rfl)
  show HasMFDerivAt _ _ (fun a : (Fin d → S) × T => (σ i).elim (e₂ a.2) fun k => e₁ (a.1 k)) _ _
  cases σ i with
  | none => exact hB.comp _ (hasMFDerivAt_snd _)
  | some k =>
    exact (hA k).comp (f := fun a : (Fin d → S) × T => a.1 k) (p, y)
      (Stab.hasMFDerivAt_pi_iff.1
        (hasMFDerivAt_fst (I := ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
          (p, y)) k)

/-- The quotient map of tuples has its complex differential as its real one. -/
theorem hasMFDerivAt_mk (q : Fin d' → U) :
    HasMFDerivAt (ModelWithCorners.pi fun _ : Fin d' => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d' → ℂ)
      (SymmetricProductSpace.mk : (Fin d' → U) → SymmetricProductSpace U d') q
      ((mkDeriv q).restrictScalars ℝ) := by
  have hc := (SymmetricProductSpace.mdifferentiable_mk (S := U) (d := d') q).hasMFDerivAt
  have h2 : HasFDerivWithinAt
      (writtenInExtChartAt (ModelWithCorners.pi fun _ : Fin d' => 𝓘(ℂ)) 𝓘(ℂ, Fin d' → ℂ) q
        (SymmetricProductSpace.mk : (Fin d' → U) → SymmetricProductSpace U d')) (mkDeriv q)
      (Set.range (ModelWithCorners.pi fun _ : Fin d' => 𝓘(ℂ)))
      (extChartAt (ModelWithCorners.pi fun _ : Fin d' => 𝓘(ℂ)) q q) := hc.2
  exact ⟨hc.1, h2.restrictScalars ℝ⟩

omit [RiemannSurface T] [RiemannSurface S] [Nonempty S] in
/-- The differential of the unordered tuples joined from two summands. -/
theorem mfderiv_mk_joinTuple {e₁ : S → U} {e₂ : T → U} (σ : Fin d' ≃ Option (Fin d))
    {p : Fin d → S} {y : T} {A : Fin d → ℂ →L[ℝ] ℂ} {B : ℂ →L[ℝ] ℂ}
    (hA : ∀ k, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₁ (p k) (A k))
    (hB : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₂ y B) (v : Fin d → ℂ) (u : ℂ) :
    mfderiv ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
        𝓘(ℝ, Fin d' → ℂ) (fun a => SymmetricProductSpace.mk (joinTuple e₁ e₂ σ a)) (p, y) (v, u) =
      mkDeriv (joinTuple e₁ e₂ σ (p, y)) (fun i => (σ i).elim (B u) fun k => A k (v k)) := by
  have hj := hasMFDerivAt_joinTuple σ hA hB
  refine (congrArg (fun L : (Fin d → ℂ) × ℂ →L[ℝ] (Fin d' → ℂ) => L (v, u))
    ((hasMFDerivAt_mk (joinTuple e₁ e₂ σ (p, y))).comp (p, y) hj).mfderiv).trans ?_
  refine congrArg (mkDeriv (joinTuple e₁ e₂ σ (p, y))) (funext fun i => ?_)
  show ((σ i).elim (B.comp _) fun k => (A k).comp _) (v, u) = _
  cases σ i <;> rfl

variable {interp : ℝ → ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J : ℝ → ∀ x : SymmetricProductSpace U d',
    TangentSpace 𝓘(ℝ, Fin d' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d' → ℂ) x}

/-- **The conjugate of a path built from an interpolation is built from the conjugate
interpolation.** -/
theorem isJoinedPath_conj (hp : IsPlumbing z w ε e₁ e₂) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (h : IsJoinedPath z w ε interp e₁ e₂ J) :
    IsJoinedPath (antiChart (toConj S).symm z) (antiChart (toConj T).symm w) ε
      (fun r => conjPath isAntiBiholomorphic_toConj (interp r)) (conjPartial e₁) (conjPartial e₂)
      (conjPath isAntiBiholomorphic_toConj J) := by
  obtain ⟨hJ, hJp⟩ := h
  refine ⟨isAlmostComplexPath_conjPath _ hJ, fun s hs => ?_⟩
  obtain ⟨hprod, houter⟩ := hJp (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hball : Metric.closedBall (0 : ℂ) ε ⊆ Metric.closedBall 0 (Real.sqrt ε) :=
    Metric.closedBall_subset_closedBall ((Real.le_sqrt hε hε).2 (by nlinarith))
  have hjoin : ∀ (σ : Fin d' ≃ Option (Fin d)) (p : Fin d → S) (y : T),
      (joinTuple (conjPartial e₁) (conjPartial e₂) σ (toConj S ∘ p, toConj T y) :
        Fin d' → ConjSurface U) = toConj U ∘ joinTuple e₁ e₂ σ (p, y) := fun σ p y => by
    funext i
    show (σ i).elim _ _ = toConj U ((σ i).elim _ _)
    cases σ i <;> rfl
  have key : ∀ (r : ℝ) (P : ℝ → ∀ x : SymmetricProductSpace U d',
      TangentSpace 𝓘(ℝ, Fin d' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d' → ℂ) x)
      (x : SymmetricProductSpace U d') (y : SymmetricProductSpace (ConjSurface U) d')
      (_ : y = symHomeomorph (toConj U) d' x) (v : Fin d' → ℂ),
      conjPath isAntiBiholomorphic_toConj P r y (symDeriv (toConj U) x v) =
        -symDeriv (toConj U) x (P (1 - r) x v) := by
    rintro r P x y rfl v
    exact conjPath_symDeriv _ P r x v
  constructor
  · intro p' y' σ hp' hy' v v₂ u hv
    obtain ⟨p, rfl⟩ : ∃ p : Fin d → S, toConj S ∘ p = p' := ⟨(toConj S).symm ∘ p', rfl⟩
    obtain ⟨y, rfl⟩ := (toConj T).surjective y'
    simp only [antiChart_symm_image_closedBall, Homeomorph.symm_symm,
      (toConj S).injective.mem_set_image, (toConj T).injective.mem_set_image,
      Function.comp_apply] at hp' hy'
    have hr : neckRadius (antiChart (toConj T).symm w) (toConj T y) = neckRadius w y := by
      classical
      unfold neckRadius
      refine ite_congr (propext ?_) (fun _ => Complex.norm_conj _) fun _ => rfl
      rw [antiChart_symm_image_closedBall, Homeomorph.symm_symm]
      exact (toConj T).injective.mem_set_image
    have hmk : ∀ a : Fin d → ℂ, mkDeriv (toConj S ∘ p) (fun k => conj (a k)) =
        symDeriv (toConj S) (SymmetricProductSpace.mk p) (mkDeriv p a) := fun a => by
      rw [← mfderiv_mk_comp isAntiBiholomorphic_toConj p (Equiv.refl _) a]
      refine congrArg (mkDeriv _) (funext fun k => ?_)
      exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L (a k)) (hasMFDerivAt_toConj (p k)).mfderiv).symm
    -- the hypothesis, read on the surface itself
    have hv' : mkDeriv p (fun k => -conj (v₂ k)) =
        interp (neckRadius w y) (1 - s) (SymmetricProductSpace.mk p)
          (mkDeriv p fun k => conj (v k)) := by
      rw [hr, ComplexStructurePath.mfderiv_mk_real, ComplexStructurePath.mfderiv_mk_real] at hv
      apply injective_symDeriv isAntiBiholomorphic_toConj (SymmetricProductSpace.mk p)
      have hkey : ∀ (x : SymmetricProductSpace (ConjSurface S) d)
          (_ : x = symHomeomorph (toConj S) d (SymmetricProductSpace.mk p)) (b : Fin d → ℂ),
          conjPath isAntiBiholomorphic_toConj (interp (neckRadius w y)) s x b =
            conjPath isAntiBiholomorphic_toConj (interp (neckRadius w y)) s
              (symHomeomorph (toConj S) d (SymmetricProductSpace.mk p)) b := by
        rintro x rfl b
        rfl
      have h1 := hmk fun k => conj (v₂ k)
      have h2 := hmk fun k => conj (v k)
      simp only [Complex.conj_conj] at h1 h2
      have h3 : symDeriv (toConj S) (SymmetricProductSpace.mk p) (mkDeriv p fun k => conj (v₂ k)) =
          -symDeriv (toConj S) (SymmetricProductSpace.mk p)
            (interp (neckRadius w y) (1 - s) (SymmetricProductSpace.mk p)
              (mkDeriv p fun k => conj (v k))) :=
        h1.symm.trans (hv.trans ((hkey _ (symHomeomorph_mk (toConj S) p).symm _).trans
          ((congrArg _ h2).trans (conjPath_symDeriv _ _ s _ _))))
      rw [show (fun k => -conj (v₂ k)) = -(fun k => conj (v₂ k)) from rfl, map_neg, map_neg, h3,
        neg_neg]
    -- the differentials of the two joining maps
    have hA : ∀ k, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₁ (p k)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₁ (p k)) := fun k => by
      have hk : p k ∈ e₁.source := by
        rw [hp.1]
        exact fun h' => hp' k (image_mono hball h')
      exact (hasMFDerivAt_real ((hp.2.2.1 _ hk).mdifferentiableAt
        (e₁.open_source.mem_nhds hk))).mdifferentiableAt.hasMFDerivAt
    have hB : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₂ y (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₂ y) := by
      have hk : y ∈ e₂.source := by
        rw [hp.2.1]
        exact fun h' => hy' (image_mono hball h')
      exact (hasMFDerivAt_real ((hp.2.2.2.1 _ hk).mdifferentiableAt
        (e₂.open_source.mem_nhds hk))).mdifferentiableAt.hasMFDerivAt
    have hF : ∀ (a : Fin d → ℂ) (b : ℂ),
        mfderiv ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
            𝓘(ℝ, Fin d' → ℂ) (fun c => SymmetricProductSpace.mk
              (joinTuple (conjPartial e₁) (conjPartial e₂) σ c))
            (toConj S ∘ p, toConj T y) (a, b) =
          symDeriv (toConj U) (SymmetricProductSpace.mk (joinTuple e₁ e₂ σ (p, y)))
            (mfderiv ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
              𝓘(ℝ, Fin d' → ℂ) (fun c => SymmetricProductSpace.mk (joinTuple e₁ e₂ σ c)) (p, y)
              (fun k => conj (a k), conj b)) := fun a b => by
      refine (mfderiv_mk_joinTuple (e₁ := conjPartial e₁) (e₂ := conjPartial e₂) σ
        (fun k => hasMFDerivAt_toConj_comp (hA k)) (hasMFDerivAt_toConj_comp hB) a b).trans ?_
      refine Eq.trans ?_
        (congrArg _ (mfderiv_mk_joinTuple σ hA hB (fun k => conj (a k)) (conj b))).symm
      refine Eq.trans (congrArg (fun q => mkDeriv q _) (hjoin σ p y)) ?_
      refine Eq.trans ?_ (mfderiv_mk_comp isAntiBiholomorphic_toConj _ (Equiv.refl _) _)
      refine congrArg (mkDeriv _) (funext fun i => ?_)
      refine Eq.trans ?_ (congrArg (fun L : ℂ →L[ℝ] ℂ => L _)
        (hasMFDerivAt_toConj (joinTuple e₁ e₂ σ (p, y) i)).mfderiv).symm
      show (σ i).elim _ _ = conj ((σ i).elim _ _)
      cases σ i <;> rfl
    have hK := hprod p y σ hp' hy' (fun k => conj (v k)) (fun k => -conj (v₂ k)) (conj u)
      ((ComplexStructurePath.mfderiv_mk_real p _).trans (hv'.trans
        (congrArg _ (ComplexStructurePath.mfderiv_mk_real p _).symm)))
    refine (hF v₂ (Complex.I * u)).trans ?_
    refine Eq.trans ?_ ((congrArg _ (hF v u)).trans (key s J
      (SymmetricProductSpace.mk (joinTuple e₁ e₂ σ (p, y))) _
      ((congrArg SymmetricProductSpace.mk (hjoin σ p y)).trans
        (symHomeomorph_mk (toConj U) _).symm) _)).symm
    rw [← hK]
    refine Eq.trans ?_ (map_neg (symDeriv (toConj U) _) _)
    refine congrArg (symDeriv (toConj U) _) ?_
    refine Eq.trans ?_ (map_neg (mfderiv ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)).prod
      𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d' → ℂ)
      (fun c => SymmetricProductSpace.mk (joinTuple e₁ e₂ σ c)) (p, y)) _)
    refine congrArg (mfderiv _ _ _ (p, y)) (Prod.ext (funext fun k => ?_) ?_)
    · exact (neg_neg _).symm
    · show conj (Complex.I * u) = -(Complex.I * conj u)
      simp
  · intro x' hx' v'
    obtain ⟨x, rfl⟩ := (symHomeomorph (toConj U) d').surjective x'
    obtain ⟨v, rfl⟩ := surjective_symDeriv isAntiBiholomorphic_toConj x v'
    have hx : ¬ ∃ (p : Fin d → S) (y : T) (σ : Fin d' ≃ Option (Fin d)),
        (∀ k, p k ∉ z.symm '' Metric.closedBall 0 (Real.sqrt ε)) ∧
        y ∉ w.symm '' Metric.closedBall 0 (Real.sqrt ε) ∧
        SymmetricProductSpace.mk (joinTuple e₁ e₂ σ (p, y)) = x := by
      rintro ⟨p, y, σ, hp₀, hy₀, rfl⟩
      refine hx' ⟨toConj S ∘ p, toConj T y, σ, fun k => ?_, ?_, ?_⟩
      · rw [antiChart_symm_image_closedBall, Homeomorph.symm_symm]
        exact fun h' => hp₀ k ((toConj S).injective.mem_set_image.1 h')
      · rw [antiChart_symm_image_closedBall, Homeomorph.symm_symm]
        exact fun h' => hy₀ ((toConj T).injective.mem_set_image.1 h')
      · rw [hjoin]
        exact (symHomeomorph_mk _ _).symm
    refine (conjPath_symDeriv _ J s x v).trans ?_
    rw [houter x hx v]
    exact (congrArg Neg.neg (symDeriv_smul_I isAntiBiholomorphic_toConj x v)).trans (neg_neg _)

end Joined

end Conjugation
end HeegaardFloer
