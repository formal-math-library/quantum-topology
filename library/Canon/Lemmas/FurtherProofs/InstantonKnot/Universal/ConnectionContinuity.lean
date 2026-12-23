/-
Forms on connections are continuous.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SmoothCompactness

/-!
# Forms on connections are continuous

A form which is smooth along smooth families of connections is continuous for connections which
converge with all derivatives on compact sets.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.tendsto_of_isSmoothLimit`: continuity.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] {n : ℕ}
  {T : MetricFrame I M n} {F : QuaternionBundle T}

/-- **Forms on connections are continuous** along every filter. -/
theorem tendsto_of_isSmoothLimit {𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} {k : ℕ}
    {Ω : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) k}
    {Ω' : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) (k + 1)} (h : F.forms.IsExtDeriv 𝒟 Ω Ω')
    {ι : Type*} {l : Filter ι} {A : ι → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    {B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {a : ι → Fin k → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    {b : Fin k → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : ∀ i, F.IsConnection (A i))
    (hB : F.IsConnection B) (ha : ∀ i j, F.IsConnection (a i j)) (hb : ∀ j, F.IsConnection (b j))
    (hAB : F.forms.IsSmoothLimit l A B)
    (hab : ∀ j, F.forms.IsSmoothLimit l (fun i => a i j) (b j)) (h𝒟 : F.IsNeighbourhood 𝒟 B) :
    Tendsto (fun i => Ω (A i) (a i)) l (𝓝 (Ω B b)) := by
  let L : (M → ImaginaryForm n) →ₗ[ℝ] M → PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
    toForm.toLinearMap.compLeft M
  let p (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M) : ImaginaryForm n := imaginaryPart (A x)
  have hL {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A) : L (p A) = A :=
    funext fun x => toForm_imaginaryPart (hA.2 x)
  have h1 : F.imaginaryForms.IsExtDeriv {w | L w ∈ 𝒟} (Ω.comap L) (Ω'.comap L) := by
    refine h.comap fun {P _ _ _ U w} hU hw hw𝒟 => ⟨isParallel_toForm.isSmoothFamily hw, hw𝒟,
      fun p hp => LinearMap.ext fun v => funext fun x => ?_⟩
    have h2 : DifferentiableAt ℝ (fun q => w q x) p :=
      ((hw.contDiffOn x).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    exact congrArg (· v)
      (toForm.toContinuousLinearMap.hasFDerivAt.comp p h2.hasFDerivAt).fderiv
  have h2 {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A) (hB : F.IsConnection B)
      (m : ℕ) (x : M) :
      F.imaginaryForms.orderSize m (p A - p B) x ≤ F.forms.orderSize m (A - B) x := by
    have h3 : p A - p B = p (A - B) := funext fun x => (map_sub imaginaryPart _ _).symm
    rw [h3]
    exact isParallel_imaginaryPart.orderSize_le norm_imaginaryPart_le m (hA.sub hB).1 x
  have h3 := h1.tendsto_of_isSmoothLimit (l := l) (A := fun i => p (A i)) (B := p B)
    (a := fun i j => p (a i j)) (b := fun j => p (b j)) (fun i => (hA i).isSmooth_imaginaryPart)
    hB.isSmooth_imaginaryPart (fun i j => (ha i j).isSmooth_imaginaryPart)
    (fun j => (hb j).isSmooth_imaginaryPart)
    (fun K hK m ε hε => (hAB K hK m ε hε).mono fun i hi x hx => (h2 (hA i) hB m x).trans (hi x hx))
    (fun j K hK m ε hε => (hab j K hK m ε hε).mono fun i hi x hx =>
      (h2 (ha i j) (hb j) m x).trans (hi x hx)) ?_
  · have h4 {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {a : Fin k → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
        (hA : F.IsConnection A) (ha : ∀ j, F.IsConnection (a j)) :
        (Ω.comap L) (p A) (fun j => p (a j)) = Ω A a := by
      show Ω (L (p A)) (fun j => L (p (a j))) = _
      rw [hL hA]
      exact congrArg (Ω A) (funext fun j => hL (ha j))
    simpa only [h4 (hA _) (ha _), h4 hB hb] using h3
  · obtain ⟨K, hK, m, δ, hδ, h𝒟⟩ := h𝒟
    refine ⟨K, hK, m, δ, hδ, fun C hC h4 => h𝒟 _ (isConnection_toForm hC) fun x hx => ?_⟩
    have h5 : L C - B = fun x => toForm ((C - p B) x) :=
      (congrArg (L C - ·) (hL hB).symm).trans (map_sub L C (p B)).symm
    rw [h5]
    exact (isParallel_toForm.orderSize_le (fun v => (toForm.norm_map v).le) m
      (hC.sub hB.isSmooth_imaginaryPart) x).trans (h4 x hx)

end FurtherProofs.InstantonKnot.QuaternionBundle
