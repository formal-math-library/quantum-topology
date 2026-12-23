/-
The mean of two nearly symmetric paths of almost complex structures.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.DefectTQFT.Manifold.CurveLift
import Canon.Lemmas.FloerAnalysis.EN.Density
import Canon.Lemmas.HeegaardFloer.TorusShear

/-!
# Nearly symmetric structures are not convex

Let `J` and `K` be paths of nearly symmetric almost complex structures on a symmetric product.
Their mean `(J_s + K_s) / 2` is smooth, it is the complex structure on the open set `V`, and it
tames the form induced by the Kähler form, since these conditions are convex.  Its square need
not be `-1`: for the complex structure of the torus and its conjugate by a shear the square of
the mean at the crossing is `-5/4`.

## Main results

* `HeegaardFloer.contMDiffOn_meanPath`, `HeegaardFloer.meanPath_apply_of_mem` and
  `HeegaardFloer.sum_inner_meanPath_pos`: the convex conditions.
* `HeegaardFloer.TorusShear.not_isNearlySymmetricPathFor_meanPath`: a mean that is no path of
  almost complex structures.
-/

open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {J K : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The mean `(J_s + K_s) / 2` of two families of endomorphisms of the tangent spaces. -/
def meanPath (J K : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x :=
  fun s x => (1 / 2 : ℝ) • (J s x + K s x)

/-- The mean of two nearly symmetric paths is smooth. -/
theorem contMDiffOn_meanPath (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g K) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨a.2.1, meanPath J K a.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  have key : ∀ u w : Fin d → ℂ,
      (1 / 2 : ℝ) • (u + w) = (1 / 2 : ℝ) • ((-1 : ℝ) • w + u) + w := fun u w => by module
  exact fun a ha => (Manifold.contMDiffWithinAt_vector_smul_add ha contMDiffWithinAt_const
    (Manifold.contMDiffWithinAt_vector_smul_add ha contMDiffWithinAt_const (hK.1.2 a ha)
      (hJ.1.2 a ha)) (hK.1.2 a ha)).congr (fun b _ => Bundle.TotalSpace.ext rfl
        (heq_of_eq (key _ _))) (Bundle.TotalSpace.ext rfl (heq_of_eq (key _ _)))

/-- The mean of two nearly symmetric paths is the complex structure on the open set `V`. -/
theorem meanPath_apply_of_mem (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g K) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) {x : SymmetricProductSpace S d} (hx : x ∈ V) (v : Fin d → ℂ) :
    meanPath J K s x v = Complex.I • v := by
  have h : ∀ a b : Fin d → ℂ, a = Complex.I • v → b = Complex.I • v →
      (1 / 2 : ℝ) • (a + b) = Complex.I • v := by
    rintro a b rfl rfl
    rw [← two_smul ℝ, smul_smul]
    norm_num
  exact h _ _ (hJ.2.1 s hs x hx v) (hK.2.1 s hs x hx v)

/-- The mean of two nearly symmetric paths tames the form induced by the Kähler form. -/
theorem sum_inner_meanPath_pos
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g K) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) {p : Fin d → S} (hp : SymmetricProductSpace.mk p ∉ V)
    {v w : Fin d → ℂ} (hv : v ≠ 0)
    (hw : mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
        SymmetricProductSpace.mk p w =
      meanPath J K s (SymmetricProductSpace.mk p)
        (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          SymmetricProductSpace.mk p v)) :
    0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
  have hinj : Function.Injective p := by
    by_contra h
    exact hp (hV ⟨p, h, rfl⟩)
  have hb := FloerAnalysis.bijective_mkDeriv hinj
  obtain ⟨a, ha⟩ := hb.2 (J s (SymmetricProductSpace.mk p) (FloerAnalysis.mkDeriv p v))
  obtain ⟨b, hb'⟩ := hb.2 (K s (SymmetricProductSpace.mk p) (FloerAnalysis.mkDeriv p v))
  have h1 := hJ.2.2 s hs p hp v a hv ha
  have h2 := hK.2.2 s hs p hp v b hv hb'
  obtain rfl : w = (1 / 2 : ℝ) • (a + b) := by
    refine hb.1 ?_
    rw [map_smul, map_add, ha, hb']
    exact hw
  have h3 : ∑ k, g.inner (p k) (Complex.I * v k) (((1 / 2 : ℝ) • (a + b)) k) =
      (∑ k, g.inner (p k) (Complex.I * v k) (a k) +
        ∑ k, g.inner (p k) (Complex.I * v k) (b k)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, Pi.add_apply]
    have h4 : ∀ L : ℂ →L[ℝ] ℝ, L ((1 / 2 : ℝ) • (a k + b k)) = (L (a k) + L (b k)) / 2 :=
      fun L => by rw [map_smul, map_add, smul_eq_mul]; ring
    exact h4 _
  rw [h3]
  positivity

end General

namespace TorusShear

/-- **The mean of two nearly symmetric structures need not be one.**  On the first symmetric
product of the torus, with the flat metric, the mean of the complex structure and of its
conjugate by a shear has square `-5/4` at the crossing. -/
theorem not_isNearlySymmetricPathFor_meanPath :
    ¬ IsNearlySymmetricPathFor SymmetricProductSpace.mk cornerSet AngleTorus.flatMetric
      (meanPath (complexStructurePath (SymmetricProductSpace AngleTorus 1))
        (shearedPath (fun _ => 1)
          (complexStructurePath (SymmetricProductSpace AngleTorus 1)))) := by
  intro h
  set p : Fin 1 → AngleTorus := fun _ => AngleTorus.mk 1 1 with hp
  have hw : weight p = 1 := by simp [weight, hp, AngleTorus.mk]
  -- the mean in the coordinate of the torus
  have hM : ∀ v : Fin 1 → ℂ, meanPath (complexStructurePath (SymmetricProductSpace AngleTorus 1))
      (shearedPath (fun _ => 1) (complexStructurePath (SymmetricProductSpace AngleTorus 1))) 0
        crossing (dMk p v) = dMk p ((1 / 2 : ℝ) • (Complex.I • v +
          (Complex.I • (v + (-1 : ℝ) • torusNil p v) +
            (1 : ℝ) • torusNil p (Complex.I • (v + (-1 : ℝ) • torusNil p v))))) := fun v => by
    rw [map_smul, map_add, ← shearAt_dMk, dMk_smul_I, dMk_smul_I, ← shearAt_dMk]
    rfl
  have h1 := (hM _).symm.trans ((congrArg _ (hM _)).symm.trans
    ((h.1.1 0 (Set.left_mem_Icc.2 zero_le_one) crossing (dMk p fun _ => 1)).trans
      (map_neg (dMk p) _).symm))
  have h2 := congrFun (ModuliTransport.mfderiv_injective realMk p h1) 0
  norm_num [torusNil, nilMap_apply, hw, Complex.ext_iff] at h2

end TorusShear

end HeegaardFloer
