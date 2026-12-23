/-
Diffeomorphisms of the resolved conifold that move the fibres.
-/
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldManifold

/-!
# Motions of the fibres of the resolved conifold

The resolved conifold is the product of a sphere with the quaternions.  So a diffeomorphism of the
quaternions moves its fibres.

## Main results

* `FurtherProofs.OoguriVafa.exists_fibreMotion`: the diffeomorphism of an embedded copy.
-/

open ConifoldTransition Function Set SkeinCount SkeinCount.ConifoldProduct Topology
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- The point of the resolved conifold over a unit vector that a quaternion gives. -/
def joinQuaternion (y : EuclideanSpace ℝ (Fin 3) × (Fin 2 → ℂ)) :
    (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  (WithLp.ofLp y.1, Matrix.of.symm (lineProjection (WithLp.ofLp y.1) *
    !![y.2 0, -conj (y.2 1); y.2 1, conj (y.2 0)]))

/-- The quaternion is read back from its point. -/
theorem readQuaternion_joinQuaternion (y : EuclideanSpace ℝ (Fin 3) × (Fin 2 → ℂ)) :
    readQuaternion (joinQuaternion y) = y := by
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> simp [readQuaternion, joinQuaternion, lineProjection, h2] <;> ring

/-- A point of the resolved conifold is that of its quaternion. -/
theorem joinQuaternion_readQuaternion {y : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hy : y ∈ resolvedConifold) : joinQuaternion (readQuaternion y) = y := by
  obtain ⟨x, rfl⟩ := range_embed.ge hy
  rw [readQuaternion_embed]
  rfl

/-- The points of quaternions over unit vectors are those of the resolved conifold. -/
theorem joinQuaternion_mem {y : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hy : y ∈ resolvedConifold)
    (q : Fin 2 → ℂ) : joinQuaternion ((readQuaternion y).1, q) ∈ resolvedConifold := by
  obtain ⟨x, rfl⟩ := range_embed.ge hy
  rw [readQuaternion_embed]
  exact range_embed.le ⟨(x.1, q), rfl⟩

/-- The zero section consists of the points with the quaternion zero. -/
theorem mem_zeroSection_iff {y : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hy : y ∈ resolvedConifold) :
    y ∈ zeroSection ↔ (readQuaternion y).2 = 0 := by
  refine ⟨fun h => ?_, fun h => ⟨hy, ?_⟩⟩
  · funext k
    fin_cases k <;> simp [readQuaternion, h.2]
  · have h0 : !![(0 : ℂ), -conj 0; 0, conj 0] = 0 := by
      ext j k
      fin_cases j <;> fin_cases k <;> simp
    rw [← joinQuaternion_readQuaternion hy, joinQuaternion, h]
    exact congrArg Matrix.of.symm ((congrArg _ h0).trans (mul_zero _))

/-- The point depends smoothly on the quaternion. -/
theorem contDiff_joinQuaternion : ContDiff ℝ ∞ joinQuaternion := by
  have hn : ∀ k, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) × (Fin 2 → ℂ) => (y.1 k : ℂ) :=
    fun k => Complex.ofRealCLM.contDiff.comp (by fun_prop)
  have hc : ∀ k, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) × (Fin 2 → ℂ) => conj (y.2 k) :=
    fun k => Complex.conjCLE.contDiff.comp (by fun_prop)
  refine ContDiff.prodMk (by fun_prop) (contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_)
  have h : ∀ k, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) × (Fin 2 → ℂ) =>
      lineProjection (WithLp.ofLp y.1) i k *
        !![y.2 0, -conj (y.2 1); y.2 1, conj (y.2 0)] k j := fun k => by
    refine ContDiff.mul ?_ ?_
    · fin_cases i <;> fin_cases k <;> simp [lineProjection] <;>
      exact contDiff_const.mul (by fun_prop)
    · fin_cases k <;> fin_cases j <;> simp <;> fun_prop
  exact ContDiff.sum (s := Finset.univ) fun k _ => h k

/-- The motion of the fibres by a map of the quaternions. -/
def moveFibre (g : (Fin 2 → ℂ) → Fin 2 → ℂ) (y : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  joinQuaternion ((readQuaternion y).1, g (readQuaternion y).2)

/-- The motion of the fibres by a smooth map is smooth. -/
theorem contDiff_moveFibre {g : (Fin 2 → ℂ) → Fin 2 → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (moveFibre g) :=
  contDiff_joinQuaternion.comp ((contDiff_fst.comp readQuaternion.contDiff).prodMk
    (hg.comp (contDiff_snd.comp readQuaternion.contDiff)))

/-- Motions of the fibres compose. -/
theorem moveFibre_moveFibre {g h : (Fin 2 → ℂ) → Fin 2 → ℂ} (hgh : ∀ q, h (g q) = q)
    {y : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hy : y ∈ resolvedConifold) :
    moveFibre h (moveFibre g y) = y := by
  rw [moveFibre, moveFibre, readQuaternion_joinQuaternion, hgh]
  exact joinQuaternion_readQuaternion hy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}

/-- **A diffeomorphism of the quaternions moves the fibres** of every embedded copy of the resolved
conifold. -/
theorem exists_fibreMotion [IsManifold 𝓘(ℝ, E) ∞ X]
    (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∞ e)
    (hr : range e = resolvedConifold)
    (g : (Fin 2 → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin 2 → ℂ), 𝓘(ℝ, Fin 2 → ℂ)⟯ (Fin 2 → ℂ)) :
    ∃ φ : X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X, ∀ x, e (φ x) = moveFibre g (e x) := by
  have hs := he.contMDiff
  have hG := contDiff_moveFibre g.contMDiff.contDiff
  have hG' := contDiff_moveFibre g.symm.contMDiff.contDiff
  have hx : ∀ x, e x ∈ resolvedConifold := fun x => hr ▸ mem_range_self x
  have hc : moveFibre g.symm ∘ moveFibre g ∘ e = e := funext fun x =>
    moveFibre_moveFibre g.symm_apply_apply (hx x)
  have hd := he.isImmersion.injective_mfderiv (by simp)
  refine Manifold.exists_diffeomorph_of_range_eq (hG.contMDiff.comp hs) hs
    (IsEmbedding.of_comp (hG.contMDiff.comp hs).continuous hG'.continuous
      (hc.symm ▸ he.isEmbedding)) he.isEmbedding (fun x => ?_) hd ?_
  · have h := mfderiv_comp x (hG'.contMDiff.mdifferentiableAt (by simp))
      ((hG.contMDiff.comp hs).mdifferentiableAt (by simp))
    have h1 := hd x
    rw [← hc, h] at h1
    exact Injective.of_comp h1
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, rfl⟩
      exact hr ▸ joinQuaternion_mem (hx x) _
    · obtain ⟨x, hx'⟩ := hr.ge (joinQuaternion_mem (hr ▸ hy) (g.symm (readQuaternion y).2))
      exact ⟨x, (congrArg (moveFibre g) hx').trans
        (moveFibre_moveFibre g.apply_symm_apply (hr ▸ hy))⟩

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
