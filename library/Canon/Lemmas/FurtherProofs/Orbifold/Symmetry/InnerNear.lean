/-
Automorphisms of bundles over orbifolds near a point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Inner
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedPoint
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ConjugateSplittings
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ParallelLine

/-!
# Automorphisms near a point

Near a point which is not singular each automorphism of a bundle of quaternion algebras is the
conjugation with a smooth section.  At a singular point where the fibre is twisted this holds for
one automorphism of a splitting at most: otherwise the two sections would give all vectors of the
fibre.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_mem_innerOver`
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplitting.not_exists_mem_innerOver`
-/

open scoped Manifold Quaternion Topology
open Set

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A B : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : M}

/-- Automorphisms are inner near each point which is not singular. -/
theorem exists_mem_innerOver (hA : A ∈ F.automorphisms) (hx : x ∉ singularSet I M) :
    ∃ O ∈ 𝓝 x, A ∈ F.innerOver O := by
  obtain ⟨b, hb⟩ := id hA
  obtain ⟨O, v, hO, hxO, hv, h⟩ := exists_conj_near (F := F) (hO := isOpen_univ) hb.map_mul
    (fun y _ => by
      obtain ⟨s, hs, W, h⟩ := hb.exists_isCoveredLift y
      rw [OpenPartialHomeomorph.ofSet_univ_eq_refl]
      exact ⟨_, W, h⟩) (mem_univ x) hx
  exact ⟨O, hO.mem_nhds hxO, hA, v, fun y hy => ⟨(h y hy).1, hv y, (h y hy).2⟩⟩

/-- **At a twisted point** one of the automorphisms of a splitting is inner at most. -/
theorem IsSplitting.not_exists_mem_innerOver (h : F.IsSplitting A B)
    (hx : F.toMetricBundle.IsTwistedAt x) (hA : ∃ O ∈ 𝓝 x, A ∈ F.innerOver O) :
    ¬ ∃ O ∈ 𝓝 x, B ∈ F.innerOver O := by
  rintro ⟨P, hP, -, β, hβ⟩
  obtain ⟨O, hO, -, α, hα⟩ := hA
  obtain ⟨h1, h2, h3⟩ := hα x (mem_of_mem_nhds hO)
  obtain ⟨h4, h5, h6⟩ := hβ x (mem_of_mem_nhds hP)
  have he := h.isUnitPair (x := x) (e := ![α x, β x]) (fun k => by fin_cases k <;> assumption) h3 h6
  obtain ⟨v, hv⟩ := hx
  have hc {f : M → ℍ[ℝ]} (hf : F.IsSmoothAt f x) (c : ℝ) : F.IsSmoothAt (fun y => c • f y) x :=
    MetricBundle.IsSmoothAt.smul (φ := fun _ => c) contMDiffAt_const hf
  refine hv _ ((((hc (isSmooth_one.isSmoothAt x) v.re).add (hc h1 (-(v * α x).re))).add
    (hc h4 (-(v * β x).re))).add (hc (isSmoothAt_mul h1 h4) (-(v * (α x * β x)).re))) ?_
  simp only [neg_smul, ← sub_eq_add_neg]
  exact (he.eq_sum v).symm

end FurtherProofs.Orbifold.QuaternionBundle
