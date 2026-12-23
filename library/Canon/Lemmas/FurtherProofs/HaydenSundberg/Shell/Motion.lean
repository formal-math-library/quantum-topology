/-
Homeomorphisms of space-time as homeomorphisms of a shell.
-/
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Topology.ProductEnd
import Mathlib.Topology.UnitInterval

/-!
# Motions of space-time in the shell

The sphere is the space `ℝ³` with a pole.  A homeomorphism of the space-time `ℝ³ × ℝ` that rests
far away, rests before the time `0` and does not depend on the time after the time `1` gives a
homeomorphism of the product of the sphere with the unit interval.

## Main definitions and results

* `FurtherProofs.HaydenSundberg.shell A`: the surface `A` of space-time over the sphere.
* `FurtherProofs.HaydenSundberg.exists_shellMap`: the homeomorphism.
-/

open Set Metric Function Topology

noncomputable section

namespace FurtherProofs.HaydenSundberg

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A homeomorphism of a product with the line that keeps the slab of the times from `0` to `1`. -/
private def slabMap {X : Type*} [TopologicalSpace X] (Φ : X × ℝ ≃ₜ X × ℝ)
    (h : ∀ p, p.2 ∈ Icc (0 : ℝ) 1 ↔ (Φ p).2 ∈ Icc (0 : ℝ) 1) :
    X × unitInterval ≃ₜ X × unitInterval where
  toFun p := ((Φ (p.1, p.2)).1, ⟨_, (h (p.1, p.2)).1 p.2.2⟩)
  invFun p := ((Φ.symm (p.1, p.2)).1, ⟨_, (h (Φ.symm (p.1, p.2))).2
    (by rw [Φ.apply_symm_apply]; exact p.2.2)⟩)
  left_inv p := by
    have h := Prod.ext_iff.1 (Φ.symm_apply_apply (p.1, (p.2 : ℝ)))
    exact Prod.ext h.1 (Subtype.ext h.2)
  right_inv p := by
    have h := Prod.ext_iff.1 (Φ.apply_symm_apply (p.1, (p.2 : ℝ)))
    exact Prod.ext h.1 (Subtype.ext h.2)
  continuous_toFun := by
    have h : Continuous fun p : X × unitInterval => Φ (p.1, p.2) := Φ.continuous.comp (by fun_prop)
    exact h.fst.prodMk (continuous_induced_rng.2 h.snd)
  continuous_invFun := by
    have h : Continuous fun p : X × unitInterval => Φ.symm (p.1, p.2) :=
      Φ.symm.continuous.comp (by fun_prop)
    exact h.fst.prodMk (continuous_induced_rng.2 h.snd)

private theorem slabMap_eq {X : Type*} [TopologicalSpace X] {Φ : X × ℝ ≃ₜ X × ℝ}
    {h : ∀ p, p.2 ∈ Icc (0 : ℝ) 1 ↔ (Φ p).2 ∈ Icc (0 : ℝ) 1} {x y : X} {t : unitInterval}
    (he : Φ (x, t) = (y, (t : ℝ))) : slabMap Φ h (x, t) = (y, t) :=
  Prod.ext (Prod.ext_iff.1 he).1 (Subtype.ext (Prod.ext_iff.1 he).2)

/-- A motion that rests before and does not depend on the time after the slab keeps the slab. -/
private theorem mem_slab_iff {X : Type*} [TopologicalSpace X] {Φ : X × ℝ ≃ₜ X × ℝ} {ψ : X ≃ₜ X}
    (h0 : ∀ x, ∀ t ≤ 0, Φ (x, t) = (x, t)) (h1 : ∀ x, ∀ t ≥ 1, Φ (x, t) = (ψ x, t)) (p : X × ℝ) :
    p.2 ∈ Icc (0 : ℝ) 1 ↔ (Φ p).2 ∈ Icc (0 : ℝ) 1 := by
  refine ⟨fun hp => by_contra fun hn => ?_, fun hp => by_contra fun hn => ?_⟩
  · obtain ⟨⟨y, s⟩, hy⟩ : ∃ q, Φ p = q := ⟨_, rfl⟩
    rw [hy] at hn
    rcases not_and_or.1 hn with h | h
    · have h2 := Φ.injective (hy.trans (h0 y s (not_le.1 h).le).symm)
      rw [h2] at hp
      exact hn hp
    · have h2 := h1 (ψ.symm y) s (not_le.1 h).le
      rw [ψ.apply_symm_apply] at h2
      rw [Φ.injective (hy.trans h2.symm)] at hp
      exact hn hp
  · obtain ⟨x, t⟩ := p
    rcases not_and_or.1 hn with h | h
    · rw [h0 x t (not_le.1 h).le] at hp
      exact hn hp
    · rw [h1 x t (not_le.1 h).le] at hp
      exact hn hp

/-- The points of the sphere and the times that correspond to a point of `A`. -/
def shell (A : Set (E3 × ℝ)) : Set (S3 × ℝ) := {p | ∃ x, Knot.stereoInv x = p.1 ∧ (x, p.2) ∈ A}

/-- Over the point of `ℝ³`. -/
theorem stereoInv_mem_shell {A : Set (E3 × ℝ)} {x : E3} {t : ℝ} :
    (Knot.stereoInv x, t) ∈ shell A ↔ (x, t) ∈ A :=
  ⟨fun ⟨_, h, hx⟩ => Knot.stereoInv_injective h ▸ hx, fun h => ⟨x, rfl, h⟩⟩

/-- **Motions in the shell.** -/
theorem exists_shellMap {Φ : E3 × ℝ ≃ₜ E3 × ℝ} {ψ : E3 ≃ₜ E3} {K : Set E3} (hK : IsCompact K)
    (hΦ : ∀ x ∉ K, ∀ t, Φ (x, t) = (x, t)) (h0 : ∀ x, ∀ t ≤ 0, Φ (x, t) = (x, t))
    (h1 : ∀ x, ∀ t ≥ 1, Φ (x, t) = (ψ x, t)) :
    ∃ (Ψ : S3 × unitInterval ≃ₜ S3 × unitInterval) (γ : S3 ≃ₜ S3),
      (∀ u, Ψ (u, 0) = (u, 0)) ∧ (∀ u, Ψ (u, 1) = (γ u, 1)) ∧
      (∀ x, γ (Knot.stereoInv x) = Knot.stereoInv (ψ x)) ∧
      (∀ u ∉ range Knot.stereoInv, γ u = u) ∧
      ∀ A p, (p.1, (p.2 : ℝ)) ∈ shell A ↔ ((Ψ p).1, ((Ψ p).2 : ℝ)) ∈ shell (Φ '' A) := by
  set k := slabMap Φ (mem_slab_iff h0 h1) with hk
  have hψ : ∀ x ∉ K, ψ x = x := fun x hx =>
    (Prod.ext_iff.1 ((h1 x 1 le_rfl).symm.trans (hΦ x hx 1))).1
  obtain ⟨Ψ, hΨ, hΨ'⟩ := ProductEnd.exists_conjugate
    (Knot.isOpenEmbedding_stereoInv.prodMap (.id : IsOpenEmbedding (id : unitInterval → _))) k
    (hK.prod isCompact_univ) fun ⟨x, t⟩ hp => slabMap_eq (hΦ x (fun h => hp ⟨h, mem_univ _⟩) t)
  obtain ⟨γ, hγ, hγ'⟩ := ProductEnd.exists_conjugate Knot.isOpenEmbedding_stereoInv ψ hK hψ
  have hΨx : ∀ x t, Ψ (Knot.stereoInv x, t) = (Knot.stereoInv (k (x, t)).1, (k (x, t)).2) :=
    fun x t => hΨ (x, t)
  have hΨu : ∀ u ∉ range Knot.stereoInv, ∀ t, Ψ (u, t) = (u, t) := fun u hu t =>
    hΨ' (u, t) (by rintro ⟨p, hp⟩; exact hu ⟨p.1, (Prod.ext_iff.1 hp).1⟩)
  refine ⟨Ψ, γ, fun u => ?_, fun u => ?_, hγ, hγ', fun A ⟨u, t⟩ => ?_⟩
  · by_cases hu : u ∈ range Knot.stereoInv
    · obtain ⟨x, rfl⟩ := hu
      rw [hΨx, hk, slabMap_eq (h0 x _ le_rfl)]
    · exact hΨu u hu 0
  · by_cases hu : u ∈ range Knot.stereoInv
    · obtain ⟨x, rfl⟩ := hu
      rw [hΨx, hk, slabMap_eq (h1 x _ le_rfl), hγ]
    · rw [hΨu u hu, hγ' u hu]
  · by_cases hu : u ∈ range Knot.stereoInv
    · obtain ⟨x, rfl⟩ := hu
      rw [hΨx]
      exact stereoInv_mem_shell.trans (Φ.injective.mem_set_image.symm.trans
        stereoInv_mem_shell.symm)
    · rw [hΨu u hu]
      exact iff_of_false (fun ⟨x, hx, _⟩ => hu ⟨x, hx⟩) fun ⟨x, hx, _⟩ => hu ⟨x, hx⟩

end FurtherProofs.HaydenSundberg
