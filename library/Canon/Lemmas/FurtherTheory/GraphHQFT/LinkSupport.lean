/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.SurgeryPresentation
import Canon.Lemmas.Manifold3.SurgeryMap

/-!
# The link of a surgery presentation as a part of the graph

The surgery link runs along the arcs and coupons that a surgery presentation adds to the graph.  So
the surgery map leads off the presented graph from the complement of the graph with the link.

## Main results

* `FurtherTheory.GraphHQFT.surgery_mem`: a surgery map that carries a graph to another one.
* `FurtherTheory.GraphHQFT.SurgeryPresentation.link_mem_strata`: each component of the link runs
  along its own arc and coupon.
* `FurtherTheory.GraphHQFT.SurgeryPresentation.link_mem_support`: the link lies in the graph.
* `FurtherTheory.GraphHQFT.SurgeryPresentation.notMem_support`: the complement of the graph with the
  link lies in that of the graph.
-/

open Set FieldTheoryResults.SurgeryHQFT
open scoped Manifold

universe v'

namespace FurtherTheory.GraphHQFT

section

variable {W W' : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {Γ' : RibbonGraph W'} {l : ℕ}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
  {σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → W.W}
  {f : W'.W → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {arc : Fin Γ.arcs ⊕ Fin l → Fin Γ'.arcs} {coupon : Fin Γ.coupons ⊕ Fin l → Fin Γ'.coupons}

/-- **A graph carried by a surgery map.**  The graph `Γ'` in the 3-sphere consists of arcs and
coupons along the link `L` and of others, which the map `σ` carries to the graph `Γ`.  Then the
latter are off the link, and `σ` leads off `Γ` from the complement of `Γ'`. -/
theorem surgery_mem (hσ : InjOn σ L.toSphere.complement) (hf : Function.Injective f)
    (harc : Function.Injective arc) (hcoupon : Function.Injective coupon)
    (hlegs : ∀ a c e top, (arc a, e) ∈ Γ'.legs (coupon c) top → a.isLeft = c.isLeft)
    (hΓ : ∀ e, ∀ q ∈ box, Γ.thick e q = σ (f (Γ'.thick (e.map (arc ∘ .inl) (coupon ∘ .inl)) q)))
    (hL : ∀ i s, ∃ e, (e = .inl (arc (.inr i)) ∨ e = .inr (coupon (.inr i))) ∧
      ∃ t ∈ Icc (0 : ℝ) 1, f (Γ'.thick e (1 / 2, t, 0)) = Knot.stereoInv (L i s)) :
    (∀ e : Γ.Stratum, ∀ q ∈ box, f (Γ'.thick (e.map (arc ∘ .inl) (coupon ∘ .inl)) q) ∈
      L.toSphere.complement) ∧
    ∀ w ∉ Γ'.support, f w ∈ L.toSphere.complement ∧ σ (f w) ∉ Γ.support := by
  have h₁ : ∀ e : Γ.Stratum, ∀ q ∈ box, f (Γ'.thick (e.map (arc ∘ .inl) (coupon ∘ .inl)) q) ∈
      L.toSphere.complement := by
    intro e q hq
    rw [Knot.Link.mem_complement]
    intro i s h
    obtain ⟨_, he, t, ht, h'⟩ := hL i s
    have h' := hf (h'.trans h)
    have hq' : ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ box := ⟨by norm_num, ht, by norm_num⟩
    rcases he with rfl | rfl <;> rcases e with r | d
    · exact (Γ'.arc_disjoint _ _ (harc.ne (by simp))).ne_of_mem (mem_image_of_mem _ hq')
        (mem_image_of_mem _ hq) h'
    · obtain ⟨e, top, ha, -⟩ := Γ'.arc_coupon _ _ _ hq' _ hq h'
      simpa using hlegs (.inr i) (.inl d) e top ha
    · obtain ⟨e, top, ha, -⟩ := Γ'.arc_coupon _ _ _ hq _ hq' h'.symm
      simpa using hlegs (.inl r) (.inr i) e top ha
    · exact (Γ'.coupon_disjoint _ _ (hcoupon.ne (by simp))).ne_of_mem (mem_image_of_mem _ hq')
        (mem_image_of_mem _ hq) h'
  refine ⟨h₁, fun w hw => ?_⟩
  have hc : f w ∈ L.toSphere.complement := by
    rw [Knot.Link.mem_complement]
    intro i s h
    obtain ⟨_, rfl | rfl, t, ht, h'⟩ := hL i s
    · exact hw (.inr (mem_iUnion.2 ⟨_, (1 / 2, t, 0), ⟨rfl, ht, rfl⟩, hf (h'.trans h)⟩))
    · exact hw (.inl (mem_iUnion.2 ⟨_, (1 / 2, t, 0), ⟨by norm_num, ht, rfl⟩, hf (h'.trans h)⟩))
  have key (e : Γ.Stratum) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) (h : Γ.thick e q = σ (f w)) :
      Γ'.thick (e.map (arc ∘ .inl) (coupon ∘ .inl)) q = w :=
    hf (hσ (h₁ e q hq) hc ((hΓ e q hq).symm.trans h))
  refine ⟨hc, ?_⟩
  rintro (h | h) <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨c, q, hq, h⟩ := h
    exact hw (.inl (mem_iUnion.2 ⟨_, q, hq, key (.inr c)
      ⟨hq.1, hq.2.1, by rw [hq.2.2]; norm_num⟩ h⟩))
  · obtain ⟨r, q, hq, h⟩ := h
    exact hw (.inr (mem_iUnion.2 ⟨_, q, hq, key (.inl r)
      ⟨by rw [hq.1]; norm_num, hq.2.1, by rw [hq.2.2]; norm_num⟩ h⟩))

end

namespace SurgeryPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} (Q : SurgeryPresentation P)

/-- **The link runs along its own arcs and coupons.** -/
theorem link_mem_strata (c : Fin Q.components) (s : ℝ) :
    ∃ e, (e = .inl (Q.arc (.inr c)) ∨ e = .inr (Q.coupon (.inr c))) ∧ ∃ t ∈ Icc (0 : ℝ) 1,
      Q.stabilised.graph.thick e (1 / 2, t, 0) = Q.ofSphere (Knot.stereoInv (Q.link c s)) := by
  obtain ⟨K, hK, h, -⟩ := Q.framing_eq c
  obtain ⟨e, he, t, ht, h⟩ := h s
  exact ⟨e, he, t, ht, by simpa [hK] using h 0⟩

/-- **The link is a part of the graph `Ω̄`.** -/
theorem link_mem_support (c : Fin Q.components) (s : ℝ) :
    Q.ofSphere (Knot.stereoInv (Q.link c s)) ∈ Q.stabilised.graph.support := by
  obtain ⟨_, rfl | rfl, t, ht, h⟩ := Q.link_mem_strata c s
  · exact .inr (mem_iUnion.2 ⟨_, (1 / 2, t, 0), ⟨rfl, ht, rfl⟩, h⟩)
  · exact .inl (mem_iUnion.2 ⟨_, (1 / 2, t, 0), ⟨by norm_num, ht, rfl⟩, h⟩)

/-- The surgery map carries the graph in the 3-sphere to `P`. -/
theorem surgery_mem :
    (∀ e : P.graph.Stratum, ∀ q ∈ box, Q.ofSphere.symm (Q.stabilised.graph.thick
      (e.map (Q.arc ∘ .inl) (Q.coupon ∘ .inl)) q) ∈ Q.link.toSphere.complement) ∧
    ∀ w ∉ Q.stabilised.graph.support, Q.ofSphere.symm w ∈ Q.link.toSphere.complement ∧
      Q.surgery (Q.ofSphere.symm w) ∉ P.graph.support := by
  refine GraphHQFT.surgery_mem Q.isSurgeryMap.injOn Q.ofSphere.symm.injective Q.arc.injective
    Q.coupon.injective (fun a c e top h => ?_) Q.thick_eq fun i s => ?_
  · rcases c with c | i
    · rw [Q.legs_eq] at h
      obtain ⟨b, -, hb⟩ := List.mem_map.1 h
      exact congrArg Sum.isLeft (Q.arc.injective (congrArg Prod.fst hb)).symm
    · rw [Q.legs_link] at h
      exact congrArg Sum.isLeft (Q.arc.injective (congrArg Prod.fst (List.mem_singleton.1 h)))
  · obtain ⟨e, he, t, ht, h⟩ := Q.link_mem_strata i s
    exact ⟨e, he, t, ht, (congrArg Q.ofSphere.symm h).trans (Q.ofSphere.symm_apply_apply _)⟩

/-- **The complement of `Ω̄` lies in that of `Ω`.** -/
theorem notMem_support {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : Q.ofSphere p ∉ Q.stabilised.graph.support) : Q.surgery p ∉ P.graph.support := by
  simpa using (Q.surgery_mem.2 _ hp).2

end SurgeryPresentation

end FurtherTheory.GraphHQFT
