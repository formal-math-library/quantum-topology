/-
New numbers do not change the virtual normal bundle of the fixed maps to a toric threefold.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CarriedBundle
import Canon.Lemmas.GromovWitten.ToricMaps.MarkClasses
import Canon.Lemmas.GromovWitten.ToricSpace.LineTangent

/-!
# New numbers and the virtual normal bundle

A renumbering of the graph of a fixed map permutes the moduli spaces of the curves at the vertices
and the numbers of their marked points, and it can turn round the spheres of the edges.  It carries
the torus bundles over the products of these moduli spaces that make up the virtual normal bundle to
each other.  So the Euler class of this bundle does not depend on the numbering.

## Main results

* `GromovWitten.CurveGraph.IsRenumbering.carries_vertexSections`, `carries_edgeSections`,
  `carries_endValues`, `carries_vertexObstructions`, `carries_edgeObstructions`,
  `carries_defBundle`, `carries_autBundle`.
* `GromovWitten.ToricTriangulation.MapGraph.IsRenumbering.pullback_normalClass`
-/

open Finset FurtherNotions StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten

open FixedMaps
open StableNodalCurve (Moduli)

namespace CurveGraph.IsRenumbering

variable {V V' E E' : Type} {n r : ℕ} {ρ : Renumbering V E V' E'} {Γ : CurveGraph V E n}
  {Γ' : CurveGraph V' E' n}

variable (hρ : IsRenumbering ρ Γ Γ')

include hρ in
theorem ends_newEnd (s : E × Bool) :
    Γ'.ends (ρ.newEnd s).1 (ρ.newEnd s).2 = ρ.vertex (Γ.ends s.1 s.2) :=
  hρ.slotVertex (.inl s)

variable [DecidableEq V] [DecidableEq V']

include hρ in
theorem isPoint_newEnd {s : E × Bool} : Γ'.IsPoint (Γ'.slotVertex (.inl (ρ.newEnd s))) ↔
    Γ.IsPoint (Γ.slotVertex (.inl s)) := by
  rw [← Renumbering.slot_inl, hρ.slotVertex, hρ.isPoint_iff]

/-- A renumbering **carries a torus bundle to another** if their summands correspond. -/
abbrev Carries (B : TorusBundle Γ.genus Γ.numPoints) (B' : TorusBundle Γ'.genus Γ'.numPoints) :
    Prop :=
  TorusBundle.Carries Γ.two_lt_numPoints Γ'.two_lt_numPoints hρ.pullback B B'

section vertices

variable {W : V → Fin r → ℂ} {W' : V' → Fin r → ℂ} (hW : ∀ v, W' (ρ.vertex v) = W v)

include hW

theorem carries_vertexSections [Fintype V] [Fintype V'] :
    hρ.Carries (Γ.vertexSections W) (Γ'.vertexSections W') :=
  .pi ρ.vertex fun v => .pi (Equiv.refl _) fun i => .line (congrFun (hW v) i)

theorem carries_endValues [Fintype E] [Fintype E'] :
    hρ.Carries (Γ.endValues W) (Γ'.endValues W') :=
  .pi ρ.newEnd fun s => .pi (Equiv.refl _) fun i => .line <| by
    rw [hρ.ends_newEnd, hW]
    rfl

theorem carries_vertexObstructions [Fintype V] [Fintype V'] :
    hρ.Carries (Γ.vertexObstructions W) (Γ'.vertexObstructions W') :=
  .pi (ρ.vertex.subtypeEquiv fun _ => not_congr hρ.isPoint_iff.symm) fun v =>
    .pi (Equiv.refl _) fun i => .single (congrFun (hW v.1) i) fun w => by
      rw [eulerAt_dual_hodgeBundle, eulerAt_dual_hodgeBundle]
      exact hρ.pullback_dualHodgeClass v.1 w

end vertices

variable [Fintype E] [Fintype E'] {c : E → ℂ} {c' : E' → ℂ}

/-- The points at which two edges meet. -/
def doublePoint : Γ.DoublePoint ≃ Γ'.DoublePoint :=
  ρ.vertex.subtypeEquiv fun v => and_congr hρ.isPoint_iff.symm <| by
    rw [card_equiv ρ.newEnd fun _ => hρ.newEnd_mem_edgeEnds.symm]

variable (hc : ∀ s, endWeight c' (ρ.newEnd s) = endWeight c s)

include hc

/-- The bundle of the infinitesimal automorphisms that the torus moves. -/
theorem carries_autBundle : hρ.Carries (Γ.autBundle c) (Γ'.autBundle c') :=
  .pi (ρ.newEnd.subtypeEquiv fun s => and_congr hρ.isPoint_newEnd.symm <| by
    rw [← Renumbering.slot_inl, hρ.slotVertex, hρ.length_slots]) fun s =>
      .line (hc s.1)

/-- The bundle of the deformations that the torus moves. -/
theorem carries_defBundle [Fintype V] [Fintype V'] :
    hρ.Carries (Γ.defBundle c) (Γ'.defBundle c') := by
  refine .sum (.pi (ρ.newEnd.subtypeEquiv fun s => not_congr hρ.isPoint_newEnd.symm) fun s =>
    .single (hc s.1) fun w => ?_) (.pi hρ.doublePoint fun v => .line ?_)
  · rw [eulerAt_tangentBundle, eulerAt_tangentBundle, map_sub, map_sub, map_sub, AlgHom.commutes,
      AlgHom.commutes, AlgHom.commutes]
    exact congrArg _ (hρ.pullback_cotangentClass s.2 (mt hρ.isPoint_newEnd.1 s.2))
  · exact hρ.sum_edgeEnds hc v.1

/-- The frames of a vector bundle on the spheres.  The permutation `τ k` compares the frames at the
two ends, if the sphere is turned round. -/
theorem carries_edges {S : ℤ → Finset ℤ} (hS : ∀ a j, a - j ∈ S a ↔ j ∈ S a) {v : E → V}
    {v' : E' → V'} {w : E → Fin r → ℂ} {w' : E' → Fin r → ℂ} {l : E → Fin r → ℤ}
    {l' : E' → Fin r → ℤ} {τ : E → Equiv.Perm (Fin r)} (hl : ∀ k i, l' (ρ.edge k) (τ k i) = l k i)
    (hw : ∀ k i, w' (ρ.edge k) (τ k i) = w k i - if ρ.turned k then l k i * c k else 0) :
    hρ.Carries
      (.pi fun k => .pi fun i => .pi fun j : S (l k i) => .line (v k) (w k i - (j : ℤ) * c k))
      (.pi fun k => .pi fun i => .pi fun j : S (l' k i) =>
        .line (v' k) (w' k i - (j : ℤ) * c' k)) := by
  refine .pi ρ.edge fun k => .pi (τ k) fun i => ?_
  have hk : c' (ρ.edge k) = if ρ.turned k then -c k else c k := by
    simpa [endWeight] using hc (k, ρ.turned k)
  rw [hl, hk, hw]
  cases ρ.turned k
  · exact .pi (Equiv.refl _) fun j => .line (by simp)
  · refine .pi ((Equiv.subLeft (l k i)).subtypeEquiv fun j => (hS _ j).symm) fun j => .line ?_
    change w k i - l k i * c k - ((l k i - j.1 : ℤ) : ℂ) * -c k = _
    push_cast
    ring

theorem carries_edgeSections {W : V → Fin r → ℂ} {W' : V' → Fin r → ℂ} {l : E → Fin r → ℤ}
    {l' : E' → Fin r → ℤ} {τ : E → Equiv.Perm (Fin r)} (hl : ∀ k i, l' (ρ.edge k) (τ k i) = l k i)
    (hw : ∀ k i, W' (Γ'.ends (ρ.edge k) false) (τ k i) =
      W (Γ.ends k false) i - if ρ.turned k then l k i * c k else 0) :
    hρ.Carries (Γ.edgeSections W c l) (Γ'.edgeSections W' c' l') :=
  hρ.carries_edges hc (S := fun a => Icc 0 a) (fun a j => by rw [mem_Icc, mem_Icc]; omega) hl hw

theorem carries_edgeObstructions {W : V → Fin r → ℂ} {W' : V' → Fin r → ℂ} {l : E → Fin r → ℤ}
    {l' : E' → Fin r → ℤ} {τ : E → Equiv.Perm (Fin r)} (hl : ∀ k i, l' (ρ.edge k) (τ k i) = l k i)
    (hw : ∀ k i, W' (Γ'.ends (ρ.edge k) false) (τ k i) =
      W (Γ.ends k false) i - if ρ.turned k then l k i * c k else 0) :
    hρ.Carries (Γ.edgeObstructions W c l) (Γ'.edgeObstructions W' c' l') :=
  hρ.carries_edges hc (S := fun a => Ioo a 0) (fun a j => by rw [mem_Ioo, mem_Ioo]; omega) hl hw

end CurveGraph.IsRenumbering

namespace ToricTriangulation

variable {X : ToricTriangulation}

/-- The summands of the tangent bundle along a curve, if the curve is turned round. -/
theorem InteriorSide.tangentDegree_swap (e : X.InteriorSide) (s : Fin 3) :
    e.swap.tangentDegree s = e.tangentDegree (-s) := by
  fin_cases s <;> simp [tangentDegree, normalDegree, X.framing_swap]

namespace MapGraph.IsRenumbering

variable {V V' E E' : Type} {n : ℕ} {ρ : CurveGraph.Renumbering V E V' E'} {Γ : X.MapGraph V E n}
  {Γ' : X.MapGraph V' E' n} (hρ : IsRenumbering ρ Γ Γ') (u : Fin 3 → ℂ)

include hρ

/-- The weights at the ends of an edge. -/
theorem weight_ends (k : E) (s : Bool) :
    Γ'.weight u (Γ'.ends (ρ.edge k) (s ^^ ρ.turned k)) = Γ.weight u (Γ.ends k s) :=
  (congrArg _ (hρ.ends_newEnd (k, s))).trans (hρ.weight_vertex _)

/-- The side that an edge covers. -/
theorem side (k : E) : Γ'.side (ρ.edge k) = if ρ.turned k then (Γ.side k).swap else Γ.side k := by
  have h1 (s : Bool) : Γ'.place (Γ'.ends (ρ.edge k) (s ^^ ρ.turned k)) = Γ.place (Γ.ends k s) :=
    (congrArg _ (hρ.ends_newEnd (k, s))).trans (hρ.place _)
  have h2 := hρ.axis k
  refine Subtype.ext ?_
  cases h : ρ.turned k <;> simp only [h, Bool.xor_false, Bool.xor_true, Bool.forall_bool,
    Bool.not_false, Bool.not_true] at h1 h2
  · simp [MapGraph.side, h1, h2]
  · simp [MapGraph.side, InteriorSide.swap, h1, h2]

/-- The summands of the tangent bundle along a sphere, in the frames at its old and at its new first
end. -/
theorem exists_perm (k : E) : ∃ τ : Equiv.Perm (Fin 3), ∀ i,
    Γ'.lineDegree (ρ.edge k) (τ i) = Γ.lineDegree k i ∧
      Γ'.weight u (Γ'.ends (ρ.edge k) false) (τ i) = Γ.weight u (Γ.ends k false) i -
        if ρ.turned k then Γ.lineDegree k i * Γ.speed u k else 0 := by
  have h1 := hρ.weight_ends u k
  have h2 := hρ.axis k
  have h3 := hρ.side k
  have h4 (i : Fin 3) : Γ.lineDegree k i =
    (Γ.side k).tangentDegree (i - Γ.axis k false) * Γ.degree k := rfl
  have h5 (i : Fin 3) : Γ'.lineDegree (ρ.edge k) i =
    (Γ'.side (ρ.edge k)).tangentDegree (i - Γ'.axis (ρ.edge k) false) * Γ.degree k :=
    congrArg (fun d : ℕ => _ * (d : ℤ)) (hρ.degree k)
  cases h : ρ.turned k <;> simp only [h, Bool.xor_false, Bool.xor_true, Bool.forall_bool,
    Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true] at h1 h2 h3 ⊢
  · refine ⟨.refl _, fun i => ⟨?_, ?_⟩⟩
    · rw [h5, h4, h3, h2.1]
      rfl
    · rw [h1.1, sub_zero]
      rfl
  · refine ⟨.subLeft (Γ.axis k false + Γ.axis k true), fun i => ⟨?_, ?_⟩⟩
    · rw [h5, h4, h3, h2.2, InteriorSide.tangentDegree_swap, Equiv.subLeft_apply]
      congr 2
      abel
    · have h6 := (Γ.side k).torusWeight_target u (i - Γ.axis k false)
      have h7 : (Γ.degree k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Γ.degree_pos k).ne'
      rw [h1.2, h4, MapGraph.speed, Equiv.subLeft_apply]
      push_cast
      rw [mul_assoc, mul_div_cancel₀ _ h7]
      refine Eq.trans (congrArg (Γ.weight u (Γ.ends k true)) ?_) (h6.trans ?_)
      · change _ = Γ.axis k true - _
        abel
      · change Γ.weight u (Γ.ends k false) (Γ.axis k false + _) - _ = _
        rw [add_sub_cancel]
        rfl

variable [DecidableEq V] [DecidableEq V'] [Fintype V] [Fintype V'] [Fintype E] [Fintype E']

/-- **New numbers do not change the Euler class of the virtual normal bundle.** -/
theorem pullback_normalClass : hρ.pullback (Γ'.normalClass u) = Γ.normalClass u := by
  choose τ hτ using hρ.exists_perm u
  have hl k i := (hτ k i).1
  have hw k i := (hτ k i).2
  have hW v : Γ'.weight u (ρ.vertex v) = Γ.weight u v := hρ.weight_vertex v
  have hc s := hρ.endWeight_speed (u := u) s
  exact FixedMaps.TorusBundle.Carries.eulerClass_mul_inverse
    (.sum (hρ.carries_vertexSections hW)
      (.sum (hρ.carries_edgeSections hc hl hw) (hρ.carries_defBundle hc)))
    (.sum (hρ.carries_endValues hW) (.sum (hρ.carries_vertexObstructions hW)
      (.sum (hρ.carries_edgeObstructions hc hl hw) (hρ.carries_autBundle hc))))

end MapGraph.IsRenumbering

end ToricTriangulation

end GromovWitten
