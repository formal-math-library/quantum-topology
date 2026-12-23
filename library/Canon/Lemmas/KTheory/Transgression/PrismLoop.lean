/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.LiftingCochain
import Canon.Lemmas.KTheory.Transgression.PathFibre

/-!
# The lifting class along a family of loops

Frames along a family of loops, moved by one unitary operator when the loops close, bound the slant
of the lifting class along the loops.  On a loop that is moved by unitary operators the bounding
cochain is the winding number of the monodromy.

## Main results

* `Supplements.IsLiftingCochain.singularCochainMap_prismCochain`: the bounding cochain.
* `Supplements.IsLiftingCochain.boundingCochain_loop`: its value on a loop.
-/

open AlgebraicTopology CategoryTheory KTheory Opposite Simplicial SingularCochain SingularSimplex

noncomputable section

namespace Supplements.IsLiftingCochain

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Q Y E B : Type} [TopologicalSpace Q] [TopologicalSpace Y] [TopologicalSpace E]
  [TopologicalSpace B] {a : C(Q × StrongUnitary H, Q)} {β : singularCochain Q ℤ 2}
  {α : singularCochain (Q × StrongUnitary H) ℤ 1}

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- The prisms over the image of a map of the interval. -/
theorem prismCochain_arc (Φ : C(unitInterval × E, Q)) (g : C(unitInterval, E)) :
    prismCochain Φ 1 β (arc g) =
      prismCochain (Φ.comp ((ContinuousMap.id _).prodMap g)) 1 β (arc (.id unitInterval)) := by
  have h : arc g = (TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋1⦌) (arc (.id unitInterval)) := by
    rw [map_arc, ContinuousMap.comp_id]
  rw [h]
  rfl

/-- The prism over a point is the path of the point. -/
theorem prismCochain_vertexAt (Φ : C(unitInterval × E, Q)) (φ : singularCochain Q ℤ 1) (e : E) :
    prismCochain Φ 0 φ (vertexAt e) = φ (arc ⟨fun s => Φ (s, e), by fun_prop⟩) := by
  change ∑ i : Fin 1, (-1 : ℤ) ^ (i : ℕ) • φ (prismSimplex Φ (vertexAt e) i) = _
  rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  refine congrArg φ (ext_toMap fun z => ?_)
  rw [prismSimplex, toMap_ofMap, arc, toMap_ofPath]
  refine congrArg Φ (Prod.ext (Subtype.ext ?_) ?_)
  · change ((prismMap 0 z).2 : ℝ) = z 1
    simp [prismMap, coordSum, Finset.sum_filter, Fin.sum_univ_two]
  · rfl

/-- The cochain that bounds the slant of a lifting class along a family of loops. -/
def boundingCochain (β : singularCochain Q ℤ 2) (α : singularCochain (Q × StrongUnitary H) ℤ 1)
    (Φ : C(unitInterval × E, Q)) (w : StrongUnitary H) : singularCochain E ℤ 1 :=
  singularCochainMap ℤ ℤ 1 ((homotopySlice Φ 0).prodMk (.const _ w)) α - prismCochain Φ 1 β

/-- **The slant of a lifting class along a family of loops is bounded** by frames along the
loops. -/
theorem singularCochainMap_prismCochain (h : IsLiftingCochain a β α) {q : C(Q, Y)}
    {ω : singularCochain Y ℤ 3} (hβ : singularCoboundary ℤ Q ℤ 2 β = singularCochainMap ℤ ℤ 3 q ω)
    {π : C(E, B)} {F : C(unitInterval × B, Y)} {Φ : C(unitInterval × E, Q)}
    (hΦ : ∀ s e, q (Φ (s, e)) = F (s, π e)) {w : StrongUnitary H}
    (hw : ∀ e, Φ (1, e) = a (Φ (0, e), w)) :
    singularCochainMap ℤ ℤ 2 π (prismCochain F 2 ω) =
      singularCoboundary ℤ E ℤ 1 (boundingCochain β α Φ w) := by
  have h₁ := prismCochain_singularCoboundary Φ 1 β
  rw [hβ] at h₁
  have h₂ : singularCochainMap ℤ ℤ 2 π (prismCochain F 2 ω) =
      prismCochain Φ 2 (singularCochainMap ℤ ℤ 3 q ω) := by
    have e : q.comp Φ = F.comp ((ContinuousMap.id _).prodMap π) :=
      ContinuousMap.ext fun p => hΦ p.1 p.2
    change prismCochain (F.comp ((ContinuousMap.id _).prodMap π)) 2 ω = prismCochain (q.comp Φ) 2 ω
    rw [e]
  have h₄ : homotopySlice Φ 1 = a.comp ((homotopySlice Φ 0).prodMk (.const _ w)) :=
    ContinuousMap.ext hw
  rw [h₂, h₁, boundingCochain, map_sub, ← singularCochainMap_singularCoboundary, h.coboundary, h₄]
  rfl

/-- **The value of the bounding cochain on a loop** on which the frames are moved by loops of
unitary operators, against its value on the constant loop. -/
theorem boundingCochain_loop [PathConnectedSpace (StrongUnitary H)] (h : IsLiftingCochain a β α)
    (ha : IsFrameAction a) {Φ : C(unitInterval × E, Q)} {w : StrongUnitary H}
    (hΦ : ∀ e, Φ (1, e) = a (Φ (0, e), w)) (ℓ : C(unitInterval, E)) (p : C(unitInterval, Q))
    (r : C(unitInterval × unitInterval, StrongUnitary H))
    (hr : ∀ s t, Φ (s, ℓ t) = a (p s, r (s, t))) (hr₀ : ∀ s, r (s, 0) = 1) (hr₁ : ∀ s, r (s, 1) = 1)
    (N : ℤ) (hN : ∀ t, w * r (1, t) = phaseLoop H (-N) t * (r (0, t) * w)) :
    boundingCochain β α Φ w (arc ℓ) - boundingCochain β α Φ w (arc (.const _ (ℓ 0))) = N := by
  let Ψ : C(unitInterval × unitInterval, Q × StrongUnitary H) :=
    ⟨fun z => (p z.1, r z), by fun_prop⟩
  let ι := arc (.id unitInterval)
  have hp : ∀ s, Φ (s, ℓ 0) = p s := fun s => by rw [hr, hr₀, ha.act_one]
  -- the prisms over the loop and over the constant loop
  have h₁ : prismCochain Φ 1 β (arc ℓ) = prismCochain Ψ 1 (singularCochainMap ℤ ℤ 2 a β) ι := by
    have e : Φ.comp ((ContinuousMap.id _).prodMap ℓ) = a.comp Ψ :=
      ContinuousMap.ext fun z => hr z.1 z.2
    rw [prismCochain_arc, e]
    rfl
  have h₂ : prismCochain Φ 1 β (arc (.const _ (ℓ 0))) =
      prismCochain Ψ 1 (singularCochainMap ℤ ℤ 2 .fst β) ι := by
    have e : Φ.comp ((ContinuousMap.id _).prodMap (.const _ (ℓ 0))) = ContinuousMap.fst.comp Ψ :=
      ContinuousMap.ext fun z => hp z.1
    rw [prismCochain_arc, e]
    rfl
  have h₃ := congrFun (prismCochain_singularCoboundary Ψ 0 α) ι
  have h₄ : ∀ t, (∀ s, r (s, t) = 1) → prismCochain Ψ 0 α (vertexAt t) = 0 := fun t ht => by
    rw [prismCochain_vertexAt]
    refine Eq.trans (congrArg (fun f => α (arc f)) (ContinuousMap.ext fun s => ?_)) (h.map_one p)
    exact Prod.ext rfl (ht s)
  have h₅ : singularCoboundary ℤ unitInterval ℤ 0 (prismCochain Ψ 0 α) ι = 0 := by
    have e₀ : (TopCat.toSSet.obj (TopCat.of unitInterval)).δ 0 ι = vertexAt 1 := δ_zero_ofPath _
    have e₁ : (TopCat.toSSet.obj (TopCat.of unitInterval)).δ 1 ι = vertexAt 0 := δ_one_ofPath _
    rw [singularCoboundary_zero_apply, e₀, e₁, h₄ 1 hr₁, h₄ 0 hr₀, sub_zero]
  have h₆ : ∀ s, singularCochainMap ℤ ℤ 1 (homotopySlice Ψ s) α ι =
      α (arc (homotopySlice Ψ s)) := fun s => by
    rw [singularCochainMap_apply]
    exact congrArg α ((map_arc _ _).trans (by rw [ContinuousMap.comp_id]))
  let r₀ : C(unitInterval, StrongUnitary H) := ⟨fun t => r (0, t), by fun_prop⟩
  let r₁ : C(unitInterval, StrongUnitary H) := ⟨fun t => r (1, t), by fun_prop⟩
  have hp₁ : p 1 = a (p 0, w) := by rw [← hp, ← hp, hΦ]
  have e₀ : homotopySlice Ψ 0 = (ContinuousMap.const _ (p 0)).prodMk r₀ := rfl
  have e₁ : homotopySlice Ψ 1 = (ContinuousMap.const _ (a (p 0, w))).prodMk r₁ :=
    ContinuousMap.ext fun t => Prod.ext hp₁ rfl
  have h₇ := h.monodromy ha (p 0) w (r₀ := r₀) (r₁ := r₁) ((hr₀ 0).trans (hr₁ 0).symm)
    ((hr₀ 1).trans (hr₁ 1).symm) N (ContinuousMap.ext hN)
  have h₈ : ∀ g : C(unitInterval, E),
      singularCochainMap ℤ ℤ 1 ((homotopySlice Φ 0).prodMk (.const _ w)) α (arc g) =
        α (arc (((homotopySlice Φ 0).comp g).prodMk (.const _ w))) := fun g =>
    congrArg α (map_arc _ _)
  have e₂ : (homotopySlice Φ 0).comp ℓ = a.comp ((ContinuousMap.const _ (p 0)).prodMk r₀) :=
    ContinuousMap.ext fun t => hr 0 t
  have e₃ : ((homotopySlice Φ 0).comp (.const unitInterval (ℓ 0))).prodMk (.const _ w) =
      ContinuousMap.const _ (p 0, w) := ContinuousMap.ext fun t => Prod.ext (hp 0) rfl
  rw [h.coboundary, map_sub] at h₃
  have h₉ : prismCochain Ψ 1 (singularCochainMap ℤ ℤ 2 a β) ι -
      prismCochain Ψ 1 (singularCochainMap ℤ ℤ 2 .fst β) ι =
        α (arc (homotopySlice Ψ 1)) - α (arc (homotopySlice Ψ 0)) := by
    rw [← h₆, ← h₆]
    refine h₃.trans ?_
    rw [Pi.sub_apply, Pi.sub_apply, h₅, sub_zero]
  rw [boundingCochain, Pi.sub_apply, Pi.sub_apply, h₈, h₈, h₁, h₂, e₂, e₃]
  rw [e₀, e₁] at h₉
  linarith

end Supplements.IsLiftingCochain
