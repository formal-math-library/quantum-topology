/-
Tangles that lie on links.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Levels
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Exterior.Points

/-!
# Tangles that lie on links

The components of a tangle that is closed to a link lie on the components of the link, with
increasing changes of parameter.

## Main definitions

* `FurtherTheorems.TangleCobordism.LiesOn`: over a region of the plane a link is a tangle.

## Main results

* `FurtherTheorems.TangleCobordism.liesOn_closeLink`
-/

open Set
open scoped Manifold ContDiff

namespace FurtherTheorems.TangleCobordism

open TangleB (proj toDiagramSpace familyDomain)

variable {k l k₀ l₀ n : ℕ} {T₀ : TangleB k₀ l₀} {T : TangleB k l} {a b : Fin k ≃ Fin k₀}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {κ : Fin k ⊕ Fin l → Fin n} {P : Fin k ⊕ Fin l → ℝ → ℝ} {U : Set (ℝ × ℝ)}

/-- The tangle `T` lies on the link `L`: the point with the parameter `s` of the component `y` is
the point with the parameter `P y s` of the component `κ y` of the link.  Over the region `U` of the
plane the link has no other points. -/
structure LiesOn (T : TangleB k l)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (κ : Fin k ⊕ Fin l → Fin n) (P : Fin k ⊕ Fin l → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop where
  strictMono : ∀ y, StrictMono (P y)
  surjective : ∀ y, Function.Surjective (P y)
  apply_eq : ∀ y, ∀ s ∈ familyDomain y, L (κ y) (P y s) = toDiagramSpace (T.curve y s)
  mem_carrier : ∀ p, toDiagramSpace p ∈ L.carrier → proj p ∈ U → p ∈ T.carrier
  mem_domain : ∀ y s, proj (T.curve y s) ∈ U → s ∈ familyDomain y

/-- The component of the link on which a component of the tangle lies. -/
noncomputable def closedComp (a b : Fin k ≃ Fin k₀) (e : Fin n ≃ Fin (numCyc (closePerm l l₀ a b)))
    (y : Fin k ⊕ Fin l) : Fin n :=
  e.symm (cyc (closePerm l l₀ a b) (Sum.inl y))

/-- The parameter on the link of a point of the tangle. -/
noncomputable def closedPar (a b : Fin k ≃ Fin k₀) (e : Fin n ≃ Fin (numCyc (closePerm l l₀ a b)))
    (φ : Fin n → ℝ → ℝ) (y : Fin k ⊕ Fin l) (s : ℝ) : ℝ :=
  Function.invFun (φ (closedComp a b e y)) (par (closePerm l l₀ a b) (Sum.inl y) (innerTime y s))

/-- **A tangle lies on every link that runs like the closed tangle.** -/
theorem liesOn_closeLink (h₀ : HasRays T₀) (h : HasRays T) (hab : EndsAgree T₀ T a b)
    {e : Fin n ≃ Fin (numCyc (closePerm l l₀ a b))} {φ : Fin n → ℝ → ℝ}
    (hL : RunsLike L (closeLink h₀ h hab) e φ) :
    LiesOn T L (closedComp a b e) (closedPar a b e φ) (Ioo 0 T₀.width ×ˢ Ioo 0 T₀.height) := by
  have hφ := fun y => (hL.isCircleReparam (closedComp a b e y)).invFun
  have hp : ∀ y : Fin k ⊕ Fin l, StrictMono (fun s => par (closePerm l l₀ a b) (Sum.inl y)
      (innerTime y s)) ∧ Function.Surjective fun s => par (closePerm l l₀ a b) (Sum.inl y)
      (innerTime y s) := by
    intro y
    have h1 : (0 : ℝ) < len (closePerm l l₀ a b) (cyc _ (Sum.inl y)) := Nat.cast_pos.2 (len_pos _ _)
    have h2 := Real.two_pi_pos
    have h3 : StrictMono (innerTime (k := k) (l := l) y) ∧ Function.Surjective (innerTime y) := by
      rcases y with i | j
      · exact ⟨fun s t hst => by simp only [innerTime]; linarith,
          fun u => ⟨3 * u - 1, by simp only [innerTime]; ring⟩⟩
      · exact ⟨strictMono_id, Function.surjective_id⟩
    have h4 : StrictMono (par (closePerm l l₀ a b) (Sum.inl y)) := fun s t hst => by
      rw [par, par]
      gcongr
    refine ⟨h4.comp h3.1, Function.Surjective.comp (g := par (closePerm l l₀ a b) (Sum.inl y))
      (fun u => ⟨len (closePerm l l₀ a b) (cyc _ (Sum.inl y)) * u / (2 * Real.pi) -
        idx (closePerm l l₀ a b) (Sum.inl y), ?_⟩) h3.2⟩
    rw [par]
    field_simp
    ring
  refine ⟨fun y => (hφ y).strictMono.comp (hp y).1, fun y => (hφ y).surjective.comp (hp y).2,
    fun y s hs => ?_, fun p h1 h2 => ?_, fun y s hs => ?_⟩
  · rw [hL.apply_eq, closedPar, (hL.isCircleReparam _).apply_invFun, closedComp,
      Equiv.apply_symm_apply]
    obtain ⟨u, hu, h1, h2⟩ := exists_innerPoint_eq l₀ a b hs
    rw [Diagram.PlaneDiagram.link_apply_eq_of_sameParam _ (circlePoint_eq_iff.1 h1), closeLink,
      glueLink_par_of_mem _ _ hu, closePiece, boxPiece_inl, T.curve_eq_of_sameParam h2]
  · rw [hL.carrier_eq, carrier_closeLink, TangleB.toDiagramSpace_injective.mem_set_image] at h1
    refine h1.resolve_right fun h3 => ?_
    rcases exterior_notMem h₀ h3 h2.1.1.le with h4 | h4
    · exact absurd h2.2.1 h4.not_gt
    · exact absurd h2.2.2 h4.not_gt
  · rcases y with i | j
    · by_contra hs'
      obtain ⟨t, ht, d, hd, -, e'⟩ := h.exists_rayPoint i hs'
      have h1 : (proj (T.curve (Sum.inl i) s)).2 = (rayPoint (T.arc i t) d).2.2 :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e'
      have h2 := hs.2
      rw [h1, ← hab.height] at h2
      rcases rayPoint_height T.height_pos (height_of_mem T i ht) d with h3 | h3 <;> rw [h3] at h2
      · linarith [h2.1]
      · linarith [h2.2]
    · exact mem_univ _

end FurtherTheorems.TangleCobordism
