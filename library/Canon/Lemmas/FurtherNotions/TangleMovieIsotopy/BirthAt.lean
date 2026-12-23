/-
The birth of a circle around any point of the plane, beside a link.
-/
import Canon.Lemmas.Knot.Cobordism.SpaceMap
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.GrownBirth

/-!
# The birth of a circle around a point

The cap that ends at the unit circle is moved by a translation of the plane.  So a round circle is
born around any point, and beside any link whose diagram leaves room there.

## Main definitions and results

* `FurtherNotions.toR3`: a point of the plane, at height `0`.
* `FurtherNotions.exists_circle_birth_at`: the round circle around a point, with the cap.
* `FurtherNotions.exists_birth_beside_at`: this cap beside a link.
-/

open BarNatan Diagram Knot Set
open scoped Manifold ContDiff

namespace FurtherNotions

/-- The point `c` of the plane, at height `0`. -/
noncomputable def toR3 (c : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) := !₂[c 0, c 1, 0]

/-- Projection to the plane is compatible with translations of the plane. -/
theorem vertProj_sub_flat (x : EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 2)) :
    vertProj (x - toR3 c) = vertProj x - c := by
  ext i
  fin_cases i <;> simp [vertProj, toR3]

/-- The translation of space by `v`. -/
noncomputable def translateSpace (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯
      EuclideanSpace ℝ (Fin 3) where
  toEquiv := Equiv.addRight v
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

/-- The round circle around `c`, which runs counterclockwise if `b` is true, with the cap that ends
there. -/
theorem exists_circle_birth_at (b : Bool) (c : EuclideanSpace ℝ (Fin 2)) :
    ∃ (K : Frame (OrientedTangleDiagram.circles 1 fun _ => b).toCode)
      (S : LinkCobordism (unlink 0) K.link), K.n = 1 ∧
        (∀ i θ, K.diagram i θ = c + !₂[Real.cos θ, if b then Real.sin θ else -Real.sin θ]) ∧
          ∀ p, p ∈ S.carrier ↔ IsLevel (capProfile p.2) (p.1 - toR3 c) := by
  obtain ⟨K, S, hn, hK, hS⟩ := exists_circle_birth b
  have h₀ (i θ) : K.link i θ 2 = 0 := by
    obtain ⟨ε, hε, h⟩ := S.top'
    have h' := ((h 1 (by linarith)).1 (K.link i θ)).2 (mem_iUnion.2 ⟨i, θ, rfl⟩)
    rw [hS] at h'
    exact h'.1
  obtain ⟨S', hS'⟩ := S.exists_spaceMap (translateSpace (toR3 c)) (L₀' := unlink 0)
    (L₁' := K.link.translate (toR3 c)) (fun i => i.elim0) fun _ _ => rfl
  have hD (i θ) : K.diagram i θ = vertProj (K.link i θ) := K.isProjectionOf.1 i θ
  obtain ⟨n, L, D, hP, co, pa, m, lo⟩ := K
  obtain rfl : n = 1 := hn
  have h₂ : ∀ i θ, L.translate (toR3 c) i θ 2 = 0 := fun i θ => by
    rw [Link.translate_apply]
    simpa [toR3] using h₀ i θ
  obtain ⟨co', pa', m'⟩ := PD.presents_of_numCrossings_eq_zero
    (OrientedTangleDiagram.circles 1 fun _ => b).toCode.1
    (OrientedTangleDiagram.circles 1 fun _ => b).toCode.2 _ rfl rfl
    (PlaneDiagram.crossings_ofLinkInjective (L.translate (toR3 c))
      (vertProj_deriv_ne_zero_of_flat _ h₂) (sameParam_of_vertProj_eq_of_flat _ h₂))
  refine ⟨⟨1, L.translate (toR3 c), _, PlaneDiagram.isProjectionOf_ofLinkInjective _ _ _, co', pa',
    m', (finCongr m'.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩, S', rfl, fun i θ => ?_,
    fun p => ?_⟩
  · have h : vertProj (L i θ + toR3 c) = c + vertProj (L i θ) := by
      ext k
      fin_cases k <;> simp [vertProj, toR3, add_comm]
    exact h.trans (congrArg (c + ·) ((hD i θ).symm.trans (hK i θ)))
  · rw [hS', hS]
    refine ⟨?_, fun h => ⟨(p.1 - toR3 c, p.2), h, Prod.ext (sub_add_cancel _ _) rfl⟩⟩
    rintro ⟨q, hq, rfl⟩
    show IsLevel (capProfile q.2) (q.1 + toR3 c - toR3 c)
    rwa [add_sub_cancel_right]

section Birth

variable {b : Bool} {P Q : OrientedTangleDiagram []} {r : Fin P.regions} (G : Grown b P Q r)
  {Z : Frame P.toCode} {K : Frame (OrientedTangleDiagram.circles 1 fun _ => b).toCode}
  (h : K.diagram.Apart Z.diagram) {S : LinkCobordism (unlink 0) K.link}
  {c : EuclideanSpace ℝ (Fin 2)}

/-- The cap does not meet a link that leaves room for it. -/
theorem avoidsLink_at (hS : ∀ p, p ∈ S.carrier ↔ IsLevel (capProfile p.2) (p.1 - toR3 c))
    (hZ : ∀ i θ, Z.diagram i θ ∉ Metric.closedBall c 2) : S.AvoidsLink Z.link := fun p hp hZp => by
  obtain ⟨i, θ, hθ⟩ := mem_iUnion.1 hZp
  refine hZ i θ ?_
  rw [Z.isProjectionOf.1, hθ, mem_closedBall_iff_norm, ← vertProj_sub_flat]
  exact mem_closedBall_zero_iff.1 (((hS p).1 hp).mem_vertCylinder (capProfile_le p.2))

/-- A circle is born beside a link, around a point. -/
theorem exists_birth_beside_at
    (hS : ∀ p, p ∈ S.carrier ↔ IsLevel (capProfile p.2) (p.1 - toR3 c))
    (hZ : ∀ i θ, Z.diagram i θ ∉ Metric.closedBall c 2) :
    ∃ E : LinkCobordism Z.link (K.beside G.codeUnion Z h).link,
      ∀ p, p ∈ E.carrier ↔ p.1 ∈ Z.link.carrier ∨ IsLevel (capProfile p.2) (p.1 - toR3 c) := by
  have ha := avoidsLink_at hS hZ
  have hcar : ∀ x, x ∈ ((unlink 0).append Z.link ha.disjoint_left).carrier ↔
      x ∈ Z.link.carrier := fun x => by
    rw [Link.carrier_append]
    exact or_iff_right (notMem_carrier_of_fin_zero _ x)
  let E₀ := S.beside Z.link ha
  refine ⟨⟨E₀.carrier, E₀.coframe, E₀.exists_chart', E₀.isCompact', ?_, E₀.top'⟩, fun p => ?_⟩
  · obtain ⟨ε, hε, hb⟩ := E₀.bottom'
    refine ⟨ε, hε, fun t ht => ⟨fun x => ((hb t ht).1 x).trans (hcar x), fun j s => ?_⟩⟩
    have h1 : ⇑((unlink 0).append Z.link ha.disjoint_left) (Fin.natAdd 0 j) = Z.link j :=
      funext fun s => Link.append_natAdd _ _ _ j s
    have h2 := (hb t ht).2 (Fin.natAdd 0 j) s
    rwa [h1] at h2
  · exact (or_congr (hS p) Iff.rfl).trans or_comm

end Birth

end FurtherNotions
