/-
The degree of an sl2 foam in space and the Euler characteristic of its thin part.
-/
import Canon.Lemmas.Checks.GlFoam.DegreeStrata
import Canon.Lemmas.FloerLinks.MovieDegree.TwoThicknesses

/-!
# The degree of an `sl_2` foam

The facets of an `sl_2` foam have thickness one or two.  Its degree is minus the Euler
characteristic of the surface that is left when those of thickness two are deleted, plus twice the
degrees of the decorations.

* `GlFoam.DecoratedFoam.degree_two`: the degree.
-/

open GlFoam Triangulation Checks.FoamDegree FloerLinks.Trace AlgebraicTopology

noncomputable section

namespace GlFoam

variable {α : Type} [DecidableEq α] {F : Foam α}

namespace Foam

variable (hθ : ∀ f, F.thickness f ≤ 2)
include hθ

/-- Along a binding a facet of thickness two and two of thickness one join. -/
theorem labels_of_thick {p : F.Side} (hp : IsThick F.vertex F.prev p) :
    label p = 2 ∧ label (F.prev p) = 1 ∧ label (F.prev (F.prev p)) = 1 := by
  have h₁ : label p = label (F.prev p) + label (F.prev (F.prev p)) := F.flow p hp
  have h₂ : label p ≤ 2 := hθ _
  have h₃ := label_pos (F.prev p)
  have h₄ := label_pos (F.prev (F.prev p))
  omega

/-- The weight `T (2 - T)` of a facet of thickness `T` is one if `T` is one, and zero otherwise. -/
theorem topProduct_two (s : F.Side) : topProduct 2 (label s) = if label s = 1 then 1 else 0 := by
  have h₁ : label s ≤ 2 := hθ _
  have h₂ := label_pos s
  obtain h | h : label s = 1 ∨ label s = 2 := by omega
  all_goals simp [topProduct, h]

open Classical in
/-- An edge has weight one if a triangle of thickness one lies along it, and zero otherwise. -/
theorem edgeWeight_two (s : F.Side) : F.edgeWeight 2 (edge F.vertex s) =
    if ∃ s', edge F.vertex s' = edge F.vertex s ∧ label s' = 1 then 1 else 0 := by
  by_cases hs : IsBinding F.vertex s
  · obtain ⟨p, hp, e⟩ := exists_thick_along hs (Sym2.mem_mk_left _ _)
    have hpT := (mem_thickAt.1 hp).2
    obtain ⟨h₂, h₁, h₁'⟩ := labels_of_thick hθ hpT
    rw [if_pos ⟨F.prev p, (edge_prev hpT.1).trans e.symm, h₁⟩, e, edgeWeight_of_thick 2 hpT,
      thinProduct_eq (.inl ⟨h₁, h₁'⟩), h₂]
    rfl
  · have h : ∀ s', edge F.vertex s' = edge F.vertex s → label s' = label s := fun s' e => by
      by_cases hr : Triangulation.IsRegular F.vertex s
      · exact congrArg F.thickness (facet_eq_of_regular hr e)
      · rw [eq_of_isBoundary ((binding_or_boundary hr).resolve_left hs) e]
    rw [edgeWeight_of_not_isBinding 2 hs, topProduct_two hθ]
    exact if_congr ⟨fun h' => ⟨s, rfl, h'⟩, fun ⟨s', e, h'⟩ => (h s' e).symm.trans h'⟩ rfl rfl

open Classical in
/-- A vertex has weight one if it belongs to a triangle of thickness one, and zero otherwise. -/
theorem vertexWeight_two {v : α} {c : F.Side} (hc : tail F.vertex c = v) : F.vertexWeight 2 v =
    if ∃ s : F.Side, tail F.vertex s = v ∧ label s = 1 then 1 else 0 := by
  rcases (F.thickAt v).eq_empty_or_nonempty with hT | ⟨p, hp⟩
  · have h : ∀ s : F.Side, tail F.vertex s = v → label s = label c := fun s hs => by
      by_cases hv : IsInner F v
      · subst hc
        exact congrArg F.thickness (facet_eq_of_surfacePoint
          (surfacePoint_eq_of_regular (isPlain_of_thickAt hv hT) hs rfl))
      · obtain ⟨x, -, -, -, -, hx⟩ := exists_rimAt_eq_pair hv hT
        exact (hx s hs).trans (hx c hc).symm
    rw [vertexWeight_eq 2 hc fun s hs => (h s hs).le, hT, Finset.sum_empty, Int.zero_ediv,
      add_zero, topProduct_two hθ]
    exact if_congr ⟨fun h' => ⟨c, hc, h'⟩, fun ⟨s, e, h'⟩ => (h s e).symm.trans h'⟩ rfl rfl
  · obtain ⟨hpv, hpT⟩ := mem_thickAt.1 hp
    obtain ⟨h₂, h₁, h₁'⟩ := labels_of_thick hθ hpT
    obtain ⟨k, hk⟩ := mem_starTriangles.1 (mem_starTriangles_of_mem_edge hpv)
    obtain ⟨k', hk'⟩ := mem_starTriangles.1
      (mem_starTriangles_of_mem_edge ((edge_prev hpT.1).symm ▸ hpv))
    have hcard : (F.thickAt v).card = 1 ∨ (F.thickAt v).card = 2 := by
      have h₀ := Finset.card_pos.2 ⟨p, hp⟩
      by_cases hv : IsInner F v
      · refine (card_thickAt_of_isInner hv).elim (fun h => by omega) fun h => h.symm.elim
          (fun h => ?_) .inr
        obtain ⟨a, b, c, s₁, s₂, s₃, s₄, hset, ha, hb, -⟩ := exists_hasLabels hv h
        have hs := fun s hs => labels_of_thick hθ (mem_thickAt.1 (show s ∈ F.thickAt v by
          rw [hset]; exact hs)).2
        obtain ⟨-, h₃, h₄⟩ := hs s₁ (by simp)
        obtain ⟨-, h₅, h₆⟩ := hs s₂ (by simp)
        unfold HasThins at ha hb
        omega
      · have := card_thickAt_le_one hv
        omega
    rw [if_pos ⟨((F.prev p).1, k'), hk', h₁⟩, vertexWeight_eq 2 (c := (p.1, k)) hk
      fun s _ => (hθ _).trans h₂.ge, Finset.sum_congr rfl fun s hs => thinProduct_eq
        (.inl (labels_of_thick hθ (mem_thickAt.1 hs).2).2),
      show label ((p.1, k) : F.Side) = 2 from h₂]
    rcases hcard with h | h <;> simp [h, topProduct]

end Foam

/-- **The degree of an `sl_2` foam in space** is minus the Euler characteristic of the surface that
is left when the facets of thickness two are deleted, plus twice the degrees of the decorations. -/
theorem DecoratedFoam.degree_two (F : DecoratedFoam Space) (hF : F.IsEmbedded id)
    (hθ : ∀ f, F.thickness f ≤ 2) :
    F.degree 2 = -eulerCharacteristic
        ↥(⋃ (t) (_ : F.thickness (F.facet t) = 1), convexHull ℝ (Set.range (F.vertex t))) +
      ∑ᶠ f : Facet F.vertex, 2 * ((F.decoration f).1.totalDegree : ℤ) := by
  classical
  have h := IsSpatial.of_isEmbedded hF
  refine congrArg (· + _) ?_
  have e : ∑ s ∈ trianglesFaces F.vertex Finset.univ,
      (-1 : ℤ) ^ (s.card + 1) * (if s ∈ thicknessFaces F.toFoam 1 then 1 else 0) =
        ∑ s ∈ thicknessFaces F.toFoam 1, (-1 : ℤ) ^ (s.card + 1) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 fun s hs => ?_]
    obtain ⟨hne, t, -, ht⟩ := mem_trianglesFaces.1 hs
    exact mem_trianglesFaces.2 ⟨hne, t, Finset.mem_univ _, ht⟩
  refine (degree_eq_neg_sum h 2 (fun v hv => ?_) (fun s => ?_) fun t => ?_).trans
    (congrArg Neg.neg (e.trans (hasFiniteEuler_thicknessSet h).eq.symm))
  · obtain ⟨c, hc⟩ := mem_points.1 hv
    rw [Foam.vertexWeight_two hθ hc]
    refine if_congr (Iff.trans ?_ singleton_mem_thicknessFaces.symm) rfl rfl
    exact ⟨fun ⟨s, hs, h'⟩ => ⟨s.1, h', s.2, hs⟩, fun ⟨t, h', k, hk⟩ => ⟨(t, k), hk, h'⟩⟩
  · rw [Foam.edgeWeight_two hθ]
    refine if_congr (Iff.trans ?_ (edge_mem_thicknessFaces s).symm) rfl rfl
    exact exists_congr fun s' => and_congr_left' Foam.mem_sidesAlong.symm
  · rw [topWeight_eq 2 (Finset.mem_singleton_self t) (by simp)]
    refine (Foam.topProduct_two hθ (t, 0)).trans (if_congr ?_ rfl rfl)
    exact (triangle_mem_thicknessFaces h t).symm

end GlFoam
