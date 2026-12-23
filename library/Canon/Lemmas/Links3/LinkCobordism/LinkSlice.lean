/-
Regular projections of those time slices of a link cobordism that are links.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneDet
import Canon.Lemmas.Links3.Knot.CobordismTangent
import Canon.Published3.LinkCobordism.RegularSlice

/-!
# Time slices that are links

If the slice of a link cobordism at some time is a link, and the surface is nowhere horizontal along
it, then the tangent lines, the transverse crossings and the regular projections of the slice are
those of the link.

## Main results

* `Published3.LinkCobordism.isTransverseCrossing_link_iff`: transverse crossings in terms of the
  velocities of the projected link.
* `Published3.LinkCobordism.hasRegularProjectionOver_link_iff`: regular projections over a region in
  terms of the projected link.
* `Published3.LinkCobordism.exists_ne_zero_of_family`: a surface is nowhere horizontal where its
  slices are a smooth family of curves.
-/

namespace Published3.LinkCobordism

open scoped Manifold ContDiff
open Set

variable {n₀ n₁ n : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {S : Knot.LinkCobordism L₀ L₁} {t : ℝ}

/-- The tangent lines of a slice that is a link are spanned by the velocity of the link. -/
theorem mem_sliceTangent_link_iff (h : timeSlice S t = L.carrier)
    (hS : ∀ x ∈ L.carrier, ∃ w ∈ tangentConeAt ℝ S.carrier (x, t), w.2 ≠ 0) (i : Fin n) (s : ℝ)
    {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ sliceTangent S t (L i s) ↔ ∃ a : ℝ, v = a • deriv (L i) s :=
  mk_zero_mem_tangentConeAt_iff S (Set.ext_iff.1 h) i s (hS _ (mem_iUnion.2 ⟨i, s, rfl⟩))

/-- The transverse crossings of a slice that is a link, in terms of the velocities of the projected
link. -/
theorem isTransverseCrossing_link_iff (h : timeSlice S t = L.carrier)
    (hS : ∀ x ∈ L.carrier, ∃ w ∈ tangentConeAt ℝ S.carrier (x, t), w.2 ≠ 0) {i j : Fin n}
    {s u : ℝ} :
    IsTransverseCrossing S t (L i s) (L j u) ↔ L i s ≠ L j u ∧
      Diagram.vertProj (L i s) = Diagram.vertProj (L j u) ∧
      LinearIndependent ℝ ![deriv (fun r => Diagram.vertProj (L i r)) s,
        deriv (fun r => Diagram.vertProj (L j r)) u] := by
  have hd : ∀ i s, deriv (fun r => Diagram.vertProj (L i r)) s = Diagram.vertProj (deriv (L i) s) :=
    fun i s => Diagram.deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) s)
  rw [hd, hd]
  constructor
  · rintro ⟨-, -, hne, hp, hl⟩
    exact ⟨hne, hp, hl _ ((mem_sliceTangent_link_iff h hS i s).2 ⟨1, (one_smul ℝ _).symm⟩) _
      ((mem_sliceTangent_link_iff h hS j u).2 ⟨1, (one_smul ℝ _).symm⟩) (L.deriv_ne_zero i s)
      (L.deriv_ne_zero j u)⟩
  · rintro ⟨hne, hp, hl⟩
    refine ⟨h.symm ▸ mem_iUnion.2 ⟨i, s, rfl⟩, h.symm ▸ mem_iUnion.2 ⟨j, u, rfl⟩, hne, hp, ?_⟩
    intro v hv w hw hv0 hw0
    obtain ⟨a, rfl⟩ := (mem_sliceTangent_link_iff h hS i s).1 hv
    obtain ⟨b, rfl⟩ := (mem_sliceTangent_link_iff h hS j u).1 hw
    have ha : a ≠ 0 := fun ha => hv0 (by rw [ha, zero_smul])
    have hb : b ≠ 0 := fun hb => hw0 (by rw [hb, zero_smul])
    have hs : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
        Diagram.vertProj (c • x) = c • Diagram.vertProj x := fun c x =>
      Diagram.vertProjL.map_smul c x
    rw [LinearIndependent.pair_iff] at hl ⊢
    intro c d hcd
    rw [hs, hs, smul_smul, smul_smul] at hcd
    have := hl _ _ hcd
    exact ⟨(mul_eq_zero.1 this.1).resolve_right ha, (mul_eq_zero.1 this.2).resolve_right hb⟩

/-- Different points of a link are the values at different points of the circles. -/
theorem apply_ne_apply_iff {i j : Fin n} {s u : ℝ} :
    L i s ≠ L j u ↔ ¬ Diagram.SameParam i j s u :=
  not_congr ⟨fun h => L.injective h, Diagram.PlaneDiagram.link_apply_eq_of_sameParam L⟩

/-- **Regular projections of a slice that is a link**: over the region `U` the projected link is
immersed, its double points are transversal, and it has no triple points. -/
theorem hasRegularProjectionOver_link_iff (h : timeSlice S t = L.carrier)
    (hS : ∀ x ∈ L.carrier, ∃ w ∈ tangentConeAt ℝ S.carrier (x, t), w.2 ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin 2))} :
    HasRegularProjectionOver S t U ↔
      (∀ i s, Diagram.vertProj (L i s) ∈ U → deriv (fun r => Diagram.vertProj (L i r)) s ≠ 0) ∧
      (∀ i j s u, Diagram.vertProj (L i s) = Diagram.vertProj (L j u) →
        Diagram.vertProj (L i s) ∈ U → ¬ Diagram.SameParam i j s u →
        Diagram.planeDet (deriv (fun r => Diagram.vertProj (L i r)) s)
          (deriv (fun r => Diagram.vertProj (L j r)) u) ≠ 0) ∧
      ∀ i j k s u v, Diagram.vertProj (L i s) = Diagram.vertProj (L j u) →
        Diagram.vertProj (L j u) = Diagram.vertProj (L k v) → Diagram.vertProj (L i s) ∈ U →
        Diagram.SameParam i j s u ∨ Diagram.SameParam j k u v ∨ Diagram.SameParam i k s v := by
  have hd : ∀ i s, deriv (fun r => Diagram.vertProj (L i r)) s = Diagram.vertProj (deriv (L i) s) :=
    fun i s => Diagram.deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) s)
  have hmem : ∀ i s, L i s ∈ timeSlice S t := fun i s => h.symm ▸ mem_iUnion.2 ⟨i, s, rfl⟩
  constructor
  · intro hr
    refine ⟨fun i s hU => ?_, fun i j s u hp hU hne => ?_, fun i j k s u v hp hp' hU => ?_⟩
    · rw [hd]
      exact hr.vertProj_ne_zero _ (hmem i s) hU _
        ((mem_sliceTangent_link_iff h hS i s).2 ⟨1, (one_smul ℝ _).symm⟩) (L.deriv_ne_zero i s)
    · exact Diagram.planeDet_ne_zero_of_linearIndependent ((isTransverseCrossing_link_iff h hS).1
        (hr.isTransverseCrossing _ (hmem i s) _ (hmem j u) (apply_ne_apply_iff.2 hne) hp hU)).2.2
    · by_contra hcon
      rw [not_or, not_or, ← apply_ne_apply_iff (L := L), ← apply_ne_apply_iff (L := L),
        ← apply_ne_apply_iff (L := L)] at hcon
      obtain ⟨h12, h23, h13⟩ := hcon
      have h5 : ({L i s, L j u, L k v} : Set (EuclideanSpace ℝ (Fin 3))) ⊆
          {x ∈ timeSlice S t | Diagram.vertProj x = Diagram.vertProj (L i s)} := by
        rintro x (rfl | rfl | rfl)
        · exact ⟨hmem _ _, rfl⟩
        · exact ⟨hmem _ _, hp.symm⟩
        · exact ⟨hmem _ _, (hp.trans hp').symm⟩
      have h6 := (Set.encard_le_encard h5).trans (hr.encard_le_two _ hU)
      rw [Set.encard_insert_of_notMem (by simp [h12, h13]), Set.encard_pair h23] at h6
      exact absurd h6 (by decide)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x hx _ => hS x (h ▸ hx), fun x hx hU v hv hv0 => ?_,
      fun x hx y hy hne hp hU => ?_, fun p hp => ?_⟩
    · rw [h] at hx
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨a, rfl⟩ := (mem_sliceTangent_link_iff h hS i s).1 hv
      have ha : a ≠ 0 := fun ha => hv0 (by rw [ha, zero_smul])
      have hs : Diagram.vertProj (a • deriv (L i) s) = a • Diagram.vertProj (deriv (L i) s) :=
        Diagram.vertProjL.map_smul a _
      rw [hs, ← hd]
      exact smul_ne_zero ha (h1 i s hU)
    · rw [h] at hx hy
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hy
      exact (isTransverseCrossing_link_iff h hS).2 ⟨hne, hp,
        Diagram.linearIndependent_of_planeDet_ne_zero (h2 i j s u hp hU (apply_ne_apply_iff.1 hne))⟩
    · by_contra hcon
      obtain ⟨T, hT, hT3⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 hcon))
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.1 (hT3.trans (by norm_num))
      have hx := hT (Or.inl rfl)
      have hy := hT (Or.inr (Or.inl rfl))
      have hz := hT (Or.inr (Or.inr rfl))
      have hx1 := hx.1
      have hy1 := hy.1
      have hz1 := hz.1
      rw [h] at hx1 hy1 hz1
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx1
      obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hy1
      obtain ⟨k, v, rfl⟩ := mem_iUnion.1 hz1
      rcases h3 i j k s u v (hx.2.trans hy.2.symm) (hy.2.trans hz.2.symm) (hx.2.symm ▸ hp) with
        h4 | h4 | h4
      exacts [apply_ne_apply_iff.1 hxy h4, apply_ne_apply_iff.1 hyz h4, apply_ne_apply_iff.1 hxz h4]

/-- Where its slices are a smooth family of curves, a surface is nowhere horizontal. -/
theorem exists_ne_zero_of_family {a b : ℝ} (hab : a < b) {c : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, c u s ∈ timeSlice S (a + u * (b - a))) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    ∃ w ∈ tangentConeAt ℝ S.carrier (c u s, a + u * (b - a)), w.2 ≠ 0 := by
  have hγ : HasDerivAt (fun u => (c u s, a + u * (b - a)))
      (deriv (fun u => c u s) u, b - a) u := by
    refine HasDerivAt.prodMk ?_ ?_
    · exact ((hc.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) u).hasDerivAt
    · simpa using ((hasDerivAt_id u).mul_const (b - a)).const_add a
  refine ⟨(deriv (fun u => c u s) u, b - a), ?_, (sub_pos.2 hab).ne'⟩
  have h3 := (hγ.hasFDerivAt.hasFDerivWithinAt (s := Ioo 0 1)).mapsTo_tangent_cone
    (show (1 : ℝ) ∈ tangentConeAt ℝ (Ioo 0 1) u by
      rw [tangentConeAt_of_mem_nhds (isOpen_Ioo.mem_nhds hu)]
      exact mem_univ _)
  refine tangentConeAt_mono (s := (fun u => (c u s, a + u * (b - a))) '' Ioo 0 1) ?_
    (by simpa using h3)
  rintro _ ⟨r, hr, rfl⟩
  exact h r ⟨hr.1.le, hr.2.le⟩ s

end Published3.LinkCobordism
