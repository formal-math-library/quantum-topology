/-
Two drawings on the projection of one link.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Mathlib.Analysis.Convex.Segment

/-!
# Two drawings of one link

A drawn diagram placed on the projection of a link has its crossings over the double points of the
projection, one over each.  So two diagrams placed on the projection of one link differ by an
isotopy of the plane and a renumbering of their crossings.

* `FoamCat.Placement.exists_renumbering`: the isotopy and the renumbering.
-/

noncomputable section

namespace FoamCat.Placement

open GlFoam Set
open scoped Manifold ContDiff

variable {n : ℕ} {D D' : DrawnDiagram}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- A point where the two segments of a crossing meet. -/
def IsCrossPoint (D : DrawnDiagram) (c : Fin D.numCrossings) (p : ℝ × ℝ) : Prop :=
  p ∈ segment ℝ (D.tail (D.overEdge c)) (D.head (D.overEdge c)) ∧
    p ∈ segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c))

/-- Every crossing has a point where its segments meet, inside both. -/
theorem exists_crossPoint (c : Fin D.numCrossings) :
    ∃ p, IsCrossPoint D c p ∧ p ≠ D.tail (D.overEdge c) ∧ p ≠ D.head (D.overEdge c) ∧
      p ≠ D.tail (D.underEdge c) ∧ p ≠ D.head (D.underEdge c) := by
  obtain ⟨p, hp, hp'⟩ := (D.crosses c).2
  refine ⟨p, ⟨openSegment_subset_segment ℝ _ _ hp, openSegment_subset_segment ℝ _ _ hp'⟩,
    ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact D.tail_ne_head _ (left_mem_openSegment_iff.1 hp)
  · exact D.tail_ne_head _ (right_mem_openSegment_iff.1 hp)
  · exact D.tail_ne_head _ (left_mem_openSegment_iff.1 hp')
  · exact D.tail_ne_head _ (right_mem_openSegment_iff.1 hp')

/-- The two segments of a crossing are lines that are not parallel, so they meet once. -/
theorem crossPoint_unique {c : Fin D.numCrossings} {p q : ℝ × ℝ} (hp : IsCrossPoint D c p)
    (hq : IsCrossPoint D c q) : p = q := by
  obtain ⟨hp₁, hp₂⟩ := hp
  obtain ⟨hq₁, hq₂⟩ := hq
  rw [segment_eq_image'] at hp₁ hp₂ hq₁ hq₂
  obtain ⟨a, -, ha⟩ := hp₁
  obtain ⟨a', -, ha'⟩ := hp₂
  obtain ⟨b, -, hb⟩ := hq₁
  obtain ⟨b', -, hb'⟩ := hq₂
  have hd := (D.crosses c).1
  generalize D.head (D.overEdge c) - D.tail (D.overEdge c) = u at *
  generalize D.head (D.underEdge c) - D.tail (D.underEdge c) = v at *
  subst ha
  have e₁ := ha'.trans (rfl : _ = D.tail (D.overEdge c) + a • u)
  have e₂ := hb'.trans hb.symm
  have f₁ := congrArg Prod.fst e₁
  have f₂ := congrArg Prod.snd e₁
  have g₁ := congrArg Prod.fst e₂
  have g₂ := congrArg Prod.snd e₂
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    at f₁ f₂ g₁ g₂
  have hab : (a - b) * det2 u v = 0 := by
    simp only [det2]
    linear_combination (-v.2) * f₁ + v.1 * f₂ + v.2 * g₁ - v.1 * g₂
  obtain rfl : a = b := sub_eq_zero.1 ((mul_eq_zero.1 hab).resolve_right hd)
  exact hb

/-- Different crossings have different points. -/
theorem crossPoint_injective {c c' : Fin D.numCrossings} {p : ℝ × ℝ} (hp : IsCrossPoint D c p)
    (hp' : IsCrossPoint D c' p) : c = c' := by
  by_contra hne
  obtain ⟨q, hq, hq₁, hq₂, hq₃, hq₄⟩ := exists_crossPoint c
  obtain rfl := crossPoint_unique hp hq
  have hmem : ∀ (d : Fin D.numCrossings), IsCrossPoint D d p →
      p ∈ convexHull ℝ ({D.tail (D.overEdge d), D.head (D.overEdge d), D.tail (D.underEdge d),
        D.head (D.underEdge d)} : Set (ℝ × ℝ)) := fun d hd =>
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_insert _ _))
      (subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_insert _ _))) hd.1
  rcases (D.quad_quad c c' hne ⟨hmem c hp, hmem c' hp'⟩).1 with e | e | e | e
  exacts [hq₁ e, hq₂ e, hq₃ e, hq₄ e]

/-- The points at which a diagram placed on a link crosses lie over the double points. -/
theorem isDouble_crossPoint (hD : Draws D L h) {c : Fin D.numCrossings} {p : ℝ × ℝ}
    (hp : IsCrossPoint D c p) :
    ∃ x ∈ L.carrier, ∃ y ∈ L.carrier, x ≠ y ∧ planeProj x = h p ∧ planeProj y = h p := by
  obtain ⟨-, -, comp, u, hu, -, -, hover⟩ := hD
  obtain ⟨hp₁, hp₂⟩ := hp
  rw [segment_eq_image_lineMap] at hp₁ hp₂
  obtain ⟨s, hs, rfl⟩ := hp₁
  obtain ⟨s', hs', e⟩ := hp₂
  refine ⟨_, mem_iUnion.2 ⟨comp (D.overEdge c), u (D.overEdge c) s, rfl⟩,
    _, mem_iUnion.2 ⟨comp (D.underEdge c), u (D.underEdge c) s', rfl⟩, fun heq => ?_,
    (hu _).2.2 s hs, ((hu _).2.2 s' hs').trans (congrArg h e)⟩
  exact (hover c s hs s' hs' e.symm).ne' (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq)

/-- Over every double point of the projection the placed diagram has a crossing. -/
theorem exists_crossPoint_of_double (hD : Draws D L h) {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hxy : x ≠ y) (e : planeProj x = planeProj y) :
    ∃ c, IsCrossPoint D c (h.symm (planeProj x)) := by
  obtain ⟨-, -, comp, u, hu, hjoin, hall, -⟩ := hD
  obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨j, φ, rfl⟩ := mem_iUnion.1 hy
  obtain ⟨f, s, hs, hxe⟩ := hall i θ
  obtain ⟨g, t, ht, hye⟩ := hall j φ
  rw [hxe, hye] at hxy e
  rw [hxe, (hu f).2.2 s hs, Homeomorph.symm_apply_apply]
  rw [(hu f).2.2 s hs, (hu g).2.2 t ht] at e
  have ep := h.injective e
  set p := AffineMap.lineMap (k := ℝ) (D.tail f) (D.head f) s with hpdef
  have hpf : p ∈ segment ℝ (D.tail f) (D.head f) := by
    rw [segment_eq_image_lineMap]; exact ⟨s, hs, rfl⟩
  have hpg : p ∈ segment ℝ (D.tail g) (D.head g) := by
    rw [segment_eq_image_lineMap, ep]; exact ⟨t, ht, rfl⟩
  have hfg : f ≠ g := by
    rintro rfl
    exact hxy (by rw [(AffineMap.lineMap_injective ℝ (D.tail_ne_head f)) ep])
  by_contra hno
  push Not at hno
  have hnc : ∀ c, ¬(D.overEdge c = f ∧ D.underEdge c = g) ∧
      ¬(D.overEdge c = g ∧ D.underEdge c = f) := fun c =>
    ⟨fun ⟨ef, eg⟩ => hno c ⟨ef ▸ hpf, eg ▸ hpg⟩, fun ⟨eg, ef⟩ => hno c ⟨eg ▸ hpg, ef ▸ hpf⟩⟩
  obtain ⟨hf, hg⟩ := D.meet f g hfg hnc ⟨hpf, hpg⟩
  have key : ∀ (e : Fin D.numEdges) (r : ℝ), AffineMap.lineMap (D.tail e) (D.head e) r = p →
      (p = D.tail e → r = 0) ∧ (p = D.head e → r = 1) := fun e r hr =>
    ⟨fun h0 => AffineMap.lineMap_injective ℝ (D.tail_ne_head e)
        (hr.trans (h0.trans (AffineMap.lineMap_apply_zero _ _).symm)),
      fun h1 => AffineMap.lineMap_injective ℝ (D.tail_ne_head e)
        (hr.trans (h1.trans (AffineMap.lineMap_apply_one _ _).symm))⟩
  rcases hf with hf | hf <;> rcases hg with hg | hg
  · obtain ⟨q, hq, -⟩ := D.existsUnique_prev f
    exact hfg ((D.existsUnique_next q).unique hq.symm ((hg.symm.trans hf).trans hq.symm))
  · obtain rfl := (key f s rfl).1 hf
    obtain rfl := (key g t ep.symm).2 hg
    exact hxy (hjoin g f (hf.symm.trans hg))
  · obtain rfl := (key f s rfl).2 hf
    obtain rfl := (key g t ep.symm).1 hg
    exact hxy (hjoin f g (hg.symm.trans hf)).symm
  · obtain ⟨q, hq, -⟩ := D.existsUnique_next f
    exact hfg ((D.existsUnique_prev q).unique hq.symm ((hg.symm.trans hf).trans hq.symm))

/-- The placed diagram covers exactly the projection of the link. -/
theorem image_support (hD : Draws D L h) : h '' diagramSupport D = planeProj '' L.carrier := by
  obtain ⟨-, -, comp, u, hu, -, hall, -⟩ := hD
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨e, he⟩ := mem_iUnion.1 hx
    rw [segment_eq_image_lineMap] at he
    obtain ⟨s, hs, rfl⟩ := he
    exact ⟨_, mem_iUnion.2 ⟨comp e, u e s, rfl⟩, (hu e).2.2 s hs⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨e, s, hs, he⟩ := hall i θ
    refine ⟨_, mem_iUnion.2 ⟨e, ?_⟩, (((hu e).2.2 s hs).symm).trans (congrArg _ he.symm)⟩
    rw [segment_eq_image_lineMap]
    exact ⟨s, hs, rfl⟩

/-- **Two diagrams placed on the projection of one link** are carried to one another by an isotopy
of the plane that takes crossings to crossings, one to one. -/
theorem exists_renumbering (hD : Draws D L h) (hD' : Draws D' L h') :
    ∃ (ψ : PlaneIsotopy) (σ : Fin D.numCrossings ≃ Fin D'.numCrossings),
      (∀ x, h' (ψ.toFun 1 x) = h x) ∧
      ψ.toFun 1 '' diagramSupport D = diagramSupport D' ∧
      ∀ c p, IsCrossPoint D c p → IsCrossPoint D' (σ c) (ψ.toFun 1 p) := by
  obtain ⟨φ, hφ⟩ := hD.1
  obtain ⟨φ', hφ'⟩ := hD'.1
  let ψ : PlaneIsotopy := ⟨fun t => ((φ.toFun t).trans (φ'.toFun (1 - t))).trans h'.symm,
    by
      show Continuous fun p : ℝ × (ℝ × ℝ) => h'.symm (φ'.1 (1 - p.1) (φ.1 p.1 p.2))
      exact h'.symm.continuous.comp
        (φ'.2.1.comp (((continuous_const (y := (1 : ℝ))).sub continuous_fst).prodMk φ.2.1)),
    fun x => by
      show h'.symm (φ'.toFun (1 - 0) (φ.toFun 0 x)) = x
      rw [show φ.toFun 0 x = x from φ.2.2 x, sub_zero, hφ', Homeomorph.symm_apply_apply]⟩
  have hψ : ∀ x, h' (ψ.toFun 1 x) = h x := fun x => by
    show h' (h'.symm (φ'.toFun (1 - 1) (φ.toFun 1 x))) = h x
    rw [Homeomorph.apply_symm_apply, sub_self, hφ, show φ'.toFun 0 (h x) = h x from φ'.2.2 _]
  have hψ' : ∀ x, ψ.toFun 1 x = h'.symm (h x) := fun x => by
    rw [← hψ x, Homeomorph.symm_apply_apply]
  have fwd : ∀ c : Fin D.numCrossings, ∃ c' : Fin D'.numCrossings, ∀ p, IsCrossPoint D c p →
      IsCrossPoint D' c' (ψ.toFun 1 p) := fun c => by
    obtain ⟨p, hp, -⟩ := exists_crossPoint c
    obtain ⟨x, hx, y, hy, hxy, ex, ey⟩ := isDouble_crossPoint hD hp
    obtain ⟨c', hc'⟩ := exists_crossPoint_of_double hD' hx hy hxy (ex.trans ey.symm)
    refine ⟨c', fun q hq => ?_⟩
    rw [crossPoint_unique hq hp, hψ' p]
    rwa [ex] at hc'
  choose σ hσ using fwd
  have hbij : Function.Bijective σ := by
    refine ⟨fun c d hcd => ?_, fun c' => ?_⟩
    · obtain ⟨p, hp, -⟩ := exists_crossPoint c
      obtain ⟨q, hq, -⟩ := exists_crossPoint d
      obtain rfl := (ψ.toFun 1).injective (crossPoint_unique (hcd ▸ hσ c p hp) (hσ d q hq))
      exact crossPoint_injective hp hq
    · obtain ⟨p', hp', -⟩ := exists_crossPoint c'
      obtain ⟨x, hx, y, hy, hxy, ex, ey⟩ := isDouble_crossPoint hD' hp'
      obtain ⟨c, hc⟩ := exists_crossPoint_of_double hD hx hy hxy (ex.trans ey.symm)
      refine ⟨c, crossPoint_injective (p := p') ?_ hp'⟩
      have := hσ c _ hc
      rwa [hψ', Homeomorph.apply_symm_apply, ex, Homeomorph.symm_apply_apply] at this
  refine ⟨ψ, Equiv.ofBijective σ hbij, hψ, ?_, fun c p hp => hσ c p hp⟩
  rw [show (fun x => ψ.toFun 1 x) '' diagramSupport D = h'.symm '' (h '' diagramSupport D) by
      rw [image_image]; exact image_congr fun x _ => hψ' x,
    image_support hD, ← image_support hD', image_image]
  simp

end FoamCat.Placement

end
