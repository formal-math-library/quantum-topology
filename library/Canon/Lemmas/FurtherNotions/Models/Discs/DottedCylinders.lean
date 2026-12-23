/-
Dotted cylinders over a link.
-/
import Canon.Lemmas.Lasagna.Twist.Base.Rescale
import Canon.Lemmas.FurtherNotions.Models.Twist.Handle.DotCylinder
import Canon.Models.StatementNotions.Shapes.DottedAnnuli

/-!
# Dotted cylinders

If an algebra ignores the framing of a link, the map of a dot on a cylinder over the link depends
on the component of the link only.

## Main results

* `StatementNotions.mem_interior_iff`: the interior points of a cylinder.
* `StatementNotions.dotMap_eq_of_cylinders`: dotted cylinders of all radii have one map.
* `StatementNotions.exists_dottedCylinder`: there is one over each point.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function
open Lasagna

noncomputable section

namespace StatementNotions

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {K : SphereLink} {r : ℝ} {C : Diagram (fun _ : Unit => K) K}

/-- The interior of a cylinder over a link consists of the points over the link of radii strictly
between those of the two spheres. -/
theorem mem_interior_iff (hr : 0 < r)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = r • p)
    (hc : C.surface.carrier = K.cone r) {t : ℝ} (ht : 0 < t) {q : sphere (0 : E4) 1}
    (hq : q ∈ K.carrier) :
    t • (q : E4) ∈ C.surface.carrier \ C.surface.boundary ↔ t ∈ Ioo r 1 := by
  have hn : ∀ (u : ℝ) (p : sphere (0 : E4) 1), 0 < u → ‖u • (p : E4)‖ = u := fun u p hu => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hu.le]
  have hs : ∀ p : sphere (0 : E4) 1, (C.ball ()).sphereMap p = r • (p : E4) := fun p =>
    hb p (sphere_subset_closedBall p.2)
  constructor
  · rintro ⟨h1, h2⟩
    rw [hc] at h1
    obtain ⟨p, -, u, hu, e⟩ := h1
    obtain rfl : t = u := by rw [← hn t q ht, e, hn u p (hr.trans_le hu.1)]
    refine ⟨hu.1.lt_of_ne fun e => h2 ?_, hu.2.lt_of_ne fun e => h2 ?_⟩ <;> rw [C.boundary_eq']
    · exact .inr (mem_iUnion.2 ⟨(), q, hq, by rw [hs, e]⟩)
    · exact .inl ⟨q, hq, by rw [e]; exact (one_smul ℝ _).symm⟩
  · refine fun h => ⟨hc ▸ ⟨q, hq, t, Ioo_subset_Icc_self h, rfl⟩, fun h2 => ?_⟩
    rw [C.boundary_eq'] at h2
    rcases h2 with ⟨p, -, e⟩ | h2
    · have e' := congrArg norm e
      rw [hn t q ht, show ‖Ball.standard.sphereMap p‖ = 1 from norm_eq_of_mem_sphere p] at e'
      exact h.2.ne' e'
    · obtain ⟨⟨⟩, p, -, e⟩ := mem_iUnion.1 h2
      have e' := congrArg norm e
      simp only [hs, hn t q ht, hn r p hr] at e'
      exact h.1.ne e'

/-- **Dotted cylinders have one map.**  If the algebra ignores the framing of the link, cylinders
over it, of any radii and framings, dotted on the rays over one connected set of points of the
link, have the same map. -/
theorem dotMap_eq_of_cylinders {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    (hI : A.IgnoresFraming K) {r' : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hr' : r' ∈ Ioo (0 : ℝ) 1)
    {C' : Diagram (fun _ : Unit => K) K}
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = r • p)
    (hb' : ∀ p ∈ closedBall (0 : E4) 1, (C'.ball ()).toFun p = r' • p)
    (hc : C.surface.carrier = K.cone r) (hc' : C'.surface.carrier = K.cone r')
    {F F' : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K}
    (hF : C.IsDottedOn F) (hF' : C'.IsDottedOn F') {W : Set (sphere (0 : E4) 1)}
    (hW : IsPreconnected W) (hWK : W ⊆ K.carrier)
    (h0 : ∃ t : ℝ, 0 < t ∧ ∃ q ∈ W, (F.ball none).toFun 0 = t • (q : E4))
    (h0' : ∃ t : ℝ, 0 < t ∧ ∃ q ∈ W, (F'.ball none).toFun 0 = t • (q : E4)) {p : ℤ × ℤ}
    (x : A.space roundUnknot p) : A.dotMap F x = A.dotMap F' x := by
  obtain ⟨E, Φ, hEb, hEc, hΦo, hΦball, hΦ1, hΦlin, ⟨φ, hφ, hΦ⟩, hG⟩ :=
    C.exists_carried_radius hr hr' hb hc
  obtain ⟨G, hGd, hGb, hGmap⟩ := A.exists_dotMap_carried (D₀ := E) hF Φ hΦo hΦball
    (fun q hq => hΦ1 ⟨q, hq⟩) (fun q hq => by rw [hb q hq, hΦlin q hq, hEb q hq])
    hG.1 hG.2.1 hG.2.2.1
  obtain ⟨t, ht, q, hq, e⟩ := h0
  obtain ⟨t', ht', q', hq', e'⟩ := h0'
  have htr : t ∈ Ioo r 1 := (mem_interior_iff hr.1 hb hc ht (hWK hq)).1
    (e ▸ DotSlide.centre_mem hF)
  have htr' : t' ∈ Ioo r' 1 := (mem_interior_iff hr'.1 hb' hc' ht' (hWK hq')).1
    (e' ▸ DotSlide.centre_mem hF')
  have eG : (G.ball none).toFun 0 = φ t • (q : E4) := by
    rw [hGb, comp_apply, e, hΦ q t (Ioo_subset_Icc_self htr)]
  have hφt : 0 < φ t :=
    hr'.1.trans_le (hφ.subset (mem_image_of_mem φ (Ioo_subset_Icc_self htr))).1
  have hφr : φ t ∈ Ioo r' 1 := (mem_interior_iff hr'.1 hEb hEc hφt (hWK hq)).1
    (eG ▸ DotSlide.centre_mem hGd)
  obtain ⟨u, hu⟩ := exists_between hr'.2
  obtain ⟨u', hu'⟩ := exists_between hu.2
  have hne : u • (q : E4) ≠ u' • (q : E4) := fun h => hu'.1.ne (by
    simpa using smul_left_injective ℝ (ne_zero_of_mem_unit_sphere q) h)
  rw [← hGmap x]
  refine A.dotMap_eq_of_cylinder hI hr'.1 hr'.2 hEb hb' hEc hc' hGd hF'
    (Z := (fun v : ℝ × sphere (0 : E4) 1 => v.1 • (v.2 : E4)) '' (Ioo r' 1 ×ˢ W))
    ((isPreconnected_Ioo.prod hW).image _ (by fun_prop)) ?_ ?_ ?_ ?_ x
  · rintro _ ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩
    exact (mem_interior_iff hr'.1 hEb hEc (hr'.1.trans hv.1) (hWK hw)).2 hv
  · exact ⟨(φ t, q), ⟨hφr, hq⟩, eG.symm⟩
  · exact ⟨(t', q'), ⟨htr', hq'⟩, e'.symm⟩
  · exact nontrivial_of_mem_mem_ne ⟨(u, q), ⟨hu, hq⟩, rfl⟩
      ⟨(u', q), ⟨⟨hu.1.trans hu'.1, hu'.2⟩, hq⟩, rfl⟩ hne

/-- Over every point of a link there is a dotted cylinder. -/
theorem exists_dottedCylinder (K : SphereLink) {q : sphere (0 : E4) 1} (hq : q ∈ K.carrier) :
    ∃ (C : Diagram (fun _ : Unit => K) K)
      (F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K),
      (∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = (1 / 2 : ℝ) • p) ∧
      C.surface.carrier = K.cone (1 / 2) ∧ C.IsDottedOn F ∧
      (F.ball none).toFun 0 = (3 / 4 : ℝ) • (q : E4) := by
  obtain ⟨C, hb, hc, -, -⟩ := exists_coneDiagram K (r := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨h1, h2⟩ := (mem_interior_iff (t := 3 / 4) (by norm_num) hb hc (by norm_num) hq).2
    ⟨by norm_num, by norm_num⟩
  obtain ⟨F, hF, -, h0, -⟩ := C.exists_isDottedOn h1 h2 isOpen_univ (mem_univ _)
  exact ⟨C, F, hb, hc, hF, h0⟩

end StatementNotions

end
