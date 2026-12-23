/-
Tame links of the 3-sphere: first properties.
-/
import Canon.Knot.TameLink
import Canon.Knot.TameKnot
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.BentCircle
import Canon.Lemmas.Knot.LinkAmbient
import Canon.Lemmas.Knot.Polygonal
import Canon.Lemmas.Knot.PolygonParam
import Canon.Lemmas.Knot.PolygonalLinkApproximation
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Topology.FiniteUnionComponents

/-!
# Tame links of the 3-sphere: first properties

A smooth link of the 3-sphere is tame, and tameness is invariant under ambient isotopy of
oriented links.  Reversing some components of a tame link keeps it tame, a sublink of a tame link
is tame, and each component of a tame link is a tame knot in the sense of `Knot.IsTameKnot`.
Every subset of the sphere that is ambient isotopic to a polygonal link is the union of the
components of a tame link.  The great circle of the 3-sphere bent at two points is a tame knot
that is not smooth.

## Main results

* `Knot.isTameLink_link`: smooth links of the 3-sphere are tame.
* `Knot.IsTameLink.of_orientedLinkAmbientIsotopic`,
  `Knot.isTameLink_iff_of_orientedLinkAmbientIsotopic`: invariance.
* `Knot.IsTameLink.reorient`, `Knot.IsTameLink.sublink`: reversing some components keeps
  tameness, and so does passing to a sublink.
* `Knot.exists_isTameLink_of_ambientIsotopic`, `Knot.IsPolygonalLink.exists_isTameLink`: a subset
  ambient isotopic to a polygonal link with `l` components, in particular the polygonal link
  itself, is the union of the components of a tame link with `l` components.
* `Knot.IsTameLink.isTameKnot_range`, `Knot.isTameKnot_iff_exists_isTameLink`: the components of
  a tame link are tame knots, and the tame knots are the images of the tame links with one
  component.
* `Knot.isotopic_refl_bend`, `Knot.isTameLink_bend_greatCircle`,
  `Knot.not_exists_link_eq_bend_greatCircle`: the bent great circle is tame and not smooth.
-/

open scoped Manifold

namespace Knot

variable {l : ℕ}

/-- Smooth links of the 3-sphere are tame: a smooth link is ambient isotopic to a polygonal
link. -/
theorem isTameLink_link (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) :
    IsTameLink K.toFun := by
  obtain ⟨P, hP, h⟩ := K.exists_isPolygonalLink_ambientIsotopic
  exact ⟨fun i => (K.contMDiff i).continuous, K.periodic, fun _ _ _ _ e => K.injective e, P,
    hP, h⟩

namespace IsTameLink

variable {L L' : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- An oriented link ambient isotopic to a tame link is tame. -/
theorem of_orientedLinkAmbientIsotopic (h : IsTameLink L)
    (h' : OrientedLinkAmbientIsotopic L L') : IsTameLink L' := by
  obtain ⟨hc, hp, hi, P, hP, hiso⟩ := h
  exact ⟨h'.continuous hc, h'.periodic hp, h'.injective hi, P, hP,
    h'.ambientIsotopic.symm.trans hiso⟩

/-- The image of a tame link under a homeomorphism isotopic to the identity is tame. -/
theorem comp_of_isotopic (h : IsTameLink L)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : (Homeomorph.refl _).IsotopicB g) : IsTameLink fun i t => g (L i t) :=
  h.of_orientedLinkAmbientIsotopic (OrientedLinkAmbientIsotopic.of_isotopic hg L)

/-- **Tameness does not depend on the orientation**: reversing some components of a tame link
gives a tame link. -/
theorem reorient (h : IsTameLink L) (ε : Fin l → Bool) :
    IsTameLink fun i t => L i (Link.flip (ε i) t) := by
  obtain ⟨hc, hp, hi, P, hP, hiso⟩ := h
  refine ⟨fun i => ?_, fun i t => ?_, fun i j s t hst => ?_, P, hP, ?_⟩
  · show Continuous fun t => L i (Link.flip (ε i) t)
    cases ε i
    · exact hc i
    · exact (hc i).comp continuous_neg
  · show L i (Link.flip (ε i) (t + 2 * Real.pi)) = L i (Link.flip (ε i) t)
    cases ε i
    · exact hp i t
    · show L i (-(t + 2 * Real.pi)) = L i (-t)
      rw [neg_add, ← sub_eq_add_neg]
      exact (hp i).sub_eq (-t)
  · obtain ⟨rfl, k, hk⟩ := hi _ _ _ _ hst
    refine ⟨rfl, ?_⟩
    cases hε : ε i
    · rw [hε] at hk
      exact ⟨k, hk⟩
    · rw [hε, Link.flip_true, Link.flip_true] at hk
      refine ⟨-k, ?_⟩
      push_cast
      linarith
  · have e : (⋃ i, Set.range fun t => L i (Link.flip (ε i) t)) = ⋃ i, Set.range (L i) := by
      refine Set.iUnion_congr fun i => ?_
      ext y
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨Link.flip (ε i) t, congrArg (L i) (Link.flip_flip (ε i) t)⟩
    rw [e]
    exact hiso

/-- **Sublinks of tame links are tame**: the components of a tame link picked out by an injection
of index sets form a tame link.  The homeomorphism that carries the link onto a polygonal link
carries each component onto a component of the polygonal link. -/
theorem sublink {m : ℕ} (h : IsTameLink L) (f : Fin m ↪ Fin l) :
    IsTameLink fun j => L (f j) := by
  obtain ⟨hc, hp, hi, P, ⟨K, hK, hKd, rfl⟩, φ, hφc, hφ0, hφ1⟩ := h
  refine ⟨fun j => hc (f j), fun j => hp (f j), fun i j s t hst => ?_, ?_⟩
  · obtain ⟨hij, hk⟩ := hi _ _ _ _ hst
    exact ⟨f.injective hij, hk⟩
  have hconn : ∀ i, IsConnected (Set.range (L i)) := fun i => isConnected_range (hc i)
  have hclosed : ∀ i, IsClosed (Set.range (L i)) := fun i =>
    ((hp i).compact_of_continuous Real.two_pi_pos.ne' (hc i)).isClosed
  have hdisj : Pairwise (Function.onFun Disjoint fun i => Set.range (L i)) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro y ⟨s, rfl⟩ ⟨t, ht⟩
    exact hij (hi j i t s ht).1.symm
  have hK' : ∀ j, IsConnected (stereoInv '' K j) := fun j =>
    (hK j).isConnected.image _ continuous_stereoInv.continuousOn
  have hKc' : ∀ j, IsClosed (stereoInv '' K j) := fun j =>
    ((hK j).isCompact.image continuous_stereoInv).isClosed
  have hKd' : Pairwise (Function.onFun Disjoint fun j => stereoInv '' K j) := fun i j hij =>
    (Set.disjoint_image_iff stereoInv_injective).2 (hKd hij)
  have himg : φ 1 '' (⋃ i, Set.range (L i)) = ⋃ j, stereoInv '' K j := by
    rw [hφ1, Set.image_iUnion]
  obtain ⟨σ, hσ⟩ :=
    exists_equiv_image_eq_of_image_iUnion hconn hclosed hdisj hK' hKc' hKd' (φ 1) himg
  refine ⟨⋃ j, K (σ (f j)), ⟨fun j => K (σ (f j)), fun j => hK _, ?_, rfl⟩, φ, hφc, hφ0, ?_⟩
  · intro i j hij
    exact hKd fun e => hij (f.injective (σ.injective e))
  · rw [Set.image_iUnion, Set.image_iUnion]
    exact Set.iUnion_congr fun j => hσ (f j)

end IsTameLink

/-- Tameness is invariant under ambient isotopy of oriented links. -/
theorem isTameLink_iff_of_orientedLinkAmbientIsotopic
    {L L' : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : OrientedLinkAmbientIsotopic L L') : IsTameLink L ↔ IsTameLink L' :=
  ⟨fun hL => hL.of_orientedLinkAmbientIsotopic h,
    fun hL => hL.of_orientedLinkAmbientIsotopic h.symm⟩

/-- A polygonal knot is the image of a continuous closed curve of period `2π` that passes
through no point twice in a period. -/
theorem IsPolygonal.exists_periodic_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsPolygonal K) :
    ∃ q : ℝ → E, Continuous q ∧ Function.Periodic q (2 * Real.pi) ∧
      (∀ s t, q s = q t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧ Set.range q = K := by
  obtain ⟨n, v, hinj, himg⟩ := hK
  obtain ⟨p, c, d, -, hpc, hper, hpinj, hrange, -⟩ :=
    exists_periodic_param_of_injOn_polygonPath v hinj
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hpi := Real.pi_pos
  refine ⟨fun t => p (t * ((n + 1) / (2 * Real.pi))),
    hpc.comp (continuous_id.mul continuous_const), fun t => ?_, fun s t hst => ?_, ?_⟩
  · show p ((t + 2 * Real.pi) * ((n + 1) / (2 * Real.pi))) = p (t * ((n + 1) / (2 * Real.pi)))
    have e : (t + 2 * Real.pi) * ((n + 1) / (2 * Real.pi)) =
        t * ((n + 1) / (2 * Real.pi)) + (n + 1) := by
      field_simp
    rw [e, hper]
  · obtain ⟨k, hk⟩ := hpinj _ _ hst
    refine ⟨k, ?_⟩
    have e : (s - t) * ((n + 1) / (2 * Real.pi)) = k * (n + 1) := by linarith
    field_simp at e
    linarith
  · rw [← himg, ← hrange]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨t, rfl⟩
      refine ⟨t * (2 * Real.pi / (n + 1)), ?_⟩
      show p (t * (2 * Real.pi / (n + 1)) * ((n + 1) / (2 * Real.pi))) = p t
      congr 1
      field_simp

/-- **Subsets ambient isotopic to a polygonal link are tame links**: a subset of the 3-sphere
that is ambient isotopic to the image of a polygonal link with `l` components is the union of the
components of a tame link with `l` components. -/
theorem exists_isTameLink_of_ambientIsotopic
    {C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsPolygonalLink P l)
    (h : AmbientIsotopic C (stereoInv '' P)) :
    ∃ L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsTameLink L ∧ ⋃ i, Set.range (L i) = C := by
  obtain ⟨K, hK, hKd, rfl⟩ := hP
  obtain ⟨φ, hφc, hφ0, hφ1⟩ := h
  choose q hqc hqp hqi hqr using fun j => (hK j).exists_periodic_param
  have hU : (⋃ j, Set.range fun t => (φ 1).symm (stereoInv (q j t))) = C := by
    have h1 : ∀ j, (Set.range fun t => (φ 1).symm (stereoInv (q j t))) =
        (φ 1).symm '' (stereoInv '' K j) := by
      intro j
      rw [← hqr j, ← Set.range_comp, ← Set.range_comp]
      rfl
    simp only [h1]
    rw [← Set.image_iUnion, ← Set.image_iUnion, ← hφ1]
    exact (φ 1).toEquiv.symm_image_image C
  refine ⟨fun j t => (φ 1).symm (stereoInv (q j t)),
    ⟨fun j => (φ 1).symm.continuous.comp (continuous_stereoInv.comp (hqc j)),
      fun j t => ?_, fun i j s t hst => ?_, ⋃ j, K j, ⟨K, hK, hKd, rfl⟩, ?_⟩, hU⟩
  · show (φ 1).symm (stereoInv (q j (t + 2 * Real.pi))) = (φ 1).symm (stereoInv (q j t))
    rw [hqp j t]
  · have e : q i s = q j t := stereoInv_injective ((φ 1).symm.injective hst)
    have hij : i = j := by
      by_contra hij
      refine Set.disjoint_left.1 (hKd hij) (hqr i ▸ Set.mem_range_self s) ?_
      rw [e]
      exact hqr j ▸ Set.mem_range_self t
    subst hij
    exact ⟨rfl, hqi i s t e⟩
  · rw [hU]
    exact ⟨φ, hφc, hφ0, hφ1⟩

/-- **Polygonal links are tame links**: the image in the 3-sphere of a polygonal link of
Euclidean 3-space with `l` components is the union of the components of a tame link with `l`
components. -/
theorem IsPolygonalLink.exists_isTameLink {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsPolygonalLink P l) :
    ∃ L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsTameLink L ∧ ⋃ i, Set.range (L i) = stereoInv '' P :=
  exists_isTameLink_of_ambientIsotopic hP (AmbientIsotopic.refl _)

/-- **The components of a tame link are tame knots**: each component of a tame link of the
3-sphere is, as a set, a tame knot. -/
theorem IsTameLink.isTameKnot_range
    {L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : IsTameLink L)
    (i : Fin l) : IsTameKnot (Set.range (L i)) := by
  obtain ⟨-, -, -, P, hP, hiso⟩ :=
    h.sublink ⟨fun _ : Fin 1 => i, fun _ _ _ => Subsingleton.elim _ _⟩
  have e : (⋃ _ : Fin 1, Set.range (L i)) = Set.range (L i) := Set.iUnion_const _
  exact ⟨P, isPolygonalLink_one.1 hP, e ▸ hiso⟩

/-- **Tame knots are the images of tame links with one component**: a subset of the 3-sphere is
a tame knot (`Knot.IsTameKnot`) if and only if it is the image of a closed curve that is a tame
link with one component (`Knot.IsTameLink`). -/
theorem isTameKnot_iff_exists_isTameLink
    {C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    IsTameKnot C ↔ ∃ L : Fin 1 → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsTameLink L ∧ Set.range (L 0) = C := by
  constructor
  · rintro ⟨P, hP, hCP⟩
    obtain ⟨L, hL, hU⟩ := exists_isTameLink_of_ambientIsotopic (isPolygonalLink_one.2 hP) hCP
    refine ⟨L, hL, ?_⟩
    rw [← hU]
    exact (iSup_unique (f := fun i : Fin 1 => Set.range (L i))).symm
  · rintro ⟨L, hL, rfl⟩
    exact hL.isTameKnot_range 0

/-! ### The bent great circle -/

/-- The last stage of an ambient isotopy is a homeomorphism isotopic to the identity. -/
theorem isotopic_refl_of_family {M : Type*} [TopologicalSpace M] (h : unitInterval → M ≃ₜ M)
    (hc : Continuous fun p : unitInterval × M => h p.1 p.2) (h0 : h 0 = Homeomorph.refl M) :
    (Homeomorph.refl M).IsotopicB (h 1) := by
  refine Homeomorph.isotopic_iff.2 ⟨⟨fun p => h p.1 p.2, hc⟩, fun x => ?_, fun x => rfl,
    fun t => (h t).isHomeomorph⟩
  show h 0 x = x
  rw [h0]
  rfl

/-- The homeomorphism `Knot.bend` of the 3-sphere is isotopic to the identity, through the
homeomorphisms induced by the shears `x ↦ x + s • |x 1| • e₂`, `0 ≤ s ≤ 1`. -/
theorem isotopic_refl_bend :
    (Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).IsotopicB bend := by
  have h1 : Continuous fun p : unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ((p.1 : ℝ), p.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have h2 := Continuous.comp continuous_bendSphere_prod h1
  have h3 := isotopic_refl_of_family (fun t : unitInterval => bendHomeomorph t) h2
    (by simp [bendHomeomorph_zero])
  have h4 : bendHomeomorph ((1 : unitInterval) : ℝ) = bend := by
    rw [Set.Icc.coe_one, bendHomeomorph_one]
  rwa [h4] at h3

/-- **The bent great circle is a tame knot**: it is the image of the great circle of the
3-sphere under a homeomorphism isotopic to the identity. -/
theorem isTameLink_bend_greatCircle :
    IsTameLink fun (i : Fin 1) (t : ℝ) => bend (SphereTube.greatCircle i t) :=
  (isTameLink_link SphereTube.greatCircle).comp_of_isotopic isotopic_refl_bend

/-- **The bent great circle is not a smooth knot**: no smooth link has it as its family of
components. -/
theorem not_exists_link_eq_bend_greatCircle :
    ¬ ∃ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      K.toFun = fun (i : Fin 1) (t : ℝ) => bend (SphereTube.greatCircle i t) := by
  rintro ⟨K, hK⟩
  refine not_exists_carrier_eq_bentCircle ⟨K, ?_⟩
  ext y
  simp only [Link.carrier, bentCircle, Set.mem_iUnion, Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨SphereTube.greatCircle i t, ⟨i, t, rfl⟩, (congrFun (congrFun hK i) t).symm⟩
  · rintro ⟨x, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨i, t, congrFun (congrFun hK i) t⟩

end Knot
