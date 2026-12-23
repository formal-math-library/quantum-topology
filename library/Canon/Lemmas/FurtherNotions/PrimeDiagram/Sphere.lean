/-
Prime diagrams by closed curves in the two-sphere.
-/
import Canon.Lemmas.Diagram.SphereKit
import Canon.Lemmas.FurtherNotions.PrimeDiagram.Plane

/-!
# Prime diagrams and closed curves in the sphere

The plane lies in the two-sphere as the complement of a pole.  The code of a plane diagram is prime
exactly when every smooth simple closed curve in the sphere that meets the diagram transversally in
two points, neither of them a crossing, has no crossings on one of its sides.  The curve may pass
through the pole.

## Main results

* `FurtherNotions.PrimeDiagram.isPrime_iff_forall_sphereCurve`: the characterisation of prime codes.
-/

open Diagram Set Metric
open scoped ContDiff Manifold

namespace FurtherNotions.PrimeDiagram

/-- **A simple closed curve separates the two-sphere.** -/
theorem not_isPreconnected_compl_range_sphere
    (γ : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (hγ : Function.Injective γ) :
    ¬ IsPreconnected (range γ)ᶜ := by
  intro h
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2))
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have h2 := SingularHomology.natCard_zerothHomotopy_compl_range_circle (Homeomorph.refl _) γ hγ
  have hopen : IsOpen (range γ)ᶜ := (isCompact_range γ.continuous).isClosed.isOpen_compl
  have hne : (range γ)ᶜ.Nonempty := by
    by_contra! h0
    have : IsEmpty ↥(range γ)ᶜ := isEmpty_coe_sort.2 h0
    have : IsEmpty (ZerothHomotopy ↥(range γ)ᶜ) := inferInstanceAs (IsEmpty (Quotient _))
    rw [Nat.card_of_isEmpty] at h2
    exact absurd h2 (by norm_num)
  have := isPathConnected_iff_pathConnectedSpace.1
    (hopen.isConnected_iff_isPathConnected.1 ⟨hne, h⟩)
  have := Finite.card_le_one_iff_subsingleton.2
    (inferInstance : Subsingleton (ZerothHomotopy ↥(range γ)ᶜ))
  omega

/-- Every open subset of the sphere that is not empty contains a point over the plane. -/
theorem exists_toTwoSphere_mem {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ x, toTwoSphere x ∈ U := by
  have hpole : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (y : EuclideanSpace ℝ (Fin 3)) 2 = 1 →
      (y : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 2 1 := fun y hy => by
    have h := congrArg (· ^ 2) (norm_eq_of_mem_sphere y)
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hy, one_pow] at h
    ext k
    fin_cases k <;> simp [hy] <;> nlinarith
  obtain ⟨y, hy⟩ := hne
  by_cases hy2 : (y : EuclideanSpace ℝ (Fin 3)) 2 = 1
  · have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      EuclideanSpace.pathConnectedSpace_sphere 1
    have : Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ⟨y, toTwoSphere 0, fun h => toTwoSphere_two_ne_one 0 (h ▸ hy2)⟩
    obtain ⟨z, hz, hzy⟩ := Filter.nonempty_of_mem (Filter.inter_mem
      (nhdsWithin_le_nhds (s := {y}ᶜ) (hU.mem_nhds hy)) self_mem_nhdsWithin)
    refine ⟨twoSphereProj z, ?_⟩
    rw [toTwoSphere_twoSphereProj z fun h =>
      hzy (Subtype.ext ((hpole z h).trans (hpole y hy2).symm))]
    exact hz
  · exact ⟨twoSphereProj y, by rwa [toTwoSphere_twoSphereProj y hy2]⟩

variable {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n}

/-- **Prime diagrams and closed curves in the sphere.**  The code of a plane diagram is prime
exactly when every smooth simple closed curve in the two-sphere that meets the diagram transversally
in two points, neither of them a crossing, has no crossings on one of its sides. -/
theorem isPrime_iff_forall_sphereCurve (h : P.Presents o D) :
    (P.numPieces ≤ 1 ∧ ∀ d d' : P.Dart, P.nextCorner.SameCycle d d' →
      P.nextCorner.SameCycle (P.edge d) (P.edge d') → d' = d) ↔
    ∀ C : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ContDiff ℝ ∞ (fun t => (C t : EuclideanSpace ℝ (Fin 3))) →
      Function.Periodic C (2 * Real.pi) →
      (∀ t, deriv (fun t => (C t : EuclideanSpace ℝ (Fin 3))) t ≠ 0) →
      (∀ s t, C s = C t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
      (toTwoSphere '' (⋃ i, range (D i)) ∩ range C).ncard = 2 →
      (∀ i s t, toTwoSphere (D i s) = C t → D i s ∉ D.crossings ∧ LinearIndependent ℝ
        ![deriv (fun s => (toTwoSphere (D i s) : EuclideanSpace ℝ (Fin 3))) s,
          deriv (fun t => (C t : EuclideanSpace ℝ (Fin 3))) t]) →
      ∃ x ∉ range C, Disjoint (connectedComponentIn (range C)ᶜ x) (toTwoSphere '' D.crossings) := by
  have hcont := contMDiff_toTwoSphere.continuous
  refine ⟨fun hP C hC hper _ hinj h2 ht => ?_, fun hall =>
    (isPrime_iff_forall_curve h).2 fun C hC h2 ht => ?_⟩
  · obtain ⟨γ, hγinj, hγ⟩ := hper.exists_circle_map (continuous_induced_rng.2 hC.continuous) hinj
    obtain ⟨p', q', -, hpq⟩ := ncard_eq_two.1 h2
    obtain ⟨⟨p, -, rfl⟩, -⟩ := hpq.ge (mem_insert p' {q'})
    obtain ⟨⟨q, -, rfl⟩, -⟩ := hpq.ge (mem_insert_of_mem _ (mem_singleton q'))
    refine exists_disjoint_of_not_isPreconnected h hP hcont
      (hγ ▸ not_isPreconnected_compl_range_sphere γ hγinj) (p := p) (q := q) (fun i t hit => ?_)
      fun c hc ⟨t, hct⟩ => ?_
    · exact (hpq.le ⟨mem_image_of_mem _ (mem_iUnion.2 ⟨i, t, rfl⟩), hit⟩).imp
        (fun h => toTwoSphere_injective' h) fun h => toTwoSphere_injective' h
    · obtain ⟨i, -, s, -, hs, -⟩ := id hc
      exact (ht i s t (hs ▸ hct.symm)).1 (hs ▸ hc)
  · have hsm : ∀ s t, C 0 s = C 0 t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun s t hst =>
      by_contra fun hne =>
        (hC ▸ ⟨0, 0, s, t, rfl, hst.symm, fun h => hne h.2⟩ : C 0 s ∈ (∅ : Set _)).elim
    have hd := injective_fderiv_coe_toTwoSphere (Diffeomorph.refl _ _ _)
    have hcomp : ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2)} (t : ℝ), DifferentiableAt ℝ u t →
        deriv (fun t => (toTwoSphere (u t) : EuclideanSpace ℝ (Fin 3))) t =
          fderiv ℝ (fun x => (toTwoSphere x : EuclideanSpace ℝ (Fin 3))) (u t) (deriv u t) :=
      fun t hu => ((contDiff_coe_toTwoSphere.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
        t hu.hasDerivAt).deriv
    have hC' : ∀ t, DifferentiableAt ℝ (C 0) t := (C.contDiff 0).differentiable (by simp)
    have hrange : range (fun t => toTwoSphere (C 0 t)) = toTwoSphere '' range (C 0) :=
      range_comp toTwoSphere (C 0)
    obtain ⟨y, hy, hyd⟩ := hall (fun t => toTwoSphere (C 0 t))
      (contDiff_coe_toTwoSphere.comp (C.contDiff 0))
      (fun t => congrArg toTwoSphere (C.periodic 0 t)) (fun t => by
        rw [hcomp t (hC' t)]
        exact (map_ne_zero_iff _ (hd _)).2 (C.deriv_ne_zero 0 t))
      (fun s t hst => hsm s t (toTwoSphere_injective' hst))
      (by rw [hrange, ← image_inter toTwoSphere_injective',
            ncard_image_of_injective _ toTwoSphere_injective', h2])
      (fun i s t hst => by
        have hst' := toTwoSphere_injective' hst
        refine ⟨(ht i s t hst').1, ?_⟩
        rw [hcomp t (hC' t), hcomp s ((D.contDiff i).differentiable (by simp) s), hst']
        have hli := (ht i s t hst').2
        rw [LinearIndependent.pair_iff] at hli ⊢
        exact fun a b hab => hli a b (hd (C 0 t) (by
          rw [map_add, map_smul, map_smul, map_zero]
          exact hab)))
    have := Manifold.fact_finrank_euclideanSpace_succ 2
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    rw [hrange] at hy hyd
    have hopen : IsOpen (toTwoSphere '' range (C 0))ᶜ :=
      ((C.isCompact_range_apply 0).image hcont).isClosed.isOpen_compl
    obtain ⟨x, hx⟩ := exists_toTwoSphere_mem hopen.connectedComponentIn
      ⟨y, mem_connectedComponentIn hy⟩
    have hxC : x ∉ range (C 0) := fun h => connectedComponentIn_subset _ _ hx (mem_image_of_mem _ h)
    refine ⟨x, hxC, disjoint_left.2 fun z hz hzc => disjoint_left.1 hyd ?_ (mem_image_of_mem _ hzc)⟩
    rw [connectedComponentIn_eq hx]
    have hpre := isPreconnected_connectedComponentIn (x := x) (F := (range (C 0))ᶜ)
    refine (hpre.image _ hcont.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hxC)) ?_ (mem_image_of_mem _ hz)
    rintro _ ⟨w, hw, rfl⟩ hwC
    exact connectedComponentIn_subset _ _ hw ((toTwoSphere_injective'.mem_set_image).1 hwC)

end FurtherNotions.PrimeDiagram
