/-
Finitely many closed discs as a surface with boundary.
-/
import Canon.Lemmas.ComplementaryLemmas.StableCurveGluing
import Canon.Lemmas.FloerTheory.BorderedNice.Existence.DiscFamily
import Canon.Lemmas.GromovWitten.FixedMaps.BorderedMap
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.BraneTangent
import Canon.Lemmas.SkeinCount.DiscBoundary
import Canon.Lemmas.StableMappingClass.Moduli.Maps.DisjointUnion
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.PlanarGenus

/-!
# Families of discs

The boundary circles, the components and the holomorphic maps of a disjoint union of closed discs.

## Main definitions

* `GromovWitten.FixedMaps.discLoop`: the boundary circles.
* `GromovWitten.FixedMaps.discCentre`: the centres.
* `GromovWitten.FixedMaps.discCoord`: the discs with boundary on the brane of a torus knot.

## Main results

* `GromovWitten.FixedMaps.isBoundaryLoops_discLoop`
* `GromovWitten.FixedMaps.isHolomorphicMap_discFamily`
* `GromovWitten.FixedMaps.genus_discFamily`
* `GromovWitten.FixedMaps.exists_homotopy_discCoord`
-/

open BorderedRiemannSurface Canon.Models CayleyDisc EuclideanHalfSpace FloerTheory.BorderedNice Set
open SkeinsOnBranes
open scoped ContDiff Manifold

noncomputable section

namespace GromovWitten.FixedMaps

variable {ι : Type}

/-- In the charts a copy of the disc in a family is the disc. -/
theorem chartAt_mk (i : ι) (q r : Surface) :
    chartAt (EuclideanHalfSpace 2) (DiscFamily.mk i q) (DiscFamily.mk i r) =
      chartAt (EuclideanHalfSpace 2) q r :=
  OpenPartialHomeomorph.lift_openEmbedding_apply _ (DiscFamily.isOpenEmbedding_mk i)

/-- The copies of the disc in a family are smooth. -/
theorem contMDiff_mk (i : ι) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (DiscFamily.mk i) := fun q => by
  refine contMDiffAt_iff.2 ⟨(DiscFamily.isOpenEmbedding_mk i).continuous.continuousAt, ?_⟩
  have h := (contMDiffAt_iff.1 (contMDiffAt_id (I := 𝓡∂ 2) (n := ∞) (x := q))).2
  refine h.congr (fun v _ => ?_) ?_
  · exact congrArg (𝓡∂ 2) (chartAt_mk i q _)
  · exact congrArg (𝓡∂ 2) (chartAt_mk i q _)

/-- The boundary circles of finitely many discs. -/
def discLoop {h : ℕ} (j : Fin h) (t : ℝ) : DiscFamily (Fin h) :=
  DiscFamily.mk j (Disc.circleCurve t)

/-- Each circle is run through once, with the disc on its left. -/
theorem isBoundaryLoops_discLoop (h : ℕ) : IsBoundaryLoops (discLoop (h := h)) := by
  refine ⟨fun j => ⟨(contMDiff_mk j).comp Disc.contMDiff_circleCurve, fun t => ⟨?_, ?_, ?_⟩⟩,
    fun p hp => ?_⟩
  · exact congrArg (DiscFamily.mk j) (Disc.circleCurve_add_one t)
  · exact (DiscFamily.mem_boundary_iff j _).2
      ((mem_boundary_iff _).1 (Disc.circleCurve_mem_boundary t))
  · refine (Disc.boundarySpeed_circleCurve t).trans_eq ?_
    unfold boundarySpeed discLoop
    simp only [chartAt_mk]
  · obtain ⟨j, q, rfl⟩ := DiscFamily.exists_mk_eq p
    obtain ⟨⟨_, t⟩, ⟨ht, hq⟩, hu⟩ := Disc.existsUnique_circleCurve
      ((mem_boundary_iff q).2 ((DiscFamily.mem_boundary_iff j q).1 hp))
    refine ⟨(j, t), ⟨ht, congrArg (DiscFamily.mk j) hq⟩, ?_⟩
    rintro ⟨i, s⟩ ⟨hs, hi⟩
    obtain ⟨rfl, hq'⟩ := DiscFamily.mk_eq_mk.1 hi
    have hst := congrArg Prod.snd (hu (0, s) ⟨hs, hq'⟩)
    exact Prod.ext rfl hst

/-- Holomorphic maps of the plane are holomorphic on a family of discs. -/
theorem isHolomorphicMap_discFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] {f : DiscFamily ι → Y} {g : ι → ℂ → Y}
    (hg : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) (g i))
    (hf : ∀ i q, f (DiscFamily.mk i q) = g i (val q)) : IsHolomorphicMap E f := by
  refine ⟨DiscFamily.continuous_iff.2 fun i => ?_, fun e he => ?_⟩
  · exact ((hg i).continuous.comp continuous_val).congr fun q => (hf i q).symm
  · obtain ⟨i, b, rfl⟩ := DiscFamily.exists_chart he
    refine MDifferentiableOn.congr (f := g i ∘ invCayley b) (fun z hz => ?_) fun z hz => ?_
    · refine (((hg i) _).comp z (DifferentiableAt.mdifferentiableAt ?_)).mdifferentiableWithinAt
      exact ((differentiableAt_id.sub_const _).const_mul _).div (differentiableAt_id.add_const _)
        (add_I_ne_zero hz.1.le)
    · exact (hf i _).trans (congrArg (fun w => g i (invCayley b w)) (toComplex_ofComplex hz.1.le))

/-- The centre of a disc in a family. -/
def discCentre {h : ℕ} (j : Fin h) : DiscFamily (Fin h) :=
  DiscFamily.mk j ⟨0, by simp⟩

/-- Each disc has a boundary. -/
theorem exists_discLoop_mem {h : ℕ} (p : DiscFamily (Fin h)) :
    ∃ j, discLoop j 0 ∈ connectedComponent p := by
  obtain ⟨j, q, rfl⟩ := DiscFamily.exists_mk_eq p
  exact ⟨j, (DiscFamily.connectedComponent_mk j q).ge (mem_range_self _)⟩

/-- The components are the discs. -/
theorem bijective_discComponent (h : ℕ) : Function.Bijective fun j : Fin h =>
    (ConnectedComponents.mk (discCentre j) : ConnectedComponents (DiscFamily (Fin h))) := by
  refine ⟨fun i j hij => ?_, fun K => ?_⟩
  · have h1 := ConnectedComponents.coe_eq_coe'.1 hij
    obtain ⟨q, hq⟩ := (DiscFamily.connectedComponent_mk j _).le h1
    exact (DiscFamily.mk_eq_mk.1 hq).1.symm
  · obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe K
    obtain ⟨j, q, rfl⟩ := DiscFamily.exists_mk_eq p
    exact ⟨j, ConnectedComponents.coe_eq_coe'.2
      ((DiscFamily.connectedComponent_mk j q).ge (mem_range_self _))⟩

/-- The discs have genus `0`. -/
theorem genus_discFamily {h : ℕ} (K : ConnectedComponents (DiscFamily (Fin h))) :
    Surface.genus {p // ConnectedComponents.mk p = K} = 0 := by
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe K
  obtain ⟨j, q, rfl⟩ := DiscFamily.exists_mk_eq p
  have h1 : {p | ConnectedComponents.mk p = ConnectedComponents.mk (DiscFamily.mk j q)} =
      range (DiscFamily.mk j) := by
    ext p
    rw [← DiscFamily.connectedComponent_mk j q]
    exact ConnectedComponents.coe_eq_coe'
  refine (StableMappingClass.Moduli.genus_eq_of_homeomorph ((Homeomorph.setCongr h1).trans
    (DiscFamily.isOpenEmbedding_mk j).isEmbedding.toHomeomorph.symm)).trans
      (StableMappingClass.Moduli.genus_eq_zero_of_forall_hasLogOn fun f hf h0 => ?_)
  have h2 (q : Surface) : Function.extend val f 1 (val q) = f q := val_injective.extend_apply _ _ _
  obtain ⟨φ, hφ, hfφ⟩ := ContinuousLog.hasLogOn_of_isCompact_convex
    (isCompact_closedBall (0 : ℂ) 1) (convex_closedBall 0 1) (f := Function.extend val f 1)
      (continuousOn_iff_continuous_domRestrict.2 (hf.congr fun q => (h2 q).symm))
      fun z hz => (h2 ⟨z, hz⟩).trans_ne (h0 _)
  exact ⟨φ ∘ val, hφ.comp continuous_val.continuousOn fun q _ => Subtype.property q, fun q _ =>
    (h2 q).symm.trans (hfφ _ (Subtype.property q))⟩

/-- The centres are not on the boundary. -/
theorem discCentre_ne_discLoop {h : ℕ} (i j : Fin h) (t : ℝ) : discCentre i ≠ discLoop j t := by
  intro hp
  have h1 : (0 : ℂ) = val (Disc.circleCurve t) := congrArg val (DiscFamily.mk_eq_mk.1 hp).2
  rw [Disc.val_circleCurve] at h1
  exact Complex.exp_ne_zero _ h1.symm

/-- Discs add nothing to the genera of the components, and their number to that of these. -/
theorem finsum_genus_sum_discFamily {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [Finite (ConnectedComponents X)] {h : ℕ} (e : X ⊕ DiscFamily (Fin h) ≃ₜ Z) :
    ∑ᶠ K : ConnectedComponents Z, Surface.genus {z // ConnectedComponents.mk z = K} =
      ∑ᶠ K : ConnectedComponents X, Surface.genus {x // ConnectedComponents.mk x = K} ∧
    Nat.card (ConnectedComponents Z) = Nat.card (ConnectedComponents X) + h := by
  let c := Equiv.ofBijective _ (bijective_discComponent h)
  have : Finite (ConnectedComponents (DiscFamily (Fin h))) := .of_equiv _ c
  have h1 := ComplementaryLemmas.StableCurveGluing.finsum_connectedComponents_sum e id
  simp only [id, genus_discFamily, finsum_zero, add_zero] at h1
  refine ⟨h1, ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective _
    (ComplementaryLemmas.StableCurveGluing.bijective_connectedComponents_sum e)), Nat.card_sum,
      ← Nat.card_congr c, Nat.card_fin]

section

variable {h : ℕ} (P Q : ℕ) (μ : Fin h → ℕ)

/-- The coordinates `x`, `y`, `z`, `w` of the discs `t ↦ (t^(Q μ_j), t^(P μ_j), 0)`. -/
def discCoord (p : DiscFamily (Fin h)) : Fin 4 → ℂ :=
  ![val p.2 ^ (Q * μ p.1), val p.2 ^ (P * μ p.1), 0, 0]

theorem isHolomorphicMap_discCoord : IsHolomorphicMap (Fin 4 → ℂ) (discCoord P Q μ) := by
  refine isHolomorphicMap_discFamily (g := fun j z => ![z ^ (Q * μ j), z ^ (P * μ j), 0, 0])
    (fun j => (differentiable_pi.2 fun i => ?_).mdifferentiable) fun _ _ => rfl
  fin_cases i
  exacts [differentiable_pow _, differentiable_pow _, differentiable_const _,
    differentiable_const _]

/-- The boundary of the disc with the number `j` lies on the brane and winds `μ_j` times. -/
theorem exists_homotopy_discCoord (ε : ℝ) (j : Fin h) : ∃ H : ℝ → ℝ → Fin 3 → ℂ,
    Continuous (Function.uncurry H) ∧
      (∀ s t, H s t ∈ TorusKnotBrane.brane P Q ε ∧ H s (t + 1) = H s t) ∧
        (∀ t, H 0 t = ![discCoord P Q μ (discLoop j t) 0, discCoord P Q μ (discLoop j t) 1, 0]) ∧
          ∀ t : ℝ, H 1 t = TorusKnotBrane.discMap P Q (μ j) (Circle.exp (2 * Real.pi * t)) := by
  refine ⟨fun _ t => TorusKnotBrane.discMap P Q (μ j) (Circle.exp (2 * Real.pi * t)), ?_,
    fun _ t => ⟨?_, ?_⟩, fun t => rfl, fun t => rfl⟩
  · refine (continuous_pi fun i => ?_ : Continuous (TorusKnotBrane.discMap P Q (μ j))).comp
      (continuous_subtype_val.comp (Circle.exp.continuous.comp
        (continuous_const.mul continuous_snd)))
    fin_cases i
    exacts [continuous_pow _, continuous_pow _, continuous_const]
  · have h1 : Complex.exp ((μ j * (2 * Real.pi * t) : ℝ) * Complex.I) =
        (Circle.exp (2 * Real.pi * t) : ℂ) ^ μ j := by
      rw [Circle.coe_exp, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    have h2 := FurtherNotions.TorusKnotBrane.discMap_mem_brane P Q ε (μ j * (2 * Real.pi * t))
    rwa [h1, TorusKnotBrane.discMap, mul_one, mul_one, ← pow_mul', ← pow_mul'] at h2
  · beta_reduce
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]

variable {P Q μ}

theorem discCoord_discCentre (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j) (j : Fin h) :
    discCoord P Q μ (discCentre j) = 0 := by
  funext i
  fin_cases i
  exacts [zero_pow (mul_pos hQ (hμ j)).ne', zero_pow (mul_pos hP (hμ j)).ne', rfl, rfl]

/-- The map is not constant on any disc. -/
theorem exists_discCoord_ne (hP : 0 < P) (hμ : ∀ j, 0 < μ j) (p : DiscFamily (Fin h)) :
    ∃ q ∈ connectedComponent p, discCoord P Q μ q ≠ discCoord P Q μ p := by
  obtain ⟨j, q, rfl⟩ := DiscFamily.exists_mk_eq p
  by_contra! h0
  have h1 (r : Surface) : val r ^ (P * μ j) = val q ^ (P * μ j) :=
    congrFun (h0 (DiscFamily.mk j r)
      ((DiscFamily.connectedComponent_mk j q).ge (mem_range_self r))) 1
  have h2 : (0 : ℂ) ^ (P * μ j) = 1 ^ (P * μ j) :=
    (h1 ⟨0, by simp⟩).trans (h1 ⟨1, by simp⟩).symm
  rw [zero_pow (mul_pos hP (hμ j)).ne', one_pow] at h2
  exact zero_ne_one h2

end

end GromovWitten.FixedMaps
