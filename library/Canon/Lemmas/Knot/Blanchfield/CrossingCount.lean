/-
The intersection number of two transversal simplices is the sum of the signs at their meetings.
-/
import Canon.Knot.BlanchfieldPairing
import Canon.Lemmas.Knot.Blanchfield.CrossingIndex
import Canon.Lemmas.SingularHomology.PrismCycle
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counting the meetings of an edge and a triangle

A 1-simplex and a 2-simplex over the 3-sphere that are differentiable at their finitely many
meetings, all interior and transversal, have as intersection number the sum of the signs of
`Knot.crossingDet` at the meetings.

## Main results

* `Knot.differentiableAt_simplexInCoordinates`: a smooth simplex is differentiable in
  coordinates at an interior point.
* `Knot.crossingIndex_single_eq_sum_sign`: the count.
-/

open CategoryTheory Simplicial Opposite Set Metric AlgebraicTopology SingularSubdivision
open scoped RealInnerProductSpace Manifold Topology

noncomputable section

namespace Knot

variable {E : Type} [TopologicalSpace E]

/-- The barycentric coordinates of a point of `ℝᵐ` form a point of the simplex near an interior
point. -/
theorem eventually_cons_mem_stdSimplex {m : ℕ} {z : stdSimplex ℝ (Fin (m + 1))}
    (hz : ∀ i, 0 < z.1 i) :
    ∀ᶠ x : Fin m → ℝ in 𝓝 (Fin.tail z.1),
      (Fin.cons (1 - ∑ i, x i) x : Fin (m + 1) → ℝ) ∈ stdSimplex ℝ (Fin (m + 1)) := by
  have h0 : 0 < 1 - ∑ i, Fin.tail z.1 i := by
    have h : z.1 0 + ∑ i : Fin m, z.1 i.succ = 1 := by rw [← Fin.sum_univ_succ]; exact z.2.2
    have := hz 0
    simp only [Fin.tail]
    linarith
  have h1 : ∀ᶠ x : Fin m → ℝ in 𝓝 (Fin.tail z.1), 0 < 1 - ∑ i, x i :=
    (continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)).continuousAt
      |>.eventually (Ioi_mem_nhds h0)
  have h2 : ∀ᶠ x : Fin m → ℝ in 𝓝 (Fin.tail z.1), ∀ i, 0 < x i :=
    Filter.eventually_all.2 fun i =>
      (continuous_apply i).continuousAt.eventually (Ioi_mem_nhds (hz i.succ))
  filter_upwards [h1, h2] with x hx hx'
  refine ⟨fun k => Fin.cases (by simpa using hx.le) (fun i => by simpa using (hx' i).le) k, ?_⟩
  simp [Fin.sum_univ_succ]

/-- The barycentric coordinates of the tail of a point of the simplex. -/
theorem cons_tail_eq {m : ℕ} (z : stdSimplex ℝ (Fin (m + 1))) :
    (Fin.cons (1 - ∑ i, Fin.tail z.1 i) (Fin.tail z.1) : Fin (m + 1) → ℝ) = z.1 := by
  have h : z.1 0 + ∑ i : Fin m, z.1 i.succ = 1 := by rw [← Fin.sum_univ_succ]; exact z.2.2
  refine funext fun k => Fin.cases ?_ (fun i => ?_) k
  · simp only [Fin.cons_zero, Fin.tail]
    linarith
  · simp [Fin.tail]

/-- A simplex in coordinates, at a point of the simplex. -/
theorem simplexInCoordinates_tail (p : E → EuclideanSpace ℝ (Fin 4)) {m : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋m⦌) (z : stdSimplex ℝ (Fin (m + 1))) :
    simplexInCoordinates p σ (Fin.tail z.1) =
      p (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋m⦌) σ z) := by
  rw [simplexInCoordinates, dif_pos (by rw [cons_tail_eq]; exact z.2)]
  exact congrArg (fun w => p (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋m⦌) σ w))
    (Subtype.ext (cons_tail_eq z))

/-- A smooth simplex is differentiable in coordinates at its interior points. -/
theorem differentiableAt_simplexInCoordinates (p : E → EuclideanSpace ℝ (Fin 4)) {m : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋m⦌)
    (hσ : Manifold.IsSmoothOnSimplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) m
      fun x => p (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋m⦌) σ x))
    {z : stdSimplex ℝ (Fin (m + 1))} (hz : ∀ i, 0 < z.1 i) :
    DifferentiableAt ℝ (simplexInCoordinates p σ) (Fin.tail z.1) := by
  obtain ⟨U, g, hU, hsub, hg, hgσ⟩ := hσ
  let c : (Fin m → ℝ) → Fin (m + 1) → ℝ := fun x => Fin.cons (1 - ∑ i, x i) x
  have hc : Differentiable ℝ c := differentiable_pi.2 fun k => by
    refine Fin.cases ?_ (fun i => ?_) k
    · simp only [c, Fin.cons_zero]
      fun_prop
    · simp only [c, Fin.cons_succ]
      fun_prop
  have hcz : c (Fin.tail z.1) = z.1 := cons_tail_eq z
  have hgd : DifferentiableAt ℝ g (c (Fin.tail z.1)) := by
    rw [hcz]
    exact ((hg.contDiffOn.differentiableOn (by simp)) z.1 (hsub z.2)).differentiableAt
      (hU.mem_nhds (hsub z.2))
  refine (hgd.comp (Fin.tail z.1) (hc _)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_cons_mem_stdSimplex hz] with x hx
  rw [simplexInCoordinates, dif_pos hx]
  exact (hgσ ⟨_, hx⟩).symm

/-- Multiplying a quaternion by the `i`-th imaginary unit, as a linear map. -/
def quatUnit (i : Fin 3) : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Manifold.quatMul x (EuclideanSpace.single i 1)
      map_add' := fun x y => by
        generalize EuclideanSpace.single i (1 : ℝ) = a
        ext k
        fin_cases k <;> simp [Manifold.quatMul] <;> ring
      map_smul' := fun r x => by
        generalize EuclideanSpace.single i (1 : ℝ) = a
        ext k
        fin_cases k <;> simp [Manifold.quatMul] <;> ring }

/-- The derivative of the coordinates of two moving points at a common point. -/
theorem hasFDerivAt_frameCoord {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : V → EuclideanSpace ℝ (Fin 4)} {f' g' : V →L[ℝ] EuclideanSpace ℝ (Fin 4)} {v : V}
    (hf : HasFDerivAt f f' v) (hg : HasFDerivAt g g' v) :
    ∃ L : V →L[ℝ] Fin 3 → ℝ, HasFDerivAt (fun x => frameCoord (f x) (g x)) L v ∧
      ∀ u, L u = frameCoord (f v) (g' u) + frameCoord (f' u) (g v) := by
  refine ⟨ContinuousLinearMap.pi fun i => (fderivInnerCLM ℝ (f v, quatUnit i (g v))).comp
    (f'.prod ((quatUnit i).comp g')), hasFDerivAt_pi.2 fun i => ?_, fun u => ?_⟩
  · exact hf.inner ℝ ((quatUnit i).hasFDerivAt.comp v hg)
  · funext i
    simp [fderivInnerCLM_apply, frameCoord, quatUnit]

/-- The retraction of the line on the edge. -/
def edgeRetraction : C(ℝ, stdSimplex ℝ (Fin 2)) :=
  ⟨fun x => ⟨![1 - max 0 (min 1 x), max 0 (min 1 x)],
    fun k => by
      fin_cases k
      · simp
      · simp,
    by simp⟩, Continuous.subtype_mk (by fun_prop) _⟩

/-- The retraction of the plane on the triangle. -/
def triangleRetraction : C(Fin 2 → ℝ, stdSimplex ℝ (Fin 3)) :=
  ⟨fun w => ⟨![1 - (max 0 (w 0) + max 0 (w 1)) / max 1 (max 0 (w 0) + max 0 (w 1)),
      max 0 (w 0) / max 1 (max 0 (w 0) + max 0 (w 1)),
      max 0 (w 1) / max 1 (max 0 (w 0) + max 0 (w 1))],
    fun k => by
      have h1 : 0 < max 1 (max 0 (w 0) + max 0 (w 1)) := lt_of_lt_of_le one_pos (le_max_left _ _)
      fin_cases k
      · show 0 ≤ 1 - _
        rw [sub_nonneg, div_le_one h1]
        exact le_max_right _ _
      · exact div_nonneg (le_max_left _ _) h1.le
      · exact div_nonneg (le_max_left _ _) h1.le,
    by simp [Fin.sum_univ_three]; ring⟩,
    Continuous.subtype_mk (by
      refine continuous_pi fun k => ?_
      fin_cases k <;> simp <;>
        fun_prop (disch := intro w; exact (lt_of_lt_of_le one_pos (le_max_left _ _)).ne')) _⟩

/-- The retraction is the identity on the edge. -/
theorem edgeRetraction_apply (t : stdSimplex ℝ (Fin 2)) : edgeRetraction (t 1) = t := by
  have h : t 0 + t 1 = 1 := by rw [← Fin.sum_univ_two]; exact t.2.2
  have n : ∀ k, 0 ≤ t k := t.2.1
  have hm : max 0 (min 1 (t 1)) = t 1 := by
    rw [min_eq_right (by linarith [n 0]), max_eq_right (n 1)]
  refine Subtype.ext (funext fun k => ?_)
  show (![1 - max 0 (min 1 (t 1)), max 0 (min 1 (t 1))] : Fin 2 → ℝ) k = t k
  rw [hm]
  fin_cases k
  · show 1 - t 1 = t 0
    linarith
  · rfl

/-- The retraction is the identity on the triangle. -/
theorem triangleRetraction_apply (t : stdSimplex ℝ (Fin 3)) :
    triangleRetraction ![t 1, t 2] = t := by
  have h : t 0 + t 1 + t 2 = 1 := by rw [← Fin.sum_univ_three]; exact t.2.2
  have n : ∀ k, 0 ≤ t k := t.2.1
  have hm : max 1 (t 1 + t 2) = 1 := max_eq_left (by linarith [n 0])
  refine Subtype.ext (funext fun k => ?_)
  show (![1 - (max 0 (t 1) + max 0 (t 2)) / max 1 (max 0 (t 1) + max 0 (t 2)),
    max 0 (t 1) / max 1 (max 0 (t 1) + max 0 (t 2)),
    max 0 (t 2) / max 1 (max 0 (t 1) + max 0 (t 2))] : Fin 3 → ℝ) k = t k
  rw [max_eq_right (n 1), max_eq_right (n 2), hm]
  fin_cases k
  · show 1 - (t 1 + t 2) / 1 = t 0
    linarith [div_one (t 1 + t 2)]
  · exact div_one _
  · exact div_one _

/-- The coordinates in space of a point of the edge times the triangle. -/
def meetingPoint (z : stdSimplex ℝ (Fin 2) × stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ :=
  ![z.1 1, z.2 1, z.2 2]

/-- An interior pair gives a point of the open prism. -/
theorem meetingPoint_mem {z : stdSimplex ℝ (Fin 2) × stdSimplex ℝ (Fin 3)}
    (h₁ : ∀ i, 0 < z.1 i) (h₂ : ∀ i, 0 < z.2 i) : meetingPoint z ∈ openPrism := by
  have h : z.1 0 + z.1 1 = 1 := by rw [← Fin.sum_univ_two]; exact z.1.2.2
  have h' : z.2 0 + z.2 1 + z.2 2 = 1 := by rw [← Fin.sum_univ_three]; exact z.2.2.2
  exact ⟨h₁ 1, show z.1 1 < 1 by linarith [h₁ 0], h₂ 1, h₂ 2,
    show z.2 1 + z.2 2 < 1 by linarith [h₂ 0]⟩

/-- A point of space retracts to an interior pair only from that pair. -/
theorem eq_meetingPoint_of_pos {v : Fin 3 → ℝ} (h₁ : ∀ i, 0 < edgeRetraction (v 0) i)
    (h₂ : ∀ i, 0 < triangleRetraction ![v 1, v 2] i) :
    v = meetingPoint (edgeRetraction (v 0), triangleRetraction ![v 1, v 2]) := by
  have a1 : 0 < max 0 (min 1 (v 0)) := h₁ 1
  have a0 : 0 < 1 - max 0 (min 1 (v 0)) := h₁ 0
  set s := max 1 (max 0 (v 1) + max 0 (v 2))
  have b0 : 0 < 1 - (max 0 (v 1) + max 0 (v 2)) / s := h₂ 0
  have b1 : 0 < max 0 (v 1) / s := h₂ 1
  have b2 : 0 < max 0 (v 2) / s := h₂ 2
  have hs : 0 < s := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [sub_pos, div_lt_one hs] at b0
  have hs1 : s = 1 := by
    rcases max_choice 1 (max 0 (v 1) + max 0 (v 2)) with h | h
    · exact h
    · exact absurd h b0.ne'
  have hv1 : max 0 (v 1) = v 1 := max_eq_right ((by simpa [hs1] using b1 : 0 < v 1)).le
  have hv2 : max 0 (v 2) = v 2 := max_eq_right ((by simpa [hs1] using b2 : 0 < v 2)).le
  have hv0 : max 0 (min 1 (v 0)) = v 0 := by
    have hm : 0 < min 1 (v 0) := by simpa using a1
    rw [max_eq_right hm.le] at a0 ⊢
    rcases min_choice 1 (v 0) with h | h
    · linarith
    · exact h
  funext j
  fin_cases j
  · exact hv0.symm
  · show v 1 = max 0 (v 1) / s
    rw [hs1, div_one, hv1]
  · show v 2 = max 0 (v 2) / s
    rw [hs1, div_one, hv2]

variable [T2Space E] (π : C(E, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  (hπ : IsLocallyInjective π)

/-- **Counting meetings.**  The intersection number of a 1-simplex and a 2-simplex with finitely
many meetings, all interior, transversal and of differentiability, is the sum of their signs. -/
theorem crossingIndex_single_eq_sum_sign (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of E)) _⦋2⦌)
    (S : Finset (stdSimplex ℝ (Fin 2) × stdSimplex ℝ (Fin 3)))
    (hS : ∀ z, SingularSimplex.toMap σ z.1 = SingularSimplex.toMap τ z.2 ↔ z ∈ S)
    (hint : ∀ z ∈ S, (∀ i, 0 < z.1.1 i) ∧ ∀ i, 0 < z.2.1 i)
    (hσ : ∀ z ∈ S, DifferentiableAt ℝ
      (simplexInCoordinates (fun e => (π e : EuclideanSpace ℝ (Fin 4))) σ) (Fin.tail z.1.1))
    (hτ : ∀ z ∈ S, DifferentiableAt ℝ
      (simplexInCoordinates (fun e => (π e : EuclideanSpace ℝ (Fin 4))) τ) (Fin.tail z.2.1))
    (hdet : ∀ z ∈ S, crossingDet (fun e => (π e : EuclideanSpace ℝ (Fin 4))) σ τ z.1 z.2 ≠ 0) :
    crossingIndex π hπ (Finsupp.single σ 1) (Finsupp.single τ 1) =
      ∑ z ∈ S, (SignType.sign
        (crossingDet (fun e => (π e : EuclideanSpace ℝ (Fin 4))) σ τ z.1 z.2) : ℤ) := by
  classical
  set P := fun e => (π e : EuclideanSpace ℝ (Fin 4))
  let s₁ : C(ℝ, E) := (SingularSimplex.toMap σ).comp edgeRetraction
  let s₂ : C(Fin 2 → ℝ, E) := (SingularSimplex.toMap τ).comp triangleRetraction
  let split : C(Fin 3 → ℝ, ℝ × (Fin 2 → ℝ)) :=
    ⟨fun v => (v 0, ![v 1, v 2]), by fun_prop⟩
  let G : C(Fin 3 → ℝ, E × E) := (s₁.prodMap s₂).comp split
  -- the product of the simplices is the image of the prism
  have hpush : singularChainPush 3 G prismProduct =
      edgeTriangle (Finsupp.single σ 1) (Finsupp.single τ 1) := by
    have hG : G.comp prismCoord = s₁.prodMap s₂ := ContinuousMap.ext fun z => by
      show (s₁ z.1, s₂ ![z.2 0, z.2 1]) = (s₁ z.1, s₂ z.2)
      rw [show ![z.2 0, z.2 1] = z.2 from funext fun j => by fin_cases j <;> rfl]
    have h1 : singularChainPush 1 s₁ (affineChain (ContinuousMap.id ℝ) edgePoints) =
        Finsupp.single σ 1 := by
      rw [affineChain, singularChainPush_single]
      refine congrArg (fun s => Finsupp.single s 1) (SingularSimplex.ext_toMap fun t => ?_)
      show SingularSimplex.toMap σ (edgeRetraction (SingularSimplex.affine edgePoints t)) = _
      rw [affine_edgePoints, edgeRetraction_apply]
    have h2 : singularChainPush 2 s₂ (affineChain (ContinuousMap.id (Fin 2 → ℝ)) trianglePoints) =
        Finsupp.single τ 1 := by
      rw [affineChain, singularChainPush_single]
      refine congrArg (fun s => Finsupp.single s 1) (SingularSimplex.ext_toMap fun t => ?_)
      show SingularSimplex.toMap τ
        (triangleRetraction (SingularSimplex.affine trianglePoints t)) = _
      rw [affine_trianglePoints, triangleRetraction_apply]
    rw [prismProduct, ← singularChainPush_comp, hG, edgeTriangle, singularChainPush_chainProduct,
      h1, h2]
    rfl
  let T : Finset (Fin 3 → ℝ) := S.image meetingPoint
  have hTmem : ∀ v, G v ∈ (crossingChart π hπ).zeroSet ↔ v ∈ T := by
    intro v
    rw [zeroSet_crossingChart, Finset.mem_image]
    show SingularSimplex.toMap σ (edgeRetraction (v 0)) =
      SingularSimplex.toMap τ (triangleRetraction ![v 1, v 2]) ↔ _
    constructor
    · intro h
      have hm := (hS (edgeRetraction (v 0), triangleRetraction ![v 1, v 2])).1 h
      exact ⟨_, hm, (eq_meetingPoint_of_pos (hint _ hm).1 (hint _ hm).2).symm⟩
    · rintro ⟨z, hz, rfl⟩
      show SingularSimplex.toMap σ (edgeRetraction (z.1 1)) =
        SingularSimplex.toMap τ (triangleRetraction ![z.2 1, z.2 2])
      rw [edgeRetraction_apply, triangleRetraction_apply]
      exact (hS z).2 hz
  have hinj : Set.InjOn meetingPoint (S : Set _) := by
    intro z hz z' hz' h
    have e0 : z.1 1 = z'.1 1 := congrFun h 0
    have e1 := congrArg edgeRetraction e0
    have e2 : ![z.2 1, z.2 2] = ![z'.2 1, z'.2 2] := by
      rw [show z.2 1 = z'.2 1 from congrFun h 1, show z.2 2 = z'.2 2 from congrFun h 2]
    rw [edgeRetraction_apply, edgeRetraction_apply] at e1
    have e3 := congrArg triangleRetraction e2
    rw [triangleRetraction_apply, triangleRetraction_apply] at e3
    exact Prod.ext e1 e3
  let F : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v => frameCoord (P (G v).1) (P (G v).2)
  -- the derivatives at the meetings
  have hL : ∀ z ∈ S, ∃ L : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ, HasFDerivAt F L (meetingPoint z) ∧
      L.det = crossingDet P σ τ z.1 z.2 := by
    intro z hz
    let A₁ : (Fin 3 → ℝ) →L[ℝ] Fin 1 → ℝ :=
      ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj 0
    let A₂ : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ :=
      ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ
    have hq₁ : A₁ (meetingPoint z) = Fin.tail z.1.1 := funext fun j => by fin_cases j; rfl
    have hq₂ : A₂ (meetingPoint z) = Fin.tail z.2.1 := funext fun j => by fin_cases j <;> rfl
    have hd₁ := (hσ z hz).hasFDerivAt
    have hd₂ := (hτ z hz).hasFDerivAt
    rw [← hq₁] at hd₁
    rw [← hq₂] at hd₂
    obtain ⟨L, hL, hLu⟩ := hasFDerivAt_frameCoord (hd₁.comp _ A₁.hasFDerivAt)
      (hd₂.comp _ A₂.hasFDerivAt)
    refine ⟨L, hL.congr_of_eventuallyEq ?_, ?_⟩
    · have h₁ := (A₁.continuous.tendsto (meetingPoint z)).eventually
        (hq₁ ▸ eventually_cons_mem_stdSimplex (hint z hz).1)
      have h₂ := (A₂.continuous.tendsto (meetingPoint z)).eventually
        (hq₂ ▸ eventually_cons_mem_stdSimplex (hint z hz).2)
      filter_upwards [h₁, h₂] with v hv₁ hv₂
      have e1 : edgeRetraction (v 0) = ⟨_, hv₁⟩ := by
        rw [← edgeRetraction_apply ⟨_, hv₁⟩]
        rfl
      have e2 : triangleRetraction ![v 1, v 2] = ⟨_, hv₂⟩ := by
        rw [← triangleRetraction_apply ⟨_, hv₂⟩]
        rfl
      show frameCoord (P (SingularSimplex.toMap σ (edgeRetraction (v 0))))
        (P (SingularSimplex.toMap τ (triangleRetraction ![v 1, v 2]))) = _
      rw [e1, e2]
      simp only [Function.comp_apply, simplexInCoordinates, dif_pos hv₁, dif_pos hv₂]
      rfl
    · have hP : simplexInCoordinates P σ (Fin.tail z.1.1) =
          P (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ z.1) :=
        simplexInCoordinates_tail P σ z.1
      have hQ : simplexInCoordinates P τ (Fin.tail z.2.1) =
          P (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ z.1) :=
        (simplexInCoordinates_tail P τ z.2).trans (congrArg P ((hS z).2 hz).symm)
      rw [hq₁, hq₂] at hLu
      simp only [Function.comp_apply, hq₁, hq₂, hP, hQ, ContinuousLinearMap.comp_apply] at hLu
      have k1 : A₁ (Pi.single 0 1) = Pi.single 0 1 := funext fun j => by fin_cases j; rfl
      have k2 : A₁ (Pi.single 1 1) = 0 ∧ A₁ (Pi.single 2 1) = 0 :=
        ⟨funext fun j => by simp [A₁], funext fun j => by simp [A₁]⟩
      have k3 : A₂ (Pi.single 0 1) = 0 := funext fun j => by fin_cases j <;> simp [A₂]
      have k4 : A₂ (Pi.single 1 1) = Pi.single 0 1 ∧ A₂ (Pi.single 2 1) = Pi.single 1 1 :=
        ⟨funext fun j => by fin_cases j <;> simp [A₂],
          funext fun j => by fin_cases j <;> simp [A₂]⟩
      have hzero : ∀ u, frameCoord u (0 : EuclideanSpace ℝ (Fin 4)) = 0 ∧
          frameCoord (0 : EuclideanSpace ℝ (Fin 4)) u = 0 := fun u => by
        constructor <;> rw [frameCoord_eq] <;> funext i <;> fin_cases i <;> simp
      have key : LinearMap.toMatrix' (L : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) = Matrix.of fun i j =>
          ![frameCoord (fderiv ℝ (simplexInCoordinates P σ) (Fin.tail z.1.1) (Pi.single 0 1))
              (P (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ z.1)),
            frameCoord (P (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ z.1))
              (fderiv ℝ (simplexInCoordinates P τ) (Fin.tail z.2.1) (Pi.single 0 1)),
            frameCoord (P (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ z.1))
              (fderiv ℝ (simplexInCoordinates P τ) (Fin.tail z.2.1) (Pi.single 1 1))] j i := by
        ext i j
        rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, hLu]
        fin_cases j
        · simp [k1, k3, (hzero _).1]
        · simp [k2.1, k4.1, (hzero _).2]
        · simp [k2.2, k4.2, (hzero _).2]
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', key, det_frameCoord,
        norm_eq_of_mem_sphere, one_pow, one_mul]
      rfl
  choose L hLd hLdet using hL
  let L' : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ := fun v =>
    if h : ∃ z ∈ S, meetingPoint z = v then L h.choose h.choose_spec.1 else 0
  have hL' : ∀ z (hz : z ∈ S), L' (meetingPoint z) = L z hz := fun z hz => by
    have h : ∃ w ∈ S, meetingPoint w = meetingPoint z := ⟨z, hz, rfl⟩
    simp only [L', dif_pos h]
    congr 1
    exact hinj h.choose_spec.1 hz h.choose_spec.2
  have hTprism : (T : Set (Fin 3 → ℝ)) ⊆ openPrism := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
    exact meetingPoint_mem (hint z hz).1 (hint z hz).2
  rw [crossingIndex, ← hpush, (crossingChart π hπ).chainIndex_push_eq_sum_sign G T hTmem F
    (fun _ _ => rfl) L' (fun q hq => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hq
      rw [hL' z hz]
      exact hLd z hz) (fun q hq => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hq
      rw [hL' z hz, hLdet z hz]
      exact hdet z hz)
    (singularChainsIn_mono (compl_subset_compl.2 hTprism) _ boundary_prismProduct_mem)
    (fun q hq => isLocalCycleAt_prismProduct (hTprism hq))]
  rw [Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun z hz => by rw [hL' z hz, hLdet z hz]

end Knot
