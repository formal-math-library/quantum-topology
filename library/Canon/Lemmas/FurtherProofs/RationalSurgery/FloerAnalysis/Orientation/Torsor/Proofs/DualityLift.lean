/-
Maps to the circle on a handlebody cut into a ball along discs.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.NodeFunction
import Canon.Lemmas.HeegaardFloer.AdmissibleCongr
import Canon.Lemmas.FurtherProofs.RationalSurgery.Topology.BruschlinskySurgery

/-!
# Lifts and extensions over a handlebody cut into a ball

Let a piece `H` of a space be the image of the closed ball under a map that identifies pairs of
discs of the sphere and nothing else.  The images of the discs form a system of discs, and off
them every map to the circle has a real lift, which comes from the one on the ball.  If the `N`-th
power of a map `θ` of the surface extends over `H` and `θ` has a real lift off the circles, the
`N`-th root of that extension on the ball takes the same value on the two discs of each pair, as
it does on their rims, so `θ` extends over `H` itself.

## Main results

* `FloerAnalysis.Orientation.exists_isDiscSystem_lift`: the discs and the lifts.
-/

open Set Function Topology Metric Filter
open scoped Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Orientation

open FurtherProofs.RationalSurgery
open Canon HeegaardFloer

variable {M : Type} [TopologicalSpace M] [T2Space M] {g : ℕ} {H S : Set M}
  {c : Fin g → Circle → M}

/-- The images of the pairs of discs. -/
private def cuts (P : CuttingMap H S fun i => range (c i)) : Set M :=
  P.toFun '' ⋃ p, P.disc p '' closedBall 0 1

omit [T2Space M] in
/-- Off the cuts a point has one preimage. -/
private theorem injective_off_cuts (P : CuttingMap H S fun i => range (c i)) {x y : (EuclideanSpace
    ℝ (Fin 3))}
    (hx : x ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1) (hy : y ∈ closedBall (0 :
        (EuclideanSpace ℝ (Fin 3))) 1)
    (h : P.toFun x = P.toFun y) (hn : P.toFun x ∉ cuts P) : x = y := by
  rcases P.eq_or_of_apply_eq hx hy h with e | ⟨i, b, z, hz, rfl, -⟩
  · exact e
  · exact absurd ⟨_, mem_iUnion.2 ⟨(i, b), z, hz, rfl⟩, rfl⟩ hn

/-- A continuous function on the ball gives one on the handlebody off the cuts. -/
private theorem exists_descend (P : CuttingMap H S fun i => range (c i)) {L : (EuclideanSpace ℝ
    (Fin 3)) → ℝ}
    (hL : ContinuousOn L (closedBall 0 1)) :
    ∃ f : M → ℝ, ContinuousOn f (H \ cuts P) ∧
      ∀ x ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1, P.toFun x ∉ cuts P → f (P.toFun x) = L x
          := by
  classical
  let f : M → ℝ := fun y => L (invFunOn P.toFun (closedBall 0 1) y)
  have hf : ∀ x ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1, P.toFun x ∉ cuts P → f (P.toFun x)
      = L x := by
    intro x hx hn
    have hex : ∃ a ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1, P.toFun a = P.toFun x := ⟨x,
        hx, rfl⟩
    exact congrArg L
      (injective_off_cuts P hx (invFunOn_mem hex) (invFunOn_eq hex).symm hn).symm
  refine ⟨f, continuousOn_iff_isClosed.2 fun t ht => ?_, hf⟩
  refine ⟨P.toFun '' (closedBall 0 1 ∩ L ⁻¹' t), ?_, ?_⟩
  · have hc : IsCompact (closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1 ∩ L ⁻¹' t) :=
      (isCompact_closedBall _ _).of_isClosed_subset
        (hL.preimage_isClosed_of_isClosed isClosed_closedBall ht) inter_subset_left
    exact (hc.image_of_continuousOn (P.continuousOn_toFun.mono inter_subset_left)).isClosed
  · ext y
    constructor
    · rintro ⟨hy, hyH, hyn⟩
      obtain ⟨x, hx, rfl⟩ := P.image_eq.ge hyH
      refine ⟨⟨x, ⟨hx, ?_⟩, rfl⟩, hyH, hyn⟩
      rw [mem_preimage, ← hf x hx hyn]
      exact hy
    · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, hyH, hyn⟩
      refine ⟨?_, hyH, hyn⟩
      rw [mem_preimage, hf x hx hyn]
      exact hxt

omit [T2Space M] in
/-- The map to the circle on the piece, seen on the ball, has a real lift. -/
private theorem exists_ball_lift (P : CuttingMap H S fun i => range (c i)) (θ : C(M, Circle)) :
    ∃ L : (EuclideanSpace ℝ (Fin 3)) → ℝ, ContinuousOn L (closedBall 0 1) ∧
      ∀ x ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1, θ (P.toFun x) = Circle.exp (2 * π * L x)
          := by
  have : ContractibleSpace (closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  let u : C(↥(closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1), Circle) := θ.comp
    ⟨fun x => P.toFun x, continuousOn_iff_continuous_domRestrict.1 P.continuousOn_toFun⟩
  obtain ⟨F, hF, hFu⟩ := (Bruschlinsky.isNull_of_contractibleSpace u).exists_continuousOn
  refine ⟨fun x => F x / (2 * π), hF.div_const _, fun x hx => ?_⟩
  have := hFu x hx
  rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0), ← this]
  rfl

/-- **Discs of a handlebody cut into a ball**: a disc system bounded by the circles off which
every map to the circle has a real lift. -/
theorem exists_isDiscSystem_lift {H' : Set M} (P : CuttingMap H S fun i => range (c i))
    (hS : H ∩ H' = S) (hc : ∀ i, IsEmbedding (c i)) :
    ∃ D : Fin g → closedBall (0 : ℂ) 1 → M, HasChernPairing.IsDiscSystem H H' c D ∧
      ∀ θ : C(M, Circle), ∃ f : M → ℝ, ContinuousOn f (H \ ⋃ i, range (D i)) ∧
        ∀ y ∈ H \ ⋃ i, range (D i), θ y = Circle.exp (2 * π * f y) := by
  let e : ℂ ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 2)) := Complex.orthonormalBasisOneI.repr
  have he : ∀ z : closedBall (0 : ℂ) 1, e z ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 2))) 1 := fun
      z => by
    simpa only [mem_closedBall_zero_iff, e.norm_map] using z.2
  let D : Fin g → closedBall (0 : ℂ) 1 → M := fun i z => P.toFun (P.disc (i, true) (e z))
  have hDc : ∀ i, Continuous (D i) := fun i =>
    P.continuousOn_toFun.comp_continuous
      ((P.continuousOn_disc _).comp_continuous (by fun_prop) he) fun z =>
        P.disc_mem_closedBall _ (he z)
  have hDH : ∀ i z, D i z ∈ H := fun i z =>
    P.image_eq.le (mem_image_of_mem _ (P.disc_mem_closedBall _ (he z)))
  have hDinj : ∀ i j z w, D i z = D j w → i = j ∧ z = w := fun i j z w h => by
    rcases P.eq_or_of_apply_eq (P.disc_mem_closedBall _ (he z)) (P.disc_mem_closedBall _ (he w)) h
      with h' | ⟨k, b, v, hv, h₁, h₂⟩
    · obtain ⟨h1, h2⟩ := P.disc_injective (he z) (he w) h'
      exact ⟨(Prod.ext_iff.1 h1).1, Subtype.ext (e.injective h2)⟩
    · have e1 := Prod.ext_iff.1 (P.disc_injective (he z) hv h₁).1
      have e2 := Prod.ext_iff.1 (P.disc_injective (he w) hv h₂).1
      simp [← show true = b from e1.2] at e2
  have hDemb : ∀ i, IsEmbedding (D i) := fun i =>
    ((hDc i).isClosedEmbedding fun z w h => (hDinj i i z w h).2).isEmbedding
  have hrim : ∀ i z, D i z ∈ H' ↔ ‖(z : ℂ)‖ = 1 := fun i z => by
    have h1 : D i z ∈ H' ↔ D i z ∈ S := by rw [← hS]; exact (and_iff_right (hDH i z)).symm
    rw [h1, P.mem_iff (P.disc_mem_closedBall _ (he z))]
    constructor
    · rintro ⟨-, h⟩
      refine le_antisymm (mem_closedBall_zero_iff.1 z.2) (not_lt.1 fun hlt => ?_)
      exact h (i, true) ⟨e z, by rwa [mem_ball_zero_iff, e.norm_map], rfl⟩
    · intro hz
      refine ⟨P.mapsTo_disc _ (he z), ?_⟩
      rintro p ⟨w, hw, h⟩
      obtain ⟨-, h2⟩ := P.disc_injective (ball_subset_closedBall hw) (he z) h
      rw [h2, mem_ball_zero_iff, e.norm_map, hz] at hw
      exact lt_irrefl _ hw
  let cb : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun u => ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hc₀ : ∀ i, IsEmbedding (D i ∘ cb) := fun i => (hDemb i).comp
    (cb.continuous.isClosedEmbedding fun u v h => Circle.ext (congrArg (fun z : closedBall (0 : ℂ)
        1 => (z : ℂ)) h)).isEmbedding
  have hD : HasChernPairing.IsDiscSystem H H' (fun i => D i ∘ cb) D :=
    ⟨fun i => ⟨hDemb i, range_subset_iff.2 (hDH i), hrim i, fun z u h => congrArg (D i)
      (Subtype.ext h : z = cb u)⟩, fun i j hij => disjoint_left.2 <| by
        rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
        exact hij (hDinj j i w z hw).1.symm⟩
  have hr : ∀ i, range (c i) = range (D i ∘ cb) := fun i => by
    rw [← show P.toFun '' (P.disc (i, true) '' sphere 0 1) = range (c i) from P.rim_eq (i, true)]
    ext y
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have hu : ‖e.symm v‖ = 1 := by rw [e.symm.norm_map]; exact mem_sphere_zero_iff_norm.1 hv
      refine ⟨⟨e.symm v, mem_sphere_zero_iff_norm.2 hu⟩, ?_⟩
      show P.toFun (P.disc (i, true) (e (e.symm v))) = _
      rw [e.apply_symm_apply]
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨e u, mem_sphere_zero_iff_norm.2 (by rw [e.norm_map, Circle.norm_coe]), rfl⟩, rfl⟩
  obtain ⟨D', hD', hU⟩ := hD.exists_of_range_eq hc₀ hc (τ := Equiv.refl _) hr
  refine ⟨D', hD', fun θ => ?_⟩
  have hcuts : cuts P = ⋃ i, range (D i) := by
    refine subset_antisymm ?_ (iUnion_subset fun i => range_subset_iff.2 fun z =>
      ⟨_, mem_iUnion.2 ⟨(i, true), e z, he z, rfl⟩, rfl⟩)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨i, b⟩, v, hv, rfl⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨i, ⟨e.symm v, by
      rwa [mem_closedBall_zero_iff, e.symm.norm_map, ← mem_closedBall_zero_iff]⟩, ?_⟩
    show P.toFun (P.disc (i, true) (e (e.symm v))) = _
    rw [e.apply_symm_apply]
    cases b
    exacts [P.apply_disc i v hv, rfl]
  rw [hU, ← hcuts]
  obtain ⟨L, hL, hθL⟩ := exists_ball_lift P θ
  obtain ⟨f, hf, hfL⟩ := exists_descend P hL
  refine ⟨f, hf, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := P.image_eq.ge hy.1
  rw [hθL x hx, hfL x hx hy.2]

end FurtherProofs.RationalSurgery.FloerAnalysis.Orientation

end
