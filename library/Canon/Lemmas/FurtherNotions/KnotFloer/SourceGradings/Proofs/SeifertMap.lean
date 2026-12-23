/-
The knot of a link of the three-sphere has a Seifert framing.
-/
import Canon.Lemmas.FloerTheory.InfinityLarge.Proofs.Frame
import Canon.Lemmas.FloerTheory.MeridianDescent.PushedKnot
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.FurtherTheorems.TorresFormula.OrientedTube
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.CircleMap
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Compact
import Canon.Lemmas.Topology.CircleLift

/-!
# Seifert framings of the knot of a link

The complement of an oriented link of the 3-sphere has a map to the circle of degree one on every
meridian.  Such a map goes through the one-handles that join the components, so the knot of the link
has one, and a tube about the knot has one parallel on which the map has degree zero.

## Main results

* `Knot.Tube.exists_turnsOnce`: the map of a link of the sphere.
* `Knot.Tube.TurnsOnce.exists_isSeifertMap`: the framing of a knot.
* `FurtherNotions.KnotFloer.IsKnotification.exists_isSeifertMap`: the knot of a link of the sphere.
-/

open scoped Manifold ContDiff Real
open Set Metric Function FundamentalGroup Manifold3
open FloerTheory.InfinityLarge FloerTheory.MeridianDescent

noncomputable section

namespace Knot.Tube

/-- **The total linking number.**  About an oriented link of the sphere a map to the circle turns
once. -/
theorem exists_turnsOnce {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (T : Tube L) (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ u, T.TurnsOnce u := by
  classical
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace L.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_complement_of_tube T)
  let y₀ : L.complement := Classical.arbitrary _
  let P : ∀ i, Path (T.basePoint i) y₀ := fun i => PathConnectedSpace.somePath _ _
  obtain ⟨ξ, hξ, -⟩ := T.exists_monoidHom_linkingMatrix hT P fun _ => (1 : ℤ)
  obtain ⟨v, hv⟩ := exists_circleMap_degree y₀ ξ
  have hu (x : L.complement) :
      (if hx : (x : sphere _ _) ∈ L.complement then v ⟨x, hx⟩ else 1) = v x := dif_pos x.2
  have huc : ContinuousOn (fun x => if hx : x ∈ L.complement then v ⟨x, hx⟩ else 1) L.carrierᶜ :=
    continuousOn_iff_continuous_domRestrict.2 (v.continuous.congr fun x => (hu x).symm)
  refine ⟨_, huc, fun c t => (T.winding_eq huc c t 0 one_pos one_pos).trans
    ((Circle.winding_eq_degree zero_le_one (huc.comp
      ((T.continuous c).comp (by fun_prop)).continuousOn fun w hw =>
        T.mem_complement c 0 (ne_of_mem_sphere hw one_ne_zero))).trans ?_)⟩
  obtain ⟨ℓ, hℓ, hℓ'⟩ := T.exists_meridianCurve c
  have h := hv _ ℓ ((representsLoop_mulEquivOfPath_iff (P c)).2 (representsLoop_fromPath _ ℓ hℓ'))
  rw [hξ] at h
  refine Eq.trans (congrArg Circle.degree (ContinuousMap.ext fun z => ?_)) h
  refine Eq.trans ?_ (hu (ℓ z))
  simp [hℓ]

/-- **The Seifert framing.**  A map to the circle that turns once about a knot has degree zero on
one parallel. -/
theorem TurnsOnce.exists_isSeifertMap {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {K : Link (𝓡 3) Y 1} {T : Tube K} {u : Y → Circle}
    (hu : T.TurnsOnce u) :
    ∃ (k : ℤ) (v : C(↥K.complement, Circle)), IsSeifertMap (T.twist fun _ => k) v := by
  have hmem (p : ℝ × ℝ) : T 0 (p.1, (Circle.exp p.2 : ℂ)) ∈ K.carrierᶜ :=
    T.mem_complement 0 _ (Circle.coe_ne_zero _)
  let G : C(ℝ × ℝ, Circle) := ⟨fun p => u (T 0 (p.1, (Circle.exp p.2 : ℂ))),
    hu.continuousOn.comp_continuous ((T.continuous 0).comp (by fun_prop)) hmem⟩
  obtain ⟨r, hr⟩ := Circle.exp_surjective (G 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts G 0 r hr
  replace hF (p : ℝ × ℝ) : Circle.exp (F p) = G p := congrFun hF p
  -- the degrees on the meridian and on the parallel
  have hm (a b : ℝ) : F (a, b + 2 * π) = F (a, b) + 2 * π := by
    have hc : ContinuousOn (fun w => u (T 0 (a, w))) (sphere 0 1) :=
      hu.continuousOn.comp ((T.continuous 0).comp (by fun_prop)).continuousOn fun w hw =>
        T.mem_complement 0 _ (ne_of_mem_sphere hw one_ne_zero)
    have h1 := Circle.lift_add_two_pi (f := ⟨_, Circle.continuous_loop zero_le_one hc⟩)
      (F := fun b => F (a, b)) (by fun_prop) (fun b => by simp [hF, G]) b
    rwa [← Circle.winding_eq_degree zero_le_one hc, hu.winding_eq_one, Int.cast_one, one_mul] at h1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ a b, F (a + 2 * π, b) = F (a, b) + k * (2 * π) := by
    have h1 (p : ℝ × ℝ) : Circle.exp (F (p + (2 * π, 0))) = Circle.exp (F p) := by
      rw [hF, hF]
      simp [G, T.periodic 0 _ _]
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (h1 0)
    refine ⟨k, fun a b => ?_⟩
    have h2 := Circle.lift_add_eq F.continuous h1 (a, b)
    rw [zero_add] at hk
    rw [hk] at h2
    simpa using h2
  have hmn (a b : ℝ) (n : ℤ) : F (a, b + n * (2 * π)) = F (a, b) + n * (2 * π) := by
    have h1 : Periodic (fun b => F (a, b) - b) (2 * π) := fun b => by
      simp only [hm]
      ring
    linarith [h1.int_mul n b]
  have hkn (a b : ℝ) (n : ℤ) : F (a + n * (2 * π), b) = F (a, b) + n * (k * (2 * π)) := by
    have h1 : Periodic (fun a => F (a, b) - k * a) (2 * π) := fun a => by
      simp only [hk]
      ring
    linarith [h1.int_mul n a]
  refine ⟨-k, ⟨fun y => u y, hu.continuousOn.domRestrict⟩, fun c A B p q hA hB hAp hBp hc => ?_⟩
  refine Circle.degree_eq_of_lift (F := fun s => F (A s, B s + (-k : ℤ) * A s)) (by fun_prop)
    (fun s => ?_) (t := 0) ?_
  · rw [hF]
    refine congrArg u (Eq.trans ?_ (hc s).symm)
    rw [Circle.coe_exp, Circle.coe_exp, show Complex.exp ((B s : ℂ) * Complex.I) =
      Complex.exp (((0 : ℝ) : ℂ) + (B s : ℂ) * Complex.I) by simp, Knot.Tube.twist_apply_exp]
    simp
  · simp only [hAp, hBp]
    rw [show B 0 + p * (2 * π) + (-k : ℤ) * (A 0 + q * (2 * π)) =
      B 0 + (-k : ℤ) * A 0 + (p - k * q : ℤ) * (2 * π) by push_cast; ring, hmn, hkn]
    push_cast
    ring

end Knot.Tube

namespace FurtherNotions.KnotFloer

/-- If a map to the circle turns once about a link, so does one about the knot of the link. -/
theorem IsKnotification.exists_turnsOnce {X Y : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] [TopologicalSpace Y]
    [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {l : ℕ}
    {o' : Manifold.Orientation (𝓡 3) X} {L : Knot.Link (𝓡 3) X l}
    {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} (h : IsKnotification o K o' L) :
    ∀ [CompactSpace X] [ConnectedSpace X] {T : Knot.Tube L}, T.PreservesOrientation o' →
      (∃ u, T.TurnsOnce u) →
        ∃ T' : Knot.Tube K, T'.PreservesOrientation o ∧ ∃ u, T'.TurnsOnce u := by
  induction h with
  | knot => exact fun hT hu => ⟨_, hT, hu⟩
  | @join l X _ _ _ _ o₀ L X₁ _ _ _ _ o₁ L₁ h _ ih =>
    intro _ _ T hT ⟨u, hu⟩
    obtain ⟨_, _⟩ := h.compactSpace_connectedSpace
    obtain ⟨T₁, hT₁⟩ := FurtherTheorems.TorresFormula.exists_tube_preservesOrientation L₁ o₁
    exact ih hT₁ (h.exists_turnsOnce hT hu hT₁)

/-- **The knot of a link of the sphere has a Seifert framing.** -/
theorem IsKnotification.exists_isSeifertMap {l : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
    (h : IsKnotification o K (Manifold.sphereOrientation 3) L) :
    ∃ T : Knot.Tube K, T.PreservesOrientation o ∧
      ∃ u : C(↥K.complement, Circle), IsSeifertMap T u := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨T, hT⟩ := FurtherTheorems.TorresFormula.exists_tube_preservesOrientation L
    (Manifold.sphereOrientation 3)
  obtain ⟨T', hT', u, hu⟩ := h.exists_turnsOnce hT (T.exists_turnsOnce hT)
  obtain ⟨k, v, hv⟩ := hu.exists_isSeifertMap
  exact ⟨_, fun i => Knot.Tube.twist_preserves _ (hT' i), v, hv⟩

end FurtherNotions.KnotFloer
