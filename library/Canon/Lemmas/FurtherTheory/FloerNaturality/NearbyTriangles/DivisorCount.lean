/-
Maps of the triangle that meet divisors as holomorphic triangles do.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.OpenCount
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Windows

/-!
# Maps of the triangle that meet divisors openly

A holomorphic triangle meets the divisor of a point near a marked one finitely often, at most as
often as the multiplicity of its class, and a crossing persists when the point moves.  Triangles of
nearby complex structures of the surface, carried to one surface, have these properties too, though
they are not holomorphic for one complex structure.

## Main definitions

* `FurtherTheory.FloerNaturality.divisorPoints`: the points off the curves with divisors in the set
  of the data.
* `FurtherTheory.FloerNaturality.IsPositiveTriangle`: the properties.

## Main results

* `FurtherTheory.FloerNaturality.isPositiveTriangle_of_isHolomorphicIn`,
  `FurtherTheory.FloerNaturality.isPositiveTriangle_of_mem_triangleModuli`: holomorphic triangles.
* `FurtherTheory.FloerNaturality.IsPositiveTriangle.forall_exists_mem`: all divisors or none.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FloerNaturality

open FamilySpace (Family)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}

/-- The points off all curves whose divisors lie in the set of the data. -/
def divisorPoints : Set D.Surface :=
  {p | p ∉ ⋃ a, familySet D.curve a ∧ ∀ q : Fin D.d → D.Surface, (∃ k, q k = p) →
    SymmetricProductSpace.mk q ∈ Δ.nearDiagonal}

/-- The map `f` of the disc is a triangle of the class `ψ` that meets the divisor of each point of
`divisorPoints Δ` finitely often inside, at most as often as the multiplicity of the class, and
near every such crossing also the divisors of the nearby points. -/
structure IsPositiveTriangle {x y v : SymmetricProductSpace D.Surface D.d}
    (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v)
    (f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) : Prop where
  /-- It is a triangle of the class. -/
  whitney : ∃ h : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x y v f, Quot.mk _ ⟨f, h⟩ = ψ
  /-- It meets the divisors at most as often as the multiplicity. -/
  count : ∀ p ∈ divisorPoints Δ, ∀ n, IsTriangleMultiplicity p ψ n →
    {z ∈ ball (0 : ℂ) 1 | p ∈ SymmetricProductSpace.points (diskExtension f z)}.Finite ∧
      ({z ∈ ball (0 : ℂ) 1 | p ∈ SymmetricProductSpace.points (diskExtension f z)}.ncard : ℤ) ≤ n
  /-- Crossings persist when the point moves. -/
  persist : ∀ p ∈ divisorPoints Δ, ∀ z ∈ ball (0 : ℂ) 1,
    p ∈ SymmetricProductSpace.points (diskExtension f z) → ∀ O ∈ 𝓝 z, ∀ᶠ p' in 𝓝 p,
      ∃ w ∈ O, p' ∈ SymmetricProductSpace.points (diskExtension f w)

variable {Δ} {x y v : SymmetricProductSpace D.Surface D.d}
  {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x y v}
  {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- Triangles that are holomorphic in the set of the data have the properties. -/
theorem isPositiveTriangle_of_isHolomorphicIn
    (hW : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v f) (hhol : Bubble.IsHolomorphicIn Δ.nearDiagonal f) :
    IsPositiveTriangle Δ (Quot.mk _ ⟨f, hW⟩ : TriangleClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v) f := by
  obtain ⟨hV, -, -, -⟩ := Δ.data_conditions
  have hcount : ∀ p ∈ divisorPoints Δ, ∀ n, IsTriangleMultiplicity p (Quot.mk _ ⟨f, hW⟩ :
      TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x y v) n →
      {z ∈ ball (0 : ℂ) 1 | p ∈ SymmetricProductSpace.points (diskExtension f z)}.Finite ∧
        ({z ∈ ball (0 : ℂ) 1 | p ∈ SymmetricProductSpace.points (diskExtension f z)}.ncard : ℤ) ≤
          n := fun p hp n hn => by
    obtain ⟨G, hG, hGl, hwind⟩ := (isTriangleMultiplicity_mk_iff (D.notMem_circle hp.1 i)
      (D.notMem_circle hp.1 j) (D.notMem_circle hp.1 l) hW).1 hn
    refine Polygon.finite_and_ncard_le_of_hasWinding
      (J := fun _ _ => Complex.I • ContinuousLinearMap.id ℝ (Fin D.d → ℂ)) hV
      (by rintro _ ⟨q, hq, rfl⟩; exact hp.2 q hq) (fun _ _ _ _ _ => rfl) hhol.contMDiffOn
      hhol.equation (fun z hz => ?_) hG hGl hwind
    rintro ⟨q, ⟨k, hk⟩, hq⟩
    exact (triangle_boundary_off (D.notMem_circle hp.1 i) (D.notMem_circle hp.1 j)
      (D.notMem_circle hp.1 l) hW).2 z (mem_sphere_zero_iff_norm.2 hz) q
      (by rw [hq, diskExtension, dif_pos z.2]) k hk
  refine ⟨⟨hW, rfl⟩, hcount, fun p hp z hz hpz O hO => ?_⟩
  obtain ⟨n, hn⟩ := exists_isTriangleMultiplicity (D.notMem_circle hp.1 i)
    (D.notMem_circle hp.1 j) (D.notMem_circle hp.1 l) (Quot.mk _ ⟨f, hW⟩ :
      TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x y v)
  have hfin := (hcount p hp n hn).1
  obtain ⟨r, hr, hrsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hO (inter_mem
    (isOpen_ball.mem_nhds hz)
    ((hfin.subset (sdiff_subset (t := {z}))).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)))
  have hc : ContinuousOn (diskExtension f) (closedBall z r) :=
    StripDisc.continuousOn_diskExtension.mono fun w hw => ball_subset_closedBall (hrsub hw).2.1
  refine (Bubble.eventually_exists_mem_points (l := 𝓝 p) (f := fun _ => diskExtension f)
    (g := diskExtension f) (q := id) hV hr ?_ hpz (fun w hw hpw => by_contra fun hne =>
      (hrsub hw).2.2 ⟨⟨(hrsub hw).2.1, hpw⟩, hne⟩) hc
    (fun w hw => (hc w hw).tendsto.comp tendsto_snd) tendsto_id
    (Eventually.of_forall fun _ w hw => ?_)).mono fun p' ⟨w, hw, hpw⟩ =>
      ⟨w, (hrsub (ball_subset_closedBall hw)).1, hpw⟩
  · obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective (diskExtension f z)
    rw [← ht]
    exact hp.2 t (SymmetricProductSpace.mem_points_mk.1 (ht.symm ▸ hpz))
  · have hwb := (hrsub (ball_subset_closedBall hw)).2.1
    exact ⟨((hhol.contMDiffOn w hwb).contMDiffAt (isOpen_ball.mem_nhds hwb)).mdifferentiableAt
      (by simp), hhol.equation w hwb⟩

/-- The holomorphic triangles of the data have the properties. -/
theorem isPositiveTriangle_of_mem_triangleModuli
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {T : ℝ} {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
    (hf : f ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ) : IsPositiveTriangle Δ ψ f := by
  obtain ⟨hW, rfl, -⟩ := id hf
  exact isPositiveTriangle_of_isHolomorphicIn hW (Δ.isHolomorphicIn_of_triangle hfam hf)

namespace IsPositiveTriangle

/-- No divisor is met over the circle. -/
theorem notMem_points_of_norm (hf : IsPositiveTriangle Δ ψ f) {p : D.Surface}
    (hp : p ∉ ⋃ a, familySet D.curve a) {z : ℂ} (hz : ‖z‖ = 1) :
    p ∉ SymmetricProductSpace.points (diskExtension f z) := by
  rw [StripDisc.diskExtension_apply (mem_closedBall_zero_iff.2 hz.le)]
  exact (triangle_boundary_off (D.notMem_circle hp i) (D.notMem_circle hp j)
    (D.notMem_circle hp l) hf.whitney.choose).1 _ hz

/-- **All divisors or none.**  In every turned and translated chart the map meets the divisors of a
connected set of points of `divisorPoints Δ` all or none in a compact part of the strip on whose
boundary it meets none. -/
theorem forall_exists_mem (hf : IsPositiveTriangle Δ ψ f) {r : ℂ} (hr : ‖r‖ = 1) (τ : ℝ)
    {P : Set D.Surface} (hPd : P ⊆ divisorPoints Δ) (hP : IsPreconnected P) {Q : Set (ℝ × ℝ)}
    (hQ : IsCompact Q) (hQS : Q ⊆ Icc (0 : ℝ) 1 ×ˢ univ)
    (hin : ∀ q ∈ P, ∀ y ∈ Q, q ∈ SymmetricProductSpace.points
      (Bubble.shiftTime (cornerForm r (diskExtension f)) τ y) → y ∈ interior Q)
    {q : D.Surface} (hq : q ∈ P) {y₀ : ℝ × ℝ} (hy₀ : y₀ ∈ Q) (hqy : q ∈ SymmetricProductSpace.points
      (Bubble.shiftTime (cornerForm r (diskExtension f)) τ y₀)) {p : D.Surface} (hp : p ∈ P) :
    ∃ y' ∈ interior Q, p ∈ SymmetricProductSpace.points
      (Bubble.shiftTime (cornerForm r (diskExtension f)) τ y') := by
  have : CompactSpace D.Surface := inferInstance
  set Φ := Complex.equivRealProdCLM with hΦ
  have hr0 : r ≠ 0 := fun h => by simp [h] at hr
  have hint : interior (Φ ⁻¹' Q) = Φ ⁻¹' interior Q :=
    (Φ.toHomeomorph.preimage_interior Q).symm
  have hval : ∀ w : ℂ, (Bubble.shiftTime (cornerForm r (diskExtension f)) τ ∘ Φ) w =
      diskExtension f (discChart r (w + τ * I)) := fun w => by
    simp only [Function.comp_apply, hΦ, Complex.equivRealProdCLM_apply, Bubble.shiftTime,
      cornerForm]
    congr 2
    apply Complex.ext <;> simp
  have hiQ : interior Q ⊆ Ioo (0 : ℝ) 1 ×ˢ univ := by
    refine (interior_mono hQS).trans ?_
    rw [interior_prod_eq, interior_Icc, interior_univ]
  obtain ⟨w, hw, hpw⟩ := Bubble.forall_exists_mem_points_of_nhds
    (f := Bubble.shiftTime (cornerForm r (diskExtension f)) τ ∘ Φ) (Q := Φ ⁻¹' Q)
    (Φ.toHomeomorph.isCompact_preimage.2 hQ) hP
    (((continuousOn_cornerForm_diskExtension f hr).comp (f := fun y : ℝ × ℝ => (y.1, y.2 + τ))
      (Continuous.continuousOn (by fun_prop)) fun z hz => ⟨(hQS hz).1, mem_univ _⟩).comp
        Φ.continuous.continuousOn fun w hw => hw)
    (fun q hq w hw hqw => by
      have hwi := hin q hq (Φ w) hw hqw
      refine ⟨by rw [hint]; exact hwi, ?_⟩
      have hwre : w.re ∈ Ioo (0 : ℝ) 1 := by simpa [hΦ] using (hiQ hwi).1
      have hre : (w + τ * I).re ∈ Ioo (0 : ℝ) 1 := by simpa using hwre
      rw [hval] at hqw
      have hball : discChart r (w + τ * I) ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.2 (norm_discChart_lt hr hre)
      have hinv : ∀ ζ ∈ ball (0 : ℂ) 1, ‖r⁻¹ * ζ‖ < 1 := fun ζ hζ => by
        rw [norm_mul, norm_inv, hr, inv_one, one_mul]
        exact mem_ball_zero_iff.1 hζ
      have hc : ContinuousAt (fun ζ : ℂ => Φ (stripInv (r⁻¹ * ζ) - τ * I))
          (discChart r (w + τ * I)) := by
        refine Φ.continuous.continuousAt.comp (ContinuousAt.sub ?_ continuousAt_const)
        refine ContinuousAt.comp (g := stripInv) ?_ (by fun_prop)
        refine continuousOn_stripInv.continuousAt ?_
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hinv _ hball))] with ζ hζ
        refine ⟨ball_subset_closedBall hζ, fun h => ?_⟩
        have hn := mem_ball_zero_iff.1 hζ
        rcases h with h | h <;> rw [h] at hn <;> simp at hn
      have hback : stripInv (r⁻¹ * discChart r (w + τ * I)) - τ * I = w := by
        rw [discChart, inv_mul_cancel_left₀ hr0, stripInv_stripMap (Ioo_subset_Icc_self hre)]
        ring
      have hO : {ζ : ℂ | Φ (stripInv (r⁻¹ * ζ) - τ * I) ∈ interior Q} ∩ ball 0 1 ∈
          𝓝 (discChart r (w + τ * I)) := by
        refine inter_mem (hc.preimage_mem_nhds ?_) (isOpen_ball.mem_nhds hball)
        simp only [hback]
        exact isOpen_interior.mem_nhds hwi
      filter_upwards [hf.persist q (hPd hq) _ hball hqw _ hO] with p' ⟨ζ, ⟨hζ, hζb⟩, hpζ⟩
      refine ⟨stripInv (r⁻¹ * ζ) - τ * I, by rw [hint]; exact hζ, ?_⟩
      rw [hval, sub_add_cancel, discChart, stripMap_stripInv (hinv ζ hζb),
        mul_inv_cancel_left₀ hr0]
      exact hpζ)
    hq (z₁ := Φ.symm y₀) (by simpa using hy₀) (by simpa using hqy) p hp
  exact ⟨Φ w, (hint ▸ hw : w ∈ Φ ⁻¹' interior Q), hpw⟩

end IsPositiveTriangle

end FurtherTheory.FloerNaturality
