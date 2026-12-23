/-
Potentials of a path transport on a simply connected covering and on the open stars of a
triangulation.
-/
import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.Covering.TransportPotential
import Canon.Lemmas.Gauge.CellTorsion.PotentialFrames
import Canon.Lemmas.Triangulation.HomologyVanishing
import Mathlib.Topology.Covering.Quotient

/-!
# Potentials on a covering and on open stars

Let `p : X → M` be a simply connected covering of a triangulated space with group `Γ`.  A path
transport `τ` of `M` has a potential `H` on `X`: the transport of the image of a path from `a` to
`b` is `H(a)⁻¹ H(b)`.  If `H(e₀) = 1`, then `H(γ e) = H(γ e₀) H(e)`.  A lift of a simplex to `X`
gives a potential of `τ` on the open star of the simplex that has the values of `H` on the lift.  If
a face of the lift of `s'` is `γ` times the lift of this face, the potential of `s'` is `H(γ e₀)`
times the potential of the face.

## Main results

* `PathTransport.exists_coverPotential`: the potential on the covering.
* `PathTransport.exists_liftPotential`: the potential of a lifted simplex.
* `PathTransport.liftPotential_eq_mul`: the potentials of a simplex and of its face.
-/

open Set AlgebraicTopology Gauge.IsReidemeisterTorsion

noncomputable section

namespace stdSimplex

variable {ι : Type*} [Fintype ι]

/-- The straight path between two points of a standard simplex. -/
def segmentPath (x y : stdSimplex ℝ ι) : Path x y where
  toFun t := ⟨fun i => (1 - (t : ℝ)) * x i + t * y i, fun i => add_nonneg
    (mul_nonneg (sub_nonneg.2 t.2.2) (x.2.1 i)) (mul_nonneg t.2.1 (y.2.1 i)), by
      have hx : ∑ i, x i = 1 := x.2.2
      have hy : ∑ i, y i = 1 := y.2.2
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy]
      ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fun_prop
  source' := Subtype.ext (funext fun i => by simp; rfl)
  target' := Subtype.ext (funext fun i => by simp; rfl)

/-- A coordinate that is non-zero at both ends is non-zero along the straight path. -/
theorem segmentPath_apply_ne_zero {x y : stdSimplex ℝ ι} {i : ι} (hx : x i ≠ 0) (hy : y i ≠ 0)
    (t : unitInterval) : segmentPath x y t i ≠ 0 := by
  have hx' : 0 < x i := (x.2.1 i).lt_of_ne hx.symm
  have hy' : 0 < y i := (y.2.1 i).lt_of_ne hy.symm
  refine ne_of_gt ?_
  change 0 < (1 - (t : ℝ)) * x i + t * y i
  rcases t.2.1.eq_or_lt with h | h
  · rw [← h]
    simpa using hx'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) hx'.le) (mul_pos h hy')

end stdSimplex

namespace TriangulationB

variable {M : Type*} [TopologicalSpace M] {T : TriangulationB M}

/-- A point of a simplex lies in the open star of the vertices at which its coordinates are not
zero. -/
theorem Simplex.toSingular_mem_openStarB {q : ℕ} (s : T.Simplex q) {x : stdSimplex ℝ (Fin (q + 1))}
    {t : Finset (Fin T.numVertices)} (ht : t ⊆ s.1) (hx : ∀ i, s.vertex i ∈ t → x i ≠ 0) :
    s.toSingular x ∈ openStarB T t := by
  refine mem_image_of_mem T.toHomeomorph fun v hv => ?_
  obtain ⟨i, rfl⟩ : ∃ i, s.vertex i = v := by
    have h : v ∈ Set.range s.vertex := by
      rw [show Set.range s.vertex = s.1 from Finset.range_orderEmbOfFin s.1 s.2.2]
      exact ht hv
    exact h
  have h : (stdSimplex.map s.vertex x : Fin T.numVertices → ℝ) (s.vertex i) = x i := by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      show (Finset.univ.filter fun j => s.vertex j = s.vertex i) = {i} by ext j; simp,
      Finset.sum_singleton]
  exact fun h0 => hx i hv (h.symm.trans h0)

end TriangulationB

namespace PathTransport

universe u v

variable {M X : Type u} [TopologicalSpace M] [TopologicalSpace X] {K : Type v} [Group K]
  {τ : PathTransport M K} {p : X → M} {Γ : Type*} [Group Γ] [MulAction Γ X]

/-- **The potential on the covering.**  On a simply connected space over `M` a path transport has a
potential with value `1` at a given point. -/
theorem exists_coverPotential [SimplyConnectedSpace X] (τ : PathTransport M K) (hp : Continuous p)
    (e₀ : X) : ∃ H : X → K, H e₀ = 1 ∧ ∀ {a b : X} (c : Path a b),
      τ.toFun (c.map hp) = (H a)⁻¹ * H b := by
  have : SimplyConnectedSpace (univ : Set X) :=
    (Homeomorph.Set.univ X).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨H, hH⟩ := (τ.comap ⟨p, hp⟩).exists_isPotentialOn univ
  exact ⟨_, inv_mul_cancel _, fun c => hH.const_mul (H e₀)⁻¹ c fun _ => mem_univ _⟩

variable {H : X → K}

/-- The potential on the covering at a point moved by a covering transformation. -/
theorem coverPotential_smul [PathConnectedSpace X] (hp : IsQuotientCoveringMap p Γ)
    (hH : ∀ {a b : X} (c : Path a b), τ.toFun (c.map hp.continuous) = (H a)⁻¹ * H b) {e₀ : X}
    (h1 : H e₀ = 1) (γ : Γ) (e : X) : H (γ • e) = H (γ • e₀) * H e := by
  have := hp.toContinuousConstSMul
  obtain ⟨c⟩ := PathConnectedSpace.joined e₀ e
  have h2 : (c.map (continuous_const_smul γ)).map hp.continuous =
      (c.map hp.continuous).cast (hp.map_smul γ) (hp.map_smul γ) :=
    Path.ext (funext fun t => hp.map_smul γ)
  have h3 := hH (c.map (continuous_const_smul γ))
  rw [h2, map_cast, hH c, h1, inv_one, one_mul] at h3
  rw [h3, mul_inv_cancel_left]

variable {T : TriangulationB M} {q : ℕ}

/-- A potential on the open star of some vertices of a simplex and the potential on the covering
have the same increments on a lift of the simplex. -/
theorem inv_mul_eq_of_lift (hp : Continuous p)
    (hH : ∀ {a b : X} (c : Path a b), τ.toFun (c.map hp) = (H a)⁻¹ * H b) (s : T.Simplex q)
    {L : C(stdSimplex ℝ (Fin (q + 1)), X)} (hL : ∀ x, p (L x) = s.toSingular x)
    {t : Finset (Fin T.numVertices)} (ht : t ⊆ s.1) {h : M → K}
    (hh : τ.IsPotentialOn (openStarB T t) h) {x y : stdSimplex ℝ (Fin (q + 1))}
    (hx : ∀ i, s.vertex i ∈ t → x i ≠ 0) (hy : ∀ i, s.vertex i ∈ t → y i ≠ 0) :
    (h (s.toSingular x))⁻¹ * h (s.toSingular y) = (H (L x))⁻¹ * H (L y) := by
  have h1 := hH ((stdSimplex.segmentPath x y).map L.continuous)
  have h2 := hh (((stdSimplex.segmentPath x y).map L.continuous).map hp) fun z => by
    change p (L (stdSimplex.segmentPath x y z)) ∈ _
    rw [hL]
    exact s.toSingular_mem_openStarB ht fun i hi =>
      stdSimplex.segmentPath_apply_ne_zero (hx i hi) (hy i hi) z
  rw [← hL, ← hL]
  exact h2.symm.trans h1

/-- The coordinates of the barycentre are not zero. -/
private theorem barycenter_ne_zero (i : Fin (q + 1)) :
    (stdSimplex.barycenter : stdSimplex ℝ (Fin (q + 1))) i ≠ 0 := by
  have h : (stdSimplex.barycenter : stdSimplex ℝ (Fin (q + 1))) i =
      (Fintype.card (Fin (q + 1)) : ℝ)⁻¹ := stdSimplex.barycenter_apply i
  rw [h]
  exact inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- **The potential of a lifted simplex.**  A lift `L` of a simplex to the covering gives a
potential on the open star of the simplex with the values of `H` on the interior of the lift. -/
theorem exists_liftPotential (hp : Continuous p)
    (hH : ∀ {a b : X} (c : Path a b), τ.toFun (c.map hp) = (H a)⁻¹ * H b) (s : T.Simplex q)
    {L : C(stdSimplex ℝ (Fin (q + 1)), X)} (hL : ∀ x, p (L x) = s.toSingular x) :
    ∃ h : M → K, τ.IsPotentialOn (openStarB T s.1) h ∧
      ∀ x : stdSimplex ℝ (Fin (q + 1)), (∀ i, x i ≠ 0) → h (s.toSingular x) = H (L x) := by
  obtain ⟨f, hf⟩ : ∃ f : M → K, τ.IsPotentialOn (openStarB T s.1) f := by
    have : SimplyConnectedSpace (openStarB T {s.vertex 0}) :=
      isSimplyConnected_openStarB_singleton T _
    obtain ⟨f, hf⟩ := τ.exists_isPotentialOn (openStarB T {s.vertex 0})
    exact ⟨f, hf.mono (openStar_anti T (Finset.singleton_subset_iff.2
      (Finset.orderEmbOfFin_mem _ _ _)))⟩
  set b : stdSimplex ℝ (Fin (q + 1)) := stdSimplex.barycenter
  refine ⟨_, hf.const_mul (H (L b) * (f (s.toSingular b))⁻¹), fun x hx => ?_⟩
  have h := inv_mul_eq_of_lift hp hH s hL subset_rfl hf (fun i _ => barycenter_ne_zero i)
    fun i _ => hx i
  rw [mul_assoc, h, mul_inv_cancel_left]

/-- **The potentials of a simplex and of its face.**  If the `i`-th face of the lift of a simplex is
`γ` times the lift of this face, the potential of the simplex is `H(γ e₀)` times the potential of
the face. -/
theorem liftPotential_eq_mul [PathConnectedSpace X] (hp : IsQuotientCoveringMap p Γ)
    (hH : ∀ {a b : X} (c : Path a b), τ.toFun (c.map hp.continuous) = (H a)⁻¹ * H b) {e₀ : X}
    (h1 : H e₀ = 1) (s : T.Simplex (q + 1)) {L' : C(stdSimplex ℝ (Fin (q + 2)), X)}
    (hL' : ∀ x, p (L' x) = s.toSingular x) (i : Fin (q + 2))
    {L : C(stdSimplex ℝ (Fin (q + 1)), X)} {γ : Γ} (hγ : ∀ x, L' (stdFace i x) = γ • L x)
    {h h' : M → K} (hh : τ.IsPotentialOn (openStarB T (s.face i).1) h)
    (hhL : ∀ x : stdSimplex ℝ (Fin (q + 1)), (∀ i, x i ≠ 0) →
      h ((s.face i).toSingular x) = H (L x))
    (hh' : τ.IsPotentialOn (openStarB T s.1) h')
    (hhL' : ∀ x : stdSimplex ℝ (Fin (q + 2)), (∀ i, x i ≠ 0) → h' (s.toSingular x) = H (L' x))
    {y : M} (hy : y ∈ openStarB T s.1) : h' y = H (γ • e₀) * h y := by
  have : LocallyPathConnectedSpace M :=
    T.toHomeomorph.symm.isOpenEmbedding.locallyPathConnectedSpace
      (X := T.complex.stdRealization)
  have hsub : (s.face i).1 ⊆ s.1 := Finset.erase_subset _ _
  set b : stdSimplex ℝ (Fin (q + 1)) := stdSimplex.barycenter
  set b' : stdSimplex ℝ (Fin (q + 2)) := stdSimplex.barycenter
  have hb' : s.toSingular b' ∈ openStarB T s.1 :=
    s.toSingular_mem_openStarB subset_rfl fun j _ => barycenter_ne_zero j
  obtain ⟨c, hc⟩ := (hh.mono (openStar_anti T hsub)).exists_const_mul hh'
    ((isOpen_openStar T _).isConnected_iff_isPathConnected.1
      ⟨⟨_, hb'⟩, isPreconnected_openStar T (mem_faces.2 s.2.1)⟩)
  have key := inv_mul_eq_of_lift hp.continuous hH s hL' hsub hh (x := stdFace i b) (y := b')
    (fun j hj => ?_) fun j _ => barycenter_ne_zero j
  · rw [s.toSingular_stdFace, hhL b barycenter_ne_zero, hγ, coverPotential_smul hp hH h1,
      ← hhL' b' barycenter_ne_zero, hc _ hb'] at key
    have h2 : H (γ • e₀) = c := by
      have h3 := congrArg (fun k => H (γ • e₀) * H (L b) * k * (h (s.toSingular b'))⁻¹) key
      simpa [mul_assoc] using h3
    rw [h2, hc y hy]
  · obtain ⟨k, rfl⟩ : ∃ k, i.succAbove k = j := Fin.exists_succAbove_eq fun h0 =>
      Finset.ne_of_mem_erase hj (congrArg s.vertex h0)
    rw [stdFace_apply_succAbove]
    exact barycenter_ne_zero k

end PathTransport
