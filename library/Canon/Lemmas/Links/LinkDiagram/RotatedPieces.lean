/-
Connected pieces of a plane diagram that come back to their place before a full turn.
-/
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.RotationParity
import Canon.Lemmas.Surface.SimpleLoopDegree
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# Connected pieces under a rotation

If a rotation of finite order, other than the identity, carries a compact connected set off the
origin into itself, then the set surrounds the origin, and it meets its image under every rotation
of finite order.

For a plane diagram that a rotation carries to itself this holds for its connected pieces, which are
those of its code.

## Main results

* `Published.LinkDiagram.nonempty_inter_image_mul`: the invariant set meets its rotations.
* `Published.LinkDiagram.planeRotation_iterate_mem_connectedComponentIn`: a component that comes
  back to its place before a full turn is carried to itself by every turn.
* `Published.LinkDiagram.mem_ball_iff_mem_connectedComponentIn`: the connected pieces of a plane
  diagram and of its code.
-/

namespace Published.LinkDiagram

open Set
open _root_.Diagram

/-- A compact connected set of nonzero complex numbers that a root of unity other than `1` carries
into itself meets its multiples by all roots of unity. -/
theorem nonempty_inter_image_mul {K : Set ℂ} (hK : IsCompact K) (hc : IsConnected K)
    (h0 : (0 : ℂ) ∉ K) {ζ η : ℂ} {q : ℕ} (hq : q ≠ 0) (hζ : ζ ^ q = 1) (hζ1 : ζ ≠ 1)
    (hmaps : ∀ z ∈ K, ζ * z ∈ K) (hη : η ^ q = 1) : (K ∩ (η * ·) '' K).Nonempty := by
  have hη0 : η ≠ 0 := fun e => by simp [e, zero_pow hq] at hη
  refine Surface.SimpleLoop.nonempty_inter_image hK hc h0 ?_ (Homeomorph.mulLeft₀ η hη0) (by simp)
    hq fun z => by rw [Homeomorph.coe_mulLeft₀, mul_left_iterate_apply, hη, one_mul]
  by_contra hnb
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 hc
  -- otherwise the points of the set have a continuous argument
  let ι : C(K, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι (y : K) : ι y ≠ 0 := fun e => h0 (e ▸ y.2)
  have hr : range ι = K := Subtype.range_val
  obtain ⟨θ, hθ⟩ := Circle.exists_lift_of_nullhomotopic _
    (Surface.SimpleLoop.nullhomotopic_directionFrom_of_not_isBounded ι hι (by rwa [hr]))
  let S (y : K) : K := ⟨ζ * y, hmaps y y.2⟩
  have hS : Continuous S := by fun_prop
  have hζn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ hq
  have hexp : Complex.exp (ζ.arg * Complex.I) = ζ := by
    simpa [hζn] using Complex.norm_mul_exp_arg_mul_I ζ
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun y => θ (S y))
    (G := fun y => θ y + ζ.arg) (by fun_prop) (by fun_prop) fun y => by
      rw [Circle.exp_add, hθ, hθ]
      apply Circle.ext
      rw [Circle.coe_mul, Surface.Disc.coe_directionFrom, Surface.Disc.coe_directionFrom,
        Circle.coe_exp, hexp, sub_zero, sub_zero]
      show ζ * (y : ℂ) / ‖ζ * (y : ℂ)‖ = y / ‖(y : ℂ)‖ * ζ
      rw [norm_mul, hζn, one_mul]
      ring
  obtain ⟨y⟩ : Nonempty K := inferInstance
  have hk (k : ℕ) : θ (S^[k] y) = θ y + k * (ζ.arg + m * (2 * Real.pi)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', hm, ih]
      push_cast
      ring
  have hSq : S^[q] y = y := Subtype.ext <| by
    have h := Function.Semiconj.iterate_right (f := Subtype.val) (ga := S) (gb := (ζ * ·))
      (fun _ => rfl) q y
    rw [h, mul_left_iterate_apply, hζ, one_mul]
  have h1 := hk q
  rw [hSq, left_eq_add, mul_eq_zero, Nat.cast_eq_zero, or_iff_right hq] at h1
  apply hζ1
  rw [← hexp, Complex.exp_eq_one_iff]
  refine ⟨-m, ?_⟩
  rw [eq_neg_of_add_eq_zero_left h1]
  push_cast
  ring

/-- If some of the turns by `2π / p`, but no full turn, take a point of an invariant compact set off
the origin to the connected component of this point, then any number of turns does. -/
theorem planeRotation_iterate_mem_connectedComponentIn {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hX : IsCompact X) (h0 : 0 ∉ X) {p : ℕ} (hp : p ≠ 0)
    (hR : MapsTo (planeRotation (2 * Real.pi / p)) X X) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ X)
    {k : ℕ} (hk : ¬ p ∣ k)
    (h : (planeRotation (2 * Real.pi / p))^[k] x ∈ connectedComponentIn X x) (j : ℕ) :
    (planeRotation (2 * Real.pi / p))^[j] x ∈ connectedComponentIn X x := by
  set R := planeRotation (2 * Real.pi / p)
  set K := connectedComponentIn X x
  have hξ := Complex.isPrimitiveRoot_exp p hp
  set ξ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hKX : K ⊆ X := connectedComponentIn_subset X x
  have hKc : IsConnected K := isConnected_connectedComponentIn_iff.2 hx
  have hK : IsCompact K := hX.of_isClosed_subset (isClosed_of_closure_subset
    (hKc.isPreconnected.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx)) (closure_minimal hKX hX.isClosed))) hKX
  -- a turn that takes one point of the component to the component takes all of it there
  have hmaps {m : ℕ} {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ K) (hm : R^[m] y ∈ K) :
      MapsTo R^[m] K K := by
    have h1 := (hKc.isPreconnected.image _ (R.continuous.iterate m).continuousOn)
      |>.subset_connectedComponentIn (mem_image_of_mem _ hy)
        ((image_mono hKX).trans (hR.iterate m).image_subset)
    rwa [← connectedComponentIn_eq hm, image_subset_iff] at h1
  have hRξ (m : ℕ) (y : EuclideanSpace ℝ (Fin 2)) :
      planeToComplex (R^[m] y) = ξ ^ m * planeToComplex y := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', planeToComplex_planeRotation, ih, pow_succ', ← mul_assoc]
  obtain ⟨_, ⟨u, hu, rfl⟩, ⟨_, ⟨y, hy, rfl⟩, e⟩⟩ := nonempty_inter_image_mul
    (hK.image planeToComplex.continuous) (hKc.image _ planeToComplex.continuous.continuousOn)
    (fun ⟨y, hy, e⟩ => h0 (planeToComplex_injective (e.trans (map_zero _).symm) ▸ hKX hy)) hp
    (ζ := ξ ^ k) (η := ξ ^ j) (by rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow])
    (mt (hξ.pow_eq_one_iff_dvd k).1 hk) (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, hmaps (mem_connectedComponentIn hx) h hy, hRξ k y⟩)
    (by rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow])
  have he : R^[j] y = u := planeToComplex_injective ((hRξ j y).trans e)
  exact hmaps hy (he ▸ hu) (mem_connectedComponentIn hx)

variable {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n} {comp : P.Dart → Fin n}
  {par : P.Dart → ℝ}

/-- If one crossing on a curve of a plane diagram is joined by arcs to a given crossing, so is every
other. -/
theorem mem_ball_of_comp_eq (h : P.IsMarking o D comp par) {d d' : P.Dart} (e : comp d = comp d')
    {c : P.Crossing} (hd : d.1 ∈ P.ball c P.numCrossings) : d'.1 ∈ P.ball c P.numCrossings := by
  have hle : StateCircles.circleSetoid P.edge P.opp ≤
      Setoid.ker fun x => x.1 ∈ P.ball c P.numCrossings :=
    StateCircles.circleSetoid_le (fun x => propext ⟨fun hx => P.ball_closed c hx ⟨x.2, rfl⟩,
      fun hx => P.ball_closed c hx (P.adj_symm ⟨x.2, rfl⟩)⟩) fun x => rfl
  exact (hle (h.rel_of_comp_eq e)).mp hd

/-- The crossings that are joined to a given one by arcs are those in its connected component of
the plane diagram. -/
theorem mem_ball_iff_mem_connectedComponentIn (h : P.IsMarking o D comp par) (c c' : P.Crossing) :
    c' ∈ P.ball c P.numCrossings ↔ D (comp (c', 0)) (par (c', 0)) ∈
      connectedComponentIn (⋃ i, range (D i)) (D (comp (c, 0)) (par (c, 0))) := by
  have hmem (d : P.Dart) : D (comp (d.1, 0)) (par (d.1, 0)) ∈ range (D (comp d)) :=
    ⟨par d, h.apply_dart_eq d⟩
  have hsub (i : Fin n) : range (D i) ⊆ ⋃ i, range (D i) := subset_iUnion (fun i => range (D i)) i
  constructor <;> intro hc
  · rw [P.mem_ball_iff] at hc
    induction hc with
    | refl => exact mem_connectedComponentIn (hsub _ (hmem (c, 0)))
    | @tail a b _ hab ih =>
      obtain ⟨i, rfl⟩ := hab
      rw [connectedComponentIn_eq ih]
      refine (isPreconnected_range (D.contDiff
        (comp (a, i))).continuous).subset_connectedComponentIn (hmem (a, i)) (hsub _) ?_
      rw [← h.comp_edge]
      exact hmem (P.edge (a, i))
  · -- the curves through the crossings that are joined to the given one
    let I : Set (Fin n) := {i | ∃ d, d.1 ∈ P.ball c P.numCrossings ∧ comp d = i}
    have hclosed (J : Set (Fin n)) : IsClosed (⋃ i ∈ J, range (D i)) :=
      J.toFinite.isClosed_biUnion fun i _ => ((D.periodic i).compact_of_continuous (by positivity)
        (D.contDiff i).continuous).isClosed
    -- a curve through a crossing contains a dart there
    have hdart {c : P.Crossing} {i : Fin n} {s : ℝ} (e : D i s = D (comp (c, 0)) (par (c, 0))) :
        ∃ a, comp (c, a) = i := by
      rcases D.sameParam_or_sameParam (h.2.1 c).1 e (h.2.1 c).2 with h1 | h1
      exacts [⟨0, h1.1.symm⟩, ⟨1, h1.1.symm⟩]
    have hI {c' : P.Crossing} {i : Fin n} {s : ℝ} (hi : i ∈ I)
        (e : D i s = D (comp (c', 0)) (par (c', 0))) : c' ∈ P.ball c P.numCrossings := by
      obtain ⟨d, hd, rfl⟩ := hi
      obtain ⟨a, ha⟩ := hdart e
      exact mem_ball_of_comp_eq h ha.symm hd
    have hdisj : (⋃ i ∈ I, range (D i)) ∩ ⋃ i ∈ Iᶜ, range (D i) = ∅ := by
      rw [← disjoint_iff_inter_eq_empty, disjoint_left]
      intro x hx hx'
      simp only [mem_iUnion, exists_prop] at hx hx'
      obtain ⟨i, hi, s, rfl⟩ := hx
      obtain ⟨j, hj, t, e⟩ := hx'
      obtain ⟨c'', -, hc''⟩ := h.2.2.2.2.1.surjOn
        (D.mem_crossings e fun hs => hj (hs.1 ▸ hi))
      obtain ⟨b, hb⟩ := hdart hc''.symm
      exact hj ⟨(c'', b), hI hi (e.symm.trans hc''.symm), hb⟩
    have hcov : connectedComponentIn (⋃ i, range (D i)) (D (comp (c, 0)) (par (c, 0))) ⊆
        (⋃ i ∈ I, range (D i)) ∪ ⋃ i ∈ Iᶜ, range (D i) := by
      refine (connectedComponentIn_subset _ _).trans (iUnion_subset fun i => ?_)
      by_cases hi : i ∈ I
      · exact (subset_biUnion_of_mem (u := fun i => range (D i)) hi).trans subset_union_left
      · exact (subset_biUnion_of_mem (u := fun i => range (D i)) hi).trans subset_union_right
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
      (hclosed I) (hclosed Iᶜ) hcov (by rw [hdisj, inter_empty]) with h1 | h1
    · obtain ⟨i, hi, s, e⟩ : ∃ i ∈ I, D (comp (c', 0)) (par (c', 0)) ∈ range (D i) := by
        simpa using h1 hc
      exact hI hi e
    · obtain ⟨i, hi, s, e⟩ : ∃ i ∈ Iᶜ, D (comp (c, 0)) (par (c, 0)) ∈ range (D i) := by
        simpa using h1 (mem_connectedComponentIn (hsub _ (hmem (c, 0))))
      obtain ⟨b, hb⟩ := hdart e
      exact absurd ⟨(c, b), P.self_mem_ball c _, hb⟩ hi

end Published.LinkDiagram
