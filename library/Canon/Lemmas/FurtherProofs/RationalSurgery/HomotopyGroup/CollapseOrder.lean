/-
The class of a collapse loop has infinite order.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.HomotopyGroup.BoxLoopCollapse
import Canon.Lemmas.FurtherProofs.RationalSurgery.HomotopyGroup.Sphere
import Canon.Lemmas.SingularHomology.SphereSquareHomology

/-!
# The class of a collapse loop has infinite order

Let `ℓ : I^k → T`, `k ≥ 1`, be a generalized loop onto a Hausdorff space that identifies two
points only when both lie on the boundary of the cube, so that `T` is a `k`-sphere.  The class of
`ℓ` generates `π_k (T)` (`GenLoop.homotopyClass_mem_zpowers_of_collapse`); here we show that it
is not of finite order, so that `π_k (T)` is infinite cyclic.

If the class of `ℓ` had finite order, the group `π_k (T)` would be finite.  The iterates of the
squaring map of the sphere give infinitely many loops, so two of them would be homotopic relative
to the boundary of the cube; such a homotopy descends along the collapse map to a homotopy between
two different iterates of the squaring map, which induce different maps on homology
(`SphereSquare.eq_of_homotopic_squareIterate`).

## Main results

* `SphereCollapse.homotopic_of_genLoop_homotopic`: homotopies of loops descend along the collapse
  map of the round sphere.
* `SphereCollapse.exists_homeomorph_of_collapse`: a loop that collapses exactly the boundary of
  the cube is the collapse loop of the round sphere followed by a homeomorphism.
* `GenLoop.not_isOfFinOrder_homotopyClass_of_collapse`: the class of such a loop is not of finite
  order.
* `GenLoop.injective_zpow_homotopyClass_of_collapse`: its powers are pairwise different.
-/

open Set Metric
open scoped unitInterval Topology Topology.Homotopy

namespace FurtherProofs.RationalSurgery.SphereCollapse

/-- Homotopies of loops descend along the collapse map: if the images under `g` and `g'` of the
collapse loop of the round `k`-sphere, `k ≥ 1`, are homotopic relative to the boundary of the
cube, then `g` and `g'` are homotopic. -/
theorem homotopic_of_genLoop_homotopic {k : ℕ} (hk : 0 < k) {X : Type*} [TopologicalSpace X]
    {x : X} {g g' : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X)} {f f' : Ω^ (Fin k) X x}
    (hf : ∀ u, f u = g (collapse k u)) (hf' : ∀ u, f' u = g' (collapse k u))
    (h : GenLoop.Homotopic f f') : g.Homotopic g' := by
  obtain ⟨H⟩ := h
  let Q : C(I × (Fin k → I), I × sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    ⟨fun p => (p.1, collapse k p.2),
      continuous_fst.prodMk ((collapse k).1.continuous.comp continuous_snd)⟩
  have hQs : Function.Surjective Q := by
    rintro ⟨t, y⟩
    obtain ⟨u, hu⟩ := collapse_surjective hk y
    exact ⟨(t, u), Prod.ext rfl hu⟩
  have hQ : Topology.IsQuotientMap Q := Q.continuous.isClosedMap.isQuotientMap Q.continuous hQs
  have hfac : Function.FactorsThrough H.toContinuousMap Q := by
    rintro ⟨t, u⟩ ⟨t', u'⟩ hp
    have ht : t = t' := congrArg Prod.fst hp
    have hu : collapse k u = collapse k u' := congrArg Prod.snd hp
    subst ht
    rcases eq_of_collapse_eq hu with ⟨hb, hb'⟩ | rfl
    · exact (H.eq_fst t hb).trans
        ((f.2 u hb).trans ((f.2 u' hb').symm.trans (H.eq_fst t hb').symm))
    · rfl
  have hK : ∀ t u, hQ.lift H.toContinuousMap hfac (t, collapse k u) = H (t, u) := fun t u =>
    congrArg (fun F : C(I × (Fin k → I), X) => F (t, u)) (hQ.lift_comp H.toContinuousMap hfac)
  refine ⟨⟨hQ.lift H.toContinuousMap hfac, fun y => ?_, fun y => ?_⟩⟩
  · obtain ⟨u, rfl⟩ := collapse_surjective hk y
    exact (hK 0 u).trans ((H.apply_zero u).trans (hf u))
  · obtain ⟨u, rfl⟩ := collapse_surjective hk y
    exact (hK 1 u).trans ((H.apply_one u).trans (hf' u))

/-- A generalized loop `ℓ : I^k → T`, `k ≥ 1`, onto a Hausdorff space that identifies two points
only when both lie on the boundary of the cube is the collapse loop of the round sphere followed
by a homeomorphism, which takes the north pole to the base point. -/
theorem exists_homeomorph_of_collapse {k : ℕ} (hk : 0 < k) {T : Type*} [TopologicalSpace T]
    [T2Space T] {y : T} (ℓ : Ω^ (Fin k) T y) (hsurj : Function.Surjective ℓ)
    (hinj : ∀ u u', ℓ u = ℓ u' →
      (u ∈ Cube.boundary (Fin k) ∧ u' ∈ Cube.boundary (Fin k)) ∨ u = u') :
    ∃ e : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ≃ₜ T,
      (∀ u, e (collapse k u) = ℓ u) ∧ e (northPole k) = y := by
  have hc : Continuous (collapse k) := (collapse k).1.continuous
  have hcs : Function.Surjective (collapse k) := collapse_surjective hk
  have hcq : Topology.IsQuotientMap (collapse k) := hc.isClosedMap.isQuotientMap hc hcs
  have hfac : Function.FactorsThrough ℓ.1 (collapse k) := by
    intro u u' hu
    rcases eq_of_collapse_eq hu with ⟨hb, hb'⟩ | rfl
    · exact (ℓ.2 u hb).trans (ℓ.2 u' hb').symm
    · rfl
  let φ : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, T) := hcq.lift ℓ.1 hfac
  have hφ : ∀ u, φ (collapse k u) = ℓ u := fun u =>
    congrArg (fun F : C(Fin k → I, T) => F u) (hcq.lift_comp ℓ.1 hfac)
  have hφinj : Function.Injective φ := by
    intro z z' hz
    obtain ⟨u, rfl⟩ := hcs z
    obtain ⟨u', rfl⟩ := hcs z'
    rw [hφ, hφ] at hz
    rcases hinj u u' hz with ⟨hb, hb'⟩ | rfl
    · exact ((collapse k).2 u hb).trans ((collapse k).2 u' hb').symm
    · rfl
  have hφsurj : Function.Surjective φ := fun z => by
    obtain ⟨u, rfl⟩ := hsurj z
    exact ⟨collapse k u, hφ u⟩
  refine ⟨φ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφinj, hφsurj⟩),
    hφ, ?_⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have h0 := hφ (fun _ => 0)
  have h1 : collapse k (fun _ => 0) = northPole k := (collapse k).2 _ Cube.zero_mem_boundary
  have h2 : ℓ (fun _ => 0) = y := ℓ.2 _ Cube.zero_mem_boundary
  rw [h1, h2] at h0
  exact h0

end FurtherProofs.RationalSurgery.SphereCollapse

namespace FurtherProofs.RationalSurgery

open SphereCollapse SphereSquare in
/-- **The class of a collapse loop has infinite order.** Let `ℓ : I^k → T`, `k ≥ 1`, be a
generalized loop onto a Hausdorff space that identifies two points only when both lie on the
boundary of the cube, so that `T` is a `k`-sphere.  The class of `ℓ` in `π_k (T)` is not of finite
order. -/
theorem GenLoop.not_isOfFinOrder_homotopyClass_of_collapse {k : ℕ} [Nonempty (Fin k)] {T : Type*}
    [TopologicalSpace T] [T2Space T] {y : T} (ℓ : Ω^ (Fin k) T y) (hsurj : Function.Surjective ℓ)
    (hinj : ∀ u u', ℓ u = ℓ u' →
      (u ∈ Cube.boundary (Fin k) ∧ u' ∈ Cube.boundary (Fin k)) ∨ u = u') :
    ¬ IsOfFinOrder (GenLoop.homotopyClass ℓ) := by
  intro hfin
  have hk : 0 < k := Fin.pos_iff_nonempty.2 inferInstance
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  obtain ⟨e, -, hey⟩ := exists_homeomorph_of_collapse hk ℓ hsurj hinj
  -- the loops given by the iterates of the squaring map
  let h : ℕ → Ω^ (Fin (d + 1)) T y := fun j =>
    ⟨((e : C(_, T)).comp (squareIterate d j)).comp (collapse (d + 1)).1, fun u hu =>
      (congrArg (fun z => e (squareIterate d j z)) ((collapse (d + 1)).2 u hu)).trans
        ((congrArg e (squareIterate_pole d j)).trans hey)⟩
  -- their classes lie in a finite set, so two of them are homotopic
  obtain ⟨j, -, j', -, hne, hjj'⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    (f := fun j => GenLoop.homotopyClass (h j))
    (fun j _ => GenLoop.homotopyClass_mem_zpowers_of_collapse ℓ hsurj hinj (h j))
    hfin.finite_zpowers
  have hhom : ((e : C(_, T)).comp (squareIterate d j)).Homotopic
      ((e : C(_, T)).comp (squareIterate d j')) :=
    homotopic_of_genLoop_homotopic hk (fun _ => rfl) (fun _ => rfl)
      (GenLoop.homotopyClass_eq_iff.1 hjj')
  have hhom' := (ContinuousMap.Homotopic.refl
    (e.symm : C(T, sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1))).comp hhom
  have hid : ∀ i, (e.symm : C(T, sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)).comp
      ((e : C(_, T)).comp (squareIterate d i)) = squareIterate d i :=
    fun i => ContinuousMap.ext fun z => e.symm_apply_apply _
  rw [hid, hid] at hhom'
  exact hne (eq_of_homotopic_squareIterate hhom')

/-- The powers of the class of a collapse loop `ℓ : I^k → T`, `k ≥ 1`, are pairwise different:
the group `π_k (T)`, which this class generates, is infinite cyclic. -/
theorem GenLoop.injective_zpow_homotopyClass_of_collapse {k : ℕ} [Nonempty (Fin k)] {T : Type*}
    [TopologicalSpace T] [T2Space T] {y : T} (ℓ : Ω^ (Fin k) T y) (hsurj : Function.Surjective ℓ)
    (hinj : ∀ u u', ℓ u = ℓ u' →
      (u ∈ Cube.boundary (Fin k) ∧ u' ∈ Cube.boundary (Fin k)) ∨ u = u') :
    Function.Injective fun n : ℤ => GenLoop.homotopyClass ℓ ^ n :=
  injective_zpow_iff_not_isOfFinOrder.2
    (GenLoop.not_isOfFinOrder_homotopyClass_of_collapse ℓ hsurj hinj)

end FurtherProofs.RationalSurgery
