/-
Surgery with coefficient `1 / m` on a knot: the gluings of the proofs and the official relation.
-/
import Canon.Bridge.Proofs.Casson.ReciprocalSurgery
import Canon.DehnSurgery.Knot
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist

/-!
# Surgery with coefficient `1 / m` on a knot

`Canon.IsReciprocalGluing` exhibits an oriented 3-manifold as a `1 / m` surgery by maps: a tube of
the knot, an open solid torus of the new manifold, and a map of the complement of the knot.
`DehnSurgery.IsReciprocalSurgery` says that a manifold is the `1 / m` surgery along a tube.  The
second holds exactly when maps of the first kind exist, for the same tube.

## Main results

* `Published2.Links.DehnSurgery.isReciprocalSurgery_iff`: the comparison along a tube.
* `Published2.Links.DehnSurgery.isReciprocalSurgery_set_iff`: the comparison for a knot given as a
  subset.
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

namespace Published2.Links.DehnSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {L : Knot.Link (𝓡 3) M 1} {m : ℤ}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The image of a knot is the image of its only component. -/
theorem range_eq_carrier : range (L 0) = L.carrier := by
  rw [Knot.Link.carrier]
  ext x
  simp [Fin.exists_fin_one]

/-- The official `1 / m` surgery along a tube is exhibited by maps. -/
theorem exists_isReciprocalGluing (T : Knot.Tube L)
    (h : DehnSurgery.IsReciprocalSurgery o T m oN) :
    ∃ (σ : Circle × ℂ → N) (ψ : M → N),
      Canon.IsReciprocalGluing o.toOther oN.toOther L.carrier m (T.circleTube 0) σ ψ := by
  classical
  obtain ⟨h0, hN, hT, e, h, r, s, he, hes, ⟨oU, hU, hUe⟩, hhs, hho, hcov, hdet, hglue⟩ := h
  have hbh := fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  obtain ⟨K, T', hT'⟩ := Manifold3.SurgeryData.exists_tube he.isEmbedding hhs hbh hdet hglue
  have hK : ∀ i t, K i t = h i (t, 0) := fun i t => by rw [← T'.core, hT']
  have hr := Manifold3.SurgeryData.range_eq_complement he.isInducing
    (fun i => (hhs i).continuous) hcov hglue hK
  let T'' := T'.twist fun i => -r i
  let σ : Circle × ℂ → N := T''.circleTube 0
  let ψ : M → N := fun y => if hy : y ∈ L.complement then e ⟨y, hy⟩ else σ (1, 0)
  have hψ : ∀ y : L.complement, ψ y = e y := fun y => dif_pos y.2
  have hψe : (fun y : L.complement => ψ y) = e := funext hψ
  have hat : ∀ y : L.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ y := fun y => by
    rw [← contMDiffAt_subtype_iff, hψe]
    exact hes y
  have hcore : range (fun z : Circle => σ (z, 0)) = K.carrier :=
    (T''.range_circleTube_core 0).trans range_eq_carrier
  refine ⟨σ, ψ, ?_, T''.isOpenEmbedding_circleTube 0, T''.isLocalDiffeomorph_circleTube 0,
    fun y hy => (hat ⟨y, hy⟩).contMDiffWithinAt, fun y hy z hz e' => ?_, ?_, fun y hy => ?_,
    fun z x hx => ?_⟩
  · rw [← range_eq_carrier]
    exact T.isSeifertFramedTube_circleTube hT h0 0
  · rw [hψ ⟨y, hy⟩, hψ ⟨z, hz⟩] at e'
    exact congrArg Subtype.val (he.injective e')
  · rw [hcore]
    refine Eq.trans ?_ hr
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, (hψ ⟨y, hy⟩).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.2, hψ y⟩
  · refine (o.preservesAt_iff_other oN ψ y).1 ?_
    refine Manifold.Orientation.PreservesAt.of_comp_right (o := oU) (j := Subtype.val)
      (w := ⟨y, hy⟩) (hU _) ?_ ((hat ⟨y, hy⟩).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    rw [show ψ ∘ Subtype.val = e from hψe]
    exact hUe _
  · obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = z := ⟨_, Circle.exp_arg z⟩
    set φ := Complex.arg x with hφ
    set u := Real.log ‖x‖ with hu
    have hx' : Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I) = x := Complex.exp_log hx
    have hy : T 0 (a, x) ∈ L.complement := T.mem_complement 0 a hx
    have hrt : Canon.reciprocalTwist m (Circle.exp a, x) = (Circle.exp (a - m * φ), x) := by
      rw [Canon.reciprocalTwist, zpow_neg, ← Circle.exp_intCast_mul, ← Circle.exp_neg,
        ← Circle.exp_add, ← hφ, sub_eq_add_neg]
    have hd := hdet 0
    rw [T.circleTube_exp, hψ ⟨_, hy⟩, hrt]
    change _ = T''.circleTube 0 _
    have hnew : T'' 0 (a - m * φ, x) = h 0 (a - m * φ, Complex.exp ((u : ℂ) +
        ((φ + ((-r 0 : ℤ) : ℝ) * (a - m * φ) : ℝ) : ℂ) * Complex.I)) := by
      rw [← hT', ← T'.twist_apply_exp (fun i => -r i), hx']
    rw [T''.circleTube_exp, hnew]
    refine hglue 0 _ (a - m * φ) u _ ?_
    have hs : (s 0 : ℝ) = 1 + m * r 0 := by
      have := congrArg (Int.cast : ℤ → ℝ) hd
      push_cast at this
      linarith
    have e1 : (m : ℝ) * (φ + ((-r 0 : ℤ) : ℝ) * (a - m * φ)) + (s 0 : ℝ) * (a - m * φ) = a := by
      rw [hs]
      push_cast
      ring
    have e2 : ((1 : ℤ) : ℝ) * (φ + ((-r 0 : ℤ) : ℝ) * (a - m * φ)) + (r 0 : ℝ) * (a - m * φ) =
        φ := by
      push_cast
      ring
    rw [e1, e2, hx']

/-- **Surgery with coefficient `1 / m`.**  An oriented 3-manifold is the official `1 / m` surgery
along a tube of a knot exactly when it is Hausdorff and maps exhibit it as the `1 / m` surgery
along this tube. -/
theorem isReciprocalSurgery_iff (T : Knot.Tube L) :
    DehnSurgery.IsReciprocalSurgery o T m oN ↔ T2Space N ∧
      ∃ (σ : Circle × ℂ → N) (ψ : M → N),
        Canon.IsReciprocalGluing o.toOther oN.toOther L.carrier m (T.circleTube 0) σ ψ := by
  refine ⟨fun h => ⟨h.2.1, exists_isReciprocalGluing T h⟩, ?_⟩
  rintro ⟨hN, σ, ψ, h⟩
  have h' : Manifold3.IsOrientedDehnSurgery o T (fun _ => 1) (fun _ => m) oN :=
    Manifold3.isOrientedDehnSurgery_of_reciprocalGluing h
  refine ⟨(T.isZeroFramed_iff_isSeifertFramedTube h'.2.1).2 fun i => ?_, h'⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [range_eq_carrier]
  exact h.tube

/-- A Hausdorff oriented 3-manifold is a `1 / m` surgery on a subset in the sense of the proofs
exactly when the subset is the image of a knot with a tube along which it is the official `1 / m`
surgery. -/
theorem isReciprocalSurgery_set_iff [T2Space N] {K : Set M} :
    Canon.IsReciprocalSurgery o.toOther oN.toOther K m ↔
      ∃ (L : Knot.Link (𝓡 3) M 1) (T : Knot.Tube L), L.carrier = K ∧
        DehnSurgery.IsReciprocalSurgery o T m oN := by
  constructor
  · rintro ⟨τ, σ, ψ, h⟩
    obtain ⟨hτ, -⟩ := id h.tube
    refine ⟨hτ.link, hτ.tube, hτ.carrier_link, (isReciprocalSurgery_iff _).2 ⟨‹_›, σ, ψ, ?_⟩⟩
    rwa [hτ.carrier_link, hτ.circleTube_tube]
  · rintro ⟨L, T, rfl, h⟩
    obtain ⟨-, σ, ψ, h'⟩ := (isReciprocalSurgery_iff T).1 h
    exact ⟨_, σ, ψ, h'⟩

end Published2.Links.DehnSurgery
