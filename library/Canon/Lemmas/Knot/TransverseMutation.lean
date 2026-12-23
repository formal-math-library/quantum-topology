/-
Conway mutation in a ball whose boundary is transverse to the link.
-/
import Canon.Lemmas.Knot.TransverseMutation.Pair
import Canon.Lemmas.Knot.TransverseMutation.Sections
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Cell

/-!
# Conway mutation in a transverse ball

In the texts a mutation is made in any closed ball whose boundary meets the link transversally in
four points, with coordinates of the ball that carry these to `(±1/√2, ±1/√2, 0)`.  The notion
`Knot.Link.IsMutationAlong` asks more of the link: to be radial near the boundary.  The mutants are
the same: an isotopy that keeps the ball and commutes with the half turn makes the link radial.

* `Knot.TransverseMutation.IsBallTurn L L' φ a`: the link `L'` is the link `L`, turned in a ball
  whose boundary is transverse to `L`.
* `Knot.TransverseMutation.isMutant_iff`: mutants are the links that differ by such a turn, up to
  isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace Knot.TransverseMutation

/-- A half turn keeps the four points. -/
theorem halfTurn_mem_mutationPoints {a : Fin 3} {x : EuclideanSpace ℝ (Fin 3)} :
    halfTurn a x ∈ mutationPoints ↔ x ∈ mutationPoints := by
  have h : ∀ i, halfTurn a x i = if i = a then x i else -x i := fun i => rfl
  have h1 : ∀ i, |halfTurn a x i| = |x i| := fun i => by rw [h]; split_ifs <;> simp
  have h2 : halfTurn a x 2 = 0 ↔ x 2 = 0 := by rw [h]; split_ifs <;> simp
  simp only [mutationPoints, mem_ofPred_eq, h1, h2]

/-- A half turn keeps the inner product. -/
theorem inner_halfTurn (a : Fin 3) (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (halfTurn a x) (halfTurn a y) = inner ℝ x y := by
  simp only [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [halfTurn]
  split_ifs <;> simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- The link `L'` is the oriented link `L`, turned about the `a`-th axis in the closed ball
`B = φ '' closedBall 0 1`.  The map `φ` puts smooth coordinates on a neighbourhood of `B`, and the
sphere `∂B` meets `L` in exactly the four points `(±1/√2, ±1/√2, 0)`, transversally.  Outside the
interior of `B` the two links agree with their directions.  In `B` the points of `L'` are the turned
points of `L`, and its direction is the one carried over or everywhere the opposite one. -/
structure IsBallTurn (L L' : Link (𝓡 3) M n) (φ : EuclideanSpace ℝ (Fin 3) → M) (a : Fin 3) :
    Prop where
  /-- The coordinates are a smooth embedding of a neighbourhood of the closed ball. -/
  coordinates : ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ closedBall 0 1 ⊆ U ∧
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U ∧ InjOn φ U ∧ ∀ x ∈ U, Injective (mfderiv (𝓡 3) (𝓡 3) φ x)
  /-- The sphere meets the link in exactly the four points. -/
  four : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (φ x ∈ L.carrier ↔ x ∈ mutationPoints)
  /-- The sphere is transverse to the link. -/
  transverse : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ i t,
    ∀ w : EuclideanSpace ℝ (Fin 3), L i t = φ x →
      mfderiv (𝓡 3) (𝓡 3) φ x w = L.velocity i t → inner ℝ x w ≠ 0
  /-- Outside the open ball the two links have the same points. -/
  carrier_outside : ∀ q ∉ φ '' ball 0 1, (q ∈ L'.carrier ↔ q ∈ L.carrier)
  /-- In the closed ball the points of `L'` are the turned points of `L`. -/
  carrier_inside : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
    (φ (halfTurn a x) ∈ L'.carrier ↔ φ x ∈ L.carrier)
  /-- Outside the open ball the orientation is unchanged. -/
  direction_outside : ∀ i t j s, L' j s = L i t → L i t ∉ φ '' ball 0 1 →
    ∃ c : ℝ, 0 < c ∧ L'.velocity j s = c • L.velocity i t
  /-- In the closed ball the orientation is the carried one, or everywhere the opposite one. -/
  direction_inside : ∃ ε : ℤˣ, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
    ∀ i t j s, ∀ w : EuclideanSpace ℝ (Fin 3), L i t = φ x → L' j s = φ (halfTurn a x) →
      mfderiv (𝓡 3) (𝓡 3) φ x w = L.velocity i t →
        ∃ c : ℝ, 0 < c ∧ L'.velocity j s =
          (((ε : ℤ) : ℝ) * c) • mfderiv (𝓡 3) (𝓡 3) φ (halfTurn a x) (halfTurn a w)

variable {L L' : Link (𝓡 3) M n} {φ : EuclideanSpace ℝ (Fin 3) → M} {a : Fin 3}

/-- The links of a turn are mutants, if the coordinates are defined on the whole space. -/
theorem IsBallTurn.isMutant_of_univ (h : IsBallTurn L L' φ a) (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ)
    (hinj : Injective φ) (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) φ x)) : L.IsMutant L' := by
  obtain ⟨δ, hδ, W⟩ := exists_hasFourArcs hφ hinj hd h.four h.transverse
  have hs : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      halfTurn a x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x hx => by
    rwa [mem_sphere_zero_iff_norm, norm_halfTurn, ← mem_sphere_zero_iff_norm]
  have hin : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (φ x ∈ L'.carrier ↔ φ (halfTurn a x) ∈ L.carrier) := fun x hx => by
    rw [← h.carrier_inside _ (sphere_subset_closedBall (hs x hx)), halfTurn_halfTurn]
  obtain ⟨δ', hδ', W'⟩ := exists_hasFourArcs (L := L') hφ hinj hd
    (fun x hx => by rw [hin x hx, h.four _ (hs x hx), halfTurn_mem_mutationPoints])
    (fun x hx j s w' hj hw' => by
      obtain ⟨i, t, hi⟩ := Link.mem_carrier.1 ((hin x hx).1 (hj ▸ L'.apply_mem_carrier j s))
      obtain ⟨w, hw⟩ := surjective_mfderiv hd (halfTurn a x) (L.velocity i t)
      obtain ⟨ε, hε⟩ := h.direction_inside
      obtain ⟨c, hc, hv⟩ := hε _ (sphere_subset_closedBall (hs x hx)) i t j s w hi
        (by rw [halfTurn_halfTurn, hj]) hw
      rw [halfTurn_halfTurn] at hv
      have hw'' : w' = (((ε : ℤ) : ℝ) * c) • halfTurn a w :=
        hd x (hw'.trans (hv.trans (map_smul (mfderiv (𝓡 3) (𝓡 3) φ x) _ _).symm))
      have hε' : ((ε : ℤ) : ℝ) ≠ 0 := by exact_mod_cast ε.ne_zero
      have h1 : inner ℝ x (halfTurn a w) = inner ℝ (halfTurn a x) w := by
        rw [← inner_halfTurn a, halfTurn_halfTurn]
      rw [hw'', inner_smul_right, h1]
      exact mul_ne_zero (mul_ne_zero hε' hc.ne') (h.transverse _ (hs x hx) i t w hi hw))
  obtain ⟨η, hη, h1, h2, h3⟩ : ∃ η : ℝ, 0 < η ∧ 2 * η < 1 ∧ 2 * η ≤ δ ∧ 2 * η ≤ δ' := by
    refine ⟨min (min δ δ') 1 / 4, by positivity, ?_, ?_, ?_⟩ <;>
      linarith [min_le_right (min δ δ') 1, min_le_left (min δ δ') 1, min_le_left δ δ',
        min_le_right δ δ', lt_min (lt_min hδ hδ') one_pos]
  exact ⟨_, _, φ, a, (W.mono h2).isotopic_slideLink hφ hinj hd hη h1,
    (W.mono h2).isMutationAlong (W'.mono h3) hφ hinj hd hη h1 h.carrier_outside h.carrier_inside
      h.direction_outside h.direction_inside,
    ((W'.mono h3).isotopic_slideLink hφ hinj hd hη h1).symm⟩

/-- **Mutation in a transverse ball.**  Two links that differ by a half turn of a ball whose
boundary meets them transversally in the four points are mutants. -/
theorem IsBallTurn.isMutant (h : IsBallTurn L L' φ a) : L.IsMutant L' := by
  obtain ⟨U, hU, hball, hφ, hinj, hd⟩ := h.coordinates
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
    ).exists_thickening_subset_open hU hball
  rw [thickening_closedBall hδ zero_le_one] at hδU
  obtain ⟨e, he, hei, hed, her, he1⟩ := FurtherNotions.exists_embedding_ball
    (0 : EuclideanSpace ℝ (Fin 3)) (r := 1 + δ / 2) (R := δ + 1) (by positivity) (by linarith)
  have heU : ∀ x, e x ∈ U := fun x => hδU (her (mem_range_self x))
  have heq : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, φ ∘ e =ᶠ[𝓝 x] φ := fun x hx => by
    have : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 + δ / 2) ∈ 𝓝 x :=
      closedBall_mem_nhds_of_mem (by
        rw [mem_ball_zero_iff]
        linarith [mem_closedBall_zero_iff.1 hx])
    filter_upwards [this] with y hy
    rw [comp_apply, he1 y hy]
  have h1 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, (φ ∘ e) x = φ x :=
    fun x hx => (heq x hx).self_of_nhds
  have h2 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      mfderiv (𝓡 3) (𝓡 3) (φ ∘ e) x = mfderiv (𝓡 3) (𝓡 3) φ x := fun x hx => (heq x hx).mfderiv_eq
  have h3 : φ ∘ e '' ball 0 1 = φ '' ball 0 1 :=
    image_congr fun x hx => h1 x (ball_subset_closedBall hx)
  have hT : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      halfTurn a x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x hx => by
    rwa [mem_closedBall_zero_iff, norm_halfTurn, ← mem_closedBall_zero_iff]
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (φ ∘ e) := hφ.comp_contMDiff he.contMDiff heU
  have hi : Injective (φ ∘ e) := fun x y h => hei (hinj (heU x) (heU y) h)
  have hd' : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) (φ ∘ e) x) := fun x => by
    have h4 := mfderiv_comp x
      ((hφ.contMDiffAt (hU.mem_nhds (heU x))).mdifferentiableAt (by simp))
      (he.contMDiff.mdifferentiable (by simp) x)
    rw [h4, mfderiv_eq_fderiv]
    exact (hd _ (heU x)).comp (hed x).1
  refine IsBallTurn.isMutant_of_univ (φ := φ ∘ e) (a := a)
    { coordinates := ⟨univ, isOpen_univ, subset_univ _, hs.contMDiffOn, hi.injOn, fun x _ => hd' x⟩
      four := fun x hx => by rw [h1 x (sphere_subset_closedBall hx), h.four x hx]
      transverse := fun x hx i t w hi hw => ?_
      carrier_outside := by rw [h3]; exact h.carrier_outside
      carrier_inside := fun x hx => by rw [h1 x hx, h1 _ (hT x hx), h.carrier_inside x hx]
      direction_outside := by rw [h3]; exact h.direction_outside
      direction_inside := ?_ } hs hi hd'
  · rw [h1 x (sphere_subset_closedBall hx)] at hi
    rw [h2 x (sphere_subset_closedBall hx)] at hw
    exact h.transverse x hx i t w hi hw
  · obtain ⟨ε, hε⟩ := h.direction_inside
    refine ⟨ε, fun x hx i t j s w hi hj hw => ?_⟩
    rw [h1 x hx] at hi
    rw [h1 _ (hT x hx)] at hj
    rw [h2 x hx] at hw
    rw [h2 _ (hT x hx)]
    exact hε x hx i t j s w hi hj hw

/-- A link that is radial near the sphere is transverse to it. -/
theorem isBallTurn_of_isMutationAlong (h : L.IsMutationAlong L' φ a) : IsBallTurn L L' φ a where
  coordinates := ⟨univ, isOpen_univ, subset_univ _, h.contMDiff.contMDiffOn, h.injective.injOn,
    fun x _ => h.mfderiv_injective x⟩
  four x hx := by
    obtain ⟨δ, hδ, hr⟩ := h.radial
    rw [mem_sphere_zero_iff_norm] at hx
    rw [hr x (by rwa [hx, sub_self, abs_zero])]
    simp [hx]
  transverse x hx i t w hi hw h0 := by
    have := L.isManifold
    obtain ⟨δ, hδ, hr⟩ := h.radial
    rw [mem_sphere_zero_iff_norm] at hx
    have hxm : x ∈ mutationPoints := by
      obtain ⟨p, hp, hxp⟩ := (hr x (by rwa [hx, sub_self, abs_zero])).1
        (hi ▸ L.apply_mem_carrier i t)
      rw [hx, one_smul] at hxp
      rwa [hxp]
    obtain ⟨c, hc, hct, hev⟩ := exists_lift h.contMDiff h.injective h.mfderiv_injective
      (L.contMDiff i) hi
    have hc0 : c t ≠ 0 := fun h' => by rw [← hct, h', norm_zero] at hx; exact zero_ne_one hx
    have hsign : ∀ j : Fin 3, x j ≠ 0 → ∀ᶠ s in 𝓝 t, 0 < c s j * x j := fun j hj => by
      have hcj : ContinuousAt (fun s => c s j * x j) t :=
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.comp hc.continuousAt).mul_const _
      exact hcj.eventually (lt_mem_nhds (by simpa only [hct] using mul_self_pos.2 hj))
    have hnear : ∀ᶠ s in 𝓝 t, |‖c s‖ - 1| < δ :=
      ((hc.continuousAt.norm.sub_const 1).abs).eventually
        (gt_mem_nhds (by simpa only [hct, hx, sub_self, abs_zero] using hδ))
    have hray : c =ᶠ[𝓝 t] fun s => ‖c s‖ • x := by
      filter_upwards [hsign 0 (ne_zero_of_mem_mutationPoints hxm).1,
        hsign 1 (ne_zero_of_mem_mutationPoints hxm).2, hnear, hev] with s h1 h2 h3 h4
      obtain ⟨p, hp, hcp⟩ := (hr (c s) h3).1 (h4.1 ▸ L.apply_mem_carrier i s)
      have key : ∀ j, 0 < c s j * x j → 0 < p j * x j := fun j hj => by
        rw [hcp, PiLp.smul_apply, smul_eq_mul, mul_assoc] at hj
        exact (mul_pos_iff_of_pos_left ((norm_nonneg _).lt_of_ne fun h' => by
          rw [← h', zero_mul] at hj
          exact hj.false)).1 hj
      rwa [eq_of_mem_mutationPoints hp hxm (key 0 h1) (key 1 h2)] at hcp
    have hn : DifferentiableAt ℝ (fun s => ‖c s‖) t := (hc.norm ℝ hc0).differentiableAt (by simp)
    have hw' : w = deriv (fun s => ‖c s‖) t • x := by
      rw [← (hn.hasDerivAt.smul_const x).deriv, ← hray.deriv_eq]
      have h1 := hev.self_of_nhds.2
      rw [hct] at h1
      exact h.mfderiv_injective x (hw.trans h1.symm)
    rw [hw', inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow, mul_one] at h0
    rw [hw', h0, zero_smul] at hw
    exact L.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring
      (hw.symm.trans (map_zero (mfderiv (𝓡 3) (𝓡 3) φ x))))
  carrier_outside := h.carrier_outside
  carrier_inside := h.carrier_inside
  direction_outside := h.direction_outside
  direction_inside := h.direction_inside

/-- **Mutants by transverse balls.**  A link is a mutant of another if and only if the two are
isotopic to links that differ by a half turn of a ball with transverse boundary. -/
theorem isMutant_iff : L.IsMutant L' ↔ ∃ (L₁ L₁' : Link (𝓡 3) M n)
    (φ : EuclideanSpace ℝ (Fin 3) → M) (a : Fin 3),
      L.IsotopicB L₁ ∧ IsBallTurn L₁ L₁' φ a ∧ L₁'.IsotopicB L' := by
  constructor
  · rintro ⟨L₁, L₁', φ, a, h1, h2, h3⟩
    exact ⟨L₁, L₁', φ, a, h1, isBallTurn_of_isMutationAlong h2, h3⟩
  · rintro ⟨L₁, L₁', φ, a, h1, h2, h3⟩
    obtain ⟨L₂, L₂', ψ, b, h4, h5, h6⟩ := h2.isMutant
    exact ⟨L₂, L₂', ψ, b, h1.trans h4, h5, h6.trans h3⟩

end Knot.TransverseMutation
