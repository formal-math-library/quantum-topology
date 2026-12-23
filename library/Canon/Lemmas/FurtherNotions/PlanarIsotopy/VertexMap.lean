/-
Homeomorphisms inside the discs of a drawing.
-/
import Canon.Lemmas.PlanarDomain.Diffeo.Symmetric
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.PictureMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Homeomorphisms inside the discs of a drawing

A map between two drawings whose discs are cut out is changed inside the discs, so that it respects
the vertices and the strings near them. Conversely, a map that respects the vertices is changed so
that it respects round discs.

## Main definitions

* `FurtherNotions.PlanarIsotopy.AreLinked`: two points on one string or in one region of a drawing.
* `FurtherNotions.PlanarIsotopy.IsVertexMap`: a homeomorphism identifies two drawings with vertices.

## Main results

* `FurtherNotions.PlanarIsotopy.exists_linear_on_radii`: a homeomorphism of discs is made linear on the
  radii.
* `FurtherNotions.PlanarIsotopy.IsPictureMap.exists_isVertexMap`: a map between drawings is changed
  inside the discs so that it respects the vertices.
* `FurtherNotions.PlanarIsotopy.exists_isOrientedDiffeo_discs`: a diffeomorphism that carries strings
  onto other ones is changed so that it respects discs about the vertices.
* `FurtherNotions.PlanarIsotopy.HasRoundDiscs.exists_image_eq`: a diffeomorphism of the plane that
  carries a drawing with its discs onto another one.
-/

open Set Metric Filter Topology ShadedPlanar

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### Homeomorphisms linear on radii

A homeomorphism of the plane that carries round discs onto round discs may be changed inside these
discs so that it is linear on every radius. This is Alexander's trick. -/

section ConeMap

/-- A homeomorphism of the plane that preserves the unit disc preserves the unit circle. -/
theorem norm_eq_one_iff {φ : ℂ ≃ₜ ℂ} (hφ : φ '' closedBall 0 1 = closedBall 0 1) {z : ℂ} :
    ‖φ z‖ = 1 ↔ ‖z‖ = 1 := by
  have h : φ '' sphere 0 1 = sphere 0 1 := by
    rw [← frontier_closedBall (0 : ℂ) one_ne_zero, φ.image_frontier, hφ]
  rw [← mem_sphere_zero_iff_norm, ← mem_sphere_zero_iff_norm]
  conv_lhs => rw [← h]
  exact φ.injective.mem_set_image

/-- The map which is linear on the radii of the unit disc and has the values of `f` elsewhere. -/
def coneMap (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 then ‖z‖ * f (z / ‖z‖) else f z

/-- On and outside the unit circle the map has the values of `f`. -/
theorem coneMap_of_one_le {f : ℂ → ℂ} {z : ℂ} (hz : 1 ≤ ‖z‖) : coneMap f z = f z := by
  rw [coneMap]
  split_ifs with h
  · rw [le_antisymm h hz, Complex.ofReal_one, one_mul, div_one]
  · rfl

/-- The map made from a homeomorphism of the plane that preserves the unit disc is continuous. -/
theorem continuous_coneMap {φ : ℂ ≃ₜ ℂ} (hφ : φ '' closedBall 0 1 = closedBall 0 1) :
    Continuous (coneMap φ) := by
  refine Continuous.if_le ?_ φ.continuous continuous_norm continuous_const fun z hz => ?_
  · refine continuous_iff_continuousAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · have h : ∀ z : ℂ, ‖(‖z‖ : ℂ) * φ (z / ‖z‖)‖ = ‖z‖ := fun z => by
        rcases eq_or_ne z 0 with rfl | hz
        · simp
        · rw [norm_mul, (norm_eq_one_iff hφ).2, mul_one, Complex.norm_real, norm_norm]
          rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]
      rw [ContinuousAt, norm_zero, Complex.ofReal_zero, zero_mul,
        tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [h]
      exact tendsto_norm_zero
    · have h : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
      have h1 : ContinuousAt (fun z : ℂ => (‖z‖ : ℂ)) z :=
        (Complex.continuous_ofReal.comp continuous_norm).continuousAt
      exact h1.mul (φ.continuous.continuousAt.comp (continuousAt_id.div h1 h))
  · rw [hz, Complex.ofReal_one, one_mul, div_one]

/-- The maps made from a homeomorphism that preserves the unit disc and from its inverse cancel. -/
theorem coneMap_symm {φ : ℂ ≃ₜ ℂ} (hφ : φ '' closedBall 0 1 = closedBall 0 1) (z : ℂ) :
    coneMap φ.symm (coneMap φ z) = z := by
  have hmem : ‖φ z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
    rw [← mem_closedBall_zero_iff, ← mem_closedBall_zero_iff]
    conv_lhs => rw [← hφ]
    exact φ.injective.mem_set_image
  by_cases h : ‖z‖ ≤ 1
  · rcases eq_or_ne z 0 with rfl | hz
    · simp [coneMap]
    have h0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    have h1 : ‖φ (z / ‖z‖)‖ = 1 := (norm_eq_one_iff hφ).2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)])
    have h2 : coneMap φ z = ‖z‖ * φ (z / ‖z‖) := if_pos h
    have h3 : ‖coneMap φ z‖ = ‖z‖ := by
      rw [h2, norm_mul, h1, mul_one, Complex.norm_real, norm_norm]
    rw [coneMap, h3, if_pos h, h2, mul_div_cancel_left₀ _ h0, φ.symm_apply_apply,
      mul_div_cancel₀ _ h0]
  · rw [coneMap_of_one_le (f := φ) (not_le.1 h).le, coneMap, if_neg (hmem.not.2 h),
      φ.symm_apply_apply]

/-- **Alexander's trick.** A homeomorphism of the plane that carries a round disc onto another one
may be changed inside the disc so that it is linear on every radius. -/
theorem exists_linear_on_radii_disc {φ : ℂ ≃ₜ ℂ} {c c' : ℂ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hφ : φ '' closedBall c r = closedBall c' r') : ∃ ψ : ℂ ≃ₜ ℂ, (∀ z ∉ ball c r, ψ z = φ z) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ψ (c + t * (r * z)) = c' + t * (φ (c + r * z) - c') := by
  have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have h0' : (r' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr'.ne'
  have hA : ∀ {c : ℂ} {r : ℝ} (h0 : (r : ℂ) ≠ 0), 0 < r → (Homeomorph.mulLeft₀ (r : ℂ) h0).trans
      (Homeomorph.addLeft c) '' closedBall 0 1 = closedBall c r := by
    intro c r h0 hr
    ext p
    rw [Homeomorph.image_eq_preimage_symm, mem_preimage, mem_closedBall_zero_iff, mem_closedBall,
      dist_eq_norm]
    change ‖(r : ℂ)⁻¹ * (-c + p)‖ ≤ 1 ↔ _
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr,
      mul_one, neg_add_eq_sub]
  obtain ⟨A, hA1, hA2⟩ : ∃ A : ℂ ≃ₜ ℂ, (∀ z, A z = c + r * z) ∧
      A '' closedBall 0 1 = closedBall c r := ⟨_, fun _ => rfl, hA h0 hr⟩
  obtain ⟨A', hA1', hA2'⟩ : ∃ A : ℂ ≃ₜ ℂ, (∀ z, A z = c' + r' * z) ∧
      A '' closedBall 0 1 = closedBall c' r' := ⟨_, fun _ => rfl, hA h0' hr'⟩
  have hB : (A.trans (φ.trans A'.symm)) '' closedBall 0 1 = closedBall 0 1 := by
    change (fun z => A'.symm (φ (A z))) '' _ = _
    rw [← image_image (fun z => A'.symm (φ z)) A, hA2, ← image_image A'.symm φ, hφ, ← hA2',
      ← image_comp, A'.symm_comp_self, image_id]
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ ≃ₜ ℂ, ⇑κ = coneMap (A.trans (φ.trans A'.symm)) :=
    ⟨⟨⟨coneMap _, coneMap (A.trans (φ.trans A'.symm)).symm, coneMap_symm hB, fun z => by
      have h := coneMap_symm (φ := (A.trans (φ.trans A'.symm)).symm) (by
        conv_lhs => rw [← hB]
        rw [← image_comp, Homeomorph.symm_comp_self, image_id]) z
      rwa [Homeomorph.symm_symm] at h⟩, continuous_coneMap hB, continuous_coneMap (by
        conv_lhs => rw [← hB]
        rw [← image_comp, Homeomorph.symm_comp_self, image_id])⟩, rfl⟩
  refine ⟨A.symm.trans (κ.trans A'), fun z hz => ?_, fun z hz t ht => ?_⟩
  · have h1 : 1 ≤ ‖A.symm z‖ := by
      rw [← not_lt]
      intro h1
      refine hz ?_
      rw [← A.apply_symm_apply z, hA1, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr h1
    change A' (κ (A.symm z)) = _
    rw [hκ, coneMap_of_one_le h1]
    change A' (A'.symm (φ (A (A.symm z)))) = _
    rw [A'.apply_symm_apply, A.apply_symm_apply]
  · have hz1 := mem_sphere_zero_iff_norm.1 hz
    have h1 : A.symm (c + t * (r * z)) = t * z := by
      rw [A.symm_apply_eq, hA1]
      ring
    have h2 : ‖(t : ℂ) * z‖ = t := by
      rw [norm_mul, hz1, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have h3 : c' + r' * A'.symm (φ (c + r * z)) = φ (c + r * z) := by
      rw [← hA1', A'.apply_symm_apply]
    change A' (κ (A.symm _)) = _
    rw [hκ, h1, coneMap, h2, if_pos ht.2, hA1']
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 ht0)]
    change c' + r' * (t * A'.symm (φ (A z))) = _
    rw [hA1]
    linear_combination (t : ℂ) * h3

/-- **Alexander's trick for several discs**: a homeomorphism of the plane that carries disjoint
round discs onto disjoint round discs may be changed inside the discs so that it is linear on every
radius. -/
theorem exists_linear_on_radii {ι : Type*} [Finite ι] {φ : ℂ ≃ₜ ℂ} {v v' : ι → ℂ} {ρ ρ' : ι → ℝ}
    (hρ : ∀ i, 0 < ρ i) (hρ' : ∀ i, 0 < ρ' i)
    (hd : Pairwise fun i j => Disjoint (closedBall (v i) (ρ i)) (closedBall (v j) (ρ j)))
    (hφ : ∀ i, φ '' closedBall (v i) (ρ i) = closedBall (v' i) (ρ' i)) :
    ∃ ψ : ℂ ≃ₜ ℂ, (∀ z ∉ ⋃ i, ball (v i) (ρ i), ψ z = φ z) ∧
      ∀ i, ∀ z ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ψ (v i + t * (ρ i * z)) = v' i + t * (φ (v i + ρ i * z) - v' i) := by
  classical
  cases nonempty_fintype ι
  have hin : ∀ i, ∀ z ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      v i + t * (ρ i * z) ∈ closedBall (v i) (ρ i) := fun i z hz t ht => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, mem_sphere_zero_iff_norm.1 hz, mul_one, Real.norm_of_nonneg (hρ i).le,
      Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (hρ i).le ht.2
  suffices h : ∀ s : Finset ι, ∃ ψ : ℂ ≃ₜ ℂ, (∀ z, (∀ i ∈ s, z ∉ ball (v i) (ρ i)) → ψ z = φ z) ∧
      ∀ i ∈ s, ∀ z ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ψ (v i + t * (ρ i * z)) = v' i + t * (φ (v i + ρ i * z) - v' i) by
    obtain ⟨ψ, h1, h2⟩ := h Finset.univ
    exact ⟨ψ, fun z hz => h1 z fun i _ hi => hz (mem_iUnion.2 ⟨i, hi⟩), fun i =>
      h2 i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨φ, fun _ _ => rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s his ih =>
    obtain ⟨ψ, h1, h2⟩ := ih
    have h3 : ∀ z ∈ closedBall (v i) (ρ i), ψ z = φ z := fun z hz => h1 z fun j hj hzj =>
      disjoint_left.1 (hd fun h : i = j => his (h ▸ hj)) hz (ball_subset_closedBall hzj)
    obtain ⟨χ, h4, h5⟩ := exists_linear_on_radii_disc (hρ i) (hρ' i)
      ((image_congr h3).trans (hφ i))
    refine ⟨χ, fun z hz => ?_, fun j hj z hz t ht => ?_⟩
    · rw [h4 z (hz i (Finset.mem_insert_self i s)), h1 z fun j hj =>
        hz j (Finset.mem_insert_of_mem hj)]
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [h5 z hz t ht, h3]
        have h6 := hin j z hz 1 (right_mem_Icc.2 zero_le_one)
        rwa [Complex.ofReal_one, one_mul] at h6
      · rw [h4, h2 j hj z hz t ht]
        exact fun h6 => disjoint_left.1 (hd fun h : i = j => his (h ▸ hj))
          (ball_subset_closedBall h6) (hin j z hz t ht)

end ConeMap

/-! ### Maps between drawings with vertices

A homeomorphism that identifies two drawings with discs cut out may be changed inside the discs so
that it carries vertices to vertices, and the strings near them onto strings. -/

section VertexMap

variable {ι : Type} {X : ι → Colour} {Y : Colour} {T T' : Picture X Y} {v v' : ι → ℂ}
  {ρ ρ' : ι → ℝ} {S S' : Set ℂ} {ψ : ℂ ≃ₜ ℂ} {p q : ℂ}

/-- The points `p` and `q` of the unit disc lie in a connected set without vertices which is part of
the drawing `S` or does not meet it. -/
def AreLinked (v : ι → ℂ) (S : Set ℂ) (p q : ℂ) : Prop :=
  ∃ C ⊆ closedBall (0 : ℂ) 1, IsPreconnected C ∧ (C ⊆ S ∨ C ⊆ Sᶜ) ∧ (∀ i, v i ∉ C) ∧ p ∈ C ∧ q ∈ C

/-- If `p` is linked to `q`, then `q` is linked to `p`. -/
theorem AreLinked.symm (h : AreLinked v S p q) : AreLinked v S q p := by
  obtain ⟨C, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨C, h1, h2, h3, h4, h6, h5⟩

/-- The homeomorphism `ψ` identifies the parts of two drawings in the unit disc and their vertices.
On the unit circle and near the vertices it keeps the strings and the regions. -/
structure IsVertexMap (v : ι → ℂ) (S : Set ℂ) (v' : ι → ℂ) (S' : Set ℂ) (ψ : ℂ ≃ₜ ℂ) : Prop where
  mem_closedBall_iff : ∀ z, ψ z ∈ closedBall (0 : ℂ) 1 ↔ z ∈ closedBall (0 : ℂ) 1
  mem_iff : ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ S ↔ ψ z ∈ S'
  vertex : ∀ i, ψ (v i) = v' i
  outer : ∀ z ∈ sphere (0 : ℂ) 1, AreLinked v' S' (ψ z) z
  ray : ∀ i, ∀ c ∈ sphere (0 : ℂ) 1, ∀ᶠ u : ℝ in 𝓝[>] 0,
    AreLinked v' S' (ψ (v i + u * c)) (v' i + u * c)

namespace IsVertexMap

/-- The inverse of a homeomorphism that identifies two drawings carries linked points to linked
points. -/
theorem areLinked_symm (h : IsVertexMap v S v' S' ψ) (hpq : AreLinked v' S' p q) :
    AreLinked v S (ψ.symm p) (ψ.symm q) := by
  obtain ⟨C, h1, h2, h3, h4, h5, h6⟩ := hpq
  have hC : ψ.symm '' C ⊆ closedBall 0 1 := by
    rintro _ ⟨c, hc, rfl⟩
    rw [← h.mem_closedBall_iff, ψ.apply_symm_apply]
    exact h1 hc
  refine ⟨ψ.symm '' C, hC, h2.image _ ψ.symm.continuous.continuousOn, h3.imp ?_ ?_, ?_,
    mem_image_of_mem _ h5, mem_image_of_mem _ h6⟩
  · rintro h3 _ ⟨c, hc, rfl⟩
    rw [h.mem_iff _ (hC ⟨c, hc, rfl⟩), ψ.apply_symm_apply]
    exact h3 hc
  · rintro h3 _ ⟨c, hc, rfl⟩
    rw [mem_compl_iff, h.mem_iff _ (hC ⟨c, hc, rfl⟩), ψ.apply_symm_apply]
    exact h3 hc
  · rintro i ⟨c, hc, hci⟩
    rw [ψ.symm_apply_eq, h.vertex] at hci
    exact h4 i (hci ▸ hc)

/-- The inverse of a homeomorphism that identifies two drawings identifies them, too. -/
theorem symm (h : IsVertexMap v S v' S' ψ) : IsVertexMap v' S' v S ψ.symm where
  mem_closedBall_iff z := by rw [← h.mem_closedBall_iff, ψ.apply_symm_apply]
  mem_iff z hz := by
    rw [h.mem_iff, ψ.apply_symm_apply]
    rwa [← h.mem_closedBall_iff, ψ.apply_symm_apply]
  vertex i := by rw [ψ.symm_apply_eq, h.vertex]
  outer z hz := by
    have h1 := h.areLinked_symm (h.outer z hz)
    rw [ψ.symm_apply_apply] at h1
    exact h1.symm
  ray i c hc := by
    filter_upwards [h.ray i c hc] with u hu
    have h1 := h.areLinked_symm hu
    rw [ψ.symm_apply_apply] at h1
    exact h1.symm

end IsVertexMap

/-- The points of a disc are on its radii. -/
theorem exists_eq_radius {c p : ℂ} {r : ℝ} (hr : 0 < r) (hp : p ∈ closedBall c r) :
    ∃ z ∈ sphere (0 : ℂ) 1, ∃ t ∈ Icc (0 : ℝ) 1, p = c + t * (r * z) := by
  have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rw [mem_closedBall, dist_eq_norm] at hp
  rcases eq_or_ne (p - c) 0 with h | h
  · exact ⟨1, by simp, 0, by simp, by simpa using sub_eq_zero.1 h⟩
  · have h1 : (‖p - c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
    refine ⟨(p - c) / ‖p - c‖, ?_, ‖p - c‖ / r, ⟨by positivity, (div_le_one hr).2 hp⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 h)]
    · push_cast
      field_simp
      ring

namespace IsRoundDrawing

/-- Inside the disc of a vertex a drawing is a union of radii. -/
theorem radius_mem_iff (h : IsRoundDrawing T v ρ S) (i : ι) {p : ℂ} {t : ℝ}
    (hp : p ∈ closedBall (v i) (ρ i)) (ht : t ∈ Ioc (0 : ℝ) 1) :
    v i + t * (p - v i) ∈ S ↔ p ∈ S := by
  have h1 : ‖p - v i‖ ≤ ρ i := by rwa [← dist_eq_norm]
  have h2 := h.pos i
  rw [h.mem_iff i, h.mem_iff i, add_sub_cancel_left, mul_mem_cone_iff ht.1]
  · rw [mem_closedBall, dist_eq_norm]
    linarith
  · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1.le]
    nlinarith [ht.1, ht.2, norm_nonneg (p - v i)]

/-- Two points on radii to one string or one interval of the boundary of a disc are linked. -/
theorem areLinked (h : IsRoundDrawing T v ρ S) (i : ι) {D : Set ℂ} (hD : D ⊆ sphere (v i) (ρ i))
    (hD' : IsPreconnected D) (hDS : D ⊆ S ∨ D ⊆ Sᶜ) {p q : ℂ} (hp : p ∈ D) (hq : q ∈ D) {t u : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) (hu : u ∈ Ioc (0 : ℝ) 1) :
    AreLinked v S (v i + t * (p - v i)) (v i + u * (q - v i)) := by
  have hsub : ∀ x ∈ Ioc (0 : ℝ) 1 ×ˢ D,
      v i + x.1 * (x.2 - v i) ∈ closedBall (v i) (ρ i) \ {v i} := by
    rintro ⟨s, d⟩ ⟨hs, hd⟩
    have h1 := mem_sphere.1 (hD hd)
    rw [dist_eq_norm] at h1
    simp only at hs ⊢
    refine ⟨?_, fun h2 => ?_⟩
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, h1,
        Real.norm_of_nonneg hs.1.le]
      exact mul_le_of_le_one_left (h.pos i).le hs.2
    · rw [mem_singleton_iff, add_eq_left, mul_eq_zero, Complex.ofReal_eq_zero] at h2
      rcases h2 with h2 | h2
      · exact hs.1.ne' h2
      · rw [h2, norm_zero] at h1
        exact (h.pos i).ne h1
  have h2 : ∀ i, closedBall (v i) (ρ i) ⊆ closedBall (v i) (2 * ρ i) := fun i =>
    closedBall_subset_closedBall (by linarith [h.pos i])
  refine ⟨(fun x : ℝ × ℂ => v i + x.1 * (x.2 - v i)) '' Ioc (0 : ℝ) 1 ×ˢ D, ?_,
    (isPreconnected_Ioc.prod hD').image _ (by fun_prop), hDS.imp ?_ ?_, ?_, ⟨(t, p), ⟨ht, hp⟩, rfl⟩,
    ⟨(u, q), ⟨hu, hq⟩, rfl⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ball_subset_closedBall (h.subset_ball i (h2 i (hsub x hx).1))
  · rintro h3 _ ⟨x, hx, rfl⟩
    exact (h.radius_mem_iff i (sphere_subset_closedBall (hD hx.2)) hx.1).2 (h3 hx.2)
  · rintro h3 _ ⟨x, hx, rfl⟩ h4
    exact h3 hx.2 ((h.radius_mem_iff i (sphere_subset_closedBall (hD hx.2)) hx.1).1 h4)
  · rintro j ⟨x, hx, hxj⟩
    have h3 := hsub x hx
    simp only at hxj
    rw [hxj] at h3
    by_cases hj : i = j
    · subst hj
      exact h3.2 rfl
    · exact disjoint_left.1 (h.disjoint hj) (h2 i h3.1)
        (mem_closedBall_self (by linarith [h.pos j]))

end IsRoundDrawing

/-- **A homeomorphism between drawings with discs gives one between the drawings with vertices.** -/
theorem IsPictureMap.exists_isVertexMap {φ : ℂ ≃ₜ ℂ} (hφ : IsPictureMap v ρ S v' ρ' S' φ)
    (h : IsRoundDrawing T v ρ S) (h' : IsRoundDrawing T' v' ρ' S') :
    ∃ ψ, IsVertexMap v S v' S' ψ := by
  have : Finite ι :=
    finite_univ_iff.1 ((List.finite_toSet (discs T.word)).subset fun i _ => T.mem i)
  have h2 : ∀ i, closedBall (v i) (ρ i) ⊆ closedBall (v i) (2 * ρ i) := fun i =>
    closedBall_subset_closedBall (by linarith [h.pos i])
  have h2' : ∀ i, closedBall (v' i) (ρ' i) ⊆ closedBall (v' i) (2 * ρ' i) := fun i =>
    closedBall_subset_closedBall (by linarith [h'.pos i])
  obtain ⟨ψ, hψ, hψr⟩ := exists_linear_on_radii h.pos h'.pos
    (fun i j hij => (h.disjoint hij).mono (h2 i) (h2 j)) hφ.image_disc
  have hB : ∀ z, φ z ∈ closedBall (0 : ℂ) 1 ↔ z ∈ closedBall (0 : ℂ) 1 := fun z => by
    conv_lhs => rw [← hφ.image_closedBall]
    exact φ.injective.mem_set_image
  have hsphere : ∀ i, ∀ c ∈ sphere (0 : ℂ) 1, v i + ρ i * c ∈ sphere (v i) (ρ i) := fun i c hc =>
    (IsSameDisc.mem_sphere_iff (h.pos i)).2 hc
  have hsphere' : ∀ i, ∀ c ∈ sphere (0 : ℂ) 1, v' i + ρ' i * c ∈ sphere (v' i) (ρ' i) :=
    fun i c hc => (IsSameDisc.mem_sphere_iff (h'.pos i)).2 hc
  have hφd : ∀ i, ∀ c ∈ sphere (0 : ℂ) 1, φ (v i + ρ i * c) ∈ closedBall (v' i) (ρ' i) :=
    fun i c hc => hφ.image_disc i ▸ mem_image_of_mem φ (sphere_subset_closedBall (hsphere i c hc))
  have hmem : ∀ i, ∀ c ∈ sphere (0 : ℂ) 1, v i + ρ i * c ∈ S ↔ φ (v i + ρ i * c) ∈ S' :=
    fun i c hc => hφ.mem_iff _ (IsCutOut.sphere_subset h i (hsphere i c hc))
  have hlin : ∀ i, ∀ c ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ψ (v i + t * (ρ i * c)) ∈ closedBall (v' i) (ρ' i) := fun i c hc t ht => by
    have h3 := hφd i c hc
    rw [mem_closedBall, dist_eq_norm] at h3
    rw [hψr i c hc t ht, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h3
  have hcase : ∀ z : ℂ, (z ∉ ⋃ i, ball (v i) (ρ i)) ∨ ∃ i, ∃ c ∈ sphere (0 : ℂ) 1,
      ∃ t ∈ Icc (0 : ℝ) 1, z = v i + t * (ρ i * c) := fun z => by
    by_cases hz : z ∈ ⋃ i, ball (v i) (ρ i)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      exact Or.inr ⟨i, exists_eq_radius (h.pos i) (ball_subset_closedBall hi)⟩
    · exact Or.inl hz
  refine ⟨ψ, fun z => ?_, fun z hz => ?_, fun i => ?_, fun z hz => ?_, fun i c hc => ?_⟩
  · rcases hcase z with hz | ⟨i, c, hc, t, ht, rfl⟩
    · rw [hψ z hz, hB]
    · refine iff_of_true (ball_subset_closedBall (h'.subset_ball i (h2' i (hlin i c hc t ht))))
        (ball_subset_closedBall (h.subset_ball i (h2 i ?_)))
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, mem_sphere_zero_iff_norm.1 hc, mul_one, Real.norm_of_nonneg (h.pos i).le,
        Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (h.pos i).le ht.2
  · rcases hcase z with hz' | ⟨i, c, hc, t, ht, rfl⟩
    · rw [hψ z hz']
      exact hφ.mem_iff z ⟨hz, hz'⟩
    · rw [hψr i c hc t ht]
      rcases ht.1.eq_or_lt with rfl | ht0
      · have h3 : v i ∈ S := (h.mem_iff i _ (mem_closedBall_self (by linarith [h.pos i]))).2
          (Or.inl (sub_self _))
        have h4 : v' i ∈ S' := (h'.mem_iff i _ (mem_closedBall_self (by linarith [h'.pos i]))).2
          (Or.inl (sub_self _))
        simpa using iff_of_true h3 h4
      · rw [h'.radius_mem_iff i (hφd i c hc) ⟨ht0, ht.2⟩, ← hmem i c hc,
          ← h.radius_mem_iff i (sphere_subset_closedBall (hsphere i c hc)) ⟨ht0, ht.2⟩,
          add_sub_cancel_left]
  · have h3 := hψr i 1 (by simp) 0 (left_mem_Icc.2 zero_le_one)
    simpa using h3
  · have hz0 : z ∉ ⋃ i, ball (v i) (ρ i) := fun hz' => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz'
      have h3 := h.subset_ball i (h2 i (ball_subset_closedBall hi))
      exact (mem_ball_zero_iff.1 h3).ne (mem_sphere_zero_iff_norm.1 hz)
    have hv : ∀ i, v' i ∉ sphere (0 : ℂ) 1 := fun i hi => by
      have h3 := h'.subset_ball i (mem_closedBall_self (by linarith [h'.pos i]))
      exact (mem_ball_zero_iff.1 h3).ne (mem_sphere_zero_iff_norm.1 hi)
    rw [hψ z hz0]
    by_cases hzS : z ∈ S
    · rw [hφ.outer_mark z hz hzS]
      have hzS' : z ∈ S' := (h'.mem_iff_of_mem_sphere hz).2 ((h.mem_iff_of_mem_sphere hz).1 hzS)
      exact ⟨{z}, singleton_subset_iff.2 (sphere_subset_closedBall hz), isPreconnected_singleton,
        Or.inl (singleton_subset_iff.2 hzS'), fun i hi => hv i (mem_singleton_iff.1 hi ▸ hz), rfl,
        rfl⟩
    · have h3 := hφ.outer_gap z hz hzS
      have h4 := connectedComponentIn_subset (sphere 0 1 \ S') z
      exact ⟨_, h4.trans (sdiff_subset.trans sphere_subset_closedBall),
        isPreconnected_connectedComponentIn, Or.inr fun x hx => (h4 hx).2,
        fun i hi => hv i (h4 hi).1, h3,
        mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h3⟩)⟩
  · -- the boundary points in the direction `c` lie on one string or in one interval
    obtain ⟨D, hD, hD', hDS, h3, h4⟩ : ∃ D ⊆ sphere (v' i) (ρ' i), IsPreconnected D ∧
        (D ⊆ S' ∨ D ⊆ S'ᶜ) ∧ φ (v i + ρ i * c) ∈ D ∧ v' i + ρ' i * c ∈ D := by
      by_cases hcS : v i + ρ i * c ∈ S
      · have h5 := hφ.mark i c hc hcS
        have h6 := (hmem i c hc).1 hcS
        rw [h5] at h6 ⊢
        exact ⟨{v' i + ρ' i * c}, singleton_subset_iff.2 (hsphere' i c hc),
          isPreconnected_singleton, Or.inl (singleton_subset_iff.2 h6), rfl, rfl⟩
      · have h5 := hφ.gap i c hc hcS
        have h6 := connectedComponentIn_subset (sphere (v' i) (ρ' i) \ S') (v' i + ρ' i * c)
        exact ⟨_, h6.trans sdiff_subset, isPreconnected_connectedComponentIn,
          Or.inr fun x hx => (h6 hx).2, h5,
          mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h5⟩)⟩
    filter_upwards [Ioc_mem_nhdsGT (h.pos i), Ioc_mem_nhdsGT (h'.pos i)] with u hu hu'
    have h5 : u / ρ i ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hu.1 (h.pos i), (div_le_one (h.pos i)).2 hu.2⟩
    have h5' : u / ρ' i ∈ Ioc (0 : ℝ) 1 :=
      ⟨div_pos hu.1 (h'.pos i), (div_le_one (h'.pos i)).2 hu'.2⟩
    have h6 := h'.areLinked i hD hD' hDS h3 h4 h5 h5'
    have h0 : (ρ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.pos i).ne'
    have h0' : (ρ' i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h'.pos i).ne'
    have h7 : (↑(u / ρ i) : ℂ) * (ρ i * c) = u * c := by
      rw [Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ h0]
    have h7' : (↑(u / ρ' i) : ℂ) * (ρ' i * c) = u * c := by
      rw [Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ h0']
    rwa [← hψr i c hc _ (Ioc_subset_Icc_self h5), h7, add_sub_cancel_left, h7'] at h6

end VertexMap

/-! ### Discs of carried drawings

A diffeomorphism that carries one drawing onto another one is a translation near every vertex, but
need not respect the discs about the vertices. The discs may be shrunk along the rays, by a
diffeomorphism that keeps the drawing, until the translation sees them. -/

section Radial

variable {ι : Type} {X : ι → Colour} {v v' : ι → ℂ} {ρ ρ' : ι → ℝ} {S S' : Set ℂ}

/-- A diffeomorphism that keeps the rays from a point, is a dilation near this point and moves only
points of a given disc. -/
theorem exists_isOrientedDiffeo_radial (c : ℂ) {l r R : ℝ} (hl : 0 < l) (hr : 0 < r) (hrR : r < R)
    (hlR : l * r < R) :
    ∃ F : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo F ∧ (∀ z, ‖z‖ ≤ r → F (c + z) = c + l * z) ∧
      (∀ z, F z ≠ z → z ∈ closedBall c R) ∧ ∀ z, ∃ m : ℝ, 0 < m ∧ F (c + z) = c + m * z := by
  obtain ⟨F, hF, h1, h2, -, h3⟩ := PlaneDiffeo.exists_isOrientedDiffeo_dilation_real 0 hl hr hrR hlR
  simp only [Complex.ofReal_zero, sub_zero, zero_add, Complex.real_smul] at h1 h2 h3
  have ha := PlaneDiffeo.isOrientedDiffeo_affineHomeomorph (0 : ℂ) c one_pos
  set a := PlaneDiffeo.affineHomeomorph (0 : ℂ) c 1 one_ne_zero
  have haz (z : ℂ) : a z = c + z := by
    rw [PlaneDiffeo.affineHomeomorph_apply, sub_zero, one_smul]
  have hFa (z : ℂ) : (a.symm.trans F).trans a (c + z) = c + F z := by
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, ← haz z, a.symm_apply_apply, haz]
  refine ⟨(a.symm.trans F).trans a, (ha.symm.trans hF).trans ha, fun z hz => ?_, fun z hz => ?_,
    fun z => ?_⟩
  · rw [hFa, h1 z hz]
  · rw [mem_closedBall, dist_eq_norm]
    by_contra h
    refine hz ?_
    obtain ⟨y, rfl⟩ : ∃ y, z = c + y := ⟨z - c, by ring⟩
    rw [add_sub_cancel_left] at h
    rw [hFa, h2 y (not_le.1 h).le]
  · obtain ⟨m, hm, h⟩ := h3 z
    exact ⟨m, hm, by rw [hFa, h]⟩

/-- The disc of a vertex may be shrunk or blown up by a diffeomorphism that keeps the strings. -/
theorem exists_resize_one {c : ℂ} {n : ℕ} {ρ r : ℝ} (hρ : 0 < ρ)
    (hS : ∀ z ∈ closedBall c (2 * ρ), z ∈ S ↔ z - c ∈ cone n) (hr : 0 < r) (hrρ : r < 2 * ρ) :
    ∃ F : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo F ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → F (c + ρ * z) = c + r * z) ∧
      (∀ z, F z ≠ z → z ∈ closedBall c (2 * ρ)) ∧ ∀ z, F z ∈ S ↔ z ∈ S := by
  obtain ⟨F, hF, h1, h2, h3⟩ := exists_isOrientedDiffeo_radial c (div_pos hr hρ) hρ
    (by linarith : ρ < 2 * ρ) (by rwa [div_mul_cancel₀ _ hρ.ne'])
  refine ⟨F, hF, fun z hz => ?_, h2, fun z => ?_⟩
  · rw [h1, Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ.ne')]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le hz
  · by_cases hz : F z = z
    · rw [hz]
    · have hz' := h2 z hz
      have hFz := h2 (F z) fun h => hz (F.injective h)
      obtain ⟨m, hm, he⟩ := h3 (z - c)
      rw [add_sub_cancel] at he
      rw [hS _ hFz, hS _ hz', he, add_sub_cancel_left, mul_mem_cone_iff hm]

/-- The discs of the vertices may be shrunk or blown up by a diffeomorphism that keeps the
strings. -/
theorem exists_resize [Finite ι] {n : ι → ℕ} (hρ : ∀ i, 0 < ρ i)
    (hS : ∀ i, ∀ z ∈ closedBall (v i) (2 * ρ i), z ∈ S ↔ z - v i ∈ cone (n i))
    (hd : Pairwise fun i j => Disjoint (closedBall (v i) (2 * ρ i)) (closedBall (v j) (2 * ρ j)))
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hrρ : ∀ i, r i < 2 * ρ i) :
    ∃ F : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo F ∧
      (∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 → F (v i + ρ i * z) = v i + r i * z) ∧
      (∀ z, F z ≠ z → ∃ i, z ∈ closedBall (v i) (2 * ρ i)) ∧ ∀ z, F z ∈ S ↔ z ∈ S := by
  have hmem : ∀ i, ∀ {t : ℝ}, 0 < t → t < 2 * ρ i → ∀ z : ℂ, ‖z‖ ≤ 1 →
      v i + t * z ∈ closedBall (v i) (2 * ρ i) := fun i t ht htρ z hz => by
    rw [mem_closedBall, IsSameDisc.dist_eq ht]
    exact (mul_le_of_le_one_right ht.le hz).trans htρ.le
  have H : ∀ l : List ι, l.Nodup → ∃ F : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo F ∧
      (∀ i ∈ l, ∀ z : ℂ, ‖z‖ ≤ 1 → F (v i + ρ i * z) = v i + r i * z) ∧
      (∀ z, F z ≠ z → ∃ i ∈ l, z ∈ closedBall (v i) (2 * ρ i)) ∧ ∀ z, F z ∈ S ↔ z ∈ S := by
    intro l hl
    induction l with
    | nil => exact ⟨Homeomorph.refl ℂ, .refl, by simp, by simp, by simp⟩
    | cons j l ih =>
      obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
      obtain ⟨F, hF, h1, h2, h3⟩ := ih hl
      obtain ⟨G, hG, h4, h5, h6⟩ := exists_resize_one (hρ j) (hS j) (hr j) (hrρ j)
      refine ⟨F.trans G, hF.trans hG, fun i hi z hz => ?_, fun z hz => ?_, fun z =>
        (h6 _).trans (h3 z)⟩
      · rw [Homeomorph.trans_apply]
        rcases List.mem_cons.1 hi with rfl | hi
        · rw [show F (v i + ρ i * z) = v i + ρ i * z from ?_, h4 z hz]
          by_contra hne
          obtain ⟨k, hk, hk'⟩ := h2 _ hne
          exact disjoint_left.1 (hd (ne_of_mem_of_not_mem hk hj)) hk'
            (hmem i (hρ i) (by linarith [hρ i]) z hz)
        · rw [h1 i hi z hz]
          by_contra hne
          exact disjoint_left.1 (hd (ne_of_mem_of_not_mem hi hj).symm) (h5 _ hne)
            (hmem i (hr i) (hrρ i) z hz)
      · by_cases hz' : F z = z
        · rw [Homeomorph.trans_apply, hz'] at hz
          exact ⟨j, List.mem_cons_self, h5 z hz⟩
        · obtain ⟨i, hi, h⟩ := h2 z hz'
          exact ⟨i, List.mem_cons_of_mem j hi, h⟩
  have := Fintype.ofFinite ι
  obtain ⟨F, hF, h1, h2, h3⟩ := H _ Finset.univ.nodup_toList
  exact ⟨F, hF, fun i => h1 i (Finset.mem_toList.2 (Finset.mem_univ i)), fun z hz =>
    (h2 z hz).imp fun i h => h.2, h3⟩

/-- **A diffeomorphism that carries strings onto other ones is changed so that it carries discs
about the vertices onto each other.** Points are moved only where the given map moves points and in
the discs. -/
theorem exists_isOrientedDiffeo_discs [Finite ι] {n : ι → ℕ} (hρ : ∀ i, 0 < ρ i)
    (hρ' : ∀ i, 0 < ρ' i) (hS : ∀ i, ∀ z ∈ closedBall (v i) (2 * ρ i), z ∈ S ↔ z - v i ∈ cone (n i))
    (hS' : ∀ i, ∀ z ∈ closedBall (v' i) (2 * ρ' i), z ∈ S' ↔ z - v' i ∈ cone (n i))
    (hd : Pairwise fun i j => Disjoint (closedBall (v i) (2 * ρ i)) (closedBall (v j) (2 * ρ j)))
    (hd' : Pairwise fun i j =>
      Disjoint (closedBall (v' i) (2 * ρ' i)) (closedBall (v' j) (2 * ρ' j)))
    {ψ : ℂ ≃ₜ ℂ} (hψ : PlanarAlgebra.IsOrientedDiffeo ψ) (hψS : ψ '' S = S')
    (hv : ∀ i, ∀ᶠ z in 𝓝 (v i), ψ z = z + (v' i - v i)) :
    ∃ φ : ℂ ≃ₜ ℂ, PlanarAlgebra.IsOrientedDiffeo φ ∧ φ '' S = S' ∧
      (∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 → φ (v i + ρ i * z) = v' i + ρ' i * z) ∧
      ∀ z, φ z ≠ z → ψ z ≠ z ∨
        ∃ i, z ∈ closedBall (v i) (2 * ρ i) ∪ closedBall (v' i) (2 * ρ' i) := by
  choose ε hε hεψ using fun i => Metric.eventually_nhds_iff_ball.1 (hv i)
  have hr : ∀ i, ∃ r, 0 < r ∧ r < ε i ∧ r < 2 * ρ i ∧ r < 2 * ρ' i := fun i => by
    have h1 : 0 < min (ε i) (min (2 * ρ i) (2 * ρ' i)) :=
      lt_min (hε i) (lt_min (by linarith [hρ i]) (by linarith [hρ' i]))
    obtain ⟨r, hr, hr'⟩ := exists_between h1
    exact ⟨r, hr, (lt_min_iff.1 hr').1, lt_min_iff.1 (lt_min_iff.1 hr').2⟩
  choose r hr hrε hrρ hrρ' using hr
  obtain ⟨F, hF, h1, h2, h3⟩ := exists_resize hρ hS hd hr hrρ
  obtain ⟨F', hF', h1', h2', h3'⟩ := exists_resize hρ' hS' hd' hr hrρ'
  refine ⟨(F.trans ψ).trans F'.symm, isOrientedDiffeo_iff.2 ((hF.trans
    (isOrientedDiffeo_iff.1 hψ)).trans hF'.symm), ?_, fun i z hz => ?_, fun z hz => ?_⟩
  · refine ((F.trans ψ).trans F'.symm).surjective.forall.2 (fun z => ?_) |> Set.ext
    rw [Homeomorph.injective _ |>.mem_set_image, ← h3' (((F.trans ψ).trans F'.symm) z),
      Homeomorph.trans_apply, F'.apply_symm_apply, Homeomorph.trans_apply, ← hψS,
      ψ.injective.mem_set_image, h3]
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, F'.symm_apply_eq, h1 i z hz, h1' i z hz,
      hεψ i _ ?_]
    · ring
    · rw [mem_ball, IsSameDisc.dist_eq (hr i)]
      exact (mul_le_of_le_one_right (hr i).le hz).trans_lt (hrε i)
  · by_contra! h
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply] at hz
    have h4 : F z = z := by_contra fun hne => let ⟨i, hi⟩ := h2 z hne
      h.2 i (.inl hi)
    have h5 : F' z = z := by_contra fun hne => let ⟨i, hi⟩ := h2' z hne
      h.2 i (.inr hi)
    exact hz (by rw [h4, h.1, F'.symm_apply_eq, h5])

/-- **A diffeomorphism of the plane carries strings with discs onto other ones, if one carries the
strings onto the other ones.** -/
theorem HasRoundDiscs.exists_image_eq [Finite ι] (h : HasRoundDiscs X v ρ S)
    (h' : HasRoundDiscs X v' ρ' S') (hc : IsCarried (-3 / 5) (3 / 5) (3 / 5) univ v S v' S') :
    ∃ φ : ℂ ≃ₜ ℂ, PlanarAlgebra.IsOrientedDiffeo φ ∧ (∀ z, 1 ≤ ‖z‖ → φ z = z) ∧ φ '' S = S' ∧
      ∀ i, φ '' closedBall (v i) (ρ i) = closedBall (v' i) (ρ' i) ∧
        ∀ z : ℂ, ‖z‖ ≤ 1 → φ (v i + ρ i * z) = v' i + ρ' i * z := by
  obtain ⟨ψ, hψ, hbox, hψS, hv⟩ := hc
  obtain ⟨φ, hφ, hφS, hφv, hφψ⟩ := exists_isOrientedDiffeo_discs h.pos h'.pos h.mem_iff h'.mem_iff
    h.disjoint h'.disjoint hψ hψS fun i => hv i (mem_univ i)
  refine ⟨φ, hφ, fun z hz => ?_, hφS, fun i => ⟨?_, hφv i⟩⟩
  · by_contra hne
    rcases hφψ z hne with hne | ⟨i, hi | hi⟩
    · obtain ⟨h4, h5, h6⟩ := hbox z hne
      have h7 := Complex.sq_norm z
      rw [Complex.normSq_apply] at h7
      have h8 := abs_lt.1 h4
      nlinarith
    · exact hz.not_gt (mem_ball_zero_iff.1 (h.subset_ball i hi))
    · exact hz.not_gt (mem_ball_zero_iff.1 (h'.subset_ball i hi))
  · have hmem : ∀ {c : ℂ} {r : ℝ}, 0 < r → ∀ z : ℂ, c + r * z ∈ closedBall c r ↔ ‖z‖ ≤ 1 :=
      fun hr z => by rw [mem_closedBall, IsSameDisc.dist_eq hr, mul_le_iff_le_one_right hr]
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨z, rfl, -⟩ := IsSameDisc.exists_eq (h.pos i) (v i) q
      rw [hmem (h.pos i)] at hq
      rwa [hφv i z hq, hmem (h'.pos i)]
    · intro hp
      obtain ⟨z, rfl, -⟩ := IsSameDisc.exists_eq (h'.pos i) (v' i) p
      rw [hmem (h'.pos i)] at hp
      exact ⟨v i + ρ i * z, (hmem (h.pos i) z).2 hp, hφv i z hp⟩

end Radial

end FurtherNotions.PlanarIsotopy
