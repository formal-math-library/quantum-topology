/-
A foam lies in space exactly if its polyhedron is embedded and the facets turn by the left hand.
-/
import Canon.LinkPoly.FoamEvaluation.Embedded
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Foams in space as embedded polyhedra

The triangles of a foam, glued along their common edges and vertices, make up a polyhedron.  Places
for the vertices in space give a map of the polyhedron that is affine on every triangle.  The foam
lies in space with these places exactly if this map is an embedding and the three facets at every
binding follow each other by the left-hand rule, that is, at decreasing angles about the binding.

## Main definitions

* `GlFoam.Foam.polyhedron`, `GlFoam.Foam.placement`: the polyhedron of a foam and its map to space.
* `GlFoam.MeetsByLeftHand`: the left-hand rule by angles.

## Main results

* `GlFoam.Foam.isEmbedded_iff_isEmbedding`: embedded foams are embedded polyhedra.
-/

open Real

namespace GlFoam

open Triangulation

section Angles

variable {d e f u v w : (ℝ × ℝ) × ℝ}

/-- Turning about the axis directed by `d` by the left hand one meets `u`, `v`, `w` in this order:
in the cylindrical coordinates of every positively oriented frame `(e, f, d)` their angles decrease,
within one turn. -/
def MeetsByLeftHand (d u v w : (ℝ × ℝ) × ℝ) : Prop :=
  ∀ e f, 0 < det3 e f d → ∃ r θ c : Fin 3 → ℝ, (∀ i, 0 < r i) ∧
    (∀ i, ![u, v, w] i = r i • (cos (θ i) • e + sin (θ i) • f) + c i • d) ∧
    θ 2 < θ 1 ∧ θ 1 < θ 0 ∧ θ 0 < θ 2 + 2 * π

/-- The vector with cylindrical coordinates `z` and `c` about the axis `d`. -/
private def ofFrame (d e f : (ℝ × ℝ) × ℝ) (z : ℂ) (c : ℝ) : (ℝ × ℝ) × ℝ :=
  z.re • e + z.im • f + c • d

private theorem ofFrame_exp (r t c : ℝ) : ofFrame d e f (r * Complex.exp (t * Complex.I)) c =
    r • (cos t • e + sin t • f) + c • d := by
  simp [ofFrame, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_smul]

/-- Every vector has coordinates in a frame. -/
private theorem exists_ofFrame (h : det3 e f d ≠ 0) (u : (ℝ × ℝ) × ℝ) :
    ∃ z c, u = ofFrame d e f z c := by
  have key : det3 e f d • u = det3 u f d • e + det3 e u d • f + det3 e f u • d := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      ring
  refine ⟨⟨(det3 e f d)⁻¹ * det3 u f d, (det3 e f d)⁻¹ * det3 e u d⟩,
    (det3 e f d)⁻¹ * det3 e f u, ?_⟩
  simp only [ofFrame, mul_smul, ← smul_add, ← key]
  rw [smul_smul, inv_mul_cancel₀ h, one_smul]

/-- The determinant with the axis in cylindrical coordinates. -/
private theorem det3_ofFrame (z w : ℂ) (a b : ℝ) :
    det3 d (ofFrame d e f z a) (ofFrame d e f w b) =
      (z.re * w.im - z.im * w.re) * det3 e f d := by
  simp only [det3, ofFrame, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Of two complex numbers the one to the left has a larger argument, by less than `π`. -/
private theorem exists_angle {z w : ℂ} (h : 0 < z.re * w.im - z.im * w.re) {r t : ℝ} (hr : 0 < r)
    (hz : z = r * Complex.exp (t * Complex.I)) :
    ∃ q s : ℝ, 0 < q ∧ t < s ∧ s < t + π ∧ w = q * Complex.exp (s * Complex.I) := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at h
  have hw0 : w / z ≠ 0 := by
    refine div_ne_zero ?_ hz0
    rintro rfl
    simp at h
  have him : 0 < (w / z).im := by
    rw [Complex.div_im, ← sub_div]
    exact div_pos (by linarith) (Complex.normSq_pos.2 hz0)
  have harg : 0 < (w / z).arg :=
    (Complex.arg_nonneg_iff.2 him.le).lt_of_ne fun h => him.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
  refine ⟨r * ‖w / z‖, t + (w / z).arg, mul_pos hr (norm_pos_iff.2 hw0), by linarith, ?_, ?_⟩
  · linarith [Complex.arg_lt_pi_iff.2 (.inr him.ne')]
  · calc w = z * (w / z) := (mul_div_cancel₀ w hz0).symm
      _ = r * Complex.exp (t * Complex.I) * (‖w / z‖ * Complex.exp ((w / z).arg * Complex.I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I, ← hz]
      _ = _ := by
        push_cast
        rw [add_mul, Complex.exp_add]
        ring

/-- Three numbers, each to the left of the one before, have increasing arguments. -/
private theorem exists_angles {z : Fin 3 → ℂ} (h : 0 < (z 0).re * (z 1).im - (z 0).im * (z 1).re)
    (h' : 0 < (z 1).re * (z 2).im - (z 1).im * (z 2).re) :
    ∃ r t : Fin 3 → ℝ, (∀ i, 0 < r i) ∧ (∀ i, z i = r i * Complex.exp (t i * Complex.I)) ∧
      t 0 < t 1 ∧ t 1 < t 2 ∧ t 2 < t 0 + 2 * π := by
  have h0 : z 0 ≠ 0 := fun e => by simp [e] at h
  obtain ⟨r₁, t₁, hr₁, h1, h2, h3⟩ := exists_angle h (norm_pos_iff.2 h0)
    (Complex.norm_mul_exp_arg_mul_I (z 0)).symm
  obtain ⟨r₂, t₂, hr₂, h4, h5, h6⟩ := exists_angle h' hr₁ h3
  refine ⟨![‖z 0‖, r₁, r₂], ![(z 0).arg, t₁, t₂], ?_, ?_, h1, h4, ?_⟩
  · exact Fin.forall_fin_succ.2 ⟨norm_pos_iff.2 h0, Fin.forall_fin_two.2 ⟨hr₁, hr₂⟩⟩
  · exact Fin.forall_fin_succ.2 ⟨(Complex.norm_mul_exp_arg_mul_I (z 0)).symm,
      Fin.forall_fin_two.2 ⟨h3, h6⟩⟩
  · change t₂ < (z 0).arg + 2 * π
    linarith

/-- A vector that is not zero is the last one of a positively oriented frame. -/
private theorem exists_frame (hd : d ≠ 0) : ∃ e f, 0 < det3 e f d := by
  have h : d.1.1 ≠ 0 ∨ d.1.2 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra! h
    exact hd (Prod.ext (Prod.ext h.1 h.2.1) h.2.2)
  obtain h | h | h := h
  · refine ⟨((0, 1), 0), ((0, 0), d.1.1), ?_⟩
    simpa [det3] using mul_self_pos.2 h
  · refine ⟨((0, 0), 1), ((d.1.2, 0), 0), ?_⟩
    simpa [det3] using mul_self_pos.2 h
  · refine ⟨((1, 0), 0), ((0, d.2), 0), ?_⟩
    simpa [det3] using mul_self_pos.2 h

/-- The left-hand rule by determinants is the one by angles. -/
theorem leftHandOrder_iff_meetsByLeftHand (hd : d ≠ 0) :
    LeftHandOrder d u v w ↔ MeetsByLeftHand d u v w := by
  suffices ∀ u : Fin 3 → (ℝ × ℝ) × ℝ,
      LeftHandOrder d (u 0) (u 1) (u 2) ↔ MeetsByLeftHand d (u 0) (u 1) (u 2) from
    this ![u, v, w]
  refine fun u => ?_
  have hu : ![u 0, u 1, u 2] = u := by
    ext1 i
    fin_cases i <;> rfl
  unfold MeetsByLeftHand
  rw [hu]
  constructor
  · intro h e f hef
    choose z c hz using fun i => exists_ofFrame hef.ne' (u i)
    have key {i j : Fin 3} (h : 0 < det3 d (u i) (u j)) :
        0 < (z i).re * (z j).im - (z i).im * (z j).re := by
      rw [hz, hz, det3_ofFrame] at h
      exact pos_of_mul_pos_left h hef.le
    suffices h : ∃ r θ : Fin 3 → ℝ, (∀ i, 0 < r i) ∧
        (∀ i, z i = r i * Complex.exp (θ i * Complex.I)) ∧
          θ 2 < θ 1 ∧ θ 1 < θ 0 ∧ θ 0 < θ 2 + 2 * π by
      obtain ⟨r, θ, hr, hz', h⟩ := h
      exact ⟨r, θ, c, hr, fun i => by rw [← ofFrame_exp, ← hz', ← hz], h⟩
    have hturn (t : ℝ) :
        Complex.exp ((t + 2 * π : ℝ) * Complex.I) = Complex.exp (t * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    obtain ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ := h
    · obtain ⟨r, t, hr, ht, h1, h2, h3⟩ := exists_angles (z := ![z 0, z 2, z 1]) (key h) (key h')
      refine ⟨![r 0, r 2, r 1], ![t 0 + 2 * π, t 2, t 1], ?_, ?_, h2, h3, ?_⟩
      · exact Fin.forall_fin_succ.2 ⟨hr 0, Fin.forall_fin_two.2 ⟨hr 2, hr 1⟩⟩
      · exact Fin.forall_fin_succ.2 ⟨(ht 0).trans (congrArg (_ * ·) (hturn _).symm),
          Fin.forall_fin_two.2 ⟨ht 2, ht 1⟩⟩
      · change t 0 + 2 * π < t 1 + 2 * π
        linarith
    · obtain ⟨r, t, hr, ht, h1, h2, h3⟩ := exists_angles (z := ![z 2, z 1, z 0]) (key h) (key h')
      refine ⟨![r 2, r 1, r 0], ![t 2, t 1, t 0], ?_, ?_, h1, h2, h3⟩
      · exact Fin.forall_fin_succ.2 ⟨hr 2, Fin.forall_fin_two.2 ⟨hr 1, hr 0⟩⟩
      · exact Fin.forall_fin_succ.2 ⟨ht 2, Fin.forall_fin_two.2 ⟨ht 1, ht 0⟩⟩
    · obtain ⟨r, t, hr, ht, h1, h2, h3⟩ := exists_angles (z := ![z 1, z 0, z 2]) (key h) (key h')
      refine ⟨![r 1, r 0, r 2], ![t 1, t 0, t 2 - 2 * π], ?_, ?_, ?_, h1, ?_⟩
      · exact Fin.forall_fin_succ.2 ⟨hr 1, Fin.forall_fin_two.2 ⟨hr 0, hr 2⟩⟩
      · refine Fin.forall_fin_succ.2 ⟨ht 1, Fin.forall_fin_two.2 ⟨ht 0, (ht 2).trans ?_⟩⟩
        refine congrArg (_ * ·) ?_
        change _ = Complex.exp ((t 2 - 2 * π : ℝ) * Complex.I)
        rw [← hturn (t 2 - 2 * π), sub_add_cancel]
      · change t 2 - 2 * π < t 0
        linarith
      · change t 1 < t 2 - 2 * π + 2 * π
        linarith
  · intro h
    obtain ⟨e, f, hef⟩ := exists_frame hd
    obtain ⟨r, θ, c, hr, hc, h1, h2, h3⟩ := h e f hef
    have key (i j : Fin 3) (h : 0 < sin (θ j - θ i)) : 0 < det3 d (u i) (u j) := by
      rw [hc, hc, ← ofFrame_exp, ← ofFrame_exp, det3_ofFrame]
      refine mul_pos ?_ hef
      convert mul_pos (mul_pos (hr i) (hr j)) h using 1
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sin_sub]
      ring
    have k1 (h : θ 1 - θ 2 < π) := key 2 1 (sin_pos_of_pos_of_lt_pi (by linarith) h)
    have k2 (h : θ 0 - θ 1 < π) := key 1 0 (sin_pos_of_pos_of_lt_pi (by linarith) h)
    have k3 (h : θ 2 + 2 * π - θ 0 < π) := key 0 2 (by
      rw [← sin_add_two_pi]
      exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    obtain h | h := lt_or_ge (θ 1 - θ 2) π
    · obtain h' | h' := lt_or_ge (θ 0 - θ 1) π
      · exact .inr (.inl ⟨k1 h, k2 h'⟩)
      · exact .inl ⟨k3 (by linarith), k1 h⟩
    · exact .inr (.inr ⟨k2 (by linarith), k3 (by linarith)⟩)

end Angles

section Polyhedron

variable {α : Type} [DecidableEq α]

/-- The polyhedron that is glued from the triangles of a foam: the union of the triangles spanned by
the unit vectors of their vertices. -/
def Foam.polyhedron (F : Foam α) : Set (α → ℝ) :=
  ⋃ t, convexHull ℝ (Set.range fun i => Pi.single (F.vertex t i) 1)

/-- The map of the polyhedron of a foam to space that takes the vertices to their places and is
affine on every triangle. -/
def Foam.placement (F : Foam α) (place : α → (ℝ × ℝ) × ℝ) (x : F.polyhedron) : (ℝ × ℝ) × ℝ :=
  ∑ v ∈ points F.vertex, x.1 v • place v

/-- The convex hull of unit vectors. -/
private theorem mem_hull_iff {S : Finset α} {x : α → ℝ} :
    x ∈ convexHull ℝ ((fun v => (Pi.single v 1 : α → ℝ)) '' S) ↔
      (∀ v, 0 ≤ x v) ∧ (∀ v ∉ S, x v = 0) ∧ ∑ v ∈ S, x v = 1 := by
  constructor
  · refine fun h => convexHull_min (s := (fun v => (Pi.single v 1 : α → ℝ)) '' S)
      (t := {x | (∀ v, 0 ≤ x v) ∧ (∀ v ∉ S, x v = 0) ∧ ∑ v ∈ S, x v = 1}) ?_ ?_ h
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨fun w => ?_, fun w hw => ?_, ?_⟩
      · exact (Pi.single_nonneg.2 (zero_le_one (α := ℝ)) : (0 : α → ℝ) ≤ Pi.single v 1) w
      · exact Pi.single_eq_of_ne (ne_of_mem_of_not_mem hv hw).symm 1
      · exact (Finset.sum_pi_single' v 1 S).trans (if_pos hv)
    · intro x hx y hy a b ha hb hab
      refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
      · exact add_nonneg (mul_nonneg ha (hx.1 v)) (mul_nonneg hb (hy.1 v))
      · simp [hx.2.1 v hv, hy.2.1 v hv]
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.2, hy.2.2, hab]
  · rintro ⟨h0, h1, h2⟩
    have hx : x = ∑ v ∈ S, x v • (Pi.single v 1 : α → ℝ) := by
      ext w
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq]
      split_ifs with hw
      exacts [rfl, h1 w hw]
    rw [hx]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => h0 v) h2 fun v hv =>
      subset_convexHull ℝ _ ⟨v, hv, rfl⟩

section Linear

variable (F : Foam α) (place : α → (ℝ × ℝ) × ℝ)

/-- The polyhedron of a foam is compact. -/
theorem Foam.isCompact_polyhedron : IsCompact F.polyhedron :=
  isCompact_iUnion fun _ => (Set.finite_range _).isCompact_convexHull ℝ

/-- The vertices of a triangle. -/
private def Foam.corners (t : Fin F.numTriangles) : Finset α :=
  Finset.univ.image (F.vertex t)

private theorem coe_corners (t : Fin F.numTriangles) :
    (F.corners t : Set α) = Set.range (F.vertex t) := by
  simp [Foam.corners]

variable {F} in
/-- The points of a triangle of the polyhedron by their coordinates. -/
theorem Foam.mem_convexHull_vertex_iff {t : Fin F.numTriangles} {x : α → ℝ} :
    x ∈ convexHull ℝ (Set.range fun i => (Pi.single (F.vertex t i) 1 : α → ℝ)) ↔
      (∀ v, 0 ≤ x v) ∧ (∀ v ∉ Set.range (F.vertex t), x v = 0) ∧ ∑ i, x (F.vertex t i) = 1 := by
  have h := mem_hull_iff (S := F.corners t) (x := x)
  rw [coe_corners, ← Set.range_comp] at h
  refine h.trans (and_congr_right' (and_congr ?_ ?_))
  · simp only [← Finset.mem_coe, coe_corners]
  · rw [Foam.corners, Finset.sum_image fun i _ j _ h => F.vertex_injective t h]

private theorem corners_subset (t : Fin F.numTriangles) : F.corners t ⊆ points F.vertex := by
  intro v hv
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (t, i))

private theorem mem_polyhedron {x : α → ℝ} : x ∈ F.polyhedron ↔
    ∃ t, x ∈ convexHull ℝ ((fun v => (Pi.single v 1 : α → ℝ)) '' F.corners t) := by
  simp only [Foam.polyhedron, Set.mem_iUnion, coe_corners, ← Set.range_comp]
  rfl

/-- The linear extension of the placement. -/
private def Foam.linearPlacement : (α → ℝ) →ₗ[ℝ] (ℝ × ℝ) × ℝ :=
  ∑ v ∈ points F.vertex, (LinearMap.proj v).smulRight (place v)

private theorem linearPlacement_apply (x : α → ℝ) :
    F.linearPlacement place x = ∑ v ∈ points F.vertex, x v • place v := by
  simp [Foam.linearPlacement]

/-- The images of simplices on vertices of the foam. -/
private theorem image_hull {S : Set α} (hS : S ⊆ points F.vertex) :
    F.linearPlacement place '' convexHull ℝ ((fun v => (Pi.single v 1 : α → ℝ)) '' S) =
      convexHull ℝ (place '' S) := by
  rw [LinearMap.image_convexHull, Set.image_image]
  refine congrArg _ (Set.image_congr fun v hv => ?_)
  rw [linearPlacement_apply, Finset.sum_eq_single v]
  · simp
  · intro w _ hw
    simp [Pi.single_eq_of_ne hw]
  · exact fun h => (h (hS hv)).elim

/-- The map is an embedding if it is injective. -/
private theorem isEmbedding_iff :
    Topology.IsEmbedding (F.placement place) ↔
      Set.InjOn (F.linearPlacement place) F.polyhedron := by
  have h : F.placement place = F.polyhedron.domRestrict (F.linearPlacement place) :=
    funext fun x => (linearPlacement_apply F place x.1).symm
  have := isCompact_iff_compactSpace.1 F.isCompact_polyhedron
  have hc : Continuous (F.placement place) :=
    continuous_finsetSum _ fun v _ => ((continuous_apply v).comp continuous_subtype_val).smul
      continuous_const
  refine ⟨fun e => Set.injOn_iff_injective.2 (h ▸ e.injective), fun e => ?_⟩
  exact (hc.isClosedEmbedding (h ▸ Set.injOn_iff_injective.1 e)).isEmbedding

/-- The map is injective on a triangle whose corners are in general position. -/
private theorem injOn_hull {t : Fin F.numTriangles}
    (h : AffineIndependent ℝ (place ∘ F.vertex t)) : Set.InjOn (F.linearPlacement place)
      (convexHull ℝ ((fun v => (Pi.single v 1 : α → ℝ)) '' F.corners t)) := by
  have hs {M : Type} [AddCommMonoid M] (g : α → M) :
      ∑ v ∈ F.corners t, g v = ∑ i, g (F.vertex t i) :=
    Finset.sum_image fun i _ j _ hij => F.vertex_injective t hij
  have key {x : α → ℝ}
      (hx : x ∈ convexHull ℝ ((fun v => (Pi.single v 1 : α → ℝ)) '' F.corners t)) :
      ∑ i, (x ∘ F.vertex t) i = 1 ∧ F.linearPlacement place x =
        Finset.univ.affineCombination ℝ (place ∘ F.vertex t) (x ∘ F.vertex t) := by
    obtain ⟨-, h1, h2⟩ := mem_hull_iff.1 hx
    have h3 : ∑ i, (x ∘ F.vertex t) i = 1 := (hs x).symm.trans h2
    refine ⟨h3, ?_⟩
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ h3, linearPlacement_apply,
      ← Finset.sum_subset (corners_subset F t) fun v _ hv => by rw [h1 v hv, zero_smul], hs]
    rfl
  intro x hx y hy hxy
  obtain ⟨hx1, hx2⟩ := key hx
  obtain ⟨hy1, hy2⟩ := key hy
  have := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ _).1 h _ _ hx1 hy1
    (hx2.symm.trans (hxy.trans hy2))
  ext v
  by_cases hv : v ∈ F.corners t
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact congrFun this i
  · rw [(mem_hull_iff.1 hx).2.1 v hv, (mem_hull_iff.1 hy).2.1 v hv]

end Linear

/-- **Embedded foams are embedded polyhedra.**  A foam lies in space with its vertices at given
places exactly if the map of its polyhedron to space that is affine on the triangles is an embedding
and at every binding, directed as its thin sides are, the three facets follow each other by the
left-hand rule. -/
theorem Foam.isEmbedded_iff_isEmbedding (F : Foam α) (place : α → (ℝ × ℝ) × ℝ) :
    F.IsEmbedded place ↔ Topology.IsEmbedding (F.placement place) ∧
      ∀ s, IsThick F.vertex F.prev s →
        MeetsByLeftHand (place (tail F.vertex s) - place (head F.vertex s))
          (place (F.vertex s.1 (s.2 + 2)) - place (head F.vertex s))
          (place (F.vertex (F.prev (F.prev s)).1 ((F.prev (F.prev s)).2 + 2)) -
            place (head F.vertex s))
          (place (F.vertex (F.prev s).1 ((F.prev s).2 + 2)) - place (head F.vertex s)) := by
  have himage (t) : F.linearPlacement place ''
      convexHull ℝ ((fun v => (Pi.single v 1 : α → ℝ)) '' F.corners t) =
        convexHull ℝ (Set.range (place ∘ F.vertex t)) := by
    rw [image_hull F place (corners_subset F t), coe_corners, Set.range_comp]
  have hinter (t t') : F.linearPlacement place ''
      convexHull ℝ ((fun v => (Pi.single v 1 : α → ℝ)) '' (F.corners t ∩ F.corners t')) =
        convexHull ℝ (place '' (Set.range (F.vertex t) ∩ Set.range (F.vertex t'))) := by
    rw [image_hull F place (Set.inter_subset_left.trans (corners_subset F t)), coe_corners,
      coe_corners]
  have hmem (s) : tail F.vertex s ∈ points F.vertex ∧ head F.vertex s ∈ points F.vertex :=
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ (s.1, s.2)),
      Finset.mem_image_of_mem _ (Finset.mem_univ (s.1, s.2 + 1))⟩
  have hleft (h : Set.InjOn place (points F.vertex : Set α)) (s) :
      place (tail F.vertex s) - place (head F.vertex s) ≠ 0 := fun e => by
    have := F.vertex_injective s.1 (h (hmem s).1 (hmem s).2 (sub_eq_zero.1 e))
    omega
  rw [isEmbedding_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun x hx y hy hxy => ?_, fun s hs =>
      (leftHandOrder_iff_meetsByLeftHand (hleft h1 s)).1 (h4 s hs)⟩
    obtain ⟨t, hx⟩ := (mem_polyhedron F).1 hx
    obtain ⟨t', hy⟩ := (mem_polyhedron F).1 hy
    have h := h3 t t' ⟨(himage t).subset ⟨x, hx, rfl⟩, (himage t').subset ⟨y, hy, hxy.symm⟩⟩
    rw [← hinter] at h
    obtain ⟨z, hz, hzx⟩ := h
    rw [← injOn_hull F place (h2 t) (convexHull_mono (Set.image_mono Set.inter_subset_left) hz) hx
      hzx]
    exact injOn_hull F place (h2 t') (convexHull_mono (Set.image_mono Set.inter_subset_right) hz) hy
      (hzx.trans hxy)
  · rintro ⟨h, h4⟩
    have h1 : Set.InjOn place (points F.vertex : Set α) := by
      have key {v : α} (hv : v ∈ points F.vertex) : (Pi.single v 1 : α → ℝ) ∈ F.polyhedron ∧
          F.linearPlacement place (Pi.single v 1) = place v := by
        obtain ⟨⟨t, i⟩, -, rfl⟩ := Finset.mem_image.1 hv
        have h := image_hull F place (S := {F.vertex t i}) (Set.singleton_subset_iff.2 hv)
        simp only [Set.image_singleton, convexHull_singleton, Set.singleton_eq_singleton_iff] at h
        exact ⟨Set.mem_iUnion.2 ⟨t, subset_convexHull ℝ _ ⟨i, rfl⟩⟩, h⟩
      intro v hv w hw hvw
      have := congrFun (h (key hv).1 (key hw).1
        ((key hv).2.trans (hvw.trans (key hw).2.symm))) w
      by_contra hne
      simp [Pi.single_eq_of_ne (Ne.symm hne)] at this
    refine ⟨h1, fun t => ?_, fun t t' => ?_, fun s hs =>
      (leftHandOrder_iff_meetsByLeftHand (hleft h1 s)).2 (h4 s hs)⟩
    · by_contra hI
      obtain ⟨I, P, hP, hP'⟩ := Convex.radon_partition hI
      have key (I : Set (Fin 3)) (hP : P ∈ convexHull ℝ (place ∘ F.vertex t '' I)) :
          ∃ x ∈ F.polyhedron, F.linearPlacement place x = P ∧ ∑ v ∈ F.corners t, x v = 1 ∧
            ∀ i ∉ I, x (F.vertex t i) = 0 := by
        classical
        have hI : F.vertex t '' I ⊆ F.corners t :=
          (Set.image_subset_range _ I).trans (coe_corners F t).superset
        rw [Set.image_comp, ← image_hull F place (hI.trans (corners_subset F t))] at hP
        obtain ⟨x, hx, rfl⟩ := hP
        have hx' := convexHull_mono (Set.image_mono hI) hx
        refine ⟨x, (mem_polyhedron F).2 ⟨t, hx'⟩, rfl, (mem_hull_iff.1 hx').2.2, fun i hi => ?_⟩
        rw [show F.vertex t '' I = ((Finset.univ.filter (· ∈ I)).image (F.vertex t) : Finset α) by
          simp, mem_hull_iff] at hx
        refine hx.2.1 _ fun h => hi ?_
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 h
        exact F.vertex_injective t hji ▸ (Finset.mem_filter.1 hj).2
      obtain ⟨x, hx, hxP, hx1, hx0⟩ := key I hP
      obtain ⟨y, hy, hyP, -, hy0⟩ := key Iᶜ hP'
      obtain rfl := h hx hy (hxP.trans hyP.symm)
      refine zero_ne_one (α := ℝ) ((Finset.sum_eq_zero fun v hv => ?_).symm.trans hx1)
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      by_cases hi : i ∈ I
      exacts [hy0 i (Set.notMem_compl_iff.2 hi), hx0 i hi]
    · rintro P ⟨hP, hP'⟩
      rw [← himage] at hP hP'
      obtain ⟨x, hx, rfl⟩ := hP
      obtain ⟨y, hy, hxy⟩ := hP'
      obtain rfl := h ((mem_polyhedron F).2 ⟨t', hy⟩) ((mem_polyhedron F).2 ⟨t, hx⟩) hxy
      rw [← hinter]
      refine ⟨y, ?_, rfl⟩
      rw [← Finset.coe_inter, mem_hull_iff]
      rw [mem_hull_iff] at hx hy
      have h0 (v) (hv : v ∉ F.corners t ∩ F.corners t') : y v = 0 := by
        by_cases hv' : v ∈ F.corners t
        exacts [hy.2.1 v fun h => hv (Finset.mem_inter.2 ⟨hv', h⟩), hx.2.1 v hv']
      exact ⟨hx.1, h0, (Finset.sum_subset Finset.inter_subset_left fun v _ => h0 v).trans hx.2.2⟩

end Polyhedron

end GlFoam
