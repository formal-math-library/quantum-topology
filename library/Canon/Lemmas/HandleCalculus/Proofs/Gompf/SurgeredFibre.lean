/-
The part of a four-manifold over a triangle after surgeries on circles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.FibreCircle
import Canon.Lemmas.Surface.SurgeredSurface

/-!
# The part over a triangle after surgeries on circles

## Main results

* `HandleCalculus.Gompf.surgery_preimage`: if the circles of a surgery cut the part of a
  four-manifold over a closed set into a connected piece, then the surgery keeps this part connected
  and adds two to its Euler characteristic for each circle.
-/

open Set Function Filter Topology Metric AlgebraicTopology
open HandleCalculus.Wall (ClosedFour CircleModel SphereModel exists_meridian_coords)
open Manifold.CircleSurgery (circleVector)
open SimplyConnectedFour (IsSurgerySystem circleCores sphereCores)

noncomputable section

namespace HandleCalculus.Gompf

/-- The third coordinate axis. -/
def axis (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  t • EuclideanSpace.single 2 1

/-- The axis consists of the points for which the first two coordinates are zero. -/
theorem planePart_eq_zero_iff {a : EuclideanSpace ℝ (Fin 3)} :
    planePart a = 0 ↔ axis (a 2) = a := by
  constructor
  · intro h
    ext i
    fin_cases i
    exacts [(mul_zero _).trans (congrArg (fun v => v 0) h).symm,
      (mul_zero _).trans (congrArg (fun v => v 1) h).symm, mul_one _]
  · intro h
    rw [← h]
    ext i
    fin_cases i
    exacts [mul_zero _, mul_zero _]

theorem axis_apply (t : ℝ) : axis t 2 = t :=
  mul_one t

theorem planePart_axis (t : ℝ) : planePart (axis t) = 0 :=
  planePart_eq_zero_iff.2 (by rw [axis_apply])

theorem continuous_axis : Continuous axis :=
  continuous_id.smul continuous_const

theorem norm_axis (t : ℝ) : ‖axis t‖ = |t| := by
  rw [axis, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

theorem axis_eq_zero_iff {t : ℝ} : axis t = 0 ↔ t = 0 := by
  rw [← norm_eq_zero, norm_axis, abs_eq_zero]

/-- The two points of the sphere on the third axis. -/
def pole (b : Bool) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨axis (cond b 1 (-1)), mem_sphere_zero_iff_norm.2 (by cases b <;> simp [norm_axis])⟩

/-- The third coordinates of two poles have the same sign only if the poles are the same. -/
theorem pole_mul_pos {b c : Bool} : 0 < (pole b).1 2 * (pole c).1 2 ↔ b = c := by
  show 0 < axis _ 2 * axis _ 2 ↔ _
  rw [axis_apply, axis_apply]
  cases b <;> cases c <;> norm_num

/-- The points of the sphere on the third axis are the two poles. -/
theorem planePart_sphere_eq_zero_iff {s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    planePart s = 0 ↔ ∃ b, pole b = s := by
  constructor
  · intro h
    have h1 := planePart_eq_zero_iff.1 h
    have h2 := norm_axis ((s : EuclideanSpace ℝ (Fin 3)) 2)
    rw [h1, norm_eq_of_mem_sphere, eq_comm, abs_eq zero_le_one] at h2
    rcases h2 with h2 | h2
    · exact ⟨true, Subtype.ext ((congrArg axis h2).symm.trans h1)⟩
    · exact ⟨false, Subtype.ext ((congrArg axis h2).symm.trans h1)⟩
  · rintro ⟨b, rfl⟩
    exact planePart_axis _

variable {Z M : ClosedFour} {n : ℕ} {U : Fin n → CircleModel → Z.carrier}
  {G : Fin n → SphereModel → M.carrier} {K : Z.carrier → M.carrier} {Y : Type}
  {f : Z.carrier → Y} {g : M.carrier → Y} {D : Set Y} {J : Set (Fin n)}

/-- The parts over a set before and after a surgery agree off the cores. -/
theorem surgery_mem_iff (hK : IsSurgerySystem Z M U G K)
    (hJ : ∀ i ∉ J, (∀ p, f (U i p) ∉ D) ∧ ∀ q, g (G i q) ∉ D)
    (hU : ∀ i ∈ J, ∀ p, f (U i p) ∈ D ↔ planePart p.1 = 0)
    (hG : ∀ i ∈ J, ∀ q, g (G i q) ∈ D ↔ planePart q.1 = 0)
    (hoff : ∀ z, (∀ i, z ∉ range (U i)) → g (K z) = f z) {z : Z.carrier} (hz : z ∉ circleCores U) :
    g (K z) ∈ D ↔ f z ∈ D := by
  by_cases h : ∃ i p, U i p = z
  · obtain ⟨i, ⟨a, θ⟩, rfl⟩ := h
    have ha : a ≠ 0 := fun h0 => hz (mem_iUnion.2 ⟨i, θ, by rw [h0]⟩)
    rw [hK.map_tube i a ha]
    by_cases hi : i ∈ J
    · rw [hG i hi, hU i hi, Schoenflies.coe_sphereRetraction ha, map_smul, smul_eq_zero,
        or_iff_right (inv_ne_zero (norm_ne_zero_iff.2 ha))]
    · exact iff_of_false ((hJ i hi).2 _) ((hJ i hi).1 _)
  · rw [hoff z fun i ⟨p, hp⟩ => h ⟨i, p, hp⟩]

/-- **The part over a set after a surgery.** -/
theorem surgery_preimage [TopologicalSpace Y] (hK : IsSurgerySystem Z M U G K)
    (hJ : ∀ i ∉ J, (∀ p, f (U i p) ∉ D) ∧ ∀ q, g (G i q) ∉ D)
    (hU : ∀ i ∈ J, ∀ p, f (U i p) ∈ D ↔ planePart p.1 = 0)
    (hG : ∀ i ∈ J, ∀ q, g (G i q) ∈ D ↔ planePart q.1 = 0)
    (hoff : ∀ z, (∀ i, z ∉ range (U i)) → g (K z) = f z) (hS : (f ⁻¹' D).Nonempty)
    (hN : ∃ N, IsHomologyFinite ↥(f ⁻¹' D) N) (hb : IsPreconnected (f ⁻¹' D \ circleCores U)) :
    IsPreconnected (g ⁻¹' D) ∧ (∃ N, IsHomologyFinite ↥(g ⁻¹' D) N) ∧
      eulerCharacteristic ↥(g ⁻¹' D) = eulerCharacteristic ↥(f ⁻¹' D) + 2 * Nat.card J := by
  have : Nonempty Z.carrier := hS.to_type
  have hiff := @surgery_mem_iff _ _ _ _ _ _ _ _ _ _ _ hK hJ hU hG hoff
  have hUe := fun i => (hK.circleTube i).isOpenEmbedding
  have hGe := fun i => (hK.sphereTube i).isOpenEmbedding
  -- the annuli
  let A : J → Circle × ℝ → ↥(f ⁻¹' D) := fun i p =>
    ⟨U i (axis p.2, p.1), (hU i i.2 _).2 (planePart_axis _)⟩
  have hAr : ∀ i x, x ∈ range (A i) ↔ (x : Z.carrier) ∈ range (U i) := fun i x => by
    refine ⟨fun ⟨p, hp⟩ => ⟨_, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ => ⟨(p.2, p.1 2), ?_⟩⟩
    have h1 : axis (p.1 2) = p.1 := planePart_eq_zero_iff.1 ((hU i i.2 p).1 (hp ▸ x.2))
    exact Subtype.ext (Eq.trans (congrArg (fun a => U i (a, p.2)) h1) hp)
  have hax : IsEmbedding fun p : Circle × ℝ => (axis p.2, p.1) :=
    .of_leftInverse (f := fun q => (q.2, q.1 2)) (fun p => Prod.ext rfl (axis_apply _))
      (by fun_prop) ((continuous_axis.comp continuous_snd).prodMk continuous_fst)
  have hA : ∀ i, IsOpenEmbedding (A i) := fun i => by
    refine ⟨(IsEmbedding.subtypeVal.of_comp_iff).1 ((hUe i).isEmbedding.comp hax), ?_⟩
    convert (hUe i).isOpen_range.preimage continuous_subtype_val using 1
    exact Set.ext (hAr i)
  have hAd : Pairwise fun i k => Disjoint (range (A i)) (range (A k)) := fun i k hik =>
    disjoint_left.2 fun x hx hx' => disjoint_left.1 (hK.disjoint_circles (Subtype.coe_ne_coe.2 hik))
      ((hAr i x).1 hx) ((hAr k x).1 hx')
  -- their middle curves
  have hcl : IsClosed (circleCores U) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range ((hUe i).continuous.comp (.prodMk_right 0))).isClosed
  let C : Set ↥(f ⁻¹' D) := Subtype.val ⁻¹' circleCores U
  have hAC : ∀ i p, A i p ∈ C ↔ p.2 = 0 := fun i p => by
    constructor
    · exact fun h => by_contra fun h0 => hK.notMem_circleCores i (p := (axis p.2, p.1))
        (mt axis_eq_zero_iff.1 h0) h
    · exact fun h => mem_iUnion.2 ⟨i, p.1, by rw [← axis_eq_zero_iff.2 h]⟩
  have hCA : C ⊆ ⋃ i, range (A i) := fun x hx => by
    obtain ⟨i, θ, hθ⟩ := mem_iUnion.1 hx
    by_cases hi : i ∈ J
    · exact mem_iUnion.2 ⟨⟨i, hi⟩, (hAr _ x).2 ⟨_, hθ⟩⟩
    · exact ((hJ i hi).1 _ (hθ ▸ x.2)).elim
  -- the discs
  let L := Complex.orthonormalBasisOneI.repr
  let d : J × Bool → ℂ → ↥(g ⁻¹' D) := fun k z =>
    ⟨G k.1 (pole k.2, L z), (hG k.1 k.1.2 _).2 (planePart_axis _)⟩
  have hdr : ∀ k y, y ∈ range (d k) ↔
      (y : M.carrier) ∈ G k.1 '' {q | 0 < (pole k.2).1 2 * (q.1 : EuclideanSpace ℝ (Fin 3)) 2} := by
    refine fun k y => ⟨fun ⟨z, hz⟩ => ⟨_, pole_mul_pos.2 rfl, congrArg Subtype.val hz⟩, ?_⟩
    rintro ⟨⟨s, w⟩, hq, hqy⟩
    obtain ⟨b, rfl⟩ := planePart_sphere_eq_zero_iff.1 ((hG k.1 k.1.2 (s, w)).1 (hqy ▸ y.2))
    refine ⟨L.symm w, Subtype.ext ?_⟩
    rw [← hqy, ← pole_mul_pos.1 hq]
    exact congrArg (fun w => G k.1 (pole k.2, w)) (L.apply_symm_apply w)
  have hd : ∀ k, IsOpenEmbedding (d k) := fun k => by
    refine ⟨(IsEmbedding.subtypeVal.of_comp_iff).1 ((hGe k.1).isEmbedding.comp
      ((isEmbedding_prodMkRight _).comp L.toHomeomorph.isEmbedding)), ?_⟩
    have h1 : Continuous fun q : SphereModel =>
        (pole k.2).1 2 * (q.1 : EuclideanSpace ℝ (Fin 3)) 2 := by fun_prop
    convert ((hGe k.1).isOpenMap _ (isOpen_lt continuous_const h1)).preimage
      continuous_subtype_val using 1
    exact Set.ext (hdr k)
  have hdd : Pairwise fun k l => Disjoint (range (d k)) (range (d l)) := fun k l hkl => by
    refine disjoint_left.2 fun y ⟨z, hz⟩ ⟨w, hw⟩ => hkl ?_
    have h1 : G k.1 (pole k.2, L z) = G l.1 (pole l.2, L w) :=
      congrArg Subtype.val (hz.trans hw.symm)
    have h2 : k.1 = l.1 := by_contra fun hne => disjoint_left.1
      (hK.disjoint_spheres (Subtype.coe_ne_coe.2 hne)) ⟨_, rfl⟩ ⟨_, h1.symm⟩
    refine Prod.ext h2 (pole_mul_pos.1 ?_)
    rw [h2] at h1
    rw [show pole k.2 = pole l.2 from congrArg Prod.fst ((hGe l.1).injective h1)]
    exact pole_mul_pos.2 rfl
  -- the map of the surgery
  have hc : ∀ y : ↥(g ⁻¹' D), y ∈ (range fun k => d k 0) ↔ (y : M.carrier) ∈ sphereCores G := by
    refine fun y => ⟨fun ⟨k, hk⟩ => mem_iUnion.2 ⟨k.1, pole k.2, ?_⟩, fun hy => ?_⟩
    · rw [← hk]
      exact congrArg (fun w => G k.1 (pole k.2, w)) L.map_zero.symm
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 hy
      have h1 : g (G i (s, 0)) ∈ D := (congrArg (g · ∈ D) hs).mpr y.2
      have hi : i ∈ J := by_contra fun hi => (hJ i hi).2 _ h1
      obtain ⟨b, rfl⟩ := planePart_sphere_eq_zero_iff.1 ((hG i hi _).1 h1)
      exact ⟨(⟨i, hi⟩, b), Subtype.ext ((congrArg (fun w => G i (pole b, w)) L.map_zero).trans hs)⟩
  obtain ⟨Φ, hΦ⟩ := hK.exists_homeomorph_compl
  let e : ↥Cᶜ ≃ₜ ↥(range fun k => d k 0)ᶜ := by
    refine (SingularHomology.subspaceHomeomorph (W := f ⁻¹' D \ circleCores U) Cᶜ sdiff_subset
      fun x => ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩).trans ?_
    refine (SingularHomology.subspaceHomeomorph (T := (circleCores U)ᶜ)
      (W := f ⁻¹' D \ circleCores U) {x | f x ∈ D}
      (fun x hx => hx.2) fun x => ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩).symm.trans ?_
    refine (Φ.subtype (q := fun y => g y.1 ∈ D) fun x => ?_).trans ?_
    · rw [hΦ]
      exact (hiff x.2).symm
    refine (SingularHomology.subspaceHomeomorph (T := (sphereCores G)ᶜ)
      (W := g ⁻¹' D \ sphereCores G) {y | g y ∈ D}
      (fun x hx => hx.2) fun x => ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩).trans ?_
    exact (SingularHomology.subspaceHomeomorph (W := g ⁻¹' D \ sphereCores G) _ sdiff_subset
      fun y => ⟨fun h => ⟨y.2, mt (hc y).2 h⟩, fun h => mt (hc y).1 h.2⟩).symm
  have hCc := hcl.preimage (continuous_subtype_val (p := (· ∈ f ⁻¹' D)))
  refine ⟨?_, Surface.eulerCharacteristic_surgery hA hAd hCc hAC hCA hd hdd e hN⟩
  refine isPreconnected_iff_preconnectedSpace.2 (Surface.preconnectedSpace_surgery ?_ hd hdd e)
  rwa [← IsInducing.subtypeVal.isPreconnected_image, ← preimage_compl, Subtype.image_preimage_coe,
    ← sdiff_eq]

end HandleCalculus.Gompf
