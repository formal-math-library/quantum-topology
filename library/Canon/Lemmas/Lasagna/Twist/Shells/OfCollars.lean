/-
Collared diagrams in a shell as shells of link cobordisms.
-/
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.Knot.Cobordism.Charts
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Lasagna.GlTwo.Coned.Coordinates
import Canon.Lemmas.Lasagna.GlTwo.Reading.Mirror
import Canon.Lemmas.Lasagna.Twist.Shells.Collar

/-!
# Collared diagrams are shells of cobordisms

A diagram with one centred ball of radius `1/2` between vertical mirrors of links of space, whose
surface misses the ray over the pole and is the cone on the links near both spheres, is the shell
of a link cobordism.  The cobordism is the preimage of the surface prolonged by cylinders, and it
is oriented against the positive bases of the surface, as the shell turns the pair (velocity,
upwards) into the pair (velocity, outwards).

## Main results

* `Lasagna.Diagram.IsShellOf.exists_of_collars`: the cobordism.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Metric Set Function Module Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The preimage in space-time of a point of four-space off the ray over the pole. -/
def shellSource (y : E4) : E3 × ℝ :=
  (Knot.mirrorMap (Knot.stereoProj (‖y‖⁻¹ • y)), 2 * ‖y‖ - 1)

theorem norm_mirroredShellPoint {q : E3 × ℝ} (hq : -1 ≤ q.2) : ‖shellPoint q‖ = (1 + q.2) / 2 := by
  rw [shellPoint, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg (by linarith)]

theorem shellPoint_apply_three_ne_norm {q : E3 × ℝ} (hq : -1 < q.2) :
    shellPoint q 3 ≠ ‖shellPoint q‖ := by
  rw [norm_mirroredShellPoint hq.le, shellPoint, PiLp.smul_apply, smul_eq_mul]
  intro h
  exact Knot.stereoInv_apply_three_ne_one _
    (mul_left_cancel₀ (b := (Knot.stereoInv (Knot.mirrorMap q.1) : E4) 3) (c := 1)
      (by linarith : (1 + q.2) / 2 ≠ 0) (h.trans (mul_one _).symm))

theorem contDiff_mirroredShellPoint : ContDiff ℝ ∞ shellPoint :=
  ((contDiff_const.add contDiff_snd).div_const 2).smul
    (Knot.contDiff_coe_stereoInv.comp (Knot.mirrorMap.contDiff.comp contDiff_fst))

theorem ne_zero_of_apply_three_ne_norm {y : E4} (hy : y 3 ≠ ‖y‖) : y ≠ 0 := by
  rintro rfl
  simp at hy

theorem inv_norm_smul_apply_three_ne_one {y : E4} (hy : y 3 ≠ ‖y‖) :
    (‖y‖⁻¹ • y) 3 ≠ 1 := by
  have h0 := norm_ne_zero_iff.2 (ne_zero_of_apply_three_ne_norm hy)
  rw [PiLp.smul_apply, smul_eq_mul]
  exact fun h => hy (by field_simp at h; linarith)

theorem shellPoint_shellSource {y : E4} (hy : y 3 ≠ ‖y‖) : shellPoint (shellSource y) = y := by
  have h0 := norm_ne_zero_iff.2 (ne_zero_of_apply_three_ne_norm hy)
  have hm : ∀ x : E3, Knot.mirrorMap (Knot.mirrorMap x) = x := fun x => by
    ext i
    fin_cases i <;> simp [Knot.mirrorMap_apply]
  show ((1 + (2 * ‖y‖ - 1)) / 2) • (Knot.stereoInv (Knot.mirrorMap (Knot.mirrorMap
    (Knot.stereoProj (‖y‖⁻¹ • y)))) : E4) = y
  rw [hm, Knot.stereoInv_stereoProj (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0])
    (inv_norm_smul_apply_three_ne_one hy), smul_smul, show (1 + (2 * ‖y‖ - 1)) / 2 = ‖y‖ by ring,
    mul_inv_cancel₀ h0, one_smul]

theorem shellSource_shellPoint {q : E3 × ℝ} (hq : -1 < q.2) : shellSource (shellPoint q) = q := by
  have hpos : (0 : ℝ) < (1 + q.2) / 2 := by linarith
  have hm : ∀ x : E3, Knot.mirrorMap (Knot.mirrorMap x) = x := fun x => by
    ext i
    fin_cases i <;> simp [Knot.mirrorMap_apply]
  refine Prod.ext ?_ ?_
  · show Knot.mirrorMap (Knot.stereoProj (‖shellPoint q‖⁻¹ • shellPoint q)) = q.1
    rw [norm_mirroredShellPoint hq.le, shellPoint, inv_smul_smul₀ hpos.ne',
      Knot.stereoProj_stereoInv, hm]
  · show 2 * ‖shellPoint q‖ - 1 = q.2
    rw [norm_mirroredShellPoint hq.le]
    ring

theorem isOpen_apply_three_ne_norm : IsOpen {y : E4 | y 3 ≠ ‖y‖} :=
  isOpen_ne_fun (EuclideanSpace.proj (3 : Fin 4)).continuous continuous_norm

theorem contDiffOn_shellSource : ContDiffOn ℝ ∞ shellSource {y : E4 | y 3 ≠ ‖y‖} := by
  have hn : ContDiffOn ℝ ∞ (fun y : E4 => ‖y‖) {y : E4 | y 3 ≠ ‖y‖} := fun y hy =>
    (contDiffAt_id.norm ℝ (ne_zero_of_apply_three_ne_norm hy)).contDiffWithinAt
  have hu : ContDiffOn ℝ ∞ (fun y : E4 => ‖y‖⁻¹ • y) {y : E4 | y 3 ≠ ‖y‖} :=
    (hn.inv fun y hy => norm_ne_zero_iff.2 (ne_zero_of_apply_three_ne_norm hy)).smul contDiffOn_id
  exact (Knot.mirrorMap.contDiff.comp_contDiffOn (Knot.contDiffOn_stereoProj.comp hu
    fun y hy => inv_norm_smul_apply_three_ne_one hy)).prodMk
      ((contDiffOn_const.mul hn).sub contDiffOn_const)

/-- The pair of forms that the shell pulls back from two vectors, taken in the opposite order. -/
def reversedForms (L : (E3 × ℝ) →L[ℝ] E4) (a b : E4) :
    ((E3 × ℝ) →L[ℝ] ℝ) × ((E3 × ℝ) →L[ℝ] ℝ) :=
  ((innerSL ℝ b).comp L, (innerSL ℝ a).comp L)

/-- The forms are positive on preimages of a negative change of the two vectors. -/
theorem wedge_reversedForms_pos {L : (E3 × ℝ) →L[ℝ] E4} {a b : E4} {u v : E3 × ℝ} {α β : ℝ × ℝ}
    (hab : ∀ x y : ℝ, x • a + y • b = 0 → x = 0 ∧ y = 0)
    (ha : a = α.1 • L u + α.2 • L v) (hb : b = β.1 • L u + β.2 • L v)
    (hd : α.1 * β.2 - α.2 * β.1 < 0) : 0 < Knot.wedge (reversedForms L a b) u v := by
  have hgram : ⟪a, b⟫ * ⟪a, b⟫ < ⟪a, a⟫ * ⟪b, b⟫ := by
    have hz : ⟪a, a⟫ • b - ⟪a, b⟫ • a ≠ 0 := fun h => by
      obtain ⟨-, h2⟩ := hab (-⟪a, b⟫) ⟪a, a⟫ (by rw [← h]; module)
      have ha0 : a = 0 := inner_self_eq_zero.1 h2
      exact one_ne_zero (hab 1 0 (by simp [ha0])).1
    have haa : 0 < ⟪a, a⟫ := lt_of_le_of_ne real_inner_self_nonneg fun h => by
      exact one_ne_zero (hab 1 0 (by simp [inner_self_eq_zero.1 h.symm])).1
    have hp : 0 < ⟪⟪a, a⟫ • b - ⟪a, b⟫ • a, ⟪a, a⟫ • b - ⟪a, b⟫ • a⟫ :=
      lt_of_le_of_ne real_inner_self_nonneg fun h => hz (inner_self_eq_zero.1 h.symm)
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a b] at hp ⊢
    nlinarith
  have e : ∀ c, ⟪c, a⟫ = α.1 * ⟪c, L u⟫ + α.2 * ⟪c, L v⟫ ∧
      ⟪c, b⟫ = β.1 * ⟪c, L u⟫ + β.2 * ⟪c, L v⟫ := fun c =>
    ⟨by conv_lhs => rw [ha, inner_add_right, real_inner_smul_right, real_inner_smul_right],
      by conv_lhs => rw [hb, inner_add_right, real_inner_smul_right, real_inner_smul_right]⟩
  have key : (α.1 * β.2 - α.2 * β.1) * Knot.wedge (reversedForms L a b) u v =
      ⟪b, a⟫ * ⟪a, b⟫ - ⟪b, b⟫ * ⟪a, a⟫ := by
    rw [(e b).1, (e a).2, (e b).2, (e a).1]
    show _ * (⟪b, L u⟫ * ⟪a, L v⟫ - ⟪b, L v⟫ * ⟪a, L u⟫) = _
    ring
  by_contra h
  have := mul_nonneg_of_nonpos_of_nonpos hd.le (not_lt.1 h)
  rw [key, real_inner_comm a b] at this
  linarith

/-- The vectors of a positive basis are independent. -/
theorem Surface.independent_of_mem_frames (S : Surface (𝓡 4) E4)
    {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hq : q ∈ S.frames) (x y : ℝ)
    (h : x • fibreVec q.1 + y • fibreVec q.2 = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨X, _, _, _, _, _, oX, i, ν, -, -, hid, -, -, -, -, -, hf, -⟩ := S.exists_parametrization'
  rw [hf] at hq
  obtain ⟨s, b, -, rfl⟩ := hq
  have hz : x • b 0 + y • b 1 = 0 := hid s <| by
    rw [map_add, map_smul, map_smul]
    exact h.trans (ContinuousLinearMap.map_zero _).symm
  have hr := fun k => DFunLike.congr_fun (congrArg b.repr hz) k
  exact ⟨by simpa using hr 0, by simpa using hr 1⟩

/-- The shell's differential at a point of a cylinder. -/
theorem fderiv_shellPoint_cylinder {n : ℕ} (L : Knot.Link (𝓡 3) E3 n) (i : Fin n) (s t : ℝ) :
    fderiv ℝ shellPoint (L i s, t) (deriv (L i) s, 0) =
        ((1 + t) / 2) • deriv (fun r => (L.mirror.toSphere i r : E4)) s ∧
      fderiv ℝ shellPoint (L i s, t) (0, 1) = (1 / 2 : ℝ) • (L.mirror.toSphere i s : E4) := by
  have hd := ((contDiff_mirroredShellPoint.differentiable (by simp)) (L i s, t)).hasFDerivAt
  have hL : HasDerivAt (L i) (deriv (L i) s) s :=
    ((L.contDiff i).differentiable (by simp) s).hasDerivAt
  have he : (fun r => (L.mirror.toSphere i r : E4)) = fun r =>
      (Knot.stereoInv (Knot.mirrorMap (L i r)) : E4) := funext fun r => by
    rw [Knot.Link.toSphere_apply]
    rfl
  refine ⟨?_, ?_⟩
  · have h1 := hd.comp_hasDerivAt s (hL.prodMk (hasDerivAt_const s t))
    have h2 : HasDerivAt (fun r => (Knot.stereoInv (Knot.mirrorMap (L i r)) : E4))
        (deriv (fun r => (Knot.stereoInv (Knot.mirrorMap (L i r)) : E4)) s) s :=
      (((Knot.contDiff_coe_stereoInv.comp (Knot.mirrorMap.contDiff.comp (L.contDiff i)))
        |>.differentiable (by simp)) s).hasDerivAt
    rw [he]
    exact h1.unique (h2.const_smul ((1 + t) / 2))
  · have h1 := hd.comp_hasDerivAt t ((hasDerivAt_const t (L i s)).prodMk (hasDerivAt_id t))
    have h2 := (((hasDerivAt_id t).const_add (1 : ℝ)).div_const 2).smul_const
      (Knot.stereoInv (Knot.mirrorMap (L i s)) : E4)
    rw [congrFun he s]
    exact h1.unique h2

/-- The points of a vertical mirror. -/
theorem stereoInv_mirrorMap_mem_iff {n : ℕ} {K : SphereLink} {L : Knot.Link (𝓡 3) E3 n}
    (hK : IsVerticalMirror K L) (x : E3) :
    Knot.stereoInv (Knot.mirrorMap x) ∈ K.carrier ↔ x ∈ L.carrier := by
  rw [OrientedFramedLink.carrier, hK.1]
  constructor
  · rintro ⟨_, ⟨i, s, a, -, rfl⟩, e⟩
    refine mem_iUnion.2 ⟨i, s, Knot.mirrorMap.injective (Knot.stereoInv_injective ?_)⟩
    rw [← e]
    rfl
  · intro h
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
    exact ⟨_, ⟨i, s, 1, one_pos, rfl⟩, Knot.Link.toSphere_apply _ _ _⟩

/-- **The orientation along a collar.**  Where the surface contains the segments over a vertical
mirror with the outward vector first, the reversed forms are positive on (velocity, upwards). -/
theorem Surface.wedge_reversedForms_collar (S : Surface (𝓡 4) E4) {n : ℕ} {K : SphereLink}
    {L : Knot.Link (𝓡 3) E3 n} (hK : IsVerticalMirror K L) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hsub : ∀ p ∈ K.carrier, ∀ r ∈ Icc a b, r • (p : E4) ∈ S.carrier) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b)
    (hfr : ∀ v ∈ K.tangents, ∃ A : E4, 0 < ⟪A, (v.proj : E4)⟫ ∧
      ((⟨t₀ • (v.proj : E4), A⟩ : TangentBundle (𝓡 4) E4),
        (⟨t₀ • (v.proj : E4), t₀ • sphereVec v⟩ : TangentBundle (𝓡 4) E4)) ∈ S.frames)
    {i : Fin n} {s t : ℝ} (ht : (1 + t) / 2 ∈ Icc a b)
    {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hq : q ∈ S.frames)
    (hqp : q.1.proj = shellPoint (L i s, t)) :
    0 < Knot.wedge (reversedForms (fderiv ℝ shellPoint (L i s, t)) (fibreVec q.1) (fibreVec q.2))
      (deriv (L i) s, 0) (0, 1) := by
  set v : TangentBundle (𝓡 3) (sphere (0 : E4) 1) :=
    ⟨L.mirror.toSphere i s, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.mirror.toSphere i) s (1 : ℝ)⟩
  have hv : v ∈ K.tangents := hK.1 ▸ ⟨i, s, 1, one_pos, rfl⟩
  obtain ⟨A, hA, hAf⟩ := hfr v hv
  have hcone := S.cone_mem_frames ha hab hsub hv ht₀ hA hAf _ ht
  have hu : sphereVec v = deriv (fun r => (L.mirror.toSphere i r : E4)) s :=
    (GlTwo.mfderiv_coe_apply_mfderiv ((L.mirror.toSphere.contMDiff i).mdifferentiableAt (by simp))
      1).trans (one_smul _ _)
  obtain ⟨h1, h2⟩ := fderiv_shellPoint_cylinder L i s t
  have hp : ((1 + t) / 2) • ((v.proj : sphere (0 : E4) 1) : E4) = shellPoint (L i s, t) := by
    show _ • ((L.mirror.toSphere i s : sphere (0 : E4) 1) : E4) = _
    rw [Knot.Link.toSphere_apply]
    rfl
  obtain ⟨α, β, γ, δ, hdet, e₁, e₂⟩ := S.frames_rel hcone hq (hp.trans hqp.symm)
  refine wedge_reversedForms_pos (S.independent_of_mem_frames hq) (α := (β, 2 * α))
    (β := (δ, 2 * γ)) ?_ ?_ (by dsimp only; nlinarith) <;>
  · first | rw [e₁] | rw [e₂]
    rw [h1, h2, hu]
    show _ • (v.proj : E4) + _ • (((1 + t) / 2) • _) = _
    rw [smul_smul, smul_smul, show ∀ c : ℝ, 2 * c * (1 / 2) = c from fun c => by ring]
    exact add_comm _ _

namespace Diagram

variable {K M : SphereLink} {n m : ℕ} {X : Knot.Link (𝓡 3) E3 n} {Y : Knot.Link (𝓡 3) E3 m}

/-- The surface of a diagram with a centred ball of radius `1/2` lies in the shell, and only the
points on the two spheres are boundary points. -/
theorem norm_mem_of_mem_carrier {E : Diagram (fun _ : Unit => K) M}
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = (1 / 2 : ℝ) • p) {y : E4}
    (hy : y ∈ E.surface.carrier) : ‖y‖ ∈ Icc (1 / 2 : ℝ) 1 ∧
      (y ∈ E.surface.boundary → ‖y‖ = 1 / 2 ∨ ‖y‖ = 1) := by
  have hbs : ∀ q : sphere (0 : E4) 1, (E.ball ()).sphereMap q = (1 / 2 : ℝ) • (q : E4) :=
    fun q => hb q (sphere_subset_closedBall q.2)
  have hn : ∀ q : sphere (0 : E4) 1, ‖(E.ball ()).sphereMap q‖ = 1 / 2 := fun q => by
    rw [hbs, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by norm_num)]
  refine ⟨⟨not_lt.1 fun h => ?_, mem_closedBall_zero_iff.1 (E.carrier_subset' hy)⟩, fun hbd => ?_⟩
  · have hmem : y ∈ (E.ball ()).image := ⟨(2 : ℝ) • y,
      mem_closedBall_zero_iff.2 (by rw [norm_smul, Real.norm_ofNat]; linarith),
      by rw [hb _ (mem_closedBall_zero_iff.2 (by rw [norm_smul, Real.norm_ofNat]; linarith)),
        smul_smul]; norm_num⟩
    obtain ⟨p, -, hp⟩ := (E.inter_image' ()).subset ⟨hy, hmem⟩
    rw [← hp, hn] at h
    exact lt_irrefl _ h
  · rw [E.boundary_eq'] at hbd
    simp only [mem_union, mem_iUnion] at hbd
    rcases hbd with ⟨p, -, rfl⟩ | ⟨_, p, -, rfl⟩
    exacts [Or.inr (norm_eq_of_mem_sphere p), Or.inl (hn p)]

/-- **Collared diagrams are shells of cobordisms.** -/
theorem IsShellOf.exists_of_collars (hK : IsVerticalMirror K X) (hM : IsVerticalMirror M Y)
    (E : Diagram (fun _ : Unit => K) M)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = (1 / 2 : ℝ) • p)
    (hpole : ∀ y ∈ E.surface.carrier, y 3 ≠ ‖y‖) {δ : ℝ} (hδ : 0 < δ)
    (hin : ∀ p : sphere (0 : E4) 1, ∀ r ∈ Icc (1 / 2 : ℝ) (1 / 2 + δ),
      r • (p : E4) ∈ E.surface.carrier ↔ p ∈ K.carrier)
    (hout : ∀ p : sphere (0 : E4) 1, ∀ r ∈ Icc (1 - δ) 1,
      r • (p : E4) ∈ E.surface.carrier ↔ p ∈ M.carrier) :
    ∃ S : Knot.LinkCobordism X Y, E.IsShellOf S := by
  classical
  set S₀ := E.surface
  obtain ⟨d, hd, hd8, hdδ⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 8 ∧ d ≤ δ :=
    ⟨min δ (1 / 8), lt_min hδ (by norm_num), min_le_right _ _, min_le_left _ _⟩
  have hlo : ∀ t : ℝ, 0 ≤ t → t < 2 * d → ∀ x, shellPoint (x, t) ∈ S₀.carrier ↔ x ∈ X.carrier :=
    fun t h0 h1 x => (hin _ _ ⟨by dsimp only; linarith, by dsimp only; linarith⟩).trans
      (stereoInv_mirrorMap_mem_iff hK x)
  have hhi : ∀ t : ℝ, 1 - 2 * d < t → t ≤ 1 → ∀ x,
      shellPoint (x, t) ∈ S₀.carrier ↔ x ∈ Y.carrier :=
    fun t h0 h1 x => (hout _ _ ⟨by dsimp only; linarith, by dsimp only; linarith⟩).trans
      (stereoInv_mirrorMap_mem_iff hM x)
  set C : Set (E3 × ℝ) := {q | (q.2 < 2 * d ∧ q.1 ∈ X.carrier) ∨
    (0 < q.2 ∧ q.2 < 1 ∧ shellPoint q ∈ S₀.carrier) ∨ (1 - 2 * d < q.2 ∧ q.1 ∈ Y.carrier)}
  have hA : ∀ t < 2 * d, ∀ x, (x, t) ∈ C ↔ x ∈ X.carrier := fun t ht x => by
    refine ⟨?_, fun h => Or.inl ⟨ht, h⟩⟩
    rintro (⟨-, h⟩ | ⟨h0, -, h⟩ | ⟨h0, -⟩)
    · exact h
    · exact (hlo t h0.le ht x).1 h
    · dsimp only at h0
      linarith
  have hB : ∀ t > 1 - 2 * d, ∀ x, (x, t) ∈ C ↔ x ∈ Y.carrier := fun t ht x => by
    refine ⟨?_, fun h => Or.inr (Or.inr ⟨ht, h⟩)⟩
    rintro (⟨h0, -⟩ | ⟨-, h1, h⟩ | ⟨-, h⟩)
    · dsimp only at h0
      linarith
    · exact (hhi t ht h1.le x).1 h
    · exact h
  have hmid : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x, (x, t) ∈ C ↔ shellPoint (x, t) ∈ S₀.carrier := by
    intro t h0 h1 x
    rcases lt_or_ge t (2 * d) with h | h
    · rw [hA t h, hlo t h0 h]
    rcases lt_or_ge (1 - 2 * d) t with h' | h'
    · rw [hB t h', hhi t h' h1]
    · refine ⟨?_, fun hx => Or.inr (Or.inl ⟨by dsimp only; linarith, by dsimp only; linarith, hx⟩)⟩
      rintro (⟨h2, -⟩ | ⟨-, -, h2⟩ | ⟨h2, -⟩)
      · dsimp only at h2
        linarith
      · exact h2
      · dsimp only at h2
        linarith
  have hex : ∀ y ∈ S₀.carrier, ∃ q ∈ S₀.frames, q.1.proj = y := fun y hy => by
    obtain ⟨O, T₁, T₂, hO, -, -, hT⟩ := S₀.exists_local_frames hy
    exact ⟨_, hT y ⟨hy, mem_of_mem_nhds hO⟩, rfl⟩
  choose! fr hfr hfrp using hex
  obtain ⟨vX, hvX⟩ := X.exists_velocity_field
  obtain ⟨vY, hvY⟩ := Y.exists_velocity_field
  set c : E3 × ℝ → ((E3 × ℝ) →L[ℝ] ℝ) × ((E3 × ℝ) →L[ℝ] ℝ) := fun q =>
    if q.2 < d then Knot.collarCoframe (vX q.1) else if 1 - d < q.2 then Knot.collarCoframe (vY q.1)
      else reversedForms (fderiv ℝ shellPoint q) (fibreVec (fr (shellPoint q)).1)
        (fibreVec (fr (shellPoint q)).2)
  have hc₁ : ∀ t < d, ∀ i s, c (X i s, t) = Knot.collarCoframe (deriv (X i) s) :=
    fun t ht i s => by simp only [c, if_pos ht, hvX]
  have hc₂ : ∀ t > 1 - d, ∀ i s, c (Y i s, t) = Knot.collarCoframe (deriv (Y i) s) :=
    fun t ht i s => by
      simp only [c, if_neg (show ¬ t < d by linarith), if_pos (show 1 - d < t from ht), hvY]
  have hbs : ∀ p ∈ closedBall (0 : E4) 1, Ball.standard.toFun p = (1 : ℝ) • p :=
    fun p _ => (one_smul ℝ p).symm
  have hposX : ∀ τ < 2 * d, ∀ i s, 0 < Knot.wedge (c (X i s, τ)) (deriv (X i) s, 0) (0, 1) := by
    intro τ hτ i s
    by_cases h : τ < d
    · rw [hc₁ τ h]
      exact Knot.wedge_collarCoframe_pos (X.deriv_ne_zero i s)
    · simp only [c, if_neg h, if_neg (show ¬ 1 - d < τ by linarith)]
      have hmem : shellPoint (X i s, τ) ∈ S₀.carrier :=
        (hlo τ (by linarith) hτ _).2 (mem_iUnion.2 ⟨i, s, rfl⟩)
      refine S₀.wedge_reversedForms_collar hK (a := 1 / 2) (b := 1 / 2 + d) (by norm_num)
        (by linarith) (fun p hp r hr => (hin p r ⟨hr.1, by linarith [hr.2]⟩).2 hp)
        (left_mem_Icc.2 (by linarith)) ((E.crosses' ()).exists_centred (by norm_num) hb).1
        ⟨by linarith, by linarith⟩ (hfr _ hmem) (hfrp _ hmem)
  have hposY : ∀ τ > 1 - 2 * d, ∀ i s,
      0 < Knot.wedge (c (Y i s, τ)) (deriv (Y i) s, 0) (0, 1) := by
    intro τ hτ i s
    by_cases h : 1 - d < τ
    · rw [hc₂ τ h]
      exact Knot.wedge_collarCoframe_pos (Y.deriv_ne_zero i s)
    · simp only [c, if_neg h, if_neg (show ¬ τ < d by linarith)]
      have hmem : shellPoint (Y i s, τ) ∈ S₀.carrier :=
        (hhi τ hτ (by linarith) _).2 (mem_iUnion.2 ⟨i, s, rfl⟩)
      refine S₀.wedge_reversedForms_collar hM (a := 1 - d) (b := 1) (by linarith) (by linarith)
        (fun p hp r hr => (hout p r ⟨by linarith [hr.1], hr.2⟩).2 hp)
        (right_mem_Icc.2 (by linarith)) (E.crosses_standard'.exists_centred one_pos hbs).1
        ⟨by linarith, by linarith⟩ (hfr _ hmem) (hfrp _ hmem)
  have hchart : ∀ q ∈ C, ∃ V φ, Knot.IsPositiveChart C c V φ ∧ q ∈ φ '' V := by
    rintro ⟨x, t⟩ hq
    rcases lt_or_ge t (2 * d) with ht | ht
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((hA t ht x).1 hq)
      refine ⟨_, _, ((Knot.isPositiveChart_cylinderMap X c i (J := Iio (2 * d)) isOpen_Iio s le_rfl
        fun τ hτ u => hposX τ hτ i u).of_inter_eq (isOpen_Iio.preimage continuous_snd) ?_
          (fun q hq => hq.2)
          fun _ _ => rfl), ⟨(s, t), ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ht⟩,
          rfl⟩⟩
      ext ⟨y, u⟩
      exact ⟨fun h => ⟨(hA u h.2 y).2 h.1, h.2⟩, fun h => ⟨(hA u h.2 y).1 h.1, h.2⟩⟩
    rcases lt_or_ge (1 - 2 * d) t with ht' | ht'
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((hB t ht' x).1 hq)
      refine ⟨_, _, ((Knot.isPositiveChart_cylinderMap Y c i (J := Ioi (1 - 2 * d)) isOpen_Ioi s
        le_rfl fun τ hτ u => hposY τ hτ i u).of_inter_eq (isOpen_Ioi.preimage continuous_snd) ?_
          (fun q hq => hq.2)
          fun _ _ => rfl), ⟨(s, t), ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ht'⟩,
          rfl⟩⟩
      ext ⟨y, u⟩
      exact ⟨fun h => ⟨(hB u h.2 y).2 h.1, h.2⟩, fun h => ⟨(hB u h.2 y).1 h.1, h.2⟩⟩
    -- a point between the collars
    set y₀ := shellPoint (x, t)
    have hy₀ : y₀ ∈ S₀.carrier := (hmid t (by linarith) (by linarith) x).1 hq
    obtain ⟨Φ, hΦy, hΦ⟩ := GlTwo.exists_coordinates S₀ hy₀
    obtain ⟨O, T₁, T₂, hO, hT₁, hT₂, hT⟩ := S₀.exists_local_frames hy₀
    have hn₀ : ‖y₀‖ = (1 + t) / 2 := norm_mirroredShellPoint (q := (x, t)) (by dsimp only; linarith)
    have hint : 0 < (Φ y₀).1.1 := by
      refine lt_of_le_of_ne ((hΦ.mem_iff _ hΦy).1 hy₀).2 fun h => ?_
      rcases (norm_mem_of_mem_carrier hb hy₀).2 ((hΦ.mem_boundary_iff _ hΦy).2
        ⟨((hΦ.mem_iff _ hΦy).1 hy₀).1, h.symm⟩) with e | e <;>
      · rw [hn₀] at e
        linarith
    set r₀ := (Φ y₀).1
    set φ₀ : ℝ × ℝ → E4 := fun r => Φ.symm (r, 0)
    have hz₀ : (r₀, (0 : ℝ × ℝ)) = Φ y₀ := Prod.ext rfl ((hΦ.mem_iff _ hΦy).1 hy₀).1.symm
    have hφ₀r : φ₀ r₀ = y₀ := by
      show Φ.symm (r₀, 0) = y₀
      rw [hz₀, Φ.left_inv hΦy]
    set W : Set E4 := {y | y 3 ≠ ‖y‖} ∩ interior O ∩
      (fun y => 2 * ‖y‖ - 1) ⁻¹' Ioo d (1 - d)
    have hW : IsOpen W := (isOpen_apply_three_ne_norm.inter isOpen_interior).inter
      (isOpen_Ioo.preimage ((continuous_const.mul continuous_norm).sub continuous_const))
    set U₁ : Set (ℝ × ℝ) := (fun r => (r, (0 : ℝ × ℝ))) ⁻¹' Φ.target ∩ {r | 0 < r.1}
    have hU₁ : IsOpen U₁ := (Φ.open_target.preimage (continuous_id.prodMk continuous_const)).inter
      (isOpen_lt continuous_const continuous_fst)
    have hφ₀ : ContDiffOn ℝ ∞ φ₀ U₁ := hΦ.contDiffOn_symm.comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun r hr => hr.1
    set U₂ : Set (ℝ × ℝ) := U₁ ∩ φ₀ ⁻¹' W
    have hU₂ : IsOpen U₂ := hφ₀.continuousOn.isOpen_inter_preimage hU₁ hW
    have hr₀ : r₀ ∈ U₂ := by
      refine ⟨⟨?_, hint⟩, ?_⟩
      · show (r₀, (0 : ℝ × ℝ)) ∈ Φ.target
        rw [hz₀]
        exact Φ.map_source hΦy
      · show φ₀ r₀ ∈ W
        rw [hφ₀r]
        refine ⟨⟨hpole _ hy₀, mem_interior_iff_mem_nhds.2 hO⟩, ?_⟩
        show 2 * ‖y₀‖ - 1 ∈ Ioo d (1 - d)
        rw [hn₀]
        constructor <;> linarith
    have hsurf : ∀ r ∈ U₂, φ₀ r ∈ S₀.carrier ∩ O ∧ φ₀ r ∈ Φ.source := fun r hr => by
      have hs : φ₀ r ∈ Φ.source := Φ.map_target hr.1.1
      refine ⟨⟨(hΦ.mem_iff _ hs).2 ?_, interior_subset hr.2.1.2⟩, hs⟩
      rw [Φ.right_inv hr.1.1]
      exact ⟨rfl, hr.1.2.le⟩
    -- frames read in the coordinates
    set f : ℝ × ℝ → ℝ := fun r => GlTwo.pairDet (fderiv ℝ Φ (φ₀ r) (T₁ (φ₀ r))).1
      (fderiv ℝ Φ (φ₀ r) (T₂ (φ₀ r))).1
    have hrecover : ∀ r ∈ U₂, ∀ a : E4, (fderiv ℝ Φ (φ₀ r) a).2 = 0 →
        fderiv ℝ φ₀ r (fderiv ℝ Φ (φ₀ r) a).1 = a := by
      intro r hr a ha
      obtain ⟨-, hs⟩ := hsurf r hr
      have h1 := ((hΦ.contDiffOn.contDiffAt (Φ.open_source.mem_nhds hs)).differentiableAt
        (by simp)).hasFDerivAt
      have h2 := ((hΦ.contDiffOn_symm.contDiffAt (Φ.open_target.mem_nhds hr.1.1)).differentiableAt
        (by simp)).hasFDerivAt
      have hval : Φ (φ₀ r) = (r, 0) := Φ.right_inv hr.1.1
      have h3 : HasFDerivAt (⇑Φ.symm ∘ ⇑Φ) ((fderiv ℝ Φ.symm (r, 0)).comp (fderiv ℝ Φ (φ₀ r)))
          (φ₀ r) := HasFDerivAt.comp (φ₀ r) (by rw [hval]; exact h2) h1
      have h4 := (h3.congr_of_eventuallyEq (eventually_of_mem (Φ.open_source.mem_nhds hs)
        fun y hy => (Φ.left_inv hy).symm)).unique (hasFDerivAt_id _)
      have h5 := congrArg (fun L : E4 →L[ℝ] E4 => L a) h4
      have h6 : HasFDerivAt φ₀ ((fderiv ℝ Φ.symm (r, 0)).comp
          ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod 0)) r :=
        h2.comp r ((hasFDerivAt_id r).prodMk (hasFDerivAt_const (0 : ℝ × ℝ) r))
      rw [h6.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply] at h5 ⊢
      rwa [show ((fderiv ℝ Φ (φ₀ r) a).1, (0 : ℝ × ℝ)) = fderiv ℝ Φ (φ₀ r) a from
        Prod.ext rfl ha.symm]
    have hf0 : ∀ r ∈ U₂, f r ≠ 0 := by
      intro r hr h0
      obtain ⟨hmem, hs⟩ := hsurf r hr
      have hq := hT _ hmem
      obtain ⟨g1, g2⟩ := hΦ.tangent _ hq hs
      have ea := hrecover r hr (T₁ (φ₀ r)) g1
      have eb := hrecover r hr (T₂ (φ₀ r)) g2
      set α := (fderiv ℝ Φ (φ₀ r) (T₁ (φ₀ r))).1
      set β := (fderiv ℝ Φ (φ₀ r) (T₂ (φ₀ r))).1
      have h0' : α.1 * β.2 - α.2 * β.1 = 0 := h0
      have e₁ : β.2 • α - α.2 • β = (α.1 * β.2 - α.2 * β.1) • ((1, 0) : ℝ × ℝ) := by
        ext <;> simp <;> ring
      have e₂ : α.1 • β - β.1 • α = (α.1 * β.2 - α.2 * β.1) • ((0, 1) : ℝ × ℝ) := by
        ext <;> simp <;> ring
      rw [h0', zero_smul] at e₁ e₂
      have i₁ := S₀.independent_of_mem_frames hq β.2 (-α.2) (by
        show β.2 • T₁ (φ₀ r) + -α.2 • T₂ (φ₀ r) = 0
        rw [← ea, ← eb, ← map_smul, ← map_smul, ← map_add, neg_smul, ← sub_eq_add_neg, e₁,
          map_zero])
      have i₂ := S₀.independent_of_mem_frames hq (-β.1) α.1 (by
        show -β.1 • T₁ (φ₀ r) + α.1 • T₂ (φ₀ r) = 0
        rw [← ea, ← eb, ← map_smul, ← map_smul, ← map_add, neg_smul, neg_add_eq_sub, e₂,
          map_zero])
      have hα : α = 0 := Prod.ext i₂.2 (neg_eq_zero.1 i₁.2)
      have i₃ := S₀.independent_of_mem_frames hq 1 0 (by
        show (1 : ℝ) • T₁ (φ₀ r) + (0 : ℝ) • T₂ (φ₀ r) = 0
        rw [← ea, hα, map_zero, smul_zero, zero_smul, add_zero])
      exact one_ne_zero i₃.1
    have hfc : ContinuousOn f U₂ := by
      have hdΦ : ∀ {T : E4 → E4}, ContinuousOn T (S₀.carrier ∩ O) →
          ContinuousOn (fun r => (fderiv ℝ Φ (φ₀ r) (T (φ₀ r))).1) U₂ := fun hTc =>
        continuous_fst.comp_continuousOn (((hΦ.contDiffOn.continuousOn_fderiv_of_isOpen
          Φ.open_source (by simp)).comp (hφ₀.continuousOn.mono inter_subset_left)
            fun r hr => (hsurf r hr).2).clm_apply
          (hTc.comp (hφ₀.continuousOn.mono inter_subset_left) fun r hr => (hsurf r hr).1))
      exact ((hdΦ hT₁).fst.mul (hdΦ hT₂).snd).sub ((hdΦ hT₁).snd.mul (hdΦ hT₂).fst)
    -- the parametrisation
    set φ : ℝ × ℝ → E3 × ℝ := shellSource ∘ φ₀
    have hφ : ContDiffOn ℝ ∞ φ U₂ := contDiffOn_shellSource.comp (hφ₀.mono inter_subset_left)
      fun r hr => hr.2.1.1
    have hsp : ∀ r ∈ U₂, shellPoint (φ r) = φ₀ r := fun r hr =>
      shellPoint_shellSource hr.2.1.1
    have hφinj : InjOn φ U₂ := fun r hr r' hr' e => by
      have e' : φ₀ r = φ₀ r' := by rw [← hsp r hr, ← hsp r' hr', e]
      exact congrArg Prod.fst (Φ.symm.injOn hr.1.1 hr'.1.1 e')
    have himg : ∀ V' ⊆ U₂, IsOpen V' → ∃ U : Set (E3 × ℝ), IsOpen U ∧ φ '' V' = C ∩ U := by
      intro V' hV' hV'o
      have hN : IsOpen (Φ.source ∩ Φ ⁻¹' (V' ×ˢ univ) ∩ W) :=
        (Φ.continuousOn.isOpen_inter_preimage Φ.open_source (hV'o.prod isOpen_univ)).inter hW
      refine ⟨shellPoint ⁻¹' (Φ.source ∩ Φ ⁻¹' (V' ×ˢ univ) ∩ W) ∩ {q | q.2 ∈ Ioo 0 1},
        (hN.preimage contDiff_mirroredShellPoint.continuous).inter
          (isOpen_Ioo.preimage continuous_snd),
        ?_⟩
      ext q
      constructor
      · rintro ⟨r, hr, rfl⟩
        have hr2 := hV' hr
        obtain ⟨hmem, hs⟩ := hsurf r hr2
        have ht2 : (φ r).2 ∈ Ioo d (1 - d) := hr2.2.2
        refine ⟨(hmid (φ r).2 (by linarith [ht2.1]) (by linarith [ht2.2]) _).2
          ((hsp r hr2).symm ▸ hmem.1), ⟨?_, by linarith [ht2.1], by linarith [ht2.2]⟩⟩
        show shellPoint (φ r) ∈ Φ.source ∩ Φ ⁻¹' (V' ×ˢ univ) ∩ W
        rw [hsp r hr2]
        refine ⟨⟨hs, ?_⟩, hr2.2⟩
        show Φ (Φ.symm (r, 0)) ∈ V' ×ˢ univ
        rw [Φ.right_inv hr2.1.1]
        exact ⟨hr, mem_univ _⟩
      · obtain ⟨y, u⟩ := q
        rintro ⟨hqC, ⟨⟨hs, hv, -⟩, hqW⟩, hu⟩
        have hcar : shellPoint (y, u) ∈ S₀.carrier := (hmid u hu.1.le hu.2.le y).1 hqC
        refine ⟨(Φ (shellPoint (y, u))).1, hv, ?_⟩
        show shellSource (Φ.symm ((Φ (shellPoint (y, u))).1, 0)) = (y, u)
        rw [← ((hΦ.mem_iff _ hs).1 hcar).1, Φ.left_inv hs, shellSource_shellPoint]
        dsimp only
        linarith [hu.1]
    have hwedge : ∀ r ∈ U₂, ∀ (u v : ℝ × ℝ), u = (1, 0) ∧ v = (0, 1) ∧ f r < 0 ∨
        u = (0, 1) ∧ v = (1, 0) ∧ 0 < f r →
        0 < Knot.wedge (c (φ r)) (fderiv ℝ φ r u) (fderiv ℝ φ r v) := by
      intro r hr u v huv
      obtain ⟨hmem, hs⟩ := hsurf r hr
      have ht2 : (φ r).2 ∈ Ioo d (1 - d) := hr.2.2
      have hcr : c (φ r) = reversedForms (fderiv ℝ shellPoint (φ r))
          (fibreVec (fr (φ₀ r)).1) (fibreVec (fr (φ₀ r)).2) := by
        simp only [c, if_neg (show ¬ (φ r).2 < d by linarith [ht2.1]),
          if_neg (show ¬ 1 - d < (φ r).2 by linarith [ht2.2]), hsp r hr]
      have hL : ∀ w, fderiv ℝ shellPoint (φ r) (fderiv ℝ φ r w) = fderiv ℝ φ₀ r w := fun w => by
        have h1 := ((contDiff_mirroredShellPoint.differentiable (by simp)) (φ r)).hasFDerivAt.comp r
          ((hφ.contDiffAt (hU₂.mem_nhds hr)).differentiableAt (by simp)).hasFDerivAt
        rw [(h1.congr_of_eventuallyEq (eventually_of_mem (hU₂.mem_nhds hr)
          fun r' hr' => (hsp r' hr').symm)).fderiv]
        rfl
      have hq := hT _ hmem
      obtain ⟨g1, g2⟩ := hΦ.tangent _ hq hs
      obtain ⟨α, β, γ, δ', hdet, e₁, e₂⟩ :=
        S₀.frames_rel hq (hfr _ hmem.1) (hfrp _ hmem.1).symm
      set A := (fderiv ℝ Φ (φ₀ r) (T₁ (φ₀ r))).1
      set B := (fderiv ℝ Φ (φ₀ r) (T₂ (φ₀ r))).1
      have ea : T₁ (φ₀ r) = A.1 • fderiv ℝ φ₀ r (1, 0) + A.2 • fderiv ℝ φ₀ r (0, 1) := by
        rw [← Knot.continuousLinearMap_apply_prodMk]
        exact (hrecover r hr (T₁ (φ₀ r)) g1).symm
      have eb : T₂ (φ₀ r) = B.1 • fderiv ℝ φ₀ r (1, 0) + B.2 • fderiv ℝ φ₀ r (0, 1) := by
        rw [← Knot.continuousLinearMap_apply_prodMk]
        exact (hrecover r hr (T₂ (φ₀ r)) g2).symm
      rw [hcr]
      rcases huv with ⟨rfl, rfl, hneg⟩ | ⟨rfl, rfl, hpos⟩
      · refine wedge_reversedForms_pos (S₀.independent_of_mem_frames (hfr _ hmem.1))
          (α := α • A + β • B) (β := γ • A + δ' • B) ?_ ?_ ?_
        · rw [e₁, hL, hL]
          show α • T₁ (φ₀ r) + β • T₂ (φ₀ r) = _
          rw [ea, eb]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          module
        · rw [e₂, hL, hL]
          show γ • T₁ (φ₀ r) + δ' • T₂ (φ₀ r) = _
          rw [ea, eb]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          module
        · have : (α * δ' - β * γ) * (A.1 * B.2 - A.2 * B.1) < 0 :=
            mul_neg_of_pos_of_neg hdet hneg
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          linarith
      · refine wedge_reversedForms_pos (S₀.independent_of_mem_frames (hfr _ hmem.1))
          (α := (α • A + β • B).swap) (β := (γ • A + δ' • B).swap) ?_ ?_ ?_
        · rw [e₁, hL, hL]
          show α • T₁ (φ₀ r) + β • T₂ (φ₀ r) = _
          rw [ea, eb]
          simp only [Prod.fst_swap, Prod.snd_swap, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
            Prod.smul_snd, smul_eq_mul]
          module
        · rw [e₂, hL, hL]
          show γ • T₁ (φ₀ r) + δ' • T₂ (φ₀ r) = _
          rw [ea, eb]
          simp only [Prod.fst_swap, Prod.snd_swap, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
            Prod.smul_snd, smul_eq_mul]
          module
        · have : 0 < (α * δ' - β * γ) * (A.1 * B.2 - A.2 * B.1) := mul_pos hdet hpos
          simp only [Prod.fst_swap, Prod.snd_swap, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
            Prod.smul_snd, smul_eq_mul]
          linarith
    have hgen : (x, t) = φ r₀ := by
      show (x, t) = shellSource (φ₀ r₀)
      rw [hφ₀r, shellSource_shellPoint]
      dsimp only
      linarith
    rcases (hf0 r₀ hr₀).lt_or_gt with hneg | hpos
    · set V := U₂ ∩ f ⁻¹' Iio 0
      have hV : IsOpen V := hfc.isOpen_inter_preimage hU₂ isOpen_Iio
      refine ⟨V, φ, ⟨hV, hφ.mono inter_subset_left, hφinj.mono inter_subset_left,
        fun V' hV' h => himg V' (hV'.trans inter_subset_left) h,
        fun r hr => hwedge r hr.1 _ _ (Or.inl ⟨rfl, rfl, hr.2⟩)⟩, r₀, ⟨hr₀, hneg⟩, hgen.symm⟩
    · set V := U₂ ∩ f ⁻¹' Ioi 0
      have hV : IsOpen V := hfc.isOpen_inter_preimage hU₂ isOpen_Ioi
      exact ⟨_, _, Knot.isPositiveChart_comp_swap hV (hφ.mono inter_subset_left)
        (hφinj.mono inter_subset_left) (fun V' hV' h => himg V' (hV'.trans inter_subset_left) h)
        (fun r hr => hwedge r hr.1 _ _ (Or.inr ⟨rfl, rfl, hr.2⟩)),
        r₀.swap, ⟨hr₀, hpos⟩, by rw [Function.comp_apply, Prod.swap_swap, hgen]⟩
  have hnorm := fun y hy => (norm_mem_of_mem_carrier hb hy (y := y)).1
  have hslab : C ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} = shellSource '' S₀.carrier := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨h, ht⟩
      exact ⟨_, (hmid t ht.1 ht.2 x).1 h, shellSource_shellPoint (by linarith [ht.1])⟩
    · rintro ⟨y, hy, e⟩
      obtain ⟨h1, h2⟩ := hnorm y hy
      have ht : t = 2 * ‖y‖ - 1 := (congrArg Prod.snd e).symm
      refine ⟨(hmid t (by linarith) (by linarith) x).2 ?_, ⟨by linarith, by linarith⟩⟩
      rw [← e, shellPoint_shellSource (hpole y hy)]
      exact hy
  have hcpt : IsCompact S₀.carrier := by
    obtain ⟨X₀, _, _, _, _, _, -, i, -, hi, -, -, -, -, -, hc', -⟩ := S₀.exists_parametrization'
    rw [hc']
    exact isCompact_range hi.continuous
  refine ⟨⟨C, c, hchart, ?_, ⟨d, hd, fun t ht => ⟨fun x => hA t (by linarith) x, hc₁ t ht⟩⟩,
    ⟨d, hd, fun t ht => ⟨fun x => hB t (by linarith) x, hc₂ t ht⟩⟩⟩, hb, ?_⟩
  · rw [hslab]
    exact hcpt.image_of_continuousOn (contDiffOn_shellSource.continuousOn.mono hpole)
  · show S₀.carrier = shellPoint '' (C ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1})
    rw [hslab, image_image, image_congr fun y hy => shellPoint_shellSource (hpole y hy), image_id']

end Diagram

end Lasagna

end
