/-
Collared diagrams with one ball are shells of cobordisms, up to an isotopy of the ball.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.MovedEnds
import Canon.Lemmas.FoamCategories.Lasagna.ShellOrientation
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Shell.RadialChange
import Canon.Lemmas.Lasagna.Twist.Shells.OfCollars
import Canon.Lemmas.Lasagna.Twist.Shells.Straighten
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedPerturbation
import Canon.Lemmas.FurtherNotions.Models.Twist.ForwardRule
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.DrawnClasses

/-!
# Collared diagrams are shells of cobordisms

A diagram with one centred ball between vertically framed links of space, whose surface is the cone
on the links near both spheres, may still meet the ray over the pole of the sphere.  A shear that
rests near both spheres moves the surface off this ray.  Then the diagram is the shell of a link
cobordism, with its orientation, and it has the same value as before in every lasagna algebra.

## Main results

* `Lasagna.Surface.exists_ray_disjoint`: rays near the pole that miss a surface.
* `Lasagna.Diagram.exists_isOrientedShellOver`: **the cobordism.**
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter
open FurtherProofs.LasagnaAlgebra (carrier_of_isVerticalLink mirror_mirror)

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The last vector of the standard basis, the pole of the sphere. -/
private abbrev e₃ : E4 := EuclideanSpace.single (3 : Fin 4) (1 : ℝ)

/-- Arbitrarily close to the ray over the pole there is a ray that misses the surface. -/
theorem Surface.exists_ray_disjoint (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))) {ε : ℝ}
    (hε : 0 < ε) : ∃ y : EuclideanSpace ℝ (Fin 4), y 3 = 0 ∧ ‖y‖ < ε ∧
      ∀ s > (0 : ℝ), s • (EuclideanSpace.single (3 : Fin 4) (1 : ℝ) + y) ∉ S.carrier := by
  obtain ⟨M, _, _, _, _, _, _, ι, _, hι, _, _, _, _, _, hc, _⟩ := S.exists_parametrization'
  have _ : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have _ : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) M
  let p : E4 → Fin 3 → ℝ := fun x i => x i.castSucc / x 3
  have hp : ContDiffOn ℝ ∞ p {x | x 3 ≠ 0} := contDiffOn_pi.2 fun i => by
    have h : ∀ j : Fin 4, ContDiffOn ℝ ∞ (fun x : E4 => x j) {x | x 3 ≠ 0} := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn
    exact (h _).div (h 3) fun x hx => hx
  have hU : IsOpen {m | ι m 3 ≠ 0} :=
    isOpen_ne_fun ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.comp hι.continuous)
      continuous_const
  have hd : Dense (p ∘ ι '' {m | ι m 3 ≠ 0})ᶜ :=
    Manifold.dense_compl_image_of_contMDiffOn (I := 𝓡∂ 2) hU
      (((hp.of_le (by simp)).contMDiffOn).comp ((hι.of_le (by simp)).contMDiffOn) fun _ h => h)
      (by simp)
  let q : (Fin 3 → ℝ) → E4 := fun y => !₂[y 0, y 1, y 2, 0]
  have hq : Continuous q := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  have hq0 : q 0 = 0 := by
    ext i
    fin_cases i <;> simp [q]
  obtain ⟨y, hn, hy⟩ := hd.inter_open_nonempty (q ⁻¹' ball 0 ε) (isOpen_ball.preimage hq)
    ⟨0, by simpa [hq0] using hε⟩
  refine ⟨q y, rfl, by simpa using hn, fun s hs hx => hy ?_⟩
  obtain ⟨m, hm⟩ := hc.subset hx
  have hm3 : ι m 3 = s := by simp [hm, q]
  refine ⟨m, by simpa [hm3] using hs.ne', funext fun i => ?_⟩
  have hi : ι m i.castSucc = s * y i := by
    rw [hm]
    fin_cases i <;> simp [q]
  show ι m i.castSucc / ι m 3 = y i
  rw [hm3, hi, mul_div_cancel_left₀ _ hs.ne']

/-- A link of the sphere that misses the pole keeps a distance from it. -/
private theorem exists_le_norm_sub {K : SphereLink} (hK : Knot.spherePole ∉ K.carrier) :
    ∃ ε > (0 : ℝ), ∀ p ∈ K.carrier, ε ≤ ‖(p : E4) - e₃‖ := by
  have hc : IsCompact K.carrier := by
    obtain ⟨n, ⟨e⟩⟩ := K.exists_homeomorph_carrier
    exact isCompact_iff_compactSpace.2 e.compactSpace
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hc.isClosed.isOpen_compl _ hK
  refine ⟨ε, hε, fun p hp => not_lt.1 fun hlt => h (a := p) ?_ hp⟩
  rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
  exact hlt

variable {R : Type w} [CommRing R] {N : ℕ} {K T : SphereLink}

/-- **The surface is moved off the ray over the pole**, where it is a cone over links that miss the
pole near both spheres. -/
theorem Diagram.exists_forall_ne_norm (A : Theory.{v} R N) (D : Diagram (fun _ : Unit => K) T)
    (hK : Knot.spherePole ∉ K.carrier) (hT : Knot.spherePole ∉ T.carrier) {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (D.ball ()).toFun p = r • p)
    (hin : ∀ p : S3, ∀ t ∈ Icc r (r + δ), t • (p : E4) ∈ D.surface.carrier ↔ p ∈ K.carrier)
    (hout : ∀ p : S3, ∀ t ∈ Icc (1 - δ) 1, t • (p : E4) ∈ D.surface.carrier ↔ p ∈ T.carrier) :
    ∃ E : Diagram (fun _ : Unit => K) T,
      (∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = r • p) ∧
      (∀ p : S3, ∀ t ∈ Icc r (r + δ / 4), t • (p : E4) ∈ E.surface.carrier ↔ p ∈ K.carrier) ∧
      (∀ p : S3, ∀ t ∈ Icc (1 - δ / 4) 1, t • (p : E4) ∈ E.surface.carrier ↔ p ∈ T.carrier) ∧
      (∀ x ∈ E.surface.carrier, x 3 ≠ ‖x‖) ∧
      ∀ (d : Unit → ℤ × ℤ) (v : ∀ i, A.space K (d i)),
        DirectSum.of (fun p => A.space T p) (E.surface.degree N d) (A.evaluate E d v) =
          DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  have he : ‖e₃‖ = 1 := by simp
  have hse : ∀ {s : ℝ}, 0 ≤ s → ‖s • e₃‖ = s := fun {s} hs => by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg hs]
  have hsp : ∀ {s : ℝ} (p : S3), 0 ≤ s → ‖s • (p : E4)‖ = s := fun {s} p hs => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hs]
  obtain ⟨ε₁, hε₁, hK₁⟩ := exists_le_norm_sub hK
  obtain ⟨ε₂, hε₂, hT₁⟩ := exists_le_norm_sub hT
  -- a cut-off near the middle of the ray over the pole
  set I : Set ℝ := Icc (r + δ / 2) (1 - δ / 2)
  set O : Set E4 := {x | r + δ / 4 < ‖x‖ ∧ ‖x‖ < 1 - δ / 4}
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hI : IsCompact ((fun s : ℝ => s • e₃) '' I) := isCompact_Icc.image (by fun_prop)
  obtain ⟨χ, hχ, hχI, hχ1, C, hC, hCO, hχ0⟩ := Manifold.exists_contDiff_eq_one_near hI hO (by
    rintro _ ⟨s, hs, rfl⟩
    show r + δ / 4 < ‖s • e₃‖ ∧ ‖s • e₃‖ < 1 - δ / 4
    rw [hse (by linarith [hs.1])]
    constructor <;> linarith [hs.1, hs.2])
  obtain ⟨W, hW, hIW, hχW⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  obtain ⟨η, hη, hηW⟩ := hI.exists_thickening_subset_open hW hIW
  -- the shear
  let G : E4 → E4 → E4 := fun y x => -(χ x * x 3) • y
  have hG : ContDiff ℝ ∞ (uncurry G) :=
    ((hχ.comp contDiff_snd).mul ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp
      contDiff_snd)).neg.smul contDiff_fst
  obtain ⟨κ, hκ, hfam⟩ := Manifold.exists_forall_isSupportedFamily_add (O := O) hG
    (fun x => smul_zero _) hC hCO fun y x hx => by simp [G, hχ0 x hx]
  set ε := min (min κ η) (min (δ / 2) (min (ε₁ / 2) (ε₂ / 2)))
  have hε : 0 < ε := by positivity
  obtain ⟨y, hy3, hyε, hy⟩ := D.surface.exists_ray_disjoint hε
  have hyκ : ‖y‖ < κ := hyε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hyη : ‖y‖ < η := hyε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hyδ : ‖y‖ < δ / 2 := hyε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hy₁ : ‖y‖ < ε₁ / 2 := hyε.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hy₂ : ‖y‖ < ε₂ / 2 := hyε.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hΘ := hfam (fun t => Real.smoothTransition t • y)
    (Real.smoothTransition.contDiff.smul contDiff_const) (by simp) fun t => by
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
      exact (mul_le_of_le_one_left (norm_nonneg y) (Real.smoothTransition.le_one t)).trans_lt hyκ
  set Θ : ℝ → E4 → E4 := fun t x => x + G (Real.smoothTransition t • y) x
  have hΘ1 : ∀ x, Θ 1 x = x - (χ x * x 3) • y := fun x => by
    simp [Θ, G, sub_eq_add_neg]
  have hiso := isBallIsotopy_of_supportedFamily (hΘ.mono fun x hx =>
    mem_ball_zero_iff.2 (by linarith [hx.2]))
  obtain ⟨E, him, -⟩ := hiso.exists_image_diagram 1 D
  obtain ⟨-, -, -, hv⟩ := A.exists_homeomorph_of_isImageUnder hiso him
  have hfix : ∀ x, ‖x‖ ≤ r + δ / 4 ∨ 1 - δ / 4 ≤ ‖x‖ → Θ 1 x = x := fun x hx =>
    hΘ.eq_of_notMem 1 fun h => hx.elim h.1.not_ge h.2.not_ge
  have hmem : ∀ x, ‖x‖ ≤ r + δ / 4 ∨ 1 - δ / 4 ≤ ‖x‖ →
      (x ∈ E.surface.carrier ↔ x ∈ D.surface.carrier) := fun x hx => by
    rw [← him.2.1]
    conv_lhs => rw [← hfix x hx]
    exact (hΘ.bijective 1).1.mem_set_image
  refine ⟨E, fun p hp => ?_, fun p t ht => ?_, fun p t ht => ?_, fun z hz h => ?_, hv⟩
  · rw [him.1 () p hp, hb p hp]
    refine hfix _ (Or.inl ?_)
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    linarith [mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hp)]
  · rw [hmem _ (Or.inl ((hsp p (hr.le.trans ht.1)).trans_le ht.2))]
    exact hin p t ⟨ht.1, by linarith [ht.2]⟩
  · rw [hmem _ (Or.inr (ht.1.trans_eq (hsp p (by linarith [ht.1])).symm))]
    exact hout p t ⟨by linarith [ht.1], ht.2⟩
  · -- a point that comes to lie over the pole was near the ray
    obtain ⟨x, hx, rfl⟩ := him.2.1.symm.subset hz
    set s := ‖Θ 1 x‖
    have hx3 : x 3 = s := by rw [← h, hΘ1]; simp [hy3]
    have hxe : x = s • e₃ + (χ x * s) • y := by
      have h1 : inner ℝ (Θ 1 x) e₃ = ‖Θ 1 x‖ * ‖e₃‖ := by
        rw [he, mul_one, EuclideanSpace.inner_single_right]
        simpa using h
      have h2 : Θ 1 x = s • e₃ := by
        rw [inner_eq_norm_mul_iff_real, he, one_smul] at h1
        exact h1
      rwa [hΘ1, hx3, sub_eq_iff_eq_add] at h2
    have hs0 : 0 ≤ s := norm_nonneg _
    have hsx : s ≤ ‖x‖ := hx3 ▸ (le_abs_self _).trans (PiLp.norm_apply_le x 3)
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 (D.carrier_subset' hx)
    have hxr : r ≤ ‖x‖ := D.le_norm_of_mem_carrier hr hb hx
    have hd : ‖x - s • e₃‖ ≤ s * ‖y‖ := by
      have h1 : x - s • e₃ = (χ x * s) • y := sub_eq_iff_eq_add'.2 hxe
      rw [h1, norm_smul, Real.norm_of_nonneg (mul_nonneg (hχI x).1 hs0)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hs0 (hχI x).2) (norm_nonneg _)
    have hd1 : ‖x - s • e₃‖ ≤ ‖y‖ := hd.trans (mul_le_of_le_one_left (norm_nonneg _)
      (hsx.trans hx1))
    have hxs : ‖x‖ ≤ s + ‖y‖ := by
      have h1 := norm_sub_norm_le x (s • e₃)
      rw [hse hs0] at h1
      linarith
    obtain ⟨p, hp⟩ := exists_smul_sphere (norm_ne_zero_iff.1 (hr.trans_le hxr).ne')
    have hclose : ‖(p : E4) - e₃‖ ≤ 2 * ‖y‖ := by
      refine le_of_mul_le_mul_left ?_ (hr.trans_le hxr)
      have h1 : ‖x‖ * ‖(p : E4) - e₃‖ = ‖(x - s • e₃) + (s - ‖x‖) • e₃‖ := by
        rw [← Real.norm_of_nonneg (norm_nonneg x), ← norm_smul, norm_norm, smul_sub, ← hp, sub_smul]
        congr 1
        abel
      have h2 : ‖(s - ‖x‖) • e₃‖ = ‖x‖ - s := by
        rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
      have h3 := norm_sub_norm_le x (s • e₃)
      rw [hse hs0] at h3
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      rw [h2]
      nlinarith [norm_nonneg y]
    by_cases hs : s ∈ I
    · have h1 : χ x = 1 := hχW x (hηW (mem_thickening_iff.2
        ⟨_, mem_image_of_mem _ hs, by rw [dist_eq_norm]; exact hd1.trans_lt hyη⟩))
      rw [h1, one_mul, ← smul_add] at hxe
      exact hy s (by linarith [hs.1]) (hxe ▸ hx)
    · rcases not_and_or.1 hs with hs | hs
      · have h1 := hK₁ p ((hin p ‖x‖ ⟨hxr, by linarith⟩).1 (hp ▸ hx))
        linarith
      · have h1 := hT₁ p ((hout p ‖x‖ ⟨by linarith, hx1⟩).1 (hp ▸ hx))
        linarith

/-- **Collared diagrams are shells of cobordisms**: a diagram with one centred ball of radius `1/2`
between vertically framed links of space, whose surface is the cone on the links near both spheres,
has the value of the shell of a link cobordism, with its orientation. -/
theorem Diagram.exists_isOrientedShellOver (A : Theory.{v} R N) {m m' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} (hK : IsVerticalLink K L)
    (hT : IsVerticalLink T L') (D : Diagram (fun _ : Unit => K) T) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D.ball ()).toFun p = (1 / 2 : ℝ) • p)
    (hin : ∀ p : S3, ∀ t ∈ Icc (1 / 2 : ℝ) (1 / 2 + δ),
      t • (p : E4) ∈ D.surface.carrier ↔ p ∈ K.carrier)
    (hout : ∀ p : S3, ∀ t ∈ Icc (1 - δ) 1, t • (p : E4) ∈ D.surface.carrier ↔ p ∈ T.carrier) :
    ∃ (S : Knot.LinkCobordism L L') (E : Diagram (fun _ : Unit => K) T),
      FoamCat.IsOrientedShellOver E S ∧ ∀ (d : Unit → ℤ × ℤ) (v : ∀ i, A.space K (d i)),
        DirectSum.of (fun p => A.space T p) (E.surface.degree N d) (A.evaluate E d v) =
          DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  have hpole : ∀ {n : ℕ} {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {W : SphereLink},
      IsVerticalLink W M → Knot.spherePole ∉ W.carrier := fun h hp => by
    rw [carrier_of_isVerticalLink h] at hp
    obtain ⟨x, -, hx⟩ := hp
    exact Knot.stereoInv_ne_pole x (by simpa [Knot.spherePole] using congrArg Subtype.val hx)
  obtain ⟨E, hbE, hinE, houtE, hne, hv⟩ :=
    D.exists_forall_ne_norm A (hpole hK) (hpole hT) one_half_pos hδ hδ1 hb hin hout
  have hm : ∀ {n : ℕ} {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {W : SphereLink},
      IsVerticalLink W M → IsVerticalMirror W M.mirror := fun {n M W} h => by
    rw [IsVerticalMirror, mirror_mirror M]
    exact h
  obtain ⟨S, hS⟩ := IsShellOf.exists_of_collars (hm hK) (hm hT) E hbE hne
    (by positivity : 0 < δ / 4) hinE houtE
  have key : ∀ (P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
      (Q : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m') (_ : P = L) (_ : Q = L')
      (S : Knot.LinkCobordism P Q), E.IsShellOver S →
        ∃ S : Knot.LinkCobordism L L', E.IsShellOver S := by
    rintro _ _ rfl rfl S h
    exact ⟨S, h⟩
  obtain ⟨S', hS'⟩ := key _ _ (mirror_mirror L) (mirror_mirror L') _ (isShellOf_iff_isShellOver.1 hS)
  obtain ⟨S₁, -, hS₁⟩ := FoamCat.exists_isOrientedShellOver hK hT hS'
  exact ⟨S₁, E, hS₁, hv⟩

end Lasagna

end
