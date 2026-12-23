/-
Cylinders over the output link of a diagram fix its values, whatever their framing.
-/
import Canon.Lemmas.Lasagna.Twist.Forward
import Canon.Lemmas.FurtherNotions.Models.Twist.Collared.Balls
import Canon.Lemmas.Lasagna.UnitBall.BallCongr
import Canon.Lemmas.Lasagna.UnitBall.Split
import Canon.Lemmas.Manifold.BallIsotopyExtension
import Canon.Models.LasagnaBall.Straighten

/-!
# The forward rule

If no component of the surface of a diagram meets two components of the output link and the
algebra ignores the framings of the input links, then cylinders over the output link fix the values
of the diagram, whatever their framing.  The balls of the diagram are arbitrary: an isotopy makes
it straight, a second one gives its balls collars, and then a twist is pushed along the surface.

## Main results

* `Lasagna.Theory.exists_homeomorph_of_isImageUnder`: a diagram moved by an isotopy of the ball.
* `Lasagna.Theory.IgnoresFraming.evaluate_cylinder`: the forward rule.
* `Lasagna.Theory.IgnoresFraming.of_evaluate_ne_zero`: one value which is not zero suffices if the
  cylinders act by signs.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A homeomorphism which fixes two points of a set keeps the relation of lying in one component
of it. -/
private theorem mem_connectedComponentIn_of_image {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X)
    {S : Set X} {x y : X} (hx : h x = x) (hy : h y = y) (hxS : x ∈ S)
    (hyx : y ∈ connectedComponentIn (h '' S) x) : y ∈ connectedComponentIn S x := by
  rw [← hx, ← h.image_connectedComponentIn hxS] at hyx
  obtain ⟨z, hz, hzy⟩ := hyx
  rwa [h.injective (hzy.trans hy.symm)] at hz

namespace Theory

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) {ι : Type} [Fintype ι]
  [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}

/-- **Diagrams moved by an isotopy of the ball.**  A diagram which is the image of another under
the last stage of an isotopy of the closed ball relative to its boundary has the same values, and
its surface is the image under a homeomorphism of the space which fixes the sphere. -/
theorem exists_homeomorph_of_isImageUnder {f : ℝ → E4 → E4} (hf : IsBallIsotopy f)
    {D D' : Diagram L T} (h : IsImageUnder (f 1) D.ball D.surface D'.ball D'.surface) :
    ∃ e : E4 ≃ₜ E4, (∀ p ∈ sphere (0 : E4) 1, e p = p) ∧
      e '' D.surface.carrier = D'.surface.carrier ∧
      ∀ (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
        DirectSum.of (fun p => A.space T p) (D'.surface.degree N d) (A.evaluate D' d v) =
          DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  obtain ⟨φ, hφ, hφB, hφo⟩ := Manifold.exists_diffeomorph_eqOn_closedBall_of_isotopy
    hf.contDiff.contDiffOn (fun x _ => hf.map_zero x) (fun s _ => hf.bijOn s)
    fun s _ x hx => by
      rw [((hf.contDiff_apply s).differentiable (by simp) x).fderivWithin
        (uniqueDiffWithinAt_convex (convex_closedBall _ _)
          ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩ (subset_closure hx))]
      exact (hf.bijective_fderiv s x hx).1
  have ht : ∀ u : TangentBundle (𝓡 4) E4, u.proj ∈ closedBall (0 : E4) 1 →
      tangentMap (𝓡 4) (𝓡 4) φ u = tangentMap (𝓡 4) (𝓡 4) (f 1) u := fun u hu =>
    tangentMap_eq_of_eqOn_closedBall hφ hu (φ.mdifferentiable (by simp) _)
      ((hf.contDiff_apply 1).contMDiff.mdifferentiable (by simp) _)
  have hfix : ∀ p ∈ sphere (0 : E4) 1, φ p = p := fun p hp =>
    (hφ (sphere_subset_closedBall hp)).trans (hf.fix_sphere 1 p hp)
  have hc : φ '' D.surface.carrier = D'.surface.carrier :=
    (image_congr fun x hx => hφ (D.carrier_subset' hx)).trans h.2.1
  refine ⟨φ.toHomeomorph, hfix, hc, fun d v => ?_⟩
  refine (A.of_evaluate_eq_of_isCarriedTo D D' (f := φ) (e := Equiv.refl _)
    (g := fun _ => Diffeomorph.refl _ _ ∞) ⟨hc, ?_, ?_, fun i => ?_, fun i p => ?_,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun i => (L i).isMappedTo_refl⟩
    hφo hφB hfix fun i => congrArg _ (A.transport_refl' _ _ _ _ _).symm).trans
    (by rw [koszulSign_refl, Units.val_one, one_smul]; rfl)
  · exact (image_congr fun u hu => Prod.ext
      (ht u.1 (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hu).1))
      (ht u.2 (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hu).2))).trans h.2.2.1
  · exact (image_congr fun u hu =>
      ht u (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hu))).trans h.2.2.2
  · show φ '' (D.ball i).image = (D'.ball i).image
    rw [Ball.image, image_image]
    exact image_congr fun p hp => (hφ (ball_subset_closedBall
      (D.image_subset' i (mem_image_of_mem _ hp)))).trans (h.1 i p hp).symm
  · exact (hφ (ball_subset_closedBall (D.image_subset' i
      (mem_image_of_mem _ (sphere_subset_closedBall p.2))))).trans
      (h.1 i p (sphere_subset_closedBall p.2)).symm

end Theory

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}

/-- A diagram which is the product of the output link outside the radius `r` and a diagram
scaled by `r` inside is straight at `r`, its balls strictly inside. -/
private theorem Diagram.isStraight_of_split {D D' : Diagram L T} {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1)
    (hb : ∀ i, ∀ p ∈ closedBall (0 : E4) 1, (D.ball i).toFun p = r • (D'.ball i).toFun p)
    (hc : D.surface.carrier = T.cone r ∪ (fun x => r • x) '' D'.surface.carrier)
    (hn : D.surface.normal = T.coneFraming r ∪
      tangentMap (𝓡 4) (𝓡 4) (fun x : E4 => r • x) '' D'.surface.normal) :
    D.IsStraight r ∧ ∀ i, (D.ball i).image ⊆ Metric.ball 0 r := by
  have hball : ∀ i, (D.ball i).image ⊆ Metric.ball 0 r := by
    rintro i _ ⟨p, hp, rfl⟩
    rw [hb i p hp, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr
      (mem_ball_zero_iff.1 (D'.image_subset' i (mem_image_of_mem _ hp)))
  have hcn : ∀ x ∈ T.cone r, r ≤ ‖x‖ := by
    rintro _ ⟨p, -, t, ht, rfl⟩
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (hr.le.trans ht.1)]
    exact ht.1
  have hedge : ∀ y ∈ D'.surface.carrier, r ≤ ‖r • y‖ →
      ∃ q ∈ T.carrier, y = (q : E4) := fun y hy h => by
    rw [norm_smul, Real.norm_of_nonneg hr.le] at h
    have hy1 : y ∈ sphere (0 : E4) 1 := mem_sphere_zero_iff_norm.2
      (le_antisymm (mem_closedBall_zero_iff.1 (D'.carrier_subset' hy))
        (le_of_mul_le_mul_left (by rwa [mul_one]) hr))
    obtain ⟨q, hq, e⟩ := D'.crosses_standard'.1.subset
      ⟨hy, (⟨⟨y, hy1⟩, rfl⟩ : y ∈ range Ball.standard.sphereMap)⟩
    exact ⟨q, hq, e.symm⟩
  refine ⟨⟨hr, hr1, ?_, ?_, fun i => (hball i).trans ball_subset_closedBall⟩, hball⟩
  · rw [hc]
    refine Subset.antisymm ?_ fun x hx => ⟨Or.inl hx, hcn x hx⟩
    rintro x ⟨hx | ⟨y, hy, rfl⟩, hxr⟩
    · exact hx
    · obtain ⟨q, hq, rfl⟩ := hedge y hy hxr
      exact ⟨q, hq, r, ⟨le_rfl, hr1.le⟩, rfl⟩
  · rw [hn]
    refine Subset.antisymm ?_ ?_
    · rintro u ⟨hu | ⟨z, hz, rfl⟩, hur⟩
      · exact hu
      · rw [tangentMap_smul_apply] at hur ⊢
        obtain ⟨q, hq, hzq⟩ :=
          hedge z.proj (D'.surface.proj_mem_carrier_of_mem_normal hz) hur
        obtain ⟨v, hv, rfl⟩ := T.exists_mem_framing hq
        have hv' : (⟨(v.proj : E4), sphereVec v⟩ : TangentBundle (𝓡 4) E4) ∈ D'.surface.normal :=
          D'.crosses_standard'.2.2 ⟨v, hv, rfl⟩
        obtain ⟨m, -, hm, -⟩ := D'.surface.exists_framingField
        rw [hm] at hz hv'
        obtain ⟨x, -, rfl⟩ := hz
        obtain ⟨x', -, e⟩ := hv'
        obtain ⟨rfl, e2⟩ := Bundle.TotalSpace.ext_iff.1 e
        obtain rfl : x = (v.proj : E4) := hzq
        refine ⟨v, hv, r, ⟨le_rfl, hr1.le⟩, ?_⟩
        show (⟨r • (v.proj : E4), r • m (v.proj : E4)⟩ : TangentBundle (𝓡 4) E4) = _
        have e3 : m (v.proj : E4) = sphereVec v := eq_of_heq e2
        rw [e3]
    · intro u hu
      refine ⟨Or.inl hu, hcn _ ?_⟩
      obtain ⟨v, hv, t, ht, rfl⟩ := hu
      have hq : (v.proj : E4) ∈ D'.surface.carrier ∩ range Ball.standard.sphereMap :=
        ⟨D'.surface.proj_mem_carrier_of_mem_normal (D'.crosses_standard'.2.2 ⟨v, hv, rfl⟩),
          v.proj, rfl⟩
      obtain ⟨q, hq, e⟩ := D'.crosses_standard'.1.subset hq
      exact ⟨q, hq, t, ht, congrArg (t • ·) e.symm⟩

namespace Theory

section

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N} {ι : Type} [Fintype ι]
  [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}

/-- **The forward rule.**  If the algebra ignores the framings of the input links of a diagram,
then the cylinders over the output link fix the values of the diagram, provided that no component
of its surface meets two components of the output link. -/
theorem IgnoresFraming.evaluate_cylinder (E : Diagram L T) (hin : ∀ i, A.IgnoresFraming (L i))
    (hcomp : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier,
      (q : E4) ∈ connectedComponentIn E.surface.carrier (p : E4) →
        q ∈ connectedComponentIn T.carrier p)
    {C : Diagram (fun _ : Unit => T) T} (hC : C.IsCylinder) (d : ι → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) :
    DirectSum.of (fun q => A.space T q) (C.surface.degree N fun _ => E.surface.degree N d)
        (A.evaluate C (fun _ => E.surface.degree N d) fun _ => A.evaluate E d v) =
      DirectSum.of (fun q => A.space T q) (E.surface.degree N d) (A.evaluate E d v) := by
  obtain ⟨r, hr, hr1, hCball, hCcar⟩ := hC
  obtain ⟨f, E₁, a, hf, hE₁, him₁⟩ := E.exists_isStraight_image
  obtain ⟨g, E₂, D', hg, him₂, hb, hc, -, hn⟩ := hE₁.exists_split hr hr1
  obtain ⟨hE₂, hball₂⟩ := Diagram.isStraight_of_split hr hr1 hb hc hn
  obtain ⟨E₃, B, ρ, k, hE₃, hball₃, hcol, hdisj, hk, hkc, hv₃⟩ := hE₂.exists_collars hball₂ A
  obtain ⟨e₁, he₁, hc₁, hv₁⟩ := A.exists_homeomorph_of_isImageUnder hf him₁
  obtain ⟨e₂, he₂, hc₂, hv₂⟩ := A.exists_homeomorph_of_isImageUnder hg him₂
  have hsphere : ∀ q ∈ T.carrier, ((e₁.trans e₂).trans k) (q : E4) = q := fun q _ => by
    simp [he₁ _ q.2, he₂ _ q.2, hk _ q.2]
  have hcar : ((e₁.trans e₂).trans k) '' E.surface.carrier = E₃.surface.carrier := by
    rw [← hkc, ← hc₂, ← hc₁, image_image, image_image]
    rfl
  have hv := (hv₃ d v).trans ((hv₂ d v).trans (hv₁ d v))
  refine (of_evaluate_congr C hv.symm).trans ((IgnoresFraming.evaluate_cylinder_of_straight E₃ hE₃
    (fun i => hball₃ ▸ hball₂ i) hcol hdisj hin (fun q hq q' hq' h => hcomp q hq q' hq' ?_)
    C hCball hCcar d v).trans hv)
  refine mem_connectedComponentIn_of_image ((e₁.trans e₂).trans k) (hsphere q hq) (hsphere q' hq')
    ?_ (hcar.symm ▸ h)
  exact (E.crosses_standard'.1.symm.subset (mem_image_of_mem _ hq)).1

end

variable {R : Type w} [Field R] {N : ℕ} {A : Theory.{v} R N} {ι : Type} [Fintype ι]
  [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}

/-- If a diagram to which the forward rule applies has a value which is not zero and cylinders over
the output link act by signs, then the algebra ignores the framing of the output link. -/
theorem IgnoresFraming.of_evaluate_ne_zero (E : Diagram L T) (hsign : A.ActsBySigns T)
    (hin : ∀ i, A.IgnoresFraming (L i))
    (hcomp : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier,
      (q : E4) ∈ connectedComponentIn E.surface.carrier (p : E4) →
        q ∈ connectedComponentIn T.carrier p)
    (hne : ∃ d v, A.evaluate E d v ≠ 0) : A.IgnoresFraming T := by
  intro C hC p x
  obtain ⟨s, -, hs⟩ := hsign C hC
  obtain ⟨d, v, hv⟩ := hne
  have hY : DirectSum.of (fun q => A.space T q) (E.surface.degree N d) (A.evaluate E d v) ≠ 0 :=
    fun h => hv (DirectSum.of_injective (β := fun q => A.space T q) _ (h.trans (map_zero _).symm))
  have hs1 : s = 1 := smul_left_injective R hY <|
    ((hs _ _).symm.trans (evaluate_cylinder E hin hcomp hC d v)).trans (one_smul R _).symm
  rw [hs, hs1, one_smul]

end Theory

end Lasagna

end
