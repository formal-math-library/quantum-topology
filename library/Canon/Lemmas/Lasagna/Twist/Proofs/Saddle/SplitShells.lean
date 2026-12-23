/-
The trace of the split cut at its middle: two shells of one cobordism.
-/
import Canon.Lemmas.Knot.Cobordism.Reverse
import Canon.Lemmas.Lasagna.Twist.Proofs.Saddle.SplitMove
import Canon.Lemmas.Lasagna.Twist.Proofs.Shells.Cut
import Canon.Lemmas.Lasagna.Twist.Shells.OfCollars

/-!
# The split and its mirror image

Run along `Lasagna.Saddle.splitTime` the split has the middle sphere in its upper rest, where the
trace crosses it along the link with the oval.  Cut there it is the composite of a shell over a
cobordism and a shell over the reverse of this cobordism.

## Main results

* `Lasagna.Diagram.IsShellOf.of_mirror`: the shell over the reverse.
* `Lasagna.Saddle.exists_split_shells`: the two shells of the split.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Filter Function Metric
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A diagram whose surface has at the radius `s` the points that a shell has at `3/2 - s` is
a shell over the reverse. -/
theorem Diagram.IsShellOf.of_mirror {K L : SphereLink} {m m' : ℕ}
    {X : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {Y : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S : Knot.LinkCobordism X Y}
    {D : Diagram (fun _ : Unit => K) L} {D' : Diagram (fun _ : Unit => L) K}
    (hD : D.IsShellOf S) (hb : ∀ p, (D'.ball ()).toFun p = (1 / 2 : ℝ) • p)
    (hn : ∀ x ∈ D'.surface.carrier, ‖x‖ ∈ Icc (1 / 2 : ℝ) 1)
    (h : ∀ p : sphere (0 : E4) 1, ∀ s ∈ Icc (1 / 2 : ℝ) 1,
      s • (p : E4) ∈ D'.surface.carrier ↔ (3 / 2 - s) • (p : E4) ∈ D.surface.carrier) :
    D'.IsShellOf S.reverse := by
  refine ⟨fun p _ => hb p, ?_⟩
  have hflip : ∀ q : EuclideanSpace ℝ (Fin 3) × ℝ, shellPoint (Knot.timeFlip q) =
      ((2 - q.2) / 2) • (Knot.stereoInv (Knot.mirrorMap q.1) : E4) := fun q => by
    rw [shellPoint, Knot.timeFlip_apply]
    congr 1
    ring
  have hsh : ∀ q : EuclideanSpace ℝ (Fin 3) × ℝ, (3 / 2 - (1 + q.2) / 2) = (2 - q.2) / 2 :=
    fun q => by ring
  rw [Knot.LinkCobordism.reverse_surface, image_image]
  ext x
  constructor
  · intro hx
    have hx0 : ‖x‖ ≠ 0 := (lt_of_lt_of_le (by norm_num) (hn x hx).1).ne'
    set p : sphere (0 : E4) 1 := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0])⟩
    have hxp : x = ‖x‖ • (p : E4) := (smul_inv_smul₀ hx0 x).symm
    have hx' : (3 / 2 - ‖x‖) • (p : E4) ∈ D.surface.carrier :=
      (h p _ (hn x hx)).1 (hxp ▸ hx)
    rw [hD.2] at hx'
    obtain ⟨q, hq, e⟩ := hx'
    have h0 : (0 : ℝ) < (1 + q.2) / 2 := by linarith [hq.2.1]
    have e' := congrArg (fun y : E4 => ‖y‖) e
    simp only [shellPoint, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_of_pos h0, abs_of_pos (show (0 : ℝ) < 3 / 2 - ‖x‖ by linarith [(hn x hx).2])] at e'
    rw [shellPoint, e'] at e
    have e'' := smul_right_injective E4 (show (3 / 2 - ‖x‖) ≠ 0 by linarith [(hn x hx).2]) e
    refine ⟨q, hq, ?_⟩
    show shellPoint (Knot.timeFlip q) = x
    rw [hflip, ← hsh, e', e'', sub_sub_cancel, ← hxp]
  · rintro ⟨q, hq, rfl⟩
    show shellPoint (Knot.timeFlip q) ∈ _
    rw [hflip]
    have hs : (2 - q.2) / 2 ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
    refine (h _ _ hs).2 ?_
    rw [hD.2, show 3 / 2 - (2 - q.2) / 2 = (1 + q.2) / 2 by ring]
    exact mem_image_of_mem shellPoint hq

namespace Saddle

open SphereLink (IsLevelMove)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

variable {q : Slice → S3} {V : Set Slice} {G : ℝ × ℂ → ℝ} {K L : SphereLink}

/-- The trace depends on the time only: at radii with one time it has the same points of the
sphere, also in two traces of one family. -/
theorem smul_mem_timed_congr {π π' : ℝ → ℝ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') {p : S3}
    {t t' : ℝ} (ht : t ∈ Icc r 1) (ht' : t' ∈ Icc r' 1) (hπ : π t = π' t') :
    t • (p : E4) ∈ traceCarrier K q V r (fun s => G (π s.2, s.1)) ↔
      t' • (p : E4) ∈ traceCarrier K q V r' (fun s => G (π' s.2, s.1)) := by
  suffices key : ∀ {π π' : ℝ → ℝ} {r r' t t' : ℝ}, 0 < r → t ∈ Icc r 1 → t' ∈ Icc r' 1 →
      π t = π' t' → t • (p : E4) ∈ traceCarrier K q V r (fun s => G (π s.2, s.1)) →
        t' • (p : E4) ∈ traceCarrier K q V r' (fun s => G (π' s.2, s.1)) from
    ⟨key hr ht ht' hπ, key hr' ht' ht hπ.symm⟩
  intro π π' r r' t t' hr ht ht' hπ
  rintro (⟨p', hp', hpV, u, hu, e⟩ | ⟨⟨w, u⟩, ⟨hw, hu, h0⟩, e⟩)
  · obtain ⟨-, rfl⟩ := smul_coe_inj (hr.trans_le ht.1) (hr.trans_le hu.1) e
    exact Or.inl ⟨p, hp', hpV, t', ht', rfl⟩
  · simp only [LevelSheet.lift_apply, coneChart_lift] at e
    obtain ⟨rfl, rfl⟩ := smul_coe_inj (hr.trans_le hu.1) (hr.trans_le ht.1) e
    refine Or.inr ⟨(w, t'), ⟨hw, ht', ?_⟩, by simp [LevelSheet.lift_apply, coneChart_lift]⟩
    show G (π' t', w) = 0
    rw [← hπ]
    exact h0

/-- **The split cut at the middle sphere**: the trace, its two halves, and the cobordism of which
they are the shell and the shell over the reverse. -/
theorem exists_split_shells {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    (h : IsLevelMove q V splitFn K L) {m m' : ℕ}
    {X : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {Y : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} (hX : IsVerticalMirror K X)
    (hY : IsVerticalMirror L Y) (hpole : ∀ p ∈ V, (q p : E4) 3 ≠ 1) :
    ∃ (E : Diagram (fun _ : Unit => K) K) (D₁ : Diagram (fun _ : Unit => K) L)
      (D₂ : Diagram (fun _ : Unit => L) K) (S : Knot.LinkCobordism X Y),
      (∀ p, (E.ball ()).toFun p = (1 / 4 : ℝ) • p) ∧
      E.surface.carrier = traceCarrier K q V (1 / 4) (fun s => splitFn (splitTime s.2, s.1)) ∧
      E.surface.frames = traceFrames K q V (1 / 4) (fun s => splitFn (splitTime s.2, s.1)) ∧
      E.surface.normal = traceNormal K q V (1 / 4) (fun s => splitFn (splitTime s.2, s.1)) ∧
      A.totalMap E = A.totalMap D₂ ∘ₗ A.totalMap D₁ ∧
      (fun x : E4 => (1 / 2 : ℝ) • x) '' D₁.surface.carrier =
        {x | x ∈ E.surface.carrier ∧ ‖x‖ ≤ 1 / 2} ∧
      Prod.map (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => (1 / 2 : ℝ) • x)
          (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => (1 / 2 : ℝ) • x) '' D₁.surface.frames =
        {x | x ∈ E.surface.frames ∧ ‖x.1.proj‖ ≤ 1 / 2} ∧
      D₁.IsShellOf S ∧ D₂.IsShellOf S.reverse := by
  have hoff : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ q '' V →
      (v ∈ L.tangents ↔ v ∈ K.tangents) ∧ (v ∈ L.framing ↔ v ∈ K.framing) :=
    fun v hv => ⟨(h.mem_iff v hv).1.symm, (h.mem_iff v hv).2.symm⟩
  obtain ⟨E, hEb, hEc, hEf, hEn⟩ := exists_timedDiagram h (r := 1 / 4) (by norm_num) (by norm_num)
    isTimeProfile_splitTime h.source fun _ _ => ⟨Iff.rfl, Iff.rfl⟩
  have hmid : (1 / 2 : ℝ) ∈ Icc (1 / 4 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hL : ContDiff ℝ ∞ fun w => splitFn (1, w) :=
    contDiff_splitFn.comp (contDiff_const.prodMk contDiff_id)
  have hev : ∀ w : ℂ, (fun s : Slice => splitFn (splitTime s.2, s.1)) =ᶠ[𝓝 ((w, (1 / 2 : ℝ)) :
      Slice)] fun s => splitFn (1, s.1) := fun w => by
    filter_upwards [(continuous_snd (X := ℂ)).continuousAt.preimage_mem_nhds (x := (w, (1 / 2 : ℝ)))
      (Ioo_mem_nhds (show (15 / 32 : ℝ) < 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) < 9 / 16 by norm_num))]
      with x hx
    rw [splitTime_eq_one hx.1.le hx.2.le]
  have hup : ∀ {p : S3} {t : ℝ}, t ∈ Icc (1 / 4 : ℝ) 1 → splitTime t = 1 →
      (t • (p : E4) ∈ E.surface.carrier ↔ p ∈ L.carrier) := fun ht hc =>
    hEc ▸ smul_mem_timed (by norm_num) h.target hoff ht hc
  have hlo : ∀ {p : S3} {t : ℝ}, t ∈ Icc (1 / 4 : ℝ) 1 → splitTime t = 0 →
      (t • (p : E4) ∈ E.surface.carrier ↔ p ∈ K.carrier) := fun ht hc =>
    hEc ▸ smul_mem_timed (by norm_num) h.source (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩) ht hc
  have hhalf : splitTime (1 / 2) = 1 := splitTime_eq_one (by norm_num) (by norm_num)
  obtain ⟨D₁, D₂, hcomp, hb₁, hb₂, hc₁, hf₁, -, hc₂, -⟩ := E.exists_cut A (M := L)
    (show (0 : ℝ) < 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    (fun p _ => hEb p) (Surface.crosses_centred (by norm_num) (fun p => hup hmid hhalf)
      (fun v hv => hEf ▸ radial_mem_traceFrames h.isOpen h.contMDiffOn h.injOn (by norm_num)
        h.target hL hoff hv hmid hev)
      fun v hv => hEn ▸ smul_mem_traceNormal h.isOpen h.contMDiffOn (by norm_num) h.target hoff hv
        hmid hev)
  have hnorm : ∀ {p : S3} {t : ℝ}, 0 ≤ t → ‖t • (p : E4)‖ = t := fun ht => by
    simp [norm_smul, abs_of_nonneg ht]
  -- the points of the two halves
  have hD₁ : ∀ {p : S3} {s : ℝ}, s ∈ Icc (1 / 2 : ℝ) 1 →
      (s • (p : E4) ∈ D₁.surface.carrier ↔ (s / 2) • (p : E4) ∈ E.surface.carrier) := by
    intro p s hs
    rw [← (smul_right_injective E4 (show (1 / 2 : ℝ) ≠ 0 by norm_num)).mem_set_image, hc₁,
      smul_smul, show (1 / 2 : ℝ) * s = s / 2 by ring]
    exact and_iff_left (by rw [hnorm (by linarith [hs.1])]; linarith [hs.2])
  have hD₂ : ∀ {p : S3} {s : ℝ}, s ∈ Icc (1 / 2 : ℝ) 1 →
      (s • (p : E4) ∈ D₂.surface.carrier ↔ s • (p : E4) ∈ E.surface.carrier) := by
    intro p s hs
    rw [hc₂]
    exact and_iff_left (by rw [hnorm (by linarith [hs.1])]; exact hs.1)
  have hb₁' : ∀ p ∈ closedBall (0 : E4) 1, (D₁.ball ()).toFun p = (1 / 2 : ℝ) • p := fun p hp => by
    rw [hb₁ p hp]
    norm_num
  have hpoleK : ∀ p ∈ K.carrier, (p : E4) 3 ≠ 1 := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hX.1] at hv
    obtain ⟨i, t, a, -, rfl⟩ := hv
    rw [Knot.Link.toSphere_apply]
    exact Knot.stereoInv_apply_three_ne_one _
  obtain ⟨S, hS⟩ := Diagram.IsShellOf.exists_of_collars hX hY D₁ hb₁' (fun y hy => by
      have hy' : (1 / 2 : ℝ) • y ∈ E.surface.carrier := (hc₁.subset (mem_image_of_mem _ hy)).1
      rw [hEc] at hy'
      have key : ∀ {t : ℝ} {p : S3}, 0 < t → (p : E4) 3 ≠ 1 → (1 / 2 : ℝ) • y = t • (p : E4) →
          y 3 ≠ ‖y‖ := fun {t p} ht hp e => by
        obtain rfl : y = (2 * t) • (p : E4) := by
          rw [mul_smul, ← e, smul_smul]
          norm_num
        rw [hnorm (by positivity), PiLp.smul_apply, smul_eq_mul]
        exact fun he => hp (mul_left_cancel₀ (by positivity : (2 * t : ℝ) ≠ 0)
          (he.trans (mul_one _).symm))
      rcases hy' with ⟨p, hp, -, t, ht, e⟩ | ⟨⟨w, t⟩, ⟨hw, ht, -⟩, e⟩
      · exact key (by linarith [ht.1]) (hpoleK p hp) e
      · simp only [LevelSheet.lift_apply, coneChart_lift] at e
        exact key (p := q (w, 0)) (by linarith [ht.1]) (hpole _ hw) e.symm)
    (show (0 : ℝ) < 1 / 32 by norm_num)
    (fun p s hs => (hD₁ ⟨hs.1, by linarith [hs.2]⟩).trans
      (hlo ⟨by linarith [hs.1], by linarith [hs.2]⟩
        (splitTime_eq_zero (.inl (by linarith [hs.2])))))
    (fun p s hs => (hD₁ ⟨by linarith [hs.1], hs.2⟩).trans
      (hup ⟨by linarith [hs.1], by linarith [hs.2]⟩
        (splitTime_eq_one (by linarith [hs.1]) (by linarith [hs.2]))))
  refine ⟨E, D₁, D₂, S, hEb, hEc, hEf, hEn, hcomp, hc₁, hf₁, hS,
    hS.of_mirror hb₂ (fun x hx => ?_) fun p s hs => ?_⟩
  · rw [hc₂] at hx
    exact ⟨hx.2, mem_closedBall_zero_iff.1 (E.carrier_subset' hx.1)⟩
  · have hs' : 3 / 2 - s ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [hD₂ hs, hD₁ hs', hEc]
    refine smul_mem_timed_congr (by norm_num) (by norm_num) ⟨by linarith [hs.1], hs.2⟩
      ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ ?_
    rw [splitTime_mirror hs', sub_sub_cancel]

end Saddle

end Lasagna

end
