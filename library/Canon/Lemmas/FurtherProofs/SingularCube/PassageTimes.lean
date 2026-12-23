/-
The official times on the parts between two vertices of a cube.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.HasMetrics
import Canon.Lemmas.FurtherProofs.SingularCube.KeptParts
import Canon.Lemmas.FurtherProofs.SingularCube.LastPassages

/-!
# The official times between two vertices of a cube

Let the orbifold of all changes of a cube of links have the metrics of the data of a cube of
resolutions.  Between the walls of two vertices there are the changes in the balls at which both
differ.  For each choice of their times this part has a metric.  The official time on it is that of
the clock of this metric where nothing changes, and each change happens at its time.

## Main definition

* `FurtherProofs.SingularCube.officialTime`: **the official time**.

## Main results

* `FurtherProofs.Orbifold.IsClockCube.contMDiff_officialTime`: the official time is smooth.
* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.officialTime_inl`,
  `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.officialTime_inr`: the ends.
* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.eventually_officialTime_eq`,
  `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.officialTime_lt_and_lt`: the times
  of a change, before it and after it.
* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.bijective_officialTime`: the
  official time and the point of the 3-sphere are coordinates.
* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.isClock_officialTime`: the metrics
  are those of clocks.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Metric SingularInstanton Filter

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace
open InstantonKnot (Slab)

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **The official time** on the part between two links, for given times of the changes. It is that
of the clock, up to a constant, and during a change it is moved by the diffeomorphism `Ψ`. -/
def officialTime {N m : ℕ} (Ψ : ℝ × S3 → ℝ × S3) (β : ℝ × S3 → ℝ) (g : ℝ × ℝ → ℝ)
    (f : ℝ × ℝ × ℝ → ℝ) (q : (Fin N → Fin (m + 1)) → ℝ × S3 → ℝ) (r : ℝ) (v u : Fin N → Fin (m + 1))
    (l : Times (changes v u)) (x : ℝ × S3) : ℝ :=
  passageTime β g f q r v u l x - softMax (changes v u) (-l.1) + ((Ψ x).1 - x.1)

section Smooth

variable {n m : ℕ} {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T} {r : ℝ} {t : M → ℝ}
  {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {q : (Fin n → Fin (m + 1)) → M → ℝ}
  {S : (Fin n → Fin (m + 1)) → FloerSlice} {B : Set (Fin n → Fin (m + 1))}
  {K : ∀ v : B, Wall F (S v).datum r} {v u : B} {L : Slab r} [T2Space M] [MeasurableSpace M]
  [BorelSpace M] (h : IsClockCube t g q K) (p : Passage (K v) (K u)) (hr : 0 ≤ r)
  (hf : L.IsNeckClock g f)

include h hr hf in
/-- The official time depends smoothly on the times of the changes and on the point (with
`isSmoothFunction_sub` for the function `δ`). -/
theorem _root_.FurtherProofs.Orbifold.IsClockCube.contMDiff_officialTime {δ : M → ℝ}
    (hδ : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) δ) :
    ContMDiff (𝓘(ℝ, Times (changes v.1 u.1)).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ) ∞
      fun z : Times (changes v.1 u.1) × Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) p.part =>
        passageTime t g f q r v u z.1 (proj z.2 : p.part) - softMax (changes v.1 u.1) (-z.1.1) +
          δ (proj z.2 : p.part) := by
  have h1 : ContDiff ℝ ∞ fun l : Times (changes v.1 u.1) => softMax (changes v.1 u.1) (-l.1) :=
    (contDiff_softMax _).comp (Times (changes v.1 u.1)).subtypeL.contDiff.neg
  exact ((h.contMDiff_passageTime p hr hf).sub (h1.contMDiff.comp contMDiff_fst)).add
    ((show ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (δ ∘ proj) from hδ).comp
      ((contMDiff_subtype_val (U := coverOver (𝓘(ℝ, ℝ).prod (𝓡 3)) p.part)).comp contMDiff_snd))

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- Clocks remain clocks if both times are changed in the same way where one of them differs from
the other by a constant. -/
private theorem isClock_sub_add {t θ δ : M → ℝ} {G : T.Stretch} (h : T.IsClock t θ G univ)
    (ht : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) t) (hθ : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) θ)
    (hδ : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) δ) (a b : ℝ)
    (H : ∀ x, (∀ᶠ y in 𝓝 x, δ y = 0) ∨ ∃ c, ∀ᶠ y in 𝓝 x, θ y = t y + c) :
    T.IsClock (fun x => t x - a + δ x) (fun x => θ x - b + δ x) G univ := by
  have h0 {φ : M → ℝ} (hφ : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) φ) (c : ℝ) (i : Fin 4) (x : M) :
      T.frameDeriv i (fun x => φ x + c) x = T.frameDeriv i φ x := by
    rw [T.frameDeriv_fun_add i (hφ.isDiffFunctionAt x)
      ((isSmoothFunction_const c).isDiffFunctionAt x), MetricFrame.frameDeriv_fun_const, add_zero]
  have h1 {φ : M → ℝ} (hφ : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) φ) (c : ℝ) (i : Fin 4) (x : M) :
      T.frameDeriv i (fun x => φ x - c + δ x) x = T.frameDeriv i φ x + T.frameDeriv i δ x := by
    have h2 : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) fun x => φ x + -c :=
      (show ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (φ ∘ proj) from hφ).add contMDiff_const
    rw [← h0 hφ (-c)]
    exact T.frameDeriv_fun_add i (h2.isDiffFunctionAt x) (hδ.isDiffFunctionAt x)
  have h2 (x : M) : (∀ i, T.frameDeriv i δ x = 0) ∨
      ∀ i, T.frameDeriv i θ x = T.frameDeriv i t x := by
    refine (H x).imp (fun h i => ?_) fun ⟨c, h⟩ i => (T.frameDeriv_congr i h).trans (h0 ht c i x)
    exact (T.frameDeriv_congr i h).trans (MetricFrame.frameDeriv_fun_const ..)
  refine ⟨fun {x} _ => ?_, fun {x} _ => ?_⟩
  · rcases h2 x with h2 | h2
    · simp only [h1 ht, h1 hθ, h2, add_zero]
      exact h.toFun_eq (mem_univ x)
    · rw [h.toFun_eq_one (mem_univ x) h2]
      simp [h1 ht, h1 hθ, h2, ← Pi.zero_def]
  · rcases h2 x with h2 | h2
    · simp only [h1 ht, h1 hθ, h2, add_zero]
      exact h.eq_or_pos (mem_univ x)
    · exact .inl fun i => by rw [h1 ht, h1 hθ, h2]

end Smooth

private theorem embed_lt {N : ℕ} {u v : Fin N → Fin 2} (h : u < v) :
    embed (raise _ u) < embed (raise _ v) :=
  Pi.lt_def.2 (Pi.lt_def.1 h)

namespace SaddleCube.Realization.HasMetrics

variable {P : Diagram.PD} {o : P.Orientation} {Z : SaddleCube P.numCrossings} {R : Z.Realization 5}
  {X : ResolutionCubeData P o}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : R.HasMetrics X Ψ χ)

include h in
/-- Where nothing changes the official time is that of the clock, up to a constant. -/
theorem officialTime_eq {β : ℝ × S3 → ℝ} {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    {q : (Fin P.numCrossings → Fin 6) → ℝ × S3 → ℝ} {r : ℝ} {v u : Fin P.numCrossings → Fin 6}
    {w : P.Crossing → Fin 2} {x : ℝ × S3} (hx : x ∈ stillRegion Z.ball (embed (raise _ w)))
    (l : Times (changes v u)) : officialTime Ψ β g f q r v u l x =
      passageTime β g f q r v u l x - softMax (changes v u) (-l.1) := by
  rw [officialTime, h.apply_of_mem_stillRegion w hx, sub_self, add_zero]

include h in
/-- The points near a link do not change. -/
private theorem officialTime_of_endPlace (R' : Z.Realization 5) {β : ℝ × S3 → ℝ} {g : ℝ × ℝ → ℝ}
    {f : ℝ × ℝ × ℝ → ℝ} {q : (Fin P.numCrossings → Fin 6) → ℝ × S3 → ℝ} {r : ℝ} (hr : 0 < r)
    {v u : Fin P.numCrossings → Fin 6} {w : P.Crossing → Fin 2} {ε t : ℝ} (hε : |ε| = 1)
    (ht : 0 < t) {x : ℝ × S3} {y : S3} (hx : x =
      (R'.graph (embed (raise _ w)) y + 1 / (4 * (r + 4)) * (ε * endPlace r t), y))
    (l : Times (changes v u)) : officialTime Ψ β g f q r v u l x =
      passageTime β g f q r v u l x - softMax (changes v u) (-l.1) ∧ (Ψ x).2 = χ w y := by
  have h1 := endPlace_mem hr.le (show -1 < t by linarith)
  have h2 : x ∈ stillRegion Z.ball (embed (raise _ w)) := hx ▸ R'.mem_stillRegion _ _ (by
    rw [add_sub_cancel_left, abs_mul, abs_mul, hε, one_mul, abs_of_pos (by positivity), one_div,
      inv_mul_le_iff₀ (by positivity), abs_le]
    constructor <;> nlinarith [h1.1, h1.2])
  exact ⟨h.officialTime_eq h2 l, by rw [h.apply_of_mem_stillRegion w h2, hx]⟩

variable {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  {s : Fin P.numCrossings → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {hs : Z.AreSteps s} {β : ℝ × S3 → ℝ}
  {G : R.frame.Stretch} (hβ : Z.IsBaseClock β)
  (hG : ∀ p : ℝ × S3, (R.withSteps hs).graph 1 p.2 ≤ p.1 + 3 →
    G.toFun p = 1 + ((deriv (fun t => β (t, p.2)) p.1)⁻¹ - 1) • Matrix.single 0 0 1)
  [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  {r : ℝ} {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {L : Slab r} {K : ∀ v : lastLinks P.numCrossings 5,
    Wall ((R.bundle.stretch G).remodel c₀) (R.slice (pictures v.1)).datum r}
  {v u : P.Crossing → Fin 2} (hr : 0 < r) (hf : L.IsNeckClock g f)
  (hK : IsClockCube (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
    (S := fun v => R.slice (pictures v)) β g ((R.withSteps hs).place r) K)
  (huv : u < v) {hv : embed (raise _ v) ∈ lastLinks P.numCrossings 5}
  {hu : embed (raise _ u) ∈ lastLinks P.numCrossings 5} {p : Passage (K ⟨_, hv⟩) (K ⟨_, hu⟩)}

omit [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))] in
variable (R Ψ c₀) in
/-- The difference of the times of a point and of its image is a smooth function. -/
theorem isSmoothFunction_sub : IsSmoothFunction
    (X := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
    (𝓘(ℝ, ℝ).prod (𝓡 3)) fun x : ℝ × S3 => (Ψ x).1 - x.1 :=
  (((contMDiff_fst.comp Ψ.contMDiff).sub contMDiff_fst).comp ConeManifold.contMDiff_proj).comp
    (Remodel.diffeomorph c₀ _).contMDiff

variable (l : Times (changes (embed (raise _ v)) (embed (raise _ u))))
  (hKm : ∀ v (p : ℝ × (R.slice (pictures v.1)).Space), (K v).map p =
    ((R.withSteps hs).graph v.1 (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))

section Ends

include h hr hf hK huv hKm

omit h hr hf hK huv in
private theorem map_inl_eq {z : ℝ × (R.slice (pictures (embed (raise _ v)))).Space} (hz : z.1 < 0) :
    (((p.ends.endAt (.inl ())).map z).1 : ℝ × S3) =
      ((R.withSteps hs).graph (embed (raise _ v)) (R.homeo _ z.2) +
        1 / (4 * (r + 4)) * (-1 * endPlace r (-1 * z.1)), R.homeo _ z.2) :=
  (p.isPiece.coe_map (.inl ()) z (show 0 < -1 * z.1 by linarith)).trans (hKm ⟨_, hv⟩ _)

omit h hr hf hK huv in
private theorem map_inr_eq {z : ℝ × (R.slice (pictures (embed (raise _ u)))).Space} (hz : 0 < z.1) :
    (((p.ends.endAt (.inr ())).map z).1 : ℝ × S3) =
      ((R.withSteps hs).graph (embed (raise _ u)) (R.homeo _ z.2) +
        1 / (4 * (r + 4)) * (1 * endPlace r (1 * z.1)), R.homeo _ z.2) :=
  (p.isPiece.coe_map (.inr ()) z (show 0 < 1 * z.1 by linarith)).trans (hKm ⟨_, hu⟩ _)

/-- **The first end**: the official time and the point of the 3-sphere. -/
theorem officialTime_inl {z : ℝ × (R.slice (pictures (embed (raise _ v)))).Space} (hz : z.1 < 0) :
    officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l ((p.ends.endAt (.inl ())).map z).1 =
        z.1 - (9 / 8 + softMax (changes (embed (raise _ v)) (embed (raise _ u))) (-l.1)) ∧
      (Ψ ((p.ends.endAt (.inl ())).map z).1).2 = χ v (R.homeo _ z.2) := by
  have h1 := map_inl_eq hKm (p := p) hz
  have h2 := h.officialTime_of_endPlace (R.withSteps hs) (ε := -1) hr (by simp)
    (show 0 < -1 * z.1 by linarith) h1 l (β := β) (g := g) (f := f) (q := (R.withSteps hs).place r)
  have h3 := hK.passageTime_inl (v := ⟨_, hv⟩) (u := ⟨_, hu⟩) p hr.le hf (embed_lt huv) (l := l) hz
  exact ⟨h2.1.trans ((congrArg (· - _) h3).trans (by ring)), h2.2⟩

/-- **The last end.** -/
theorem officialTime_inr {z : ℝ × (R.slice (pictures (embed (raise _ u)))).Space} (hz : 0 < z.1) :
    officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l ((p.ends.endAt (.inr ())).map z).1 =
        z.1 + (17 / 8 + softMax (changes (embed (raise _ v)) (embed (raise _ u))) l.1) ∧
      (Ψ ((p.ends.endAt (.inr ())).map z).1).2 = χ u (R.homeo _ z.2) := by
  have h1 := map_inr_eq hKm (p := p) hz
  have h2 := h.officialTime_of_endPlace (R.withSteps hs) (ε := 1) hr (by simp)
    (show 0 < 1 * z.1 by linarith) h1 l (β := β) (g := g) (f := f) (q := (R.withSteps hs).place r)
  have h3 := hK.passageTime_inr (v := ⟨_, hv⟩) (u := ⟨_, hu⟩) p hr.le hf (embed_lt huv) (l := l) hz
  rw [sum_cutLength_Ioo hv (embed_lt huv)] at h3
  exact ⟨h2.1.trans ((congrArg (· - _) h3).trans (by ring)), h2.2⟩

end Ends

section Change

omit hKm
variable {l} {Q : p.frame.Stretch}
  (hQ : p.HasClock (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5))) β
    (cubeClock β f ((R.withSteps hs).place r) _ _ l) Q)

include hK in
private theorem mem_part_iff {x : ℝ × S3} : x ∈ p.part ↔
    x ∈ (R.withSteps hs).between r (embed (raise _ v)) (embed (raise _ u)) :=
  hK.mem_part_iff (v := ⟨_, hv⟩) (u := ⟨_, hu⟩) p

include hβ hr hf hK huv

/-- The time near a change. -/
private theorem eventually_passageTime_eq {x : ℝ × S3} (hxp : x ∈ p.part) {i : P.Crossing}
    (hi : x.2 ∈ Z.ball i '' closedBall 0 1)
    (hx : x.1 ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1)) :
    ∀ᶠ y : ℝ × S3 in 𝓝 x, ∀ l : Times (changes (embed (raise _ v)) (embed (raise _ u))),
      passageTime β g f ((R.withSteps hs).place r) r (embed (raise _ v)) (embed (raise _ u)) l y =
        y.1 - eventTime i (0 : Fin 5) + l.1 (i, 0) +
          softMax (changes (embed (raise _ v)) (embed (raise _ u))) (-l.1) := by
  have h1 := le_and_le_of_mem_between hr.le hi ((mem_part_iff hK).1 hxp) hx
  refine SingularCube.eventually_passageTime_eq (v := ⟨_, hv⟩) (u := ⟨_, hu⟩) hβ hr hf hK
    (embed_lt huv) hxp hi hx (le_antisymm (hv i) (Fin.le_def.1 h1.1))
      (Nat.le_zero.1 (Fin.le_def.1 h1.2))

/-- **Near a change** the official time is that of the moved point. -/
theorem eventually_officialTime_eq {x : p.part} {i : P.Crossing}
    (hi : (x.1 : ℝ × S3).2 ∈ Z.ball i '' closedBall 0 1)
    (hx : (x.1 : ℝ × S3).1 ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1)) :
    ∀ᶠ y : ℝ × S3 in 𝓝 x.1, ∀ l : Times (changes (embed (raise _ v)) (embed (raise _ u))),
      officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l y =
        (Ψ y).1 - eventTime i (0 : Fin 5) + l.1 (i, 0) := by
  have h1 := eventually_passageTime_eq hβ hr hf hK huv x.2 hi hx
  filter_upwards [h1] with y hy l
  unfold officialTime
  rw [hy l]
  ring

section Order

include hG hQ

/-- **The time over a ball** before and after its change. -/
private theorem passageTime_lt_and_lt {x : p.part} {i : P.Crossing}
    (hi : (x.1 : ℝ × S3).2 ∈ Z.ball i '' closedBall 0 1) (hvu : v i ≠ u i) :
    ((x.1 : ℝ × S3).1 < eventTime i (0 : Fin 5) →
      passageTime β g f ((R.withSteps hs).place r) r (embed (raise _ v)) (embed (raise _ u)) l x.1 <
        l.1 (i, 0) + softMax (changes (embed (raise _ v)) (embed (raise _ u))) (-l.1)) ∧
    (eventTime i (0 : Fin 5) + 1 < (x.1 : ℝ × S3).1 →
      l.1 (i, 0) + softMax (changes (embed (raise _ v)) (embed (raise _ u))) (-l.1) + 1 <
        passageTime β g f ((R.withSteps hs).place r) r (embed (raise _ v)) (embed (raise _ u)) l
          x.1) := by
  have h1 : u i < v i := lt_of_le_of_ne (huv.le i) (Ne.symm hvu)
  have h3 {t : ℝ} (ht : t ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1)) :
      (t, (x.1 : ℝ × S3).2) ∈ p.part := (mem_part_iff hK).2 ((R.withSteps hs).mem_between hr.le
    (p := (t, (x.1 : ℝ × S3).2)) hi (Fin.le_def.2 (Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt h1)))
      (Fin.le_def.2 (by show (u i : ℕ) ≤ 0; omega)) ht)
  have h4 {t : ℝ} (ht : t ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1)) :
      passageTime β g f ((R.withSteps hs).place r) r (embed (raise _ v)) (embed (raise _ u)) l
        (t, (x.1 : ℝ × S3).2) = t - eventTime i (0 : Fin 5) + l.1 (i, 0) +
          softMax (changes (embed (raise _ v)) (embed (raise _ u))) (-l.1) :=
    (eventually_passageTime_eq hβ hr hf hK huv (h3 ht) hi ht).self_of_nhds l
  have h5 := strictMonoOn_passageTime (v := ⟨_, hv⟩) (u := ⟨_, hu⟩) hβ hG hr hf hK (embed_lt huv) hQ
    (l := l) (x.1 : ℝ × S3).2
  exact ⟨fun hx => (h5 x.2 (h3 ⟨le_rfl, by linarith⟩) hx).trans_eq
      ((h4 ⟨le_rfl, by linarith⟩).trans (by ring)),
    fun hx => ((h4 ⟨by linarith, le_rfl⟩).trans (by ring)).symm.trans_lt
      (h5 (h3 ⟨by linarith, le_rfl⟩) x.2 hx)⟩

include h

/-- **The official time over a ball** before and after its change. -/
theorem officialTime_lt_and_lt {x : p.part} {i : P.Crossing}
    (hi : (x.1 : ℝ × S3).2 ∈ Z.ball i '' closedBall 0 1) (hvu : v i ≠ u i) :
    ((x.1 : ℝ × S3).1 < eventTime i (0 : Fin 5) →
      officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l x.1 < l.1 (i, 0)) ∧
    (eventTime i (0 : Fin 5) + 1 < (x.1 : ℝ × S3).1 →
      l.1 (i, 0) + 1 < officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l x.1) := by
  have h1 := passageTime_lt_and_lt hβ hG hr hf hK huv hQ hi hvu
  have h2 := (mem_part_iff hK).1 x.2
  have h3 (hx : (x.1 : ℝ × S3).1 ∉ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1)) :
      (Ψ x.1).1 = (x.1 : ℝ × S3).1 :=
    (h.fst_apply_eq hi (lt_of_mem_between hr.le hi h2 hv) hx).1
  unfold officialTime
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [h3 fun h4 => hx.not_ge h4.1]
    linarith [h1.1 hx]
  · rw [h3 fun h4 => hx.not_ge h4.2]
    linarith [h1.2 hx]

/-- The official time is that of the image of a point, up to a constant. -/
private theorem officialTime_eq_passageTime (x : p.part) :
    officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l x.1 =
      passageTime β g f ((R.withSteps hs).place r) r (embed (raise _ v)) (embed (raise _ u)) l
        (Ψ x.1) - softMax (changes (embed (raise _ v)) (embed (raise _ u))) (-l.1) := by
  have h0 := (mem_part_iff hK).1 x.2
  have h1 : Ψ x.1 ∈ p.part := (mem_part_iff hK).2 (h.apply_mem_between hr.le hv h0).1
  suffices h2 : passageTime β g f ((R.withSteps hs).place r) r (embed (raise _ v))
      (embed (raise _ u)) l (Ψ x.1) = passageTime β g f ((R.withSteps hs).place r) r
        (embed (raise _ v)) (embed (raise _ u)) l x.1 + ((Ψ x.1).1 - (x.1 : ℝ × S3).1) by
    unfold officialTime
    rw [h2]
    ring
  by_cases hb : ∃ i, (x.1 : ℝ × S3).2 ∈ Z.ball i '' closedBall 0 1
  swap
  · have h2 : Ψ x.1 = x.1 := h.apply_eq fun h1 => hb (mem_iUnion.1 h1)
    rw [h2, sub_self, add_zero]
  obtain ⟨i, hi⟩ := hb
  have hi' := (h.mem_ball_iff x.1 i).2 hi
  by_cases hxe : (x.1 : ℝ × S3).1 ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1)
  · have h2 := (eventually_passageTime_eq hβ hr hf hK huv x.2 hi hxe).self_of_nhds l
    have h3 := (eventually_passageTime_eq hβ hr hf hK huv h1 hi'
      (h.fst_apply_mem_Icc hi hxe).1).self_of_nhds l
    rw [h2, h3]
    ring
  · have h2 := (h.fst_apply_eq hi (lt_of_mem_between hr.le hi h0 hv) hxe).1
    rw [h2, sub_self, add_zero]
    exact le_antisymm
      (passageTime_le_of_mem_ball (v := ⟨_, hv⟩) (u := ⟨_, hu⟩) hβ hG hr hf hK (embed_lt huv) hQ
        h1 x.2 hi' hi h2.le)
      (passageTime_le_of_mem_ball (v := ⟨_, hv⟩) (u := ⟨_, hu⟩) hβ hG hr hf hK (embed_lt huv) hQ
        x.2 h1 hi hi' h2.ge)

include hKm

/-- The official time and the point of the 3-sphere are coordinates. -/
theorem bijective_officialTime : Function.Bijective fun x : p.part =>
    (officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l x.1, (Ψ x.1).2) := by
  have h1 {x : ℝ × S3} (hx : x ∈ p.part) : Ψ x ∈ p.part ∧ Ψ.symm x ∈ p.part :=
    (h.apply_mem_between hr.le hv ((mem_part_iff hK).1 hx)).imp (mem_part_iff hK).2
      (mem_part_iff hK).2
  let e : p.part ≃ p.part :=
    { toFun x := ⟨Ψ x.1, (h1 x.2).1⟩
      invFun x := ⟨Ψ.symm x.1, (h1 x.2).2⟩
      left_inv x := Subtype.ext (Ψ.symm_apply_apply x.1)
      right_inv x := Subtype.ext (Ψ.apply_symm_apply x.1) }
  have h2 := bijective_passageTime (v := ⟨_, hv⟩) (u := ⟨_, hu⟩) hβ hG hr hf hK (embed_lt huv) hQ
    hKm
  have h3 := ((Equiv.prodCongr (Equiv.subRight (softMax (changes (embed (raise _ v))
    (embed (raise _ u))) (-l.1))) (Equiv.refl S3)).bijective.comp h2).comp e.bijective
  convert h3 using 1
  exact funext fun x => Prod.ext (officialTime_eq_passageTime h hβ hG hr hf hK huv hQ x) rfl

end Order

include h hQ in
/-- The metrics for other times of the changes are those of clocks for the official time. -/
theorem isClock_officialTime {l' : Times (changes (embed (raise _ v)) (embed (raise _ u)))}
    {Q' : p.frame.Stretch}
    (hQ' : p.HasClock (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5))) β
      (cubeClock β f ((R.withSteps hs).place r) _ _ l') Q') :
    (p.frame.stretch Q).IsClock
      (fun x => officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l x.1)
      (fun x => officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l' x.1) (Q.relative Q')
        univ := by
  have h1 := hK.isClock_passageTime (v := ⟨_, hv⟩) (u := ⟨_, hu⟩) hr.le (embed_lt huv) hf hQ hQ'
  refine isClock_sub_add h1
    (hK.isSmoothFunction_passageTime (v := ⟨_, hv⟩) (u := ⟨_, hu⟩) l p hr.le hf)
    (hK.isSmoothFunction_passageTime (v := ⟨_, hv⟩) (u := ⟨_, hu⟩) l' p hr.le hf) ?_ _ _ fun x => ?_
  · exact (show ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ _ from isSmoothFunction_sub R Ψ c₀).comp
      (contMDiff_subtype_val (U := coverOver (𝓘(ℝ, ℝ).prod (𝓡 3)) p.part))
  · have h2 {w : P.Crossing → Fin 2}
        (hw : (x.1 : ℝ × S3) ∈ stillRegion Z.ball (embed (raise _ w))) :
        ∀ᶠ y : p.part in 𝓝 x, (Ψ y.1).1 - (y.1 : ℝ × S3).1 = 0 := by
      filter_upwards [continuous_subtype_val.continuousAt ((isOpen_stillRegion Z.isSaddleCube
        (embed (raise _ w))).mem_nhds hw)] with y hy
      have h3 := h.apply_of_mem_stillRegion w hy
      exact sub_eq_zero.2 ((congrArg Prod.fst h3).trans rfl)
    have h3 := exists_mem_changes_or_mem_stillRegion (v := ⟨_, hv⟩) (u := ⟨_, hu⟩) hr hK
      (embed_lt huv) x
    rcases h3 with ⟨i, hi, hx, -⟩ | hx | hx
    · refine .inr ⟨l'.1 (i, 0) + softMax (changes (embed (raise _ v)) (embed (raise _ u))) (-l'.1) -
        (l.1 (i, 0) + softMax (changes (embed (raise _ v)) (embed (raise _ u))) (-l.1)), ?_⟩
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (eventually_passageTime_eq hβ hr hf hK huv x.2 hi hx)] with y hy
      refine (hy l').trans (.trans ?_ (congrArg (· + _) (hy l).symm))
      ring
    exacts [.inl (h2 hx), .inl (h2 hx)]

end Change

end SaddleCube.Realization.HasMetrics

end FurtherProofs.SingularCube
