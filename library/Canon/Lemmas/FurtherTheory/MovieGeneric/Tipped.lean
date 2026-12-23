import Canon.Lemmas.FurtherTheory.MovieGeneric.Steps
import Canon.Lemmas.Knot.Cobordism.AmbientTrack
import Canon.Lemmas.Knot.Cobordism.SwapTrack
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A surface that a small isotopy moves into generic position

A link in the horizontal plane is tipped about the first axis by the angle `α`, kept so for a
while, and tipped back.  For `α = π / 2` the vertical projection of the tipped link lies on a
line, so the surface swept out is not in generic position: its slices are no links with diagrams
during a whole interval of times.  For every `ε > 0` an isotopy relative to the boundary that
moves each point of this surface by less than `ε` carries it to the surface of an angle a little
less than `π / 2`, which is in generic position and is shown by the movie of one isotopy of the
plane.  So that movie presents the surface that is not in generic position.

## Main results

* `FurtherTheory.MovieGeneric.not_isGeneric_of_flat`: no link whose projection lies on a line is
  in general position.
* `FurtherTheory.MovieGeneric.exists_tipped`: the surface described above.
* `FurtherTheory.MovieGeneric.exists_represents_ne_stack`: that surface is no stack of planar
  isotopies and an elementary cobordism of the step, though the movie presents it.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.MovieGeneric

open Knot

/-- An isotopy relative to the boundary from `S` to `S'` along which no point of `S` moves by
`ε` or more. -/
def IsNearIsotopic {m n : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (ε : ℝ) (S S' : LinkCobordism L₀ L₁) : Prop :=
  ∃ ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ),
    (ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2) ∧
      (∀ p, ψ 0 p = p) ∧
      (∀ u p, p.2 ≤ 0 ∨ 1 ≤ p.2 → ψ u p = p) ∧
      ψ 1 '' S.carrier = S'.carrier ∧
      ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
        IsPositiveChart S'.carrier S'.coframe V (ψ 1 ∘ φ)) ∧
    ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ S.carrier, dist (ψ u p) p < ε

/-- An isotopy by less than `ε` is an isotopy relative to the boundary. -/
theorem IsNearIsotopic.isotopicB {m n : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {ε : ℝ} {S S' : LinkCobordism L₀ L₁} (h : IsNearIsotopic ε S S') : S.IsotopicB S' := by
  obtain ⟨ψ, h, -⟩ := h
  exact ⟨ψ, h⟩

section Roll

/-- The rotation of space by the angle `a` about the first axis. -/
def roll (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0, Real.cos a * x 1 - Real.sin a * x 2, Real.sin a * x 1 + Real.cos a * x 2]

/-- Rotations about one axis compose by adding the angles. -/
theorem roll_roll (a b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    roll a (roll b x) = roll (a + b) x := by
  ext j
  fin_cases j <;> simp [roll, Real.cos_add, Real.sin_add] <;> ring

/-- The rotation by the angle `0` is the identity. -/
theorem roll_zero (x : EuclideanSpace ℝ (Fin 3)) : roll 0 x = x := by
  ext j
  fin_cases j <;> simp [roll]

/-- The rotations about the first axis are a motion of space. -/
def rollMotion : AmbientMotion where
  toFun := roll
  invFun a := roll (-a)
  contDiff_toFun := by
    rw [contDiff_euclidean]
    intro j
    fin_cases j <;> simp [roll] <;> fun_prop
  contDiff_invFun := by
    rw [contDiff_euclidean]
    intro j
    fin_cases j <;> simp [roll] <;> fun_prop
  left_inv a x := by rw [roll_roll, neg_add_cancel, roll_zero]
  right_inv a x := by rw [roll_roll, add_neg_cancel, roll_zero]
  map_zero := roll_zero

/-- A rotation by the angle `b` moves a point by at most `|b|` times its norm. -/
theorem norm_roll_sub_le (b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖roll b x - x‖ ≤ |b| * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have hb : 2 - 2 * Real.cos b ≤ b ^ 2 := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := b)]
  rw [mul_pow, sq_abs, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp [roll]
  nlinarith [Real.sin_sq_add_cos_sq b, mul_le_mul_of_nonneg_right hb
    (add_nonneg (sq_nonneg (x 1)) (sq_nonneg (x 2))), mul_nonneg (sq_nonneg b) (sq_nonneg (x 0))]

/-- A rotation keeps norms. -/
theorem norm_roll (b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ‖roll b x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [roll]
  linear_combination (x 1 ^ 2 + x 2 ^ 2) * Real.sin_sq_add_cos_sq b

end Roll

section Profile

/-- A smooth profile that is `0` outside `(1/6, 5/6)` and `1` on `[1/3, 2/3]`. -/
def bump (t : ℝ) : ℝ := smoothStep (1 / 6) (1 / 3) t * (1 - smoothStep (2 / 3) (5 / 6) t)

/-- The profile is smooth. -/
theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  (contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))

/-- Multiples of the profile are smooth. -/
theorem contDiff_mul_bump (α : ℝ) : ContDiff ℝ ∞ fun t => α * bump t :=
  contDiff_const.mul contDiff_bump

/-- The profile vanishes up to the time `1/6`. -/
theorem bump_of_le {t : ℝ} (ht : t ≤ 1 / 6) : bump t = 0 := by
  rw [bump, smoothStep_of_le (by norm_num) ht, zero_mul]

/-- The profile vanishes from the time `5/6` on. -/
theorem bump_of_ge {t : ℝ} (ht : 5 / 6 ≤ t) : bump t = 0 := by
  rw [bump, smoothStep_of_ge (by norm_num : (2 : ℝ) / 3 < 5 / 6) ht, sub_self, mul_zero]

/-- The profile is `1` on the middle third. -/
theorem bump_of_mem {t : ℝ} (ht : t ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)) : bump t = 1 := by
  rw [bump, smoothStep_of_ge (by norm_num) ht.1, smoothStep_of_le (by norm_num) ht.2]
  norm_num

/-- The profile takes its values in `[0, 1]`. -/
theorem bump_mem (t : ℝ) : bump t ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 := smoothStep_nonneg (1 / 6) (1 / 3) t
  have h2 := smoothStep_le_one (1 / 6) (1 / 3) t
  have h3 := smoothStep_nonneg (2 / 3) (5 / 6) t
  have h4 := smoothStep_le_one (2 / 3) (5 / 6) t
  constructor <;> unfold bump <;> nlinarith

end Profile

variable {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)

/-- The surface swept out by a link that a motion moves along a profile which vanishes up to the
time `1/6` and from the time `5/6` on: a cobordism from the link to itself. -/
def loopTrack (ψ : AmbientMotion) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hle : ∀ t ≤ (1 / 6 : ℝ), θ t = 0) (hge : ∀ t, (5 / 6 : ℝ) ≤ t → θ t = 0) :
    LinkCobordism L L where
  carrier := {p | p.1 ∈ (ψ.moveLink L (θ p.2)).carrier}
  coframe p := collarCoframe ((ψ.moveLink L (θ p.2)).velocityAt p.1)
  exists_chart' := (LinkCobordism.ofFamily (fun t => ψ.moveLink L (θ t))
    (ψ.contDiff_moveLink L hθ) (ε := 1 / 6) (by norm_num)
    (fun t ht => by rw [hle t ht.le, hle 0 (by norm_num)])
    (fun t ht => by rw [hge t (by linarith), hge 1 (by norm_num)])).exists_chart'
  isCompact' := (LinkCobordism.ofFamily (fun t => ψ.moveLink L (θ t))
    (ψ.contDiff_moveLink L hθ) (ε := 1 / 6) (by norm_num)
    (fun t ht => by rw [hle t ht.le, hle 0 (by norm_num)])
    (fun t ht => by rw [hge t (by linarith), hge 1 (by norm_num)])).isCompact'
  bottom' := by
    refine ⟨1 / 6, by norm_num, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · show x ∈ (ψ.moveLink L (θ t)).carrier ↔ _
      rw [hle t ht.le, ψ.moveLink_zero]
    · show collarCoframe ((ψ.moveLink L (θ t)).velocityAt (L i s)) = _
      rw [hle t ht.le, ψ.moveLink_zero, L.velocityAt_apply]
  top' := by
    refine ⟨1 / 6, by norm_num, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · show x ∈ (ψ.moveLink L (θ t)).carrier ↔ _
      rw [hge t (by linarith), ψ.moveLink_zero]
    · show collarCoframe ((ψ.moveLink L (θ t)).velocityAt (L i s)) = _
      rw [hge t (by linarith), ψ.moveLink_zero, L.velocityAt_apply]

/-- The surface swept out by `L` tipped by the angle `α` and back. -/
def tipped (α : ℝ) : LinkCobordism L L :=
  loopTrack L rollMotion (contDiff_mul_bump α)
    (fun t ht => by rw [bump_of_le ht, mul_zero]) (fun t ht => by rw [bump_of_ge ht, mul_zero])

/-- Surfaces tipped by nearby angles are nearly isotopic. -/
theorem exists_delta_isNearIsotopic_tipped (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ α', |α' - α| < δ → IsNearIsotopic ε (tipped L α) (tipped L α') := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ i s, ‖L i s‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_iUnion fun i => L.isCompact_range i).isBounded.exists_norm_le
    exact ⟨M, fun i s => hM _ (Set.mem_iUnion.2 ⟨i, s, rfl⟩)⟩
  refine ⟨ε / (|M| + 1), by positivity, fun α' hα' => ?_⟩
  have hβ : ∀ a : ℝ, ContDiff ℝ ∞ fun t => a * bump t := contDiff_mul_bump
  have hmap : ∀ p, rollMotion.levelDiffeo (hβ (α' - α)) 1 p =
      rollMotion.levelDiffeo (hβ α') 1 ((rollMotion.levelDiffeo (hβ α) 1).symm p) := fun p => by
    show (roll (1 * ((α' - α) * bump p.2)) p.1, p.2) =
      (roll (1 * (α' * bump p.2)) (roll (-(1 * (α * bump p.2))) p.1), p.2)
    rw [roll_roll]
    ring_nf
  have himg : ∀ a, rollMotion.levelDiffeo (hβ a) 1 '' (LinkCobordism.cylinder L).carrier =
      (tipped L a).carrier := fun a => rollMotion.image_levelDiffeo L (hβ a)
  have hpos : ∀ a V φ, IsPositiveChart (LinkCobordism.cylinder L).carrier
      (LinkCobordism.cylinder L).coframe V φ →
      IsPositiveChart (tipped L a).carrier (tipped L a).coframe V
        (rollMotion.levelDiffeo (hβ a) 1 ∘ φ) := fun a V φ hφ =>
    rollMotion.isPositiveChart_levelDiffeo L (hβ a) (tipped L a) (fun _ _ => Iff.rfl)
      (fun _ => rfl) hφ
  refine ⟨rollMotion.levelDiffeo (hβ (α' - α)), ⟨?_, fun p => ?_, ?_, ?_, fun V φ hφ => ?_⟩, ?_⟩
  · exact (rollMotion.contDiff_toFun.comp ((contDiff_fst.mul
      ((hβ (α' - α)).comp (contDiff_snd.comp contDiff_snd))).prodMk
      (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)
  · rw [rollMotion.levelDiffeo_apply, zero_mul, rollMotion.map_zero]
  · rintro u p (hp | hp)
    · rw [rollMotion.levelDiffeo_apply, bump_of_le (by linarith), mul_zero, mul_zero,
        rollMotion.map_zero]
    · rw [rollMotion.levelDiffeo_apply, bump_of_ge (by linarith), mul_zero, mul_zero,
        rollMotion.map_zero]
  · rw [← himg α, ← himg α', Set.image_image]
    exact Set.image_congr fun p _ => by
      rw [hmap, Diffeomorph.symm_apply_apply]
  · have h := hpos α' V _ (LinkCobordism.isPositiveChart_symm_comp
      (rollMotion.levelDiffeo (hβ α) 1) (himg α) (hpos α) hφ)
    rwa [show (rollMotion.levelDiffeo (hβ (α' - α)) 1 : _ → _) ∘ φ =
      rollMotion.levelDiffeo (hβ α') 1 ∘ ((rollMotion.levelDiffeo (hβ α) 1).symm ∘ φ) from
        funext fun q => hmap (φ q)]
  · rintro u ⟨hu0, hu1⟩ ⟨x, t⟩ hp
    have hp' : x ∈ (rollMotion.moveLink L (α * bump t)).carrier := hp
    obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hp'
    rw [rollMotion.levelDiffeo_apply, Prod.dist_eq]
    set b := u * ((α' - α) * bump t)
    have hb : |b| ≤ |α' - α| := by
      rw [show b = (u * bump t) * (α' - α) by ring, abs_mul,
        abs_of_nonneg (mul_nonneg hu0 (bump_mem t).1)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (mul_le_one₀ hu1 (bump_mem t).1 (bump_mem t).2)
    have hkey : ‖roll b (roll (α * bump t) (L i s)) - roll (α * bump t) (L i s)‖ < ε := by
      calc _ ≤ |b| * ‖roll (α * bump t) (L i s)‖ := norm_roll_sub_le _ _
        _ = |b| * ‖L i s‖ := by rw [norm_roll]
        _ ≤ |α' - α| * (|M| + 1) := mul_le_mul hb
            ((hM i s).trans ((le_abs_self M).trans (by linarith))) (norm_nonneg _) (abs_nonneg _)
        _ < ε := (lt_div_iff₀ (by positivity)).1 hα'
    refine max_lt ?_ ?_
    · rw [dist_eq_norm]
      exact hkey
    · simpa using hε

/-- A link whose vertical projection lies on the line of the first axis is in general position
only if it is empty. -/
theorem not_isGeneric_of_flat {m : ℕ}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {D : Diagram.PlaneDiagram m} (hD : D.IsProjectionOf K) (h : ∀ x ∈ K.carrier, x 1 = 0)
    (i : Fin m) : False := by
  have hD1 : ∀ t, D i t 1 = 0 := fun t => by
    rw [hD.1 i t]
    simpa [Diagram.vertProj] using h (K i t) (Set.mem_iUnion.2 ⟨i, t, rfl⟩)
  have hD0 : ∀ t, D i t 0 = K i t 0 := fun t => by rw [hD.1 i t]; simp [Diagram.vertProj]
  have hsm : ContDiff ℝ ∞ (D i) := by
    rw [show (D i : ℝ → _) = fun t => Diagram.vertProj (K i t) from funext fun t => hD.1 i t]
    exact Diagram.contDiff_vertProj_comp (K.contDiff i)
  have hK0 : Continuous fun t => K i t 0 :=
    ((contDiff_euclidean.1 (K.contDiff i)) 0).continuous
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 Real.two_pi_pos.le) hK0.continuousOn
  have hmax : ∀ t, K i t 0 ≤ K i t₀ 0 := fun t => by
    obtain ⟨t', ht', hpt⟩ := (K.periodic i).exists_mem_Ico Real.two_pi_pos t 0
    rw [hpt]
    exact ht₀ ⟨ht'.1, by linarith [ht'.2]⟩
  refine D.deriv_ne_zero i t₀ ?_
  have hd : HasDerivAt (D i) (deriv (D i) t₀) t₀ := (hsm.differentiable (by simp) t₀).hasDerivAt
  ext k
  have hk : HasDerivAt (fun t => D i t k) (deriv (D i) t₀ k) t₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t₀ hd
  fin_cases k
  · show deriv (D i) t₀ 0 = 0
    refine IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => ?_) hk
    show D i t 0 ≤ D i t₀ 0
    rw [hD0, hD0]
    exact hmax t
  · show deriv (D i) t₀ 1 = 0
    exact hk.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hD1))

/-- A link in the horizontal plane that is tipped by a right angle sweeps out a surface which is
not in generic position. -/
theorem not_isGeneric_tipped (hflat : ∀ i s, L i s 2 = 0) (hn : 0 < n) :
    ¬ (tipped L (Real.pi / 2)).IsGeneric := by
  intro hgen
  refine (Set.Icc_infinite (by norm_num : (1 / 3 : ℝ) < 2 / 3)) (hgen.subset fun t ht => ?_)
  refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  rintro ⟨m, K, D, hD, hK⟩
  have hmem : ∀ x, x ∈ K.carrier ↔ ∃ i s, roll (Real.pi / 2) (L i s) = x := fun x => by
    rw [hK]
    show x ∈ (rollMotion.moveLink L (Real.pi / 2 * bump t)).carrier ↔ _
    rw [bump_of_mem ht, mul_one]
    exact ⟨fun h => by simpa [Link.carrier, rollMotion] using h, fun ⟨i, s, h⟩ => Set.mem_iUnion.2 ⟨i, s, h⟩⟩
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 ((hmem _).2 ⟨⟨0, hn⟩, 0, rfl⟩)
  refine not_isGeneric_of_flat hD (fun x hx => ?_) i
  obtain ⟨j, s, rfl⟩ := (hmem x).1 hx
  simp [roll, hflat j s]

/-- A link in the horizontal plane tipped by an acute angle is in general position. -/
theorem exists_isProjectionOf_tipped (hflat : ∀ i s, L i s 2 = 0) {a : ℝ} (ha : Real.cos a ≠ 0) :
    ∃ D : Diagram.PlaneDiagram n, D.IsProjectionOf (rollMotion.moveLink L a) := by
  have hinj : ∀ i j s t, Diagram.vertProj (roll a (L i s)) =
      Diagram.vertProj (roll a (L j t)) → Diagram.SameParam i j s t := fun i j s t h => by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp [Diagram.vertProj, roll, hflat i s, hflat j t] at h0 h1
    have he : L i s = L j t := by
      ext k
      fin_cases k
      · exact h0
      · exact h1.resolve_right ha
      · exact (hflat i s).trans (hflat j t).symm
    exact L.injective he
  refine (Diagram.exists_isProjectionOf_iff (rollMotion.moveLink L a)
    (fun i t => Diagram.vertProj (roll a (L i t))) fun _ _ => rfl).2
    ⟨fun i t hz => L.deriv_ne_zero i t ?_, fun i j s t h hne => absurd (hinj i j s t h) hne,
      fun i j k s t u h _ => Or.inl (hinj i j s t h)⟩
  have hd := ((L.contDiff i).differentiable (by simp) t).hasDerivAt
  have hk : ∀ k, HasDerivAt (fun t => L i t k) (deriv (L i) t k) t := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hd
  have hc : ContDiff ℝ ∞ fun t => Diagram.vertProj (roll a (L i t)) :=
    Diagram.contDiff_vertProj_comp ((rollMotion.moveLink L a).contDiff i)
  have hp : ∀ k, HasDerivAt (fun t => Diagram.vertProj (roll a (L i t)) k)
      (deriv (fun t => Diagram.vertProj (roll a (L i t))) t k) t := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
      (hc.differentiable (by simp) t).hasDerivAt
  have e0 := (hp 0).unique ((hk 0).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by simp [Diagram.vertProj, roll]))
  have e1 := (hp 1).unique (((hk 1).const_mul (Real.cos a)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by simp [Diagram.vertProj, roll, hflat i t]))
  rw [hz] at e0 e1
  ext k
  fin_cases k
  · exact e0.symm
  · exact (mul_eq_zero.1 e1.symm).resolve_left ha
  · exact (hk 2).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => hflat i t))

variable {X : Σ P : Diagram.PD, P.Orientation} (F : Frame X)

/-- A frame of a link in the horizontal plane has no crossing. -/
theorem isEmpty_dart_of_flat (hflat : ∀ i s, F.link i s 2 = 0) : IsEmpty X.1.Dart := by
  refine ⟨fun d => ?_⟩
  obtain ⟨he, hne⟩ := F.isMarking.2.1 d.1
  rw [F.isProjectionOf.1, F.isProjectionOf.1] at he
  exact hne (F.link.injective
    (Diagram.eq_of_vertProj_eq he ((hflat _ _).trans (hflat _ _).symm)))

/-- A motion of the link of a frame without crossings through links in general position, back to
the link, is a planar isotopy. -/
theorem isPlanarIsotopy_loopTrack [IsEmpty X.1.Dart] (ψ : AmbientMotion) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hle : ∀ t ≤ (1 / 6 : ℝ), θ t = 0)
    (hge : ∀ t, (5 / 6 : ℝ) ≤ t → θ t = 0)
    (hgen : ∀ t, ∃ D : Diagram.PlaneDiagram F.n, D.IsProjectionOf (ψ.moveLink F.link (θ t))) :
    IsPlanarIsotopy F F (loopTrack F.link ψ hθ hle hge) := by
  refine ⟨fun t => ψ.moveLink F.link (θ t), Equiv.refl _,
    ⟨ψ.contDiff_moveLink F.link hθ, ?_, fun i s => ?_, fun _ _ _ => Iff.rfl⟩, fun t _ => hgen t,
    fun d => isEmptyElim d, fun j j' => ?_, fun _ d => isEmptyElim d, fun d => isEmptyElim d⟩
  · show ψ.moveLink F.link (θ 0) = _
    rw [hle 0 (by norm_num), ψ.moveLink_zero]
  · show ψ.moveLink F.link (θ 1) i s = _
    rw [hge 1 (by norm_num), ψ.moveLink_zero]
    rfl
  · exact ⟨fun h => h ▸ rfl, fun h => (F.loop.injective (Subtype.ext h)).symm⟩

/-- The surface of a frame in the horizontal plane tipped by an acute angle is a planar
isotopy. -/
theorem isPlanarIsotopy_tipped (hflat : ∀ i s, F.link i s 2 = 0) {α : ℝ}
    (hα : α ∈ Set.Ico 0 (Real.pi / 2)) : IsPlanarIsotopy F F (tipped F.link α) := by
  have hd := isEmpty_dart_of_flat F hflat
  refine isPlanarIsotopy_loopTrack F rollMotion _ _ _ fun t => ?_
  refine exists_isProjectionOf_tipped F.link hflat (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
  · nlinarith [(bump_mem t).1, hα.1, Real.pi_pos]
  · nlinarith [(bump_mem t).2, (bump_mem t).1, hα.1, hα.2]

/-- The isotopy step in which every free loop stays itself. -/
def idStep (X : Σ P : Diagram.PD, P.Orientation) : MovieStep X X :=
  (MoveKind.isotopy, Eq, Eq, fun _ _ => False, fun _ _ => False)

/-- A planar isotopy of a frame onto itself is presented by the movie of one isotopy step. -/
theorem represents_idStep {I : LinkCobordism F.link F.link} (hI : IsPlanarIsotopy F F I)
    (hC : IsPlanarIsotopy F F (LinkCobordism.cylinder F.link)) :
    ((Movie.nil X).snoc (idStep X)).Represents F [] F I :=
  (Movie.represents_single _ F [] F I).2 ⟨rfl, F, F, _, I, _, hC, hI, hC,
    isotopicB_trans (LinkCobordism.isotopic_cylinder_stack I)
      (LinkCobordism.isotopic_stack_cylinder _)⟩

/-- **A small isotopy into generic position.**  Let the link of a frame lie in the horizontal
plane and be nonempty.  There is a link cobordism `S` from it to itself which is not in generic
position, being tipped to a vertical plane during an interval of times; for every `ε > 0` an
isotopy relative to the boundary by less than `ε` carries `S` to a cobordism `S'` in generic
position that is itself the elementary cobordism of the isotopy step with the identity
relations; and the movie of that one step presents `S`. -/
theorem exists_tipped (hflat : ∀ i s, F.link i s 2 = 0) (hn : 0 < F.n) :
    ∃ S : LinkCobordism F.link F.link, ¬ S.IsGeneric ∧
      ¬ (idStep X).IsRealizedBy F F S ∧
      (∀ ε > 0, ∃ S' : LinkCobordism F.link F.link, IsNearIsotopic ε S S' ∧ S'.IsGeneric ∧
        (idStep X).IsRealizedBy F F S') ∧
      ((Movie.nil X).snoc (idStep X)).Represents F [] F S := by
  have hgen := not_isGeneric_tipped F.link hflat hn
  have hnear : ∀ ε > 0, ∃ α ∈ Set.Ico (0 : ℝ) (Real.pi / 2),
      IsNearIsotopic ε (tipped F.link (Real.pi / 2)) (tipped F.link α) := fun ε hε => by
    obtain ⟨δ, hδ, h⟩ := exists_delta_isNearIsotopic_tipped F.link (Real.pi / 2) hε
    have h1 : 0 < min (δ / 2) (Real.pi / 2) := lt_min (by linarith) (by positivity)
    refine ⟨Real.pi / 2 - min (δ / 2) (Real.pi / 2),
      ⟨by linarith [min_le_right (δ / 2) (Real.pi / 2)], by linarith⟩, h _ ?_⟩
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos h1]
    linarith [min_le_left (δ / 2) (Real.pi / 2)]
  refine ⟨tipped F.link (Real.pi / 2), hgen, fun h => hgen (isGeneric_of_isIsotopyStep h),
    fun ε hε => ?_, ?_⟩
  · obtain ⟨α, hα, h⟩ := hnear ε hε
    have hI := isPlanarIsotopy_tipped F hflat hα
    exact ⟨_, h, isGeneric_of_isPlanarIsotopy hI, hI⟩
  · obtain ⟨α, hα, h⟩ := hnear 1 one_pos
    have hC : IsPlanarIsotopy F F (LinkCobordism.cylinder F.link) := by
      have hd := isEmpty_dart_of_flat F hflat
      exact ⟨fun _ => F.link, Equiv.refl _, ⟨fun i => (F.link.contDiff i).comp contDiff_snd, rfl,
        fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩, fun _ _ => ⟨F.diagram, F.isProjectionOf⟩,
        fun d => isEmptyElim d,
        fun j j' => ⟨fun h => h ▸ rfl, fun h => (F.loop.injective (Subtype.ext h)).symm⟩,
        fun _ d => isEmptyElim d, fun d => isEmptyElim d⟩
    obtain ⟨hJ, hs⟩ := (Movie.represents_single _ F [] F _).1
      (represents_idStep F (isPlanarIsotopy_tipped F hflat hα) hC)
    obtain ⟨F', G', I, E', I', h1, h2, h3, h4⟩ := hs
    exact (Movie.represents_single _ F [] F _).2
      ⟨hJ, F', G', I, E', I', h1, h2, h3, isotopicB_trans h.isotopicB h4⟩

/-- The movie of one isotopy step presents a cobordism which is not itself a stack of a planar
isotopy, an elementary cobordism of the step and a planar isotopy, but only isotopic to one:
every such stack is in generic position, and the tipped surface is not. -/
theorem exists_represents_ne_stack (hflat : ∀ i s, F.link i s 2 = 0) (hn : 0 < F.n) :
    ∃ S : LinkCobordism F.link F.link,
      ((Movie.nil X).snoc (idStep X)).Represents F [] F S ∧
      ∀ (F' G' : Frame X) (I : LinkCobordism F.link F'.link)
        (E : LinkCobordism F'.link G'.link) (I' : LinkCobordism G'.link F.link),
        IsPlanarIsotopy F F' I → (idStep X).IsRealizedBy F' G' E → IsPlanarIsotopy G' F I' →
          S ≠ (I.stack E).stack I' := by
  obtain ⟨S, hgen, -, -, hS⟩ := exists_tipped F hflat hn
  refine ⟨S, hS, fun F' G' I E I' hI hE hI' h => hgen ?_⟩
  rw [h]
  exact ((isGeneric_of_isPlanarIsotopy hI).stack
    (isGeneric_of_isRealizedBy (fun h => MoveKind.noConfusion h) hE)).stack
      (isGeneric_of_isPlanarIsotopy hI')

end FurtherTheory.MovieGeneric
