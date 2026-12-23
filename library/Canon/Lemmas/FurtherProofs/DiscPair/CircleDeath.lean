/-
The death of one of several round circles side by side.
-/
import Canon.Knot.Movie
import Canon.Lemmas.Knot.Beside.Cobordism
import Canon.Lemmas.Knot.Cobordism.Cap
import Canon.Lemmas.Knot.Cobordism.SpaceMap
import Canon.Lemmas.Knot.Cobordism.StepReverse

/-!
# The death of a round circle

The cap seen backwards in time, beside the cylinder over a link outside the vertical cylinder over
the disc of radius two, is a link cobordism.  Placed in space by a map over a similarity of the
plane it is the death step of every step with the static relations.  So one of several horizontal
round circles with disjoint projections can die, and the others stay.

## Main results

* `FarFloer.HaydenSundberg.deathCarrier`: the surface.
* `FarFloer.HaydenSundberg.exists_deathCobordism`, `FarFloer.HaydenSundberg.isDeathStep_of_place`.
* `FarFloer.HaydenSundberg.exists_circleDeath`: the death beside other circles.
-/

noncomputable section

open Knot Real Set
open scoped Manifold ContDiff

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

variable {n : ℕ} {R : Knot.Link 𝓘(ℝ, E3) E3 n}

/-- The cap seen backwards, with the cylinder over `R`. -/
def deathCarrier (R : Knot.Link 𝓘(ℝ, E3) E3 n) : Set (E3 × ℝ) :=
  {p | p.1 2 = 0 ∧ p.1 0 ^ 2 + p.1 1 ^ 2 = capProfile (1 - p.2)} ∪ {p | p.1 ∈ R.carrier}

/-- The profile of the cap is at most two at all times. -/
theorem capProfile_le_two_of_all (t : ℝ) : capProfile t ≤ 2 := by
  rcases le_or_gt t 1 with h | h
  · exact capProfile_le_two h
  · rw [capProfile_of_ge (by linarith)]
    norm_num

/-- **The death of the unit circle beside a link that avoids the cylinder is a cobordism.** -/
theorem exists_deathCobordism (hR : ∀ x ∈ R.carrier, 4 < x 0 ^ 2 + x 1 ^ 2) :
    ∃ (h : ∀ i j s t, Knot.unknot i s ≠ R j t) (h' : ∀ i j s t, Knot.unlink 0 i s ≠ R j t)
      (T : LinkCobordism (Knot.unknot.append R h) ((Knot.unlink 0).append R h')),
      T.carrier = deathCarrier R := by
  have hav : capCobordism.reverse.AvoidsLink R := fun p hp hx => by
    linarith [(hp : p.1 2 = 0 ∧ p.1 0 ^ 2 + p.1 1 ^ 2 = capProfile (1 - p.2)).2,
      capProfile_le_two_of_all (1 - p.2), hR _ hx]
  exact ⟨_, _, capCobordism.reverse.beside R hav, rfl⟩

/-- **The placed death is a death step.**  The placement covers a similarity of the plane and is
affine in the height. -/
theorem isDeathStep_of_place (hR : ∀ x ∈ R.carrier, 4 < x 0 ^ 2 + x 1 ^ 2)
    (φ : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3)
    (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {c : EuclideanSpace ℝ (Fin 2)} {r a z₀ : ℝ} (hr : 0 < r) (ha : a ≠ 0)
    (hproj : ∀ x, Diagram.vertProj (φ x) = c + r • U (Diagram.vertProj x))
    (hheight : ∀ x, φ x 2 = a * x 2 + z₀) {X Y : Σ P : Diagram.PD, P.Orientation}
    {F : Frame X} {G : Frame Y} {E : LinkCobordism F.link G.link}
    (hF : ∀ x, x ∈ F.link.carrier ↔ φ.symm x ∈ Knot.unknot.carrier ∪ R.carrier)
    (hE : ∀ x t, (x, t) ∈ E.carrier ↔ (φ.symm x, t) ∈ deathCarrier R)
    {s : MovieStep X Y} (hs : TracksStatic F G s) : IsDeathStep F G E s := by
  have hnorm : ∀ x, ‖Diagram.vertProj x - c‖ ^ 2 =
      r ^ 2 * (φ.symm x 0 ^ 2 + φ.symm x 1 ^ 2) := fun x => by
    conv_lhs => rw [← φ.apply_symm_apply x]
    rw [hproj, add_sub_cancel_left, norm_smul, U.norm_map, mul_pow, Real.norm_eq_abs, sq_abs,
      EuclideanSpace.norm_sq_eq]
    simp [Diagram.vertProj, Fin.sum_univ_two]
  have hcyl : ∀ x, x ∈ vertCylinder (Metric.closedBall c (2 * r)) ↔
      φ.symm x 0 ^ 2 + φ.symm x 1 ^ 2 ≤ 4 := fun x => by
    show Diagram.vertProj x ∈ Metric.closedBall c (2 * r) ↔ _
    rw [mem_closedBall_iff_norm, ← pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero,
      hnorm, mul_pow, mul_comm ((2 : ℝ) ^ 2), mul_le_mul_iff_of_pos_left (pow_pos hr 2)]
    norm_num
  refine ⟨c, 2 * r, z₀, 1 / 2, fun t => r ^ 2 * capProfile (1 - t), by linarith, by norm_num,
    by norm_num, fun t _ x hx => ?_, fun t _ x hx => ?_,
    fun t _ => ⟨fun h => ⟨mul_pos (pow_pos hr 2) (capProfile_pos (by linarith)), ?_⟩,
      fun h => mul_neg_of_pos_of_neg (pow_pos hr 2) (capProfile_neg (by linarith))⟩, hs⟩
  · rw [hE, hF]
    refine or_congr ⟨fun h => ?_, fun h => ?_⟩ Iff.rfl
    · exact absurd ((hcyl x).2 (by linarith [h.2, capProfile_le_two_of_all (1 - t)])) hx
    · exact absurd ((hcyl x).2 (by linarith [(mem_carrier_unknot_iff.1 h).1])) hx
  · rw [hE]
    have h4 := (hcyl x).1 hx
    have hx2 : x 2 = a * φ.symm x 2 + z₀ := by
      conv_lhs => rw [← φ.apply_symm_apply x]
      exact hheight _
    show (_ ∨ φ.symm x ∈ R.carrier) ↔ _
    rw [or_iff_left (fun h => by linarith [hR _ h]), hnorm]
    refine and_congr ⟨fun h => by rw [hx2, h, mul_zero, zero_add], fun h => ?_⟩ ?_
    · exact (mul_eq_zero.1 (show a * φ.symm x 2 = 0 by linarith)).resolve_left ha
    · exact (mul_right_inj' (pow_pos hr 2).ne').symm
  · nlinarith [capProfile_le_two_of_all (1 - t), pow_pos hr 2]

/-! ### Round circles -/

/-- The horizontal circle of radius `ρ` about `c`, run counterclockwise if `σ = 1` and clockwise
if `σ = -1`. -/
def roundCircle (c : E3) (ρ σ : ℝ) (s : ℝ) : E3 :=
  c + ρ • !₂[cos (σ * s), sin (σ * s), 0]

/-- The velocity of a round circle. -/
theorem hasDerivAt_roundCircle (c : E3) (ρ σ s : ℝ) :
    HasDerivAt (roundCircle c ρ σ) (ρ • !₂[-(σ * sin (σ * s)), σ * cos (σ * s), 0]) s := by
  refine HasDerivAt.const_add c (HasDerivAt.const_smul ρ ?_)
  rw [Knot.hasDerivAt_euclidean_iff]
  intro k
  fin_cases k <;> simp
  · simpa [mul_comm] using ((hasDerivAt_id s).const_mul σ).cos
  · simpa [mul_comm] using ((hasDerivAt_id s).const_mul σ).sin
  · exact hasDerivAt_const s _

theorem cos_sign_mul {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (s : ℝ) : cos (σ * s) = cos s := by
  rcases hσ with rfl | rfl <;> simp

theorem sin_sign_mul {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (s : ℝ) : sin (σ * s) = σ * sin s := by
  rcases hσ with rfl | rfl <;> simp

/-- Round circles side by side project to disjoint circles. -/
theorem roundCircle_projection {ι : Type*} {c : ι → E3} {σ : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hc : ∀ i j, i ≠ j → 4 * ρ ≤ |c i 0 - c j 0|) :
    (∀ i t, Diagram.vertProj (deriv (roundCircle (c i) ρ (σ i)) t) ≠ 0) ∧
      ∀ i j s t, Diagram.vertProj (roundCircle (c i) ρ (σ i) s) =
        Diagram.vertProj (roundCircle (c j) ρ (σ j) t) →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  refine ⟨fun i t h => ?_, fun i j s t h => ?_⟩
  · rw [(hasDerivAt_roundCircle _ _ _ t).deriv] at h
    have h0 := congrArg (fun v : E2 => v 0) h
    have h1 := congrArg (fun v : E2 => v 1) h
    rcases hσ i with e | e <;>
      simp [Diagram.vertProj, e, hρ.ne'] at h0 h1 <;>
      nlinarith [cos_sq_add_sin_sq t]
  · have h0 := congrArg (fun v : E2 => v 0) h
    have h1 := congrArg (fun v : E2 => v 1) h
    simp [Diagram.vertProj, roundCircle, cos_sign_mul (hσ _), sin_sign_mul (hσ _)] at h0 h1
    obtain rfl : i = j := by
      by_contra hij
      have h2 := hc i j hij
      have h3 : c i 0 - c j 0 = ρ * (cos t - cos s) := by linarith
      rw [h3, abs_mul, abs_of_pos hρ] at h2
      nlinarith [abs_sub (cos t) (cos s), abs_cos_le_one t, abs_cos_le_one s]
    refine ⟨rfl, ?_⟩
    rcases hσ i with e | e <;> simp [e, hρ.ne'] at h0 h1 <;>
      exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by simpa using h0) (by simpa using h1)

/-! ### The placement of a death -/

/-- The reflection of the plane `(x, y) ↦ (x, σ y)` for a sign `σ`. -/
def planeSign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : E2 ≃ₗᵢ[ℝ] E2 where
  toFun x := !₂[x 0, σ * x 1]
  invFun x := !₂[x 0, σ * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' a x := by ext i; fin_cases i <;> simp [mul_left_comm]
  left_inv x := by ext i; rcases hσ with rfl | rfl <;> fin_cases i <;> simp
  right_inv x := by ext i; rcases hσ with rfl | rfl <;> fin_cases i <;> simp
  norm_map' x := by
    rcases hσ with rfl | rfl <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- The similarity of space that takes the unit circle to a round circle. -/
def discPlacement (c : E3) {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : σ = 1 ∨ σ = -1) :
    E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3 where
  toFun x := c + ρ • !₂[x 0, σ * x 1, x 2]
  invFun x := !₂[ρ⁻¹ * (x 0 - c 0), σ * (ρ⁻¹ * (x 1 - c 1)), ρ⁻¹ * (x 2 - c 2)]
  left_inv x := by ext i; rcases hσ with rfl | rfl <;> fin_cases i <;> simp [hρ.ne']
  right_inv x := by ext i; rcases hσ with rfl | rfl <;> fin_cases i <;> simp [hρ.ne']
  contMDiff_toFun := contMDiff_iff_contDiff.2 (contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp <;> fun_prop)
  contMDiff_invFun := contMDiff_iff_contDiff.2 (contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp <;> fun_prop)

theorem discPlacement_apply (c : E3) {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : σ = 1 ∨ σ = -1) (x : E3) :
    discPlacement c hρ hσ x = c + ρ • !₂[x 0, σ * x 1, x 2] :=
  rfl

theorem discPlacement_symm_apply (c : E3) {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : σ = 1 ∨ σ = -1) (x : E3) :
    (discPlacement c hρ hσ).symm x =
      !₂[ρ⁻¹ * (x 0 - c 0), σ * (ρ⁻¹ * (x 1 - c 1)), ρ⁻¹ * (x 2 - c 2)] :=
  rfl

theorem discPlacement_unknot (c : E3) {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : σ = 1 ∨ σ = -1) (s : ℝ) :
    discPlacement c hρ hσ (Knot.unknot 0 s) = roundCircle c ρ σ s := by
  rw [discPlacement_apply, roundCircle, cos_sign_mul hσ, sin_sign_mul hσ]
  simp [Knot.unknot, Knot.unknotCurve]

/-- A diffeomorphism of space has injective differentials. -/
theorem mfderiv_diffeomorph_injective (φ : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3) (x : E3) :
    Function.Injective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) φ x) := by
  rw [← φ.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (φ.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- The ends of a cobordism can be renumbered. -/
theorem exists_cobordism_reindexed {n₀ n₁ m₀ m₁ : ℕ} {L₀ : Knot.Link 𝓘(ℝ, E3) E3 n₀}
    {L₁ : Knot.Link 𝓘(ℝ, E3) E3 n₁} {K₀ : Knot.Link 𝓘(ℝ, E3) E3 m₀}
    {K₁ : Knot.Link 𝓘(ℝ, E3) E3 m₁} (S : Knot.LinkCobordism L₀ L₁) (e₀ : Fin m₀ ≃ Fin n₀)
    (h₀ : ∀ i s, K₀ i s = L₀ (e₀ i) s) (e₁ : Fin m₁ ≃ Fin n₁)
    (h₁ : ∀ i s, K₁ i s = L₁ (e₁ i) s) :
    ∃ S' : Knot.LinkCobordism K₀ K₁, S'.carrier = S.carrier := by
  have hcar : ∀ {a b : ℕ} (K : Knot.Link 𝓘(ℝ, E3) E3 a) (L : Knot.Link 𝓘(ℝ, E3) E3 b)
      (e : Fin a ≃ Fin b), (∀ i s, K i s = L (e i) s) → K.carrier = L.carrier := by
    intro a b K L e h
    ext x
    simp only [Knot.Link.carrier, mem_iUnion, mem_range, h]
    exact e.exists_congr_left.trans (by simp)
  refine ⟨⟨S.carrier, S.coframe, S.exists_chart', S.isCompact', ?_, ?_⟩, rfl⟩
  · obtain ⟨ε, hε, h⟩ := S.bottom'
    refine ⟨ε, hε, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · rw [hcar K₀ L₀ e₀ h₀]
      exact (h t ht).1 x
    · rw [show K₀ i = L₀ (e₀ i) from funext (h₀ i)]
      exact (h t ht).2 _ _
  · obtain ⟨ε, hε, h⟩ := S.top'
    refine ⟨ε, hε, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · rw [hcar K₁ L₁ e₁ h₁]
      exact (h t ht).1 x
    · rw [show K₁ i = L₁ (e₁ i) from funext (h₁ i)]
      exact (h t ht).2 _ _

/-! ### The death -/

/-- **The first of several round circles side by side dies**, and the others stay. -/
theorem exists_circleDeath {m : ℕ} {X Y : Σ P : Diagram.PD, P.Orientation} (F : Knot.Frame X)
    (G : Knot.Frame Y) (hn : F.n = m + 1) (c : Fin F.n → E3) (σ : Fin F.n → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hc : ∀ i j, i ≠ j → 4 * ρ ≤ |c i 0 - c j 0|)
    (hlink : ∀ i s, F.link i s = roundCircle (c i) ρ (σ i) s) (e : Fin G.n ≃ Fin m)
    (hG : ∀ i s, G.link i s = F.link ((finCongr hn).symm (e i).succ) s) :
    ∃ (k : Fin F.n) (R : Knot.Link 𝓘(ℝ, E3) E3 m) (D : Knot.LinkCobordism F.link G.link)
      (s : Knot.MovieStep X Y),
      (∀ j t, discPlacement (c k) hρ (hσ k) (R j t) = F.link ((finCongr hn).symm j.succ) t) ∧
      (∀ x ∈ R.carrier, 4 < x 0 ^ 2 + x 1 ^ 2) ∧
      (∀ x t, (x, t) ∈ D.carrier ↔
        ((discPlacement (c k) hρ (hσ k)).symm x, t) ∈ deathCarrier R) ∧
      s.kind = .death ∧ Knot.IsDeathStep F G D s := by
  let k : Fin F.n := (finCongr hn).symm 0
  let emb : Fin m ↪ Fin F.n := (Fin.succEmb m).trans (finCongr hn).symm.toEmbedding
  have hne : ∀ j, emb j ≠ k := fun j h => Fin.succ_ne_zero j ((finCongr hn).symm.injective h)
  -- the others, seen in the coordinates of the disc that dies
  let φ := discPlacement (c k) hρ (hσ k)
  let R : Knot.Link 𝓘(ℝ, E3) E3 m := (F.link.sublink emb).map φ.symm φ.symm.contMDiff
    φ.symm.injective (mfderiv_diffeomorph_injective φ.symm)
  have hR : ∀ x ∈ R.carrier, 4 < x 0 ^ 2 + x 1 ^ 2 := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨s, rfl⟩ := hj
    show 4 < φ.symm (F.link (emb j) s) 0 ^ 2 + φ.symm (F.link (emb j) s) 1 ^ 2
    rw [hlink, discPlacement_symm_apply, roundCircle]
    simp [cos_sign_mul (hσ _), sin_sign_mul (hσ _)]
    have h3 : 3 ≤ |ρ⁻¹ * (c (emb j) 0 + ρ * cos s - c k 0)| := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hρ), ← div_eq_inv_mul, le_div_iff₀ hρ]
      have h1 := hc _ _ (hne j)
      have h2 : |ρ * cos s| ≤ ρ := by
        rw [abs_mul, abs_of_pos hρ]
        exact mul_le_of_le_one_right hρ.le (abs_cos_le_one s)
      have := abs_sub_abs_le_abs_sub (c (emb j) 0 - c k 0) (-(ρ * cos s))
      rw [abs_neg, show c (emb j) 0 - c k 0 - -(ρ * cos s) = c (emb j) 0 + ρ * cos s - c k 0 by
        ring] at this
      linarith
    have h9 := pow_le_pow_left₀ (by norm_num) h3 2
    rw [sq_abs] at h9
    nlinarith [sq_nonneg (σ k * (ρ⁻¹ * (c (emb j) 1 + ρ * (σ (emb j) * sin s) - c k 1)))]
  obtain ⟨h, h', T, hT⟩ := exists_deathCobordism hR
  let P₀ := (Knot.unknot.append R h).map φ φ.contMDiff φ.injective (mfderiv_diffeomorph_injective φ)
  let P₁ := ((Knot.unlink 0).append R h').map φ φ.contMDiff φ.injective
    (mfderiv_diffeomorph_injective φ)
  obtain ⟨S, hS⟩ := T.exists_spaceMap φ (L₀' := P₀) (L₁' := P₁) (fun _ _ => rfl) fun _ _ => rfl
  have hφR : ∀ j s, φ (R j s) = F.link (emb j) s := fun j s => φ.apply_symm_apply _
  let e₀ : Fin F.n ≃ Fin (1 + m) := (finCongr hn).trans (finCongr (Nat.add_comm m 1))
  let e₁ : Fin G.n ≃ Fin (0 + m) := e.trans (finCongr (Nat.zero_add m).symm)
  have h₀ : ∀ i s, F.link i s = P₀ (e₀ i) s := by
    intro i s
    obtain ⟨i, rfl⟩ := (finCongr hn).symm.surjective i
    induction i using Fin.cases with
    | zero =>
      have e' : e₀ k = Fin.castAdd m (0 : Fin 1) := Fin.ext (by simp [e₀, k])
      show F.link k s = P₀ (e₀ k) s
      rw [e', hlink, ← discPlacement_unknot _ hρ (hσ k) s]
      simp [P₀, φ]
    | succ j =>
      have e' : e₀ (emb j) = Fin.natAdd 1 j := Fin.ext (by simp [e₀, emb, add_comm])
      show F.link (emb j) s = P₀ (e₀ (emb j)) s
      rw [e', ← hφR j s]
      simp [P₀]
  have h₁ : ∀ i s, G.link i s = P₁ (e₁ i) s := by
    intro i s
    have e' : e₁ i = Fin.natAdd 0 (e i) := Fin.ext (by simp [e₁])
    rw [hG, e']
    exact (hφR (e i) s).symm.trans (congrArg φ (Knot.Link.append_natAdd _ R h' (e i) s).symm)
  obtain ⟨D, hD⟩ := exists_cobordism_reindexed S e₀ h₀ e₁ h₁
  have hDmem : ∀ x t, (x, t) ∈ D.carrier ↔ (φ.symm x, t) ∈ deathCarrier R := by
    intro x t
    rw [hD, hS, hT]
    refine ⟨?_, fun h => ⟨_, h, by simp⟩⟩
    rintro ⟨⟨y, τ⟩, hy, hxy⟩
    rw [Knot.spaceProd_apply, Prod.mk.injEq] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    simpa using hy
  refine ⟨k, R, D, (.death, fun d d' => F.dartPoint d = G.dartPoint d' ∧
      SameRay ℝ (F.dartDir d) (G.dartDir d'),
    fun j j' => range (F.diagram (F.loop j)) = range (G.diagram (G.loop j')),
    fun j d' => (range (F.diagram (F.loop j)) ∩ G.strand d').Nonempty,
    fun d j' => (F.strand d ∩ range (G.diagram (G.loop j'))).Nonempty), hφR, hR, hDmem, rfl,
    isDeathStep_of_place hR φ (planeSign (hσ k)) (c := Diagram.vertProj (c k)) (z₀ := c k 2)
      hρ hρ.ne' (fun x => ?_) (fun x => ?_) (fun x => ?_) hDmem
      ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩⟩
  · rw [discPlacement_apply]
    ext i
    fin_cases i <;> simp [Diagram.vertProj, planeSign]
  · rw [discPlacement_apply]
    simp [add_comm]
  · simp only [Knot.Link.carrier, mem_union, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, t, rfl⟩
      obtain ⟨i, rfl⟩ := (finCongr hn).symm.surjective i
      induction i using Fin.cases with
      | zero =>
        exact Or.inl ⟨0, t, (φ.symm_apply_apply _).symm.trans (congrArg φ.symm
          ((discPlacement_unknot _ hρ (hσ k) t).trans (hlink k t).symm))⟩
      | succ j => exact Or.inr ⟨j, t, rfl⟩
    · rintro (⟨i, t, ht⟩ | ⟨j, t, ht⟩)
      · refine ⟨k, t, ?_⟩
        rw [hlink, ← discPlacement_unknot _ hρ (hσ k) t, ← Subsingleton.elim i 0, ht,
          φ.apply_symm_apply]
      · exact ⟨emb j, t, φ.symm.injective ht⟩

end FarFloer.HaydenSundberg

end
