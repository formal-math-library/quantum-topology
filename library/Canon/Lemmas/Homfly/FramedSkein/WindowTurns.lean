/-
Full turns of a framing along a window in the framed HOMFLYPT skein.
-/
import Canon.Lemmas.Homfly.FramedSkein.Kink
import Canon.Lemmas.Skein.WindowChart

/-!
# Turns of a framing along a window

Two bands with one core which agree outside a window, and inside it have normal vectors differing
by an angle growing from `0` to `k` full turns, have classes differing by `a ^ k` in the framed
HOMFLYPT skein, `a` a unit: the second is joined by germs to the surgery of a straight strip by a
strip with `k` turns, and this is `k` twists of the framing.

## Main results

* `Homfly.FramedSkein.mk_surgery_turnAngle`: surgery by `k` turns multiplies by `a ^ k`.
* `Homfly.FramedSkein.ofClass_windowBand_eq_zpow`: the comparison along a window.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Homfly.FramedSkein

open Skein Skein.StripSurgery Skein.AxisWindow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {R : Type*} [CommRing R] {n : ℕ}

/-- The element of the skein given by a class of links. -/
def ofClass (o : Manifold.Orientation I M) (a z δ : R) (L : OrientedLinkClass I M) :
    FramedSkein o a z δ :=
  Submodule.Quotient.mk (Finsupp.single L 1)

variable {o : Manifold.Orientation I M}

theorem mk_eq_ofClass (a z δ : R) {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    mk o a z δ b hb = ofClass o a z δ (OrientedLinkClass.mk b hb) :=
  rfl

/-- An equation between classes as a membership in the relations. -/
theorem single_sub_mem_span {a z δ r : R} {L L' : OrientedLinkClass I M}
    (h : ofClass o a z δ L' = r • ofClass o a z δ L) (x : R) :
    Finsupp.single L' x - Finsupp.single L (x * r) ∈
      Submodule.span R (framedRelators o a z δ) := by
  have e1 : x • Finsupp.single L' (1 : R) = Finsupp.single L' x := by simp
  have e2 : (x * r) • Finsupp.single L (1 : R) = Finsupp.single L (x * r) := by simp
  rw [← Submodule.Quotient.eq, ← e1, ← e2, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul,
    mul_smul]
  exact congrArg (x • ·) h

section Turns

variable [T2Space M] {b : Fin n → ℝ × ℝ → M} {φ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n}
  {t₀ c e : ℝ}

/-- Surgery by the strip with `k` turns multiplies the class by `a ^ k`. -/
theorem mk_surgery_turnAngle (h : IsWide I o b φ i₀ t₀ c e) (a : Rˣ) (z δ : R) (k : ℤ) :
    mk o (a : R) z δ (surgery b φ i₀ t₀ c e (angleStrip (turnAngle k)) Fin.elim0)
        (isBandFamily_surgery h (isStripOn_turnAngle k Fin.elim0)) =
      ((a ^ k : Rˣ) : R) • mk o (a : R) z δ b h.isBandFamily := by
  set ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := Fin.elim0
  have hstep : ∀ j : ℤ,
      mk o (a : R) z δ (surgery b φ i₀ t₀ c e (angleStrip (turnAngle (j + 1))) ℓ)
          (isBandFamily_surgery h (isStripOn_turnAngle (j + 1) ℓ)) =
        (a : R) • mk o (a : R) z δ (surgery b φ i₀ t₀ c e (angleStrip (turnAngle j)) ℓ)
          (isBandFamily_surgery h (isStripOn_turnAngle j ℓ)) := by
    intro j
    have hiso : StripIsotopic (angleStrip (turnAngle (j + 1))) ℓ
        (angleStrip (turnAngleSucc j)) ℓ :=
      stripIsotopic_angleStrip (k := j + 1) (contDiff_turnAngle (j + 1)) (contDiff_turnAngleSucc j)
        (fun _ ht => turnAngle_of_le (j + 1) ht)
        (fun _ ht => turnAngle_of_nonneg (j + 1) (by linarith))
        (fun t ht => by rw [turnAngleSucc_of_le j (by linarith), turnAngle_of_le j ht])
        (fun _ ht => turnAngleSucc_of_ge j (by linarith)) ℓ
    obtain ⟨hupd, hat⟩ := isFramingTwistAt_surgery_turnAngle h j
    have key := mk_twist (o := o) (a := (a : R)) (z := z) (δ := δ) hat.1 hat.2.1 hat
    simp only [hupd] at key
    rw [← key]
    exact mk_congr _ _ _ _ (isotopic_surgery_bands h hiso (isStripOn_turnAngle (j + 1) ℓ)
      (isStripOn_turnAngleSucc j ℓ))
  induction k using Int.induction_on with
  | zero =>
    rw [zpow_zero, Units.val_one, one_smul]
    exact mk_congr _ _ _ _ (mk_surgery_flat h)
  | succ i ih => rw [hstep, ih, zpow_add_one, Units.val_mul, smul_smul, mul_comm]
  | pred i ih =>
    have h1 := hstep (-(i : ℤ) - 1)
    simp only [sub_add_cancel] at h1
    rw [ih] at h1
    rw [← one_smul R (mk o (a : R) z δ (surgery b φ i₀ t₀ c e _ ℓ) _), ← Units.inv_mul a,
      mul_smul, ← h1, smul_smul, zpow_sub_one, Units.val_mul, mul_comm]

end Turns

/-- The lift of the straight band of a window. -/
private theorem axisNormal_flat {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) {N : ℝ → ℝ × ℝ}
    (hN : ContDiff ℝ ∞ N) (x : ℝ) :
    axisNormal (fun p : ℝ × ℝ => straightTube κ N !₂[p.1, p.2, 0]) x = N x := by
  have hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => straightTube κ N !₂[p.1, p.2, 0] := by
    refine (contDiff_straightTube hκ hN).comp ?_
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · exact contDiff_fst
    · exact contDiff_snd
    · exact contDiff_const
  have h1 := hasDerivAt_transverse hF x
  have h2 := (hasDerivAt_id' (0 : ℝ)).smul_const
    (!₂[0, (N x).1, (N x).2] : EuclideanSpace ℝ (Fin 3)) |>.const_add
      (!₂[κ x, 0, 0] : EuclideanSpace ℝ (Fin 3))
  have e := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => by
    simp only [straightTube_plane]
    ext k
    fin_cases k <;> simp))
  refine Prod.ext ?_ ?_
  · simpa [axisNormal] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
  · simpa [axisNormal] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e

private theorem contDiff_turnDefect {θ : ℝ × ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {N : ℝ → ℝ × ℝ}
    (hN : ContDiff ℝ ∞ N) : ContDiff ℝ ∞ fun p => turnVec (θ p) (N p.2) - N p.2 := by
  have hNp : ContDiff ℝ ∞ fun p : ℝ × ℝ => N p.2 := hN.comp contDiff_snd
  exact ((((Real.contDiff_cos.comp hθ).mul hNp.fst).sub
    ((Real.contDiff_sin.comp hθ).mul hNp.snd)).prodMk
    (((Real.contDiff_sin.comp hθ).mul hNp.fst).add
      ((Real.contDiff_cos.comp hθ).mul hNp.snd))).sub hNp

private theorem contDiff_shiftNormal_family {G : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hG : ContDiff ℝ ∞ G) {δ : ℝ × ℝ → ℝ × ℝ} (hδ : ContDiff ℝ ∞ δ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      shiftNormal (fun p => G (q.1, p)) (fun x => δ (q.1, x)) q.2 := by
  have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => δ (q.1, q.2.1) :=
    hδ.comp (contDiff_fst.prodMk contDiff_snd.fst)
  refine hG.add (contDiff_snd.snd.smul ?_)
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact contDiff_const
  · exact hd.fst
  · exact hd.snd

/-- **Turns of a framing along a window.**  Let the band `h i₀` be lifted over `|x| < l` by `G`
along the first axis with normal part without zeros, and let `G'` be a lift which is `G` for
`r ≤ |x| < l` and whose normal part is that of `G` turned by the angle `θ`, up to positive
factors, `θ` going from `0` to `k` full turns.  Then the band changed to `G'` has `a ^ k` times
the class of the band. -/
theorem ofClass_windowBand_eq_zpow [T2Space M] (a : Rˣ) (z δ : R) {h : Fin n → ℝ × ℝ → M}
    (hh : IsBandGerm I h) {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ) (hψi : Function.Injective ψ)
    (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ) {i₀ : Fin n} {m r l : ℝ}
    (hr : 0 < r) (hrl : r < l) (hl : l ≤ 1 / 2) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hκ' : ∀ x, |x| < l → 0 < deriv κ x) {G G' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hG : ContDiff ℝ ∞ G) (haxis : ∀ x, |x| < l → G (x, 0) = !₂[κ x, 0, 0])
    (hN : ∀ x, |x| < l → axisNormal G x ≠ 0)
    (hlift : ∀ x, |x| < l → ∀ s, ψ (G (x, s)) = h i₀ (m + x, s))
    (hG' : ContDiff ℝ ∞ G') (haxis' : ∀ x, |x| < l → G' (x, 0) = !₂[κ x, 0, 0])
    (hagree : ∀ x, r ≤ |x| → |x| < l → ∀ s, G' (x, s) = G (x, s)) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {k : ℤ} (h0 : ∀ x, x ≤ -r → θ x = 0)
    (h1 : ∀ x, r ≤ x → θ x = k * (2 * Real.pi))
    (hturn : ∀ x, |x| ≤ r → ∃ μ : ℝ, 0 < μ ∧
      axisNormal G' x = μ • turnVec (θ x) (axisNormal G x))
    (h' : IsBandGerm I (windowBand h i₀ m r ψ G')) :
    ofClass o (a : R) z δ h'.linkClass =
      ((a ^ k : Rˣ) : R) • ofClass o (a : R) z δ hh.linkClass := by
  have hball : IsOrientedBall o ψ := ⟨hψ, hψo, hψi.injOn⟩
  set N : ℝ → ℝ × ℝ := axisNormal G
  have hNs : ContDiff ℝ ∞ N := contDiff_axisNormal hG
  have hcore : ∀ x, |x| < l → ψ !₂[κ x, 0, 0] = h i₀ (m + x, 0) := fun x hx => by
    rw [← haxis x hx, hlift x hx]
  -- the angles
  set c : ℝ := r / 4 with hc
  have hc0 : 0 < c := by positivity
  set θk : ℝ → ℝ := fun x => turnAngle k (x / c) with hθk
  have hθks : ContDiff ℝ ∞ θk := (contDiff_turnAngle k).comp (contDiff_id.div_const c)
  have hends : ∀ u x, r ≤ |x| →
      turnVec ((1 - u) * θ x + u * θk x) (N x) - N x = 0 := by
    intro u x hx
    rcases le_abs'.1 hx with hx' | hx'
    · rw [h0 x hx', show θk x = 0 from turnAngle_of_le k (by
        rw [div_le_iff₀ hc0, hc]; linarith)]
      simp [turnVec_zero]
    · rw [h1 x hx', show θk x = k * (2 * Real.pi) from turnAngle_of_nonneg k (by
        have : 0 < x := hr.trans_le hx'
        positivity), ← add_mul, sub_add_cancel, one_mul]
      simp [turnVec_int_mul_two_pi]
  have hmix : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * θ p.2 + p.1 * θk p.2 :=
    ((contDiff_const.sub contDiff_fst).mul (hθ.comp contDiff_snd)).add
      (contDiff_fst.mul (hθks.comp contDiff_snd))
  set Δ : ℝ × ℝ → ℝ × ℝ := fun p =>
    turnVec ((1 - p.1) * θ p.2 + p.1 * θk p.2) (N p.2) - N p.2
  have hΔ : ContDiff ℝ ∞ Δ := contDiff_turnDefect hmix hNs
  have hΔu : ∀ u, ContDiff ℝ ∞ fun x => Δ (u, x) := fun u =>
    hΔ.comp (contDiff_const.prodMk contDiff_id)
  -- the straight lift
  obtain ⟨ρ, hρ, hρ1, hρ0⟩ := exists_contDiff_bump_Icc (p₁ := -r) (q₁ := -(7 * r / 8))
    (q₂ := 7 * r / 8) (p₂ := r) (by linarith) (by linarith)
  set F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => straightTube κ N !₂[p.1, p.2, 0]
  have hF : ContDiff ℝ ∞ F := by
    refine (contDiff_straightTube hκ hNs).comp ?_
    rw [contDiff_euclidean]
    intro j
    fin_cases j
    · exact contDiff_fst
    · exact contDiff_snd
    · exact contDiff_const
  set P : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun u p =>
    G p + (u * ρ p.1) • (F p - G p)
  have hP : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => P q.1 q.2 :=
    (hG.comp contDiff_snd).add ((contDiff_fst.mul (hρ.comp contDiff_snd.fst)).smul
      ((hF.comp contDiff_snd).sub (hG.comp contDiff_snd)))
  have hPu : ∀ u, ContDiff ℝ ∞ (P u) := fun u =>
    hP.comp ((contDiff_const (c := u)).prodMk contDiff_id)
  have hPaxis : ∀ u x, |x| < l → P u (x, 0) = !₂[κ x, 0, 0] := fun u x hx => by
    have e : F (x, 0) = !₂[κ x, 0, 0] := by simp [F, straightTube_plane]
    simp [P, haxis x hx, e]
  have hPagree : ∀ u x, r ≤ |x| → ∀ s, P u (x, s) = G (x, s) := fun u x hx s => by
    have : ρ x = 0 := hρ0 x fun hx' => absurd (abs_lt.2 hx') (not_lt.2 hx)
    simp [P, this]
  have hPN : ∀ u x, axisNormal (P u) x = N x := fun u x => by
    have e := axisNormal_add_smul_sub hG hF (contDiff_const.mul hρ : ContDiff ℝ ∞ fun y => u * ρ y) x
    rw [axisNormal_flat hκ hNs, sub_self, smul_zero, add_zero] at e
    exact e
  -- families and their germs
  have germ : ∀ Γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ Γ →
      (∀ x, |x| < l → Γ (x, 0) = !₂[κ x, 0, 0]) →
      (∀ x, r ≤ |x| → |x| < l → ∀ s, Γ (x, s) = G (x, s)) →
      (∀ x, |x| ≤ r → axisNormal Γ x ≠ 0) → IsBandGerm I (windowBand h i₀ m r ψ Γ) :=
    fun Γ hΓ hax hag hne => isBandGerm_windowBand hh hball hrl hl hΓ
      (fun x h1 h2 s => by rw [hag x h1 h2, hlift x h2])
      (fun x hx => by rw [hax x (hx.trans_lt hrl), hcore x (hx.trans_lt hrl)])
      fun x hx => injective_fderiv_of_axis hΓ hκ (hx.trans_lt hrl) hax
        (hκ' x (hx.trans_lt hrl)).ne' (hne x hx)
  have join : ∀ (Γ : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
      (hΓ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Γ q.1 q.2)
      (hax : ∀ u x, |x| < l → Γ u (x, 0) = !₂[κ x, 0, 0])
      (hag : ∀ u x, r ≤ |x| → |x| < l → ∀ s, Γ u (x, s) = G (x, s))
      (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, |x| ≤ r → axisNormal (Γ u) x ≠ 0)
      {b₀ b₁ : Fin n → ℝ × ℝ → M} (g0 : IsBandGerm I b₀) (g1 : IsBandGerm I b₁),
      windowBand h i₀ m r ψ (Γ 0) = b₀ → windowBand h i₀ m r ψ (Γ 1) = b₁ →
      g0.linkClass = g1.linkClass := by
    intro Γ hΓ hax hag hne b₀ b₁ g0 g1 e0 e1
    subst e0 e1
    exact linkClass_windowBand_eq hh hball hrl hl hκ hκ' hcore hΓ hax
      (fun u x h1 h2 s => by rw [hag u x h1 h2, hlift x h2]) hne g0 g1
  have hNne : ∀ x, |x| ≤ r → N x ≠ 0 := fun x hx => hN x (hx.trans_lt hrl)
  have turn_ne : ∀ u x, |x| ≤ r → N x + Δ (u, x) ≠ 0 := fun u x hx => by
    simp only [Δ, add_sub_cancel]
    exact turnVec_ne_zero _ (hNne x hx)
  -- the middle germs
  have gθ : IsBandGerm I (windowBand h i₀ m r ψ (shiftNormal G fun x => Δ (0, x))) :=
    germ _ (contDiff_shiftNormal hG (hΔu 0))
      (fun x hx => by rw [shiftNormal_axis, haxis x hx])
      (fun x h1 _ s => shiftNormal_of_eq_zero (δ := fun y => Δ (0, y)) G (hends 0 x h1) s)
      fun x hx => by rw [axisNormal_shiftNormal hG (hΔu 0)]; exact turn_ne 0 x hx
  have gk : IsBandGerm I (windowBand h i₀ m r ψ (shiftNormal G fun x => Δ (1, x))) :=
    germ _ (contDiff_shiftNormal hG (hΔu 1))
      (fun x hx => by rw [shiftNormal_axis, haxis x hx])
      (fun x h1 _ s => shiftNormal_of_eq_zero (δ := fun y => Δ (1, y)) G (hends 1 x h1) s)
      fun x hx => by rw [axisNormal_shiftNormal hG (hΔu 1)]; exact turn_ne 1 x hx
  have gB : IsBandGerm I (windowBand h i₀ m r ψ (shiftNormal (P 1) fun x => Δ (1, x))) :=
    germ _ (contDiff_shiftNormal (hPu 1) (hΔu 1))
      (fun x hx => by rw [shiftNormal_axis, hPaxis 1 x hx])
      (fun x h1 _ s => by
        rw [shiftNormal_of_eq_zero (δ := fun y => Δ (1, y)) (P 1) (hends 1 x h1),
          hPagree 1 x h1])
      fun x hx => by rw [axisNormal_shiftNormal (hPu 1) (hΔu 1), hPN]; exact turn_ne 1 x hx
  have g₀ : IsBandGerm I (windowBand h i₀ m r ψ (P 1)) :=
    germ _ (hPu 1) (hPaxis 1) (fun x h1 _ => hPagree 1 x h1) fun x hx => by
      rw [hPN]; exact hNne x hx
  -- from `G'` to the turned straight band
  have eA : gθ.linkClass = h'.linkClass := by
    set A := shiftNormal G fun x => Δ (0, x)
    refine join (fun u p => A p + u • (G' p - A p)) ?_ ?_ ?_ ?_ gθ h' ?_ ?_
    · have hA : ContDiff ℝ ∞ A := contDiff_shiftNormal hG (hΔu 0)
      exact (hA.comp contDiff_snd).add (contDiff_fst.smul
        ((hG'.comp contDiff_snd).sub (hA.comp contDiff_snd)))
    · intro u x hx
      simp [A, shiftNormal_axis, haxis x hx, haxis' x hx]
    · intro u x h1 h2 s
      have e : A (x, s) = G (x, s) :=
        shiftNormal_of_eq_zero (δ := fun y => Δ (0, y)) G (hends 0 x h1) s
      simp [e, hagree x h1 h2 s]
    · intro u hu x hx
      obtain ⟨μ, hμ, hμe⟩ := hturn x hx
      rw [axisNormal_add_smul_sub (contDiff_shiftNormal hG (hΔu 0)) hG'
        (contDiff_const : ContDiff ℝ ∞ fun _ => u), axisNormal_shiftNormal hG (hΔu 0), hμe]
      simp only [Δ, sub_zero, one_mul, zero_mul, add_zero, N, add_sub_cancel]
      rw [show turnVec (θ x) (axisNormal G x) + u • (μ • turnVec (θ x) (axisNormal G x) -
          turnVec (θ x) (axisNormal G x)) =
          (1 - u + u * μ) • turnVec (θ x) (axisNormal G x) by module]
      refine smul_ne_zero (ne_of_gt ?_) (turnVec_ne_zero _ (hNne x hx))
      rcases hu.1.eq_or_lt with h | h
      · rw [← h]
        norm_num
      · have := mul_pos h hμ
        linarith [hu.2]
    · simp
    · simp
  have eB : gθ.linkClass = gk.linkClass :=
    join (fun u => shiftNormal G fun x => Δ (u, x))
      (contDiff_shiftNormal_family (G := fun q => G q.2) (hG.comp contDiff_snd) hΔ)
      (fun u x hx => by rw [shiftNormal_axis, haxis x hx])
      (fun u x h1 _ s => shiftNormal_of_eq_zero (δ := fun y => Δ (u, y)) G (hends u x h1) s)
      (fun u _ x hx => by rw [axisNormal_shiftNormal hG (hΔu u)]; exact turn_ne u x hx)
      gθ gk rfl rfl
  have eC : gk.linkClass = gB.linkClass :=
    join (fun u => shiftNormal (P u) fun x => Δ (1, x))
      (contDiff_shiftNormal_family (G := fun q => P q.1 q.2) hP
        (δ := fun p => Δ (1, p.2)) (hΔ.comp (contDiff_const.prodMk contDiff_snd)))
      (fun u x hx => by rw [shiftNormal_axis, hPaxis u x hx])
      (fun u x h1 _ s => by
        rw [shiftNormal_of_eq_zero (δ := fun y => Δ (1, y)) (P u) (hends 1 x h1),
          hPagree u x h1])
      (fun u _ x hx => by
        rw [axisNormal_shiftNormal (hPu u) (hΔu 1), hPN]; exact turn_ne 1 x hx)
      gk gB (by simp [P]) rfl
  have e₀ : hh.linkClass = g₀.linkClass :=
    join P hP hPaxis (fun u x h1 _ => hPagree u x h1)
      (fun u _ x hx => by rw [hPN]; exact hNne x hx) hh g₀
      (windowBand_self hh fun x hx s => by simp [P, hlift x (hx.trans_lt hrl) s]) rfl
  -- the straight band
  set b₀ := windowBand h i₀ m r ψ (P 1) with hb₀
  have hflat : ∀ x, |x| < 7 * r / 8 → ∀ s,
      b₀ i₀ (m + x, s) = ψ (straightTube κ N !₂[x, s, 0]) := by
    intro x hx s
    have hco : coord m 1 (m + x) = x := by
      have := coord_apply one_ne_zero m (t := x) (by rw [one_mul]; linarith) 0
      simpa using this
    rw [hb₀, windowBand_of_lt hh (fun y h1 h2 s => by rw [hPagree 1 y h1, hlift y h2])
      (by rw [hco]; linarith), hco]
    simp [P, F, hρ1 x (abs_le.1 hx.le)]
  obtain ⟨w, hw, φ, hwide, hφ⟩ := exists_isWide_straight g₀ hψ hψi hψo hc0 (l := 7 * r / 8)
    (by rw [hc]; linarith) (by linarith) hκ (fun x hx => hκ' x (by linarith)) hNs
    (fun x hx => hN x (by linarith)) hflat
  set B := windowBand h i₀ m r ψ (shiftNormal (P 1) fun x => Δ (1, x)) with hB
  set f : ℝ → ℝ := fun s => w * clamp s
  have hS : ∀ (i : Fin n) (p : ℝ × ℝ),
      surgery (thinBand w b₀) φ i₀ m c 1 (angleStrip (turnAngle k)) Fin.elim0 (Fin.castAdd 0 i) p =
        B i (p.1, f p.2) := by
    intro i p
    rw [surgery_castAdd]
    by_cases hi : i = i₀ ∧ |coord m c p.1| ≤ 9 / 4
    · obtain ⟨rfl, hp⟩ := hi
      rw [StripSurgery.strip, if_pos ⟨rfl, hp⟩]
      have hxc : coord m c p.1 = coord m 1 p.1 / c := coord_eq_div m c p.1
      have hx : |coord m 1 p.1| ≤ 9 / 4 * c := by
        rw [hxc, abs_div, abs_of_pos hc0, div_le_iff₀ hc0] at hp
        exact hp
      have hxr : |coord m 1 p.1| ≤ r := by linarith
      have hρx : ρ (coord m 1 p.1) = 1 := hρ1 _ (abs_le.1 (by linarith))
      have hmem : angleStrip (turnAngle k) (coord m c p.1, 1 * clamp p.2) ∈ standardBall := by
        have h4 : |1 * clamp p.2 / 4| ≤ 1 := by
          rw [one_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [abs_clamp_le p.2]
        intro j
        fin_cases j
        · simpa [angleStrip] using hp.trans (by norm_num)
        · simp only [angleStrip, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [abs_mul]
          exact (mul_le_mul h4 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans
            (by norm_num)
        · simp only [angleStrip, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons]
          rw [abs_mul]
          exact (mul_le_mul h4 (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans
            (by norm_num)
      rw [hφ _ hmem, hB, windowBand, if_pos ⟨rfl, hxr⟩]
      congr 1
      have e : (!₂[c * angleStrip (turnAngle k) (coord m c p.1, 1 * clamp p.2) 0,
          4 * w * angleStrip (turnAngle k) (coord m c p.1, 1 * clamp p.2) 1,
          4 * w * angleStrip (turnAngle k) (coord m c p.1, 1 * clamp p.2) 2] :
            EuclideanSpace ℝ (Fin 3)) =
          !₂[coord m 1 p.1, f p.2 * Real.cos (θk (coord m 1 p.1)), f p.2 * Real.sin (θk (coord m 1 p.1))] := by
        simp only [angleStrip, hxc, hθk, f]
        ext j
        fin_cases j
        · simp
          field_simp
        · simp
          ring
        · simp
          ring
      rw [e, straightTube_turn]
      simp only [shiftNormal, P, F, hρx, one_mul, one_smul, straightTube_plane, Δ, sub_self,
        zero_mul, zero_add]
      ext j
      fin_cases j <;> simp <;> ring
    · rw [StripSurgery.strip, if_neg hi, thinBand_apply, hb₀, hB]
      by_cases hc' : i = i₀ ∧ |coord m 1 p.1| ≤ r
      · rw [windowBand, windowBand, if_pos hc', if_pos hc']
        congr 1
        refine (shiftNormal_of_eq_zero (δ := fun y => Δ (1, y)) (P 1) ?_ _).symm
        have h94 : 9 / 4 < |coord m c p.1| := not_le.1 fun hle => hi ⟨hc'.1, hle⟩
        rw [coord_eq_div] at h94
        have hcos : turnVec (θk (coord m 1 p.1)) (N (coord m 1 p.1)) = N (coord m 1 p.1) := by
          rcases lt_abs.1 h94 with hh' | hh'
          · rw [hθk]
            simp only
            rw [turnAngle_of_nonneg k (by linarith), turnVec_int_mul_two_pi]
          · rw [hθk]
            simp only
            rw [turnAngle_of_le k (by linarith), turnVec_zero]
        simp [Δ, hcos]
      · rw [windowBand, windowBand, if_neg hc', if_neg hc']
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul contDiff_clamp
  have hf0 : f 0 = 0 := by simp [f, clamp_of_abs_le (show |(0 : ℝ)| ≤ 3 / 2 by norm_num)]
  have hf1 : 0 < deriv f 0 := by
    have hev : f =ᶠ[𝓝 0] fun s => w * s := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
        (show |(0 : ℝ)| < 3 / 2 by norm_num)] with s hs
      simp only [f, clamp_of_abs_le (le_of_lt hs)]
    rw [hev.deriv_eq]
    simpa using hw
  have hfam : IsBandFamily I fun i (p : ℝ × ℝ) => B i (p.1, f p.2) := by
    have e : (fun (i : Fin (n + 0)) p =>
        surgery (thinBand w b₀) φ i₀ m c 1 (angleStrip (turnAngle k)) Fin.elim0 i p) =
        fun i (p : ℝ × ℝ) => B i (p.1, f p.2) := funext fun i => funext fun p => hS i p
    exact e ▸ isBandFamily_surgery hwide (isStripOn_turnAngle k Fin.elim0)
  have key := mk_surgery_turnAngle hwide a z δ k
  rw [mk_eq_ofClass, mk_eq_ofClass, ← g₀.linkClass_eq_mk_thinBand hw hwide.isBandFamily, ← e₀]
    at key
  rw [← eA, eB, eC, ← key]
  congr 1
  have gW := gB.comp_width hf hf0 hf1.ne'
  rw [← gB.linkClass_comp_width hf hf0 hf1 gW, gW.linkClass_eq_mk hfam]
  refine congrArg (fun L : OrientedLinkClass I M => L) (Quotient.sound ?_).symm
  exact OrientedFramedLink.isotopic_of_eqOn_strip
    (isBandFamily_surgery hwide (isStripOn_turnAngle k Fin.elim0)) hfam
    fun i s t _ => (hS i (s, t)).symm

end Homfly.FramedSkein

end
