/-
A half twist along a chord of a threaded set.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Proofs.AxisBox
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Change
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.ForwardTwist
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Proofs.ChordStrip
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Rotate

/-!
# Half twists along chords

A chord of a threaded set has a twist box in which the set is the real axis.  After an odd number of
half twists in this box the set is threaded with one chord less.

## Main results

* `ContactClass.IsChord.exists_isTwistBox`: the box.
* `ContactClass.IsThreaded.exists_isTwistBox`: the half twist.
-/

open Set Function Filter Topology FarFloer.Contact Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {B : Set M} {π : M → ℂ} {φ : M → ℝ} {Γ : Set M} {c : ℝ → M} {τ : ℝ}

/-- A chord of the phase `τ` is a chord of phase zero for the rotated open book. -/
theorem IsChord.rotate (h : IsChord B π φ Γ c τ) :
    IsChord B (fun x => Complex.exp ((-τ : ℝ) * Complex.I) * π x) (fun x => φ x - τ) Γ c 0 := by
  have hexp : ∀ a : ℝ, Complex.exp ((-τ : ℝ) * Complex.I) * Complex.exp (a * Complex.I) =
      Complex.exp ((a - τ : ℝ) * Complex.I) := fun a => by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hpos : positivePart B π φ Γ ⊆ positivePart B
      (fun x => Complex.exp ((-τ : ℝ) * Complex.I) * π x) (fun x => φ x - τ) Γ := fun x hx =>
    ⟨hx.1, hx.2.1, by dsimp only; rw [hx.2.2, hexp]⟩
  refine ⟨h.mfderiv_ne_zero, h.injOn, h.apply_zero_mem, h.apply_one_mem, fun s hs =>
    ⟨(h.page s hs).1, ?_⟩, fun s hs => ?_, h.phase_eq.mono fun x hx => by rw [hx, sub_self],
    h.subset, ?_⟩
  · rw [(h.page s hs).2, mul_neg, hexp, sub_self]
  · obtain ⟨f, hf, hfd⟩ := h.transverse s hs
    obtain ⟨hg, hgd⟩ := isAcross_bookAngle hf.contMDiffAt hf.eq_zero hf.surjective (-τ)
    refine ⟨_, ⟨hg.contMDiffAt, hg.eq_zero, hg.surjective, hf.eventually_eq.mono fun y hy => ?_⟩,
      fun h0 => hfd ((mul_eq_zero.1 ((hgd _).symm.trans h0)).resolve_left (Complex.exp_ne_zero _))⟩
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_left_comm, ← hy]
  · obtain ⟨η, hη, hsm, hpos', hε⟩ := h.exists_nhds
    exact ⟨η, hη, hsm, fun s hs => hpos (hpos' s hs), hε⟩

variable {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The disc of a tube through a point of the core does not depend on the parameter. -/
theorem tube_apply_eq (T : Knot.Tube L) {i j : Fin n} {t t' : ℝ} (h : L i t = L j t') (w : ℂ) :
    T i (t, w) = T j (t', w) := by
  obtain ⟨rfl, -, k, hk⟩ := T.injective ((T.core i t).trans (h.trans (T.core j t').symm))
  have h1 : T i (t' + k * (2 * Real.pi), w) = T i (t', w) :=
    Periodic.int_mul (f := fun u => T i (u, w)) (fun u => T.periodic i u w) k t'
  rwa [show t' + k * (2 * Real.pi) = t by linarith] at h1

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The twist box about a chord**, in which the set is the real axis. -/
theorem IsChord.exists_isTwistBox (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (h : IsChord L.carrier π φ Γ c τ) {W : Set M} (hW : IsOpen W) (hcW : c '' Icc 0 1 ⊆ W)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (s : M → ℂ) (Φ : ℝ × ℂ → M) (ε : ℝ),
      HalfTwist.IsBookFunction L (fun x => Complex.exp ((-τ : ℝ) * Complex.I) * π x) s ∧
      HalfTwist.IsTwistBox o s Φ ε ∧ ε ≤ ε₀ ∧ Φ '' HalfTwist.box ε ⊆ W ∧
      (∀ p ∈ HalfTwist.box ε, Φ p ∈ Γ ↔ p.1 = 0 ∧ p.2.im = 0) ∧
      c '' Icc 0 1 ⊆ (fun x : ℝ => Φ (0, (x : ℂ))) '' Icc (-1) 1 := by
  obtain ⟨n', L', T, δ, F, hL', hB', hT, hπ, hF, -, hFc, hlong⟩ :=
    h.rotate.exists_strip (isOpenBook_rotate hB (-τ)) hW hcW
  obtain ⟨j₁, t₁, h₁⟩ : ∃ j t, F (1, 0) = L' j t := by
    obtain ⟨j, t, a, k, -, -, -, he⟩ := hF.exists_end_one ()
    refine ⟨j, t, (he 1 ⟨by linarith [hF.pos], le_rfl⟩ 0 ⟨by norm_num, by norm_num⟩).trans ?_⟩
    simpa using T.core j t
  obtain ⟨j₀, t₀, h₀⟩ : ∃ j t, F (0, 0) = L' j t := by
    obtain ⟨j, t, a, k, -, -, -, he⟩ := hF.exists_end_zero ()
    refine ⟨j, t, (he 0 ⟨le_rfl, hF.pos.le⟩ 0 ⟨by norm_num, by norm_num⟩).trans ?_⟩
    simpa using T.core j t
  obtain ⟨hlΓ, hΓl⟩ := hlong j₁ j₀ t₁ t₀ h₁ h₀
  obtain ⟨U, hU, hcU, hUΓ⟩ := eventually_nhdsSet_iff_exists.1 hΓl
  have hFm : ∀ u ∈ Icc (0 : ℝ) 1, F (u, 0) ∈ c '' Icc 0 1 := fun u hu => hFc ▸ ⟨u, hu, rfl⟩
  obtain ⟨s, Φ, ε, i₁, i₀, r₁, r₀, c₁, c₀, hs, hΦ, hε, hΦW, -, -, hr₁, hr₀, -, -, haxis, hcut⟩ :=
    HalfTwist.exists_isTwistBox_of_arc hB' hT hπ hF () (hW.inter hU)
      (fun u hu => ⟨hcW (hFm u hu), hcU (hFm u hu)⟩) hε₀
  have hlarc : HalfTwist.longArc T (fun u => F (u, 0)) i₁ i₀ r₁ r₀ =
      HalfTwist.longArc T (fun u => F (u, 0)) j₁ j₀ t₁ t₀ := by
    rw [HalfTwist.longArc, HalfTwist.longArc,
      funext fun r : ℝ => tube_apply_eq T (hr₁.symm.trans h₁) r,
      funext fun r : ℝ => tube_apply_eq T (hr₀.symm.trans h₀) r]
  refine ⟨s, Φ, ε, ⟨hs.contMDiff, fun x => ?_, hs.surjective, fun x hx => ?_⟩, hΦ, hε,
    fun x hx => (hΦW hx).1, fun p hp => ?_, ?_⟩
  · exact (hs.eq_zero_iff x).trans (Set.ext_iff.1 hL' x)
  · exact hs.eq_mul x fun hx' => hx ((Set.ext_iff.1 hL' x).1 hx')
  · rw [← haxis p hp, hlarc]
    exact ⟨fun hpΓ => hUΓ _ (hΦW ⟨p, hp, rfl⟩).2 hpΓ, fun hpl => hlΓ hpl⟩
  · rw [← hFc]
    rintro _ ⟨u, hu, rfl⟩
    exact hcut u hu

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The angle of the open book is that of its function. -/
theorem bookAngle_eq [IsManifold (𝓡 3) ∞ M] {s : M → ℂ}
    (hs : HalfTwist.IsBookFunction L (fun x => Complex.exp ((-τ : ℝ) * Complex.I) * π x) s)
    (hπ : ∀ x ∈ L.carrier, π x = 0) : bookAngle τ s = π := by
  funext x
  rw [bookAngle]
  by_cases hx : x ∈ L.carrier
  · rw [(hs.eq_zero_iff x).2 hx, zero_div, mul_zero, hπ x hx]
  · have h1 : (‖s x‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h => hx ((hs.eq_zero_iff x).1 h))
    have h2 : Complex.exp (τ * Complex.I) * Complex.exp ((-τ : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      simp
    rw [(div_eq_iff h1).2 ((hs.eq_mul x hx).trans (mul_comm _ _)), ← mul_assoc, h2, one_mul]

omit [T2Space M] [CompactSpace M] in
/-- After an odd number of half twists the real axis of the box at the time `0` lies off the binding
and in one page. -/
theorem bookAngle_twist_eq {s : M → ℂ} {Φ : ℝ × ℂ → M} {ε : ℝ} {m : ℕ} {χ a : ℝ → ℝ}
    (hΦ : HalfTwist.IsTwistBox o s Φ ε) (ha : HalfTwist.IsTwist m ε χ a) (hm : Odd m)
    (ham : a 0 = m * Real.pi) {p : ℝ × ℂ} (hp : p ∈ HalfTwist.box ε) (h : p.1 = 0 ∧ p.2.im = 0)
    (τ : ℝ) : HalfTwist.twist χ a s Φ ε (Φ p) ≠ 0 ∧
      bookAngle τ (HalfTwist.twist χ a s Φ ε) (Φ p) = Complex.exp (τ * Complex.I) := by
  obtain ⟨l, hl, hl'⟩ := ha.exists_twistModel_eq hm ham p.2.re
  rw [show ((0 : ℝ), (p.2.re : ℂ)) = p from Prod.ext h.1.symm (Complex.ext rfl h.2.symm),
    ← hΦ.twist_apply χ a hp] at hl'
  have hl0 : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  refine ⟨fun h0 => hl0 (hl'.symm.trans h0), ?_⟩
  rw [bookAngle, hl', Complex.norm_real, Real.norm_of_nonneg hl.le, div_self hl0, mul_one]

open Classical in
/-- **A half twist along a chord.**  A chord of a threaded set has a twist box in which the set is
the real axis.  After an odd number of half twists the set is threaded through the new open book
with one chord less, and a field that moves it forward can be changed to one that does so for both
open books. -/
theorem IsThreaded.exists_isTwistBox {ι : Type*} {S : Finset ι} {c : ι → ℝ → M} {τ : ι → ℝ}
    {R : Set M} {v : (x : M) → TangentSpace (𝓡 3) x} (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hπ : ∀ x ∈ L.carrier, π x = 0) (hv : IsTurningField L.carrier π v)
    (h : IsThreaded L.carrier π v Γ R φ S c τ) {k : ι} (hk : k ∈ S) {W : Set M} (hW : IsOpen W)
    (hcW : c k '' Icc 0 1 ⊆ W) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (s : M → ℂ) (Φ : ℝ × ℂ → M) (ε : ℝ),
      HalfTwist.IsBookFunction L (fun x => Complex.exp ((-τ k : ℝ) * Complex.I) * π x) s ∧
      HalfTwist.IsTwistBox o s Φ ε ∧ ε ≤ ε₀ ∧ Φ '' HalfTwist.box ε ⊆ W ∧
      (∀ p ∈ HalfTwist.box ε, Φ p ∈ Γ ↔ p.1 = 0 ∧ p.2.im = 0) ∧
      ∀ (m : ℕ) (χ a : ℝ → ℝ), HalfTwist.IsTwist m ε χ a → Odd m → a 0 = m * Real.pi →
        (∀ v₁, IsTurningField {x | HalfTwist.twist χ a s Φ ε x = 0}
          (bookAngle (τ k) (HalfTwist.twist χ a s Φ ε)) v₁ →
          ∃ v', IsTurningField {x | HalfTwist.twist χ a s Φ ε x = 0}
            (bookAngle (τ k) (HalfTwist.twist χ a s Φ ε)) v' ∧
            IsThreaded {x | HalfTwist.twist χ a s Φ ε x = 0}
              (bookAngle (τ k) (HalfTwist.twist χ a s Φ ε)) v' Γ R φ (S.erase k) c τ) ∧
        ∀ N, IsForward o L.carrier π Γ φ N → ∃ N', IsForward o L.carrier π Γ φ N' ∧
          IsForward o {x | HalfTwist.twist χ a s Φ ε x = 0}
            (bookAngle (τ k) (HalfTwist.twist χ a s Φ ε)) Γ φ N' ∧ ∀ x ∉ W, N' x = N x := by
  have hck := h.isChord k hk
  obtain ⟨W₁, hW₁, hcW₁, hW₁h⟩ := h.exists_nhds hv hk
  obtain ⟨U, hU, hcU, hUτ⟩ := eventually_nhdsSet_iff_exists.1 hck.phase_eq
  obtain ⟨s, Φ, ε, hs, hΦ, hε, hΦW, hΓ, hcΦ⟩ := hck.exists_isTwistBox hB
    ((hW.inter hW₁).inter hU) (subset_inter (subset_inter hcW hcW₁) hcU) hε₀
  have hangle := bookAngle_eq hs hπ
  have hzero : {x | s x = 0} = L.carrier := Set.ext hs.eq_zero_iff
  have hcore := HalfTwist.twistCore_subset_box hΦ.pos
  refine ⟨s, Φ, ε, hs, hΦ, hε, fun x hx => (hΦW hx).1.1, hΓ, fun m χ a ha hm ham => ⟨?_, ?_⟩⟩
  · intro v₁ hv₁
    refine hW₁h _ _ _ v₁ hΦ.isClosed_image_twistCore
      (fun x hx => (hΦW (image_mono hcore hx)).1.2) hv₁ (fun x hx => ?_) fun x hxΓ hx => ?_
    · have h1 := hΦ.twist_of_notMem ha hx
      refine ⟨?_, by rw [bookAngle, h1, ← hangle, bookAngle]⟩
      exact Iff.trans (by rw [← h1]; rfl) (hs.eq_zero_iff x)
    · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ HalfTwist.box ε, Φ p = x := by
        rcases hx with ⟨p, hp, rfl⟩ | hx
        · exact ⟨p, hcore hp, rfl⟩
        · obtain ⟨r, hr, rfl⟩ := hcΦ hx
          refine ⟨(0, (r : ℂ)), ⟨⟨by linarith [hΦ.pos], hΦ.pos⟩, mem_ball_zero_iff.2 ?_⟩, rfl⟩
          rw [Complex.norm_real]
          exact (abs_le.2 hr).trans_lt (by norm_num)
      exact bookAngle_twist_eq hΦ ha hm ham hp ((hΓ p hp).1 hxΓ) (τ k)
  · intro N hN
    rw [← hangle, ← hzero] at hN ⊢
    obtain ⟨N', h1, h2, h3⟩ := hN.exists_twist hs.contMDiff hΦ ha hm ham
      (fun p hp => (hΓ p hp).1) fun p hp => hUτ _ (hΦW ⟨p, hp, rfl⟩).2
    exact ⟨N', h1, h2, fun x hx => h3 x fun hx' => hx (hΦW hx').1.1⟩

end FurtherProofs.ContactClass
