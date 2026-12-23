/-
The multiplicity at the basepoint carried by a rectangle broken at its neck.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartLimit
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckLimit
import Canon.Lemmas.FloerAnalysis.TRI.RectangleWindowSum
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.Bubbling

/-!
# The count at the basepoint in a rectangle broken at its neck

Let rectangles of growing height converge, off finitely many points, in the coordinates of each
middle vertex to a triangle, and in windows that move to the four vertices or into the neck to
discs.  With one basepoint, the multiplicities of the two triangles and of the discs and the
numbers of points of concentration sum to at most the winding of the rectangles.

## Main definitions

* `FloerAnalysis.neckWindowChart`: the charts of the two triangles and the five sorts of windows.

## Main results

* `FloerAnalysis.eventually_injOn_neckWindowChart`: the windows are eventually apart.
* `FloerAnalysis.MultiAnalyticData.multiplicity_add_sum_le_of_neck`: the count.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery
open SymmetricProductSpace (points)

/-- The turns of the charts: the two triangles, then the windows below, at the lower middle
vertex, in the neck, at the upper middle vertex and above. -/
def neckTurn : Fin 7 → Circle :=
  ![1, 1, 1, circleNegI, 1, circleNegI, 1]

/-- Their translations in a rectangle of height `h`. -/
def neckShift (h : ℝ) : Fin 7 → ℝ :=
  ![0, h, 0, 0, 0, h, h]

/-- The charts from the strip in a rectangle of height `h`. -/
def neckWindowChart (h : ℝ) (a : Fin 7) (w : ℂ) : ℂ :=
  FloerAnalysis.stripShift (neckShift h a) (discChart (neckTurn a) w)

/-- The closed strip goes into the closed disc. -/
theorem norm_neckWindowChart_le (h : ℝ) (a : Fin 7) {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    ‖neckWindowChart h a w‖ ≤ 1 :=
  norm_stripShift_le _ (norm_discChart_le (Circle.norm_coe _) hw)

/-- The open strip goes into the open disc. -/
theorem norm_neckWindowChart_lt (h : ℝ) (a : Fin 7) {w : ℂ} (hw : w.re ∈ Ioo (0 : ℝ) 1) :
    ‖neckWindowChart h a w‖ < 1 :=
  norm_stripShift_lt _ (norm_discChart_lt (Circle.norm_coe _) hw)

/-- The edges go to the circle. -/
theorem norm_neckWindowChart_eq_one (h : ℝ) (a : Fin 7) {w : ℂ} (hw : w.re = 0 ∨ w.re = 1) :
    ‖neckWindowChart h a w‖ = 1 := by
  refine norm_stripShift_eq _ ?_
  have hp : ((w.re, w.im) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    ⟨by rcases hw with e | e <;> simp [e], mem_univ _⟩
  have := norm_discChart_eq_one (Circle.norm_coe (neckTurn a)) hp fun hΩ => by
    rcases hw with e | e <;> simp [e] at hΩ
  simpa [re_add_im] using this

/-- They are holomorphic on the closed strip. -/
theorem differentiableAt_neckWindowChart (h : ℝ) (a : Fin 7) {w : ℂ}
    (hw : w.re ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℂ (neckWindowChart h a) w := by
  have hr : ‖(neckTurn a : ℂ)‖ = 1 := Circle.norm_coe _
  obtain ⟨_, -, hc⟩ := exists_hasDerivAt_discChart hr hw
  obtain ⟨_, -, hd⟩ := exists_hasDerivAt_stripShift (neckShift h a) (norm_discChart_le hr hw)
  exact (hd.comp w hc).differentiableAt

/-- They are injective on the open strip. -/
theorem injOn_neckWindowChart (h : ℝ) (a : Fin 7) :
    InjOn (neckWindowChart h a) (Complex.re ⁻¹' Ioo 0 1) := fun z hz z' hz' e => by
  have hr : ‖(neckTurn a : ℂ)‖ = 1 := Circle.norm_coe _
  refine injOn_discChart (norm_pos_iff.1 (hr ▸ one_pos)) hz hz' ?_
  rw [← stripShift_neg_stripShift (neckShift h a) (norm_discChart_le hr (Ioo_subset_Icc_self hz)),
    ← stripShift_neg_stripShift (neckShift h a) (norm_discChart_le hr (Ioo_subset_Icc_self hz'))]
  exact congrArg _ e

/-- **The windows are eventually apart.**  On compact sets of windows that move to the vertices
or into the neck and drift apart, and of the two triangles without their middle vertices, the
charts have eventually no value in common. -/
theorem eventually_injOn_neckWindowChart {h : ℕ → ℝ} (hh : Tendsto h atTop atTop)
    {κ : Type*} [Finite κ] (za : κ → Fin 7) {c : ℕ → κ → ℝ}
    (hcore : ∀ q, za q < 2 → ∀ n, c n q = 0)
    (hmove : ∀ q, 2 ≤ za q →
      Tendsto (fun n => ![(1 : ℝ), 1, -1, -1, 1, -1, 1] (za q) * c n q) atTop atTop)
    (hneck : ∀ q, za q = 4 → Tendsto (fun n => h n - c n q) atTop atTop)
    (hdrift : ∀ q q', q ≠ q' → za q = za q' →
      Tendsto (fun n => |c n q - c n q'|) atTop atTop)
    {K : κ → Set (ℝ × ℝ)} (hK : ∀ q, IsCompact (K q)) (hK₀ : ∀ q, za q < 2 → (0 : ℝ × ℝ) ∉ K q) :
    ∀ᶠ n in atTop, InjOn
      (fun s : Σ _ : κ, ℝ × ℝ =>
        neckWindowChart (h n) (za s.1) (s.2.1 + s.2.2 * I + (c n s.1 : ℝ) * I))
      {s | s.2 ∈ K s.1 ∩ Ioo (0 : ℝ) 1 ×ˢ univ} := by
  obtain ⟨R₀, hR₀⟩ := ((isCompact_iUnion hK).image continuous_snd).isBounded.subset_closedBall 0
  set R := max R₀ 0
  have hR : ∀ q {p : ℝ × ℝ}, p ∈ K q → -R ≤ p.2 ∧ p.2 ≤ R := fun q p hp => by
    have h' : |p.2| ≤ R₀ := by simpa using hR₀ ⟨p, mem_iUnion.2 ⟨q, hp⟩, rfl⟩
    exact abs_le.1 (h'.trans (le_max_left _ _))
  obtain ⟨ρ, ⟨hρ1, hρK⟩, hρ⟩ : ∃ ρ : ℝ, (ρ ≤ 1 ∧
      ∀ q, za q < 2 → ∀ p ∈ K q, ρ ≤ ‖p‖) ∧ 0 < ρ := by
    refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) (Eventually.and (Eventually.and ?_ ?_) ?_)
    · exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)
    · refine eventually_all.2 fun q => ?_
      by_cases hq : za q < 2
      swap
      · exact Eventually.of_forall fun _ hq' => absurd hq' hq
      obtain ⟨r, hr, hrK⟩ :=
        Metric.mem_nhds_iff.1 ((hK q).isClosed.isOpen_compl.mem_nhds (hK₀ q hq))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hr)] with ρ hρ _ p hp
      by_contra hlt
      exact hrK (mem_ball_zero_iff.2 ((not_le.1 hlt).trans_le hρ)) hp
    · exact self_mem_nhdsWithin
  obtain ⟨T, hT⟩ := exists_forall_norm_stripInv_lt hρ
  have hfar : ∀ᶠ n in atTop, ∀ q, 2 ≤ za q →
      2 * R + 2 + |T| < ![(1 : ℝ), 1, -1, -1, 1, -1, 1] (za q) * c n q :=
    eventually_all.2 fun q => by
      by_cases hq : 2 ≤ za q
      · exact ((hmove q hq).eventually_gt_atTop _).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hq
  have hfar' : ∀ᶠ n in atTop, ∀ q, za q = 4 → 2 * R + 2 < h n - c n q :=
    eventually_all.2 fun q => by
      by_cases hq : za q = 4
      · exact ((hneck q hq).eventually_gt_atTop _).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hq
  have hpair : ∀ᶠ n in atTop, ∀ q q', q ≠ q' → za q = za q' → 2 * R < |c n q - c n q'| :=
    eventually_all.2 fun q => eventually_all.2 fun q' => by
      by_cases hq : q = q'
      · exact Eventually.of_forall fun n h' => absurd hq h'
      by_cases hv : za q = za q'
      · exact ((hdrift q q' hq hv).eventually_gt_atTop _).mono fun n h' _ _ => h'
      · exact Eventually.of_forall fun n _ h' => absurd h' hv
  filter_upwards [hfar, hfar', hpair, hh.eventually_gt_atTop (2 * R + 3)] with n hn hn₄ hn₂ hnh
  rintro ⟨q, p⟩ ⟨hp, hpΩ⟩ ⟨q', p'⟩ ⟨hp', hpΩ'⟩ heq
  -- seven places in the strip
  set Z : Fin 7 → ℂ → Prop := ![
    fun ζ => -R ≤ ζ.im ∧ ζ.im ≤ R ∧ ρ ≤ ‖ζ‖,
    fun ζ => -R ≤ ζ.im - h n ∧ ζ.im - h n ≤ R ∧ ρ ≤ ‖ζ - (h n : ℝ) * I‖,
    fun ζ => ζ.im < -R - 1,
    fun ζ => ‖ζ‖ < ρ,
    fun ζ => R + 1 < ζ.im ∧ ζ.im < h n - R - 1,
    fun ζ => ‖ζ - (h n : ℝ) * I‖ < ρ,
    fun ζ => h n + R + 1 < ζ.im] with hZ
  have hRnn : 0 ≤ R := le_max_right _ _
  have hT₀ := le_abs_self T
  have hT₁ := abs_nonneg T
  have hzone : ∀ q {p : ℝ × ℝ}, p ∈ K q → p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      Z (za q) (stripInv (neckWindowChart (h n) (za q) (p.1 + p.2 * I + (c n q : ℝ) * I))) := by
    intro q p hp hpΩ
    obtain ⟨hl, hu⟩ := hR q hp
    set w : ℂ := p.1 + p.2 * I + (c n q : ℝ) * I with hw
    have hwre : w.re ∈ Icc (0 : ℝ) 1 := by simpa [hw] using Ioo_subset_Icc_self hpΩ.1
    have hwim : w.im = p.2 + c n q := by simp [hw]
    have hone : ∀ s : ℝ, stripInv (FloerAnalysis.stripShift s (discChart 1 w)) = w + s * I :=
      fun s => by
        simp only [discChart, one_mul]
        rw [stripInv_stripShift s (norm_stripMap_le hwre.1 hwre.2)
          (stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hwre.1 hwre.2)) (stripMap_ne_I hwre),
          stripInv_stripMap hwre]
    have hneg : w.im ≤ -T → w.im < 0 → ∀ s : ℝ,
        ‖stripInv (FloerAnalysis.stripShift s (discChart (circleNegI : ℂ) w)) - (s :
            ℂ) * I‖ < ρ := by
      intro hwT hw0 s
      have hc : (circleNegI : ℂ) = -I := rfl
      have hd := discChart_notMem_vertices hwre hw0
      simp only [triangleVertices, mem_insert_iff, mem_singleton_iff, not_or] at hd
      rw [hc, stripInv_stripShift s (norm_discChart_le (by simp) hwre) hd.1 hd.2.2,
        add_sub_cancel_right]
      exact hT w hwre hwT
    have hρle : za q < 2 → ρ ≤ ‖w‖ := fun hq => by
      refine (hρK q hq p hp).trans (max_le ?_ ?_)
      · simpa [hw, hcore q hq n] using abs_re_le_norm w
      · simpa [hw, hcore q hq n] using abs_im_le_norm w
    have hcases : za q = 0 ∨ za q = 1 ∨ za q = 2 ∨ za q = 3 ∨ za q = 4 ∨ za q = 5 ∨ za q = 6 := by
      generalize za q = a
      fin_cases a <;> simp
    rcases hcases with e | e | e | e | e | e | e
    all_goals (first
      | (have h₁ := hcore q (by rw [e]; decide) n)
      | (have h₁ := hn q (by simp [e])))
    all_goals simp only [e] at h₁ ⊢
    · simp [Z, neckWindowChart, neckShift, neckTurn, hone, hwim, h₁]
      exact ⟨by linarith, hu, hρle (by rw [e]; decide)⟩
    · simp [Z, neckWindowChart, neckShift, neckTurn, hone, hwim, h₁]
      exact ⟨by linarith, hu, hρle (by rw [e]; decide)⟩
    · simp at h₁
      simp [Z, neckWindowChart, neckShift, neckTurn, hone, hwim]
      linarith
    · simp at h₁
      have := hneg (by rw [hwim]; linarith) (by rw [hwim]; linarith) 0
      simpa [Z, neckWindowChart, neckShift, neckTurn] using this
    · simp at h₁
      have h₄ := hn₄ q e
      simp [Z, neckWindowChart, neckShift, neckTurn, hone, hwim]
      constructor <;> linarith
    · simp at h₁
      have := hneg (by rw [hwim]; linarith) (by rw [hwim]; linarith) (h n)
      simpa [Z, neckWindowChart, neckShift, neckTurn] using this
    · simp at h₁
      simp [Z, neckWindowChart, neckShift, neckTurn, hone, hwim]
      linarith
  have huniq : ∀ a b ζ, Z a ζ → Z b ζ → a = b := by
    intro a b ζ ha hb
    have h1 := abs_le.1 (abs_im_le_norm ζ)
    have h2 : -‖ζ - (h n : ℝ) * I‖ ≤ ζ.im - h n ∧ ζ.im - h n ≤ ‖ζ - (h n : ℝ) * I‖ := by
      simpa [abs_le] using abs_im_le_norm (ζ - (h n : ℝ) * I)
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; simp [Z] at ha hb; linarith)
  have hre : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) → ∀ s : ℝ,
      ((p.1 : ℂ) + p.2 * I + s * I) ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1 := fun hp s => by
    simpa using hp.1
  simp only at heq
  have h₁ := hzone q hp hpΩ
  rw [heq] at h₁
  have hzz : za q = za q' := huniq _ _ _ h₁ (hzone q' hp' hpΩ')
  rw [hzz] at heq
  have e := injOn_neckWindowChart _ _ (hre hpΩ _) (hre hpΩ' _) heq
  have hqq : q = q' := by
    by_contra hne
    have him : p.2 + c n q = p'.2 + c n q' := by simpa using congrArg Complex.im e
    have := hn₂ q q' hne hzz
    rw [show c n q - c n q' = p'.2 - p.2 by linarith] at this
    linarith [abs_sub_le_iff.2 (show p'.2 - p.2 ≤ 2 * R ∧ p.2 - p'.2 ≤ 2 * R from
      ⟨by linarith [hR q hp, hR q' hp'], by linarith [hR q hp, hR q' hp']⟩)]
  subst hqq
  obtain rfl : p = p' := by
    have e' := add_right_cancel e
    exact Prod.ext (by simpa using congrArg Complex.re e') (by simpa using congrArg Complex.im e')
  rfl

namespace MultiAnalyticData

open _root_.FloerAnalysis.MultiAnalyticData
open FloerAnalysis.FamilySpace (Family)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}

set_option maxHeartbeats 1600000 in
/-- **The count.**  With one basepoint the multiplicities of the two triangles, those of the discs
in the windows at the four vertices and in the neck and the numbers of points of concentration
sum to at most the winding of the rectangles. -/
theorem multiplicity_add_sum_le_of_neck [Subsingleton (Fin D.k)] (m : Fin D.k)
    {Qa Qb Qc Qd Qe Qf : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {T₁ T₂ : ℝ} {F₁ F₂ : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hF₁ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Qa Qb Qc T₁ F₁)
    (hF₂ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Qd Qe Qf T₂ F₂)
    {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hpos : ∀ n, 0 < h n)
    {J : ℕ → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hI : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ∀ x ∈ Δ.nearDiagonal, ∀ a : Fin D.d → ℂ,
      J n z x a = Complex.I • a)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) (h n) (J n) (diskExtension (u n)))
    {p₀ p₁ p₂ p₃ : SymmetricProductSpace D.Surface D.d}
    (hbd : ∀ n, BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h n))
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) p₀ p₁ p₂ p₃) (u n))
    {M : ℤ} (hM : ∀ n,
      HasRectangleWinding (D.w m) (rectangleClassAt (tanh_heights (hpos n)) (u n) (hbd n)) M)
    {W : Type*} [NormedAddCommGroup W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : Topology.IsInducing e)
    {a₁ b₁ v₁ a₂ b₂ v₂ : SymmetricProductSpace D.Surface D.d}
    {C₁ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) a₁ b₁ v₁}
    {C₂ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) a₂ b₂ v₂}
    {U₁ U₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hU₁ : U₁ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₁ C₁)
    (hU₂ : U₂ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₂ C₂)
    {n₁ n₂ : ℤ} (hn₁ : IsTriangleMultiplicity (D.w m) C₁ n₁)
    (hn₂ : IsTriangleMultiplicity (D.w m) C₂ n₂)
    {B₁ B₂ : Set (ℝ × ℝ)} (hB₁ : Δ.IsBubbledCore (range D.w) e u U₁ B₁)
    (hB₂ : Δ.IsBubbledCore (range D.w) e (fun n => (u n).comp (diskShift (h n))) U₂ B₂)
    {mx my mn mz mv : ℕ} {cx : ℕ → Fin mx → ℝ} {cy : ℕ → Fin my → ℝ} {cn : ℕ → Fin mn → ℝ}
    {cz : ℕ → Fin mz → ℝ} {cv : ℕ → Fin mv → ℝ} {Bx : Fin mx → Set (ℝ × ℝ)}
    {By : Fin my → Set (ℝ × ℝ)} {Bn : Fin mn → Set (ℝ × ℝ)} {Bz : Fin mz → Set (ℝ × ℝ)}
    {Bv : Fin mv → Set (ℝ × ℝ)}
    {ax bx : Fin mx → SymmetricProductSpace D.Surface D.d}
    {ay byy : Fin my → SymmetricProductSpace D.Surface D.d}
    {an bn : Fin mn → SymmetricProductSpace D.Surface D.d}
    {az bz : Fin mz → SymmetricProductSpace D.Surface D.d}
    {av bv : Fin mv → SymmetricProductSpace D.Surface D.d}
    {wx : Fin mx → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {wy : Fin my → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {wn : Fin mn → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {wz : Fin mz → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {wv : Fin mv → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hx : Δ.IsEndWindows (range D.w) e i j 1 (-1) u cx Bx ax bx wx)
    (hy : Δ.IsEndWindows (range D.w) e j l (-Complex.I) (-1) u cy By ay byy wy)
    (hnk : Δ.IsEndWindows (range D.w) e i l 1 1 u cn Bn an bn wn)
    (hneck : ∀ q, Tendsto (fun n => h n - cn n q) atTop atTop)
    (hz : Δ.IsEndWindows (range D.w) e l o (-Complex.I) (-1)
      (fun n => (u n).comp (diskShift (h n))) cz Bz az bz wz)
    (hv : Δ.IsEndWindows (range D.w) e i o 1 1
      (fun n => (u n).comp (diskShift (h n))) cv Bv av bv wv)
    {nx : Fin mx → ℤ} {ny : Fin my → ℤ} {nn : Fin mn → ℤ} {nz : Fin mz → ℤ} {nv : Fin mv → ℤ}
    (hnx : ∀ q, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve j) (D.w m) (Quot.mk _ ⟨wx q, hx.whitney q⟩) (nx q))
    (hny : ∀ q, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve j)
      (range ∘ D.curve l) (D.w m) (Quot.mk _ ⟨wy q, hy.whitney q⟩) (ny q))
    (hnn : ∀ q, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve l) (D.w m) (Quot.mk _ ⟨wn q, hnk.whitney q⟩) (nn q))
    (hnz : ∀ q, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve l)
      (range ∘ D.curve o) (D.w m) (Quot.mk _ ⟨wz q, hz.whitney q⟩) (nz q))
    (hnv : ∀ q, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve o) (D.w m) (Quot.mk _ ⟨wv q, hv.whitney q⟩) (nv q)) :
    n₁ + B₁.ncard + n₂ + B₂.ncard + ∑ q, (nx q + (Bx q).ncard) + ∑ q, (ny q + (By q).ncard) +
      ∑ q, (nn q + (Bn q).ncard) + ∑ q, (nz q + (Bz q).ncard) + ∑ q, (nv q + (Bv q).ncard) ≤
      M := by
  classical
  have hw : ∀ a k, D.w m ∉ (range ∘ D.curve a) k := D.w_notMem_circle' m
  let κ := Fin 2 ⊕ Fin mx ⊕ Fin my ⊕ Fin mn ⊕ Fin mz ⊕ Fin mv
  set za : κ → Fin 7 := Sum.elim ![0, 1] (Sum.elim (fun _ => 2) (Sum.elim (fun _ => 3)
    (Sum.elim (fun _ => 4) (Sum.elim (fun _ => 5) fun _ => 6)))) with hza
  set c : ℕ → κ → ℝ := fun n => Sum.elim (fun _ => 0) (Sum.elim (cx n) (Sum.elim (cy n)
    (Sum.elim (cn n) (Sum.elim (cz n) (cv n))))) with hc
  set v : κ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    Sum.elim ![U₁, U₂] (Sum.elim wx (Sum.elim wy (Sum.elim wn (Sum.elim wz wv)))) with hvdef
  set Mo : κ → ℤ := Sum.elim ![n₁, n₂] (Sum.elim nx (Sum.elim ny (Sum.elim nn (Sum.elim nz nv))))
    with hMo
  set B : κ → Set (ℝ × ℝ) :=
    Sum.elim ![B₁, B₂] (Sum.elim Bx (Sum.elim By (Sum.elim Bn (Sum.elim Bz Bv)))) with hBdef
  set X : κ → Set (ℝ × ℝ) := Sum.elim (fun _ => {0}) fun _ => ∅ with hX
  set Φ : ℕ → κ → ℂ → ℂ := fun n q w => neckWindowChart (h n) (za q) (w + (c n q : ℝ) * I)
    with hΦ
  -- the maps that the windows read
  set rd : ℕ → Fin 7 → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    fun n => ![u n, (u n).comp (diskShift (h n)), u n, u n, u n,
      (u n).comp (diskShift (h n)), (u n).comp (diskShift (h n))] with hrd
  have hrd' : ∀ n a, rd n a = (u n).comp (diskShift (neckShift (h n) a)) := fun n a => by
    have h0 : (u n).comp (diskShift 0) = u n := by
      ext z : 1
      exact congrArg (u n)
        (Subtype.ext ((coe_diskShift_eq_stripShift 0 z).trans (stripShift_zero _)))
    fin_cases a <;> simp [hrd, neckShift, h0]
  have hends : ∀ n q, EqOn (fun z : ℝ × ℝ => diskExtension (u n) (Φ n q (z.1 + z.2 * I)))
      (Bubble.shiftTime (cornerForm (neckTurn (za q) : ℂ) (diskExtension (rd n (za q)))) (c n q))
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
    intro n q z hz
    have hz' : (z.1, z.2 + c n q) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hz.1, mem_univ _⟩
    simp only [Bubble.shiftTime, hrd', hΦ, neckWindowChart]
    rw [cornerForm_comp_diskShift _ _ _ hz']
    simp [add_mul, add_assoc]
  have hshift : ∀ (n : ℕ) (q : κ) {w : ℂ} {A : Set ℝ}, w.re ∈ A →
      (w + (c n q : ℝ) * I).re ∈ A := fun n q w A hw => by simpa using hw
  have hsum := Δ.sum_winding_add_ncard_le_of_rectangles m hpos hI hu hbd hM he (Φ := Φ) (X := X)
    (B := B) (v := v) (Mo := Mo) (fun n q => ?_) (fun n q w hw => ?_) (fun n q w hw => ?_)
    (fun n q w hw => ?_) (fun n q w hw => ?_) (fun n q w hw w' hw' e' => ?_) (fun q => ?_)
    (fun q => ?_) (fun q => ?_) (fun q => ?_) (fun q => ?_) (fun q => ?_) (fun q => ?_)
    (fun q z hz' => ?_) (fun q => ?_) (fun K hK hKX => ?_)
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fin.sum_univ_two] at hsum
    simp only [hMo, hBdef, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hsum
    linarith
  · exact ContinuousOn.comp (g := neckWindowChart (h n) (za q)) (t := Complex.re ⁻¹' Icc 0 1)
      (fun w hw => (differentiableAt_neckWindowChart _ _ hw).continuousAt.continuousWithinAt)
      (Continuous.continuousOn (by fun_prop)) fun w hw => hshift n q hw
  · exact mem_closedBall_zero_iff.2 (norm_neckWindowChart_le _ _ (hshift n q hw))
  · exact norm_neckWindowChart_eq_one _ _ (by simpa using hw)
  · exact ((differentiableAt_neckWindowChart _ _ (hshift n q (Ioo_subset_Icc_self hw))).comp
      (f := fun w => w + (c n q : ℝ) * I) w (by fun_prop)).differentiableWithinAt
  · exact mem_ball_zero_iff.2 (norm_neckWindowChart_lt _ _ (hshift n q hw))
  · exact add_right_cancel (injOn_neckWindowChart _ _ (hshift n q hw) (hshift n q hw') e')
  · rcases q with _ | q <;> simp [hX]
  · rcases q with _ | q <;> simp [hX]
  · rcases q with b | q | q | q | q | q
    · fin_cases b
      exacts [hB₁.finite, hB₂.finite]
    exacts [hx.finite q, hy.finite q, hnk.finite q, hz.finite q, hv.finite q]
  · rcases q with b | q | q | q | q | q
    · fin_cases b
      exacts [hB₁.subset, hB₂.subset]
    all_goals simp only [hBdef, hX, Sum.elim_inl, Sum.elim_inr, sdiff_empty]
    exacts [hx.subset q, hy.subset q, hnk.subset q, hz.subset q, hv.subset q]
  · rcases q with b | q | q | q | q | q
    · fin_cases b
      exacts [Δ.isHolomorphicIn_of_triangle hF₁ hU₁, Δ.isHolomorphicIn_of_triangle hF₂ hU₂]
    exacts [hx.holo q, hy.holo q, hnk.holo q, hz.holo q, hv.holo q]
  · rcases q with b | q | q | q | q | q
    · fin_cases b
      exacts [exists_mem_torus_of_isWhitneyTriangle hU₁.1,
        exists_mem_torus_of_isWhitneyTriangle hU₂.1]
    exacts [exists_mem_torus_of_isWhitneyDisk (hx.whitney q),
      exists_mem_torus_of_isWhitneyDisk (hy.whitney q),
      exists_mem_torus_of_isWhitneyDisk (hnk.whitney q),
      exists_mem_torus_of_isWhitneyDisk (hz.whitney q),
      exists_mem_torus_of_isWhitneyDisk (hv.whitney q)]
  · rcases q with b | q | q | q | q | q
    · fin_cases b
      · obtain ⟨hW, e', -⟩ := hU₁
        exact (isTriangleMultiplicity_mk_iff (hw i) (hw j) (hw l) hW).1 (e'.symm ▸ hn₁)
      · obtain ⟨hW, e', -⟩ := hU₂
        exact (isTriangleMultiplicity_mk_iff (hw i) (hw l) (hw o) hW).1 (e'.symm ▸ hn₂)
    exacts [hasDiscWinding_of_hasClassMultiplicity (hw i) (hw j) (hx.whitney q) (hnx q),
      hasDiscWinding_of_hasClassMultiplicity (hw j) (hw l) (hy.whitney q) (hny q),
      hasDiscWinding_of_hasClassMultiplicity (hw i) (hw l) (hnk.whitney q) (hnn q),
      hasDiscWinding_of_hasClassMultiplicity (hw l) (hw o) (hz.whitney q) (hnz q),
      hasDiscWinding_of_hasClassMultiplicity (hw i) (hw o) (hv.whitney q) (hnv q)]
  · obtain ⟨w', hw', hm'⟩ : ∃ w' ∈ range D.w, Δ.MeetsNear w' (fun n => Bubble.shiftTime
        (cornerForm (neckTurn (za q) : ℂ) (diskExtension (rd n (za q)))) (c n q)) z := by
      rcases q with b | q | q | q | q | q
      · fin_cases b
        · simpa [hza, hc, hrd, neckTurn, Bubble.shiftTime_zero] using hB₁.meets z hz'
        · simpa [hza, hc, hrd, neckTurn, Bubble.shiftTime_zero] using hB₂.meets z hz'
      exacts [hx.meets q z hz', hy.meets q z hz', hnk.meets q z hz', hz.meets q z hz',
        hv.meets q z hz']
    exact ⟨w', hw', hm'.congr fun n => hends n q⟩
  · have hlim : TendstoLocallyUniformlyOn (fun n z => e (Bubble.shiftTime
        (cornerForm (neckTurn (za q) : ℂ) (diskExtension (rd n (za q)))) (c n q) z))
        (fun z => e (diskExtension (v q) (stripMap (z.1 + z.2 * I)))) atTop
        (Icc (0 : ℝ) 1 ×ˢ univ \ (B q ∪ X q)) := by
      rcases q with b | q | q | q | q | q
      · fin_cases b
        · simpa [hza, hc, hrd, hBdef, hvdef, hX, neckTurn, Bubble.shiftTime, cornerForm,
            discChart] using hB₁.tendsto
        · simpa [hza, hc, hrd, hBdef, hvdef, hX, neckTurn, Bubble.shiftTime, cornerForm,
            discChart] using hB₂.tendsto
      all_goals simp only [hBdef, hX, Sum.elim_inl, Sum.elim_inr, union_empty]
      exacts [hx.tendsto q, hy.tendsto q, hnk.tendsto q, hz.tendsto q, hv.tendsto q]
    exact hlim.congr fun n z hz' => congrArg e (hends n q hz'.1).symm
  · refine eventually_injOn_neckWindowChart hh za (fun q hq n => ?_) (fun q hq => ?_)
      (fun q hq => ?_) (fun q q' hne hq => ?_) hK fun q hq h0 => ?_
    · rcases q with b | q | q | q | q | q
      · rfl
      all_goals simp [hza] at hq
    · rcases q with b | q | q | q | q | q
      · fin_cases b <;> simp [hza] at hq
      exacts [hx.moves q, hy.moves q, hnk.moves q, hz.moves q, hv.moves q]
    · rcases q with b | q | q | q | q | q
      · fin_cases b <;> simp [hza] at hq
      all_goals simp [hza] at hq
      exact hneck q
    · rcases q with b | q | q | q | q | q <;> rcases q' with b' | q' | q' | q' | q' | q'
      all_goals (first
        | exact absurd (show b = b' by fin_cases b <;> fin_cases b' <;> simp [hza] at hq ⊢)
            (fun e' => hne (by rw [e']))
        | exact hx.drift q q' fun e' => hne (by rw [e'])
        | exact hy.drift q q' fun e' => hne (by rw [e'])
        | exact hnk.drift q q' fun e' => hne (by rw [e'])
        | exact hz.drift q q' fun e' => hne (by rw [e'])
        | exact hv.drift q q' fun e' => hne (by rw [e'])
        | (fin_cases b <;> simp [hza] at hq)
        | (fin_cases b' <;> simp [hza] at hq)
        | simp [hza] at hq)
    · rcases q with b | q | q | q | q | q
      · exact (hKX _ h0).2 (by simp [hX])
      all_goals simp [hza] at hq

end MultiAnalyticData

end FurtherProofs.RationalSurgery.FloerAnalysis

end
