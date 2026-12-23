/-
The multiplicities carried by the windows of maps that meet divisors as triangles do.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.DivisorCount

/-!
# The count in the windows of a sequence of triangles

Let maps of the triangle that meet the divisors of points near a marked one as holomorphic
triangles do converge in the strip off the puncture, off finitely many points of concentration, to
a holomorphic triangle, and in windows that move to the three vertices to discs of the three pairs
of families.  Then the multiplicities of the limits at the marked point and the numbers of points
of concentration near which its region is met sum to no more than the multiplicities of the maps.
For holomorphic triangles of one family this is
`FloerAnalysis.MultiAnalyticData.add_sum_le_of_windows`.

## Main results

* `FurtherTheory.FloerNaturality.eventually_card_le_of_vertex_windows`: windows at the vertices
  share no point.
* `FurtherTheory.FloerNaturality.add_sum_le_of_positive`: the count.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FloerNaturality

open FamilySpace (Family)

/-- The turn of the chart of a window: the windows of the fixed part and of the vertices `-i` and
`i` are read in the chart of the strip, those of the vertex `-1` in the chart turned by `-i`. -/
def windowTurn {m₁ m₂ m₃ : ℕ} : Option (Fin m₁ ⊕ Fin m₃) ⊕ Fin m₂ → ℂ :=
  Sum.elim (fun _ => 1) fun _ => -I

/-- The time of a window. -/
def windowTime {m₁ m₂ m₃ : ℕ} (s₁ : Fin m₁ → ℝ) (s₂ : Fin m₂ → ℝ) (s₃ : Fin m₃ → ℝ) :
    Option (Fin m₁ ⊕ Fin m₃) ⊕ Fin m₂ → ℝ :=
  Sum.elim (fun o => o.elim 0 (Sum.elim s₁ s₃)) s₂

/-- The turns have norm one. -/
theorem norm_windowTurn {m₁ m₂ m₃ : ℕ} (q : Option (Fin m₁ ⊕ Fin m₃) ⊕ Fin m₂) :
    ‖windowTurn q‖ = 1 := by
  rcases q with o | k <;> simp [windowTurn]

/-- A turned and translated chart is injective on the open strip. -/
theorem injOn_discChart_shift {r : ℂ} (hr : ‖r‖ = 1) (τ : ℝ) :
    InjOn (fun z : ℝ × ℝ => discChart r (z.1 + (z.2 + τ : ℝ) * I)) (Ioo (0 : ℝ) 1 ×ˢ univ) := by
  intro z hz z' hz' heq
  have h' := injOn_discChart (fun h0 : r = 0 => by simp [h0] at hr)
    (show ((z.1 : ℂ) + (z.2 + τ : ℝ) * I) ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1 by simpa using hz.1)
    (show ((z'.1 : ℂ) + (z'.2 + τ : ℝ) * I) ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1 by simpa using hz'.1) heq
  exact Prod.ext (by simpa using congrArg Complex.re h') (by simpa using congrArg Complex.im h')

/-- **Windows at the vertices share no point.**  Let windows drift apart and move to the three
vertices.  Of sets of the open disc with at most `b` points, compact sets in the windows and one in
the fixed part off the puncture eventually see at most `b` points in all. -/
theorem eventually_card_le_of_vertex_windows {m₁ m₂ m₃ : ℕ} {s₁ : ℕ → Fin m₁ → ℝ}
    {s₂ : ℕ → Fin m₂ → ℝ} {s₃ : ℕ → Fin m₃ → ℝ}
    (hd₁ : ∀ a a', a ≠ a' → Tendsto (fun k => |s₁ k a - s₁ k a'|) atTop atTop)
    (hd₂ : ∀ a a', a ≠ a' → Tendsto (fun k => |s₂ k a - s₂ k a'|) atTop atTop)
    (hd₃ : ∀ a a', a ≠ a' → Tendsto (fun k => |s₃ k a - s₃ k a'|) atTop atTop)
    (hm₁ : ∀ a, Tendsto (fun k => -1 * s₁ k a) atTop atTop)
    (hm₂ : ∀ a, Tendsto (fun k => -1 * s₂ k a) atTop atTop)
    (hm₃ : ∀ a, Tendsto (fun k => 1 * s₃ k a) atTop atTop)
    {Z : ℕ → Set ℂ} {b : ℕ} (hZ : ∀ k, (Z k).Finite ∧ (Z k).ncard ≤ b)
    {K : Option (Fin m₁ ⊕ Fin m₃) ⊕ Fin m₂ → Set (ℝ × ℝ)} (hK : ∀ q, IsCompact (K q))
    (h0K : (0 : ℝ × ℝ) ∉ K (Sum.inl none)) :
    ∀ᶠ k in atTop, ∀ s : Finset (Σ _ : Option (Fin m₁ ⊕ Fin m₃) ⊕ Fin m₂, ℝ × ℝ),
      (∀ q ∈ s, q.2 ∈ K q.1 ∩ Ioo (0 : ℝ) 1 ×ˢ univ ∧
        discChart (windowTurn q.1)
          (q.2.1 + (q.2.2 + windowTime (s₁ k) (s₂ k) (s₃ k) q.1 : ℝ) * I) ∈ Z k) → s.card ≤ b := by
  classical
  set c : ℕ → Option (Fin m₁ ⊕ Fin m₃) ⊕ Fin m₂ → ℝ :=
    fun k => windowTime (s₁ k) (s₂ k) (s₃ k) with hc_def
  obtain ⟨R, hR⟩ := ((isCompact_iUnion hK).image continuous_snd).isBounded.subset_closedBall
    (0 : ℝ)
  obtain ⟨ρ, hρ, hρK⟩ := nhds_basis_ball.mem_iff.1
    ((hK (Sum.inl none)).isClosed.isOpen_compl.mem_nhds h0K)
  obtain ⟨T₀, hT₀⟩ := exists_forall_norm_stripInv_lt (lt_min hρ one_pos)
  have habs : ∀ {α : Type} {σ : ℝ} {s : ℕ → α → ℝ} (a : α), σ = 1 ∨ σ = -1 →
      Tendsto (fun k => σ * s k a) atTop atTop → Tendsto (fun k => |s k a|) atTop atTop :=
    fun a hσ hs => tendsto_atTop_mono (fun k => by
      rcases hσ with rfl | rfl
      · rw [one_mul]; exact le_abs_self _
      · rw [neg_one_mul]; exact neg_le_abs _) hs
  have hdrift : ∀ o o', o ≠ o' →
      Tendsto (fun k => |c k (Sum.inl o) - c k (Sum.inl o')|) atTop atTop := by
    have h13 : ∀ a a', Tendsto (fun k => |s₁ k a - s₃ k a'|) atTop atTop := fun a a' =>
      tendsto_atTop_mono (fun k => le_trans (by linarith) (neg_le_abs _))
        ((hm₁ a).atTop_add_atTop (hm₃ a'))
    rintro (_ | a | a) (_ | a' | a') hne <;>
      simp only [hc_def, windowTime, Sum.elim_inl, Sum.elim_inr, Option.elim_none,
        Option.elim_some, zero_sub, sub_zero, abs_neg]
    · exact absurd rfl hne
    · exact habs a' (Or.inr rfl) (hm₁ a')
    · exact habs a' (Or.inl rfl) (hm₃ a')
    · exact habs a (Or.inr rfl) (hm₁ a)
    · exact hd₁ a a' fun e' => hne (by rw [e'])
    · exact h13 a a'
    · exact habs a (Or.inl rfl) (hm₃ a)
    · exact (h13 a' a).congr fun k => abs_sub_comm _ _
    · exact hd₃ a a' fun e' => hne (by rw [e'])
  have hev₁ : ∀ᶠ k in atTop, ∀ o o', o ≠ o' →
      2 * R < |c k (Sum.inl o) - c k (Sum.inl o')| :=
    eventually_all.2 fun o => eventually_all.2 fun o' => by
      by_cases hoo : o = o'
      · exact Eventually.of_forall fun k h' => absurd hoo h'
      · exact ((hdrift o o' hoo).eventually_gt_atTop _).mono fun k h' _ => h'
  have hev₂ : ∀ᶠ k in atTop, ∀ a, R + |T₀| < -1 * s₂ k a :=
    eventually_all.2 fun a => (hm₂ a).eventually_gt_atTop _
  have hev₄ : ∀ᶠ k in atTop, ∀ a a', a ≠ a' → 2 * R < |s₂ k a - s₂ k a'| :=
    eventually_all.2 fun a => eventually_all.2 fun a' => by
      by_cases haa : a = a'
      · exact Eventually.of_forall fun k h' => absurd haa h'
      · exact ((hd₂ a a' haa).eventually_gt_atTop _).mono fun k h' _ => h'
  have hev₃ : ∀ᶠ k in atTop, ∀ o, R + 1 < |c k (Sum.inl (some o))| :=
    eventually_all.2 fun o => ((hdrift (some o) none (Option.some_ne_none o)).congr fun k =>
      by simp [hc_def, windowTime]).eventually_gt_atTop _
  filter_upwards [hev₁, hev₂, hev₃, hev₄] with k hk₁ hk₂ hk₃ hk₄ s hs
  set Y : (Σ _ : Option (Fin m₁ ⊕ Fin m₃) ⊕ Fin m₂, ℝ × ℝ) → ℂ :=
    fun q => discChart (windowTurn q.1) (q.2.1 + (q.2.2 + c k q.1 : ℝ) * I) with hY
  have hbd : ∀ q ∈ s, |q.2.2| ≤ R := fun q hq => by
    simpa using hR ⟨q.2, mem_iUnion.2 ⟨q.1, (hs q hq).1.1⟩, rfl⟩
  have hre : ∀ q ∈ s, ((q.2.1 : ℂ) + (q.2.2 + c k q.1 : ℝ) * I).re ∈ Icc (0 : ℝ) 1 :=
    fun q hq => by simpa using Ioo_subset_Icc_self (hs q hq).1.2.1
  -- the two charts are apart
  have hapart : ∀ o a z z', (⟨Sum.inl o, z⟩ :
        Σ _ : Option (Fin m₁ ⊕ Fin m₃) ⊕ Fin m₂, ℝ × ℝ) ∈ s →
      (⟨Sum.inr a, z'⟩ : Σ _ : Option (Fin m₁ ⊕ Fin m₃) ⊕ Fin m₂, ℝ × ℝ) ∈ s →
      Y ⟨Sum.inl o, z⟩ ≠ Y ⟨Sum.inr a, z'⟩ := by
    intro o a z z' hz hz' heq
    have hw : min ρ 1 ≤ ‖(z.1 : ℂ) + (z.2 + c k (Sum.inl o) : ℝ) * I‖ := by
      rcases o with _ | o
      · have h' : z ∉ ball (0 : ℝ × ℝ) ρ := fun h' => hρK h' (hs _ hz).1.1
        rw [mem_ball, dist_zero_right, not_lt, Prod.norm_def] at h'
        refine (min_le_left _ _).trans (h'.trans (max_le ?_ ?_))
        · simpa [hc_def, windowTime, Real.norm_eq_abs] using
            abs_re_le_norm ((z.1 : ℂ) + z.2 * I)
        · simpa [hc_def, windowTime, Real.norm_eq_abs] using
            abs_im_le_norm ((z.1 : ℂ) + z.2 * I)
      · refine (min_le_right _ _).trans (le_trans ?_ (abs_im_le_norm _))
        have h1 := hk₃ o
        have h2 : |z.2| ≤ R := hbd _ hz
        have h3 := abs_sub_abs_le_abs_sub (c k (Sum.inl (some o))) (-z.2)
        rw [abs_neg, sub_neg_eq_add, add_comm (c k _)] at h3
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
          zero_add]
        linarith
    have hlt := hT₀ _ (hre _ hz') (by
      have h1 := hk₂ a
      have h2 : |z'.2| ≤ R := hbd _ hz'
      have := le_abs_self T₀
      simp [hc_def, windowTime]
      linarith [(abs_le.1 h2).2])
    simp only [hY, windowTurn, Sum.elim_inl, Sum.elim_inr] at heq
    rw [← heq, discChart, one_mul, stripInv_stripMap (hre _ hz)] at hlt
    exact hlt.not_ge hw
  have hinj : InjOn Y s := by
    rintro ⟨q, z⟩ hq ⟨q', z'⟩ hq' heq
    have key : q = q' := by
      by_contra hne
      rcases q with o | a <;> rcases q' with o' | a'
      · have h' := congrArg stripInv heq
        simp only [hY, windowTurn, Sum.elim_inl, discChart, one_mul] at h'
        rw [stripInv_stripMap (hre _ hq), stripInv_stripMap (hre _ hq')] at h'
        have h'' : z.2 + c k (Sum.inl o) = z'.2 + c k (Sum.inl o') := by
          simpa using congrArg Complex.im h'
        have := hk₁ o o' fun e' => hne (by rw [e'])
        rw [show c k (Sum.inl o) - c k (Sum.inl o') = z'.2 - z.2 by linarith] at this
        have h2 : |z.2| ≤ R := hbd _ hq
        have h3 : |z'.2| ≤ R := hbd _ hq'
        linarith [abs_sub z'.2 z.2]
      · exact hapart o a' z z' hq hq' heq
      · exact hapart o' a z' z hq' hq heq.symm
      · have haa : a ≠ a' := fun e' => hne (by rw [e'])
        simp only [hY, windowTurn, Sum.elim_inr, discChart] at heq
        have h' := congrArg stripInv (mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) heq)
        rw [stripInv_stripMap (hre _ hq), stripInv_stripMap (hre _ hq')] at h'
        have h'' : z.2 + c k (Sum.inr a) = z'.2 + c k (Sum.inr a') := by
          simpa using congrArg Complex.im h'
        have h1 : 2 * R < |s₂ k a - s₂ k a'| := hk₄ a a' haa
        simp only [hc_def, windowTime, Sum.elim_inr] at h''
        rw [show s₂ k a - s₂ k a' = z'.2 - z.2 by linarith] at h1
        have h2 : |z.2| ≤ R := hbd _ hq
        have h3 : |z'.2| ≤ R := hbd _ hq'
        linarith [abs_sub z'.2 z.2]
    subst key
    obtain rfl := injOn_discChart_shift (norm_windowTurn q) (c k q) (hs _ hq).1.2 (hs _ hq').1.2 heq
    rfl
  rw [← Finset.card_image_of_injOn hinj, ← ncard_coe_finset]
  refine (ncard_le_ncard (fun ζ hζ => ?_) (hZ k).1).trans (hZ k).2
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hζ)
  exact (hs q hq).2

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {T : ℝ} {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)

set_option maxHeartbeats 1600000 in
include hfam in
/-- **The count.**  The multiplicities at a marked point of the triangle and of the discs in the
windows, with the numbers of points of concentration near which its region is met, sum to at most
a bound on those of the maps of the sequence. -/
theorem add_sum_le_of_positive {W : Type*} [NormedAddCommGroup W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : Topology.IsInducing e)
    {w₀ : D.Surface} (hw₀ : w₀ ∈ Δ.marked)
    {x y v : SymmetricProductSpace D.Surface D.d}
    {ψ : ℕ → TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    {f : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hf : ∀ k, IsPositiveTriangle Δ (ψ k) (f k)) {b : ℕ}
    (hb : ∀ k, ∃ a ≤ (b : ℤ), IsTriangleMultiplicity w₀ (ψ k) a)
    {x' y' v' : SymmetricProductSpace D.Surface D.d}
    {c₀ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x' y' v'}
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hU : U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J c₀) {n₀ : ℤ}
    (hn₀ : IsTriangleMultiplicity w₀ c₀ n₀) {B₀ : Set (ℝ × ℝ)} (hB₀ : B₀.Finite)
    (hB₀S : B₀ ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ {0})
    (hlim₀ : TendstoLocallyUniformlyOn
      (fun k z => e (cornerForm 1 (diskExtension (f k)) z))
      (fun z => e (cornerForm 1 (diskExtension U) z)) atTop
      (Icc (0 : ℝ) 1 ×ˢ univ \ (B₀ ∪ {0})))
    {m₁ m₂ m₃ : ℕ} {s₁ : ℕ → Fin m₁ → ℝ} {s₂ : ℕ → Fin m₂ → ℝ} {s₃ : ℕ → Fin m₃ → ℝ}
    {B₁ : Fin m₁ → Set (ℝ × ℝ)} {B₂ : Fin m₂ → Set (ℝ × ℝ)} {B₃ : Fin m₃ → Set (ℝ × ℝ)}
    {a₁ b₁ : Fin m₁ → SymmetricProductSpace D.Surface D.d}
    {a₂ b₂ : Fin m₂ → SymmetricProductSpace D.Surface D.d}
    {a₃ b₃ : Fin m₃ → SymmetricProductSpace D.Surface D.d}
    {d₁ : Fin m₁ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {d₂ : Fin m₂ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {d₃ : Fin m₃ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {Q₁ Q₂ Q₃ : Set D.Surface} (h₁ : Δ.IsEndWindows Q₁ e i j 1 (-1) f s₁ B₁ a₁ b₁ d₁)
    (h₂ : Δ.IsEndWindows Q₂ e j l (-I) (-1) f s₂ B₂ a₂ b₂ d₂)
    (h₃ : Δ.IsEndWindows Q₃ e i l 1 1 f s₃ B₃ a₃ b₃ d₃)
    {n₁ : Fin m₁ → ℤ} {n₂ : Fin m₂ → ℤ} {n₃ : Fin m₃ → ℤ}
    (hn₁ : ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve j) w₀ (Quot.mk _ ⟨d₁ k, h₁.whitney k⟩) (n₁ k))
    (hn₂ : ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve j)
      (range ∘ D.curve l) w₀ (Quot.mk _ ⟨d₂ k, h₂.whitney k⟩) (n₂ k))
    (hn₃ : ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve l) w₀ (Quot.mk _ ⟨d₃ k, h₃.whitney k⟩) (n₃ k)) :
    n₀ + {z ∈ B₀ | Δ.MeetsNear w₀ (fun k => cornerForm 1 (diskExtension (f k))) z}.ncard +
      ∑ a, (n₁ a + {z ∈ B₁ a | Δ.MeetsNear w₀
        (fun k => Bubble.shiftTime (cornerForm 1 (diskExtension (f k))) (s₁ k a)) z}.ncard) +
      ∑ a, (n₂ a + {z ∈ B₂ a | Δ.MeetsNear w₀
        (fun k => Bubble.shiftTime (cornerForm (-I) (diskExtension (f k))) (s₂ k a)) z}.ncard) +
      ∑ a, (n₃ a + {z ∈ B₃ a | Δ.MeetsNear w₀
        (fun k => Bubble.shiftTime (cornerForm 1 (diskExtension (f k))) (s₃ k a)) z}.ncard) ≤
      b := by
  classical
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set Ω : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ univ with hΩ
  obtain ⟨hV, -, -, -⟩ := Δ.data_conditions
  obtain ⟨G, hGo, hwG, hGoff, hGcomp, hGV, hGT, hGD⟩ := Δ.exists_nhds_marked hw₀
  -- the windows as one family
  let κ := Option (Fin m₁ ⊕ Fin m₃) ⊕ Fin m₂
  set r : κ → ℂ := windowTurn with hr_def
  set c : ℕ → κ → ℝ := fun k => windowTime (s₁ k) (s₂ k) (s₃ k) with hc_def
  set h : κ → ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d := fun q k =>
    Bubble.shiftTime (cornerForm (r q) (diskExtension (f k))) (c k q) with hh
  set g : κ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d :=
    Sum.elim (fun o => o.elim (cornerForm 1 (diskExtension U))
      (Sum.elim (fun k => stripForm (d₁ k)) fun k => stripForm (d₃ k)))
      (fun k => stripForm (d₂ k)) with hg_def
  set B : κ → Set (ℝ × ℝ) := Sum.elim (fun o => o.elim B₀ (Sum.elim B₁ B₃)) B₂ with hB_def
  set X : κ → Set (ℝ × ℝ) := Sum.elim (fun o => o.elim {0} fun _ => ∅) fun _ => ∅ with hX_def
  have hr : ∀ q, ‖r q‖ = 1 := norm_windowTurn
  have hcore : ∀ k, h (Sum.inl none) k = cornerForm 1 (diskExtension (f k)) := fun k => by
    funext z
    simp [hh, hr_def, hc_def, windowTurn, windowTime, Bubble.shiftTime]
  -- a small connected set off the values at the points of concentration
  set F : Set D.Surface :=
    ⋃ q, ⋃ z ∈ B q, {p | p ∈ SymmetricProductSpace.points (g q z)} with hF
  have hBf : ∀ q, (B q).Finite := fun q => by
    rcases q with (_ | k | k) | k
    exacts [hB₀, h₁.finite k, h₃.finite k, h₂.finite k]
  have hFf : F.Finite := finite_iUnion fun q => (hBf q).biUnion fun z _ => Multiset.finite_toSet _
  obtain ⟨P, hPo, hPne, hPc, hPsub⟩ :=
    Bubble.exists_isPreconnected_closure_avoid hGo ⟨w₀, hwG⟩ hFf
  have hPG : P ⊆ G := fun p hp => (hPsub (subset_closure hp)).1
  have hPd : P ⊆ divisorPoints Δ := fun p hp => ⟨hGoff p (hPG hp), hGV p (hPG hp)⟩
  have hPcomp : (connectedComponentIn (⋃ a, familySet D.curve a)ᶜ w₀ ∩ P).Nonempty :=
    hPne.imp fun p hp => ⟨hGcomp (hPG hp), hp⟩
  -- the regular point
  obtain ⟨hUW, hUc, hUsm, hUeq⟩ := hU
  let ι := Fin m₁ ⊕ Fin m₂ ⊕ Fin m₃
  set pa : ι → Fin N := Sum.elim (fun _ => i) (Sum.elim (fun _ => j) fun _ => i)
  set pb : ι → Fin N := Sum.elim (fun _ => j) (Sum.elim (fun _ => l) fun _ => l)
  set da : ι → SymmetricProductSpace D.Surface D.d := Sum.elim a₁ (Sum.elim a₂ a₃)
  set db : ι → SymmetricProductSpace D.Surface D.d := Sum.elim b₁ (Sum.elim b₂ b₃)
  set du : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    Sum.elim d₁ (Sum.elim d₂ d₃)
  have hdw : ∀ k, IsWhitneyDisk (torus (range ∘ D.curve (pa k))) (torus (range ∘ D.curve (pb k)))
      (da k) (db k) (du k) := fun k => by
    rcases k with k | k | k
    exacts [h₁.whitney k, h₂.whitney k, h₃.whitney k]
  obtain ⟨p, hpP, hregU, hregd⟩ := Δ.exists_mem_le_ncard_triangle_and_discs hfam
    (u := U) (ψ := c₀) ⟨hUW, hUc, hUsm, hUeq⟩ hdw (φ := fun k => Quot.mk _ ⟨du k, hdw k⟩)
    (fun k => rfl) (fun k => by
      rcases k with k | k | k
      exacts [h₁.holo k, h₂.holo k, h₃.holo k])
    hPo hPne (fun p hp => hGoff p (hPG hp))
  have hpG := hPG hpP
  have hpoff : ∀ a k, p ∉ (range ∘ D.curve a) k := fun a k => D.notMem_circle (hGoff p hpG) a k
  -- finitely many points of each map on each divisor of `P`
  have hcount : ∀ k, ∀ q ∈ P,
      {ζ ∈ ball (0 : ℂ) 1 | q ∈ SymmetricProductSpace.points (diskExtension (f k) ζ)}.Finite ∧
        {ζ ∈ ball (0 : ℂ) 1 |
          q ∈ SymmetricProductSpace.points (diskExtension (f k) ζ)}.ncard ≤ b := fun k q hq => by
    obtain ⟨a, hab', ha⟩ := hb k
    obtain ⟨hfin, hle⟩ := (hf k).count q (hPd hq) a (hGT i j l (ψ k) ha q (hPG hq))
    exact ⟨hfin, by exact_mod_cast hle.trans hab'⟩
  have hball : ∀ (q : κ) (τ : ℝ), ∀ z ∈ Ω,
      discChart (r q) (z.1 + (z.2 + τ : ℝ) * I) ∈ ball (0 : ℂ) 1 := fun q τ z hz =>
    mem_ball_zero_iff.2 (norm_discChart_lt (hr q) (by simpa using hz.1))
  -- the limits
  have hgc : ∀ q, ContinuousOn (g q) S := fun q => by
    rcases q with (_ | k | k) | k
    exacts [continuousOn_cornerForm_diskExtension U norm_one,
      StripDisc.continuousOn_stripForm _, StripDisc.continuousOn_stripForm _,
      StripDisc.continuousOn_stripForm _]
  have hgA : ∀ q, {z ∈ Ω | p ∈ SymmetricProductSpace.points (g q z)}.Finite := fun q => by
    rcases q with (_ | k | k) | k
    · refine Finite.of_finite_image ((Δ.finite_and_ncard_le_of_triangle hfam
        ⟨hUW, hUc, hUsm, hUeq⟩ (hGoff p hpG) (hGV p hpG) (hGT i j l c₀ hn₀ p hpG)).1.subset ?_)
        ((injOn_discChart_shift (hr (Sum.inl none)) 0).mono fun z hz => hz.1)
      rintro ζ ⟨z, hz, rfl⟩
      refine ⟨hball (Sum.inl none) 0 z hz.1, ?_⟩
      simpa [hg_def, hr_def, windowTurn, cornerForm] using hz.2
    · exact (Bubble.finite_and_ncard_preimage_le hV (hpoff i) (hpoff j) (hGV p hpG)
        (hGD i j _ (hn₁ k) p hpG) (h₁.whitney k) rfl (h₁.holo k)).1
    · exact (Bubble.finite_and_ncard_preimage_le hV (hpoff i) (hpoff l) (hGV p hpG)
        (hGD i l _ (hn₃ k) p hpG) (h₃.whitney k) rfl (h₃.holo k)).1
    · exact (Bubble.finite_and_ncard_preimage_le hV (hpoff j) (hpoff l) (hGV p hpG)
        (hGD j l _ (hn₂ k) p hpG) (h₂.whitney k) rfl (h₂.holo k)).1
  have hlim : ∀ q, TendstoLocallyUniformlyOn (fun k z => e (h q k z)) (fun z => e (g q z)) atTop
      (S \ (B q ∪ X q)) := fun q => by
    rcases q with (_ | k | k) | k
    · simpa [hcore, hg_def, hB_def, hX_def] using hlim₀
    · simpa [hh, hr_def, hc_def, hg_def, hB_def, hX_def, windowTurn, windowTime] using h₁.tendsto k
    · simpa [hh, hr_def, hc_def, hg_def, hB_def, hX_def, windowTurn, windowTime] using h₃.tendsto k
    · simpa [hh, hr_def, hc_def, hg_def, hB_def, hX_def, windowTurn, windowTime] using h₂.tendsto k
  have hXΩ : ∀ q, Disjoint (X q) Ω := fun q => by
    rcases q with (_ | k | k) | k <;> simp [hX_def, hΩ]
  have hBP : ∀ q, ∀ z ∈ B q, ∀ p' ∈ closure P, p' ∉ SymmetricProductSpace.points (g q z) :=
    fun q z hz p' hp' hpz => (hPsub hp').2 (mem_iUnion.2 ⟨q, mem_iUnion₂.2 ⟨z, hz, hpz⟩⟩)
  -- no divisor of `P` over the circle, and all of them or none in compact parts
  have hedge : ∀ q k, ∀ z ∈ S, z ∉ Ω → ∀ p' ∈ P, p' ∉ SymmetricProductSpace.points (h q k z) :=
    fun q k z hz hzΩ p' hp' => (hf k).notMem_points_of_norm (hGoff p' (hPG hp'))
      (norm_discChart_eq_one (hr q) (p := (z.1, z.2 + c k q)) ⟨hz.1, mem_univ _⟩
        fun h' => hzΩ ⟨h'.1, mem_univ _⟩)
  have hall : ∀ q k, ∀ P' ⊆ P, IsPreconnected P' → ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ S →
      (∀ p' ∈ P', ∀ z ∈ Q, p' ∈ SymmetricProductSpace.points (h q k z) → z ∈ interior Q) →
        ∀ p' ∈ P', ∀ z ∈ Q, p' ∈ SymmetricProductSpace.points (h q k z) →
          ∀ p'' ∈ P', ∃ z' ∈ interior Q, p'' ∈ SymmetricProductSpace.points (h q k z') :=
    fun q k P' hP' hPc' Q hQ hQS hin p' hp' z hz hpz p'' hp'' =>
      (hf k).forall_exists_mem (hr q) (c k q) (hP'.trans hPd) hPc' hQ hQS hin hp' hz hpz hp''
  have hmain := Bubble.sum_ncard_add_le_of_all_or_none he (h := h) hedge
    (fun q k => hall q k P Subset.rfl hPc) (X := X)
    (fun q => by rcases q with (_ | k | k) | k <;> simp [hX_def]) hXΩ hBf (fun q => ?_) (g := g)
    (fun q => (hgc q).mono sdiff_subset) hlim hBP
    (B' := fun q => {z ∈ B q | Δ.MeetsNear w₀ (h q) z}) (fun _ _ hz => hz.1)
    (fun q z hz δ hδ => hz.2 P hPo hPcomp δ hδ) hpP (m := b) (fun K hK hKX => ?_) hgA
    fun q z hz hpz ρ₀ hρ₀ => ?_
  · -- reading off the multiplicities
    rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_sum_type] at hmain
    rw [show h (Sum.inl none) = fun k => cornerForm 1 (diskExtension (f k)) from funext hcore]
      at hmain
    simp only [hh, hr_def, hc_def, hB_def, hg_def, windowTurn, windowTime, Sum.elim_inl,
      Sum.elim_inr, Option.elim_none, Option.elim_some] at hmain
    have hmain' : _ ≤ (b : ℤ) := Int.ofNat_le.2 hmain
    push_cast at hmain'
    have h0 : n₀ ≤
        ({z ∈ Ω | p ∈ SymmetricProductSpace.points (cornerForm 1 (diskExtension U) z)}.ncard :
          ℤ) := by
      refine (hregU n₀ (hGT i j l c₀ hn₀ p hpG)).trans (Int.ofNat_le.2 ?_)
      refine (ncard_le_ncard ?_ ((hgA (Sum.inl none)).image
        fun z => discChart 1 (z.1 + z.2 * I))).trans (ncard_image_le (hgA (Sum.inl none)))
      intro ζ hζ
      have hn := mem_ball_zero_iff.1 hζ.1
      have hpt : discChart 1 (((stripInv ζ).re : ℂ) + (stripInv ζ).im * I) = ζ := by
        rw [re_add_im, discChart, one_mul, stripMap_stripInv hn]
      refine ⟨((stripInv ζ).re, (stripInv ζ).im),
        ⟨⟨⟨re_stripInv_pos hn, re_stripInv_lt_one hn⟩, mem_univ _⟩, ?_⟩, hpt⟩
      simpa [hg_def, cornerForm, discChart, stripMap_stripInv hn] using hζ.2
    have e₁ := Finset.sum_le_sum (s := Finset.univ) fun (k : Fin m₁) _ =>
      add_le_add (hregd (Sum.inl k) _ (hGD i j _ (hn₁ k) p hpG))
        (le_refl ({z ∈ B₁ k | Δ.MeetsNear w₀ (fun m =>
          Bubble.shiftTime (cornerForm 1 (diskExtension (f m))) (s₁ m k)) z}.ncard : ℤ))
    have e₂ := Finset.sum_le_sum (s := Finset.univ) fun (k : Fin m₂) _ =>
      add_le_add (hregd (Sum.inr (Sum.inl k)) _ (hGD j l _ (hn₂ k) p hpG))
        (le_refl ({z ∈ B₂ k | Δ.MeetsNear w₀ (fun m =>
          Bubble.shiftTime (cornerForm (-I) (diskExtension (f m))) (s₂ m k)) z}.ncard : ℤ))
    have e₃ := Finset.sum_le_sum (s := Finset.univ) fun (k : Fin m₃) _ =>
      add_le_add (hregd (Sum.inr (Sum.inr k)) _ (hGD i l _ (hn₃ k) p hpG))
        (le_refl ({z ∈ B₃ k | Δ.MeetsNear w₀ (fun m =>
          Bubble.shiftTime (cornerForm 1 (diskExtension (f m))) (s₃ m k)) z}.ncard : ℤ))
    simp only [du, Sum.elim_inl, Sum.elim_inr] at e₁ e₂ e₃
    rw [hΩ] at h0
    linarith
  · rcases q with (_ | k | k) | k
    · exact hB₀S
    all_goals simp only [hB_def, hX_def, Sum.elim_inl, Sum.elim_inr, Option.elim_some,
      sdiff_empty]
    exacts [h₁.subset k, h₃.subset k, h₂.subset k]
  · -- distinct windows share no point of a map
    refine (eventually_card_le_of_vertex_windows h₁.drift h₂.drift h₃.drift h₁.moves h₂.moves
      h₃.moves (fun k => hcount k p hpP) hK fun h' =>
        ((hKX (Sum.inl none)) h').2 (by simp [hX_def])).mono fun k hk s hs =>
      hk s fun q hq => ⟨(hs q hq).1, hball q.1 _ q.2 (hs q hq).1.2, (hs q hq).2⟩
  · -- crossings of the limits persist
    have hzB : z ∉ B q := fun hzB => hBP q z hzB p (subset_closure hpP) hpz
    set O := Ω ∩ (B q ∪ ({y ∈ Ω | p ∈ SymmetricProductSpace.points (g q y)} \ {z}))ᶜ
    have hO : O ∈ 𝓝 z := ((isOpen_Ioo.prod isOpen_univ).inter
      ((hBf q).union ((hgA q).subset sdiff_subset)).isClosed.isOpen_compl).mem_nhds
        ⟨hz, fun h => h.elim hzB fun h' => h'.2 rfl⟩
    obtain ⟨ρ, hρ, hρO⟩ := nhds_basis_closedBall.mem_iff.1
      (inter_mem hO (closedBall_mem_nhds z hρ₀))
    have hsub : closedBall z ρ ⊆ S \ (B q ∪ X q) := fun y hy =>
      ⟨prod_mono Ioo_subset_Icc_self Subset.rfl (hρO hy).1.1, fun h => h.elim
        (fun h => (hρO hy).1.2 (Or.inl h)) fun h => disjoint_left.1 (hXΩ q) h (hρO hy).1.1⟩
    refine (Bubble.eventually_exists_mem_of_isOpen he hρ (fun y hy => (hρO hy).1.1)
      ((hgc q).mono (hsub.trans sdiff_subset)) ((hlim q).mono hsub) hPo (hedge q) (hall q) hpP hpz
      fun y hy hpy => ?_).mono fun n ⟨y, hy, hpy⟩ => ⟨y, ⟨(hρO hy.1).2, hy.2⟩, hpy⟩
    refine (hρO (sphere_subset_closedBall hy)).1.2 (Or.inr ⟨⟨(hρO
      (sphere_subset_closedBall hy)).1.1, hpy⟩, fun h : y = z => ?_⟩)
    rw [h, mem_sphere, dist_self] at hy
    exact hρ.ne hy

end FurtherTheory.FloerNaturality
