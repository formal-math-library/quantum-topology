/-
A Morse function in normal form about its critical points of index two.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Morse.OrderedValues
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.Data
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SaddleBoxes
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.IndexShift
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SaddleCoordinates

/-!
# Box data exist

A closed oriented four-manifold has a self-indexing Morse function with a gradient-like field none
of whose orbits runs to a zero of equal or smaller index.  Rescaled about the value two it is the
function of box data: in boxes about the points of index two it is `‖y‖² - ‖x‖²`, and the levels
`∓ a` are cuts with exactly the zeros of index at most one, respectively two, below.

## Main results

* `HandleCalculus.Trisect.isMorseFunction_affine`: affine changes of Morse functions.
* `HandleCalculus.Trisect.exists_isBoxData`: box data exist.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- An increasing affine change of a Morse function is one. -/
theorem isMorseFunction_affine {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {g : M → ℝ}
    (hg : IsMorseFunction (𝓡 n) g) (a : ℝ) {c : ℝ} (hc : 0 < c) :
    IsMorseFunction (𝓡 n) fun x => a + c * g x := by
  refine ⟨contMDiff_const.add (contMDiff_const.mul hg.1), fun p hp => ?_⟩
  have hpg := (isCriticalPoint_affine_iff (hg.1.mdifferentiableAt (by simp)) a hc.ne').1 hp
  obtain ⟨hi, h2, -, hnd⟩ := hg.2 p hpg
  refine ⟨hi, contMDiffAt_const.add (contMDiffAt_const.mul h2), hp, fun u hu => hnd u fun v => ?_⟩
  set G := g ∘ (extChartAt (𝓡 n) p).symm
  have e1 : fderiv ℝ ((fun x => a + c * g x) ∘ (extChartAt (𝓡 n) p).symm) = c • fderiv ℝ G := by
    funext y
    rw [show (fun x => a + c * g x) ∘ (extChartAt (𝓡 n) p).symm = fun z => a + (c • G) z from rfl,
      fderiv_const_add]
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) c) y
  have hu' := hu v
  rw [chartHessian, e1, fderiv_const_smul_field (f := fderiv ℝ G) c] at hu'
  exact (mul_eq_zero.1 hu').resolve_left hc.ne'

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M]

/-- **Box data exist**, with all zeros linear, the two levels cuts of the indices at most one and
at most two, boxes at exactly the zeros of index two and no orbit from a zero of index at least
two into another one of index two. -/
theorem exists_isBoxData (o : ManifoldOrientation (𝓡 4) M) :
    ∃ (f : M → ℝ) (X : M → E4) (φ : ℝ → M → M) (m : ℕ) (C : Fin m → ℂ × ℂ → M) (a : ℝ),
      IsBoxData f X φ C a ∧ (∀ p, X p = 0 → ∃ i, IsLinearZero X p i) ∧
      IsFlowCut X (fun x => f x + a) ∧ IsFlowCut X (fun x => f x - a) ∧
      (∀ p i, IsLinearZero X p i → (f p + a < 0 ↔ i ≤ 1) ∧ (f p - a < 0 ↔ i ≤ 2)) ∧
      (∀ p, IsLinearZero X p 2 ↔ ∃ i, C i 0 = p) ∧
      ∀ x p q i, IsLinearZero X p i → 2 ≤ i → IsLinearZero X q 2 →
        Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) → x = q := by
  obtain ⟨f₀, X₀, hf₀, hX₀⟩ := exists_isMorseFunction_isGradientLike 4 M
  obtain ⟨X, hX, -, hnear, hlin, hgen⟩ :=
    GeneralPosition.exists_isPseudoGradient_generic_of_isLinearZero hf₀
    (isPseudoGradient_of_isGradientLike hX₀) (fun _ hp => hX₀.exists_isLinearZero hp)
    isClosed_empty fun _ _ => notMem_empty _
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX.contMDiff_field
  have hgl : IsGradientLike f₀ X := by
    refine ⟨hX.contMDiff_field, hX.pos, fun p hp => ?_⟩
    obtain ⟨i, χ, hχ, hl⟩ := hX₀.2.2 p hp
    obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (hnear p hp)
    refine ⟨i, χ.restr U, hχ.restr hUo hpU fun _ _ => rfl, fun x hx l => ?_⟩
    rw [χ.restr_source' U hUo] at hx
    rw [hU x hx.2]
    exact hl x hx.1 l
  obtain ⟨g, hg, hgX, -, -⟩ := exists_isSelfIndexing_of_index_lt hf₀ hgl hφ
    fun x a b i j ha hb hab h1 h2 hi hj => by
      by_contra hle
      have hxb := hgen φ hφ x a b i j (hgl.isLinearZero_of_hasMorseIndex ha hi)
        (hgl.isLinearZero_of_hasMorseIndex hb hj) (not_lt.1 hle) h1 h2
      have e : ∀ t, φ t x = x := fun t =>
        hφ.eq_self_of_field_eq_zero hX.contMDiff_field (hxb ▸ hX.eq_zero b hb) t
      simp only [e, tendsto_const_nhds_iff] at h1
      exact hab (h1.symm.trans hxb)
  have hgp : IsPseudoGradient g X := isPseudoGradient_of_isGradientLike hgX
  have hval : ∀ {p i}, IsLinearZero X p i →
      IsCriticalPoint (𝓡 4) g p ∧ HasMorseIndex 4 g p i ∧ g p = i := fun {p i} h => by
    have hp := hgX.isCriticalPoint_of_field_eq_zero h.field_eq_zero
    obtain ⟨j, hj, e⟩ := hg.2 p hp
    obtain rfl := h.unique (hgX.isLinearZero_of_hasMorseIndex hp hj)
    exact ⟨hp, hj, e⟩
  have hfin : {p | IsLinearZero X p 2}.Finite :=
    hg.1.finite_setOf_isCriticalPoint.subset fun p hp => (hval hp).1
  set P : Fin hfin.toFinset.card → M := fun i => (hfin.toFinset.equivFin.symm i : M)
  have hP : ∀ p, IsLinearZero X p 2 ↔ ∃ i, P i = p := fun p => by
    refine ⟨fun hp => ⟨hfin.toFinset.equivFin ⟨p, hfin.mem_toFinset.2 hp⟩, by simp [P]⟩, ?_⟩
    rintro ⟨i, rfl⟩
    exact hfin.mem_toFinset.1 (hfin.toFinset.equivFin.symm i).2
  choose S hSp _ using fun i => exists_saddleData (F := g) (V := X) o hgX hg.1.1
    (hval ((hP (P i)).2 ⟨i, rfl⟩)).1 (by
      obtain ⟨-, χ, hχ⟩ := (hval ((hP (P i)).2 ⟨i, rfl⟩)).2.1
      exact hχ.hessianIndex_eq (by norm_num) ((hg.1.1 _).of_le (WithTop.coe_le_coe.2 le_top)))
  have hinj : Injective fun i => (S i).point := fun i j e => by
    simp only [hSp] at e
    exact hfin.toFinset.equivFin.symm.injective (Subtype.ext e)
  obtain ⟨ε₀, hε₀, hrad, hboxes⟩ := exists_forall_isFlowBox hgX hφ S hinj
  set r := min ε₀ 1
  have hr : 0 < r := lt_min hε₀ one_pos
  obtain ⟨hbox, hdis⟩ := hboxes r r hr hr (min_le_left _ _) (min_le_left _ _)
  set k := (r ^ 2)⁻¹
  have hk : 1 ≤ k := one_le_inv₀ (by positivity) |>.2 (pow_le_one₀ hr.le (min_le_right _ _))
  have hk0 : 0 < k := one_pos.trans_le hk
  set f : M → ℝ := fun x => -2 * k + k * g x
  have hfm : IsMorseFunction (𝓡 4) f := isMorseFunction_affine hg.1 _ hk0
  have hcrit : ∀ p, IsCriticalPoint (𝓡 4) f p ↔ IsCriticalPoint (𝓡 4) g p := fun p =>
    isCriticalPoint_affine_iff (hg.1.1.mdifferentiableAt (by simp)) _ hk0.ne'
  have hdiff : ∀ (b : ℝ) x, differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => f y + b) x (X x) =
      k * differential (𝓡 4) 𝓘(ℝ, ℝ) g x (X x) := fun b x => by
    have d := hφ.hasDerivAt_comp (hg.1.1.mdifferentiable (by simp)) x 0
    rw [hφ.map_zero] at d
    exact hφ.differential_eq_of_hasDerivAt
      ((contMDiff_const.add (contMDiff_const.mul hg.1.1)).add contMDiff_const)
      (((d.const_mul k).const_add (-2 * k)).add_const b)
  have hfX : IsPseudoGradient f X := ⟨hX.contMDiff_field,
    fun p hp => hgp.eq_zero p ((hcrit p).1 hp), fun x hx => by
      have := hdiff 0 x
      simp only [add_zero] at this
      rw [this]
      exact mul_pos hk0 (hgp.pos x fun hc => hx ((hcrit x).2 hc))⟩
  -- a level strictly between two values of critical points is a cut
  have hcut : ∀ b : ℝ, (∀ i : ℕ, -2 * k + k * i + b ≠ 0) → IsFlowCut X fun x => f x + b := by
    refine fun b hb => ⟨hfm.1.add contMDiff_const, fun x hx => ?_⟩
    rw [hdiff b x]
    refine mul_pos hk0 (hgp.pos x fun hc => ?_)
    obtain ⟨i, -, e⟩ := hg.2 x hc
    exact hb i (by rw [← e]; exact hx)
  have hnat : ∀ i : ℕ, (i : ℝ) ≤ 1 ∨ (i : ℝ) = 2 ∨ 3 ≤ (i : ℝ) := fun i => by
    rcases le_or_gt i 2 with h | h
    · interval_cases i <;> norm_num
    · exact Or.inr (Or.inr (by exact_mod_cast h))
  refine ⟨f, X, φ, _, fun i => (S i).box r r, 1 / 8, ⟨hfm, hfX, hφ, by norm_num, by norm_num, hbox,
    fun i z hz => ?_, hdis, fun p hp h1 h2 => ?_⟩, hlin,
    hcut _ fun i e => ?_, ?_, fun p i hp => ?_, fun p => ?_, fun x p q i hp hi hq h1 h2 =>
      hgen φ hφ x p q i 2 hp hq hi h1 h2⟩
  · have hq : ‖((r • z.1, r • z.2) : ℂ × ℂ)‖ ≤ (S i).radius :=
      (S i).norm_scale_le_radius hr.le hr.le
        ((mul_le_mul_of_nonneg_left (min_le_left _ _) two_pos.le).trans (hrad i))
        ((mul_le_mul_of_nonneg_left (min_le_left _ _) two_pos.le).trans (hrad i)) hz.1.le hz.2.le
    show -2 * k + k * g ((S i).embed (r • z.1, r • z.2)) = _
    rw [(S i).apply_embed hq, SaddleData.height, hSp i,
      (hval ((hP (P i)).2 ⟨i, rfl⟩)).2.2, norm_smul, norm_smul, Real.norm_of_nonneg hr.le]
    simp only [k]
    field_simp
    push_cast
    ring
  · obtain ⟨i, hi, e⟩ := hg.2 p ((hcrit p).1 hp)
    have hv : f p = -2 * k + k * i := by simp only [f, e]
    rcases hnat i with h | h | h
    · nlinarith
    · have hi2 : i = 2 := by exact_mod_cast h
      subst hi2
      obtain ⟨l, hl⟩ := (hP p).1 (hgX.isLinearZero_of_hasMorseIndex ((hcrit p).1 hp) hi)
      exact ⟨l, by rw [(S l).box_zero, hSp l, hl]⟩
    · nlinarith
  · rcases hnat i with h | h | h
    · nlinarith
    · rw [h] at e; linarith
    · nlinarith
  · have hc := hcut (-(1 / 8)) fun i e => by
      rcases hnat i with h | h | h
      · nlinarith
      · rw [h] at e; linarith
      · nlinarith
    simpa only [sub_eq_add_neg] using hc
  · obtain ⟨-, -, e⟩ := hval hp
    have hv : f p = -2 * k + k * i := by simp only [f, e]
    rw [hv]
    rcases le_or_gt i 1 with h1 | h1
    · have : (i : ℝ) ≤ 1 := by exact_mod_cast h1
      exact ⟨iff_of_true (by nlinarith) h1, iff_of_true (by nlinarith) (by omega)⟩
    · refine ⟨iff_of_false (fun hlt => ?_) (by omega), ?_⟩
      · have : (2 : ℝ) ≤ i := by exact_mod_cast h1
        nlinarith
      · rcases eq_or_lt_of_le (show 2 ≤ i from h1) with rfl | h2
        · exact iff_of_true (by push_cast; linarith) le_rfl
        · refine iff_of_false (fun hlt => ?_) (by omega)
          have : (3 : ℝ) ≤ i := by exact_mod_cast h2
          nlinarith
  · simp only [(S _).box_zero, hSp]
    exact hP p

end HandleCalculus.Trisect

end
