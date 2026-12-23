/-
The triangles from the crossings in the descent of the twisted surgery triangle to the cores.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.CutTriangle
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedGenerators

/-!
# The spirals of the descent

A crossing of the second curve in the descent on the strand `j` over a level of the period of the
meridian is cut off by the falling graph `b + c + slot j - W θ` of the descent `W`, together with
the core and the crossing of that strand with it: the triangle winds round the band as often as
the label says.  Over the other bands lie the small triangles under the translates.  So the
crossing tuples of the descent, the second corners and the tuples of the cores are in cut
position.

## Main definitions

* `KnotFloer.SurgeryFormula.descentLevel`: the falling graph.
* `KnotFloer.SurgeryFormula.spiralCorner`: the parameters of the second corner of a strand.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.isCutPosition_spiral`: the cut position.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.band_spiral_start`, `band_spiral_top`: the vertices.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy (bandDeriv)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The falling graph of the descent on the strand `j` at the base `b`. -/
def descentLevel (q m a : ℕ) (ε b : ℝ) (j : ℤ) (θ : ℝ) : ℝ :=
  b + slotLevel q ε j - twistDescent m a θ

/-- The parameters of the second corner of the strand `k` of slope `N / q`: the strand at the
middle height and the zeros of the translates at the half turn. -/
def spiralCorner {t : ℕ} (μ : Fin (t + 1)) (a₀ δ₀ : ℝ) (q : ℕ) (N : ℤ) (k : Fin q) :
    Fin (t + 1) → Circle :=
  update (fun _ => Circle.exp π) μ (strandParam a₀ δ₀ q N (k : ℕ) 0)

/-- Left of the turns the strand is the graph of the descent. -/
theorem twistLevel_eq_descentLevel {q : ℕ} {n : ℤ} {m a : ℕ} {ε b : ℝ} {j : ℤ} {θ : ℝ}
    (h : θ ≤ 5 / 8) : twistLevel q n m a ε b j θ = descentLevel q m a ε b j θ := by
  rw [twistLevel, turnLevel_of_le h, descentLevel]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

omit [RiemannSurface S] in
/-- The angle of a tuple of the cores is a level of the meridian. -/
theorem exists_coreLevel_mem {ρ : Fin (t + 1) → Circle}
    (hρ : IsCrossingTuple (range ∘ F.lower) F.core ρ) :
    ∃ i, coreLevel F.s₀ (ρ F.μ) ∈ F.level F.μ i := by
  obtain ⟨p, hp⟩ := hρ
  exact ⟨p F.μ, core_mem_lower_iff.1 (hp F.μ)⟩

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  {ρ : Fin (t + 1) → Circle} (hρ : IsCrossingTuple (range ∘ F.lower) F.core ρ) [NeZero m]
  (k : Fin q) (l : ZMod m)

include D hρ

omit [RiemannSurface S] in
/-- The value of the descent at a crossing is inside its range, off the middle one, and the
crossing is where it is taken. -/
theorem spiral_height_spec :
    b + c + slotLevel q ε (descentStrand q a k l) - coreLevel F.s₀ (ρ F.μ) ∈
        Ioo 0 ((m : ℝ) * (2 * π)) ∧
      b + c + slotLevel q ε (descentStrand q a k l) - coreLevel F.s₀ (ρ F.μ) ≠
        π * (2 * a + 1) ∧
      descentHeight m a (b + c + slotLevel q ε (descentStrand q a k l) -
          coreLevel F.s₀ (ρ F.μ)) ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧
      twistDescent m a (descentHeight m a (b + c + slotLevel q ε (descentStrand q a k l) -
          coreLevel F.s₀ (ρ F.μ))) =
        b + c + slotLevel q ε (descentStrand q a k l) - coreLevel F.s₀ (ρ F.μ) := by
  obtain ⟨i, hi⟩ := exists_coreLevel_mem hρ
  obtain ⟨h1, h2⟩ := D.descentHeight_spec hi (descentStrand_mem (a := a) k l)
  refine ⟨(D.descent_mem_iff hi _).2 (descentStrand_mem k l), fun e => ?_, h1, ?_⟩
  · exact D.level_ne_slot hi (d := c) ⟨le_rfl, D.neg.le⟩ (descentStrand q a k l)
      (-(2 * a + 1)) (by push_cast; linarith)
  · rw [twistLevel_eq_descentLevel (by linarith [h1.2]), descentLevel] at h2
    linarith

/-- **The cut position of a spiral.** -/
theorem isCutPosition_spiral :
    F.IsCutPosition (fractionalFamily F δ) ρ
      (descentLevel q m a ε (b + c) (descentStrand q a k l)) (coreLevel F.s₀ (ρ F.μ))
      (descentHeight m a (b + c + slotLevel q ε (descentStrand q a k l) -
        coreLevel F.s₀ (ρ F.μ))) := by
  set j := descentStrand q a k l with hj
  set x₀ := coreLevel F.s₀ (ρ F.μ)
  set θ := descentHeight m a (b + c + slotLevel q ε j - x₀)
  obtain ⟨hv, hv', hθ, he⟩ : _ ∧ _ ∧ θ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ _ :=
    spiral_height_spec D hρ k l
  have hC : ∀ u, descentLevel q m a ε (b + c) j u = x₀ ↔
      twistDescent m a u = b + c + slotLevel q ε j - x₀ := fun u => by
    rw [descentLevel]
    constructor <;> intro h <;> linarith
  have hCs : ContDiff ℝ 1 (descentLevel q m a ε (b + c) j) :=
    (contDiff_const.sub contDiff_twistDescent).of_le (by exact_mod_cast le_top)
  refine ⟨hρ, exp_coreLevel _ _, hCs, fun u w huw => ?_, fun u => ⟨fun h => ?_, ?_⟩, ?_,
    fun h => hv' ?_, abs_lt.2 ⟨by linarith [hθ.1], hθ.2⟩,
    fun i hi s => fractionalFamily_exp δ hi s, fun i hi p hp u h => ?_, ?_, fun u hu => ?_⟩
  · simp only [descentLevel]
    linarith [monotone_twistDescent D.turns_lt huw]
  · have hw := (hC u).1 h
    refine (existsUnique_twistDescent D.turns_lt hv hv').unique
      ⟨⟨not_le.1 fun hle => ?_, not_le.1 fun hle => ?_⟩, hw⟩ ⟨hθ, he⟩
    · rw [twistDescent_of_le hle] at hw
      linarith [hv.1]
    · rw [twistDescent_of_ge hle] at hw
      linarith [hv.2]
  · rintro rfl
    exact (hC θ).2 he
  · obtain ⟨hl', hr'⟩ := twistDescent_side D.turns_lt hv he
    have hz : θ ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4)) ∪ Ioo (1 / 4 : ℝ) (1 / 2) :=
      (lt_or_gt_of_ne hv').imp hl' hr'
    rw [show descentLevel q m a ε (b + c) j = fun u => b + c + slotLevel q ε j -
      twistDescent m a u from rfl, deriv_const_sub]
    exact neg_neg_iff_pos.2 (deriv_twistDescent_pos D.turns_lt hz)
  · rw [← he, show descentHeight m a _ = (0 : ℝ) from h,
      twistDescent_middle ⟨by norm_num, by norm_num⟩]
  · rw [fractionalFamily_self] at h
    exact D.second.curve.band_ne D.second.strands D.second.frame D.second.injective D.second.gap
      D.second.slots hi (hp.trans (by norm_num)) u h.symm
  · refine ⟨range fun i : ℤ => slotLevel q ε i - slotLevel q ε j, countable_range _,
      fun p hp h => ?_⟩
    rw [fractionalFamily_self] at h
    obtain ⟨i, hi⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
      D.second.injective (hp.trans (by norm_num))).1 h
    refine ⟨i, ?_⟩
    rw [hi, twistLevel_eq_descentLevel (by linarith [(abs_le.1 hp).2])]
    simp only [descentLevel]
    ring
  · have hu' : |u| ≤ 3 / 4 := hu.trans (by norm_num)
    have hul : u ≤ 5 / 8 := by linarith [(abs_le.1 hu).2]
    obtain ⟨v, hvu⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
      D.second.injective (s := descentLevel q m a ε (b + c) j u) hu').2
        ⟨j, (twistLevel_eq_descentLevel hul).symm⟩
    obtain ⟨w, rfl, i, hi⟩ := D.second.curve.exists_window_of_eq D.second.strands D.second.frame
      D.second.injective hu' hvu
    rw [← D.second.strands.add_mul] at hi
    have hji : (n + q * m) * w + i * q = j := (D.second.strands.strictMono u).injective
      (hi.symm.trans (twistLevel_eq_descentLevel hul).symm)
    refine ⟨_, -((q : ℝ) / δ₀),
      neg_ne_zero.2 (div_ne_zero (by exact_mod_cast D.first.strands.pos.ne') D.first.frame.pos.ne'),
      by rw [fractionalFamily_self]; exact hvu, ?_⟩
    rw [fractionalFamily_self,
      D.second.curve.velocity_exp_band D.second.strands D.second.frame D.second.injective w
        (hu.trans_lt (by norm_num)),
      ← (F.isBand F.μ).bandDeriv_periodic_int i, ← D.second.strands.add_mul, hji,
      twistLevel_eq_descentLevel hul]
    have hd : deriv (twistLevel q n m a ε (b + c) ((n + q * m) * w)) u =
        deriv (descentLevel q m a ε (b + c) j) u := by
      have e : (fun x => twistLevel q n m a ε (b + c) j x) =ᶠ[𝓝 u]
          descentLevel q m a ε (b + c) j := by
        filter_upwards [Iio_mem_nhds (show u < 5 / 8 by linarith [(abs_le.1 hu).2])] with x hx
        exact twistLevel_eq_descentLevel hx.le
      rw [← e.deriv_eq, ← hji, funext fun x => D.second.strands.add_mul _ i x, deriv_add_const]
    rw [hd, ← Complex.real_smul, ← map_smul]
    simp

variable {P : Type*} {cP : P → Fin (t + 1)} {X : P → ℝ → ℝ}
  (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2)

omit hρ

/-- **The first vertex** is the tuple of the second family of the tuple, the residue and the
label. -/
theorem band_spiral_start
    (τ : {τ : Fin (t + 1) → Circle // IsCrossingTuple (range ∘ F.lower) F.core τ})
    (i : Fin (t + 1)) :
    F.band i (F.cutLevel τ.1 (coreLevel F.s₀ (τ.1 F.μ)) i,
        F.cutHeight τ.1 (coreLevel F.s₀ (τ.1 F.μ)) (descentHeight m a
          (b + c + slotLevel q ε (descentStrand q a k l) - coreLevel F.s₀ (τ.1 F.μ))) i) =
      fractionalFamily F δ i ((D.twistTuple hX hη (.inr ((τ, k), l))).1 i) := by
  rcases eq_or_ne i F.μ with rfl | hi
  · obtain ⟨i', hi'⟩ := exists_coreLevel_mem τ.2
    obtain ⟨h1, h2⟩ := D.descentHeight_spec hi' (descentStrand_mem (a := a) k l)
    rw [fractionalFamily_self, WindingFrame.cutLevel, WindingFrame.cutHeight, if_pos rfl,
      if_pos rfl]
    simp only [twistTuple, meridianEquiv, secondCrossings, update_self, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.ofBijective_apply, twistCrossing, crossingParam,
      Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.subtypeEquivRight_apply]
    rw [D.second.apply_strandParam _ (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩), h2]
  · simp only [twistTuple, update_of_ne hi]
    conv_rhs => rw [← (isCutPosition_spiral D τ.2 k l).exp_cutLevel i, fractionalFamily_exp δ hi]
    rw [WindingFrame.cutHeight, if_neg hi]

omit [RiemannSurface S] [NeZero m] in
/-- **The second vertex** is the corner of the strand of the residue. -/
theorem band_spiral_top (i : Fin (t + 1)) :
    F.band i (F.cutVertex (descentLevel q m a ε (b + c) (descentStrand q a k l)) i, 0) =
      fractionalFamily F δ i (spiralCorner F.μ a₀ δ₀ q (n + q * m) k i) := by
  rcases eq_or_ne i F.μ with rfl | hi
  · rw [fractionalFamily_self, spiralCorner, update_self, WindingFrame.cutVertex, if_pos rfl,
      D.second.apply_strandParam _ (by norm_num), twistLevel_eq_descentLevel (by norm_num),
      descentLevel, descentLevel, descentStrand, mul_comm (q : ℤ),
      slotLevel_add_mul D.first.strands.pos, ← add_assoc (b + c), add_sub_right_comm]
    exact (F.isBand F.μ).periodic_int _ _ _
  · rw [spiralCorner, update_of_ne hi, fractionalFamily_exp δ hi, WindingFrame.cutVertex,
      if_neg hi, translateHeight, Real.sin_pi, zero_div]

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
