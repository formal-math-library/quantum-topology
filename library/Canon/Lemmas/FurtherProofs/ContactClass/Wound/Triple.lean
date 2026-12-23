/-
Lemmas only: the triple diagrams of the wound family of a winding frame.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerAnalysis.SURG.WindingTriple
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Family

/-!
# The triple of the wound family

The lower circles, the wound family and the cores of a winding frame form a triple diagram with
any basepoint off the three families.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.IsWoundProfile.triple`: the triple.
* `FloerAnalysis.Surgery.WindingFrame.woundTheta`: the distinguished point of the wound family and
  the cores.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

/-- The distinguished common point `Θ` of the tori of the wound family and of the cores. -/
def woundTheta {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)
    (f : ℝ → ℝ) : SymmetricProductSpace S d :=
  SymmetricProductSpace.mk fun j => F.wound f j (Circle.exp (F.thetaAngle j))

/-- The distinguished point is on both tori. -/
theorem woundTheta_mem {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    (F : WindingFrame S d) (f : ℝ → ℝ) :
    F.woundTheta f ∈ torus (range ∘ F.wound f) ∩ torus (range ∘ F.core) := by
  refine ⟨⟨_, fun j => mem_range_self _, rfl⟩, ⟨_, fun j => ?_, rfl⟩⟩
  simp only [comp_apply, thetaAngle]
  split_ifs with h
  · subst h
    exact ⟨Circle.exp (F.s₀ + f 0), by rw [F.core_exp, F.wound_self_exp f (by simp)]⟩
  · refine ⟨Circle.exp π, ?_⟩
    rw [F.core_exp, F.wound_exp f h]
    simp [translateHeight]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {δ : ℝ} {f : ℝ → ℝ} {w : S}

/-- The triple diagram of the lower circles, the wound family and the cores with the basepoint `w`
off the three families. -/
def IsWoundProfile.triple (hf : F.IsWoundProfile δ f)
    (hw : w ∉ circleSet F.lower ∪ circleSet (F.wound f) ∪ circleSet F.core) : MultiDiagram 3 where
  two_le := by norm_num
  genus := d
  k := 1
  d := d
  d_add_one := rfl
  d_pos := F.μ.pos
  Surface := S
  isOfType := F.isOfType
  curve := ![F.lower, F.wound f, F.core]
  w := fun _ => w
  curve_isSmoothEmbedding := by
    intro i
    fin_cases i
    exacts [F.lower_isSmoothEmbedding, F.isSmoothEmbedding_wound hf.isShift,
      F.isSmoothEmbedding_core]
  curve_disjoint := by
    intro i
    fin_cases i
    exacts [F.lower_disjoint, (F.isCurveFamily_wound hf.isShift).disjoint,
      F.isCurveFamily_core.disjoint]
  transverse := by
    have hflip : ∀ {x y : ℂ}, ((starRingEnd ℂ) x * y).im ≠ 0 → ((starRingEnd ℂ) y * x).im ≠ 0 :=
      fun h => by
        rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
        exact fun h' => h (by linarith)
    intro i j hij m m' s u he
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, hf.crosses_lower m m' s u he, F.crosses_lower_core m m' s u he,
      hflip (hf.crosses_lower m' m u s he.symm), absurd rfl hij,
      crosses_wound_core hf.isShift m m' s u he, hflip (F.crosses_lower_core m' m u s he.symm),
      hflip (crosses_wound_core hf.isShift m' m u s he.symm), absurd rfl hij]
  no_triple_point := by
    intro i j l hij hjl hil m m' m''
    have key : ∀ m m' m'' x, x ∈ range (F.lower m) → x ∈ range (F.wound f m') →
        x ∉ range (F.core m'') := by
      rintro m m' m'' x ⟨s, rfl⟩ ⟨u, hu⟩ ⟨v, hv⟩
      exact hf.lower_ne (hu.trans hv.symm) hv.symm
    refine eq_empty_of_forall_notMem fun x hx => ?_
    fin_cases i <;> fin_cases j <;> fin_cases l
    all_goals first
      | exact absurd rfl hij
      | exact absurd rfl hjl
      | exact absurd rfl hil
      | exact key _ _ _ x hx.1.1 hx.1.2 hx.2
      | exact key _ _ _ x hx.1.1 hx.2 hx.1.2
      | exact key _ _ _ x hx.1.2 hx.1.1 hx.2
      | exact key _ _ _ x hx.1.2 hx.2 hx.1.1
      | exact key _ _ _ x hx.2 hx.1.1 hx.1.2
      | exact key _ _ _ x hx.2 hx.1.2 hx.1.1
  w_injective := fun _ _ _ => Subsingleton.elim _ _
  w_notMem := fun _ i => by
    simp only [mem_union, not_or] at hw
    fin_cases i
    exacts [hw.1.1, hw.1.2, hw.2]
  component := by
    intro i p hp
    refine ⟨0, ?_, fun m _ => Subsingleton.elim _ _⟩
    have h : ∀ C : Set S, IsPreconnected Cᶜ → p ∉ C → w ∉ C → w ∈ connectedComponentIn Cᶜ p :=
      fun C hC hp hq => hC.subset_connectedComponentIn hp subset_rfl hq
    simp only [mem_union, not_or] at hw
    fin_cases i
    exacts [h _ F.lower_isPreconnected hp hw.1.1, h _ (isPreconnected_wound hf.isShift) hp hw.1.2,
      h _ F.core_isPreconnected hp hw.2]

end FloerAnalysis.Surgery.WindingFrame

end
