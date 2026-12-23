/-
Signs of the operators over the cylinder over an orbifold with given limits and small weights.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CoherentLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SmallShifts

/-!
# Signs for given limits

Let finitely many terms of order zero over a slice be given.  With a small weight, the operators
over the cylinder whose limits are these terms or their complex linear parts have regular ends.
They have signs which multiply if the cylinder is cut, which do not jump as the weight changes, and
which are the complex signs between complex linear parts.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.AreLimitSigns`: such signs.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.exists_areLimitSigns`: they exist.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.SliceDatum

open InstantonKnot (IsMultiple Multiplies OrientsMoving complexSigns)

attribute [local instance] trivialAction

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm} {ι : Type*} {x : ι → N.ZeroTerm} {ε ε₀ : ℝ}
  {ς : ι ⊕ ι → ι ⊕ ι → N.WeightSigns}

/-- The terms `x` and their complex linear parts, with the weight `exp (ε t)`. -/
def UnitForm.limit (v : N.UnitForm) (x : ι → N.ZeroTerm) (ε : ℝ) (s : ι ⊕ ι) : N.ZeroTerm :=
  N.weightedTerm (s.elim x fun i => v.complexPart (x i)) ε

/-- For the weights `exp (ε t)` with `ε ≤ ε₀` the operators over the cylinder whose limits are the
terms `x` or their complex linear parts have the **coherent signs** `ς`. -/
structure AreLimitSigns (v : N.UnitForm) (x : ι → N.ZeroTerm) (ε₀ : ℝ)
    (ς : ι ⊕ ι → ι ⊕ ι → N.WeightSigns) : Prop where
  pos : 0 < ε₀
  isInvertible {ε : ℝ} : ε ∈ Ioc 0 ε₀ → ∀ s, (N.line (.const ℝ (v.limit x ε s))).IsInvertible
  orientsMoving (s t : ι ⊕ ι) : ∃ D, OrientsMoving D (fun ε : Ioc 0 ε₀ =>
    N.lines (-1) (v.limit x ε s) (v.limit x ε t)) fun ε => ς s t ε
  multiplies {ε : ℝ} : ε ∈ Ioc 0 ε₀ → ∀ r s t, ∀ᶠ a : Ioi (0 : ℝ) in atTop,
    Multiplies atTop (N.cuts (-1) (by norm_num) a) 1
      (N.lines (-1) (v.limit x ε r) (v.limit x ε t)) (ς r t ε)
      (N.lines (-1) (v.limit x ε r) (v.limit x ε s)) (ς r s ε)
      (N.lines (-1) (v.limit x ε s) (v.limit x ε t)) (ς s t ε)
  isMultiple {ε : ℝ} : ε ∈ Ioc 0 ε₀ → ∀ i j : ι,
    IsMultiple 1 (N.lines (-1) (v.limit x ε (.inr i)) (v.limit x ε (.inr j)))
      (ς (.inr i) (.inr j) ε) (complexSigns v.jetStructure v.lpStructure)

private theorem continuous_limit (s : ι ⊕ ι) : Continuous fun ε => v.limit x ε s :=
  continuous_const.sub (continuous_id.smul continuous_const)

private theorem line_comp_jetStructure (s : ι ⊕ ι) (hs : s ∈ range Sum.inr) :
    N.line (.const ℝ (v.limit x ε s)) ∘L v.jetStructure =
      v.lpStructure ∘L N.line (.const ℝ (v.limit x ε s)) := by
  obtain ⟨i, rfl⟩ := hs
  exact QuaternionBundle.Cobordism.line_sub_comp_jetStructure v (x i) ε

/-- The signs are coherent for each of the weights. -/
theorem AreLimitSigns.areCoherentSigns (h : AreLimitSigns v x ε₀ ς) (hε : ε ∈ Ioc 0 ε₀) :
    AreCoherentSigns v (v.limit x ε) (range .inr) fun s t => ς s t ε where
  isInvertible := h.isInvertible hε
  line_comp_jetStructure hs := line_comp_jetStructure _ hs
  orients s t := (h.orientsMoving s t).elim fun _ h => h.orients ⟨ε, hε⟩
  multiplies := h.multiplies hε
  isMultiple := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact h.isMultiple hε i j

/-- **Coherent signs for given limits** exist. -/
theorem exists_areLimitSigns [Finite ι] [Nonempty ι] (v : N.UnitForm) (x : ι → N.ZeroTerm) :
    ∃ ε₀ ς, AreLimitSigns v x ε₀ ς := by
  have h1 (s : ι ⊕ ι) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (N.line (.const ℝ (v.limit x ε s))).IsInvertible :=
    eventually_isInvertible_line_sub_smul _
  obtain ⟨ε₀, hε₀, hi⟩ := exists_forall_mem_Ioc (eventually_all.2 h1)
  have : SimplyConnectedSpace (Ioc 0 ε₀) :=
    haveI := (convex_Ioc 0 ε₀).contractibleSpace ⟨ε₀, right_mem_Ioc.2 hε₀⟩
    inferInstance
  have : LocallyPathConnectedSpace (Ioc 0 ε₀) := (convex_Ioc 0 ε₀).locallyPathConnectedSpace
  have hε : (-1 : ℝ) * -1 = 1 := by norm_num
  obtain ⟨σ, hσ⟩ := exists_isNormalLine_one (hi ε₀ (right_mem_Ioc.2 hε₀))
    (line_comp_jetStructure (v := v)) (range_nonempty _)
  have hm (s t : ι ⊕ ι) := exists_isMoving_lines hε
    ((continuous_limit (v := v) (x := x) s).comp (continuous_subtype_val (p := (· ∈ Ioc 0 ε₀))))
    ((continuous_limit (v := v) (x := x) t).comp continuous_subtype_val) fun ε =>
      (isGlueing_lines hε (β := v.limit x ε) (hi ε ε.2) 1 s s t).whole
  obtain ⟨ς, h3, -, h4⟩ := hσ.exists_orientsMoving_given
    (z₀ := (⟨ε₀, right_mem_Ioc.2 hε₀⟩ : Ioc 0 ε₀))
    (𝒟 := fun (ε : Ioc 0 ε₀) s t => N.lines (-1) (v.limit x ε s) (v.limit x ε t))
    (τ := fun _ _ _ => complexSigns v.jetStructure v.lpStructure)
    (fun ε => isLineAction (v.limit x ε))
    (fun ε r s t => .of_forall fun a => isGlueing_lines hε (hi ε ε.2) a r s t)
    ⟨4, .of_forall fun a => eventually_isBoundedBy_cuts hε a⟩ hm fun s hs t ht => by
      obtain ⟨i, rfl⟩ := hs
      obtain ⟨j, rfl⟩ := ht
      obtain ⟨D, hD⟩ := hm (.inr i) (.inr j)
      exact ⟨D, hD.orientsMoving_complexSigns v.jetStructure_comp_self
        (ContinuousLinearMap.ext v.valueTerm_valueTerm) fun ε K hK =>
          isAlmostComplex_of_mem_lines hε (β := ⟨_, hi ε ε.2 (.inr i),
            QuaternionBundle.Cobordism.line_sub_comp_jetStructure v (x i) ε⟩)
          (β' := ⟨_, hi ε ε.2 (.inr j),
            QuaternionBundle.Cobordism.line_sub_comp_jetStructure v (x j) ε⟩) hK⟩
  let ς' (s t : ι ⊕ ι) : N.WeightSigns :=
    fun ε => if h : ε ∈ Ioc 0 ε₀ then ς ⟨ε, h⟩ s t else σ s t
  have hς' (ε : Ioc 0 ε₀) (s t : ι ⊕ ι) : ς' s t ε = ς ε s t := dif_pos ε.2
  refine ⟨ε₀, ς', hε₀, fun {ε} hε => hi ε hε, fun s t => ?_, fun {ε} hε r s t => ?_,
    fun {ε} hε i j => ?_⟩
  · simp only [hς']
    exact h4 s t
  · rw [hς' ⟨ε, hε⟩, hς' ⟨ε, hε⟩, hς' ⟨ε, hε⟩]
    exact (h3 ⟨ε, hε⟩).multiplies r s t
  · rw [hς' ⟨ε, hε⟩]
    exact (h3 ⟨ε, hε⟩).eq_given (mem_range_self i) (mem_range_self j)

end FurtherProofs.Orbifold.SliceDatum
