/-
Locally constant functions on two open sets that cover a simply connected space.
-/
import Mathlib.Topology.Homotopy.Lifting

/-!
# Open covers of simply connected spaces by two sets

Let the open sets `U` and `V` cover a simply connected and locally path-connected space.  Every
subset `W` of `U ∩ V` that is open and closed in `U ∩ V` is the set of the points where two
functions with values in `Bool` differ, one of them locally constant on `U`, the other one on `V`.
This is the vanishing of the first cohomology group with coefficients in `ℤ/2`, for this cover.

## Main result

* `Published3.BassSerre.exists_continuousOn_ne_iff`.
-/

open Set Topology

namespace Published3.BassSerre

variable {E : Type*} [TopologicalSpace E]

/-- The double covering of a space with two trivialisations, over the open sets `U` and `V`, which
differ over the points of `W`. -/
private noncomputable def doubleCover {U V W : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (hW : IsOpen W) (hW' : IsOpen ((U ∩ V) \ W)) :
    FiberBundleCore Bool E Bool where
  baseSet i := bif i then U else V
  isOpen_baseSet i := by cases i <;> assumption
  indexAt x := open Classical in decide (x ∈ U)
  mem_baseSet_at x := by
    by_cases h : x ∈ U
    · simp [h]
    · simpa [h] using (hUV.ge (mem_univ x)).resolve_left h
  coordChange i j x b := open Classical in b ^^ ((i ^^ j) && decide (x ∈ W))
  coordChange_self i x _ b := by simp
  continuousOn_coordChange i j := by
    classical
    rintro ⟨x, b⟩ ⟨hx, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h : ∀ᶠ y : E × Bool in 𝓝 (x, b), (y.2 ^^ ((i ^^ j) && decide (y.1 ∈ W))) =
        (y.2 ^^ ((i ^^ j) && decide (x ∈ W))) := by
      by_cases hij : i = j
      · simp [hij]
      · refine (continuous_fst.tendsto (x, b)).eventually (p := fun y =>
          ∀ c : Bool, (c ^^ ((i ^^ j) && decide (y ∈ W))) = (c ^^ ((i ^^ j) && decide (x ∈ W)))) ?_
          |>.mono fun y hy => hy y.2
        have hx' : x ∈ U ∩ V := by cases i <;> cases j <;> simp_all
        by_cases hxW : x ∈ W
        · filter_upwards [hW.mem_nhds hxW] with y hy c
          simp [hy, hxW]
        · filter_upwards [hW'.mem_nhds ⟨hx', hxW⟩] with y hy c
          simp [hy.2, hxW]
    refine ContinuousAt.congr ?_ (h.mono fun _ h => h.symm)
    exact ((continuous_of_discreteTopology (f := fun b : Bool =>
      b ^^ ((i ^^ j) && decide (x ∈ W)))).comp continuous_snd).continuousAt
  coordChange_comp i j k x _ b := by
    by_cases h : x ∈ W <;> cases i <;> cases j <;> cases k <;> simp [h]

/-- In a simply connected and locally path-connected space `E = U ∪ V`, with `U` and `V` open, a
subset `W` of `U ∩ V` that is open and closed there is the set where two functions to `Bool` differ
that are continuous on `U` and on `V`. -/
theorem exists_continuousOn_ne_iff [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    {U V W : Set E} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (hW : IsOpen W)
    (hW' : IsOpen ((U ∩ V) \ W)) :
    ∃ f g : E → Bool, ContinuousOn f U ∧ ContinuousOn g V ∧
      ∀ x ∈ U ∩ V, f x ≠ g x ↔ x ∈ W := by
  classical
  let Z := doubleCover hU hV hUV hW hW'
  obtain ⟨x₀⟩ : Nonempty E := inferInstance
  have hc : IsCoveringMap Z.proj := FiberBundle.isCoveringMap
  obtain ⟨σ, ⟨-, hσ⟩, -⟩ := hc.existsUnique_continuousMap_lifts (ContinuousMap.id E) x₀
    (⟨x₀, true⟩ : Z.TotalSpace) rfl
  have hσ' : ∀ x, (σ x).1 = x := congrFun hσ
  have hcont : ∀ i, ContinuousOn (fun x => (Z.localTriv i (σ x)).2) (Z.baseSet i) := fun i =>
    (continuous_snd.comp_continuousOn ((Z.localTriv i).continuousOn.comp σ.continuous.continuousOn
      fun x hx => by simpa [hσ' x] using hx))
  refine ⟨_, _, hcont true, hcont false, fun x hx => ?_⟩
  simp only [Z.localTriv_apply]
  change (_ ^^ ((Z.indexAt (σ x).1 ^^ true) && decide ((σ x).1 ∈ W))) ≠
    (_ ^^ ((Z.indexAt (σ x).1 ^^ false) && decide ((σ x).1 ∈ W))) ↔ _
  rw [hσ' x]
  cases (σ x).2 <;> cases Z.indexAt x <;> simp

end Published3.BassSerre
