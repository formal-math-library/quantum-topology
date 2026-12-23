/-
The Floer complex over the empty set: no sections, no forms, and one framing.
-/
import Canon.InstantonFloer.Homology
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.InstantonFloer.PathOperator

/-!
# The complex over the empty set

Over the empty subset of the sphere the only smooth decaying section is zero and there are no
evaluations at points.  So a framing of a map `D` with `D 0 = 0` adds no unknown and no equation,
and any two framings are equal; every connection is in the configuration space and is a critical
point, and every function is a gauge transformation.  The chain group of the Floer complex is
then the group of one class of critical points with its one orientation.
-/

open scoped Quaternion ContDiff

namespace SingularInstanton

namespace Border

variable {U T : Type*}

/-- Two borders without unknowns and without equations are equal. -/
theorem eq_of_level_zero {b c : Border U T} (hb : b.m = 0 ∧ b.n = 0) (hc : c.m = 0 ∧ c.n = 0) :
    b = c := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', ψ', Q', M'⟩ := c
  obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := hb
  obtain ⟨rfl, rfl⟩ : m' = 0 ∧ n' = 0 := hc
  have h1 : ψ = ψ' := Subsingleton.elim _ _
  have h2 : Q = Q' := funext fun u => Subsingleton.elim _ _
  have h3 : M = M' := Subsingleton.elim _ _
  rw [h1, h2, h3]

/-- A border carried along maps of the targets and of the sources has the same numbers of
unknowns and of equations. -/
theorem transport_level (e : T → T) (e' : U → U) (b : Border U T) :
    (b.transport e e').m = b.m ∧ (b.transport e e').n = b.n := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  exact ⟨rfl, rfl⟩

variable [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {D : U → T}

/-- When zero is the only admitted unknown and the only admitted right-hand side and no form is
admitted, a framing of a map `D` with `D 0 = 0` has no unknowns and no equations. -/
theorem IsFraming.level_zero {b : Border U T} (hD : D 0 = 0) (hb : b.IsFraming D {0} {0} ∅) :
    b.m = 0 ∧ b.n = 0 := by
  have hn : b.n = 0 := by
    by_contra h
    exact hb.2.1 ⟨0, Nat.pos_of_ne_zero h⟩
  refine ⟨?_, hn⟩
  by_contra hm
  obtain ⟨x, -, hx⟩ := hb.2.2.2.2 0 rfl (b.Q 0 + b.M.mulVec 0)
  have hy : ∀ y z : Fin b.n → ℝ, y = z := fun y z =>
    funext fun i => absurd (hn ▸ i.2 : (i : ℕ) < 0) (Nat.not_lt_zero _)
  have h1 := hx (0, 0) ⟨rfl, by simp [extend, hD]⟩
  have h2 := hx (0, Pi.single ⟨0, Nat.pos_of_ne_zero hm⟩ 1) ⟨rfl, by
    refine Prod.ext ?_ (hy _ _)
    have hψ : ∀ j, b.ψ j = 0 := fun j => hb.1 j
    simp [extend, hD, hψ]⟩
  have h3 := congrArg (fun x : U × (Fin b.m → ℝ) => x.2 ⟨0, Nat.pos_of_ne_zero hm⟩)
    (h2.trans h1.symm)
  simp at h3

/-- When zero is the only admitted unknown and the only admitted right-hand side and no form is
admitted, a border without unknowns and without equations is a framing of every map `D` with
`D 0 = 0`. -/
theorem isFraming_of_level_zero {b : Border U T} (hD : D 0 = 0) (hb : b.m = 0 ∧ b.n = 0) :
    b.IsFraming D {0} {0} ∅ := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := hb
  refine ⟨fun j => j.elim0, fun i => i.elim0, fun _ _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ => Subsingleton.elim _ _, fun f hf y => ⟨(0, 0), ⟨rfl, ?_⟩, ?_⟩⟩
  · refine Prod.ext ?_ (Subsingleton.elim _ _)
    rw [Set.mem_singleton_iff] at hf
    simp [extend, hD, hf]
  · rintro ⟨u, p⟩ ⟨hu, -⟩
    exact Prod.ext hu (Subsingleton.elim _ _)

end Border

/-- Over the empty set the only smooth decaying section is zero. -/
theorem sections_empty (G : Gram) (A₀ : Form) : sections ∅ G A₀ = {0} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨zero_mem_sections ∅ G A₀, fun u hu => ?_⟩
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · exact (hu.2.2.1 t x).2.1 (Set.notMem_empty x)
  · exact ((hu.2.2.1 t x).2.2 a).2 (Set.notMem_empty x)

/-- Over the empty set the only weighted section is zero. -/
theorem weightedSections_empty (G : Gram) : weightedSections ∅ G = {0} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨zero_mem_weightedSections ∅ G, fun u hu => ?_⟩
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · exact (hu.2.2.1 t x).2.1 (Set.notMem_empty x)
  · exact ((hu.2.2.1 t x).2.2 a).2 (Set.notMem_empty x)

/-- Over the empty set there are no evaluations at points. -/
theorem evalForms_empty : evalForms ∅ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun q hq => ?_
  obtain ⟨p, w, hp, -⟩ := hq
  exact hp

/-- Over the empty set the linearised operator of a path of connections carries the zero section
to zero. -/
theorem linearizedOperator_empty_zero (G : Gram) (f : Form → ℝ) (A : ℝ → Form) :
    linearizedOperator ∅ G f A 0 = 0 := by
  funext t
  refine Prod.ext ?_ (funext fun a => ?_) <;> simp [linearizedOperator, restrict] <;> rfl

/-- Over the empty set every connection lies in every configuration space. -/
theorem mem_configurationSpace_empty (G : Gram) (A₀ B : Form) : B ∈ configurationSpace ∅ G A₀ :=
  ⟨by simp [SmoothOn], fun a => by simp [SmoothOn], fun x hx => absurd hx (Set.notMem_empty x),
    fun l => ⟨0, fun x hx => absurd hx (Set.notMem_empty x)⟩⟩

/-- Over the empty set every function is a gauge transformation. -/
theorem mem_gaugeGroup_empty (g : ℍ[ℝ] → ℍ[ℝ]) : g ∈ gaugeGroup ∅ :=
  ⟨by simp [SmoothOn], fun x hx => absurd hx (Set.notMem_empty x)⟩

end SingularInstanton
