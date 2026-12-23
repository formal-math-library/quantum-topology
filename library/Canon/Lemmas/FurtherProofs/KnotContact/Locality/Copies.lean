/-
Discs over the common part of two knots.
-/
import Canon.Lemmas.KnotContact.ConeFrame
import Canon.Lemmas.KnotContact.OvalChords
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PunctureFrames

/-!
# Discs over the common part of two knots

If two knots agree over an open part of space, then a chord of the first one with its ends there is
a chord of the second one, and a disc of the first one with its boundary there is a disc of the
second one.  Degrees, regularity and signs see only the part of the knot along the boundary.

## Main definitions

* `KnotContact.AgreesOver U K K'`: over `U` the knot `K` is part of `K'`.
* `KnotContact.ReebChord.carry`, `KnotContact.ConeDisc.carry`: chords and discs over `U` as
  those of the other knot.

## Main results

* `KnotContact.ConeDisc.isRigid_carry`, `KnotContact.ConeDisc.isRegular_carry`,
  `KnotContact.ConeDisc.hasSign_carry`
-/

open Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {U : Set Space} {K K' : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- Near each of its points over `U` the knot `K` is the knot `K'`, up to a shift of the
parameter. -/
def AgreesOver (U : Set Space) (K K' : SpaceKnot) : Prop :=
  ∀ s, K 0 s ∈ U → ∃ t, ∀ᶠ a in 𝓝 (0 : ℝ), K' 0 (t + a) = K 0 (s + a)

namespace AgreesOver

variable (h : AgreesOver U K K')
include h

/-- At a common point the knots have equal derivatives. -/
theorem exists_deriv_eq {s : ℝ} (hs : K 0 s ∈ U) : ∃ t, K' 0 t = K 0 s ∧
    deriv (K' 0) t = deriv (K 0) s ∧ deriv (deriv (K' 0)) t = deriv (deriv (K 0)) s := by
  obtain ⟨t, ht⟩ := h s hs
  have h1 : (fun a => K' 0 (t + a)) =ᶠ[𝓝 0] fun a => K 0 (s + a) := ht
  have h2 := h1.deriv
  have h3 := h2.deriv
  have e (f : ℝ → Space) (b : ℝ) : deriv (fun a => f (b + a)) = fun a => deriv f (b + a) :=
    funext fun a => deriv_comp_const_add f b a
  simp only [e] at h2 h3
  exact ⟨t, by simpa using h1.eq_of_nhds, by simpa using h2.eq_of_nhds,
    by simpa using h3.eq_of_nhds⟩

theorem mem_unitConormal {x : Phase} (hx : x ∈ unitConormal K) (hU : x.1 ∈ U) :
    x ∈ unitConormal K' := by
  obtain ⟨s, hs, hn, ho⟩ := hx
  obtain ⟨t, h1, h2, -⟩ := h.exists_deriv_eq (hs ▸ hU)
  exact ⟨t, h1.trans hs, hn, h2 ▸ ho⟩

theorem mem_conormalCone {x : Phase} (hx : x ∈ conormalCone K) (hU : x.1 ∈ U) :
    x ∈ conormalCone K' := by
  obtain ⟨hn, s, hs, ho⟩ := hx
  obtain ⟨t, h1, h2, -⟩ := h.exists_deriv_eq (hs ▸ hU)
  exact ⟨hn, t, h1.trans hs, h2 ▸ ho⟩

/-- The derivatives at the parameter of a common point. -/
theorem deriv_parameter_eq {q : Space} (hq : ∃ s, K 0 s = q) (hU : q ∈ U) :
    deriv (K' 0) (parameter K' q) = deriv (K 0) (parameter K q) ∧
      deriv (deriv (K' 0)) (parameter K' q) = deriv (deriv (K 0)) (parameter K q) := by
  obtain ⟨s, rfl⟩ := hq
  obtain ⟨t, h1, h2, h3⟩ := h.exists_deriv_eq hU
  obtain ⟨e1, e2⟩ := deriv_parameter K s
  obtain ⟨e3, e4⟩ := deriv_parameter K' t
  rw [← h1, e3, e4, h1, e1, e2]
  exact ⟨h2, h3⟩

/-- The frames of the cones agree. -/
theorem coneFrame_eq {x : Phase} (hx : x ∈ conormalCone K) (hU : x.1 ∈ U) :
    coneFrame K' x = coneFrame K x := by
  obtain ⟨-, s, hs, -⟩ := id hx
  obtain ⟨h1, h2⟩ := h.deriv_parameter_eq ⟨s, hs⟩ hU
  rw [FurtherNotions.ConormalCone.coneFrame_eq hx,
    FurtherNotions.ConormalCone.coneFrame_eq (h.mem_conormalCone hx hU), h1, h2]

end AgreesOver

/-- The chord has its ends over `U`. -/
def ReebChord.IsOver (c : ReebChord K) (U : Set Space) : Prop :=
  c.start.1 ∈ U ∧ c.finish.1 ∈ U

/-- A chord with its ends over `U` as a chord of the other knot. -/
def ReebChord.carry (h : AgreesOver U K K') (c : ReebChord K) (hc : c.IsOver U) : ReebChord K' where
  start := c.start
  length := c.length
  length_pos := c.length_pos
  start_mem := h.mem_unitConormal c.start_mem hc.1
  finish_mem := h.mem_unitConormal c.finish_mem hc.2

theorem ReebChord.carry_inj (h : AgreesOver U K K') {c c' : ReebChord K} (hc : c.IsOver U)
    (hc' : c'.IsOver U) : c.carry h hc = c'.carry h hc' ↔ c = c' :=
  ⟨fun e => ReebChord.ext (congrArg (·.start) e) (congrArg (·.length) e), fun e => by subst e; rfl⟩

/-- The degrees agree. -/
theorem ReebChord.degree_carry (h : AgreesOver U K K') (c : ReebChord K) (hc : c.IsOver U) :
    (c.carry h hc).degree = c.degree := by
  obtain ⟨s, hs, -⟩ := c.start_mem
  obtain ⟨t, ht, -⟩ := c.finish_mem
  obtain ⟨h1, h2⟩ := h.deriv_parameter_eq ⟨s, hs⟩ hc.1
  obtain ⟨h3, h4⟩ := h.deriv_parameter_eq (q := c.finish.1) ⟨t, ht⟩ hc.2
  have h5 : (c.carry h hc).hessian = c.hessian := by
    have e1 : (c.carry h hc).start = c.start := rfl
    have e2 : (c.carry h hc).finish = c.finish := rfl
    simp only [ReebChord.hessian, e1, e2, h1, h2, h3, h4]
  simp only [ReebChord.degree, h5]

namespace ConeDisc

/-- The boundary of the disc lies over `U`, with the ends of its chords. -/
structure IsOver (D : ConeDisc K J) (U : Set Space) : Prop where
  positive : D.positive.IsOver U
  negative : ∀ i, (D.negative i).IsOver U
  boundary : ∀ s : ℝ, (∀ i, s ≠ D.puncture i) → (D.toFun s).1 ∈ U

variable (h : AgreesOver U K K') (D : ConeDisc K J) (hD : D.IsOver U)

/-- A disc with its boundary over `U` as a disc of the other knot. -/
def carry : ConeDisc K' J where
  arity := D.arity
  puncture := D.puncture
  puncture_strictMono := D.puncture_strictMono
  toFun := D.toFun
  positive := D.positive.carry h hD.positive
  negative i := (D.negative i).carry h (hD.negative i)
  contDiffOn := D.contDiffOn
  fibre_ne_zero := D.fibre_ne_zero
  holomorphic := D.holomorphic
  boundary s hs := h.mem_conormalCone (D.boundary s hs) (hD.boundary s hs)
  asymptotic_positive := D.asymptotic_positive
  asymptotic_negative := D.asymptotic_negative
  cylindrical := D.cylindrical

theorem isOver_carry : (D.carry h hD).IsOver U :=
  ⟨hD.positive, hD.negative, hD.boundary⟩

/-- Equal discs are carried to equal ones. -/
theorem isSame_carry (E : ConeDisc K J) (hE : E.IsOver U) :
    (D.carry h hD).IsSame (E.carry h hE) ↔ D.IsSame E := by
  simp only [IsSame, carry, ReebChord.carry_inj]

/-- The two discs are rigid together. -/
theorem isRigid_carry : (D.carry h hD).IsRigid ↔ D.IsRigid := by
  simp only [IsRigid, carry, ReebChord.degree_carry]
  rfl

include h hD in
/-- The frames along the boundary agree. -/
private theorem coneFrame_eq (s : ℝ) (hs : ∀ i, s ≠ D.puncture i) :
    coneFrame K' (D.toFun s) = coneFrame K (D.toFun s) :=
  h.coneFrame_eq (D.boundary s hs) (hD.boundary s hs)

/-- The two discs are regular together. -/
theorem isRegular_carry : (D.carry h hD).IsRegular ↔ D.IsRegular :=
  FramedTarget.isRegular_congr_boundary (T := knotTarget K J) (D.coneFrame_eq h hD) _

/-- **The two discs have the same sign**, if the operators at their chords agree. -/
theorem hasSign_carry {cap : ∀ c : ReebChord K, FramedCapping J c}
    {cap' : ∀ c : ReebChord K', FramedCapping J c}
    (hcap : ∀ c (hc : c.IsOver U), (cap' (c.carry h hc)).toEndOperator = (cap c).toEndOperator)
    (σ : ℤˣ) : (D.carry h hD).HasFramedSign cap' σ ↔ D.HasFramedSign cap σ := by
  have h1 : (cap' (D.carry h hD).positive).toEndOperator = (cap D.positive).toEndOperator :=
    hcap _ hD.positive
  have h2 : (fun i => (cap' ((D.carry h hD).negative i)).toEndOperator) =
      fun i => (cap (D.negative i)).toEndOperator := funext fun i =>
        hcap _ (hD.negative i)
  have h3 (T : FramedTarget) (B : Phase → (Fin 3 → ℝ) →L[ℝ] Phase) :
      T.symmetryFields D.puncture D.toFun =
        ({ T with boundary := B } : FramedTarget).symmetryFields D.puncture D.toFun := rfl
  refine Iff.trans ?_ (FramedTarget.hasSign_congr_boundary (T := knotTarget K J) (B := coneFrame K')
    (D.coneFrame_eq h hD) (radialVector J D.positive) D.puncture_strictMono.injective
    ((knotTarget K J).symmetryFields D.puncture D.toFun) (cap D.positive).toEndOperator
    (fun i => (cap (D.negative i)).toEndOperator) σ)
  rw [hasFramedSign_iff, h1, h2, h3 _ (coneFrame K')]
  exact Iff.rfl

end ConeDisc

end KnotContact

end
