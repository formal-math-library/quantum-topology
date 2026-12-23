/-
Discs over the common part of two knots that run at different speeds.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CorrespondingDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.UniformCaps

/-!
# Discs over the common part of two knots that run at different speeds

If two knots agree over an open part of space, but one runs through it a constant times as fast as
the other, then they have the same chords and the same discs there.  Only the first vector of the
frame of the cone is multiplied by the speed.  So discs are rigid together, and they have the same
signs, if the boundary conditions of the capping operators are read in the other frame.

## Main definitions

* `KnotContact.RunsOver a U K K'`: over `U` the knot `K` is part of `K'`, run `a` times as fast.
* `KnotContact.ReebChord.follow`, `KnotContact.ConeDisc.follow`: chords and discs over `U` as
  those of the other knot.

## Main results

* `KnotContact.ReebChord.jet_follow`: the jet of a chord changes with the speed.
* `KnotContact.ConeDisc.isRigid_follow`, `KnotContact.ConeDisc.hasSign_follow`
* `KnotContact.RunsOver.wordTotal_eq`: the numbers of discs with corresponding words are equal.
-/

open ComplementaryLemmas (lineWord)
open Filter Topology

noncomputable section

namespace KnotContact

variable {a : ℝˣ} {U : Set Space} {K K' : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- Near each of its points over `U` the knot `K` is the knot `K'`, run `a` times as fast. -/
def RunsOver (a : ℝˣ) (U : Set Space) (K K' : SpaceKnot) : Prop :=
  ∀ s, K 0 s ∈ U → ∃ t, ∀ᶠ b in 𝓝 (0 : ℝ), K' 0 (t + a * b) = K 0 (s + b)

namespace RunsOver

variable (h : RunsOver a U K K')
include h

/-- The first two derivatives of the knots at a common point. -/
theorem exists_deriv_eq {s : ℝ} (hs : K 0 s ∈ U) : ∃ t, K' 0 t = K 0 s ∧
    deriv (K 0) s = (a : ℝ) • deriv (K' 0) t ∧
      deriv (deriv (K 0)) s = (a : ℝ) ^ 2 • deriv (deriv (K' 0)) t := by
  obtain ⟨t, ht⟩ := h s hs
  have h1 : (fun b => K' 0 (t + a * b)) =ᶠ[𝓝 0] fun b => K 0 (s + b) := ht
  have e (f : ℝ → Space) : deriv (fun b => f (s + b)) = fun b => deriv f (s + b) :=
    funext fun b => deriv_comp_const_add f s b
  have e' (f : ℝ → Space) : deriv (fun b => f (t + a * b)) =
      fun b => (a : ℝ) • deriv f (t + a * b) := funext fun b =>
    (deriv_comp_mul_left (a : ℝ) (fun c => f (t + c)) b).trans (by rw [deriv_comp_const_add])
  have h2 := h1.deriv
  rw [e, e'] at h2
  have h3 := h2.deriv.eq_of_nhds
  rw [e, deriv_fun_const_smul_field, e', smul_smul, ← sq] at h3
  exact ⟨t, by simpa using h1.eq_of_nhds, by simpa using h2.eq_of_nhds.symm, by simpa using h3.symm⟩

theorem mem_unitConormal {x : Phase} (hx : x ∈ unitConormal K) (hU : x.1 ∈ U) :
    x ∈ unitConormal K' := by
  obtain ⟨s, hs, hn, ho⟩ := hx
  obtain ⟨t, h1, h2, -⟩ := h.exists_deriv_eq (hs ▸ hU)
  rw [h2, real_inner_smul_right] at ho
  exact ⟨t, h1.trans hs, hn, (mul_eq_zero.1 ho).resolve_left a.ne_zero⟩

theorem mem_conormalCone {x : Phase} (hx : x ∈ conormalCone K) (hU : x.1 ∈ U) :
    x ∈ conormalCone K' := by
  obtain ⟨hn, s, hs, ho⟩ := hx
  obtain ⟨t, h1, h2, -⟩ := h.exists_deriv_eq (hs ▸ hU)
  rw [h2, real_inner_smul_right] at ho
  exact ⟨hn, t, h1.trans hs, (mul_eq_zero.1 ho).resolve_left a.ne_zero⟩

/-- The derivatives at the parameter of a common point. -/
theorem deriv_parameter_eq {q : Space} (hq : ∃ s, K 0 s = q) (hU : q ∈ U) :
    deriv (K 0) (parameter K q) = (a : ℝ) • deriv (K' 0) (parameter K' q) ∧
      deriv (deriv (K 0)) (parameter K q) =
        (a : ℝ) ^ 2 • deriv (deriv (K' 0)) (parameter K' q) := by
  obtain ⟨s, rfl⟩ := hq
  obtain ⟨t, h1, h2, h3⟩ := h.exists_deriv_eq hU
  obtain ⟨e1, e2⟩ := deriv_parameter K s
  obtain ⟨e3, e4⟩ := deriv_parameter K' t
  rw [e1, e2, ← h1, e3, e4]
  exact ⟨h2, h3⟩

end RunsOver

/-- A chord with its ends over `U` as a chord of the other knot. -/
def ReebChord.follow (h : RunsOver a U K K') (c : ReebChord K) (hc : c.IsOver U) :
    ReebChord K' where
  start := c.start
  length := c.length
  length_pos := c.length_pos
  start_mem := h.mem_unitConormal c.start_mem hc.1
  finish_mem := h.mem_unitConormal c.finish_mem hc.2

theorem ReebChord.follow_inj (h : RunsOver a U K K') {c c' : ReebChord K} (hc : c.IsOver U)
    (hc' : c'.IsOver U) : c.follow h hc = c'.follow h hc' ↔ c = c' :=
  ⟨fun e => ReebChord.ext (congrArg (·.start) e) (congrArg (·.length) e), fun e => by subst e; rfl⟩

/-- The jet of a chord changes with the speed of the knot. -/
theorem ReebChord.jet_follow (h : RunsOver a U K K') (c : ReebChord K) (hc : c.IsOver U) :
    c.jet = speedJet a (c.follow h hc).jet := by
  obtain ⟨s, hs, -⟩ := c.start_mem
  obtain ⟨t, ht, -⟩ := c.finish_mem
  obtain ⟨h1, h2⟩ := h.deriv_parameter_eq ⟨s, hs⟩ hc.1
  obtain ⟨h3, h4⟩ := h.deriv_parameter_eq (q := c.finish.1) ⟨t, ht⟩ hc.2
  have e (v : Space) : (a : ℝ) • v = (a : ℝ) ^ 1 • v := by rw [pow_one]
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i
  exacts [(one_smul ℝ c.start.1).symm, (one_smul ℝ c.start.2).symm, h1.trans (e _), h2,
    h3.trans (e _), h4]

/-- The degrees agree. -/
theorem ReebChord.degree_follow (ha : 0 < (a : ℝ)) (h : RunsOver a U K K') (c : ReebChord K)
    (hc : c.IsOver U) : (c.follow h hc).degree = c.degree :=
  (ReebChord.degree_eq_of_jet_eq ha.ne' (c.jet_follow h hc)).symm

namespace ConeDisc

variable (h : RunsOver a U K K') (D : ConeDisc K J) (hD : D.IsOver U)

/-- A disc with its boundary over `U` as a disc of the other knot. -/
def follow : ConeDisc K' J where
  arity := D.arity
  puncture := D.puncture
  puncture_strictMono := D.puncture_strictMono
  toFun := D.toFun
  positive := D.positive.follow h hD.positive
  negative i := (D.negative i).follow h (hD.negative i)
  contDiffOn := D.contDiffOn
  fibre_ne_zero := D.fibre_ne_zero
  holomorphic := D.holomorphic
  boundary s hs := h.mem_conormalCone (D.boundary s hs) (hD.boundary s hs)
  asymptotic_positive := D.asymptotic_positive
  asymptotic_negative := D.asymptotic_negative
  cylindrical := D.cylindrical

theorem isOver_follow : (D.follow h hD).IsOver U :=
  ⟨hD.positive, hD.negative, hD.boundary⟩

/-- Equal discs are carried to equal ones. -/
theorem isSame_follow (E : ConeDisc K J) (hE : E.IsOver U) :
    (D.follow h hD).IsSame (E.follow h hE) ↔ D.IsSame E := by
  simp only [IsSame, follow, ReebChord.follow_inj]

/-- The two discs are rigid together. -/
theorem isRigid_follow (ha : 0 < (a : ℝ)) (h : RunsOver a U K K') (D : ConeDisc K J)
    (hD : D.IsOver U) : (D.follow h hD).IsRigid ↔ D.IsRigid := by
  simp only [IsRigid, follow, ReebChord.degree_follow ha]
  rfl

end ConeDisc

/-- Signs in another constant frame of the boundary spaces. -/
theorem FramedTarget.hasSign_comp_iff (T : FramedTarget) {B : Phase → (Fin 3 → ℝ) →L[ℝ] Phase}
    (E : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase}
    (h : ∀ s : ℝ, (∀ i, s ≠ x i) →
      B (u s) = (T.boundary (u s)).comp (E : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ))
    (hx : Function.Injective x) (r : Vec) (top : EndOperator) (C : Fin k → EndOperator) (σ : ℤˣ) :
    let T' : FramedTarget := { T with boundary := B }
    T'.HasSign x u r (T'.symmetryFields x u) (top.conj (.refl ℂ Vec) E)
      (fun i => (C i).conj (.refl ℂ Vec) E) σ ↔ T.HasSign x u r (T.symmetryFields x u) top C σ := by
  let P := T.problem x u r
  let T₁ : FramedTarget :=
    { T with boundary := fun y => (T.boundary y).comp (E : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) }
  have key (Q : Fin 3 → (ℂ → Vec) → ℝ) : T₁.IsPositiveFraming x u r (T₁.symmetryFields x u) Q ↔
      T.IsPositiveFraming x u r (T.symmetryFields x u) Q :=
    and_congr_right fun _ => and_congr_left fun _ => P.isFramedBy_conj_iff (.refl ℂ Vec) E Q
  exact (hasSign_congr_boundary (T := T₁) h r hx _ _ _ σ).trans (and_congr (exists_congr key)
    (forall_congr' fun Q => imp_congr (key Q) (P.hasSign_conj_iff (.refl ℂ Vec) E Q top C σ)))

/-- **The two discs have the same sign**, if the operators at their chords correspond. -/
theorem ConeDisc.hasSign_follow (ha : 0 < (a : ℝ)) (h : RunsOver a U K K')
    {cap : ∀ c : ReebChord K, FramedCapping J c} {cap' : ∀ c : ReebChord K', FramedCapping J c}
    (hcap : ∀ c (hc : c.IsOver U), (cap c).toEndOperator =
      (cap' (c.follow h hc)).toEndOperator.conj (.refl ℂ Vec) (speedFrame a))
    (D : ConeDisc K J) (hD : D.IsOver U) (σ : ℤˣ) :
    (D.follow h hD).HasFramedSign cap' σ ↔ D.HasFramedSign cap σ := by
  have h1 : (fun i => (cap (D.negative i)).toEndOperator) = fun i =>
      (cap' ((D.negative i).follow h (hD.negative i))).toEndOperator.conj (.refl ℂ Vec)
        (speedFrame a) := funext fun i => hcap _ (hD.negative i)
  rw [ConeDisc.hasFramedSign_iff, ConeDisc.hasFramedSign_iff, hcap _ hD.positive, h1]
  refine ((knotTarget K' J).hasSign_comp_iff (B := coneFrame K) (speedFrame a) (fun s hs => ?_)
    D.puncture_strictMono.injective _ _ _ σ).symm
  have hx := D.boundary s hs
  obtain ⟨-, r, hr, -⟩ := id hx
  obtain ⟨h2, h3⟩ := h.deriv_parameter_eq ⟨r, hr⟩ (hD.boundary s hs)
  exact coneFrame_eq_comp_speedFrame ha (h.mem_conormalCone hx (hD.boundary s hs)) hx h2 h3

variable (ha : 0 < (a : ℝ)) (h : RunsOver a U K K') (h' : RunsOver a⁻¹ U K' K) {N N' : ℝ → Space}
  {hN : IsSeifertNormal K N} {hN' : IsSeifertNormal K' N'}
  {cap : ∀ c : ReebChord K, FramedCapping J c} {cap' : ∀ c : ReebChord K', FramedCapping J c}
  (hcap : ∀ c (hc : c.IsOver U), (cap c).toEndOperator =
    (cap' (c.follow h hc)).toEndOperator.conj (.refl ℂ Vec) (speedFrame a))
  {path : ∀ c : ReebChord K, FramedPath K N c} {path' : ∀ c : ReebChord K', FramedPath K' N' c}
  {x : FreeAlgebra Coefficient (ReebChord K)} {x' : FreeAlgebra Coefficient (ReebChord K')}
  {w : List (ReebChord K)} {w' : List (ReebChord K')}
  (hw : List.Forall₂ (fun c c' => ∃ hc, c.follow h hc = c') w w')

include ha h' hcap hw in
/-- **Discs over the common part of two knots** are counted alike, if one of them runs faster. -/
theorem RunsOver.wordTotal_eq
    {counted : ConeDisc K J → Prop} {counted' : ConeDisc K' J → Prop}
    (hU : ∀ D, counted D → D.IsOver U) (hU' : ∀ D, counted' D → D.IsOver U)
    (hcounted : ∀ D (hD : D.IsOver U), counted' (D.follow h hD) ↔ counted D)
    (hx : IsSumOverClasses counted ConeDisc.IsSame
      (fun D s m => D.HasFramedSign cap s ∧ D.HasFramedWeight hN path m) lineWord x)
    (hx' : IsSumOverClasses counted' ConeDisc.IsSame
      (fun D s m => D.HasFramedSign cap' s ∧ D.HasFramedWeight hN' path' m) lineWord x') :
    wordTotal w x = wordTotal w' x' := by
  refine wordTotal_eq_of_discs ⟨?_, fun c d d' ⟨_, e⟩ ⟨_, e'⟩ => e ▸ e'⟩ hw
    (fun D hD => D.follow h (hU D hD)) (fun D hD => ⟨rfl, fun i => ⟨(hU D hD).negative i, rfl⟩⟩)
    (fun D hD => D.hasSign_follow ha h hcap (hU D hD))
    (fun D hD E hE => D.isSame_follow h (hU D hD) E (hU E hE)) (fun D hD => (hcounted D _).2 hD)
    (fun E hE => ?_) hx hx'
  · rintro c d c' ⟨hc, e⟩ ⟨hc', e'⟩
    exact (ReebChord.follow_inj h hc hc').1 (e.trans e'.symm)
  · have hO := E.isOver_follow h' (hU' E hE)
    exact ⟨E.follow h' (hU' E hE), (hcounted _ hO).1 hE, rfl⟩

end KnotContact

end
