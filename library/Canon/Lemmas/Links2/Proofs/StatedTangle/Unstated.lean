/-
Tangles without states, for framed curves and for tangles of a surface.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.SurfaceClass

/-!
# Tangles without states

The tangles of a surface with a single label have no states. Their isotopy classes are those of the
tangles of framed curves: both are the tangles all of whose ends have the sign `+`.

## Main definitions and results

* `Published2.Links.StatedTangle.RunsAlong α T`: the bands of `T` run along the curves of `α`.
* `Published2.Links.StatedTangle.Presents α T`: the same up to isotopy.
* `Published2.Links.StatedTangle.Presents.isotopyStep_iff`,
  `Published2.Links.StatedTangle.Presents.isIsotopic_iff`: isotopy of tangles.
* `Published2.Links.StatedTangle.tangleClassEquiv`: the bijection of the isotopy classes.
-/

noncomputable section

open Set Canon Canon.Skein Skein Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

/-- When all ends have the sign `+`, the ends with a given sign are all ends or none. -/
theorem bandEnds_one {M : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → M) :
    bandEnds a (fun _ _ => (1 : ℤˣ)) =
      fun l => {p | l = 1 ∧ p ∈ bandEnds a (fun _ _ => ()) ()} := by
  funext l
  ext p
  constructor
  · rintro ⟨j, s, hs, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    exacts [⟨rfl, j, s, hs, .inl ⟨rfl, h⟩⟩, ⟨rfl, j, s, hs, .inr ⟨rfl, h⟩⟩]
  · rintro ⟨rfl, j, s, hs, ⟨-, h⟩ | ⟨-, h⟩⟩
    exacts [⟨j, s, hs, .inl ⟨rfl, h⟩⟩, ⟨j, s, hs, .inr ⟨rfl, h⟩⟩]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {α β : Tangle F} {T T' : SurfaceTangle (𝓡∂ 2) F Unit}

/-- The bands of `T` run along the framed curves of the tangle `α`, as for stated tangles. -/
def RunsAlong (α : Tangle F) (T : SurfaceTangle (𝓡∂ 2) F Unit) : Prop :=
  ∃ (c : Fin α.numLoops → ℝ × ℝ → F × ℝ) (a : Fin α.numArcs → ℝ × ℝ → F × ℝ),
    SurfaceTangle.IsPresentation (𝓡∂ 2) c a ∧
    T.1 = (bandSystemSet c a, bandEnds a fun _ _ => ()) ∧
    (∀ i t, Follows (α.loop i t) (c i (t, 0)) (loopVel (c i) (t, 0)) (loopAcross (c i) (t, 0))) ∧
    ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      Follows (α.arc j t) (a j (t, 0)) (bandVel (a j) (t, 0)) (bandAcross (a j) (t, 0))

/-- Up to isotopy the bands of `T` run along the framed curves of the tangle `α`. -/
def Presents (α : Tangle F) (T : SurfaceTangle (𝓡∂ 2) F Unit) : Prop :=
  ∃ β T', α.IsIsotopic β ∧ RunsAlong β T' ∧ SurfaceTangle.IsIsotopic T' T

/-- The tangle with the sign `+` at every end. -/
def signed (α : Tangle F) : Canon.Skein.StatedTangle F := ⟨α, fun _ => 1⟩

/-- The tangle of the surface with the sign `+` at every end. -/
def signedBands (T : SurfaceTangle (𝓡∂ 2) F Unit) : SurfaceTangle (𝓡∂ 2) F ℤˣ :=
  ⟨(T.1.1, fun l => {p | l = 1 ∧ p ∈ T.1.2 ()}), by
    obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
    exact ⟨n, m, c, a, fun _ _ => 1, h, hB, by rw [bandEnds_one, he]⟩⟩

/-- The points and the ends of a tangle, without signs and with the sign `+`. -/
theorem signedBands_eq_iff {B : Set (F × ℝ)} {m : ℕ} {a : Fin m → ℝ × ℝ → F × ℝ} :
    (signedBands T).1 = (B, bandEnds a fun _ _ => 1) ↔ T.1 = (B, bandEnds a fun _ _ => ()) := by
  rw [bandEnds_one]
  constructor
  · intro h
    refine Prod.ext (Prod.ext_iff.1 h).1 (funext fun _ => ext fun p => ?_)
    have := Set.ext_iff.1 (congrFun (Prod.ext_iff.1 h).2 1) p
    simpa [signedBands] using this
  · intro h
    simp only [signedBands, h]

/-- Only the sign `+` occurs at the ends of a tangle with the sign `+` at every end. -/
theorem eq_one_of_signedBands_eq {B : Set (F × ℝ)} {m : ℕ} {a : Fin m → ℝ × ℝ → F × ℝ}
    {σ : Fin m → Bool → ℤˣ} (h : (signedBands T).1 = (B, bandEnds a σ)) : σ = fun _ _ => 1 := by
  funext j b
  have hs : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have : a j (endTime b, 0) ∈ bandEnds a σ (σ j b) := by
    cases b
    exacts [⟨j, 0, hs, .inl ⟨rfl, rfl⟩⟩, ⟨j, 0, hs, .inr ⟨rfl, rfl⟩⟩]
  exact ((Set.ext_iff.1 (congrFun (Prod.ext_iff.1 h).2 (σ j b)) _).2 this).1

/-- Bands run along a tangle exactly when they do so with the sign `+` at every end. -/
theorem isBandsOf_signed_iff : IsBandsOf (signed α) (signedBands T) ↔ RunsAlong α T := by
  constructor
  · rintro ⟨c, a, h, hT, hl, ha⟩
    exact ⟨c, a, h, signedBands_eq_iff.1 hT, hl, ha⟩
  · rintro ⟨c, a, h, hT, hl, ha⟩
    exact ⟨c, a, h, signedBands_eq_iff.2 hT, hl, ha⟩

/-- Tangles are one step of isotopy apart exactly when they are so with the sign `+`. -/
theorem isotopyStep_signed_iff : (signed α).IsotopyStep (signed β) ↔ α.IsotopyStep β :=
  ⟨fun ⟨e, r, h, _⟩ => ⟨e, r, h⟩, fun ⟨e, r, h⟩ => ⟨e, r, h, fun _ _ => rfl⟩⟩

/-- Tangles are isotopic exactly when they are so with the sign `+`. -/
theorem isIsotopic_signed_iff : (signed α).IsIsotopic (signed β) ↔ α.IsIsotopic β := by
  refine ⟨fun h => .rel _ _ (isotopyStep_signed_iff.1 (isotopyStep_of_isIsotopic h)), fun h => ?_⟩
  induction h with
  | rel _ _ h => exact .rel _ _ (isotopyStep_signed_iff.2 h)
  | refl _ => exact .refl _
  | symm _ _ _ h => exact h.symm _ _
  | trans _ _ _ _ _ h h' => exact h.trans _ _ _ h'

/-- Tangles of the surface are isotopic exactly when they are so with the sign `+`. -/
theorem isotopyStep_signedBands_iff :
    SurfaceTangle.IsotopyStep (signedBands T) (signedBands T') ↔
      SurfaceTangle.IsotopyStep T T' := by
  constructor
  · rintro ⟨n, m, c, a, σ, hs, hp, h0, h1⟩
    obtain rfl := eq_one_of_signedBands_eq h0
    exact ⟨n, m, c, a, fun _ _ => (), hs, hp, signedBands_eq_iff.1 h0, signedBands_eq_iff.1 h1⟩
  · rintro ⟨n, m, c, a, σ, hs, hp, h0, h1⟩
    exact ⟨n, m, c, a, fun _ _ => 1, hs, hp, signedBands_eq_iff.2 h0, signedBands_eq_iff.2 h1⟩

/-- Bands along a tangle with the sign `+` at every end have the sign `+` at every end. -/
theorem exists_runsAlong_of_isBandsOf {U : SurfaceTangle (𝓡∂ 2) F ℤˣ}
    (h : IsBandsOf (signed α) U) : ∃ T, RunsAlong α T ∧ signedBands T = U := by
  obtain ⟨c, a, h, hT, hl, ha⟩ := h
  exact ⟨⟨(bandSystemSet c a, bandEnds a fun _ _ => ()), _, _, c, a, fun _ _ => (), h, rfl, rfl⟩,
    ⟨c, a, h, rfl, hl, ha⟩, Subtype.ext ((signedBands_eq_iff.2 rfl).trans hT.symm)⟩

/-- A stated tangle isotopic to one with the sign `+` at every end has these signs. -/
theorem exists_eq_signed {γ : Canon.Skein.StatedTangle F} (h : (signed α).IsIsotopic γ) :
    signed γ.toTangle = γ := by
  obtain ⟨e, r, -, hs⟩ := isotopyStep_of_isIsotopic h
  obtain ⟨γ, σ⟩ := γ
  refine congrArg (Canon.Skein.StatedTangle.mk γ) (funext fun ⟨i, b⟩ => ?_)
  obtain ⟨j, rfl⟩ := e.surjective i
  simpa [signed] using (hs j (xor (r j) b)).symm

/-- Bands along a tangle are presented by it. -/
theorem RunsAlong.presents (h : RunsAlong α T) : Presents α T :=
  ⟨α, T, .refl _, h, .refl _⟩

/-- The tangles that present given bands are closed under isotopy on either side. -/
theorem Presents.of_isIsotopic (h : Presents α T) (hα : β.IsIsotopic α)
    (hT : SurfaceTangle.IsIsotopic T T') : Presents β T' := by
  obtain ⟨γ, U, h₁, h₂, h₃⟩ := h
  exact ⟨γ, U, hα.trans _ _ _ h₁, h₂, h₃.trans _ _ _ hT⟩

/-- Bands run along the empty tangle exactly when they form the empty tangle of the surface. -/
theorem runsAlong_empty_iff :
    RunsAlong (Tangle.empty F) T ↔ T = SurfaceTangle.empty (𝓡∂ 2) F Unit := by
  constructor
  · rintro ⟨c, a, -, h, -⟩
    refine Subtype.ext (h.trans (Prod.ext ((bandSystemSet_eq_empty_iff c a).2 ⟨rfl, rfl⟩)
      (funext fun _ => eq_empty_of_forall_notMem ?_)))
    rintro p ⟨j, -⟩
    exact j.elim0
  · rintro rfl
    obtain ⟨n, m, c, a, σ, h, hB, he⟩ := (SurfaceTangle.empty (𝓡∂ 2) F Unit).2
    obtain ⟨rfl, rfl⟩ := (bandSystemSet_eq_empty_iff c a).1 hB.symm
    exact ⟨c, a, h, Prod.ext hB he, fun i => i.elim0, fun j => j.elim0⟩

variable [T2Space F]

/-- A tangle presents bands exactly when it does so with the sign `+` at every end. -/
theorem represents_signed_iff : Represents (signed α) (signedBands T) ↔ Presents α T := by
  constructor
  · rintro ⟨β, U, hβ, hU, hT⟩
    have e := exists_eq_signed hβ
    rw [← e] at hβ hU
    obtain ⟨T', hT', rfl⟩ := exists_runsAlong_of_isBandsOf hU
    exact ⟨β.toTangle, T', isIsotopic_signed_iff.1 hβ, hT',
      .rel _ _ (isotopyStep_signedBands_iff.1 hT)⟩
  · rintro ⟨β, U, hβ, hU, hT⟩
    exact ⟨signed β, signedBands U, isIsotopic_signed_iff.2 hβ, isBandsOf_signed_iff.2 hU,
      isotopyStep_signedBands_iff.2 (KRel.isotopicB_equivalence.eqvGen_iff.1 hT)⟩

variable (o : ManifoldOrientation (𝓡∂ 2) F)

include o

/-- **One step of isotopy** of tangles is a smooth isotopy of the bands. -/
theorem Presents.isotopyStep_iff (h : Presents α T) (h' : Presents β T') :
    α.IsotopyStep β ↔ SurfaceTangle.IsotopyStep T T' := by
  rw [← isotopyStep_signed_iff, ← isotopyStep_signedBands_iff]
  exact (represents_signed_iff.2 h).isotopyStep_iff o (represents_signed_iff.2 h')

/-- **Isotopy** of tangles is isotopy of the bands. -/
theorem Presents.isIsotopic_iff (h : Presents α T) (h' : Presents β T') :
    α.IsIsotopic β ↔ SurfaceTangle.IsIsotopic T T' := by
  rw [← isIsotopic_signed_iff]
  refine ((represents_signed_iff.2 h).isIsotopic_iff o (represents_signed_iff.2 h')).trans
    (isotopyStep_signedBands_iff.trans KRel.isotopicB_equivalence.eqvGen_iff.symm)

/-- Bands run along every tangle. -/
theorem exists_runsAlong (α : Tangle F) : ∃ T, RunsAlong α T := by
  obtain ⟨U, hU⟩ := exists_isBandsOf o (signed α)
  obtain ⟨T, hT, -⟩ := exists_runsAlong_of_isBandsOf hU
  exact ⟨T, hT⟩

omit o in
/-- Every tangle of the surface is presented by framed curves. -/
theorem exists_presents (T : SurfaceTangle (𝓡∂ 2) F Unit) : ∃ α, Presents α T := by
  obtain ⟨γ, β, U, hγ, hU, hT⟩ := exists_represents_left (signedBands T)
  obtain ⟨n, m, c, a, σ, hs, hp, h0, h1⟩ := id hT
  obtain rfl := eq_one_of_signedBands_eq h1
  obtain ⟨c', a', h, hU', hl, ha⟩ := id hU
  have e : β = signed β.toTangle := by
    let V : SurfaceTangle (𝓡∂ 2) F Unit :=
      ⟨(bandSystemSet (c 0) (a 0), bandEnds (a 0) fun _ _ => ()), n, m, c 0, a 0, fun _ _ => (),
        hp 0 (left_mem_Icc.2 zero_le_one), rfl, rfl⟩
    have := eq_one_of_signedBands_eq (T := V) ((signedBands_eq_iff.2 rfl).trans (h0.symm.trans hU'))
    exact congrArg (Canon.Skein.StatedTangle.mk β.toTangle) (funext fun p => congrFun₂ this p.1 p.2)
  rw [e] at hU
  exact ⟨β.toTangle, represents_signed_iff.1 ⟨_, U, .refl _, hU, hT⟩⟩

/-- **The isotopy classes of tangles** of framed curves are those of the tangles of the surface. -/
def tangleClassEquiv :
    Quot (Tangle.IsotopyStep (F := F)) ≃ SurfaceTangle.IsotopyClass (𝓡∂ 2) F Unit :=
  Equiv.ofBijective (Quot.lift (fun α => .mk (exists_runsAlong o α).choose) fun α β h => Quot.sound
      (((exists_runsAlong o α).choose_spec.presents.isotopyStep_iff o
        (exists_runsAlong o β).choose_spec.presents).1 h))
    ⟨by
      rintro ⟨α⟩ ⟨β⟩ h
      exact Quot.eqvGen_sound (((exists_runsAlong o α).choose_spec.presents.isIsotopic_iff o
        (exists_runsAlong o β).choose_spec.presents).2 (Quot.eqvGen_exact h)), by
      rintro ⟨T⟩
      obtain ⟨α, hα⟩ := exists_presents T
      exact ⟨Quot.mk _ α, Quot.eqvGen_sound
        (((exists_runsAlong o α).choose_spec.presents.isIsotopic_iff o hα).1 (.refl _))⟩⟩

/-- The class of a tangle corresponds to the class of the bands that it presents. -/
theorem tangleClassEquiv_mk_eq_mk_iff :
    tangleClassEquiv o (Quot.mk _ α) = .mk T ↔ Presents α T := by
  have h := (exists_runsAlong o α).choose_spec.presents
  exact ⟨fun i => h.of_isIsotopic (.refl _) (Quot.eqvGen_exact i),
    fun i => Quot.eqvGen_sound ((h.isIsotopic_iff o i).1 (.refl _))⟩

/-- **The empty tangle** has the class of the empty tangle of the surface. -/
theorem tangleClassEquiv_mk_empty : tangleClassEquiv o (Quot.mk _ (Tangle.empty F)) =
    .mk (SurfaceTangle.empty (𝓡∂ 2) F Unit) :=
  (tangleClassEquiv_mk_eq_mk_iff o).2 (runsAlong_empty_iff.2 rfl).presents

end Published2.Links.StatedTangle
