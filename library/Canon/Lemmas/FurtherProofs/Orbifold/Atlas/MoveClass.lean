/-
Orbifolds from classes of local diffeomorphisms over the identity.
-/
import Mathlib.Geometry.Manifold.Metrizable
import Canon.Lemmas.FurtherProofs.Orbifold.Space

/-!
# Orbifolds from classes of moves

Let `p : N → X` be a continuous open map of a manifold onto a space, and let a class of local
diffeomorphisms of `N` over the identity match any two points over the same point, so that finitely
many of them suffice near each point.  Then `X` is an orbifold with moves in this class.  The point
over each point of `X` may be chosen.

## Main definitions

* `FurtherProofs.Orbifold.IsMove`: local diffeomorphisms over the identity.
* `FurtherProofs.Orbifold.IsMoveClass`: the hypotheses.
* `FurtherProofs.Orbifold.IsMoveClass.orbifoldSpace`: the orbifold.
-/

open scoped Manifold ContDiff Topology
open Set Function Module MeasureTheory TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N] [ChartedSpace H N] {X : Type*}
  {p : N → X}

/-- The map `φ` is a local diffeomorphism over the identity. -/
structure IsMove (I : ModelWithCorners ℝ E H) (p : N → X) (φ : OpenPartialHomeomorph N N) :
    Prop where
  contMDiffOn : ContMDiffOn I I ∞ φ φ.source
  contMDiffOn_symm : ContMDiffOn I I ∞ φ.symm φ.target
  proj_apply {y : N} : y ∈ φ.source → p (φ y) = p y

theorem isMove_refl : IsMove I p (.refl N) where
  contMDiffOn := contMDiff_id.contMDiffOn
  contMDiffOn_symm := contMDiff_id.contMDiffOn
  proj_apply _ := rfl

namespace IsMove

variable {φ ψ : OpenPartialHomeomorph N N}

theorem symm (h : IsMove I p φ) : IsMove I p φ.symm where
  contMDiffOn := h.contMDiffOn_symm
  contMDiffOn_symm := by
    rw [φ.symm_symm]
    exact h.contMDiffOn
  proj_apply hy := by
    conv_rhs => rw [← φ.right_inv hy]
    exact (h.proj_apply (φ.map_target hy)).symm

theorem trans (h : IsMove I p φ) (h' : IsMove I p ψ) : IsMove I p (φ.trans ψ) where
  contMDiffOn := h'.contMDiffOn.comp (h.contMDiffOn.mono inter_subset_left) inter_subset_right
  contMDiffOn_symm := h.contMDiffOn_symm.comp (h'.contMDiffOn_symm.mono inter_subset_left)
    inter_subset_right
  proj_apply hy := (h'.proj_apply hy.2).trans (h.proj_apply hy.1)

end IsMove

/-- The moves of the class `𝒢` make `X` an orbifold with the regular points `R`. -/
structure IsMoveClass [FiniteDimensional ℝ E] [TopologicalSpace X] (I : ModelWithCorners ℝ E H)
    (p : N → X) (𝒢 : Set (OpenPartialHomeomorph N N)) (R : Set N) : Prop where
  continuous : Continuous p
  isOpenMap : IsOpenMap p
  refl_mem : .refl N ∈ 𝒢
  trans_mem {φ ψ : OpenPartialHomeomorph N N} : φ ∈ 𝒢 → ψ ∈ 𝒢 → φ.trans ψ ∈ 𝒢
  isMove {φ : OpenPartialHomeomorph N N} : φ ∈ 𝒢 → IsMove I p φ
  isOpen_regular : IsOpen R
  mem_regular_iff {φ : OpenPartialHomeomorph N N} {y : N} :
    φ ∈ 𝒢 → y ∈ φ.source → (φ y ∈ R ↔ y ∈ R)
  exists_move {y z : N} : p y = p z → ∃ φ ∈ 𝒢, y ∈ φ.source ∧ φ y = z
  exists_orbit (y : N) : ∃ W, IsOpen W ∧ y ∈ W ∧ ∃ s : Finset (OpenPartialHomeomorph N N),
    (∀ φ ∈ s, φ ∈ 𝒢 ∧ W ⊆ φ.source ∧ MapsTo φ W W) ∧
    (∀ u ∈ W, SurjOn (fun φ : OpenPartialHomeomorph N N => φ u) s (W ∩ p ⁻¹' {p u})) ∧
    ∀ u ∈ W ∩ R, InjOn (fun φ : OpenPartialHomeomorph N N => φ u) s
  null_compl_regular [MeasurableSpace E] [BorelSpace E] (c : N) : (finBasis ℝ E).addHaar
    {z ∈ (extChartAt I c).target | (extChartAt I c).symm z ∉ R} = 0

namespace IsMoveClass

variable [FiniteDimensional ℝ E] [SigmaCompactSpace N] [TopologicalSpace X]
  {𝒢 : Set (OpenPartialHomeomorph N N)} {R : Set N} (h : IsMoveClass I p 𝒢 R)

include h in
/-- Countably many moves suffice. -/
private theorem exists_moves : ∃ Γ : Set (OpenPartialHomeomorph N N), Γ.Countable ∧ .refl N ∈ Γ ∧
    Γ ⊆ 𝒢 ∧ (∀ y z, p y = p z → ∃ φ ∈ Γ, y ∈ φ.source ∧ φ y = z) ∧
    ∀ y, ∃ W, IsOpen W ∧ y ∈ W ∧ ∃ s : Finset (OpenPartialHomeomorph N N),
      (∀ φ ∈ s, φ ∈ Γ ∧ W ⊆ φ.source ∧ MapsTo φ W W) ∧
      (∀ u ∈ W, SurjOn (fun φ : OpenPartialHomeomorph N N => φ u) s (W ∩ p ⁻¹' {p u})) ∧
      ∀ u ∈ W ∩ R, InjOn (fun φ : OpenPartialHomeomorph N N => φ u) s := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  choose W hWo hW s hs hsurj hinj using h.exists_orbit
  choose φ hφ hφs hφe using fun q : {q : N × N | p q.1 = p q.2} => h.exists_move q.2
  obtain ⟨C, hC, hCW⟩ := TopologicalSpace.countable_cover_nhds fun y => (hWo y).mem_nhds (hW y)
  -- near a pair of points over the same point
  let O (q : {q : N × N | p q.1 = p q.2}) : Set {q : N × N | p q.1 = p q.2} :=
    Subtype.val ⁻¹' (W q.1.1 ×ˢ ((φ q).target ∩ (φ q).symm ⁻¹' W q.1.1))
  obtain ⟨D, hD, hDO⟩ := TopologicalSpace.countable_cover_nhds (f := O) fun q => by
    refine (((hWo _).prod ((φ q).isOpen_inter_preimage_symm (hWo _))).preimage
      continuous_subtype_val).mem_nhds ⟨hW _, ?_, ?_⟩
    · rw [← hφe q]
      exact (φ q).map_source (hφs q)
    · rw [mem_preimage, ← hφe q, (φ q).left_inv (hφs q)]
      exact hW _
  let S (c : N) : Set (OpenPartialHomeomorph N N) := s c
  have hS (c : N) : (S c).Countable := (s c).countable_toSet
  refine ⟨insert (.refl N) ((⋃ c ∈ C, S c) ∪ ⋃ q ∈ D, (·.trans (φ q)) '' S q.1.1),
    ((hC.biUnion fun c _ => hS c).union (hD.biUnion fun q _ => (hS q.1.1).image _)).insert _,
    mem_insert _ _, ?_, fun y z hyz => ?_, fun y => ?_⟩
  · intro ψ
    simp only [mem_insert_iff, mem_union, mem_iUnion]
    rintro (rfl | ⟨c, -, hψ⟩ | ⟨q, -, ψ, hψ, rfl⟩)
    · exact h.refl_mem
    · exact (hs c ψ hψ).1
    · exact h.trans_mem (hs _ ψ hψ).1 (hφ q)
  · obtain ⟨q, hq, hyq, hzq, hzq'⟩ :=
      mem_iUnion₂.1 (hDO ▸ mem_univ (⟨(y, z), hyz⟩ : {q : N × N | p q.1 = p q.2}))
    obtain ⟨ψ, hψ, e : ψ y = (φ q).symm z⟩ :=
      hsurj _ _ hyq ⟨hzq', ((h.isMove (hφ q)).symm.proj_apply hzq).trans hyz.symm⟩
    refine ⟨ψ.trans (φ q), .inr (.inr (mem_iUnion₂.2 ⟨q, hq, ψ, hψ, rfl⟩)),
      ⟨(hs _ ψ hψ).2.1 hyq, ?_⟩, ?_⟩
    · show ψ y ∈ (φ q).source
      rw [e]
      exact (φ q).map_target hzq
    · rw [OpenPartialHomeomorph.trans_apply, e]
      exact (φ q).right_inv hzq
  · obtain ⟨c, hc, hy⟩ := mem_iUnion₂.1 (hCW ▸ mem_univ y)
    exact ⟨W c, hWo c, hy, s c, fun ψ hψ => ⟨.inr (.inl (mem_iUnion₂.2 ⟨c, hc, hψ⟩)),
      (hs c ψ hψ).2⟩, hsurj c, hinj c⟩

/-- Countably many moves which suffice. -/
private def Moves : Set (OpenPartialHomeomorph N N) := h.exists_moves.choose

private theorem exists_enumeration :
    ∃ e : ℕ → h.Moves, Surjective e ∧ (e 0).1 = .refl N := by
  obtain ⟨h1, h2, -⟩ := h.exists_moves.choose_spec
  have : Countable h.Moves := h1.to_subtype
  have : Nonempty h.Moves := ⟨⟨_, h2⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat h.Moves
  exact ⟨fun n => n.casesOn ⟨_, h2⟩ e, fun φ => (he φ).elim fun n hn => ⟨n + 1, hn⟩, rfl⟩

/-- An enumeration of the moves which begins with the identity. -/
private def enum : ℕ → h.Moves := h.exists_enumeration.choose

variable {l : X → N} (hl : ∀ x, p (l x) = x)

include hl in
private theorem exists_enum_lift (y : N) :
    ∃ n, l (p y) ∈ (h.enum n).1.source ∧ (h.enum n).1 (l (p y)) = y := by
  obtain ⟨φ, hφ, h1⟩ := h.exists_moves.choose_spec.2.2.2.1 (l (p y)) y (hl _)
  obtain ⟨n, hn⟩ := h.exists_enumeration.choose_spec.1 ⟨φ, hφ⟩
  exact ⟨n, by rwa [enum, hn]⟩

open scoped Classical in
/-- The move from the chosen point of a fibre to another one. -/
private def base (y : N) : h.Moves := h.enum (Nat.find (h.exists_enum_lift hl y))

open scoped Classical in
private theorem base_lift (x : X) : (h.base hl (l x)).1 = .refl N := by
  have h1 := h.exists_enumeration.choose_spec.2
  have h2 : Nat.find (h.exists_enum_lift hl (l x)) = 0 := by
    rw [Nat.find_eq_zero, enum, h1, hl]
    exact ⟨mem_univ _, rfl⟩
  rw [base, h2, enum, h1]

variable [T2Space N] [MeasurableSpace N] [BorelSpace N]
  (hm : Measurable[borel X, borel N] l)

include hm in
open scoped Classical in
private theorem measurableSet_base (φ : h.Moves) : MeasurableSet {y | h.base hl y = φ} := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  borelize X
  rw [← BorelSpace.measurable_eq (α := X), ← BorelSpace.measurable_eq (α := N)] at hm
  have hl' : Measurable fun y : N => l (p y) := hm.comp h.continuous.measurable
  have h1 : Measurable fun y : N => Nat.find (h.exists_enum_lift hl y) := by
    refine measurable_find _ fun k => ?_
    set ψ := (h.enum k).1
    have h2 : {y | l (p y) ∈ ψ.source ∧ ψ (l (p y)) = y} =
        {y | l (p y) ∈ ψ.source} ∩ {y | ψ.source.piecewise ψ id (l (p y)) = y} := by
      ext y
      refine and_congr_right fun hy => ?_
      rw [mem_ofPred_eq, piecewise_eq_of_mem _ _ _ hy]
    rw [h2]
    exact (ψ.open_source.measurableSet.preimage hl').inter (isClosed_diagonal.measurableSet.preimage
      (((ψ.continuousOn.measurable_piecewise continuousOn_id ψ.open_source.measurableSet).comp
        hl').prodMk measurable_id))
  exact (MeasurableSet.of_discrete (s := {n | h.enum n = φ})).preimage h1

variable [IsManifold I ∞ N]

/-- **The orbifold** which a class of moves defines. -/
@[implicit_reducible]
def orbifoldSpace : OrbifoldSpace I X where
  Cover := N
  proj := p
  continuous_proj := h.continuous
  isOpenMap_proj := h.isOpenMap
  Move := h.Moves
  countable_move := h.exists_moves.choose_spec.1.to_subtype
  move φ := φ.1
  contMDiffOn_move φ := (h.isMove (h.exists_moves.choose_spec.2.2.1 φ.2)).contMDiffOn
  contMDiffOn_move_symm φ := (h.isMove (h.exists_moves.choose_spec.2.2.1 φ.2)).contMDiffOn_symm
  proj_move φ _ := (h.isMove (h.exists_moves.choose_spec.2.2.1 φ.2)).proj_apply
  regular := R
  isOpen_regular := h.isOpen_regular
  move_mem_regular_iff φ _ := h.mem_regular_iff (h.exists_moves.choose_spec.2.2.1 φ.2)
  null_compl_regular := h.null_compl_regular
  exists_orbit y := by
    classical
    obtain ⟨W, hW, hy, s, hs, h1, h2⟩ := h.exists_moves.choose_spec.2.2.2.2 y
    refine ⟨W, hW, hy, s.subtype (· ∈ h.Moves), fun φ hφ => ?_, fun u hu z hz => ?_,
      fun u hu φ hφ ψ hψ e => ?_⟩
    · exact (hs φ (Finset.mem_subtype.1 hφ)).2
    · obtain ⟨φ, hφ, e⟩ := h1 u hu hz
      exact ⟨⟨φ, (hs φ hφ).1⟩, Finset.mem_subtype.2 hφ, e⟩
    · exact Subtype.ext (h2 u hu (Finset.mem_subtype.1 hφ) (Finset.mem_subtype.1 hψ) e)
  lift := l
  proj_lift := hl
  measurable_lift := by
    intros
    rwa [BorelSpace.measurable_eq (α := X), BorelSpace.measurable_eq (α := N)]
  base := h.base hl
  measurableSet_base := h.measurableSet_base hl hm
  lift_mem_source y := by
    classical exact (Nat.find_spec (h.exists_enum_lift hl y)).1
  move_base y := by
    classical exact (Nat.find_spec (h.exists_enum_lift hl y)).2
  base_lift x := .of_forall fun y => by rw [h.base_lift]; rfl

/-- The moves of the orbifold are in the class. -/
theorem move_mem : letI := h.orbifoldSpace hl hm
    ∀ m : OrbifoldSpace.Move I X, (OrbifoldSpace.move m : OpenPartialHomeomorph N N) ∈ 𝒢 :=
  fun m => h.exists_moves.choose_spec.2.2.1 m.2

end IsMoveClass

end FurtherProofs.Orbifold
