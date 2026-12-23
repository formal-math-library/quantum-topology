/-
Multi-diagrams with lower and upper families and a set of generators for each pair.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.GuardedSetting
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.Proofs.TorsionGuards
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.Naturality

/-!
# Lower and upper families

Let some families of a multi-diagram with one basepoint be sets of lower circles, related by
isotopies and handleslides, and some others sets of upper circles, related in the same way.  With a
set of generators for each pair of a lower and an upper family that triangles with torsion corners
respect, and with guards against periodic domains, all triangle maps with a top generator in a
corner are defined.

## Main definitions

* `FurtherProofs.FloerNaturality.IsSide`: related families, as for the middle corner.
* `FurtherProofs.FloerNaturality.IsHalfSetting`: related families and a further one.
* `FurtherProofs.FloerNaturality.IsSideSetting`: lower and upper families.

## Main results

* `FurtherProofs.FloerNaturality.IsSideSetting.product_upper`,
  `FurtherProofs.FloerNaturality.IsSideSetting.product_lower`: the antichains of domains.
* `FurtherProofs.FloerNaturality.isSideSetting_of_isAdmissible`: torsion generators.
-/

open Set HeegaardFloer Manifold3 FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {f : Flavour} {T T' : Set (Fin N)}
  {a b i j l : Fin N}

/-- Torsion generators of two families have a guard when sums of periodic domains of pairs of the
families in `T` have both signs. -/
theorem hasBlockGuard_torsionGenerators (hk : D.k = 1) (hab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T)
    (h : ∀ P ∈ blockDomains D T, (∀ p ∉ ⋃ a, familySet D.curve a, 0 ≤ P p) →
      ∀ p ∉ ⋃ a, familySet D.curve a, P p = 0) (W : Set D.Surface) :
    HasBlockGuard D T W (torsionGenerators D m a b) := by
  intro x hx φ n g P hP hμ hg _ hle
  have hn : 2 * n = 2 * g (D.w m) := hx φ _ _ hμ ((hg _ (FloerTheory.mem_offCurves_of_notMem
    (fun k => D.w_notMem_circle' m a k) fun k => D.w_notMem_circle' m b k) _).2 rfl)
  have key := h _ (add_mem (sub_const_mem_blockDomains hk m hab ha hb hg) hP) fun p hp => by
    have := hle p hp
    simp only [Pi.add_apply]
    omega
  intro p hp
  have := key p hp
  simp only [Pi.add_apply] at this
  omega

/-- The families in `T` are related by isotopies and handleslides, and sums of periodic domains of
their pairs that are non-negative off the circles vanish there. -/
structure IsSide (D : MultiDiagram N) (m : Fin D.k) (T : Set (Fin N)) : Prop where
  /-- The families are related. -/
  joined : ∀ a ∈ T, ∀ b ∈ T, AreEquivalentFamilies (D.w m) (D.curve a) (D.curve b)
  /-- Their periodic domains have both signs. -/
  eq_zero : ∀ P ∈ blockDomains D T, (∀ p ∉ ⋃ a, familySet D.curve a, 0 ≤ P p) →
    ∀ p ∉ ⋃ a, familySet D.curve a, P p = 0

namespace IsSide

variable (h : IsSide D m T)
include h

/-- The families span the same windings. -/
theorem isBlock : FurtherTheory.FloerNaturality.IsBlock D T := fun a ha b hb =>
  FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies (h.joined a ha b hb)

/-- Torsion generators of two of the families have a guard. -/
theorem hasBlockGuard (hk : D.k = 1) (hab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T) (W : Set D.Surface) :
    HasBlockGuard D T W (torsionGenerators D m a b) :=
  hasBlockGuard_torsionGenerators hk hab ha hb h.eq_zero W

/-- Two of the families form an admissible diagram. -/
theorem isAdmissible_pair (hab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T) :
    (D.pair a b hab).IsAdmissible := by
  intro P hP hpos p hp
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set U : Set D.Surface := univ \ (circleSet (D.curve a) ∪ circleSet (D.curve b))
  have hU : IsOpen U := isOpen_univ.sdiff ((isClosed_familySet D.isCurveFamily_curve a).union
    (isClosed_familySet D.isCurveFamily_curve b))
  obtain ⟨q, hq, hqD⟩ := D.dense_compl_curves.inter_open_nonempty _ hU.connectedComponentIn
    ⟨p, mem_connectedComponentIn hp⟩
  rw [← hP.1 p hp q hq]
  exact h.eq_zero P (AddSubgroup.subset_closure ⟨a, ha, b, hb, hab, hP⟩) (fun r hr => hpos r
    ⟨mem_univ _, fun hm => hr (hm.elim (fun e => mem_iUnion.2 ⟨a, e⟩)
      fun e => mem_iUnion.2 ⟨b, e⟩)⟩) q hqD

end IsSide

/-- A set of generators of a pair as one of the pair in the other order. -/
abbrev swapSet (S : Set (D.Generator a b)) : Set (D.Generator b a) := swapGenerator ⁻¹' S

/-- The families in `T` are related, and their pairs with the family `i` have closed sets `S` of
generators with guards. -/
structure IsHalfSetting (D : MultiDiagram N) (m : Fin D.k) (f : Flavour) (i : Fin N)
    (T : Set (Fin N)) (S : ∀ b : Fin N, Set (D.Generator i b)) : Prop where
  /-- There is one basepoint. -/
  one : D.k = 1
  /-- The family `i` is not one of them. -/
  ne : ∀ b ∈ T, i ≠ b
  /-- The families are related. -/
  side : IsSide D m T
  /-- The sets are closed under classes of discs. -/
  closed : ∀ b ∈ T, ∀ hib, IsClassClosed (D.pair i b hib) (S b)
  /-- There are guards with the value at the basepoint prescribed. -/
  guard : ∀ b ∈ T, HasBlockGuard D T (range D.w) (S b)
  /-- For a flavour with negative levels there are guards without it. -/
  strong : (-1 : ℤ) ∈ f.levels → ∀ b ∈ T, HasBlockGuard D T ∅ (S b)

namespace IsHalfSetting

variable {S : ∀ b : Fin N, Set (D.Generator i b)} (H : IsHalfSetting D m f i T S)
include H

/-- **The antichains of a change of the upper circles.** -/
theorem product_upper (Δ : MultiAnalyticData D) (hj : j ∈ T) (hl : l ∈ T) (hjl : j ≠ l) :
    IsProductSetting D m f .minus f (S j) (torsionGenerators D m j l) (S l) :=
  isProductSetting_upper Δ H.one (H.ne j hj) hjl (H.ne l hl) H.side.isBlock (H.closed l hl _)
    (H.guard l hl) (fun hf => H.strong hf l hl) hj hl (H.closed j hj _) (H.guard j hj)
    (fun hf => H.strong hf j hj) (H.side.hasBlockGuard H.one hjl hj hl ∅)

/-- **The antichains of a change of the lower circles.** -/
theorem product_lower (Δ : MultiAnalyticData D) (hj : j ∈ T) (hl : l ∈ T) (hjl : j ≠ l) :
    IsProductSetting D m .minus f f (torsionGenerators D m j l) (swapSet (S l)) (swapSet (S j)) :=
  have hi := fun {b} (hb : b ∈ T) => H.ne b hb
  isProductSetting_lower Δ H.one hjl (hi hl).symm (hi hj).symm H.side.isBlock
    (isClassClosed_swap (hi hj) (H.closed j hj _)) (hasDomainGuard_swap (hi hj) (H.guard j hj))
    (fun hf => hasDomainGuard_swap (hi hj) (H.strong hf j hj)) hj hl
    (isClassClosed_swap (hi hl) (H.closed l hl _)) (hasDomainGuard_swap (hi hl) (H.guard l hl))
    (fun hf => hasDomainGuard_swap (hi hl) (H.strong hf l hl))
    (H.side.hasBlockGuard H.one hjl hj hl ∅)

end IsHalfSetting

/-- The families in `T` are lower circles and those in `T'` upper circles, with sets `S` of
generators that triangles with torsion corners respect and that have guards. -/
structure IsSideSetting (D : MultiDiagram N) (m : Fin D.k) (f : Flavour) (T T' : Set (Fin N))
    (S : ∀ a b : Fin N, Set (D.Generator a b)) : Prop where
  /-- There is one basepoint. -/
  one : D.k = 1
  /-- No family is on both sides. -/
  ne : ∀ a ∈ T, ∀ b ∈ T', a ≠ b
  /-- The lower circles. -/
  lower : IsSide D m T
  /-- The upper circles. -/
  upper : IsSide D m T'
  /-- The sets are closed under classes of discs. -/
  closed : ∀ a ∈ T, ∀ b ∈ T', ∀ hab, IsClassClosed (D.pair a b hab) (S a b)
  /-- There are guards with the value at the basepoint prescribed. -/
  guard : ∀ a ∈ T, ∀ b ∈ T',
    HasDomainGuard D (blockDomains D T ⊔ blockDomains D T') (range D.w) (S a b)
  /-- For a flavour with negative levels there are guards without it. -/
  strong : (-1 : ℤ) ∈ f.levels → ∀ a ∈ T, ∀ b ∈ T',
    HasDomainGuard D (blockDomains D T ⊔ blockDomains D T') ∅ (S a b)
  /-- Triangles of a change of the lower circles respect the sets. -/
  mem_lower : ∀ a' ∈ T, ∀ a ∈ T, ∀ b ∈ T', a' ≠ a → ∀ y ∈ torsionGenerators D m a' a, ∀ x v,
    Nonempty (D.TriClass y x v) → (x ∈ S a b ↔ v ∈ S a' b)
  /-- Triangles of a change of the upper circles respect the sets. -/
  mem_upper : ∀ a ∈ T, ∀ b ∈ T', ∀ b' ∈ T', b ≠ b' → ∀ y ∈ torsionGenerators D m b b', ∀ x v,
    Nonempty (D.TriClass x y v) → (x ∈ S a b ↔ v ∈ S a b')

namespace IsSideSetting

variable {S : ∀ a b : Fin N, Set (D.Generator a b)} (H : IsSideSetting D m f T T' S)
include H

/-- One lower family and the upper circles. -/
theorem halfUpper (hi : i ∈ T) : IsHalfSetting D m f i T' (S i) where
  one := H.one
  ne := H.ne i hi
  side := H.upper
  closed := H.closed i hi
  guard b hb := (H.guard i hi b hb).mono le_sup_right subset_rfl subset_rfl
  strong hf b hb := (H.strong hf i hi b hb).mono le_sup_right subset_rfl subset_rfl

/-- One upper family and the lower circles. -/
theorem halfLower (hl : l ∈ T') : IsHalfSetting D m f l T fun a => swapSet (S a l) where
  one := H.one
  ne a ha := (H.ne a ha l hl).symm
  side := H.lower
  closed a ha hla := isClassClosed_swap hla.symm (H.closed a ha l hl _)
  guard a ha := hasDomainGuard_swap (H.ne a ha l hl)
    ((H.guard a ha l hl).mono le_sup_left subset_rfl subset_rfl)
  strong hf a ha := hasDomainGuard_swap (H.ne a ha l hl)
    ((H.strong hf a ha l hl).mono le_sup_left subset_rfl subset_rfl)

/-- Triangles of a change of the upper circles respect the sets. -/
theorem matches_upper (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T') (hjl : j ≠ l) :
    ∀ y ∈ torsionGenerators D m j l, MatchesAlong y (S i j) (S i l) :=
  fun y hy x v => H.mem_upper i hi j hj l hl hjl y hy x v

/-- Triangles of a change of the lower circles respect the sets. -/
theorem matches_lower (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T') (hij : i ≠ j) :
    ∀ y ∈ torsionGenerators D m i j, MatchesAlong y (swapSet (S i l)) (swapSet (S j l)) :=
  fun y hy x v ⟨ψ⟩ => (H.mem_lower i hi j hj l hl hij y hy (swapGenerator v) (swapGenerator x)
    ⟨rotateClass (rotateClass ψ)⟩).symm

/-- **The antichains of a change of the upper circles.** -/
theorem product_upper (Δ : MultiAnalyticData D) (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T')
    (hjl : j ≠ l) :
    IsProductSetting D m f .minus f (S i j) (torsionGenerators D m j l) (S i l) :=
  (H.halfUpper hi).product_upper Δ hj hl hjl

/-- **The antichains of a change of the lower circles.** -/
theorem product_lower (Δ : MultiAnalyticData D) (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T')
    (hij : i ≠ j) :
    IsProductSetting D m .minus f f (torsionGenerators D m i j) (S j l) (S i l) :=
  (H.halfLower hl).product_lower Δ hi hj hij

end IsSideSetting

/-- Fewer families have fewer periodic domains. -/
theorem blockDomains_mono (h : T ⊆ T') : blockDomains D T ≤ blockDomains D T' :=
  AddSubgroup.closure_mono <| by
    rintro P ⟨a, ha, b, hb, hP⟩
    exact ⟨a, h ha, b, h hb, hP⟩

section Torsion

variable (hadm : D.IsAdmissible)
  (hT : ∀ a ∈ T, ∀ b ∈ T, AreEquivalentFamilies (D.w m) (D.curve a) (D.curve b))
include hadm

include hT in
/-- Related families of an admissible multi-diagram. -/
theorem isSide_of_isAdmissible : IsSide D m T where
  joined := hT
  eq_zero P hP hpos p hp := by
    by_contra hne
    obtain ⟨-, q, hq, hlt⟩ := hadm P (isMultiPeriodicDomain_of_blockDomains hP) ⟨p, hp, hne⟩
    exact (hpos q hq).not_gt hlt

variable (hk : D.k = 1) (hne : ∀ a ∈ T, ∀ b ∈ T', a ≠ b)
  (hT' : ∀ a ∈ T', ∀ b ∈ T', AreEquivalentFamilies (D.w m) (D.curve a) (D.curve b))
include hk hne hT hT'

/-- **Torsion generators** of an admissible multi-diagram. -/
theorem isSideSetting_of_isAdmissible {S : ∀ a b : Fin N, Set (D.Generator a b)}
    (hS : ∀ a ∈ T, ∀ b ∈ T', S a b ⊆ torsionGenerators D m a b)
    (closed : ∀ a ∈ T, ∀ b ∈ T', ∀ hab, IsClassClosed (D.pair a b hab) (S a b))
    (mem_lower : ∀ a' ∈ T, ∀ a ∈ T, ∀ b ∈ T', a' ≠ a → ∀ y ∈ torsionGenerators D m a' a, ∀ x v,
      Nonempty (D.TriClass y x v) → (x ∈ S a b ↔ v ∈ S a' b))
    (mem_upper : ∀ a ∈ T, ∀ b ∈ T', ∀ b' ∈ T', b ≠ b' → ∀ y ∈ torsionGenerators D m b b', ∀ x v,
      Nonempty (D.TriClass x y v) → (x ∈ S a b ↔ v ∈ S a b')) : IsSideSetting D m f T T' S where
  one := hk
  ne := hne
  lower := isSide_of_isAdmissible hadm hT
  upper := isSide_of_isAdmissible hadm hT'
  closed := closed
  guard a ha b hb := hasDomainGuard_of_isAdmissible hk m (hne a ha b hb) hadm
    (sup_le (blockDomains_mono (subset_univ _)) (blockDomains_mono (subset_univ _))) _
    (hS a ha b hb)
  strong _ a ha b hb := hasDomainGuard_of_isAdmissible hk m (hne a ha b hb) hadm
    (sup_le (blockDomains_mono (subset_univ _)) (blockDomains_mono (subset_univ _))) _
    (hS a ha b hb)
  mem_lower := mem_lower
  mem_upper := mem_upper

end Torsion

end FurtherProofs.FloerNaturality
