/-
Strongly admissible pairs of equivalent systems are related by moves that keep classes of circles.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.EquivalentPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceRelations.Proofs.Records

/-!
# Related pairs of systems

Two strongly admissible pairs of systems of circles on one Heegaard surface have related vertices
when their lower and their upper systems are equivalent and in given classes, in which systems can
be wound round others.  Wound systems lead from the one pair to the other by admissible triples,
and the vertices over a strongly admissible pair are related.

## Main definitions

* `FurtherProofs.FloerNaturality.HasWoundSystems A f s p q`: systems are wound inside the class.
* `FurtherProofs.FloerNaturality.ArePairsRelated R g g'`: all vertices over two pairs are related.

## Main results

* `FurtherProofs.FloerNaturality.IsSurfaceRelation.of_equivalent`: equivalent pairs.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.MOV HeegaardFloer.CurveFamily Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {A : Stage X.toClosed}
  {a b c a' b' a'' b'' : Fin A.diagram.d → Circle → A.diagram.Surface}

/-- The circles of a system on the surface of a stage as curves in the manifold. -/
def curves (A : Stage X.toClosed) (a : Fin A.diagram.d → Circle → A.diagram.Surface) :
    Set (Set X.carrier) :=
  range fun i => range (A.map ∘ a i)

/-- Systems with circles in the class `p` can be wound round finitely many systems with circles in
the classes `p` and `q`, off finitely many points, without leaving the class `p`. -/
def HasWoundSystems (A : Stage X.toClosed) (f : Flavour) (s : X.SpinClass)
    (p q : Set (Set (Set X.carrier))) : Prop :=
  ∀ ⦃avoid : Set A.diagram.Surface⦄, avoid.Finite → range A.diagram.w ⊆ avoid →
    ∀ ⦃β : Fin A.diagram.d → Circle → A.diagram.Surface⦄, IsSystem avoid β → curves A β ∈ p →
    ∀ ⦃m : ℕ⦄ ⦃α : Fin m → Fin A.diagram.d → Circle → A.diagram.Surface⦄,
      (∀ k, IsSystem (range A.diagram.w) (α k) ∧ curves A (α k) ∈ p ∪ q) →
    ∀ ⦃P : Set A.diagram.Surface⦄, P.Finite →
      ∃ β', curves A β' ∈ p ∧ IsSystem avoid β' ∧ IsSmoothCircleIsotopy avoid β β' ∧
        Disjoint P (Manifold3.circleSet β') ∧ A.IsWoundRound f s (range α) β'

/-- All vertices over two pairs of systems are related, in both directions. -/
def ArePairsRelated (R : FloerVertex X f s → FloerVertex X f s → Prop) (g : A.IsSystemPair a b)
    (g' : A.IsSystemPair a' b') : Prop :=
  ∀ n n', g.stage.IsOver n.diagram → g'.stage.IsOver n'.diagram → R n n' ∧ R n' n

/-- The pair has circles in the classes `p` and `q`, and is admissible as the minus flavour and as
the given flavour ask. -/
structure IsStrongPair (f : Flavour) (s : X.SpinClass) (p q : Set (Set (Set X.carrier)))
    (g : A.IsSystemPair a b) : Prop where
  lower_mem : curves A a ∈ p
  upper_mem : curves A b ∈ q
  minus : g.stage.IsAdmissibleFor X.orientation .minus s
  isAdmissible : g.stage.IsAdmissibleFor X.orientation f s

/-- The relation of pairs is symmetric. -/
theorem ArePairsRelated.symm {R : FloerVertex X f s → FloerVertex X f s → Prop}
    {g : A.IsSystemPair a b} {g' : A.IsSystemPair a' b'} (h : ArePairsRelated R g g') :
    ArePairsRelated R g' g :=
  fun n n' hn hn' => (h n' n hn' hn).symm

/-- Strong admissibility gives both kinds. -/
theorem IsStrongPair.of_strong {p q : Set (Set (Set X.carrier))} {g : A.IsSystemPair a b}
    (ha : curves A a ∈ p) (hb : curves A b ∈ q)
    (h : g.stage.IsStronglyAdmissibleFor X.orientation s) : IsStrongPair f s p q g :=
  ⟨ha, hb, h.isAdmissibleFor _, h.isAdmissibleFor f⟩

namespace IsSurfaceRelation

variable {p q : Set (Set (Set X.carrier))} {R : FloerVertex X f s → FloerVertex X f s → Prop}
  (hR : IsSurfaceRelation (closure A.side) p q R)

/-- Diagrams over a pair have its circles. -/
theorem _root_.FurtherProofs.FloerNaturality.IsStrongPair.hasCirclesIn {g : A.IsSystemPair a b}
    (hg : IsStrongPair f s p q g) {D : AnalyticDiagram X.orientation} (h : g.stage.IsOver D) :
    HasCirclesIn (closure A.side) p q D :=
  ⟨h.lowerBody_eq, h.lower_eq ▸ hg.lower_mem, h.upper_eq ▸ hg.upper_mem⟩

include hR

/-- The relation leads from one pair to another through a strongly admissible one. -/
theorem trans_pairs {g : A.IsSystemPair a b} {g' : A.IsSystemPair a' b'}
    {g'' : A.IsSystemPair a'' b''} (h : ArePairsRelated R g g')
    (hw : A.map '' range A.diagram.w = {X.basepoint})
    (hg' : g'.stage.IsStronglyAdmissibleFor X.orientation s) (h' : ArePairsRelated R g' g'') :
    ArePairsRelated R g g'' := by
  intro n n'' hn hn''
  obtain ⟨n', hn', -⟩ :=
    g'.stage.exists_vertex_over hg' hw f FloerTheory.GenericPaths.nonempty_genericPaths
  exact ⟨hR.trans (h n n' hn hn').1 (h' n' n'' hn' hn'').1,
    hR.trans (h' n' n'' hn' hn'').2 (h n n' hn hn').2⟩

/-- If some vertex over the one pair is related to some vertex over the other, then all are. -/
theorem of_exists {g : A.IsSystemPair a b} {g' : A.IsSystemPair a' b'}
    (hg : IsStrongPair f s p q g) (hg' : IsStrongPair f s p q g') {m m' : FloerVertex X f s}
    (hm : g.stage.IsOver m.diagram) (hm' : g'.stage.IsOver m'.diagram) (h : R m m')
    {n n' : FloerVertex X f s} (hn : g.stage.IsOver n.diagram) (hn' : g'.stage.IsOver n'.diagram) :
    R n n' :=
  hR.trans (hR.of_isOver hn hm (hg.hasCirclesIn hn) (hn.isAdmissibleFor hg.minus))
    (hR.trans h (hR.of_isOver hm' hn' (hg'.hasCirclesIn hm') (hm'.isAdmissibleFor hg'.minus)))

/-- **An admissible change of the upper system.** -/
theorem upper (hw : A.map '' range A.diagram.w = {X.basepoint}) {g : A.IsSystemPair a b}
    {g' : A.IsSystemPair a c} (hg : IsStrongPair f s p q g) (hg' : IsStrongPair f s p q g')
    (hbc : Crosses b c) (h3 : ∀ i j l, range (a i) ∩ range (b j) ∩ range (c l) = ∅)
    (heq : A.AreEquivalent b c)
    (htri : A.IsAdmissibleTriple f a b c (A.pairing s a b) (A.pairing s a c)) :
    ArePairsRelated R g g' := by
  have one : ∀ {b c : Fin A.diagram.d → Circle → A.diagram.Surface} {g : A.IsSystemPair a b}
      {g' : A.IsSystemPair a c}, IsStrongPair f s p q g → IsStrongPair f s p q g' → Crosses b c →
      (∀ i j l, range (a i) ∩ range (b j) ∩ range (c l) = ∅) → A.AreEquivalent b c →
      A.IsAdmissibleTriple f a b c (A.pairing s a b) (A.pairing s a c) →
      ∀ {n n'}, g.stage.IsOver n.diagram → g'.stage.IsOver n'.diagram → R n n' := by
    intro b c g g' hg hg' hbc h3 heq htri n n' hn hn'
    let g₁ : g.stage.IsSystemPair a c :=
      ⟨rfl, g'.lower, g'.upper, g'.crosses, g'.lower_bounds, g'.upper_bounds⟩
    obtain ⟨m, m', hm, hm', hσ, -⟩ := g.stage.exists_triangleStep (f := f) (s := s) hg.minus.1 g₁
      g'.upper g'.crosses hbc h3 (.inl ⟨rfl, rfl⟩) hw (Fin.cast A.k_eq_one.symm 0)
      (fun D hD => hD.isAdmissibleFor hg.isAdmissible)
      (fun D hD => Stage.IsOver.isAdmissibleFor (A := g'.stage)
        ⟨hD.1, hD.2, hD.3, hD.4, hD.5⟩ hg'.isAdmissible)
      FloerTheory.GenericPaths.nonempty_genericPaths
    obtain ⟨σ⟩ := hσ rfl rfl (heq _).1 htri
    have hm₁ : g'.stage.IsOver m'.diagram := ⟨hm'.1, hm'.2, hm'.3, hm'.4, hm'.5⟩
    exact hR.of_exists hg hg' hm hm₁
      (hR.of_upper (hg.hasCirclesIn hm) (hg'.hasCirclesIn hm₁) σ) hn hn'
  exact fun n n' hn hn' => ⟨one hg hg' hbc h3 heq htri hn hn',
    one hg' hg (crosses_symm hbc) (fun i j l => by rw [inter_right_comm]; exact h3 i l j) heq.symm
      (isAdmissibleForPairings_swap htri) hn' hn⟩

/-- **An admissible change of the lower system.** -/
theorem lower (hw : A.map '' range A.diagram.w = {X.basepoint}) {g : A.IsSystemPair a b}
    {g' : A.IsSystemPair c b} (hg : IsStrongPair f s p q g) (hg' : IsStrongPair f s p q g')
    (hac : Crosses a c) (h3 : ∀ i j l, range (a i) ∩ range (b j) ∩ range (c l) = ∅)
    (heq : A.AreEquivalent a c)
    (htri : A.IsAdmissibleTriple f b a c (A.pairing s a b) (A.pairing s c b)) :
    ArePairsRelated R g g' := by
  have one : ∀ {a c : Fin A.diagram.d → Circle → A.diagram.Surface} {g : A.IsSystemPair a b}
      {g' : A.IsSystemPair c b}, IsStrongPair f s p q g → IsStrongPair f s p q g' → Crosses a c →
      (∀ i j l, range (a i) ∩ range (b j) ∩ range (c l) = ∅) → A.AreEquivalent a c →
      A.IsAdmissibleTriple f b a c (A.pairing s a b) (A.pairing s c b) →
      ∀ {n n'}, g.stage.IsOver n.diagram → g'.stage.IsOver n'.diagram → R n n' := by
    intro a c g g' hg hg' hac h3 heq htri n n' hn hn'
    let g₁ : g.stage.IsSystemPair c b :=
      ⟨rfl, g'.lower, g'.upper, g'.crosses, g'.lower_bounds, g'.upper_bounds⟩
    obtain ⟨m, m', hm, hm', -, hσ⟩ := g.stage.exists_triangleStep (f := f) (s := s) hg.minus.1 g₁
      g'.lower hac (crosses_symm g'.crosses) h3 (.inr ⟨rfl, rfl⟩) hw (Fin.cast A.k_eq_one.symm 0)
      (fun D hD => hD.isAdmissibleFor hg.isAdmissible)
      (fun D hD => Stage.IsOver.isAdmissibleFor (A := g'.stage)
        ⟨hD.1, hD.2, hD.3, hD.4, hD.5⟩ hg'.isAdmissible)
      FloerTheory.GenericPaths.nonempty_genericPaths
    obtain ⟨σ⟩ := hσ rfl rfl (heq _).1
      (isAdmissibleForPairings_reverse htri rfl (fun _ _ h => h) (fun _ _ h => h)
        fun _ _ h => h)
    have hm₁ : g'.stage.IsOver m'.diagram := ⟨hm'.1, hm'.2, hm'.3, hm'.4, hm'.5⟩
    exact hR.of_exists hg hg' hm hm₁
      (hR.of_lower (hg.hasCirclesIn hm) (hg'.hasCirclesIn hm₁) σ) hn hn'
  exact fun n n' hn hn' => ⟨one hg hg' hac h3 heq htri hn hn',
    one hg' hg (crosses_symm hac) (fun i j l => by
      rw [inter_comm (range (c i)), inter_assoc, inter_comm (range (c i)), ← inter_assoc,
        inter_comm (range (b j))]
      exact h3 l j i) heq.symm (isAdmissibleForPairings_swap htri) hn' hn⟩

/-- Pairs with one upper system and equivalent lower systems that cross admissibly. -/
theorem of_crosses (hqp : HasWoundSystems A f s q p)
    (hw : A.map '' range A.diagram.w = {X.basepoint}) {g : A.IsSystemPair a b}
    {g' : A.IsSystemPair a' b} (hg : IsStrongPair f s p q g) (hg' : IsStrongPair f s p q g')
    (ha : A.AreEquivalent a a') (hx : Crosses a a')
    (hadm : Manifold3.IsAdmissibleDiagram univ a a' (range A.diagram.w)) :
    ArePairsRelated R g g' := by
  have hfam := fun {S : Set A.diagram.Surface} {c : Fin A.diagram.d → Circle → A.diagram.Surface}
    (h : IsSystem S c) => Stage.isCurveFamily_of_isSystem (A := A) h
  obtain ⟨Q, hQf, hQd, hwit⟩ := g.exists_witness hw hg.isAdmissible
  obtain ⟨Q', hQf', hQd', hwit'⟩ := g'.exists_witness hw hg'.isAdmissible
  rw [disjoint_union_right] at hQd hQd'
  have hb : IsSystem (range A.diagram.w ∪ (Q ∪ Q')) b :=
    ⟨g.upper.isSmoothEmbedding, g.upper.disjoint, fun i => disjoint_union_right.2
      ⟨g.upper.disjoint_avoid i, disjoint_union_right.2
        ⟨(hQd.2.mono_right (subset_iUnion_of_subset i subset_rfl)).symm,
          (hQd'.2.mono_right (subset_iUnion_of_subset i subset_rfl)).symm⟩⟩,
      g.upper.isPreconnected_compl⟩
  -- an upper system wound round all, off the witnesses
  obtain ⟨β, hβq, hβ, hiso, hP, hβw⟩ := hqp
    ((finite_range A.diagram.w).union (hQf.union hQf')) subset_union_left hb hg.upper_mem
    (α := ![a, a', b]) (fun k => by
      fin_cases k
      exacts [⟨g.lower, .inr hg.lower_mem⟩, ⟨g'.lower, .inr hg'.lower_mem⟩,
        ⟨g.upper, .inl hg.upper_mem⟩])
    (P := Manifold3.circleSet a ∩ Manifold3.circleSet b ∪
      Manifold3.circleSet a' ∩ Manifold3.circleSet b ∪
      Manifold3.circleSet a ∩ Manifold3.circleSet a')
    (((finite_curves_inter (hfam g.lower) (hfam g.upper) g.crosses).union
      (finite_curves_inter (hfam g'.lower) (hfam g'.upper) g'.crosses)).union
      (finite_curves_inter (hfam g.lower) (hfam g'.lower) hx))
  have h₀ : (a ∈ range ![a, a', b]) := ⟨0, rfl⟩
  have h₁ : (a' ∈ range ![a, a', b]) := ⟨1, rfl⟩
  have h₂ : (b ∈ range ![a, a', b]) := ⟨2, rfl⟩
  simp only [disjoint_union_left] at hP
  have hβs : IsSystem (range A.diagram.w) β := hβ.mono subset_union_left
  have hβb : A.BoundsIn A.sideᶜ β := g.upper_bounds.of_isotopy (fun x _ => (A.map_mem x).2) hiso
  let g₁ : A.IsSystemPair a β := ⟨rfl, g.lower, hβs, hβw.crosses a h₀, g.lower_bounds, hβb⟩
  let g₂ : A.IsSystemPair a' β := ⟨rfl, g'.lower, hβs, hβw.crosses a' h₁, g'.lower_bounds, hβb⟩
  have s₁ : g₁.stage.IsStronglyAdmissibleFor X.orientation s :=
    ⟨hg.minus.1, (hβw.admissible a h₀).1, fun m => (hβw.strong a h₀ m).1⟩
  have s₂ : g₂.stage.IsStronglyAdmissibleFor X.orientation s :=
    ⟨hg.minus.1, (hβw.admissible a' h₁).1, fun m => (hβw.strong a' h₁ m).1⟩
  have i₁ : IsStrongPair f s p q g₁ := .of_strong hg.lower_mem hβq s₁
  have i₂ : IsStrongPair f s p q g₂ := .of_strong hg'.lower_mem hβq s₂
  have ebβ : A.AreEquivalent b β := .of_isotopy subset_union_left hiso
  have e₁ : ArePairsRelated R g g₁ := hR.upper hw hg i₁ (hβw.crosses b h₂)
    (fun i j l => (Stage.inter_eq_empty_of_disjoint hP.1.1 i j l).1) ebβ
    (hwit β hβs g₁.crosses (hβw.crosses b h₂) (isSmoothCircleIsotopy_mono hiso
      (union_subset_union_right _ subset_union_left)) (hβw.admissible b h₂).1)
  have e₂ : ArePairsRelated R g₁ g₂ := hR.lower hw i₁ i₂ hx
    (fun i j l => (Stage.inter_eq_empty_of_disjoint hP.2 i l j).2.1) ha
    (hβw.lower_triple a h₀ a' h₁ hx hadm)
  have e₃ : ArePairsRelated R g' g₂ := hR.upper hw hg' i₂ (hβw.crosses b h₂)
    (fun i j l => (Stage.inter_eq_empty_of_disjoint hP.1.2 i j l).1) ebβ
    (hwit' β hβs g₂.crosses (hβw.crosses b h₂) (isSmoothCircleIsotopy_mono hiso
      (union_subset_union_right _ subset_union_right)) (hβw.admissible b h₂).1)
  exact hR.trans_pairs (hR.trans_pairs e₁ hw s₁ e₂) hw s₂ e₃.symm

/-- **Strongly admissible pairs of equivalent systems are related.** -/
theorem of_equivalent (hpq : HasWoundSystems A f s p q) (hqp : HasWoundSystems A f s q p)
    (hw : A.map '' range A.diagram.w = {X.basepoint}) {g : A.IsSystemPair a b}
    {g' : A.IsSystemPair a' b'} (hg : IsStrongPair f s p q g) (hg' : IsStrongPair f s p q g')
    (ha : A.AreEquivalent a a') (hb : A.AreEquivalent b b') : ArePairsRelated R g g' := by
  have hfam := fun {S : Set A.diagram.Surface} {c : Fin A.diagram.d → Circle → A.diagram.Surface}
    (h : IsSystem S c) => Stage.isCurveFamily_of_isSystem (A := A) h
  -- an upper system wound round both, and a lower one wound round all
  obtain ⟨δ, hδq, hδ, hδiso, -, hδw⟩ := hqp (finite_range _) subset_rfl g'.upper hg'.upper_mem
    (α := ![b, b']) (fun k => by
      fin_cases k
      exacts [⟨g.upper, .inl hg.upper_mem⟩, ⟨g'.upper, .inl hg'.upper_mem⟩])
    (P := ∅) finite_empty
  have hbδ : Crosses b δ := hδw.crosses b ⟨0, rfl⟩
  have hδb' : Crosses δ b' := crosses_symm (hδw.crosses b' ⟨1, rfl⟩)
  obtain ⟨α, hαp, hα, hiso, hP, hαw⟩ := hpq (finite_range _) subset_rfl g.lower hg.lower_mem
    (α := ![a, a', b, δ, b']) (fun k => by
      fin_cases k
      exacts [⟨g.lower, .inl hg.lower_mem⟩, ⟨g'.lower, .inl hg'.lower_mem⟩,
        ⟨g.upper, .inr hg.upper_mem⟩, ⟨hδ, .inr hδq⟩, ⟨g'.upper, .inr hg'.upper_mem⟩])
    (P := Manifold3.circleSet b ∩ Manifold3.circleSet δ ∪
      Manifold3.circleSet δ ∩ Manifold3.circleSet b')
    ((finite_curves_inter (hfam g.upper) (hfam hδ) hbδ).union
      (finite_curves_inter (hfam hδ) (hfam g'.upper) hδb'))
  simp only [disjoint_union_left] at hP
  have h₀ : (a ∈ range ![a, a', b, δ, b']) := ⟨0, rfl⟩
  have h₁ : (a' ∈ range ![a, a', b, δ, b']) := ⟨1, rfl⟩
  have h₂ : (b ∈ range ![a, a', b, δ, b']) := ⟨2, rfl⟩
  have h₃ : (δ ∈ range ![a, a', b, δ, b']) := ⟨3, rfl⟩
  have h₄ : (b' ∈ range ![a, a', b, δ, b']) := ⟨4, rfl⟩
  have hαb : A.BoundsIn (closure A.side) α :=
    g.lower_bounds.of_isotopy (fun x _ => (A.map_mem x).1) hiso
  have pair : ∀ c ∈ range ![a, a', b, δ, b'], IsSystem (range A.diagram.w) c →
      A.BoundsIn A.sideᶜ c → curves A c ∈ q → ∃ g : A.IsSystemPair α c, IsStrongPair f s p q g ∧
        g.stage.IsStronglyAdmissibleFor X.orientation s := fun c hc hcs hcb hcq => by
    let g : A.IsSystemPair α c := ⟨rfl, hα, hcs, crosses_symm (hαw.crosses c hc), hαb, hcb⟩
    have s₁ : g.stage.IsStronglyAdmissibleFor X.orientation s :=
      ⟨hg.minus.1, (hαw.admissible c hc).2, fun m => (hαw.strong c hc m).2⟩
    exact ⟨g, .of_strong hαp hcq s₁, s₁⟩
  obtain ⟨g₁, i₁, s₁⟩ := pair b h₂ g.upper g.upper_bounds hg.upper_mem
  obtain ⟨g₂, i₂, s₂⟩ :=
    pair δ h₃ hδ (g'.upper_bounds.of_isotopy (fun x _ => (A.map_mem x).2) hδiso) hδq
  obtain ⟨g₃, i₃, s₃⟩ := pair b' h₄ g'.upper g'.upper_bounds hg'.upper_mem
  have eaα : A.AreEquivalent a α := .of_isotopy subset_rfl hiso
  have eb'δ : A.AreEquivalent b' δ := .of_isotopy subset_rfl hδiso
  have e₁ : ArePairsRelated R g g₁ :=
    hR.of_crosses hqp hw hg i₁ eaα (hαw.crosses a h₀) (hαw.admissible a h₀).1
  have e₂ : ArePairsRelated R g₁ g₂ := hR.upper hw i₁ i₂ hbδ
    (fun i j l => (Stage.inter_eq_empty_of_disjoint hP.1 j l i).2.2) (hb.trans eb'δ)
    (hαw.upper_triple b h₂ δ h₃ hbδ (hδw.admissible b ⟨0, rfl⟩).1)
  have e₃ : ArePairsRelated R g₂ g₃ := hR.upper hw i₂ i₃ hδb'
    (fun i j l => (Stage.inter_eq_empty_of_disjoint hP.2 j l i).2.2) eb'δ.symm
    (hαw.upper_triple δ h₃ b' h₄ hδb' (hδw.admissible b' ⟨1, rfl⟩).2)
  have e₄ : ArePairsRelated R g' g₃ := hR.of_crosses hqp hw hg' i₃ (ha.symm.trans eaα)
    (hαw.crosses a' h₁) (hαw.admissible a' h₁).1
  exact hR.trans_pairs (hR.trans_pairs (hR.trans_pairs e₁ hw s₁ e₂) hw s₂ e₃) hw s₃ e₄.symm

end IsSurfaceRelation

end FurtherProofs.FloerNaturality

end
