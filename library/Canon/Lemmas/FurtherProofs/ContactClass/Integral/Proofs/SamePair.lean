/-
Heegaard diagrams with one pair of systems of circles have the same classes along a frame, over the
integers.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.KeptTuples
import Canon.Lemmas.FurtherProofs.ContactClass.HatPerturbations.Proofs.Nearby
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.JoinedWindows
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.JoinedPerturbations
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.VertexWindows
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.Diffeotopy
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Squares
import Canon.Lemmas.FurtherProofs.FloerNaturality.Joined.Proofs.Transition
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceRelations.Proofs.OneStage

/-!
# One pair of systems with kept windows

Let a family of sets lie on a surface in a manifold.  Two vertices over pairs of systems there are
*joined along the sets* if moves over the integers join their generators with points in these sets.
The vertices over one pair are so joined if the windows absorb at all of them, and those of two
pairs are if a diffeotopy carries one pair to the other and keeps the points of the crossings in the
sets.

## Main definitions

* `FurtherProofs.ContactClass.JoinsSets W r n n'`: joined along the parts `r` of a family of sets.
* `FurtherProofs.ContactClass.JoinsSquares Ψ n n'`: joined along the squares of windows.

## Main results

* `FurtherProofs.ContactClass.joinsWindows_of_diagram_eq`: another path of structures.
* `FurtherProofs.ContactClass.joinsWindows_of_isOver`: vertices over one stage.
* `FurtherProofs.ContactClass.leadsTo_self`,
  `FurtherProofs.ContactClass.leadsTo_self_lower`: vertices over one pair.
* `FurtherProofs.ContactClass.leadsTo_of_ambientIsotopy`,
  `FurtherProofs.ContactClass.leadsTo_lower_of_ambientIsotopy`: diffeotopies of one system.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.MOV HeegaardFloer Manifold3
open StatementNotions FurtherProofs.FloerNaturality FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy Supplements.StructureJoinings
open RefinedNotions (KeepsWindows)
open Complex (I)
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass} {κ ι : Type*} [Preorder ι]
  {n n' : FloerVertex X Flavour.hat s}

/-- Steps from every system of orientations lead the families to each other. -/
theorem LeadsWindows.of_isSignedStepMap {n n' : FloerVertex X Flavour.hat s}
    {T : ι → Set (n.diagram.spinGenerators s)} {T' : ι → Set (n'.diagram.spinGenerators s)}
    (h : ∀ o, ∃ o' e, IsSignedStepMap n n' o o' e ∧ RestrictsTo T T' e) : LeadsWindows T T' :=
  fun o =>
    let ⟨o', e, he, hT⟩ := h o
    ⟨o', e, .single he, hT⟩

/-- Moves over the integers join the generators at `n` and `n'` with a point in each of the sets
`W j` on the surface of a stage, for the `j` in a part `r i` of the family. -/
def JoinsSets {A : Stage X.toClosed} (W : κ → Set A.diagram.Surface) (r : ι →o (Set κ)ᵒᵈ)
    (n n' : FloerVertex X Flavour.hat s) : Prop :=
  JoinsWindows (windows (fun j => A.map '' W j) n ∘ r) (windows (fun j => A.map '' W j) n' ∘ r)

/-- Moves over the integers join the generators at `n` and `n'` with points in the squares of the
windows `Ψ` on the surface of a stage. -/
abbrev JoinsSquares {A : Stage X.toClosed} (Ψ : κ → OpenPartialHomeomorph A.diagram.Surface ℂ) :
    FloerVertex X Flavour.hat s → FloerVertex X Flavour.hat s → Prop :=
  JoinsSets (fun j => square (Ψ j)) .id

variable {r : ι →o (Set κ)ᵒᵈ}

/-- Another path, for absorbing sets. -/
theorem joinsWindows_of_diagram_eq {n n' : FloerVertex X Flavour.hat s}
    (hg : 0 < n.diagram.genus) (h : n.diagram = n'.diagram) {W : κ → Set X.carrier}
    (hW : ∀ i, IsAbsorbing n.diagram
      (meeting n.diagram fun j : (OrderDual.ofDual (r i) : Set κ) => W j)) :
    JoinsWindows (windows W n ∘ r) (windows W n' ∘ r) := by
  have hd : 0 < n.diagram.genus + 1 - 1 := by omega
  have step : ∀ {n : FloerVertex X Flavour.hat s} {J : n.diagram.StructurePath}
      (hJ : J ∈ GenericPaths n.diagram), 0 < n.diagram.genus + 1 - 1 →
      (∀ i, IsAbsorbing n.diagram
        (meeting n.diagram fun j : (OrderDual.ofDual (r i) : Set κ) => W j)) →
      (∃ U, GenericPaths.IsNeighbourhoodFor n.diagram U ∧ (∀ r ∈ Icc (0 : ℝ) 1, n.path r ∈ U) ∧
        ∀ r ∈ Icc (0 : ℝ) 1, J r ∈ U) →
      LeadsWindows (windows W n ∘ r) (windows W { n with path := J, mem_generic := hJ } ∘ r) := by
    rintro n J hJ hd hW ⟨U, hU, hn, hJU⟩
    refine .of_isSignedStepMap fun o => ?_
    obtain ⟨e, he, hT⟩ :=
      exists_isSignedStripCount_mem hd n.isAdmissible hU n.mem_generic hn hJ hJU o
    have hs := IsSignedStepMap.perturbation _
      (IsSignedPerturbation.count (n := n) (J := J) (hJ := hJ) (o := o) hU e he)
    exact ⟨o, e, hs, hT (T := fun i => meeting n.diagram
      fun j : (OrderDual.ofDual (r i) : Set κ) => W j)
      (fun _ _ h _ hx j => hx ⟨j, r.monotone h j.2⟩) hW⟩
  have key : ∀ {n : FloerVertex X Flavour.hat s} {J : n.diagram.StructurePath}
      (hJ : J ∈ GenericPaths n.diagram), 0 < n.diagram.genus + 1 - 1 →
      (∀ i, IsAbsorbing n.diagram
        (meeting n.diagram fun j : (OrderDual.ofDual (r i) : Set κ) => W j)) →
      LeadsWindows (windows W n ∘ r) (windows W { n with path := J, mem_generic := hJ } ∘ r) := by
    intro n J hJ hd hW
    obtain ⟨U, hU, hn⟩ := n.mem_generic.2.1
    obtain ⟨U', hU', hJU'⟩ := hJ.2.1
    obtain ⟨J₁, hJ₁, h₁⟩ := exists_mem_genericPaths_inter hU hU'
    exact (step hJ₁ hd hW ⟨U, hU, hn, fun r hr => (h₁ r hr).1⟩).trans
      (step (n := { n with path := J₁, mem_generic := hJ₁ }) hJ hd hW
        ⟨U', hU', fun r hr => (h₁ r hr).2, hJU'⟩)
  obtain ⟨D', J', hw', hadm', hJ'⟩ := n'
  dsimp only at h
  subst h
  exact ⟨key hJ' hd hW, key (n := ⟨n.diagram, J', hw', hadm', hJ'⟩) n.mem_generic hd hW⟩

/-- **Vertices over one stage** are joined, for sets that absorb at all of them. -/
theorem joinsWindows_of_isOver {A : Stage X.toClosed} {W : κ → Set X.carrier}
    (hW : ∀ m : FloerVertex X Flavour.hat s, A.IsOver m.diagram → ∀ i, IsAbsorbing m.diagram
      (meeting m.diagram fun j : (OrderDual.ofDual (r i) : Set κ) => W j))
    (hn : A.IsOver n.diagram) (hn' : A.IsOver n'.diagram) :
    JoinsWindows (windows W n ∘ r) (windows W n' ∘ r) := by
  have hpath : ∀ {m m' : FloerVertex X Flavour.hat s}, A.IsOver m.diagram →
      m.diagram = m'.diagram → JoinsWindows (windows W m ∘ r) (windows W m' ∘ r) :=
    fun {m _} hm h => joinsWindows_of_diagram_eq
      (IsDiagramOverStage.genus_pos hm.isDiagramOverStage) h (hW m hm)
  refine rel_of_isOver (R := fun n n' => JoinsWindows (windows W n ∘ r) (windows W n' ∘ r))
    (fun h h' => h.trans h') (fun _ _ h => (joinsWindows_of_isImage
      (BasedDiffeomorphism.isIsotopicToId_id X) h fun _ _ _ _ _ => Iff.rfl).comp_monotone
        r.monotone) hpath hn hn'
    fun hd Z hs hZ => (eventually_areHatPerturbations hd n.isAdmissible hZ hs).mono ?_
  rintro t ⟨J, hJ, J', hJ', h, -⟩
  let a : FloerVertex X Flavour.hat s :=
    { recordVertex n hd (Z 0) (hs 0) with path := J, mem_generic := hJ }
  let b : FloerVertex X Flavour.hat s :=
    { recordVertex n hd (Z t) (hs t) with path := J', mem_generic := hJ' }
  have h1 : JoinsWindows (windows W (recordVertex n hd (Z 0) (hs 0)) ∘ r) (windows W a ∘ r) :=
    hpath (isOver_record hn hd (hs 0)) rfl
  have h2 : JoinsWindows (windows W a ∘ r) (windows W b ∘ r) :=
    (joinsWindows_of_isHatPerturbation W h).comp_monotone r.monotone
  have h3 : JoinsWindows (windows W b ∘ r) (windows W (recordVertex n hd (Z t) (hs t)) ∘ r) :=
    hpath (m := b) (isOver_record hn hd (hs t)) rfl
  have key := h1.trans (h2.trans h3)
  exact ⟨key, key.symm⟩

variable {A : Stage X.toClosed} {a b c c' : Fin A.diagram.d → Circle → A.diagram.Surface}

/-- **Vertices over one pair** are joined along windows that the lower system keeps off a set that
the upper one avoids. -/
theorem leadsTo_self (hside : IsSide A.side) {w : A.diagram.Surface} (hw : ∀ m, A.diagram.w m = w)
    {K C : Set A.diagram.Surface} {W : κ → Set A.diagram.Surface} (hW : KeepsWindows a w K C W r)
    (hb : Disjoint K (circleSet b)) : LeadsTo A (JoinsSets (s := s) W r) a b a b :=
  fun g _ _ _ hn hn' => joinsWindows_of_isOver
    (fun _ hm i => isAbsorbing_meeting hside hw (hW.keepsTuples i) hb g hm) hn hn'

/-- Vertices over one pair are joined along the squares of a frame that the upper system follows, if
the lower one avoids its tether. -/
theorem leadsTo_self_lower (hside : IsSide A.side) {Z : Set A.diagram.Surface}
    {Ψ : κ → OpenPartialHomeomorph A.diagram.Surface ℂ} (hΨ : IsFrame Z Ψ)
    (hwZ : range A.diagram.w ⊆ Z) (hb : Follows Z Ψ I (circleSet b))
    (ha : Disjoint (tether Z Ψ I) (circleSet a)) :
    LeadsTo A (JoinsSquares (s := s) Ψ) a b a b := fun _ _ _ _ hn hn' =>
  joinsWindows_of_isOver (r := .id)
    (fun _ hm J => isAbsorbing_meeting_upper hside hΨ hwZ hb ha hm (OrderDual.ofDual J)) hn hn'

/-- Diffeotopies that fix the basepoint lead from one pair to the other, if the points of the
crossings stay in the sets. -/
private theorem leadsTo_of_carries (hside : IsSide A.side)
    (hw : A.map '' range A.diagram.w = {X.basepoint}) {K : Set A.diagram.Surface}
    (hwK : range A.diagram.w ⊆ K) {W : κ → Set A.diagram.Surface}
    {a' b' : Fin A.diagram.d → Circle → A.diagram.Surface}
    (same : LeadsTo A (JoinsSets (s := s) W r) a' b' a' b') (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) K)
    (hΦ : ∀ p ∈ circleSet a ∩ circleSet b, ∀ j, Φ.map 1 p ∈ W j ↔ p ∈ W j)
    (ha : FloerTheory.Carries (Φ.map 1) a a') (hb : FloerTheory.Carries (Φ.map 1) b b') :
    LeadsTo A (JoinsSets (s := s) W r) a b a' b' := by
  refine leadsTo_of_isBasedDiffeotopy (R := JoinsSets W r) JoinsWindows.trans hside hw (Φ := Φ.map)
    ⟨Φ.contMDiff_map, Φ.contMDiff_symm, Φ.map_zero, fun t m => Φ.map_eq_self t _ (hwK ⟨m, rfl⟩)⟩
    ha hb same fun g n n' d hn hd hdΦ h => (joinsWindows_of_isImage hd h
      fun i k p hp j => ?_).comp_monotone r.monotone
  have hmem : ∀ {c : Fin (n.diagram.genus + 1 - 1) → Circle → n.diagram.Surface}
      {c' : Fin A.diagram.d → Circle → A.diagram.Surface} {i},
      (range fun i => range (n.diagram.inclusion ∘ c i)) = (range fun i => range (A.map ∘ c' i)) →
        p ∈ range (c i) → ∃ q ∈ circleSet c', A.map q = n.diagram.inclusion p := by
    rintro c c' i h ⟨u, rfl⟩
    obtain ⟨k, hk⟩ := h.le ⟨i, rfl⟩
    obtain ⟨v, hv⟩ := hk.ge ⟨u, rfl⟩
    exact ⟨_, mem_iUnion.2 ⟨k, v, rfl⟩, hv⟩
  obtain ⟨q, hq, hqp⟩ := hmem hn.lower_eq hp.1
  obtain ⟨q', hq', hqp'⟩ := hmem hn.upper_eq hp.2
  have hinj := A.placed.isEmbedding.injective
  obtain rfl := hinj (hqp.trans hqp'.symm)
  rw [← hqp, hdΦ, hinj.mem_set_image, hinj.mem_set_image]
  exact hΦ q ⟨hq, hq'⟩ j

/-- **Diffeotopies of the upper system** off a set beside which the lower system keeps the
windows. -/
theorem leadsTo_of_ambientIsotopy (hside : IsSide A.side)
    (hwX : A.map '' range A.diagram.w = {X.basepoint}) {w : A.diagram.Surface}
    (hw : ∀ m, A.diagram.w m = w) {K C : Set A.diagram.Surface} {W : κ → Set A.diagram.Surface}
    (hW : KeepsWindows a w K C W r) (hc' : Disjoint K (circleSet c')) (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) K)
    (hkeep : ∀ t i, Φ.map t '' range (a i) = range (a i))
    (h : range (fun i => Φ.map 1 '' range (c i)) = range (range ∘ c')) :
    LeadsTo A (JoinsSets (s := s) W r) a c a c' :=
  leadsTo_of_carries hside hwX (range_subset_iff.2 fun m => hw m ▸ hW.basepoint_mem)
    (leadsTo_self hside hw hW hc') Φ (fun p hp => hW.map_mem_iff Φ hkeep p hp.1)
    (congrArg range (funext (hkeep 1))) h

/-- **Diffeotopies of the lower system** off the tether of a frame that the upper one follows. -/
theorem leadsTo_lower_of_ambientIsotopy (hside : IsSide A.side)
    (hw : A.map '' range A.diagram.w = {X.basepoint}) {Z : Set A.diagram.Surface}
    {Ψ : κ → OpenPartialHomeomorph A.diagram.Surface ℂ} (hΨ : IsFrame Z Ψ)
    (hwZ : range A.diagram.w ⊆ Z) (hb : Follows Z Ψ I (circleSet b))
    (hc' : Disjoint (tether Z Ψ I) (circleSet c')) (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (tether Z Ψ I))
    (hkeep : ∀ t i, Φ.map t '' range (b i) = range (b i))
    (h : range (fun i => Φ.map 1 '' range (c i)) = range (range ∘ c')) :
    LeadsTo A (JoinsSquares (s := s) Ψ) c b c' b :=
  leadsTo_of_carries hside hw (hwZ.trans subset_union_left)
    (leadsTo_self_lower hside hΨ hwZ hb hc') Φ
    (fun p hp j => hb.map_mem_square_iff Complex.I_pow_four (hΨ.isWindow j).target_eq Φ
      (fun t => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hp.2
        exact mem_iUnion.2 ⟨i, hkeep t i ▸ mem_image_of_mem _ hi⟩) 1)
    h (congrArg range (funext (hkeep 1)))

end FurtherProofs.ContactClass
