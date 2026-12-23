import Canon.LanglandsStatement.DetRatio
import Canon.Lemmas.LanglandsStatement.HeckePointOrder

/-!
# The cuts of a chain on the curve under nodes on discs

The cut under a node on discs is monotone in the node and compatible with maps of chains on both
sides, and it determines which steps are made at the node.  Over the rational point, where several
colours act in their order, the cut before the step of one of them has the colours before it, and
that after the step this colour too; the same holds for the two steps of a convolution, and there
is one cut between them.

## Main results

* `LanglandsStatement.CrossChain.cut_mono`
* `LanglandsStatement.CrossChain.precomp_cut`, `LanglandsStatement.CrossChain.postcomp_cut`
* `LanglandsStatement.CrossChain.cut_eq_cut_iff`
* `LanglandsStatement.HeckePointCrossing.inputs_cut_before`,
  `LanglandsStatement.HeckePointCrossing.inputs_cut_after`
* `LanglandsStatement.HeckePointCrossing.cut_between`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands

namespace LanglandsStatement

/-- The node on the curve under a node without punctures determines the steps made at the node. -/
theorem CrossMap.lift_eq_lift_iff {ρ : ModuleOperation.{w}} {τ : ColourOperation.{w}}
    (f : CrossMap ρ τ) {m m' : ChainNode (ColourOperation.toFactorisation.obj τ)}
    (hm : m.punctured = ∅) (hm' : m'.punctured = ∅) :
    f.lift m = f.lift m' ↔ m.inputs = m'.inputs := by
  refine ⟨fun h => ?_, fun h => GlobalNode.ext ?_ ?_⟩
  · have key : ∀ {m m' : ChainNode (ColourOperation.toFactorisation.obj τ)},
        f.lift m = f.lift m' → m.inputs ⊆ m'.inputs := fun {m m'} h a' ha' => by
      obtain ⟨hk, hr⟩ := m.inputs_subset ha'
      obtain ⟨a, haa, -, hak, -⟩ := f.pre.points.exists_eq_label a' hk 0
      have ha : a ∈ (f.lift m).inputs := Or.inl ⟨hak, a', ha', haa, hr⟩
      rw [h] at ha
      rcases ha with ⟨-, b, hb, hab, -⟩ | ⟨hn, -⟩
      · exact Option.some_injective _ (haa.symm.trans hab) ▸ hb
      · exact absurd ⟨hak, a', haa, hr⟩ hn
    exact (key h).antisymm (key h.symm)
  · change f.inputsOver m.inputs ∪ _ = f.inputsOver m'.inputs ∪ _
    rw [h]
  · change f.labelMap '' m.punctured = f.labelMap '' m'.punctured
    rw [hm, hm']

namespace CrossChain

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A A' : GlobalChain.{u, w} X G}
  {B B' : ColourChain.{u, w} X G}

/-- **Restriction of nodes on discs restricts their cuts.** -/
theorem cut_mono (f : CrossChain A B) {n n' : ChainNode B.chain.operation} (h : n ≤ n')
    (hs : n'.support.Nonempty) (hn : n.punctured = ∅) (hn' : n'.punctured = ∅) :
    (f.cut n hn).1 ≤ (f.cut n' hn').1 :=
  f.operation.lift_mono (B.node_mono h) (B.node_support_nonempty hs)

/-- **A map of chains on the curve lifts the cuts.** -/
theorem precomp_cut (f : CrossChain A B) (g : A' ⟶ A) (n : ChainNode B.chain.operation)
    (hn : n.punctured = ∅) :
    (f.precomp g).cut n hn = (f.cut n hn).lift (GlobalChain.Hom.operation g) :=
  Subtype.ext (f.operation.lift_precomp (GlobalChain.Hom.operation g) (B.node n))

/-- **After a map of chains on discs** the cut is that of the lifted node. -/
theorem postcomp_cut (f : CrossChain A B) (h : B ⟶ B') (n : ChainNode B'.chain.operation)
    (hn : n.punctured = ∅)
    (hn' : (n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h))).punctured = ∅) :
    (f.postcomp h).cut n hn = f.cut (n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h)))
      hn' :=
  Subtype.ext ((f.operation.lift_postcomp (ColourChain.Hom.operation h) (B'.node n)).trans
    (congrArg f.operation.lift (ColourChain.node_lift h n).symm))

/-- **The cut determines the steps made at the node.** -/
theorem cut_eq_cut_iff (f : CrossChain A B) {n n' : ChainNode B.chain.operation}
    (hn : n.punctured = ∅) (hn' : n'.punctured = ∅) :
    f.cut n hn = f.cut n' hn' ↔ n.inputs = n'.inputs := by
  have key : ∀ (B : ColourChain.{u, w} X G) (n n' : ChainNode B.chain.operation),
      ((B.node n).inputs = (B.node n').inputs ↔ n.inputs = n'.inputs) ∧
        ((B.node n).punctured = ∅ ↔ n.punctured = ∅) := by
    rintro ⟨τ, ⟨op, R, x, hx, t, r, r₁, r₂⟩, e⟩ n n'
    dsimp only at e
    subst e
    exact ⟨Iff.rfl, Iff.rfl⟩
  rw [Subtype.ext_iff, ← (key B n n').1]
  exact f.operation.lift_eq_lift_iff ((key B n n').2.2 hn) ((key B n' n).2.2 hn')

/-- **The cuts before and after a run differ.** -/
theorem cut_before_ne_cut_after (f : CrossChain A B) (D : RootSet B.chain.operation) :
    f.cut D.before rfl ≠ f.cut D.after rfl := fun h => by
  obtain ⟨a, ha⟩ := D.nonempty
  exact (((f.cut_eq_cut_iff rfl rfl).1 h).ge (Or.inr ha)).1 ha

end CrossChain

namespace HeckePointCrossing

variable (G : Over (Spec (CommRingCat.of ℚ))) [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]

/-- **Before the step of a colour** the cut has the colours that act before it. -/
theorem inputs_cut_before {n : ℕ} (r : Fin n) :
    (((orderedCrossing.{w} r G).cut (runOf r).before rfl).1.inputs : Set (Fin n)) = Set.Iio r :=
  Set.ext fun _ => mem_lift_partOf.trans (or_iff_left fun h => h.2.1 ⟨rfl, rfl⟩)

/-- **After the step of a colour** the cut has this colour too. -/
theorem inputs_cut_after {n : ℕ} (r : Fin n) :
    (((orderedCrossing.{w} r G).cut (runOf r).after rfl).1.inputs : Set (Fin n)) = Set.Iic r :=
  Set.ext fun _ => mem_lift_partOf.trans
    ((or_congr_right (and_iff_left (Or.inr ⟨rfl, rfl⟩))).trans le_iff_lt_or_eq.symm)

/-- **Before one of the two steps of a convolution** the cut has the colours before it. -/
theorem inputs_cut_pair_before (i : Fin 2) :
    (((pairCrossing.{w} G).cut (RootedPointFixtures.pairRun {i} ⟨i, rfl⟩).before rfl).1.inputs :
      Set (Fin 2)) = Set.Iio i :=
  (inputs_lift_pairPart _).trans (inputs_pairRun_before i)

/-- **After one of the two steps of a convolution** the cut has this colour too. -/
theorem inputs_cut_pair_after (i : Fin 2) :
    (((pairCrossing.{w} G).cut (RootedPointFixtures.pairRun {i} ⟨i, rfl⟩).after rfl).1.inputs :
      Set (Fin 2)) = Set.Iic i :=
  (inputs_lift_pairPart _).trans (inputs_pairRun_after i)

/-- **Between the two steps of a convolution** there is one cut. -/
theorem cut_between : (pairCrossing.{w} G).cut firstRun.after rfl =
    (pairCrossing G).cut secondRun.before rfl :=
  Subtype.ext (GlobalNode.ext ((inputs_cut_pair_after G 0).trans
    ((Set.ext (by decide : ∀ a : Fin 2, a ≤ 0 ↔ a < 1)).trans
      (inputs_cut_pair_before G 1).symm)) rfl)

end HeckePointCrossing

end LanglandsStatement

end
