import Canon.CobordismSingularities.Structured.Datum
import Canon.Lemmas.FurtherNotions.LinkBundle.Defs

/-!
# The laws of a bundle of links, label by label

The laws of the links of the greatest codimension of a singularity datum are local over the labels:
they hold when they hold at every label.

## Main definitions

* `FurtherNotions.LinkBundle.IsBundleAt X x₀`: the laws at the label `x₀`.

## Main results

* `FurtherNotions.LinkBundle.forall_isBundleAt_iff`: at all labels they are the laws of the library.
-/

open Bundle CobordismSingularities Filter HigherBord

open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.LinkBundle

variable {n k : ℕ}

section Graph

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {S : Set (A × B)}

/-- Near the pair `z` the set `S` of pairs is the graph of a function, continuous at the first
component of `z`. -/
def IsGraphAt (S : Set (A × B)) (z : A × B) : Prop :=
  (∀ b, (z.1, b) ∈ S → b = z.2) ∧ ∀ N ∈ 𝓝 z.2, ∀ᶠ a in 𝓝 z.1, ∀ b, (a, b) ∈ S → b ∈ N

/-- The graph of a continuous function on a set is one near each of its pairs. -/
theorem isGraphAt_of_continuousOn {D : Set A} {F : A → B} (hF : ContinuousOn F D)
    (hS : ∀ z ∈ S, z.1 ∈ D ∧ z.2 = F z.1) {z : A × B} (hz : z ∈ S) : IsGraphAt S z := by
  refine ⟨fun b hb => (hS _ hb).2.trans (hS z hz).2.symm, fun N hN => ?_⟩
  rw [(hS z hz).2] at hN
  filter_upwards [eventually_nhdsWithin_iff.1 ((hF _ (hS z hz).1).eventually_mem hN)] with a ha b hb
  rw [show b = F a from (hS _ hb).2]
  exact ha (hS _ hb).1

/-- A set of pairs that is a graph near each of its pairs is the graph of a continuous function. -/
theorem exists_continuous_of_isGraphAt (h : ∀ z ∈ S, IsGraphAt S z) :
    ∃ F : ↥(Prod.fst '' S) → B, Continuous F ∧
      S = Set.range fun q : ↥(Prod.fst '' S) => ((q : A), F q) := by
  have hex : ∀ q : ↥(Prod.fst '' S), ∃ b, ((q : A), b) ∈ S := by
    rintro ⟨_, z, hz, rfl⟩
    exact ⟨z.2, hz⟩
  choose F hF using hex
  refine ⟨F, continuous_iff_continuousAt.2 fun q => tendsto_def.2 fun N hN => ?_, ?_⟩
  · have h1 : ∀ᶠ a in 𝓝 (q : A), ∀ b, (a, b) ∈ S → b ∈ N := (h _ (hF q)).2 N hN
    exact (continuous_subtype_val.continuousAt.eventually h1).mono fun q' hq' => hq' _ (hF q')
  · ext y
    constructor
    · exact fun hy => ⟨⟨y.1, y, hy, rfl⟩, Prod.ext rfl ((h y hy).1 _ (hF ⟨y.1, y, hy, rfl⟩))⟩
    · rintro ⟨q, rfl⟩
      exact hF q

/-- A set of pairs that is a graph near each of its pairs is the graph of a function continuous on
the first components. -/
theorem exists_continuousOn_of_isGraphAt [Nonempty B] (h : ∀ z ∈ S, IsGraphAt S z) :
    ∃ F : A → B, S = (fun q => (q, F q)) '' (Prod.fst '' S) ∧ ContinuousOn F (Prod.fst '' S) := by
  classical
  obtain ⟨F, hF, hS⟩ := exists_continuous_of_isGraphAt h
  let F' : A → B := fun q => if hq : q ∈ Prod.fst '' S then F ⟨q, hq⟩ else Classical.arbitrary B
  have hF' : ∀ q : ↥(Prod.fst '' S), F' q = F q := fun q => dif_pos q.2
  refine ⟨F', ?_, ?_⟩
  · ext y
    constructor
    · refine fun hy => ⟨y.1, ⟨y, hy, rfl⟩, Prod.ext rfl ?_⟩
      rw [hS] at hy
      obtain ⟨q, rfl⟩ := hy
      exact hF' q
    · rintro ⟨q, hq, rfl⟩
      rw [hS]
      exact ⟨⟨q, hq⟩, Prod.ext rfl (hF' ⟨q, hq⟩).symm⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (funext hF' : (Prod.fst '' S).domRestrict F' = F) ▸ hF

/-- The graph of a continuous function on a subspace is a graph near each of its pairs. -/
theorem isGraphAt_of_continuous {F : ↥(Prod.fst '' S) → B} (hF : Continuous F)
    (hS : S = Set.range fun q : ↥(Prod.fst '' S) => ((q : A), F q)) {z : A × B} (hz : z ∈ S) :
    IsGraphAt S z := by
  have hval : ∀ q : ↥(Prod.fst '' S), ∀ b, ((q : A), b) ∈ S → b = F q := fun q b hb => by
    obtain ⟨q', hq'⟩ := hS.subset hb
    obtain rfl : q' = q := Subtype.ext (congrArg Prod.fst hq')
    exact (congrArg Prod.snd hq').symm
  let q : ↥(Prod.fst '' S) := ⟨z.1, z, hz, rfl⟩
  have hzq : z.2 = F q := hval q z.2 hz
  refine ⟨fun b hb => (hval q b hb).trans hzq.symm, fun N hN => ?_⟩
  rw [hzq] at hN
  have h1 := hF.continuousAt.preimage_mem_nhds hN
  obtain ⟨M, hM, hMN⟩ := mem_nhds_subtype _ q _ |>.1 h1
  filter_upwards [hM] with a ha b hb
  rw [hval ⟨a, _, hb, rfl⟩ b hb]
  exact hMN (show (⟨a, _, hb, rfl⟩ : ↥(Prod.fst '' S)).1 ∈ M from ha)

end Graph

/-- Near the label and the point of `w₀` the identification `S` of a wall is along the links a
continuous family of smooth maps with derivative the map of vectors. -/
def IsSmoothWallAt {B : Type} [TopologicalSpace B]
    (S : Set (((B × PointVector) × PointVector) × PointVector))
    (w₀ : ((B × PointVector) × PointVector) × PointVector) : Prop :=
  ∃ U : Set (B × (ℕ → ℝ)), IsOpen U ∧ (w₀.1.1.1, w₀.1.1.2.1) ∈ U ∧
    ∃ (r r' : ℕ) (Ψ : B × (ℕ → ℝ) → (Fin r → ℝ) → (Fin r' → ℝ)),
      IsSmoothFamily U Ψ ∧ ∀ w ∈ S, (w.1.1.1, w.1.1.2.1) ∈ U → w.1.1.2.2 = 0 →
        ∃ e u : Fin r → ℝ, w.1.2 = (extendZero r e, extendZero r u) ∧
          w.2 = (extendZero r' (Ψ (w.1.1.1, w.1.1.2.1) e),
            extendZero r' (fderiv ℝ (Ψ (w.1.1.1, w.1.1.2.1)) e u))

/-- The laws at the label `x₀` of the links of the greatest codimension of a singularity datum:
the fibre is a closed manifold of the shorter shape through every frame, the structures and the
identifications of the walls are continuous at its vectors and the latter smooth along the links,
and near the label the strata are trivial families with product neighbourhoods of one width. -/
structure IsBundleAt (X : StructuredShape n (k + 1)) (x₀ : (topBundle X).Base) : Prop where
  /-- The fibre is a closed manifold of the shorter shape. -/
  isLinkFibre : ∀ α : OrthonormalFrameB (n - ((Fin.last k : ℕ) + 1)) (topBundle X).Fiber,
    α.proj = x₀ → X.IsLinkFibre (Fin.last k) α
  /-- The structures are continuous. -/
  link_graph : ∀ j, ∀ z ∈ X.link (Fin.last k) j, z.1.2.2.proj = x₀ →
    IsGraphAt (X.link (Fin.last k) j) z
  /-- The identifications of the walls are continuous. -/
  wall_graph : ∀ i j, ∀ w ∈ X.linkWall (Fin.last k) i j, w.1.1.1 = x₀ →
    IsGraphAt (X.linkWall (Fin.last k) i j) w
  /-- The identifications of the walls are smooth along the links. -/
  wall_smooth : ∀ i j, ∀ w ∈ X.linkWall (Fin.last k) i j, w.1.1.1 = x₀ →
    IsSmoothWallAt (X.linkWall (Fin.last k) i j) w
  /-- Near the label the strata are trivial families and the collars have a common width. -/
  trivial : ∃ (U : Set (topBundle X).Base) (r : ℕ) (ε : ℝ), IsOpen U ∧ x₀ ∈ U ∧ 0 < ε ∧
    (∀ j, X.IsTrivialOver (Fin.last k) j x₀ U r) ∧
    ∀ α : OrthonormalFrameB (n - ((Fin.last k : ℕ) + 1)) (topBundle X).Fiber, α.proj ∈ U →
      (∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)),
        (X.truncate k (Nat.le_succ k)).IsCollared i j (fun _ => ε)
          (X.frameCylinder (Fin.last k) α i.succ)
          (X.frameCylinder (Fin.last k) α (j.castLE (Nat.succ_le_succ i.isLt.le)))
          (X.frameWalls (Fin.last k) α i j)) ∧
      ∀ (i : Fin k) (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)),
        (X.truncate k (Nat.le_succ k)).IsNested i i' j (fun _ => ε)
          (X.frameCylinder (Fin.last k) α i.succ)
          (X.frameWalls (Fin.last k) α i (j.castLE (Nat.succ_le_succ i'.isLt.le)))
          (X.frameWalls (Fin.last k) α i i'.succ)
          (X.frameWalls (Fin.last k) α (i'.castLE i.isLt.le) j)

/-- **The laws are local over the labels.** -/
theorem forall_isBundleAt_iff {X : StructuredShape n (k + 1)} :
    (∀ x₀, IsBundleAt X x₀) ↔
      (∀ α, X.IsLinkFibre (Fin.last k) α) ∧ X.IsLinkBundle (Fin.last k) := by
  constructor
  · refine fun h => ⟨fun α => (h α.proj).isLinkFibre α rfl, fun j => ?_, fun i j => ?_,
      fun i j w hw => (h _).wall_smooth i j w hw rfl, fun x₀ => (h x₀).trivial⟩
    · exact exists_continuous_of_isGraphAt fun z hz => (h _).link_graph j z hz rfl
    · exact exists_continuousOn_of_isGraphAt fun w hw => (h _).wall_graph i j w hw rfl
  · rintro ⟨hf, hl, hw, hs, ht⟩ x₀
    refine ⟨fun α _ => hf α, fun j z hz _ => ?_, fun i j w hw' _ => ?_,
      fun i j w hw' _ => hs i j w hw', ht x₀⟩
    · obtain ⟨F, hF, hS⟩ := hl j
      exact isGraphAt_of_continuous hF hS hz
    · obtain ⟨F, hS, hF⟩ := hw i j
      refine isGraphAt_of_continuousOn hF (fun w hw' => ⟨⟨w, hw', rfl⟩, ?_⟩) hw'
      rw [hS] at hw'
      obtain ⟨q, -, rfl⟩ := hw'
      rfl

end FurtherNotions.LinkBundle
