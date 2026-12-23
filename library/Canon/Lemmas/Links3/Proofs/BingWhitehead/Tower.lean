import Canon.Lemmas.DecompositionSpace.BingWhitehead.Decomposition
import Canon.Lemmas.Links3.BingWhitehead.Sequence
import Canon.Lemmas.Links3.Proofs.BingWhitehead.Pattern
import Canon.Lemmas.Topology.SuperlevelComponent
import Canon.Published3.Topology.DefiningSequence

/-!
# Towers of solid tori and defining sequences

The proofs describe a Bing–Whitehead decomposition by a tower: a tree of embeddings of the solid
torus in itself, each of which has the shape of a component of a Bing double or of a Whitehead
double.  The unions of the stages of the tower are the official defining sequence, as soon as the
solid tori in each solid torus of the stage before form an official double.

## Main results

* `Published3.Links.BingWhiteheadTower.isDefiningSequence_iff`: the towers whose stages are a
  defining sequence.
* `Published3.Links.BingWhiteheadTower.isDefiningSequence_of_models`: the towers that are built from
  the ramified doubles of the proofs are of this kind.
* `Published3.Links.BingWhiteheadTower.bingWeight_eq`: the weights agree.
* `Published3.Links.BingWhiteheadTower.levelsSetoid_eq`: the decompositions agree.
-/

open BingWhitehead Function Metric Set Topology

noncomputable section

namespace Published3.Links.BingWhiteheadTower

attribute [local instance] Tower.finite

variable {X : Type*} [TopologicalSpace X]

section Stages

variable {E : Type*} [NormedAddCommGroup E] {T : Tower E}
  {e : T.Index 0 → C(_root_.BingWhitehead.SolidTorus E, X)}

/-- The kinds of the stages of a tower: `true` for Bing doubles, `false` for Whitehead doubles. -/
def kinds (T : Tower E) (n : ℕ) : Bool :=
  match T.kind n with
  | .bing => true
  | .whitehead => false

/-- The union of the solid tori of the stage `n`. -/
def stage (T : Tower E) (e : T.Index 0 → C(_root_.BingWhitehead.SolidTorus E, X)) (n : ℕ) : Set X :=
  ⋃ j, range (T.torus e n j)

/-- **The weights of the Bing stages agree.** -/
theorem bingWeight_eq (T : Tower E) (n : ℕ) :
    T.bingWeight n = BingWhitehead.bingWeight (kinds T) n := by
  have hw (n : ℕ) : T.whiteheadCount n = {j ∈ Finset.range n | kinds T j = false}.card := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [BingWhitehead.card_whitehead_succ, ← ih, Tower.whiteheadCount, kinds]
      cases T.kind n <;> rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [BingWhitehead.bingWeight_succ, ← hw, ← ih, Tower.bingWeight, kinds]
    cases T.kind n <;> simp

variable [T2Space X] [ProperSpace E]

theorem torus_injective : ∀ (n : ℕ) {T : Tower E}
    {e : T.Index 0 → C(_root_.BingWhitehead.SolidTorus E, X)},
    Tower.IsEmbeddedFamily e → ∀ j, Injective (T.torus e n j)
  | 0, _, _, he, j => he.injective j
  | n + 1, T, e, he, j => by
    rw [show T.torus e (n + 1) j = T.shift.torus (T.childTori e) n j from
      ContinuousMap.ext (T.torus_succ e n j)]
    exact torus_injective n he.childTori j

theorem isClosedEmbedding_torus (he : Tower.IsEmbeddedFamily e) (n : ℕ) (j : T.Index n) :
    IsClosedEmbedding (T.torus e n j) :=
  (T.torus e n j).continuous.isClosedEmbedding (torus_injective n he j)

/-- The part of a stage in a solid torus of the stage before. -/
theorem preimage_stage (he : Tower.IsEmbeddedFamily e) (n : ℕ) (i : T.Index n) :
    T.torus e n i ⁻¹' stage T e (n + 1) = ⋃ j : {j // T.parent n j = i}, range (T.map n j) := by
  ext p
  simp only [stage, mem_preimage, mem_iUnion, mem_range, Subtype.exists]
  constructor
  · rintro ⟨j, q, hq⟩
    obtain rfl : T.parent n j = i := by
      by_contra hne
      exact disjoint_left.1 (he.disjoint_torus n _ _ hne) ⟨T.map n j q, hq⟩ ⟨p, rfl⟩
    exact ⟨j, rfl, q, torus_injective n he _ hq⟩
  · rintro ⟨j, rfl, q, rfl⟩
    exact ⟨j, q, rfl⟩

variable [NormedSpace ℝ E]

/-- The solid tori of a stage are its components. -/
theorem connectedComponentIn_stage (he : Tower.IsEmbeddedFamily e) (n : ℕ) {i : T.Index n} {x : X}
    (hx : x ∈ range (T.torus e n i)) :
    connectedComponentIn (stage T e n) x = range (T.torus e n i) := by
  have : PreconnectedSpace (closedBall (0 : E) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  obtain ⟨p, rfl⟩ := hx
  have h := BingWhitehead.connectedComponentIn_iUnion_image (isClosedEmbedding_torus he n)
    (fun i j h => he.disjoint_torus n i j h) univ i (mem_univ p)
  simpa only [image_univ, connectedComponentIn_univ,
    PreconnectedSpace.connectedComponent_eq_univ] using! h

/-- The components of the intersection of the stages are the intersections of nested solid tori. -/
theorem mem_connectedComponentIn_iff (he : Tower.IsEmbeddedFamily e) {x y : X} :
    y ∈ connectedComponentIn (⋂ n, stage T e n) x ↔
      ∀ n, ∃ j, x ∈ range (T.torus e n j) ∧ y ∈ range (T.torus e n j) := by
  constructor
  · intro hy n
    have hx : x ∈ ⋂ n, stage T e n := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (mem_iInter.1 hx n)
    refine ⟨j, hj, ?_⟩
    rw [← connectedComponentIn_stage he n hj]
    exact connectedComponentIn_mono x (iInter_subset _ n) hy
  · intro h
    choose j hx hy using h
    have hj (n : ℕ) : T.parent n (j (n + 1)) = j n := by
      by_contra hne
      obtain ⟨p, hp⟩ := hx (n + 1)
      exact disjoint_left.1 (he.disjoint_torus n _ _ hne) ⟨T.map n _ p, hp⟩ (hx n)
    have hK : Antitone fun n => range (T.torus e n (j n)) := antitone_nat_of_succ_le fun n => by
      rw [← hj n]
      rintro _ ⟨p, rfl⟩
      exact ⟨T.map n _ p, rfl⟩
    have : PreconnectedSpace (closedBall (0 : E) 1) :=
      Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
    have h0 := isClosedEmbedding_torus he 0 (j 0)
    have hL (n : ℕ) : T.torus e 0 (j 0) '' (T.torus e 0 (j 0) ⁻¹' range (T.torus e n (j n))) =
        range (T.torus e n (j n)) := image_preimage_eq_of_subset (hK n.zero_le)
    have hpre := isPreconnected_iInter_of_directed
      (K := fun n => T.torus e 0 (j 0) ⁻¹' range (T.torus e n (j n)))
      (Antitone.directed_ge fun _ _ hmn => preimage_mono (hK hmn))
      (fun n => (isClosedEmbedding_torus he n (j n)).isClosed_range.preimage h0.continuous)
      (fun n => by
        rw [← h0.isInducing.isPreconnected_image, hL]
        exact isPreconnected_range (T.torus e n (j n)).continuous)
    have hmem {z : X} (hz : ∀ n, z ∈ range (T.torus e n (j n))) :
        z ∈ T.torus e 0 (j 0) '' ⋂ n, T.torus e 0 (j 0) ⁻¹' range (T.torus e n (j n)) := by
      obtain ⟨p, rfl⟩ := hz 0
      exact ⟨p, mem_iInter.2 hz, rfl⟩
    refine (hpre.image _ h0.continuous.continuousOn).subset_connectedComponentIn (hmem hx) ?_
      (hmem hy)
    rintro _ ⟨p, hp, rfl⟩
    exact mem_iInter.2 fun n => mem_iUnion.2 ⟨j n, mem_iInter.1 hp n⟩

/-- **The decompositions agree.**  The decomposition of `X × L` that the proofs form from a tower
is the official decomposition with the stages of the tower as defining sequence, repeated at the
levels in `C`. -/
theorem levelsSetoid_eq (he : Tower.IsEmbeddedFamily e) {L : Type*} (C : Set L) :
    levelsSetoid he C = levelDecomposition (sequenceDecomposition (stage T e)) C := by
  ext ⟨x, s⟩ ⟨y, t⟩
  change (x, s) = (y, t) ∨ s = t ∧ s ∈ C ∧ _ ↔
    s = t ∧ (x = y ∨ s ∈ C ∧ (x = y ∨ y ∈ connectedComponentIn (⋂ n, stage T e n) x))
  rw [mem_connectedComponentIn_iff he, Prod.mk.injEq]
  tauto

end Stages

variable [T2Space X] {T : Tower ℂ} {e : T.Index 0 → C(_root_.BingWhitehead.SolidTorus ℂ, X)}

/-- **Towers and defining sequences.**  The stages of a tower are an official defining sequence if
and only if the solid tori in each solid torus of the stage before are, in suitable coordinates, an
official double of the kind of the stage.  The shapes that a tower allows are wider: they leave open
how the solid tori are clasped. -/
theorem isDefiningSequence_iff (he : Tower.IsEmbeddedFamily e) :
    BingWhitehead.IsDefiningSequence (kinds T) (stage T e) ↔
      ∀ (n : ℕ) (i : T.Index n),
        ∃ h : Circle × closedBall (0 : ℂ) 1 ≃ₜ _root_.BingWhitehead.SolidTorus ℂ,
          BingWhitehead.IsStandardDouble (kinds T n)
            (h ⁻¹' ⋃ j : {j // T.parent n j = i}, range (T.map n j)) := by
  constructor
  · intro hM n i
    obtain ⟨f, hf, hr, hd⟩ := hM.exists_isStandardDouble n (T.torus e n i 0)
      (mem_iUnion.2 ⟨i, 0, rfl⟩)
    rw [connectedComponentIn_stage he n ⟨0, rfl⟩] at hr
    have ht := (isClosedEmbedding_torus he n i).isEmbedding
    let h := hf.isEmbedding.toHomeomorph.trans
      ((Homeomorph.setCongr hr).trans ht.toHomeomorph.symm)
    have hh (p) : T.torus e n i (h p) = f p :=
      congrArg Subtype.val (ht.toHomeomorph.apply_symm_apply _)
    refine ⟨h, ?_⟩
    rwa [← preimage_stage he, ← preimage_comp, show T.torus e n i ∘ h = f from funext hh]
  · intro hT
    have := BingWhitehead.preconnectedSpace_solidTorus
    refine ⟨BingWhitehead.finite_components_iUnion fun i => ?_,
      antitone_nat_of_succ_le fun n => ?_, fun n x hx => ?_⟩
    · obtain ⟨h, -⟩ := hT 0 i
      rw [← h.surjective.range_comp]
      exact isPreconnected_range ((T.torus e 0 i).continuous.comp h.continuous)
    · refine iUnion_subset fun j => ?_
      rintro _ ⟨p, rfl⟩
      exact mem_iUnion.2 ⟨T.parent n j, T.map n j p, rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨h, hh⟩ := hT n i
      refine ⟨T.torus e n i ∘ h, (isClosedEmbedding_torus he n i).comp h.isClosedEmbedding, ?_, ?_⟩
      · rw [h.surjective.range_comp, connectedComponentIn_stage he n hi]
      · rwa [preimage_comp, preimage_stage he]

/-- The stages of a tower are an official defining sequence when the solid tori in each solid torus
of the stage before are one of the ramified doubles that the proofs use as models. -/
theorem isDefiningSequence_of_models (he : Tower.IsEmbeddedFamily e)
    (hT : ∀ (n : ℕ) (i : T.Index n), ∃ m ≠ 0,
      (T.kind n = .bing ∧ (⋃ j : {j // T.parent n j = i}, range (T.map n j)) =
          ⋃ p, range (_root_.BingWhitehead.ramifiedBing m p)) ∨
        (T.kind n = .whitehead ∧ ∃ σ : Fin m → Bool,
          (⋃ j : {j // T.parent n j = i}, range (T.map n j)) =
            ⋃ p, range (_root_.BingWhitehead.ramifiedWhitehead σ p))) :
    BingWhitehead.IsDefiningSequence (kinds T) (stage T e) := by
  refine (isDefiningSequence_iff he).2 fun n i => ⟨BingWhiteheadPattern.torusHomeomorph.symm, ?_⟩
  rw [← Homeomorph.image_eq_preimage_symm]
  obtain ⟨m, hm, ⟨hk, h⟩ | ⟨hk, σ, h⟩⟩ := hT n i
  · have hb : kinds T n = true := by rw [kinds, hk]
    rw [hb, h, image_iUnion, ← ((Equiv.refl _).prodCongr finTwoEquiv).surjective.iUnion_comp]
    exact ⟨m, hm, iUnion_congr fun p => BingWhiteheadPattern.image_range_ramifiedBing m p⟩
  · have hb : kinds T n = false := by rw [kinds, hk]
    rw [hb, h, image_iUnion]
    exact ⟨m, _, hm, iUnion_congr fun p => BingWhiteheadPattern.image_range_ramifiedWhitehead σ p⟩

end Published3.Links.BingWhiteheadTower
