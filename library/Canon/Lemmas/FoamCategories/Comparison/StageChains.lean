/-
The chains of straight strands of a stage, and the normal form of its factors.
-/
import Canon.Lemmas.FoamCategories.Comparison.ArcClasses
import Canon.Lemmas.FoamCategories.Comparison.CoordinateExclusion
import Canon.Lemmas.FoamCategories.Comparison.StageTips

/-!
# The chains of a stage

Straight strands cut the marks with strands of a stage into chains, each with one lowest mark.
A backward chain leads from one birth to one death, so it pairs births with deaths: with it left
out, a stage becomes arcs between forward chains, one for each pair, and its crossings.

* `FoamCat.StageChains`: the chains, with the births and deaths paired.
* `FoamCat.exists_stageChains`: **they exist**.
* `FoamCat.StageChains.normalFactors`: the normal form.
-/

noncomputable section

namespace FoamCat

open MvPolynomial ColouredKR Diagram.Layered

variable {n : ℕ} {u v : List (Option (Strand n))} {ls : List (TokenLayer n)}
  (h : IsTokenPath u ls v)

/-- The lowest marks of the chains of straight strands. -/
abbrev ChainRoot : Type :=
  {x : SomeMark u ls // x ∉ (stageMarkPairs h TokenLayer.straightEnds).map Prod.fst}

/-- The lowest marks of the forward chains. -/
abbrev ForwardRoot : Type :=
  {r : ChainRoot h // (markStrand r.1).forward = true}

/-- The colour of a forward chain. -/
def forwardColour (r : ForwardRoot h) : ℕ :=
  (markStrand r.1.1).colour

/-- The chains of straight strands, and the births and deaths paired along backward chains. -/
structure StageChains where
  /-- The number of pairs. -/
  m : ℕ
  /-- The forward and the backward mark of the `i`-th birth. -/
  split : Fin m → SomeMark u ls × SomeMark u ls
  /-- The forward and the backward mark of the death of the backward strand of the `i`-th
  birth. -/
  merge : Fin m → SomeMark u ls × SomeMark u ls
  /-- The lowest mark of the chain of a mark. -/
  root : SomeMark u ls → ChainRoot h
  /-- A lowest mark is its own. -/
  root_val : ∀ r, root r.1 = r
  /-- A straight strand stays in its chain. -/
  root_straight : ∀ p ∈ stageMarkPairs h TokenLayer.straightEnds, root p.1 = root p.2
  /-- A chain has one strand. -/
  strand_root : ∀ x, markStrand (root x).1 = markStrand x
  /-- The births are all of them. -/
  split_perm : (List.ofFn split).Perm (stageMarkPairs h TokenLayer.splitEnds)
  /-- The deaths are all of them. -/
  merge_perm : (List.ofFn merge).Perm (stageMarkPairs h TokenLayer.mergeEnds)
  /-- The backward strand born in the `i`-th birth dies in the `i`-th death. -/
  root_merge : ∀ i, root (merge i).2 = root (split i).2
  /-- Births are of opposite strands. -/
  strand_split : ∀ i, (markStrand (split i).1).forward = true ∧
    markStrand (split i).2 = (markStrand (split i).1).reverse
  /-- A death is of the strands of its birth. -/
  strand_merge : ∀ i, markStrand (merge i).1 = markStrand (split i).1 ∧
    markStrand (merge i).2 = (markStrand (split i).1).reverse
  /-- The backward chains are those of the births. -/
  back_unique : ∀ r : ChainRoot h, (markStrand r.1).forward = false →
    ∃! i, root (split i).2 = r

variable {h}

/-- The strands of a pair of marks from the layers. -/
theorem exists_mem_of_stageMarkPairs
    {f : ∀ l : TokenLayer n, List (TokenLayer.End l × TokenLayer.End l)}
    {p : SomeMark u ls × SomeMark u ls} (hp : p ∈ stageMarkPairs h f) :
    ∃ (i : Fin ls.length) (a : TokenLayer.End ls[(i : ℕ)] × TokenLayer.End ls[(i : ℕ)]),
      a ∈ f ls[(i : ℕ)] ∧ p.1.1 = layerMark h i a.1 ∧ p.2.1 = layerMark h i a.2 ∧
      TokenLayer.endToken _ a.1 = some (markStrand p.1) ∧
      TokenLayer.endToken _ a.2 = some (markStrand p.2) := by
  obtain ⟨q, hq, hqp⟩ := List.mem_filterMap.1 hp
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
  split_ifs at hqp with hs
  obtain rfl := Option.some.inj hqp
  exact ⟨i, a, ha, rfl, rfl, (markToken_layerMark h i a.1).symm.trans (markToken_eq ⟨_, hs.1⟩),
    (markToken_layerMark h i a.2).symm.trans (markToken_eq ⟨_, hs.2⟩)⟩

/-- A straight strand has one strand and rises by a level. -/
theorem straight_marks {p : SomeMark u ls × SomeMark u ls}
    (hp : p ∈ stageMarkPairs h TokenLayer.straightEnds) :
    markStrand p.1 = markStrand p.2 ∧ (p.2.1.1 : ℕ) < p.1.1.1 := by
  obtain ⟨i, a, ha, e₁, e₂, h₁, h₂⟩ := exists_mem_of_stageMarkPairs hp
  obtain ⟨z, z₁, z₂⟩ := TokenLayer.endToken_straightEnds ha
  refine ⟨(Option.some.inj (h₁.symm.trans z₁)).trans (Option.some.inj (h₂.symm.trans z₂)).symm,
    ?_⟩
  have hr : a.1.isRight :=
    (TokenLayer.nodup_rightEnds _).2 _ (List.mem_append_left _ (List.mem_map_of_mem ha))
  have hl : a.2.isLeft :=
    (TokenLayer.nodup_leftEnds _).2 _ (List.mem_append_left _ (List.mem_map_of_mem ha))
  rw [e₁, e₂]
  obtain ⟨a | a, b | b⟩ := a <;> simp at hr hl
  simp [layerMark]

/-- A birth and a death are of two opposite strands, the first forwards. -/
theorem turn_marks {p : SomeMark u ls × SomeMark u ls}
    (hp : p ∈ stageMarkPairs h TokenLayer.splitEnds ∨ p ∈ stageMarkPairs h TokenLayer.mergeEnds) :
    (markStrand p.1).forward = true ∧ markStrand p.2 = (markStrand p.1).reverse := by
  rcases hp with hp | hp <;> obtain ⟨i, a, ha, -, -, h₁, h₂⟩ := exists_mem_of_stageMarkPairs hp
  · obtain ⟨z, hz, z₁, z₂⟩ := TokenLayer.endToken_splitEnds ha
    rw [Option.some.inj (h₁.symm.trans z₁), Option.some.inj (h₂.symm.trans z₂)]
    exact ⟨hz, rfl⟩
  · obtain ⟨z, hz, z₁, z₂⟩ := TokenLayer.endToken_mergeEnds ha
    rw [Option.some.inj (h₁.symm.trans z₁), Option.some.inj (h₂.symm.trans z₂)]
    exact ⟨hz, rfl⟩

variable (h) in
/-- **The chains exist**, if crossings are of forward strands and the two ends have no
strands. -/
theorem exists_stageChains (hfwd : ∀ p x y o q, ((p, Piece.cross x y o, q) : TokenLayer n) ∈ ls →
      x.forward = true ∧ y.forward = true)
    (hu : ∀ t ∈ u, t = none) (hv : ∀ t ∈ v, t = none) : Nonempty (StageChains h) := by
  classical
  set A := stageMarkPairs h TokenLayer.straightEnds
  set S := stageMarkPairs h TokenLayer.splitEnds
  set M := stageMarkPairs h TokenLayer.mergeEnds
  obtain ⟨hA₁, hS₂, hAS⟩ := List.nodup_append.1 (nodup_tops h)
  obtain ⟨hA₂, hM₂, hAM⟩ := List.nodup_append.1 (nodup_bottoms h)
  obtain ⟨π, hπ, hπA, hπf, hπb⟩ := exists_arcClasses A (fun x => (x.1.1 : ℕ))
    (fun p hp => (straight_marks hp).2) hA₁ hA₂
  have hstrand : ∀ x, markStrand (π x).1 = markStrand x :=
    hπf markStrand fun p hp => (straight_marks hp).1
  have hback : ∀ {p}, p ∈ S ∨ p ∈ M → (markStrand p.2).forward = false := fun {p} hp => by
    obtain ⟨h₁, h₂⟩ := turn_marks hp
    simp [h₂, h₁]
  have hinjS : ∀ p ∈ S, ∀ q ∈ S, π p.2 = π q.2 → p = q := fun p hp q hq e => by
    have hnot : ∀ r ∈ S, r.2 ∉ A.map Prod.fst := fun r hr hr' =>
      hAS _ hr' _ (List.mem_map_of_mem hr) rfl
    rw [hπ ⟨p.2, hnot p hp⟩, hπ ⟨q.2, hnot q hq⟩] at e
    exact List.inj_on_of_nodup_map hS₂ hp hq (congrArg Subtype.val e)
  have hcoverS : ∀ r : ChainRoot h, (markStrand r.1).forward = false → ∃ p ∈ S, π p.2 = r := by
    intro r hr
    rcases List.mem_append.1 (mem_tops h hfwd hu hr) with hm | hm
    · exact (r.2 hm).elim
    · obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
      exact ⟨p, hp, by rw [e]; exact hπ r⟩
  have hnotM : ∀ p ∈ M, p.2 ∉ A.map Prod.snd := fun p hp hp' =>
    hAM _ hp' _ (List.mem_map_of_mem hp) rfl
  have hperm : (M.map fun p => π p.2).Perm (S.map fun p => π p.2) := by
    refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun r => ?_
    · exact List.Nodup.map_on (fun p hp q hq e => List.inj_on_of_nodup_map hM₂ hp hq
        (congrArg Subtype.val (hπb.1 (a₁ := ⟨p.2, hnotM p hp⟩) (a₂ := ⟨q.2, hnotM q hq⟩) e)))
        hM₂.of_map
    · exact List.Nodup.map_on hinjS hS₂.of_map
    · constructor <;> intro hr <;> obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      · obtain ⟨q, hq, e⟩ := hcoverS (π p.2) (by rw [hstrand]; exact hback (Or.inr hp))
        exact List.mem_map.2 ⟨q, hq, e⟩
      · obtain ⟨⟨x, hx⟩, e⟩ := hπb.2 (π p.2)
        have hxb : (markStrand x).forward = false := by
          rw [← hstrand x, show π x = π p.2 from e, hstrand]
          exact hback (Or.inl hp)
        rcases List.mem_append.1 (mem_bottoms h hfwd hv hxb) with hm | hm
        · exact (hx hm).elim
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
          exact List.mem_map.2 ⟨q, hq, e⟩
  obtain ⟨M', hM', hM'S⟩ := exists_perm_map
    (fun p : SomeMark u ls × SomeMark u ls => π p.2) hperm
  have hlen : M'.length = S.length := by simpa using congrArg List.length hM'S
  have hmergeS : ∀ i : Fin S.length,
      π (M'[(i : ℕ)]'(lt_of_lt_of_eq i.isLt hlen.symm)).2 = π S[(i : ℕ)].2 :=
    fun i => by
      have e := List.getElem_of_eq hM'S (i := (i : ℕ)) (by simp [hlen])
      simpa using e
  refine ⟨{
    m := S.length
    split := fun i => S[(i : ℕ)]
    merge := fun i => M'[(i : ℕ)]'(lt_of_lt_of_eq i.isLt hlen.symm)
    root := π
    root_val := hπ
    root_straight := hπA
    strand_root := hstrand
    split_perm := List.Perm.of_eq (List.ofFn_getElem (xs := S))
    merge_perm := ?_
    root_merge := hmergeS
    strand_split := fun i => turn_marks (Or.inl (List.getElem_mem _))
    strand_merge := fun i => ?_
    back_unique := fun r hr => ?_ }⟩
  · refine List.Perm.trans (List.Perm.of_eq ?_) hM'.symm
    exact (List.ext_getElem (by simp [hlen]) fun i _ _ => by simp)
  · obtain ⟨h₁, h₂⟩ := turn_marks (p := M'[(i : ℕ)]'(lt_of_lt_of_eq i.isLt hlen.symm))
      (Or.inr (hM'.symm.mem_iff.1 (List.getElem_mem _)))
    have e : markStrand (M'[(i : ℕ)]'(lt_of_lt_of_eq i.isLt hlen.symm)).2 =
        markStrand S[(i : ℕ)].2 := by
      rw [← hstrand, hmergeS, hstrand]
    have e' := (turn_marks (Or.inl (List.getElem_mem i.isLt))).2
    refine ⟨?_, e.trans e'⟩
    have := congrArg Strand.reverse (h₂.symm.trans (e.trans e'))
    simpa using this
  · obtain ⟨p, hp, e⟩ := hcoverS r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    refine ⟨⟨i, hi⟩, e, fun j hj => Fin.ext ?_⟩
    exact (hS₂.of_map.getElem_inj_iff).1
      (hinjS _ (List.getElem_mem j.isLt) _ (List.getElem_mem hi) (hj.trans e.symm))

namespace StageChains

variable (C : StageChains h)

/-- The chain of a forward mark. -/
def forwardRoot (x : SomeMark u ls) (hx : (markStrand x).forward = true) : ForwardRoot h :=
  ⟨C.root x, by rw [C.strand_root, hx]⟩

/-- The forward chain born in the `i`-th birth. -/
def start (i : Fin C.m) : ForwardRoot h :=
  C.forwardRoot (C.split i).1 (C.strand_split i).1

/-- The forward chain that dies in the `i`-th death. -/
def stop (i : Fin C.m) : ForwardRoot h :=
  C.forwardRoot (C.merge i).1 (by rw [(C.strand_merge i).1]; exact (C.strand_split i).1)

/-- The two forward chains of a pair of turns have one colour. -/
theorem forwardColour_stop (i : Fin C.m) :
    forwardColour h (C.start i) = forwardColour h (C.stop i) := by
  simp [forwardColour, start, stop, forwardRoot, C.strand_root, (C.strand_merge i).1]

/-- The arc of a pair of turns. -/
def turnArc (i : Fin C.m) : Arc (forwardColour h) :=
  ⟨(C.start i, C.stop i), C.forwardColour_stop i⟩

/-- The crossings between forward chains. -/
def forwardCorners : List (Corners (forwardColour h)) :=
  (stageCorners h fun x => (markStrand x).colour).filterMap fun X =>
    if hX : ∀ j, (markStrand (X.2.2.2.1 j)).forward = true then
      some ⟨X.1, X.2.1, X.2.2.1, fun j => C.forwardRoot (X.2.2.2.1 j) (hX j), fun j => by
        simp only [forwardColour, forwardRoot, C.strand_root]
        exact X.2.2.2.2 j⟩
    else none

variable (k : Type) [CommRing k]
  (χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
    (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k)

/-- **The normal form**: an arc for each pair of turns, and the crossings. -/
def normalFactors : List (Factor k (Σ r, Fin (forwardColour h r))) :=
  (List.ofFn C.turnArc).map (Arc.factor k n) ++ C.forwardCorners.map fun X =>
    Factor.ofCrossing n X.1 X.2.1 X.2.2.1 (χ X.1 X.2.1 X.2.2.1) X.2.2.2.1 X.2.2.2.2

end StageChains

end FoamCat

end
