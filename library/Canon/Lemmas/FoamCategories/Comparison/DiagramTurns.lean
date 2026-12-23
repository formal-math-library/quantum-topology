/-
The factors of a diagram in the normal form of its stage.
-/
import Canon.Lemmas.FoamCategories.Comparison.StageChains
import Canon.Lemmas.FoamCategories.Comparison.StagePoints

/-!
# A diagram in the normal form of its stage

Along the straight strands and the births of a stage every mark can be identified with the lowest
mark of a forward chain, the higher or backward mark going.  Then the deaths become arcs from
where forward chains start to where they stop, and the crossings join forward chains.

* `FoamCat.StageChains.rootTarget`: the forward chain of a chain.
* `FoamCat.sameTotal_diagramNormal`: **a diagram and the normal form of its stage**.
-/

noncomputable section

namespace FoamCat

open MvPolynomial ColouredKR Diagram.Layered

variable {n : ℕ} {u v : List (Option (Strand n))} {ls : List (TokenLayer n)}
  {h : IsTokenPath u ls v}

/-- The strands at the corners of a crossing of forward strands run forwards. -/
theorem TokenLayer.forward_crossEnds : ∀ (l : TokenLayer n),
    (∀ p x y o q, l = (p, Piece.cross x y o, q) → x.forward = true ∧ y.forward = true) →
    ∀ X ∈ TokenLayer.crossEnds l, ∀ j z, TokenLayer.endToken l (X.2.2.2 j) = some z →
      z.forward = true
  | (_, .inl f, _), _, _, _, _, _, _ => f.elim
  | (_, .inr (.inl _), _), _, X, hX, _, _, _ => by simp [crossEnds] at hX
  | (_, .inr (.inr (.inl _)), _), _, X, hX, _, _, _ => by simp [crossEnds] at hX
  | (p, .inr (.inr (.inr (x, y, o))), q), hl, X, hX, j, z, hz => by
    obtain ⟨hx, hy⟩ := hl p x y o q rfl
    simp only [crossEnds, List.mem_singleton] at hX
    subst hX
    fin_cases j <;> simp [coreEnd, endToken, dom, cod, tokensIn, tokensOut] at hz <;> subst hz <;>
      assumption

/-- The strands at the corners of the crossings of a stage run forwards, if those in its layers
do. -/
theorem forward_stageCorners {g : SomeMark u ls → ℕ}
    (hfwd : ∀ p x y o q, ((p, Piece.cross x y o, q) : TokenLayer n) ∈ ls →
      x.forward = true ∧ y.forward = true)
    {X : Corners g} (hX : X ∈ stageCorners h g) (j : Fin 4) :
    (markStrand (X.2.2.2.1 j)).forward = true := by
  obtain ⟨Y, hY, hYX⟩ := List.mem_filterMap.1 hX
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hY
  obtain ⟨Z, hZ, rfl⟩ := List.mem_map.1 hi
  split_ifs at hYX with h₁ h₂
  obtain rfl := Option.some.inj hYX
  refine TokenLayer.forward_crossEnds _
    (fun p x y o q e => hfwd p x y o q (e ▸ List.getElem_mem i.isLt)) Z hZ j _ ?_
  exact (markToken_layerMark h i _).symm.trans (markToken_eq ⟨_, h₁ j⟩)

/-- A backward strand is born no lower than the forward one born with it. -/
theorem level_splitEnds {p : SomeMark u ls × SomeMark u ls}
    (hp : p ∈ stageMarkPairs h TokenLayer.splitEnds) : (p.1.1.1 : ℕ) ≤ p.2.1.1 := by
  obtain ⟨i, a, ha, e₁, e₂, -, -⟩ := exists_mem_of_stageMarkPairs hp
  have hr : a.2.isRight :=
    (TokenLayer.nodup_rightEnds _).2 _ (List.mem_append_right _ (List.mem_map_of_mem ha))
  rw [e₁, e₂]
  obtain ⟨a, b | b⟩ := a
  · simp at hr
  · rcases a with a | a <;> simp [layerMark]

namespace StageChains

variable (C : StageChains h)

/-- The forward chain of a chain: itself, or the one born with it. -/
def rootTarget (r : ChainRoot h) : ForwardRoot h :=
  if hr : (markStrand r.1).forward = true then ⟨r, hr⟩
  else C.start (C.back_unique r (by simpa using hr)).choose

/-- A forward chain is its own. -/
theorem rootTarget_root {x : SomeMark u ls} (hx : (markStrand x).forward = true) :
    C.rootTarget (C.root x) = C.forwardRoot x hx := by
  rw [rootTarget, dif_pos (by rw [C.strand_root, hx])]
  rfl

/-- The backward chain born in a birth goes to the forward one born there. -/
theorem rootTarget_split (i : Fin C.m) : C.rootTarget (C.root (C.split i).2) = C.start i := by
  have hr : (markStrand (C.root (C.split i).2).1).forward = false := by
    simp [C.strand_root, (C.strand_split i).2, (C.strand_split i).1]
  rw [rootTarget, dif_neg (by simp [hr])]
  exact congrArg C.start (((C.back_unique _ hr).choose_spec.2 i rfl).symm)

/-- The forward chain of a mark has the colour of the mark. -/
theorem forwardColour_rootTarget (x : SomeMark u ls) :
    forwardColour h (C.rootTarget (C.root x)) = (markStrand x).colour := by
  by_cases hx : (markStrand x).forward = true
  · simp [C.rootTarget_root hx, forwardColour, forwardRoot, C.strand_root]
  · obtain ⟨i, hi, -⟩ := C.back_unique (C.root x) (by simpa [C.strand_root] using hx)
    rw [← C.strand_root x, ← hi, C.rootTarget_split, C.strand_root, (C.strand_split i).2]
    simp [forwardColour, start, forwardRoot, C.strand_root]

end StageChains

open StageChains in
/-- **A diagram and the normal form of its stage have the same total homology.** -/
theorem sameTotal_diagramNormal {k : Type} [Field k] [CharZero k] (C : StageChains h)
    (hu : ∀ t ∈ u, t = none)
    (hfwd : ∀ p x y o q, ((p, Piece.cross x y o, q) : TokenLayer n) ∈ ls →
      x.forward = true ∧ y.forward = true)
    (D : LinkDiagram n) (hD : D.1 = ls.map TokenLayer.forget)
    (χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k)
    (hχ : ∀ a b positive t t', CrossingStep positive t t' →
      MarkedWeb.IsMorphism n (χ a b positive t t') 1) :
    SameTotal MarkedWeb.varDegree MarkedWeb.varDegree ((n : ℤ) + 1)
      (listFamily (factors k D χ)) (listFamily (C.normalFactors k χ)) := by
  classical
  obtain ⟨e, he, harcs, hcorners⟩ := exists_stagePoints h
    (by simpa [List.reduceOption_eq_nil_iff, List.eq_replicate_iff] using hu) hfwd D hD
  let col : SomeMark u ls → ℕ := fun x => (markStrand x).colour
  have hπ₀ : ∀ p, col (e.symm p) = pointColour D p := fun p =>
    (he (e.symm p)).symm.trans (congrArg _ (e.apply_symm_apply p))
  let π : SomeMark u ls → ForwardRoot h := fun x => C.rootTarget (C.root x)
  have hπ : ∀ x, forwardColour h (π x) = col x := C.forwardColour_rootTarget
  have hsplit : ∀ i, col (C.split i).1 = col (C.split i).2 := fun i => by
    simp [col, (C.strand_split i).2]
  have hmerge : ∀ i, col (C.merge i).2 = col (C.merge i).1 := fun i => by
    simp [col, (C.strand_merge i).1, (C.strand_merge i).2]
  let A := stageMarkPairs h TokenLayer.straightEnds
  have hA : ∀ p ∈ A, col (if (markStrand p.1).forward then p else p.swap).1 =
      col (if (markStrand p.1).forward then p else p.swap).2 := fun p hp => by
    split_ifs <;> simp [col, (straight_marks hp).1]
  let L : List (Bool × Arc col) :=
    A.attach.map (fun p => (!(markStrand p.1.1).forward, ⟨_, hA p.1 p.2⟩)) ++
      List.ofFn fun i => (true, ⟨C.split i, hsplit i⟩)
  let T : List (Arc col) := List.ofFn fun i => ⟨((C.merge i).2, (C.merge i).1), hmerge i⟩
  let X := stageCorners h col
  let cornersFactor : Corners col → Factor k (Σ x, Fin (col x)) := fun B =>
    Factor.ofCrossing n B.1 B.2.1 B.2.2.1 (χ B.1 B.2.1 B.2.2.1) B.2.2.2.1 B.2.2.2.2
  let F := T.map (Arc.factor k n) ++ X.map cornersFactor
  -- the diagram on the marks
  have hl : ((arcs D).map (Arc.push e.symm hπ₀)).Perm (L.map Prod.snd ++ T) := by
    refine (List.map_perm_map_iff Subtype.val_injective).1 ?_
    rw [List.map_map]
    refine harcs.trans ?_
    simp only [L, T, List.map_append, List.map_map, List.map_ofFn]
    refine (List.Perm.append (List.Perm.of_eq ?_) C.split_perm.symm).append
      ((C.merge_perm.symm.map Prod.swap).trans (List.Perm.of_eq (List.map_ofFn ..)))
    exact (List.attach_map_val (l := A)).symm
  have hx : ((crossings D).map (Corners.push e.symm hπ₀)).Perm X := by
    refine (List.map_perm_map_iff
      (f := fun B : Corners col => (B.1, B.2.1, B.2.2.1, B.2.2.2.1)) ?_).1 ?_
    · rintro ⟨a, b, s, φ, hφ⟩ ⟨a', b', s', φ', hφ'⟩ q
      simp only [Prod.mk.injEq] at q
      obtain ⟨rfl, rfl, rfl, rfl⟩ := q
      rfl
    · rw [List.map_map]
      exact hcorners
  have hpush : ((factors k D χ).map (Factor.map · (pushHom k e.symm hπ₀).toRingHom)).Perm
      (L.map (fun B => B.2.factor k n) ++ F) := by
    refine (List.Perm.of_eq ?_).trans (((hl.map (Arc.factor k n)).append
      (hx.map cornersFactor)).trans (List.Perm.of_eq ?_))
    · simp only [factors, List.map_append, List.map_map]
      exact congrArg₂ (· ++ ·) (List.map_congr_left fun B _ => Arc.factor_map _ hπ₀ n B)
        (List.map_congr_left fun B _ => Factor.ofCrossing_map _ hπ₀ n _ _ _ _ _ _)
    · simp [F, List.append_assoc, Function.comp_def]
  have hF : ∀ G ∈ F, ∃ w, G.IsMorphic MarkedWeb.varDegree ((n : ℤ) + 1) w := by
    intro G hG
    rcases List.mem_append.1 hG with hG | hG <;> obtain ⟨B, -, rfl⟩ := List.mem_map.1 hG
    · exact ⟨_, Arc.isMorphic_factor n B⟩
    · exact ⟨_, Corners.isMorphic_factor n B (hχ _ _ _)⟩
  have hmorph : ∀ G ∈ L.map (fun B => B.2.factor k n) ++ F,
      ∃ w, G.IsMorphic MarkedWeb.varDegree ((n : ℤ) + 1) w := by
    intro G hG
    rcases List.mem_append.1 hG with hG | hG
    · obtain ⟨B, -, rfl⟩ := List.mem_map.1 hG
      exact ⟨_, Arc.isMorphic_factor n B.2⟩
    · exact hF G hG
  -- the marks that go
  have hgone : (L.map goneMark).Perm
      (A.map Prod.fst ++ (stageMarkPairs h TokenLayer.splitEnds).map Prod.snd) := by
    refine (List.Perm.of_eq ?_).trans ((C.split_perm.map Prod.snd).append_left _)
    simp only [L, List.map_append, List.map_map, List.map_ofFn]
    refine congrArg₂ (· ++ ·) ((List.map_congr_left fun p _ => ?_).trans
      (List.attach_map_val (f := Prod.fst) (l := A))) rfl
    cases hp : (markStrand p.1.1).forward <;> simp [goneMark, hp]
  -- the exclusion
  refine ((sameTotal_map _ (pushHom k e.symm hπ₀) ?_ fun p j hp =>
      isWeightedHomogeneous_pushHom _ hπ₀ hp).trans
    (sameTotal_perm hpush fun G hG => hmorph G (hpush.mem_iff.1 hG))).trans
    (SameTotal.trans (sameTotal_contract_of_height L π (fun r => r.1.1)
      (fun x => 2 * (x.1.1 : ℕ) + if (markStrand x).forward then 0 else 1)
      ?_ ?_ ?_ (hgone.nodup_iff.2 (nodup_tops h)) ?_ ?_ hπ F hF)
    (sameTotal_of_eq ?_))
  · refine ⟨rename_injective _ fun a b hab => ?_, rename_surjective _ fun a => ?_⟩
    · exact sigma_fin_ext (e.symm.injective (congrArg Sigma.fst hab))
        (congrArg (fun w => (w.2 : ℕ)) hab :)
    · exact ⟨⟨e a.1, Fin.cast (he a.1).symm a.2⟩, sigma_fin_ext (e.symm_apply_apply a.1) rfl⟩
  · exact fun r => (C.rootTarget_root (x := r.1.1) r.2).trans (Subtype.ext (C.root_val r.1))
  · intro B hB
    rcases List.mem_append.1 hB with hB | hB
    · obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.1 hB
      have hpe : π p.1 = π p.2 := congrArg C.rootTarget (C.root_straight p hp)
      dsimp only
      split_ifs
      · exact hpe
      · exact hpe.symm
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hB
      exact (C.rootTarget_root (C.strand_split i).1).trans (C.rootTarget_split i).symm
  · intro B hB
    rcases List.mem_append.1 hB with hB | hB
    · obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.1 hB
      obtain ⟨h₁, h₂⟩ := straight_marks hp
      rcases Bool.eq_false_or_eq_true (markStrand p.1).forward with hf | hf <;>
        simp [goneMark, keptMark, hf, ← h₁] <;> omega
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hB
      have := level_splitEnds (C.split_perm.subset (List.mem_ofFn.2 ⟨i, rfl⟩))
      simp [goneMark, keptMark, C.strand_split i]
      omega
  · intro x
    rw [hgone.mem_iff]
    by_cases hx : (markStrand x).forward = true
    · by_cases hm : x ∈ A.map Prod.fst
      · exact Or.inl (List.mem_append_left _ hm)
      · refine Or.inr ?_
        simp only [π, C.rootTarget_root hx]
        exact congrArg Subtype.val (C.root_val ⟨x, hm⟩)
    · exact Or.inl (mem_tops h hfwd hu (by simpa using hx))
  · intro r hr
    rw [hgone.mem_iff] at hr
    rcases List.mem_append.1 hr with hr | hr
    · exact r.1.2 hr
    · obtain ⟨p, hp, e'⟩ := List.mem_map.1 hr
      have h₂ := (turn_marks (Or.inl hp)).2
      rw [e'] at h₂
      simpa [h₂, (turn_marks (Or.inl hp)).1] using r.2
  · have hT : ∀ i, Arc.push π hπ ⟨((C.merge i).2, (C.merge i).1), hmerge i⟩ =
        C.turnArc i := fun i => Subtype.ext (Prod.ext
      ((congrArg C.rootTarget (C.root_merge i)).trans (C.rootTarget_split i))
      (C.rootTarget_root (x := (C.merge i).1) (by simp [(C.strand_merge i).1, C.strand_split i])))
    have hX : C.forwardCorners = X.map (Corners.push π hπ) := by
      rw [← List.filterMap_eq_map, forwardCorners]
      refine List.filterMap_congr fun B hB => ?_
      rw [dif_pos (forward_stageCorners hfwd hB)]
      refine congrArg some ?_
      obtain ⟨a, b, s, φ, hφ⟩ := B
      refine congrArg (fun q => (⟨a, b, s, q⟩ : Corners (forwardColour h)))
        (Subtype.ext (funext fun j => ?_))
      exact (C.rootTarget_root (forward_stageCorners hfwd hB j)).symm
    rw [normalFactors, hX]
    simp only [F, T, List.map_append, List.map_map, List.map_ofFn, cornersFactor]
    exact congrArg₂ (· ++ ·)
      (congrArg List.ofFn (funext fun i => (Arc.factor_map π hπ n _).trans (by rw [hT]; rfl)))
      (List.map_congr_left fun B _ => Factor.ofCrossing_map π hπ n _ _ _ _ _ _)

end FoamCat

end
