/-
Lemmas only: the counts of translates and of fingers read backwards make equivalences.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.MatchedGenerators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Finger.Algebra
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Finger.Matched
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Sigma
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Slide.Algebra
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Slide.Proofs.SlideCounts

/-!
# Equivalences from the counts of waves

Two translates, and a birth read backwards followed by a translate, number their counts on the
matched generators: a translate is a birth without pairs and a death is a birth of the transposed
matrices.

## Main results

* `FloerTheory.BorderedUniqueness.isMatrixEquivalence_of_translateCounts`: two translates.
* `FloerTheory.BorderedUniqueness.isMatrixEquivalence_of_birthCounts`: a translate and a birth.
* `FloerTheory.BorderedUniqueness.isMatrixEquivalence_of_deathCounts`: a death and a translate.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Glue FloerTheory.BorderedUniqueness.Cap
open FloerTheory.BorderedUniqueness.Slide (NodeGenerator Partners Pairs SlideArrow)
open FloerTheory.BorderedUniqueness.Finger (DeathArrow)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {Q : Set (GluedSurface L H)}
  {a b c : Fin H.genus → Circle → GluedSurface L H} {θ θ' : Fin H.genus → GluedSurface L H}
  {A : Type} {eL : A → L.Generator}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- Non-negative domains of triangles through `θ` between copies other than one's own. -/
private abbrev TranslateArrow (h : IsRightNode L H Q a) (h₁ : IsRightNode L H Q b)
    (θ : Fin H.genus → GluedSurface L H) (i : Fin 2)
    (σ : NodeGenerator h i ≃ NodeGenerator h₁ i) (x x' : NodeGenerator h i) : Prop :=
  x ≠ x' ∧ ∃ f, HS.IsTriangleDomain (S := (cappedBased L H i).Surface) (cappedBased L H i).lower
      a b x.1 (SymmetricProductSpace.mk θ) (σ x').1 f ∧
    (∀ u ∈ range (cappedBased L H i).w, f u = 0) ∧
    ∀ u ∈ (univ \ (circleSet (cappedBased L H i).lower ∪ circleSet a)) \ circleSet b, 0 ≤ f u

variable (h : IsRightNode L H Q a) (h₁ : IsRightNode L H Q b) (h₂ : IsRightNode L H Q c)
  [Fintype (MatchedGenerator L h.diagram eL)] [DecidableEq (MatchedGenerator L h.diagram eL)]
  [Fintype (MatchedGenerator L h₁.diagram eL)]
  [Fintype (MatchedGenerator L h₂.diagram eL)] [DecidableEq (MatchedGenerator L h₂.diagram eL)]

/-- **A translate and a birth.** -/
theorem isMatrixEquivalence_of_birthCounts (σ : ∀ i, NodeGenerator h i ≃ NodeGenerator h₁ i)
    (hσ : ∀ i g, ¬ Relation.TransGen (TranslateArrow h h₁ θ i (σ i)) g g)
    {E : Fin 2 → Type} [∀ i, Fintype (E i)]
    (e : ∀ i, NodeGenerator h₁ i ⊕ (E i ⊕ E i) ≃ NodeGenerator h₂ i)
    (he : ∀ i p, ¬ Relation.TransGen (SlideArrow (e i) (SymmetricProductSpace.mk θ')) p p)
    {G : Matrix (MatchedGenerator L h.diagram eL) (MatchedGenerator L h₁.diagram eL) (ZMod 2)}
    {G' : Matrix (MatchedGenerator L h₁.diagram eL) (MatchedGenerator L h₂.diagram eL) (ZMod 2)}
    {dR : Matrix (MatchedGenerator L h.diagram eL) (MatchedGenerator L h.diagram eL) (ZMod 2)}
    {dR₂ : Matrix (MatchedGenerator L h₂.diagram eL) (MatchedGenerator L h₂.diagram eL) (ZMod 2)}
    (hG : IsIdemCompatible (matchedIdem L h.diagram) (matchedIdem L h₁.diagram) G)
    (hG' : IsIdemCompatible (matchedIdem L h₁.diagram) (matchedIdem L h₂.diagram) G')
    (hR : IsIdemCompatible (matchedIdem L h.diagram) (matchedIdem L h.diagram) dR)
    (hR₂ : IsIdemCompatible (matchedIdem L h₂.diagram) (matchedIdem L h₂.diagram) dR₂)
    (hGc : IsTriangleCount h h₁ θ (Partners fun i => σ i) eL G)
    (hGc' : IsTriangleCount h₁ h₂ θ' (Partners fun i g => e i (.inl g)) eL G')
    (hRc : IsDiscCount h₂ (Pairs fun i m => (e i (.inr (.inl m)), e i (.inr (.inr m)))) eL dR₂)
    (hsq : dR * dR = 0) (hsq₂ : dR₂ * dR₂ = 0) (hcomm : dR * (G * G') = (G * G') * dR₂) :
    IsMatrixEquivalence (matchedIdem L h.diagram) dR (matchedIdem L h₂.diagram) dR₂ (G * G') := by
  classical
  obtain ⟨ι, _, _, τ, τ', h1, h2, h3, h4, h5⟩ :=
    Slide.exists_partners_of_counts h h₁ h₂ θ θ' σ hσ e he eL hG hG' hR₂ hGc hGc' hRc
  exact isMatrixEquivalence_of_translate_birth hR hR₂ hG hG' hsq hsq₂ hcomm τ h1 h2 τ' h3 h4 h5

/-- **Two translates.** -/
theorem isMatrixEquivalence_of_translateCounts
    (σ : ∀ i, NodeGenerator h i ≃ NodeGenerator h₁ i)
    (hσ : ∀ i g, ¬ Relation.TransGen (TranslateArrow h h₁ θ i (σ i)) g g)
    (σ' : ∀ i, NodeGenerator h₁ i ≃ NodeGenerator h₂ i)
    (hσ' : ∀ i g, ¬ Relation.TransGen (TranslateArrow h₁ h₂ θ' i (σ' i)) g g)
    {G : Matrix (MatchedGenerator L h.diagram eL) (MatchedGenerator L h₁.diagram eL) (ZMod 2)}
    {G' : Matrix (MatchedGenerator L h₁.diagram eL) (MatchedGenerator L h₂.diagram eL) (ZMod 2)}
    {dR : Matrix (MatchedGenerator L h.diagram eL) (MatchedGenerator L h.diagram eL) (ZMod 2)}
    {dR₂ : Matrix (MatchedGenerator L h₂.diagram eL) (MatchedGenerator L h₂.diagram eL) (ZMod 2)}
    (hG : IsIdemCompatible (matchedIdem L h.diagram) (matchedIdem L h₁.diagram) G)
    (hG' : IsIdemCompatible (matchedIdem L h₁.diagram) (matchedIdem L h₂.diagram) G')
    (hR : IsIdemCompatible (matchedIdem L h.diagram) (matchedIdem L h.diagram) dR)
    (hR₂ : IsIdemCompatible (matchedIdem L h₂.diagram) (matchedIdem L h₂.diagram) dR₂)
    (hGc : IsTriangleCount h h₁ θ (Partners fun i => σ i) eL G)
    (hGc' : IsTriangleCount h₁ h₂ θ' (Partners fun i => σ' i) eL G')
    {S : Fin 2 → SymmetricProductSpace (GluedSurface L H) H.genus →
      SymmetricProductSpace (GluedSurface L H) H.genus → Prop}
    (hRc : IsDiscCount h₂ S eL dR₂)
    (hsq : dR * dR = 0) (hsq₂ : dR₂ * dR₂ = 0) (hcomm : dR * (G * G') = (G * G') * dR₂) :
    IsMatrixEquivalence (matchedIdem L h.diagram) dR (matchedIdem L h₂.diagram) dR₂ (G * G') := by
  let e : ∀ i, NodeGenerator h₁ i ⊕ (PEmpty.{1} ⊕ PEmpty.{1}) ≃ NodeGenerator h₂ i :=
    fun i => (Equiv.sumEmpty _ _).trans (σ' i)
  refine isMatrixEquivalence_of_birthCounts h h₁ h₂ σ hσ e (fun i p hp => ?_) hG hG' hR hR₂ hGc
    hGc' (fun i y y' z z' hy hy' hz hz' =>
      ⟨fun ⟨m, _⟩ => m.elim, (hRc i y y' z z' hy hy' hz hz').2⟩) hsq hsq₂ hcomm
  let u : NodeGenerator h₁ i ⊕ PEmpty.{1} ≃ NodeGenerator h₁ i := Equiv.sumEmpty _ _
  refine hσ' i (u p) (Relation.TransGen.lift u (fun x x' hx => ⟨fun he =>
    hx.1 (u.injective he), ?_⟩) _ _ hp)
  obtain ⟨f, hf, hfw, hnn⟩ := hx.2
  rcases x with x | m
  · rcases x' with x' | m'
    · rcases hf with ⟨y, hy, hf⟩ | ⟨m, -, hm, -⟩
      · obtain rfl := Sum.inl_injective hy
        exact ⟨f, hf, hfw, hnn⟩
      · exact m.elim
    · exact m'.elim
  · exact m.elim

/-- **A death and a translate.** -/
theorem isMatrixEquivalence_of_deathCounts {E : Fin 2 → Type} [∀ i, Fintype (E i)]
    (e : ∀ i, NodeGenerator h₁ i ⊕ (E i ⊕ E i) ≃ NodeGenerator h i)
    (he : ∀ i p, ¬ Relation.TransGen (DeathArrow (e i) (SymmetricProductSpace.mk θ)) p p)
    (σ : ∀ i, NodeGenerator h₁ i ≃ NodeGenerator h₂ i)
    (hσ : ∀ i g, ¬ Relation.TransGen (TranslateArrow h₁ h₂ θ' i (σ i)) g g)
    {G : Matrix (MatchedGenerator L h.diagram eL) (MatchedGenerator L h₁.diagram eL) (ZMod 2)}
    {G' : Matrix (MatchedGenerator L h₁.diagram eL) (MatchedGenerator L h₂.diagram eL) (ZMod 2)}
    {dR : Matrix (MatchedGenerator L h.diagram eL) (MatchedGenerator L h.diagram eL) (ZMod 2)}
    {dR₂ : Matrix (MatchedGenerator L h₂.diagram eL) (MatchedGenerator L h₂.diagram eL) (ZMod 2)}
    (hG : IsIdemCompatible (matchedIdem L h.diagram) (matchedIdem L h₁.diagram) G)
    (hG' : IsIdemCompatible (matchedIdem L h₁.diagram) (matchedIdem L h₂.diagram) G')
    (hR : IsIdemCompatible (matchedIdem L h.diagram) (matchedIdem L h.diagram) dR)
    (hR₂ : IsIdemCompatible (matchedIdem L h₂.diagram) (matchedIdem L h₂.diagram) dR₂)
    (hGc : IsTriangleCount h h₁ θ (fun i y x => ∃ g, g.1 = x ∧ (e i (.inl g)).1 = y) eL G)
    (hGc' : IsTriangleCount h₁ h₂ θ' (Partners fun i => σ i) eL G')
    (hRc : IsDiscCount h (Pairs fun i m => (e i (.inr (.inl m)), e i (.inr (.inr m)))) eL dR)
    (hsq : dR * dR = 0) (hsq₂ : dR₂ * dR₂ = 0) (hcomm : dR * (G * G') = (G * G') * dR₂) :
    IsMatrixEquivalence (matchedIdem L h.diagram) dR (matchedIdem L h₂.diagram) dR₂ (G * G') := by
  classical
  obtain ⟨f, hf⟩ := exists_matchedCapped_equiv eL h (fun i => (capped_of_node h i).1)
    fun i => (capped_of_node h i).2.1
  obtain ⟨f₁, hf₁⟩ := exists_matchedCapped_equiv eL h₁ (fun i => (capped_of_node h₁ i).1)
    fun i => (capped_of_node h₁ i).2.1
  obtain ⟨f₂, hf₂⟩ := exists_matchedCapped_equiv eL h₂ (fun i => (capped_of_node h₂ i).1)
    fun i => (capped_of_node h₂ i).2.1
  have occ := fun p => (rightIdem_eq_iff (H := h.diagram) (f p).1 p.1.1).1 (hf p).1
  have occ₁ := fun p => (rightIdem_eq_iff (H := h₁.diagram) (f₁ p).1 p.1.1).1 (hf₁ p).1
  have occ₂ := fun p => (rightIdem_eq_iff (H := h₂.diagram) (f₂ p).1 p.1.1).1 (hf₂ p).1
  have one : ∀ {r : ZMod 2}, r = 1 → r ≠ 0 := fun hr => hr ▸ one_ne_zero
  let e' : ∀ i, NodeGenerator h₁ i ⊕ (E i ⊕ E i) ≃ NodeGenerator h i := fun i =>
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (e i)
  -- a birth of the transposed matrices
  obtain ⟨τ, τ', h1, h2, h3, h4, h5⟩ := exists_partners_of_parts (G := G'.transpose)
    (G' := G.transpose) (dR := dR.transpose) f₂ f₁ f
    (z := fun i => ((i.1 : ℕ) : ZMod 2) + 1) (fun i j hij => Subtype.ext
      ((show ∀ a b : Fin 2, ((a : ℕ) : ZMod 2) = (b : ℕ) → a = b by decide) _ _
        (add_right_cancel hij)))
    (fun p => (hf₂ p).1) (fun p => (hf₁ p).1) (fun p => (hf p).1)
    (fun x y hxy => hG' y x (Ne.symm hxy)) (fun x y hxy => hG y x (Ne.symm hxy))
    (fun x y hxy => hR y x (Ne.symm hxy)) (fun i => (σ i.1).symm) (fun i => e' i.1)
    (fun i x => one ((hGc' i.1 _ _ _ _ (occ₁ ⟨i, (σ i.1).symm x⟩) (occ₂ ⟨i, x⟩)
      (hf₁ ⟨i, (σ i.1).symm x⟩).2 (hf₂ ⟨i, x⟩).2).1
        ⟨(σ i.1).symm x, rfl, congrArg Subtype.val ((σ i.1).apply_symm_apply x)⟩))
    (fun i x hx => hσ i.1 ((σ i.1).symm x) (Relation.TransGen.lift (σ i.1).symm
      (fun p q h' => ⟨fun he => h'.1 ((σ i.1).symm.injective he).symm, by
        obtain ⟨g, hg, hgw, hnn⟩ := (hGc' i.1 _ _ _ _ (occ₁ ⟨i, (σ i.1).symm p⟩) (occ₂ ⟨i, q⟩)
          (hf₁ ⟨i, (σ i.1).symm p⟩).2 (hf₂ ⟨i, q⟩).2).2 h'.2
        exact ⟨g, by rw [Equiv.apply_symm_apply]; exact hg, hgw, hnn⟩⟩) _ _
      (Relation.transGen_swap.2 hx)))
    (fun i m => one ((hGc i.1 _ _ _ _ (occ ⟨i, _⟩) (occ₁ ⟨i, m⟩) (hf ⟨i, _⟩).2
      (hf₁ ⟨i, m⟩).2).1 ⟨m, rfl, rfl⟩))
    (fun i m => one ((hRc i.1 _ _ _ _ (occ ⟨i, _⟩) (occ ⟨i, _⟩) (hf ⟨i, _⟩).2
      (hf ⟨i, _⟩).2).1 ⟨m, rfl, rfl⟩))
    fun i p hp => he i.1 p (Relation.TransGen.mono (fun x x' h' => ⟨fun e => h'.1 e.symm, by
      rcases x' with x' | m
      · obtain ⟨g, hg, hgw, hnn⟩ := (hGc i.1 _ _ _ _ (occ ⟨i, _⟩) (occ₁ ⟨i, x'⟩) (hf ⟨i, _⟩).2
          (hf₁ ⟨i, x'⟩).2).2 h'.2
        refine ⟨g, Or.inl ⟨x', rfl, ?_⟩, hgw, fun u hu => hnn u
          ⟨⟨trivial, fun hu' => hu'.elim (fun hu' => hu.1.2 (Or.inl hu')) hu.2⟩,
            fun hu' => hu.1.2 (Or.inr hu')⟩⟩
        rcases x with x | m <;> exact hg
      · obtain ⟨φ, g, hg, hgw, hnn⟩ := (hRc i.1 _ _ _ _ (occ ⟨i, _⟩) (occ ⟨i, _⟩) (hf ⟨i, _⟩).2
          (hf ⟨i, _⟩).2).2 h'.2
        have hnn' : ∀ u ∈ (univ \ (circleSet (cappedBased L H i.1).lower ∪ circleSet b)) \
            circleSet a, 0 ≤ g u := fun u hu => hnn u fun hu' =>
          hu'.elim (fun hu' => hu.1.2 (Or.inl hu')) hu.2
        rcases x with x | m'
        · exact ⟨g, Or.inr ⟨m, φ, rfl, hg⟩, hgw, hnn'⟩
        · exact ⟨g, Or.inr ⟨m, φ, rfl, hg⟩, hgw, hnn'⟩⟩) _ _ (Relation.transGen_swap.2 hp))
  -- read backwards
  let π := (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans τ'
  refine isMatrixEquivalence_of_death_translate hR hR₂ hG hG' hsq hsq₂ hcomm π.symm
    (fun m => h3 m) (fun m => h4 m) (fun p hp => h5 p (Relation.TransGen.mono
      (fun x x' h' => ⟨fun e => h'.1 e.symm, ?_⟩) _ _ (Relation.transGen_swap.2 hp)))
    τ.symm (fun m => ?_) fun m hm => h2 (τ.symm m) (Relation.TransGen.lift τ.symm
      (fun x x' h' => ⟨fun e => h'.1 (τ.symm.injective e).symm, ?_⟩) _ _
      (Relation.transGen_swap.2 hm))
  · have := h1 (τ.symm m)
    rwa [Equiv.apply_symm_apply] at this
  · rcases x with x | i <;> rcases x' with x' | i' <;> exact h'.2
  · show G' (τ (τ.symm x')) (τ.symm x) ≠ 0
    rw [Equiv.apply_symm_apply]
    exact h'.2

end FloerTheory.BorderedUniqueness

end
