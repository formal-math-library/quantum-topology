/-
The factors of a stage with its labels `n` cut in normal form.
-/
import Canon.Lemmas.FoamCategories.Comparison.SimilarFactors
import Canon.Lemmas.FoamCategories.Comparison.DiagramTurns
import Canon.Lemmas.FoamCategories.Comparison.TurnPairs

/-!
# The turns of a stage left out

When the marks of label `n` are cut, the straight strands can be left out and every birth with
the death of its backward strand is an arc between two forward chains beside two blocks of zero
rows.

* `FoamCat.ColouredKR.map_ofCrossing_congr`: crossings at equal values of their corners.
* `FoamCat.sameTotal_stageNormal`: **the normal form of a stage**.
-/

noncomputable section

namespace FoamCat

open MvPolynomial ColouredKR Diagram.Layered

/-- A union of alphabets whose sizes are renamed. -/
theorem unionAlphabet_finCast {A : Type*} [CommRing A] {a a' c c' : ℕ} (ha : a = a') (hc : c = c')
    (n : ℕ) {u : Fin a → A} {u' : Fin a' → A} {w : Fin c → A} {w' : Fin c' → A}
    (hu : ∀ i, u i = u' (Fin.cast ha i)) (hw : ∀ i, w i = w' (Fin.cast hc i)) :
    unionAlphabet n u w = unionAlphabet n u' w' := by
  subst ha hc
  rw [show u = u' from funext hu, show w = w' from funext hw]

namespace ColouredKR

variable {k τ : Type} [CommRing k] {P P' : Type} {colP : P → ℕ} {colP' : P' → ℕ}

/-- **Crossings with equal values at their corners** have equal factors. -/
theorem map_ofCrossing_congr (N a b : ℕ) (positive : Bool)
    (χ : ∀ t t' : CrossingState a b,
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k)
    {φ : Fin 4 → P} {hφ : ∀ i, colP (φ i) = cornerColour a b i}
    {φ' : Fin 4 → P'} {hφ' : ∀ i, colP' (φ' i) = cornerColour a b i}
    (ψ : MvPolynomial (Σ p, Fin (colP p)) k →ₐ[k] MvPolynomial τ k)
    (ψ' : MvPolynomial (Σ p, Fin (colP' p)) k →ₐ[k] MvPolynomial τ k)
    (hX : ∀ j (i : Fin (cornerColour a b j)),
      ψ (pushHom k φ hφ (X ⟨j, i⟩)) = ψ' (pushHom k φ' hφ' (X ⟨j, i⟩))) :
    (Factor.ofCrossing N a b positive χ φ hφ).map ψ.toRingHom =
      (Factor.ofCrossing N a b positive χ φ' hφ').map ψ'.toRingHom := by
  have h : ψ.toRingHom.comp (pushHom k φ hφ).toRingHom =
      ψ'.toRingHom.comp (pushHom k φ' hφ').toRingHom :=
    congrArg AlgHom.toRingHom (algHom_ext (f := ψ.comp (pushHom k φ hφ))
      (g := ψ'.comp (pushHom k φ' hφ')) fun v => hX v.1 v.2)
  let U := Factor.ofCrossing (P := Fin 4) (colP := cornerColour a b) N a b positive χ id
    fun _ => rfl
  have e : Factor.ofCrossing N a b positive χ φ hφ = U.map (pushHom k φ hφ).toRingHom :=
    (Factor.ofCrossing_map φ hφ N a b positive χ id fun _ => rfl).symm
  have e' : Factor.ofCrossing N a b positive χ φ' hφ' = U.map (pushHom k φ' hφ').toRingHom :=
    (Factor.ofCrossing_map φ' hφ' N a b positive χ id fun _ => rfl).symm
  rw [e, e', Factor.map_map, Factor.map_map, h]

end ColouredKR

/-- A list of pairs of one colour as arcs has its pairs. -/
theorem map_val_pairArcs {M : Type} (g : M → ℕ) {L : List (M × M)}
    (h : ∀ p ∈ L, g p.1 = g p.2) : (pairArcs g L).map Subtype.val = L := by
  rw [pairArcs, List.map_filterMap]
  refine (List.filterMap_congr (g := some) fun p hp => ?_).trans (by simp)
  rw [dif_pos (h p hp)]
  rfl

variable {n : ℕ} {u v : List (Option (Strand n))} {ls : List (TokenLayer n)}
  {h : IsTokenPath u ls v} {k : Type} [Field k] [CharZero k]

/-- The colours of the chains of a pair of turns. -/
theorem label_turns (C : StageChains h) (i : Fin C.m) :
    (markStrand (C.split i).1).label = forwardColour h (C.start i) ∧
      (markStrand (C.merge i).1).label = forwardColour h (C.start i) ∧
      (markStrand (C.split i).2).label = n - forwardColour h (C.start i) ∧
      (markStrand (C.merge i).2).label = n - forwardColour h (C.start i) := by
  simp [forwardColour, StageChains.start, StageChains.forwardRoot, C.strand_root,
    (C.strand_merge i).1, (C.strand_merge i).2, (C.strand_split i).2, Strand.label,
    (C.strand_split i).1]

omit [CharZero k] in
/-- **The variables of the chains**: those of the forward chains and an alphabet for each
backward one. -/
theorem exists_chainHom (C : StageChains h) :
    let ρ := Σ r : ForwardRoot h, Fin (forwardColour h r)
    let σB := ρ ⊕ Σ i : Fin C.m, Fin (n - forwardColour h (C.start i))
    ∃ θ : MvPolynomial (Σ r : ChainRoot h, Fin (markStrand r.1).label) k →ₐ[k]
        MvPolynomial σB k,
      Function.Bijective θ ∧
      (∀ p j, IsWeightedHomogeneous MarkedWeb.varDegree p j → IsWeightedHomogeneous
        (Sum.elim MarkedWeb.varDegree fun z => 2 * (((z.2 : ℕ) : ℤ) + 1) : σB → ℤ) (θ p) j) ∧
      (∀ x (hx : (markStrand x).forward = true) (j : Fin (markStrand (C.root x).1).label)
        (j' : Fin (forwardColour h (C.forwardRoot x hx))), (j : ℕ) = j' →
        θ (X ⟨C.root x, j⟩) = X (Sum.inl ⟨C.forwardRoot x hx, j'⟩)) ∧
      ∀ (x : SomeMark u ls) (i : Fin C.m), C.root x = C.root (C.split i).2 →
        ∀ (j : Fin (markStrand (C.root x).1).label) (j' : Fin (n - forwardColour h (C.start i))),
          (j : ℕ) = j' → θ (X ⟨C.root x, j⟩) = X (Sum.inr ⟨i, j'⟩) := by
  classical
  intro ρ σB
  choose idx hidx huniq using C.back_unique
  have hsplitb : ∀ i, (markStrand (C.root (C.split i).2).1).forward = false := fun i => by
    simp [C.strand_root, (C.strand_split i).2, (C.strand_split i).1]
  have hidxr : ∀ i, idx _ (hsplitb i) = i := fun i => (huniq _ (hsplitb i) i rfl).symm
  have hcolf : ∀ r : ForwardRoot h, (markStrand r.1.1).label = forwardColour h r := fun r => by
    simp [forwardColour, Strand.label, r.2]
  have hcolb : ∀ i, (markStrand (C.root (C.split i).2).1).label =
      n - forwardColour h (C.start i) := fun i => by
    rw [C.strand_root]
    exact (label_turns C i).2.2.1
  let up : (Σ r : ChainRoot h, Fin (markStrand r.1).label) → σB := fun z =>
    if hz : (markStrand z.1.1).forward = true then
      Sum.inl ⟨⟨z.1, hz⟩, Fin.cast (hcolf ⟨z.1, hz⟩) z.2⟩
    else Sum.inr ⟨idx z.1 (Bool.eq_false_iff.2 hz), Fin.cast
      ((congrArg (fun r : ChainRoot h => (markStrand r.1).label)
        (hidx z.1 (Bool.eq_false_iff.2 hz))).symm.trans (hcolb _)) z.2⟩
  let down : σB → Σ r : ChainRoot h, Fin (markStrand r.1).label :=
    Sum.elim (fun z => ⟨z.1.1, Fin.cast (hcolf z.1).symm z.2⟩)
      fun z => ⟨C.root (C.split z.1).2, Fin.cast (hcolb z.1).symm z.2⟩
  have hdu : ∀ z, down (up z) = z := fun z => by
    by_cases hz : (markStrand z.1.1).forward = true
    · simp only [up, dif_pos hz]
      rfl
    · simp only [up, dif_neg hz]
      exact sigma_fin_ext (hidx z.1 _) rfl
  have hud : ∀ z, up (down z) = z := by
    rintro (⟨r, i⟩ | ⟨i, j⟩)
    · simp only [down, Sum.elim_inl, up, dif_pos r.2]
      exact congrArg Sum.inl (sigma_fin_ext rfl rfl)
    · have hz : ¬(markStrand (C.root (C.split i).2).1).forward = true :=
        Bool.eq_false_iff.1 (hsplitb i)
      simp only [down, Sum.elim_inr, up, dif_neg hz]
      exact congrArg Sum.inr (sigma_fin_ext (hidxr i) rfl)
  refine ⟨rename up, ⟨rename_injective _ (Function.LeftInverse.injective hdu),
    rename_surjective _ (Function.RightInverse.surjective hud)⟩, fun p j hp => ?_,
    fun x hx j j' hj => ?_, fun x i hx j j' hj => ?_⟩
  · rw [show (rename up : MvPolynomial (Σ r : ChainRoot h, Fin (markStrand r.1).label) k →ₐ[k]
      MvPolynomial σB k) = aeval fun z => X (up z) from algHom_ext fun z => by simp]
    refine isWeightedHomogeneous_aeval (fun z => ?_) hp
    have hdegree : (Sum.elim MarkedWeb.varDegree fun z => 2 * (((z.2 : ℕ) : ℤ) + 1) : σB → ℤ)
        (up z) = MarkedWeb.varDegree z := by
      have e := congrArg
        (fun v : Σ r : ChainRoot h, Fin (markStrand r.1).label => (v.2 : ℕ)) (hdu z)
      simp only [down] at e
      rcases hu : up z with w | w <;> rw [hu] at e <;> simp [MarkedWeb.varDegree] at e ⊢ <;> omega
    exact hdegree ▸ isWeightedHomogeneous_X k _ (up z)
  · have hz : (markStrand (C.root x).1).forward = true := by rw [C.strand_root, hx]
    simp only [rename_X, up, dif_pos hz]
    exact congrArg X (congrArg Sum.inl (sigma_fin_ext rfl hj))
  · have hz : ¬(markStrand (C.root x).1).forward = true := by
      rw [hx]
      exact Bool.eq_false_iff.1 (hsplitb i)
    simp only [rename_X, up, dif_neg hz]
    exact congrArg X (congrArg Sum.inr (sigma_fin_ext (huniq _ _ i hx.symm).symm hj))

omit [CharZero k] in
/-- The crossings of a stage at values that send forward marks to their chains. -/
theorem map_stageCorners (C : StageChains h)
    (hfwd : ∀ p x y o q, ((p, Piece.cross x y o, q) : TokenLayer n) ∈ ls →
      x.forward = true ∧ y.forward = true)
    (χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k) {τ : Type}
    (Φ : MvPolynomial (Σ x : SomeMark u ls, Fin (markStrand x).label) k →ₐ[k] MvPolynomial τ k)
    (ι : MvPolynomial (Σ r, Fin (forwardColour h r)) k →ₐ[k] MvPolynomial τ k)
    (hΦ : ∀ x (hx : (markStrand x).forward = true) (j : Fin (markStrand x).label)
      (j' : Fin (forwardColour h (C.forwardRoot x hx))), (j : ℕ) = j' →
      Φ (X ⟨x, j⟩) = ι (X ⟨C.forwardRoot x hx, j'⟩)) :
    ((stageCorners h fun x => (markStrand x).label).map fun X =>
      Factor.ofCrossing n X.1 X.2.1 X.2.2.1 (χ X.1 X.2.1 X.2.2.1) X.2.2.2.1 X.2.2.2.2).map
        (Factor.map · Φ.toRingHom) =
      (C.forwardCorners.map fun X =>
        Factor.ofCrossing n X.1 X.2.1 X.2.2.1 (χ X.1 X.2.1 X.2.2.1) X.2.2.2.1 X.2.2.2.2).map
          (Factor.map · ι.toRingHom) := by
  simp only [StageChains.forwardCorners, stageCorners, List.map_filterMap,
    List.filterMap_filterMap]
  refine List.filterMap_congr fun R hR => ?_
  obtain ⟨l, -, hR⟩ := List.mem_flatMap.1 hR
  obtain ⟨R, hR', rfl⟩ := List.mem_map.1 hR
  choose z hzt hzc using TokenLayer.endToken_crossEnds ls[(l : ℕ)] _ hR'
  have hzf : ∀ j, (z j).forward = true := fun j => TokenLayer.forward_crossEnds _
    (fun p x y o q e => hfwd p x y o q (e ▸ List.getElem_mem _)) _ hR' j _ (hzt j)
  have hsome : ∀ j, (markToken (layerMark h l (R.2.2.2 j))).isSome := fun j => by
    simp [markToken_layerMark, hzt j]
  have hstrand : ∀ j, markStrand (⟨_, hsome j⟩ : SomeMark u ls) = z j := fun j =>
    Option.some.inj ((markToken_eq _).symm.trans ((markToken_layerMark h l _).trans (hzt j)))
  have hcol : ∀ j, (markStrand (⟨_, hsome j⟩ : SomeMark u ls)).colour =
      cornerColour R.1 R.2.1 j := fun j => (congrArg Strand.colour (hstrand j)).trans (hzc j)
  have hf : ∀ j, (markStrand (⟨_, hsome j⟩ : SomeMark u ls)).forward = true := fun j => by
    rw [hstrand, hzf]
  have hlab : ∀ j, (markStrand (⟨_, hsome j⟩ : SomeMark u ls)).label =
      cornerColour R.1 R.2.1 j := fun j => by
    rw [← hcol j]
    simp [Strand.label, hf j]
  simp only [dif_pos hsome, dif_pos hlab, dif_pos hcol, Option.bind_some, dif_pos hf,
    Option.map_some, Option.some.injEq]
  refine map_ofCrossing_congr n R.1 R.2.1 R.2.2.1 _ Φ ι fun j i => ?_
  simp only [pushHom, pushVar, rename_X]
  exact hΦ _ (hf j) _ _ rfl

/-- **A stage with the labels `n` cut in normal form**: an arc between forward chains and two
blocks of zero rows for each pair of turns, and the crossings. -/
theorem sameTotal_stageNormal (C : StageChains h)
    (hfwd : ∀ p x y o q, ((p, Piece.cross x y o, q) : TokenLayer n) ∈ ls →
      x.forward = true ∧ y.forward = true)
    (χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k)
    (hχ : ∀ a b positive t t', CrossingStep positive t t' →
      MarkedWeb.IsMorphism n (χ a b positive t t') 1) (A : ℕ) :
    let lab := fun x : SomeMark u ls => (markStrand x).label
    let a := fun i => forwardColour h (C.start i)
    SameTotal MarkedWeb.varDegree MarkedWeb.varDegree ((n : ℤ) + 1)
      (listFamily (List.replicate A (Factor.link n 0 (0 : Fin n → _) 0) ++
        ((pairArcs lab (stageMarkPairs h TokenLayer.straightEnds)).map (Arc.factor k n) ++
          (stageMarkPairs h TokenLayer.splitEnds).map (splitLink n k lab) ++
          (stageMarkPairs h TokenLayer.mergeEnds).map (mergeLink n k lab) ++
          (stageCorners h lab).map fun X =>
            Factor.ofCrossing n X.1 X.2.1 X.2.2.1 (χ X.1 X.2.1 X.2.2.1) X.2.2.2.1 X.2.2.2.2)))
      (listFamily (List.replicate A (Factor.link n 0 (0 : Fin n → _) 0) ++
        ((List.finRange C.m).flatMap fun i =>
          [Factor.ofRows ((n : ℤ) + 1) (-((a i * (n - a i) : ℕ) : ℤ))
              (fun j : Fin (a i) => 2 * (((n - a i : ℕ) : ℤ) + (j : ℕ) + 1)) 0 0,
            Factor.ofRows ((n : ℤ) + 1) 0
              (fun j : Fin (n - a i) => 2 * ((a i : ℤ) + (j : ℕ) + 1)) 0 0]) ++
        C.normalFactors k χ)) := by
  classical
  intro lab a
  let c := fun i => n - a i
  let γ : ℤ := (n : ℤ) + 1
  -- the straight strands left out
  let colR : ChainRoot h → ℕ := fun r => lab r.1
  have hroot : ∀ x, colR (C.root x) = lab x := fun x =>
    congrArg Strand.label (C.strand_root x)
  let P := pushHom k C.root (colQ := colR) hroot
  let Lst : List (Bool × Arc lab) :=
    (pairArcs lab (stageMarkPairs h TokenLayer.straightEnds)).map fun A => (false, A)
  have hval := map_val_pairArcs lab (L := stageMarkPairs h TokenLayer.straightEnds)
    fun p hp => congrArg Strand.label (straight_marks hp).1
  have hgone : Lst.map goneMark = (stageMarkPairs h TokenLayer.straightEnds).map Prod.fst := by
    refine Eq.trans ?_ (congrArg (List.map Prod.fst) hval)
    rw [List.map_map, List.map_map]
    rfl
  have hmem : ∀ B ∈ Lst, B.2.1 ∈ stageMarkPairs h TokenLayer.straightEnds ∧ B.1 = false := by
    intro B hB
    obtain ⟨B, hB', rfl⟩ := List.mem_map.1 hB
    exact ⟨hval ▸ List.mem_map_of_mem hB', rfl⟩
  let Z : ∀ σ : Type, Factor k σ := fun σ => Factor.link n 0 (0 : Fin n → MvPolynomial σ k) 0
  let G : List (Factor k (Σ x, Fin (lab x))) := List.replicate A (Z _) ++
    (stageMarkPairs h TokenLayer.splitEnds).map (splitLink n k lab) ++
    (stageMarkPairs h TokenLayer.mergeEnds).map (mergeLink n k lab) ++
    (stageCorners h lab).map fun X =>
      Factor.ofCrossing n X.1 X.2.1 X.2.2.1 (χ X.1 X.2.1 X.2.2.1) X.2.2.2.1 X.2.2.2.2
  have hZ : ∀ (σ : Type) (wt : σ → ℤ), ∃ w, (Z σ).IsMorphic wt γ w := fun σ wt =>
    ⟨_, Factor.isMorphic_link (fun i => isWeightedHomogeneous_zero k wt _)
      fun i => isWeightedHomogeneous_zero k wt _⟩
  have halph : ∀ x i, IsWeightedHomogeneous MarkedWeb.varDegree (markAlphabet k lab x i)
      (2 * (((i : ℕ) : ℤ) + 1)) := fun x i =>
    isWeightedHomogeneous_X k MarkedWeb.varDegree (⟨x, i⟩ : Σ x, Fin (lab x))
  have hzero : ∀ {σ : Type} (wt : σ → ℤ) (i : Fin n),
      IsWeightedHomogeneous wt ((0 : Fin n → MvPolynomial σ k) i) (2 * (((i : ℕ) : ℤ) + 1)) :=
    fun wt i => isWeightedHomogeneous_zero k wt _
  have hG : ∀ F ∈ G, ∃ w, F.IsMorphic MarkedWeb.varDegree γ w := by
    intro F hF
    simp only [G, List.mem_append, List.mem_map] at hF
    rcases hF with ((hF | ⟨p, -, rfl⟩) | ⟨p, -, rfl⟩) | ⟨X, -, rfl⟩
    · rw [(List.mem_replicate.1 hF).2]
      exact hZ _ _
    · exact ⟨_, Factor.isMorphic_link
        (isWeightedHomogeneous_unionAlphabet (halph _) (halph _)) (hzero _)⟩
    · exact ⟨_, Factor.isMorphic_link (hzero _)
        (isWeightedHomogeneous_unionAlphabet (halph _) (halph _))⟩
    · exact ⟨_, Corners.isMorphic_factor n X (hχ _ _ _)⟩
  refine (sameTotal_perm (L' := Lst.map (fun B => B.2.factor k n) ++ G) ?_ fun F hF => ?_).trans
    ((sameTotal_contract_of_height Lst C.root (fun r => r.1) (fun x => (x.1.1 : ℕ)) C.root_val
      (fun B hB => C.root_straight _ (hmem B hB).1) (fun B hB => ?_) ?_ (fun x => ?_)
      (fun r => ?_) hroot G hG).trans ?_)
  · simp only [Lst, G, List.map_map, Function.comp_def, List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _
  · simp only [List.mem_append] at hF
    rcases hF with hF | ((hF | hF) | hF) | hF
    · rw [(List.mem_replicate.1 hF).2]
      exact hZ _ _
    · obtain ⟨B, -, rfl⟩ := List.mem_map.1 hF
      exact ⟨_, Arc.isMorphic_factor n B⟩
    all_goals exact hG F (by simp [G, hF])
  · simp only [keptMark, goneMark, (hmem B hB).2, Bool.false_eq_true, if_false]
    exact (straight_marks (hmem B hB).1).2
  · rw [hgone]
    exact (List.nodup_append.1 (nodup_tops h)).1
  · rw [hgone]
    by_cases hx : x ∈ (stageMarkPairs h TokenLayer.straightEnds).map Prod.fst
    · exact Or.inl hx
    · exact Or.inr (congrArg Subtype.val (C.root_val ⟨x, hx⟩))
  · rw [hgone]
    exact r.2
  -- the ring of the chains
  obtain ⟨θ, hθ, hθd, hθf, hθb⟩ := exists_chainHom (k := k) C
  refine (sameTotal_map _ θ hθ hθd).trans ?_
  let σB := (Σ r : ForwardRoot h, Fin (forwardColour h r)) ⊕ Σ i, Fin (c i)
  let ι : MvPolynomial (Σ r, Fin (forwardColour h r)) k →ₐ[k] MvPolynomial σB k := rename Sum.inl
  let Φ := θ.comp P
  have hΦf : ∀ (x : SomeMark u ls) (hx : (markStrand x).forward = true) (j : Fin (lab x))
      (j' : Fin (forwardColour h (C.forwardRoot x hx))), (j : ℕ) = j' →
      Φ (X ⟨x, j⟩) = ι (X ⟨C.forwardRoot x hx, j'⟩) := fun x hx j j' hj => by
    simp only [Φ, P, ι, AlgHom.comp_apply, pushHom, rename_X, pushVar]
    exact hθf x hx _ j' hj
  have hΦb : ∀ (x : SomeMark u ls) (i : Fin C.m), C.root x = C.root (C.split i).2 →
      ∀ (j : Fin (lab x)) (j' : Fin (c i)), (j : ℕ) = j' →
      Φ (X ⟨x, j⟩) = X (Sum.inr ⟨i, j'⟩) := fun x i hx j j' hj => by
    simp only [Φ, P, AlgHom.comp_apply, pushHom, rename_X, pushVar]
    exact hθb x i hx _ j' hj
  let x₁ : ∀ i, Fin (a i) → MvPolynomial (Σ r, Fin (forwardColour h r)) k := fun i =>
    markAlphabet k (forwardColour h) (C.start i)
  let x₂ : ∀ i, Fin (a i) → MvPolynomial (Σ r, Fin (forwardColour h r)) k := fun i j =>
    markAlphabet k (forwardColour h) (C.stop i) (Fin.cast (C.forwardColour_stop i) j)
  let b : ∀ i, Fin (c i) → MvPolynomial σB k := fun i j => X (Sum.inr ⟨i, j⟩)
  have hlab' := label_turns C
  have hsplit : ∀ i, (splitLink n k lab (C.split i)).map Φ.toRingHom =
      Factor.link n (-((a i * c i : ℕ) : ℤ)) (unionAlphabet n (ι ∘ x₁ i) (b i)) 0 := fun i => by
    obtain ⟨h₁, -, h₃, -⟩ := hlab' i
    have es : (-((lab (C.split i).1 * lab (C.split i).2 : ℕ) : ℤ)) = -((a i * c i : ℕ) : ℤ) := by
      simp only [lab, a, c, h₁, h₃]
    rw [splitLink, Factor.map_link, es]
    refine congrArg₂ (Factor.link n _) ?_ (funext fun _ => map_zero Φ)
    refine (map_unionAlphabet Φ.toRingHom _ _).trans ?_
    exact unionAlphabet_finCast h₁ h₃ n
      (fun j => hΦf _ (C.strand_split i).1 j _ rfl) fun j => hΦb _ i rfl j _ rfl
  have hmerge : ∀ i, (mergeLink n k lab (C.merge i)).map Φ.toRingHom =
      Factor.link n 0 0 (unionAlphabet n (ι ∘ x₂ i) (b i)) := fun i => by
    obtain ⟨-, h₂, -, h₄⟩ := hlab' i
    rw [mergeLink, Factor.map_link]
    refine congrArg₂ (Factor.link n _) (funext fun _ => map_zero Φ) ?_
    refine (map_unionAlphabet Φ.toRingHom _ _).trans ?_
    exact unionAlphabet_finCast h₂ h₄ n
      (fun j => hΦf _ (by rw [(C.strand_merge i).1]; exact (C.strand_split i).1) j _ rfl)
      fun j => hΦb _ i (C.root_merge i) j _ rfl
  have hcross := map_stageCorners C hfwd χ Φ ι hΦf
  -- the pairs of turns
  let X₀ : List (Factor k (Σ r, Fin (forwardColour h r))) := List.replicate A (Z _) ++
    C.forwardCorners.map fun X =>
      Factor.ofCrossing n X.1 X.2.1 X.2.2.1 (χ X.1 X.2.1 X.2.2.1) X.2.2.2.1 X.2.2.2.2
  have hX₀ : ∀ F ∈ X₀, ∃ w, F.IsMorphic MarkedWeb.varDegree γ w := by
    intro F hF
    rcases List.mem_append.1 hF with hF | hF
    · rw [(List.mem_replicate.1 hF).2]
      exact hZ _ _
    · obtain ⟨X, -, rfl⟩ := List.mem_map.1 hF
      exact ⟨_, Corners.isMorphic_factor n X (hχ _ _ _)⟩
  have hn : ∀ i, a i + c i = n := fun i => by
    have := (markStrand (C.root (C.split i).1).1).colour_lt
    simp only [c, a, forwardColour, StageChains.start, StageChains.forwardRoot]
    omega
  have hx₁ : ∀ i j, IsWeightedHomogeneous MarkedWeb.varDegree (x₁ i j)
      (2 * (((j : ℕ) : ℤ) + 1)) := fun i j => isWeightedHomogeneous_X k MarkedWeb.varDegree
    (⟨C.start i, j⟩ : Σ r, Fin (forwardColour h r))
  have hx₂ : ∀ i j, IsWeightedHomogeneous MarkedWeb.varDegree (x₂ i j)
      (2 * (((j : ℕ) : ℤ) + 1)) := fun i j => isWeightedHomogeneous_X k MarkedWeb.varDegree
    (⟨C.stop i, Fin.cast (C.forwardColour_stop i) j⟩ : Σ r, Fin (forwardColour h r))
  let ZA := fun i => (Factor.ofRows γ (-((a i * c i : ℕ) : ℤ))
    (fun j : Fin (a i) => 2 * ((c i : ℤ) + (j : ℕ) + 1)) 0 0 :
      Factor k (Σ r, Fin (forwardColour h r)))
  let ZC := fun i => (Factor.ofRows γ 0
    (fun j : Fin (c i) => 2 * ((a i : ℤ) + (j : ℕ) + 1)) 0 0 :
      Factor k (Σ r, Fin (forwardColour h r)))
  have hzrow : ∀ {m : ℕ} (s : ℤ) (d : Fin m → ℤ), ∃ w, (Factor.ofRows γ s d
      (0 : Fin m → MvPolynomial (Σ r, Fin (forwardColour h r)) k) 0).IsMorphic
        MarkedWeb.varDegree γ w := fun s d =>
    ⟨_, Factor.isMorphic_ofRows (fun _ => isWeightedHomogeneous_zero k _ _)
      fun _ => isWeightedHomogeneous_zero k _ _⟩
  refine (sameTotal_perm (L' := ((List.finRange C.m).flatMap fun i =>
      [Factor.link n (-((a i * c i : ℕ) : ℤ)) (unionAlphabet n (ι ∘ x₁ i) (b i)) 0,
        Factor.link n 0 0 (unionAlphabet n (ι ∘ x₂ i) (b i))]) ++
      X₀.map (Factor.map · ι.toRingHom)) ?_ fun F hF => ?_).trans
    ((sameTotal_turnPairs a c hn x₁ x₂ hx₁ hx₂ (fun i => -((a i * c i : ℕ) : ℤ)) (fun _ => 0)
      X₀ hX₀).trans ?_)
  · have e : ∀ F : Factor k (Σ x, Fin (lab x)),
        (F.map P.toRingHom).map θ.toRingHom = F.map Φ.toRingHom := fun F => Factor.map_map F _ _
    have eZ : ∀ {σ τ : Type} (ψ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k),
        (Z σ).map ψ.toRingHom = Z τ := fun ψ => by
      simp only [Z, Factor.map_link]
      exact congrArg₂ (Factor.link n 0) (funext fun _ => map_zero ψ) (funext fun _ => map_zero ψ)
    simp only [G, X₀, List.map_map, List.map_append, List.map_replicate, Function.comp_def,
      show ((Z (Σ x, Fin (lab x))).map (pushHom k C.root hroot).toRingHom).map θ.toRingHom = Z σB
        from (e _).trans (eZ Φ), eZ ι]
    refine ((((List.Perm.refl _).append (C.split_perm.symm.map _)).append
      (C.merge_perm.symm.map _)).append_right _).trans ?_
    simp only [List.map_ofFn, Function.comp_def,
      show ∀ i, ((splitLink n k lab (C.split i)).map (pushHom k C.root hroot).toRingHom).map
        θ.toRingHom = _ from fun i => (e _).trans (hsplit i),
      show ∀ i, ((mergeLink n k lab (C.merge i)).map (pushHom k C.root hroot).toRingHom).map
        θ.toRingHom = _ from fun i => (e _).trans (hmerge i)]
    rw [show (stageCorners h lab).map (fun X => ((Factor.ofCrossing n X.1 X.2.1 X.2.2.1
      (χ X.1 X.2.1 X.2.2.1) X.2.2.2.1 X.2.2.2.2).map (pushHom k C.root hroot).toRingHom).map
        θ.toRingHom) = _ from
        (List.map_congr_left fun X _ => e _).trans ((List.map_map ..).symm.trans hcross)]
    simp only [List.map_map, Function.comp_def, List.ofFn_eq_map]
    rw [List.append_assoc (List.replicate A _)]
    refine ((List.perm_append_comm.append_right _).trans (List.Perm.of_eq
      (List.append_assoc _ _ _))).trans (List.Perm.append_right _ ?_)
    refine List.Perm.trans (List.Perm.of_eq ?_) (List.flatMap_append_perm _
      (fun i => [Factor.link n (-((a i * c i : ℕ) : ℤ)) (unionAlphabet n (ι ∘ x₁ i) (b i)) 0])
      fun i => [Factor.link n 0 0 (unionAlphabet n (ι ∘ x₂ i) (b i))])
    rw [List.map_eq_flatMap, List.map_eq_flatMap]
    rfl
  · obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.1 hF
    obtain ⟨F₁, hF₁, rfl⟩ := List.mem_map.1 hF₀
    obtain ⟨w, hw⟩ := hG F₁ hF₁
    exact ⟨_, (hw.map (ψ := P.toRingHom)
      fun p j hp => isWeightedHomogeneous_pushHom C.root hroot hp).map (ψ := θ.toRingHom) hθd⟩
  -- the arcs
  refine (sameTotal_perm (L' := List.replicate A (Z _) ++
      ((List.finRange C.m).flatMap fun i => [ZA i, ZC i]) ++
      (((List.finRange C.m).map fun i => Factor.link n 0 (x₁ i) (x₂ i)) ++
        C.forwardCorners.map fun X => Factor.ofCrossing n X.1 X.2.1 X.2.2.1
          (χ X.1 X.2.1 X.2.2.1) X.2.2.2.1 X.2.2.2.2)) ?_ fun F hF => ?_).trans
    ((sameTotal_forall₂ ?_).2)
  · simp only [add_zero]
    refine List.Perm.trans ?_ ((((List.flatMap_append_perm (List.finRange C.m)
      (fun i => [Factor.link n 0 (x₁ i) (x₂ i)]) fun i => [ZA i, ZC i]).symm).append_right
        X₀).trans ?_)
    · exact List.Perm.refl _
    simp only [← List.map_eq_flatMap, X₀, List.append_assoc]
    refine List.Perm.trans ?_ (List.perm_append_comm_assoc _ _ _)
    exact (List.perm_append_comm_assoc _ _ _).trans
      ((List.perm_append_comm_assoc _ _ _).append_left _)
  · rcases List.mem_append.1 hF with hF | hF
    · obtain ⟨i, -, hF⟩ := List.mem_flatMap.1 hF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl
      · exact ⟨_, Factor.isMorphic_link (hx₁ i) (hx₂ i)⟩
      · exact hzrow _ _
      · exact hzrow _ _
    · exact hX₀ F hF
  · refine List.rel_append (List.forall₂_same.2 fun F _ => Factor.Renames.refl F) ?_
    refine List.rel_append ?_ (List.forall₂_same.2 fun F _ => Factor.Renames.refl F)
    rw [List.ofFn_eq_map, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun i _ => ?_
    have hren := renames_arc (k := k) n (AlgHom.id k _) (c := forwardColour h (C.start i))
      ![C.start i, C.stop i] fun b => by
        fin_cases b
        · rfl
        · exact (C.forwardColour_stop i).symm
    rw [show (AlgHom.id k (MvPolynomial (Σ r, Fin (forwardColour h r)) k)).toRingHom =
      RingHom.id _ from rfl, Factor.map_id] at hren
    have e₁ : ∀ hφ, endAlphabet (k := k) (col := fun _ : Fin 2 => a i)
        ![C.start i, C.stop i] hφ (AlgHom.id k _) (0 : Fin 2) = x₁ i := fun hφ =>
      funext fun j => by simp [endAlphabet, boundaryAt, x₁, markAlphabet]
    have e₂ : ∀ hφ, endAlphabet (k := k) (col := fun _ : Fin 2 => a i)
        ![C.start i, C.stop i] hφ (AlgHom.id k _) (1 : Fin 2) = x₂ i := fun hφ =>
      funext fun j => by simp [endAlphabet, boundaryAt, x₂, markAlphabet]
    rw [e₁, e₂] at hren
    exact hren

end FoamCat

end
