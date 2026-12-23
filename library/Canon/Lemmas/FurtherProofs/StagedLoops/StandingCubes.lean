/-
Maps of the cubes of a third move that keep the crossing of the standing strands.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveMatched
import Canon.Lemmas.FloerLinks.Sweep.ThirdStep

/-!
# The crossing of the standing strands in a placed third move

In both cubes of a placed third move the turn at the middle corner is an isomorphism, so the maps
of their matching may be corrected in either direction.  With one direction corrected, both maps
of the move keep the crossing of the two strands that the moving one passes: for a strand passing
over, that of the middle with the bottom arc, and for one passing under, that of the top with the
middle arc.  The components of all these maps are pieces in the disc.

## Main definitions and results

* `FloerLinks.StagedLoops.cornerTurn`: the turn of a cube as an isomorphism.
* `FloerLinks.StagedLoops.exists_standingPair`: the pairs of maps.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidModel FoamCat
open FloerLinks.ThirdMove FloerLinks.Sweep

noncomputable section

namespace FloerLinks.StagedLoops

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

section Families

variable {k R : Type} [CommRing k] [CommRing R] {O : Type} {M M' : O → BraidCorner → Type}
  [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)] [∀ o l, Module k (M o l)]
  [∀ o l, AddCommGroup (M' o l)] [∀ o l, Module R (M' o l)] [∀ o l, Module k (M' o l)]
  {F : StateFamily k R M} {F' : StateFamily k R M'}
  {step : ∀ o o' l, M o l →ₗ[R] M o' l} {step' : ∀ o o' l, M' o l →ₗ[R] M' o' l}
  {K : ∀ o, BraidCube.Over R M o} {L : ∀ o, BraidCube.Over R M' o}

/-- A natural matching read backwards is natural. -/
theorem isNatural_matchSymm {m : ∀ o, BraidCube.Match (K o) (L o)}
    (hm : BraidCube.Match.IsNatural F F' step step' m) :
    BraidCube.Match.IsNatural F' F step' step fun o => matchSymm (m o) := by
  obtain ⟨⟨mt, mt'⟩, ⟨mab, mbc⟩, ⟨mb, mc, mn⟩, pab, pbc, pb, pc, pn⟩ :=
    And.intro hm.top (And.intro hm.pairs (And.intro hm.singles hm.symm_part))
  exact {
    top := ⟨mt', mt⟩
    pairs := ⟨mbc.symm pbc, mab.symm pab⟩
    singles := ⟨mc.symm pc, mb.symm pb, mn.symm pn⟩
    symm_part := ⟨fun o j y hy => mbc.1 o j y hy, fun o j y hy => mab.1 o j y hy,
      fun o j y hy => mc.1 o j y hy, fun o j y hy => mb.1 o j y hy,
      fun o j y hy => mn.1 o j y hy⟩ }

end Families

/-- The turn from the corner `{a}` to the corner `{c}` of a cube of a placed diagram. -/
def cornerTurn (P : Placed) (N : ℕ) (l : Bool) (o : Fin P.m → Fin 2) :
    CornerSpace P.uncoloured P.split (braidThree l) N ℤ o .a ≃ₗ[SymPoly N ℤ]
      CornerSpace P.uncoloured P.split (braidThree l) N ℤ o .c :=
  ((P.word.triangle l).turnBack N P.uncoloured (P.isPositive_three l)).equiv
    (isStepAt_drop (P.isPositive_three l) (show BraidCorner.IsDrop 2 .ac .a by decide))
    (isStepAt_drop (P.isPositive_three l) (show BraidCorner.IsDrop 0 .ac .c by decide))
    (isMiddleCorner_choice P.uncoloured P.split (braidThree l) o).first
    (isMiddleCorner_choice P.uncoloured P.split (braidThree l) o).second

/-- The turn is the step from the middle corner after its section. -/
theorem cornerTurn_apply (P : Placed) (N : ℕ) (l : Bool) (o : Fin P.m → Fin 2) (x) :
    cornerTurn P N l o x =
      ((P.splitting N l).cube o).acA (((P.splitting N l).cube o).G x) :=
  rfl

set_option maxRecDepth 4000 in
/-- The inverse of the turn is natural. -/
theorem isNaturalPart_cornerTurn_symm (P : Placed) (N : ℕ) (l : Bool) :
    BraidCorner.IsNaturalPart (cubeFamily P.uncoloured P.split (braidThree l) N ℤ)
      (cubeFamily P.uncoloured P.split (braidThree l) N ℤ)
      (cubeStep P.uncoloured P.split (braidThree l) N ℤ)
      (cubeStep P.uncoloured P.split (braidThree l) N ℤ)
      fun o => (cornerTurn P N l o).symm.toLinearMap := by
  have hK := (P.splitting N l).isNatural (strictMono_braidThree l)
  refine BraidCorner.IsNaturalPart.symm (e := fun o => cornerTurn P N l o) ?_ fun o j y hy =>
    ((P.word.triangle l).turnBack N P.uncoloured (P.isPositive_three l)).symm_mem_part _ _ _ _ hy
  exact hK.steps.2.2.2.comp hK.split.1

/-- **The turn and its inverse have terms.** -/
theorem hasTerms_cornerTurn (l : Bool) :
    HasTerms (fun P o => (cornerTurn P N l o).toLinearMap) ∧
      HasTerms fun P o => (cornerTurn P N l o).symm.toLinearMap := by
  obtain ⟨hs, hac, -⟩ := leads_middle l
  have hfirst : ∀ l, firstState l (cornerState l .a) = cornerState l .c := by decide +kernel
  exact hasTerms_turnEquiv (N := N) (l := l) hs (hac.symm ▸ isLocal_corner l .ac)
    (isLocal_corner l .a) ((hfirst l).symm ▸ isLocal_corner l .c)
    (fun P _ => isStepAt_drop (P.isPositive_three l) (show BraidCorner.IsDrop 2 .ac .a by decide))
    (fun P _ => isStepAt_drop (P.isPositive_three l) (show BraidCorner.IsDrop 0 .ac .c by decide))
    (fun P o => (isMiddleCorner_choice P.uncoloured P.split (braidThree l) o).first)
    fun P o => (isMiddleCorner_choice P.uncoloured P.split (braidThree l) o).second

set_option maxHeartbeats 1000000 in
-- every pair of corners of the two cubes is checked
/-- A corrected component is one of four or that of the matching. -/
theorem hasTerms_correctedEntry {l l' : Bool}
    {K : ∀ (P : Placed) (o : Fin P.m → Fin 2), BraidCube.Over (SymPoly N ℤ)
      (CornerSpace P.uncoloured P.split (braidThree l) N ℤ) o}
    {L : ∀ (P : Placed) (o : Fin P.m → Fin 2), BraidCube.Over (SymPoly N ℤ)
      (CornerSpace P.uncoloured P.split (braidThree l') N ℤ) o}
    {m : ∀ (P : Placed) o, BraidCube.Match (K P o) (L P o)}
    {ρ : ∀ (P : Placed) o, CornerSpace P.uncoloured P.split (braidThree l') N ℤ o .c
      →ₗ[SymPoly N ℤ] CornerSpace P.uncoloured P.split (braidThree l') N ℤ o .a}
    (hm : ∀ x y, HasTerms fun P o => matchEntry (S := fun x => CornerSpace P.uncoloured P.split
        (braidThree l) N ℤ o x) (S' := fun x => CornerSpace P.uncoloured P.split (braidThree l')
        N ℤ o x) (m P o) x y)
    (hρ : HasTerms ρ) (hb : HasTerms fun P o => (m P o).b.toLinearMap)
    (hA : HasTerms fun P o => (K P o).abA) (hG : HasTerms fun P o => (L P o).G)
    (x y : BraidCorner) :
    HasTerms fun P o => correctedEntry (S := fun x => CornerSpace P.uncoloured P.split
        (braidThree l) N ℤ o x) (S' := fun x => CornerSpace P.uncoloured P.split (braidThree l')
        N ℤ o x) (m P o) (ρ P o) x y := by
  have z : ∀ x y, HasTerms fun P o =>
      (0 : CornerSpace P.uncoloured P.split (braidThree l) N ℤ o x →ₗ[SymPoly N ℤ]
        CornerSpace P.uncoloured P.split (braidThree l') N ℤ o y) := fun x y =>
    hasTerms_zero (isPlacedWeb_corner l x) (isPlacedWeb_corner l' y)
  cases x <;> cases y <;> dsimp only [correctedEntry]
  case b.a => exact hρ.comp hb
  case b.c => exact z _ _
  case bc.ac => exact z _ _
  case ab.ac => exact (hG.comp (hρ.comp (hb.comp hA))).neg
  all_goals exact hm _ _

/-- Maps between the families of the cubes of placed diagrams, by their components. -/
abbrev PlacedEntries (N : ℕ) (l l' : Bool) : Type :=
  ∀ (P : Placed) (o : Fin P.m → Fin 2) x y,
    CornerSpace P.uncoloured P.split (braidThree l) N ℤ o x →ₗ[SymPoly N ℤ]
      CornerSpace P.uncoloured P.split (braidThree l') N ℤ o y

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
-- the families of both cubes are unfolded to be compared
/-- The corrected maps forwards and the maps back give an equivalence. -/
theorem isEquivalencePair_forward (P : Placed) (N : ℕ) :
    IsEquivalencePair (cubeFamily P.uncoloured P.split (braidThree true) N ℤ)
      (cubeFamily P.uncoloured P.split (braidThree false) N ℤ)
      (fun o => crossMap (correctedEntry (P.matched N o) (cornerTurn P N false o).symm.toLinearMap))
      fun o => crossMap (matchEntryBack (P.matched N o)) :=
  isEquivalencePair_corrected ((P.splitting N true).isNatural (strictMono_braidThree true))
    ((P.splitting N false).isNatural (strictMono_braidThree false)) (P.isNatural_matched N)
    (isNaturalPart_cornerTurn_symm P N false)
    (isNaturalPart_cubeMap N ℤ (P.isPositive_three true)
      (show BraidCorner.IsDrop 0 .ab .b by decide))
    (fun o u => (congrArg _ (cornerTurn_apply P N false o u).symm).trans
      ((cornerTurn P N false o).symm_apply_apply u))
    fun o w => (cornerTurn_apply P N false o _).symm.trans
      ((cornerTurn P N false o).apply_symm_apply w)

/-- The components back of a matching read backwards are its components. -/
theorem matchEntryBack_matchSymm {R : Type} [CommRing R] {S S' : BraidCorner → Type}
    [∀ x, AddCommGroup (S x)] [∀ x, Module R (S x)]
    [∀ x, AddCommGroup (S' x)] [∀ x, Module R (S' x)]
    {K : BraidCube R (S .abc) (S .ab) (S .ac) (S .bc) (S .a) (S .b) (S .c) (S .none)}
    {L : BraidCube R (S' .abc) (S' .ab) (S' .ac) (S' .bc) (S' .a) (S' .b) (S' .c) (S' .none)}
    (m : BraidCube.Match K L) : matchEntryBack (matchSymm m) = matchEntry m :=
  rfl

/-- The components of a matching read backwards are its components back. -/
theorem matchEntry_matchSymm {R : Type} [CommRing R] {S S' : BraidCorner → Type}
    [∀ x, AddCommGroup (S x)] [∀ x, Module R (S x)]
    [∀ x, AddCommGroup (S' x)] [∀ x, Module R (S' x)]
    {K : BraidCube R (S .abc) (S .ab) (S .ac) (S .bc) (S .a) (S .b) (S .c) (S .none)}
    {L : BraidCube R (S' .abc) (S' .ab) (S' .ac) (S' .bc) (S' .a) (S' .b) (S' .c) (S' .none)}
    (m : BraidCube.Match K L) : matchEntry (matchSymm m) = matchEntryBack m :=
  rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
-- the families of both cubes are unfolded to be compared
/-- The maps forwards and the corrected maps back give an equivalence. -/
theorem isEquivalencePair_backward (P : Placed) (N : ℕ) :
    IsEquivalencePair (cubeFamily P.uncoloured P.split (braidThree true) N ℤ)
      (cubeFamily P.uncoloured P.split (braidThree false) N ℤ)
      (fun o => crossMap (matchEntry (P.matched N o))) fun o => crossMap (correctedEntry
        (matchSymm (P.matched N o)) (cornerTurn P N true o).symm.toLinearMap) := by
  obtain ⟨hf, hg, cf, cg, hu, hv⟩ := isEquivalencePair_corrected
    ((P.splitting N false).isNatural (strictMono_braidThree false))
    ((P.splitting N true).isNatural (strictMono_braidThree true))
    (isNatural_matchSymm (P.isNatural_matched N)) (isNaturalPart_cornerTurn_symm P N true)
    (isNaturalPart_cubeMap N ℤ (P.isPositive_three false)
      (show BraidCorner.IsDrop 0 .ab .b by decide))
    (fun o u => (congrArg _ (cornerTurn_apply P N true o u).symm).trans
      ((cornerTurn P N true o).symm_apply_apply u))
    fun o w => (cornerTurn_apply P N true o _).symm.trans
      ((cornerTurn P N true o).apply_symm_apply w)
  simp only [matchEntryBack_matchSymm] at hg cg hu hv
  exact ⟨hg, hf, cg, cf, hv, hu⟩

/-- The identification of equal states read backwards. -/
theorem stateCast_symm {D : DrawnDiagram} {z z' : D.State} (h : z = z') :
    (stateCast N ℤ h).symm = stateCast N ℤ h.symm := by
  subst h
  rfl

/-- The corners without thick edges are one state, in either direction. -/
theorem exists_stateCast_none (P : Placed) (N : ℕ) (o : Fin P.m → Fin 2) :
    (∃ h, (PairTurns.none P.uncoloured P.split N ℤ o).toLinearMap =
        (stateCast N ℤ h).toLinearMap) ∧
      ∃ h, (PairTurns.none P.uncoloured P.split N ℤ o).symm.toLinearMap =
        (stateCast N ℤ h).toLinearMap := by
  unfold PairTurns.none
  exact ⟨⟨_, rfl⟩, _, congrArg LinearEquiv.toLinearMap (stateCast_symm _)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
-- the terms of all components of both cubes are assembled
/-- **Maps of a placed move that keep the crossing of the standing strands.**  Both identify the
corners without thick edges, and they send no corner without a thick edge at that crossing to one
with. -/
theorem exists_standingPair (N : ℕ) (top : Bool) :
    ∃ (e : PlacedEntries N true false) (e' : PlacedEntries N false true),
      (∀ x y, HasTerms fun P o => e P o x y) ∧ (∀ x y, HasTerms fun P o => e' P o x y) ∧
      ∀ P : Placed, IsEquivalencePair (cubeFamily P.uncoloured P.split (braidThree true) N ℤ)
          (cubeFamily P.uncoloured P.split (braidThree false) N ℤ) (fun o => crossMap (e P o))
          (fun o => crossMap (e' P o)) ∧
        ∀ o, ((∃ h, e P o .none .none = (stateCast N ℤ h).toLinearMap) ∧
            ∃ h, e' P o .none .none = (stateCast N ℤ h).toLinearMap) ∧
          (∀ x y, x.mask (if top then 2 else 0) = 0 → y.mask (if top then 0 else 2) = 1 →
            e P o x y = 0) ∧
          ∀ x y, x.mask (if top then 0 else 2) = 0 → y.mask (if top then 2 else 0) = 1 →
            e' P o x y = 0 := by
  obtain ⟨⟨hb, hb'⟩, hab, hab'⟩ := hasTerms_turned (N := N)
  obtain ⟨⟨hbc, hbc'⟩, ⟨hc, hc'⟩, hn, hn'⟩ := hasTerms_shared (N := N)
  have cube : ∀ l, (HasTerms fun P o => ((P.splitting N l).cube o).abcA) ∧
      (HasTerms fun P o => ((P.splitting N l).cube o).abcC) ∧
      (HasTerms fun P o => ((P.splitting N l).cube o).abB) ∧
      (HasTerms fun P o => ((P.splitting N l).cube o).acA) ∧
      HasTerms fun P o => ((P.splitting N l).cube o).abA := fun l =>
    ⟨hasTerms_cubeMap l (show BraidCorner.IsDrop 0 .abc .bc by decide),
      hasTerms_cubeMap l (show BraidCorner.IsDrop 2 .abc .ab by decide),
      hasTerms_cubeMap l (show BraidCorner.IsDrop 1 .ab .a by decide),
      hasTerms_cubeMap l (show BraidCorner.IsDrop 0 .ac .c by decide),
      hasTerms_cubeMap l (show BraidCorner.IsDrop 0 .ab .b by decide)⟩
  obtain ⟨tA, tC, tB, tac, taA⟩ := cube true
  obtain ⟨fA, fC, fB, fac, faA⟩ := cube false
  obtain ⟨tG, tH⟩ := hasTerms_cubeSplitting (N := N) true
  obtain ⟨fG, fH⟩ := hasTerms_cubeSplitting (N := N) false
  have F := hasTerms_crossEntry tA tC tac tG tH fB fG hasTerms_topMap.1 hab hbc hb hc hn
  have B := hasTerms_crossEntry fA fC fac fG fH tB tG hasTerms_topMap.2 hbc' hab' hc' hb' hn'
  cases top
  · refine ⟨fun P o => correctedEntry (P.matched N o) (cornerTurn P N false o).symm.toLinearMap,
      fun P o => matchEntryBack (P.matched N o), ?_, ?_,
      fun P => ⟨isEquivalencePair_forward P N, fun o => ⟨exists_stateCast_none P N o, ?_, ?_⟩⟩⟩
    · exact hasTerms_correctedEntry (m := fun P o => P.matched N o) F
        (hasTerms_cornerTurn false).2 hb taA fG
    · exact B
    · exact fun x y hx hy => correctedEntry_eq_zero_first _ _ hx hy
    · intro x y hx hy
      show matchEntryBack (P.matched N _) x y = 0
      rw [← matchEntry_matchSymm]
      exact matchEntry_eq_zero_last _ hx hy
  · refine ⟨fun P o => matchEntry (P.matched N o),
      fun P o => correctedEntry (matchSymm (P.matched N o))
        (cornerTurn P N true o).symm.toLinearMap, ?_, ?_,
      fun P => ⟨isEquivalencePair_backward P N, fun o => ⟨exists_stateCast_none P N o, ?_, ?_⟩⟩⟩
    · exact F
    · exact hasTerms_correctedEntry (m := fun P o => matchSymm (P.matched N o)) B
        (hasTerms_cornerTurn true).2 hc' faA tG
    · exact fun x y hx hy => matchEntry_eq_zero_last _ hx hy
    · exact fun x y hx hy => correctedEntry_eq_zero_first _ _ hx hy

end FloerLinks.StagedLoops
