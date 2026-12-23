/-
The retraction of the complex of three crossings onto its small part.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveStandard

/-!
# The retraction of three crossings

The cube of a braid-like third move contracts to a smaller one and comes back.  The composite is a
natural map that is homotopic to the identity, with components made of the maps of the cube.

* `FurtherTheory.ThirdMoveUnique.retractEntry`: the components.
* `FurtherTheory.ThirdMoveUnique.isEquivalencePair_retract`: it is its own inverse up to homotopy.
-/

open GlFoam GlFoam.BraidCorner GlFoam.DrawnDiagram GlFoam.BraidModel FoamCat
open FloerLinks.ThirdMove

namespace FurtherTheory.ThirdMoveUnique

section Entries

variable {R : Type} [CommRing R] {S : BraidCorner → Type}
  [∀ x, AddCommGroup (S x)] [∀ x, Module R (S x)]

/-- The components of the map of a cube to its small form and back. -/
def retractEntry
    (K : BraidCube R (S .abc) (S .ab) (S .ac) (S .bc) (S .a) (S .b) (S .c) (S .none)) :
    ∀ x y, S x →ₗ[R] S y
  | .abc, .abc => K.topPart
  | .ab, .ab => LinearMap.id
  | .ac, .ab => K.abcC ∘ₗ K.H
  | .ab, .ac => -(K.G ∘ₗ K.abB)
  | .ac, .ac => -(K.G ∘ₗ K.abB ∘ₗ K.abcC ∘ₗ K.H)
  | .bc, .bc => LinearMap.id
  | .ac, .bc => K.abcA ∘ₗ K.H
  | .b, .b => LinearMap.id
  | .c, .c => LinearMap.id
  | .a, .c => K.acA ∘ₗ K.G
  | .none, .none => LinearMap.id
  | _, _ => 0

/-- The components of the identity. -/
def idEntry (x y : BraidCorner) : S x →ₗ[R] S y :=
  if h : x = y then (LinearEquiv.cast h).toLinearMap else 0

/-- The map with these components is the identity. -/
theorem crossMap_idEntry (v : ∀ x, S x) : crossMap (idEntry (R := R)) v = v := by
  funext y
  rw [crossMap_apply, Finset.sum_eq_single y (fun x _ hx => by simp [idEntry, hx]) (by simp)]
  simp [idEntry]

end Entries

section Cube

variable {k R : Type} [CommRing k] [CommRing R] {O : Type} {M : O → BraidCorner → Type}
  [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)] [∀ o l, Module k (M o l)]
  {F : StateFamily k R M} {step : ∀ o o' l, M o l →ₗ[R] M o' l}
  {K : ∀ o, BraidCube.Over R M o}

/-- The retraction is the way to the small cube and back. -/
theorem toWhole_retract (o : O) (x : ∀ l, M o l) :
    toWhole (R := R) o (crossMap (retractEntry (K o)) x) =
      (K o).expand ((K o).contract (toWhole (R := R) o x)) := by
  simp [toWhole, BraidCube.expand, BraidCube.contract, crossMap_apply, DrawnDiagram.sum_corner,
    retractEntry, (K o).topPart_topPart, add_comm]

/-- **The retraction is homotopic to the identity**, by natural homotopies. -/
theorem isEquivalencePair_retract (hK : BraidCube.IsNatural F step K)
    (hB : IsNaturalPart F F step step fun o => (K o).abcB) :
    IsEquivalencePair F F (fun o => crossMap (retractEntry (K o))) fun _ => crossMap idEntry := by
  obtain ⟨⟨kA, kC, kB, kac⟩, kG, kH⟩ := hK.steps, hK.split
  have hu : ∀ o x, toWhole (R := R) o (crossMap (splitEntry (K o)) x) =
      -(K o).homotopy (toWhole (R := R) o x) := fun o x => by
    simp [toWhole, BraidCube.homotopy, crossMap_apply, DrawnDiagram.sum_corner, splitEntry]
  have hid : ∀ l, IsNaturalPart (l := l) (l' := l) F F step step fun o => LinearMap.id := fun l =>
    ⟨fun o j v hv => hv, fun o o' v => rfl⟩
  have htop : IsNaturalPart F F step step fun o => (K o).topPart :=
    ⟨fun o j v hv => sub_mem hv ((kH.comp hB).1 o j v hv), fun o o' v => by
      have := (kH.comp hB).2 o o' v
      simp only [BraidCube.topPart, LinearMap.sub_apply, LinearMap.id_apply, map_sub] at this ⊢
      rw [this]⟩
  have hhom : ∀ o x, crossMap (retractEntry (K o)) x =
      x + F.diff o (crossMap (splitEntry (K o)) x) +
        crossMap (splitEntry (K o)) (F.diff o x) := fun o x => by
    apply (toWhole (R := R) o).injective
    rw [map_add, map_add, toWhole_retract, (K o).expand_contract, hK.diff_eq, hu, hu, hK.diff_eq,
      map_neg]
    abel
  refine ⟨isNaturalMap_crossMap hK.step_apply hK.step_apply fun x y => ?_,
    isNaturalMap_crossMap hK.step_apply hK.step_apply fun x y => ?_, fun o x => ?_, fun o x => ?_,
    ⟨fun o => crossMap (splitEntry (K o)), isNaturalMap_splitEntry hK, fun o x => ?_⟩,
    fun o => crossMap (splitEntry (K o)), isNaturalMap_splitEntry hK, fun o x => ?_⟩
  · cases x <;> cases y <;>
      first
      | exact .inl fun _ => rfl
      | exact .inr ⟨by simp only [hK.deg_eq]; rfl, by
          first
          | exact htop
          | exact hid _
          | exact kC.comp kH
          | exact kA.comp kH
          | exact isNaturalPart_neg (kG.comp kB)
          | exact isNaturalPart_neg (kG.comp (kB.comp (kC.comp kH)))
          | exact kac.comp kG⟩
  · by_cases hxy : x = y
    · subst hxy
      exact .inr ⟨(add_zero _).symm, fun o j v hv => by simpa [idEntry] using hv,
        fun o o' v => by simp [idEntry]⟩
    · exact .inl fun _ => dif_neg hxy
  · apply (toWhole (R := R) o).injective
    rw [toWhole_retract, hK.diff_eq, hK.diff_eq, toWhole_retract, (K o).contract_total,
      (K o).total_expand]
  · rw [crossMap_idEntry, crossMap_idEntry]
  · rw [crossMap_idEntry, hhom]
  · rw [crossMap_idEntry, hhom]

end Cube

section Placed

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-- The components of the retraction of the lower three crossings of a placed diagram. -/
noncomputable abbrev placedEntry (N : ℕ) (P : Placed) (o : Fin P.m → Fin 2) (x y : BraidCorner) :
    CornerSpace P.uncoloured P.split (braidThree true) N ℤ o x →ₗ[SymPoly N ℤ]
      CornerSpace P.uncoloured P.split (braidThree true) N ℤ o y :=
  retractEntry (S := fun x => CornerSpace P.uncoloured P.split (braidThree true) N ℤ o x)
    ((P.splitting N true).cube o) x y

set_option maxHeartbeats 4000000 in
/-- **The components are pieces in the disc**, one list for all placed diagrams. -/
theorem hasTerms_placedEntry (x y : BraidCorner) :
    HasTerms fun P o => placedEntry N P o x y := by
  have kA : HasTerms fun P o => ((P.splitting N true).cube o).abcA :=
    hasTerms_cubeMap true (show BraidCorner.IsDrop 0 .abc .bc by decide)
  have kB : HasTerms fun P o => ((P.splitting N true).cube o).abcB :=
    hasTerms_cubeMap true (show BraidCorner.IsDrop 1 .abc .ac by decide)
  have kC : HasTerms fun P o => ((P.splitting N true).cube o).abcC :=
    hasTerms_cubeMap true (show BraidCorner.IsDrop 2 .abc .ab by decide)
  have kb : HasTerms fun P o => ((P.splitting N true).cube o).abB :=
    hasTerms_cubeMap true (show BraidCorner.IsDrop 1 .ab .a by decide)
  have kac : HasTerms fun P o => ((P.splitting N true).cube o).acA :=
    hasTerms_cubeMap true (show BraidCorner.IsDrop 0 .ac .c by decide)
  obtain ⟨kG, kH⟩ := hasTerms_cubeSplitting (N := N) true
  have one : ∀ x, HasTerms fun P o => (LinearMap.id :
      CornerSpace P.uncoloured P.split (braidThree true) N ℤ o x →ₗ[SymPoly N ℤ] _) := fun x =>
    hasTerms_id (isPlacedWeb_corner true x)
  cases x <;> cases y <;> dsimp only [placedEntry, retractEntry]
  case abc.abc => exact (one _).sub (kH.comp kB)
  case ac.ab => exact kC.comp kH
  case ab.ac => exact (kG.comp kb).neg
  case ac.ac => exact (kG.comp (kb.comp (kC.comp kH))).neg
  case ac.bc => exact kA.comp kH
  case a.c => exact kac.comp kG
  case ab.ab | bc.bc | b.b | c.c | none.none => exact one _
  all_goals exact hasTerms_zero (isPlacedWeb_corner true _) (isPlacedWeb_corner true _)

end Placed

end FurtherTheory.ThirdMoveUnique
