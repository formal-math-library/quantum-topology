/-
Endomorphisms in the disc of a third move that are integers or vanish.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.GradedParts
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdColours
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdLabels

/-!
# Endomorphisms in the disc of a third move

An endomorphism of a corner of a third move, made of the same pieces in the disc whatever lies
outside, is known from the diagram with the mirrored crossings outside.  So if its degree is zero it
is an integer, and if its degree is two it is zero as soon as it vanishes where certain pigments
meet at the rim.

* `FoamCat.exists_integer`: **one integer for all diagrams.**
* `FoamCat.eq_zero_of_first`, `FoamCat.eq_zero_of_second`, `FoamCat.eq_zero_of_plain`: **degree
  two**, with one thick edge or none.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.Witness GlFoam.BraidCorner
open FloerLinks FloerLinks.ThirdMove FloerLinks.Sweep FloerLinks.Locality
open KhovanovStudies.LasagnaBraid

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-- The pigments on the strands are those at their ends. -/
theorem strands_eq_joint {P : Placed} {x : Coloured N P.E} {v : ℝ × ℝ → Fin N}
    (h : pigments x = jointPigments x.1 v) (n : Fin 13) :
    v (intPoint (links.getD n (0, 0)).1) = strands x n ∧
      v (intPoint (links.getD n (0, 0)).2) = strands x n := by
  obtain ⟨e, he, -, ht, hh⟩ := exists_link P.inside P.fits n
  have hv := (fitsJoints P.uncoloured h).plain e he
  have key := pigments_link x ht
  rw [h] at key
  rw [← ht, ← hh, hv, and_self]
  simpa [jointPigments, pieceJoints, he] using key

variable {x : BraidCorner} {n : ℤ}
  {g : ∀ (P : Placed) o, PlacedSpace P N true o x →ₗ[SymPoly N ℤ] PlacedSpace P N true o x}

/-- Endomorphisms of a corner move the degree of foams by the same amount. -/
theorem IsGradedPart.mem_part (hg : IsGradedPart true true n g) (P : Placed) (o : Fin P.m → Fin 2) :
    ∀ j, ∀ v ∈ StateSpace.part N ℤ (P.E.resolution (placedState P true o x)) j,
      g P o v ∈ StateSpace.part N ℤ (P.E.resolution (placedState P true o x)) (j + n) :=
  fun j v hv => by
    have k := hg.2 P o (j + P.E.stateShift N (placedState P true o x)) v (by
      show v ∈ StateSpace.part N ℤ _ (_ + _ - _)
      rwa [add_sub_cancel_right])
    change _ ∈ StateSpace.part N ℤ _ (_ + _ + _ - _) at k
    rwa [add_right_comm, add_sub_cancel_right] at k

/-- Endomorphisms of a rigid corner that are made of pieces in the disc are diagonal. -/
theorem IsGradedPart.eq_of_mapEntries_ne_zero (hg : IsGradedPart true true n g) (hx : IsRigid x)
    {P : Placed} {o : Fin P.m → Fin 2} {γ δ} (h : mapEntries (g P o) γ δ ≠ 0) : γ = δ :=
  hx.eq_of_outside (keepsOutside hg.1 P o γ δ h)

/-- **Endomorphisms of degree zero** of a rigid corner are integers, which do not depend on what
lies outside. -/
theorem exists_integer (hx : IsRigid x) (hg : IsGradedPart true true 0 g) :
    ∃ z : ℤ, ∀ P o, g P o = z • LinearMap.id := by
  classical
  obtain ⟨z, hz⟩ := exists_int_of_diagonal (fun γ γ' h => hg.eq_of_mapEntries_ne_zero hx h)
    fun j v hv => by simpa using hg.mem_part crossedPlaced (mirrorChoice x) j v hv
  have hid : HasTerms fun P o => (LinearMap.id : PlacedSpace P N true o x →ₗ[SymPoly N ℤ] _) :=
    hasTerms_id hg.1.1
  have one : ∀ P o γ, mapEntries
      (LinearMap.id : PlacedSpace P N true o x →ₗ[SymPoly N ℤ] _) γ γ = 1 := fun P o γ => by
    rw [mapEntries_id, Matrix.one_apply_eq]
  have out : ∀ {P : Placed} {o : Fin P.m → Fin 2}
      (γ : {γ // γ ∈ (P.E.resolution (placedState P true o x)).colourings N}),
      SameOuterColours disc γ.1 γ.1 := fun γ =>
    sameOuterColours_of_mapEntries_ne_zero hid (by rw [one]; exact one_ne_zero)
  refine ⟨z, fun P o => mapEntries_injective fun γ δ => ?_⟩
  rw [mapEntries_zsmul, Matrix.smul_apply]
  by_cases hne : γ = δ
  · subst hne
    obtain ⟨γ', hγ⟩ := exists_crossed_copy (Fin.pos (cornerStrands γ 0)) γ
    obtain ⟨κ, hκ⟩ := exists_placed_ratio (out γ') (out γ) hγ.symm hγ.symm
    have e := hκ _ hid
    rw [one, one, mul_one] at e
    rw [hκ _ hg.1, ← e, one_mul, hz, mapEntries_zsmul, Matrix.smul_apply, one, one]
  · rw [mapEntries_id, Matrix.one_apply_ne hne]
    exact (by_contra fun h => hne (hg.eq_of_mapEntries_ne_zero hx h)).trans (zsmul_zero z).symm

/-- An endomorphism of degree two of a rigid corner vanishes if it has no entries where pigments
meet at the rim. -/
theorem eq_zero_of_rim (hx : IsRigid x) (hg : IsGradedPart true true 2 g)
    (h : ∀ (P : Placed) o γ δ v, pigments (⟨_, γ⟩ : Coloured N P.E) =
      jointPigments (placedState P true o x) v → MeetsAtRim v x → mapEntries (g P o) γ δ = 0)
    (P : Placed) (o : Fin P.m → Fin 2) : g P o = 0 := by
  refine mapEntries_injective fun γ δ => ?_
  have hN := Fin.pos (cornerStrands γ 0)
  obtain ⟨γ', hγ⟩ := exists_crossed_copy hN γ
  rw [mapEntries_eq_zero_of_copy hg.1 hγ (mapEntries_eq_zero_of_rim hN
    (fun γ γ' h => hg.eq_of_mapEntries_ne_zero hx h) (hg.mem_part _ _) (fun γ => h _ _ γ γ) γ'),
    mapEntries_zero]
  rfl

/-- **One thick edge at the first crossing:** an endomorphism of degree two vanishes if it has no
entries where the second and the third pigment agree, below or above. -/
theorem eq_zero_of_first
    {g : ∀ (P : Placed) o, PlacedSpace P N true o .a →ₗ[SymPoly N ℤ] PlacedSpace P N true o .a}
    (hg : IsGradedPart true true 2 g) (h : ∀ (P : Placed) o γ δ, mapEntries (g P o) γ δ ≠ 0 →
      cornerStrands γ 1 ≠ cornerStrands γ 2 ∧ cornerStrands γ 8 ≠ cornerStrands γ 9) (P : Placed)
    (o : Fin P.m → Fin 2) : g P o = 0 :=
  eq_zero_of_rim (.inr rfl) hg (fun P o γ δ v e hv => by_contra fun hne => by
    obtain ⟨h₁, h₂⟩ := h P o γ δ hne
    have k := strands_eq_joint e
    exact hv.elim (fun q => h₁ ((k 1).1.symm.trans (q.trans (k 2).1)))
      fun q => h₂ ((k 8).2.symm.trans (q.trans (k 9).2))) P o

/-- **One thick edge at the second crossing:** an endomorphism of degree two vanishes if it has no
entries where the first and the second pigment agree, below or above. -/
theorem eq_zero_of_second
    {g : ∀ (P : Placed) o, PlacedSpace P N true o .b →ₗ[SymPoly N ℤ] PlacedSpace P N true o .b}
    (hg : IsGradedPart true true 2 g) (h : ∀ (P : Placed) o γ δ, mapEntries (g P o) γ δ ≠ 0 →
      cornerStrands γ 0 ≠ cornerStrands γ 1 ∧ cornerStrands γ 7 ≠ cornerStrands γ 8) (P : Placed)
    (o : Fin P.m → Fin 2) : g P o = 0 :=
  eq_zero_of_rim (.inr rfl) hg (fun P o γ δ v e hv => by_contra fun hne => by
    obtain ⟨h₁, h₂⟩ := h P o γ δ hne
    have k := strands_eq_joint e
    exact hv.elim (fun q => h₁ ((k 0).1.symm.trans (q.trans (k 1).1)))
      fun q => h₂ ((k 7).2.symm.trans (q.trans (k 8).2))) P o

/-- **No thick edge:** an endomorphism of degree two vanishes if it has no entries where the second
pigment agrees with another. -/
theorem eq_zero_of_plain
    {g : ∀ (P : Placed) o,
      PlacedSpace P N true o .none →ₗ[SymPoly N ℤ] PlacedSpace P N true o .none}
    (hg : IsGradedPart true true 2 g) (h : ∀ (P : Placed) o γ δ, mapEntries (g P o) γ δ ≠ 0 →
      cornerStrands γ 0 ≠ cornerStrands γ 1 ∧ cornerStrands γ 1 ≠ cornerStrands γ 2) (P : Placed)
    (o : Fin P.m → Fin 2) : g P o = 0 :=
  eq_zero_of_rim (.inr rfl) hg (fun P o γ δ v e hv => by_contra fun hne => by
    obtain ⟨h₁, h₂⟩ := h P o γ δ hne
    have k := strands_eq_joint e
    exact hv.elim (fun q => h₁ ((k 0).1.symm.trans (q.trans (k 1).1)))
      fun q => h₂ ((k 1).1.symm.trans (q.trans (k 2).1))) P o

end FoamCat

end
