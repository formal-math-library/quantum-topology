/-
Products of divided powers on the factorization side.
-/
import Canon.Lemmas.FoamCategories.Invariance.BlockRetracts
import Canon.Lemmas.KacMoody.DividedPowerClasses
import Canon.Lemmas.KacMoody.DividedPowerIdempotent

/-!
# Divided powers give thick webs

Retracts of foams compose along the composition of webs, so the idempotent of a product of
divided powers splits through the thick rungs of its factors written one after the other.

* `FoamCat.HasRetractOfDeg.hcomp_data`, `FoamCat.HasRetractOfDeg.hcomp`: retracts compose, their
  degrees add.
* `FoamCat.HasRetractOfDeg.seqIdem_append`: **products of divided powers**.
-/

universe u

noncomputable section

namespace FoamCat

open PresentedBicategory KacMoody FoamHomogeneous

namespace HasRetractOfDeg

section Compose

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The foams of two retracts composed along the composition of webs split the composed
idempotent. -/
theorem hcomp_data {o o' : Option (List ℕ)} {T W T' W' : List WebStep}
    {e e' u v u' v' : FoamCell k} (hu : u ∈ foamCells k n o W T) (hv : v ∈ foamCells k n o T W)
    (h₁ : FoamEq k n o W W (u * v) 1) (h₂ : FoamEq k n o T T (v * u) e)
    (hu' : u' ∈ foamCells k n o' W' T') (hv' : v' ∈ foamCells k n o' T' W')
    (h₁' : FoamEq k n o' W' W' (u' * v') 1) (h₂' : FoamEq k n o' T' T' (v' * u') e')
    (hT : wordAct (webAct n) T o = o') (hW : wordAct (webAct n) W o = o') :
    whisk k [] W u' * whisk k T' [] u ∈ foamCells k n o (W' ++ W) (T' ++ T) ∧
      whisk k T' [] v * whisk k [] W v' ∈ foamCells k n o (T' ++ T) (W' ++ W) ∧
      FoamEq k n o (W' ++ W) (W' ++ W)
        (whisk k [] W u' * whisk k T' [] u * (whisk k T' [] v * whisk k [] W v')) 1 ∧
      FoamEq k n o (T' ++ T) (T' ++ T)
        (whisk k T' [] v * whisk k [] W v' * (whisk k [] W u' * whisk k T' [] u))
        (whisk k [] T e' * whisk k T' [] e) := by
  have mu : whisk k T' [] u ∈ foamCells k n o (T' ++ W) (T' ++ T) :=
    whisk_mem T' [] hu rfl (by simp) (by simp)
  have mv : whisk k T' [] v ∈ foamCells k n o (T' ++ T) (T' ++ W) :=
    whisk_mem T' [] hv rfl (by simp) (by simp)
  have mu' : whisk k [] W u' ∈ foamCells k n o (W' ++ W) (T' ++ W) :=
    whisk_mem [] W hu' hW (by simp) (by simp)
  have mv' : whisk k [] W v' ∈ foamCells k n o (T' ++ W) (W' ++ W) :=
    whisk_mem [] W hv' hW (by simp) (by simp)
  have he' : e' ∈ foamCells k n o' T' T' := h₂'.mem_cells (mul_mem_cells hv' hu')
  have me' : whisk k [] T e' ∈ foamCells k n o (T' ++ T) (T' ++ T) :=
    whisk_mem [] T he' hT (by simp) (by simp)
  refine ⟨mul_mem_cells mu' mu, mul_mem_cells mv mv', ?_, ?_⟩
  · have e₁ : FoamEq k n o (T' ++ W) (T' ++ W) (whisk k T' [] u * whisk k T' [] v) 1 := by
      simpa using h₁.whisk (X := T' ++ W) (Y := T' ++ W) T' [] rfl (by simp) (by simp)
    have e₁' : FoamEq k n o (W' ++ W) (W' ++ W) (whisk k [] W u' * whisk k [] W v') 1 := by
      simpa using h₁'.whisk (X := W' ++ W) (Y := W' ++ W) [] W hW (by simp) (by simp)
    have e₂ := FoamEq.mul_left mu' (e₁.mul_right mv')
    rw [one_mul] at e₂
    exact ((FoamEq.of_eq (by simp only [mul_assoc])).trans e₂).trans e₁'
  · have e₂' : FoamEq k n o (T' ++ W) (T' ++ W) (whisk k [] W v' * whisk k [] W u')
        (whisk k [] W e') := by
      simpa using h₂'.whisk (X := T' ++ W) (Y := T' ++ W) [] W hW (by simp) (by simp)
    have e₂ : FoamEq k n o (T' ++ T) (T' ++ T) (whisk k T' [] v * whisk k T' [] u)
        (whisk k T' [] e) := by
      simpa using h₂.whisk (X := T' ++ T) (Y := T' ++ T) T' [] rfl (by simp) (by simp)
    have ex : FoamEq k n o (T' ++ T) (T' ++ W) (whisk k [] T e' * whisk k T' [] v)
        (whisk k T' [] v * whisk k [] W e') := FoamEq.exchange hv hT he'
    refine (FoamEq.of_eq (by simp only [mul_assoc])).trans
      ((FoamEq.mul_left mv (e₂'.mul_right mu)).trans ?_)
    refine (FoamEq.of_eq (mul_assoc _ _ _).symm).trans ((ex.symm.mul_right mu).trans ?_)
    exact (FoamEq.of_eq (mul_assoc _ _ _)).trans (FoamEq.mul_left me' e₂)

/-- **Retracts compose** along the composition of webs. -/
theorem hcomp {o o' : Option (List ℕ)} {T W T' W' : List WebStep} {e e' : FoamCell k}
    {d d' : ℤ} (h : HasRetractOfDeg k n o T W e d) (h' : HasRetractOfDeg k n o' T' W' e' d')
    (hT : wordAct (webAct n) T o = o') (hW : wordAct (webAct n) W o = o') :
    HasRetractOfDeg k n o (T' ++ T) (W' ++ W) (whisk k [] T e' * whisk k T' [] e) (d + d') := by
  obtain ⟨u, v, hu, hv, du, dv, h₁, h₂⟩ := h
  obtain ⟨u', v', hu', hv', du', dv', h₁', h₂'⟩ := h'
  obtain ⟨hU, hV, key⟩ := hcomp_data hu hv h₁ h₂ hu' hv' h₁' h₂' hT hW
  exact ⟨_, _, hU, hV,
    of_eq (isDeg_mul (isDeg_whisk _ _ du') (isDeg_whisk _ _ du)) (by ring),
    isDeg_mul (isDeg_whisk _ _ dv) (isDeg_whisk _ _ dv'), key⟩

variable {m : ℕ}

/-- **The idempotent of a product of divided powers splits** through the webs of the factors,
written one after the other. -/
theorem seqIdem_append {lam : Fin m → ℤ} {w w' : List (ℤˣ × Fin (m - 1) × ℕ)}
    {W W' : List WebStep} {d d' : ℤ} (hw : WordBounded n (plainWord w') lam)
    (h' : HasRetractOfDeg k n (weightLabels n lam) (rungWord n (plainWord w') lam) W'
      (diagramFoam n k lam (seqIdem k (glRoot m) lam w' [])) d')
    (h : HasRetractOfDeg k n (weightLabels n (wordAct (act (glRoot m)) (plainWord w') lam))
      (rungWord n (plainWord w) (wordAct (act (glRoot m)) (plainWord w') lam)) W
      (diagramFoam n k (wordAct (act (glRoot m)) (plainWord w') lam)
        (seqIdem k (glRoot m) (wordAct (act (glRoot m)) (plainWord w') lam) w [])) d)
    (hW' : wordAct (webAct n) W' (weightLabels n lam) =
      weightLabels n (wordAct (act (glRoot m)) (plainWord w') lam)) :
    HasRetractOfDeg k n (weightLabels n lam) (rungWord n (plainWord (w ++ w')) lam) (W ++ W')
      (diagramFoam n k lam (seqIdem k (glRoot m) lam (w ++ w') [])) (d' + d) := by
  have key := h'.hcomp h (wordAct_rungWord_of_bounded hw) hW'
  have e₁ : (seqIdem k (glRoot m) lam w' (plainWord w) : GlCell k m) =
      whisk k (plainWord w) [] (seqIdem k (glRoot m) lam w' []) := by
    rw [whisk_seqIdem, List.append_nil]
  rw [plainWord_append, rungWord_append, KacMoody.seqIdem_append, List.nil_append, e₁, map_mul,
    diagramFoam_whisk hw (by simpa using seqIdem_mem_cells (k := k) (α := glRoot m) _ w []),
    diagramFoam_whisk (q := []) hw.source
      (by simpa using seqIdem_mem_cells (k := k) (α := glRoot m) lam w' [])]
  simpa [rungWord] using key

end Compose

end HasRetractOfDeg

end FoamCat

end
