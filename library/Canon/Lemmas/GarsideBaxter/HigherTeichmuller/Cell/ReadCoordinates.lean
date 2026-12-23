/-
The coordinates of a polygon of flags and a representation.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Frames
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.PositiveModel

/-!
# Reading a representation with a polygon of flags

A representation of the surface group together with a polygon of flags has coordinates: those of
the polygon with the images of the pairings, and the twist of the element of the first letter
between the eigenframes at the two marked vertices.  They are unchanged by translation.

## Main definitions and statements

* `GarsideBaxter.HigherTeichmuller.readCoord`, `twistElement`, `twistCoord`: the coordinates.
* `GarsideBaxter.HigherTeichmuller.readCoord_translate`, `twistCoord_translate`: invariance.
* `GarsideBaxter.HigherTeichmuller.devFrame_polygonSide_zero`,
  `GarsideBaxter.HigherTeichmuller.devFrame_polygonSide_halfTurn`: the two frames.
-/

open Matrix FockGoncharov GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {r m : ℕ}

/-- The coordinates of a polygon with the images of the pairings of its sides. -/
def readCoord (G : Fin (4 * r + 6) → RealFlag m) (ρ : CellGroup r →* PGL(m, ℝ)) : CellCoord r m :=
  polygonCoord G fun j => ρ (sidePairing j)

/-- The image of the first letter between the eigenframes of the two loops. -/
def twistElement (G : Fin (4 * r + 6) → RealFlag m) (ρ : CellGroup r →* PGL(m, ℝ)) : PGL(m, ℝ) :=
  eigenFrame (projFrame ![G (halfTurn r), G (halfTurn r + 1), G 0]) (ρ (halfLoop r))⁻¹ *
    ρ (PresentedGroup.of 0) *
    (eigenFrame (projFrame ![G 0, G 1, G 2]) (ρ (startLoop r))⁻¹)⁻¹

/-- The twist of a representation with a polygon of flags. -/
def twistCoord (G : Fin (4 * r + 6) → RealFlag m) (ρ : CellGroup r →* PGL(m, ℝ))
    (k : Fin (m - 1)) : ℝ :=
  Real.log (antiRatio (twistElement G ρ) ((k : ℕ) + 1))

variable {G G' : Fin (4 * r + 6) → RealFlag m} {ρ ρ' : CellGroup r →* PGL(m, ℝ)} {A : PGL(m, ℝ)}

/-- Translation does not change the coordinates of the polygon. -/
theorem readCoord_translate (hG : ∀ j, G' j = A • G j) (hρ : ∀ γ, ρ' γ = A * ρ γ * A⁻¹) :
    readCoord G' ρ' = readCoord G ρ := by
  have hf : ∀ q, faceFlags G' q = A • faceFlags G q := fun q => hG _
  have hjump : ∀ q, sideJump (fun j => ρ' (sidePairing j)) q =
      A * sideJump (fun j => ρ (sidePairing j)) q * A⁻¹ := fun q => by
    unfold sideJump
    rcases sideEdge q with ⟨d | j, _ | _⟩
    all_goals first | exact hρ _ | simp
  funext i
  rcases i with ⟨t, w⟩ | ⟨e, k⟩
  · simp only [readCoord, polygonCoord, Sum.elim_inl, hf]
    rw [vertexCoordinate_smul]
  · simp only [readCoord, polygonCoord, Sum.elim_inr]
    congr 1
    refine Eq.trans ?_ (edgeCoordinate_smul A _ _)
    congr 1
    funext i
    simp only [sideQuad, hf, hjump]
    fin_cases i <;> simp [_root_.mul_inv_rev, mul_smul]

/-- Translation does not change the twist. -/
theorem twistCoord_translate (hm : 0 < m) (hG : ∀ j, G' j = A • G j)
    (hρ : ∀ γ, ρ' γ = A * ρ γ * A⁻¹) (h0 : IsGenericTriple ![G 0, G 1, G 2])
    (hN : IsGenericTriple ![G (halfTurn r), G (halfTurn r + 1), G 0]) :
    twistCoord G' ρ' = twistCoord G ρ := by
  have e0 : (![G' 0, G' 1, G' 2] : Fin 3 → RealFlag m) = fun i => A • ![G 0, G 1, G 2] i := by
    funext i
    fin_cases i <;> exact hG _
  have eN : (![G' (halfTurn r), G' (halfTurn r + 1), G' 0] : Fin 3 → RealFlag m) =
      fun i => A • ![G (halfTurn r), G (halfTurn r + 1), G 0] i := by
    funext i
    fin_cases i <;> exact hG _
  have e : twistElement G' ρ' = twistElement G ρ := by
    simp only [twistElement]
    rw [e0, eN, projFrame_translate h0 A hm, projFrame_translate hN A hm, hρ, hρ, hρ,
      show (A * ρ (halfLoop r) * A⁻¹)⁻¹ = A * (ρ (halfLoop r))⁻¹ * A⁻¹ by group,
      show (A * ρ (startLoop r) * A⁻¹)⁻¹ = A * (ρ (startLoop r))⁻¹ * A⁻¹ by group,
      eigenFrame_translate, eigenFrame_translate]
    group
  funext k
  rw [twistCoord, twistCoord, e]

variable (x : CellCoord r m)

/-- The frame of a side sends its first flag to the standard one. -/
theorem devFrame_smul (hm : 0 < m) (q : CellFace r × Fin 3) :
    devFrame x q • devFlag x q = ((1 : GL (Fin m) ℝ) : RealFlag m) := by
  have h := (projFrame_smul_first ((isGenericTriple_cellTriple x q.1).rotate q.2) hm).1
  rw [add_zero] at h
  rw [devFrame, devFlag, mul_smul, smul_inv_smul]
  simpa [sideTriple] using h

/-- The frame of a side of the polygon sends its vertex to the standard flag. -/
theorem devFrame_polygonSide_smul (hm : 0 < m) (j : Fin (4 * r + 6)) :
    devFrame x (polygonSide j) • vertexFlag x j = ((1 : GL (Fin m) ℝ) : RealFlag m) :=
  devFrame_smul x hm _

/-- The frame at the vertex `0`. -/
theorem devFrame_polygonSide_zero (hm : 0 < m) :
    devFrame x (polygonSide 0) =
      projFrame ![vertexFlag x 0, vertexFlag x 1, vertexFlag x 2] := by
  rw [devFrame_eq_projFrame x hm, show polygonSide (0 : Fin (4 * r + 6)) = (0, 0) from rfl]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The frame at the vertex opposite to `0`. -/
theorem devFrame_polygonSide_halfTurn (hm : 0 < m) :
    devFrame x (polygonSide (halfTurn r)) =
      projFrame ![vertexFlag x (halfTurn r), vertexFlag x (halfTurn r + 1), vertexFlag x 0] := by
  have e : polygonSide (halfTurn r) =
      ((⟨2 * r + 2, by omega⟩ : CellFace r), (1 : Fin 3)) := by
    rcases polygonSide_eq (halfTurn r) with ⟨h, -⟩ | ⟨t, h, e⟩ | ⟨h, -⟩
    · simp only [halfTurn] at h
      omega
    · rw [e, show t = (⟨2 * r + 2, by omega⟩ : CellFace r) from
        Fin.ext (show (t : ℕ) = 2 * r + 2 by simp only [halfTurn] at h; omega)]
    · simp only [halfTurn] at h
      omega
  rw [devFrame_eq_projFrame x hm, e]
  congr 1
  have h1 : ((halfTurn r + 1 : Fin (4 * r + 6)) : ℕ) = 2 * r + 4 := by
    rw [Fin.val_add_one, if_neg fun h => by simp [halfTurn, Fin.ext_iff] at h; omega]
    rfl
  funext i
  fin_cases i
  · exact congrArg (vertexFlag x) (Fin.ext rfl)
  · exact congrArg (vertexFlag x) (Fin.ext h1.symm)
  · exact congrArg (vertexFlag x) (Fin.ext rfl)

end GarsideBaxter.HigherTeichmuller
