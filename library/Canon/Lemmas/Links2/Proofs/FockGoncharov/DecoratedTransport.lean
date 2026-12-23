import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.Basic
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.Horocycle
import Canon.Published2.DecoratedTransport
import Canon.Published2.Penner.HLength

/-!
# Transport in lambda lengths

The proof of the duality of Fock and Goncharov writes the transport of a decorated local system
along a path on a trivalent ribbon graph as a product of one matrix for each left turn and one for
each right turn, the first turn on the left.  These are transports of the official graph connection,
along the left sides of the edges of the path run backwards.  For a right turn this holds up to the
sign, so that both are the same in the projective group.

## Main results

* `Published2.Links.DecoratedTransport.cornerWeight_eq`: h-lengths.
* `Published2.Links.DecoratedTransport.aLeftStep_eq`: left turns.
* `Published2.Links.DecoratedTransport.aRightStep_eq`: right turns.
-/

open CategoryTheory FockGoncharov FockGoncharov.TrivalentRibbonGraph ConjectureProofs.FGDuality
open Published2.DecoratedTransport (HexagonGraph connection corner crossing)
open scoped MatrixGroups

namespace Published2.Links.DecoratedTransport

variable {E K : Type*} [Field K] (Γ : TrivalentRibbonGraph E) (a : E → K) (b : E → Kˣ)
  (d : E × Bool)

/-- **h-lengths.**  The weight of a corner is the official h-length of the corner at `u` of an ideal
triangle `u v w` with these lambda lengths.  There is one, by `Published2.Penner.exists_det_eq`. -/
theorem cornerWeight_eq {u v w : Fin 2 → K} (h₁ : a d.1 = Matrix.det (.of ![u, v]))
    (h₂ : a (Γ.left d).1 = Matrix.det (.of ![u, w]))
    (h₃ : a (Γ.right d).1 = Matrix.det (.of ![v, w])) :
    IXFlip.cornerWeight Γ a d = Penner.hLength u v w := by
  rw [IXFlip.cornerWeight, Penner.hLength, h₁, h₂, h₃]

/-- The side of a hexagon at a corner, as a path on the graph of the hexagons. -/
def cornerPath :
    (Quiver.FreeGroupoid.of (HexagonGraph Γ)).obj d ⟶
      (Quiver.FreeGroupoid.of (HexagonGraph Γ)).obj (otherEnd (Γ.rot d)) :=
  (Quiver.FreeGroupoid.of (HexagonGraph Γ)).map (.inl ⟨rfl⟩)

/-- The side of a hexagon across an edge, as a path on the graph of the hexagons. -/
def crossingPath :
    (Quiver.FreeGroupoid.of (HexagonGraph Γ)).obj (otherEnd d) ⟶
      (Quiver.FreeGroupoid.of (HexagonGraph Γ)).obj d :=
  (Quiver.FreeGroupoid.of (HexagonGraph Γ)).map (.inr ⟨rfl⟩)

/-- The matrix of the official transport along a path. -/
def transport {x y : Quiver.FreeGroupoid (HexagonGraph Γ)} (p : x ⟶ y) : SL(2, K) :=
  (connection Γ b).map p

theorem coe_transport_cornerPath : (transport Γ b (cornerPath Γ d) : Matrix (Fin 2) (Fin 2) K) =
    corner Γ b d :=
  Matrix.mul_one _

theorem coe_transport_crossingPath :
    (transport Γ b (crossingPath Γ d) : Matrix (Fin 2) (Fin 2) K) =
      crossing b d.1 :=
  Matrix.mul_one _

/-- **Left turns.**  The transport along a left turn is the official one along the side of the
hexagon at the corner. -/
theorem aLeftStep_eq : IXFlip.aLeftStep Γ (fun e => (b e : K)) d =
    transport Γ b (cornerPath Γ (Γ.left d)) := by
  have h : Γ.rot (Γ.left d) = otherEnd d := Equiv.apply_symm_apply _ _
  rw [coe_transport_cornerPath, corner, h]
  rfl

/-- **Right turns.**  The transport along a right turn is the negative of the official one around
the vertex, over two corners and the edge between them. -/
theorem aRightStep_eq : IXFlip.aRightStep Γ (fun e => (b e : K)) d =
    -(transport Γ b (cornerPath Γ (Γ.right d) ≫ crossingPath Γ (Γ.rot (Γ.right d)) ≫
      cornerPath Γ (Γ.rot (Γ.right d)))).1 := by
  have h : Γ.rot (Γ.right d) = Γ.left d :=
    Γ.rot.injective ((Γ.rot_rot_rot _).trans (Equiv.apply_symm_apply _ _).symm)
  have h1 : Γ.rot (Γ.left d) = otherEnd d := Equiv.apply_symm_apply _ _
  have h2 := (b d.1).ne_zero
  have h3 := (b (Γ.left d).1).ne_zero
  have h4 := (b (Γ.right d).1).ne_zero
  have e : transport Γ b (cornerPath Γ (Γ.right d) ≫ crossingPath Γ (Γ.rot (Γ.right d)) ≫
      cornerPath Γ (Γ.rot (Γ.right d))) = transport Γ b (cornerPath Γ (Γ.rot (Γ.right d))) *
        transport Γ b (crossingPath Γ (Γ.rot (Γ.right d))) *
          transport Γ b (cornerPath Γ (Γ.right d)) :=
    ((connection Γ b).map_comp _ _).trans
      (congrArg (· * transport Γ b (cornerPath Γ (Γ.right d))) ((connection Γ b).map_comp _ _))
  rw [e]
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_transport_cornerPath,
    coe_transport_crossingPath, corner, h, h1, crossing, IXFlip.aRightStep]
  simp only [show Γ.rot (otherEnd d) = Γ.right d from rfl, show (otherEnd d).1 = d.1 from rfl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp
  ring

end Published2.Links.DecoratedTransport
