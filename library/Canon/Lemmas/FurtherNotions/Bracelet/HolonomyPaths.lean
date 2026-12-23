/-
The holonomy of a loop and the paths to it.
-/
import Canon.Skein.Diagram.Taut

/-!
# The holonomy of a loop and the paths to it

The holonomy of a loop depends on a path from a base point to the loop.  A relation "the holonomy of
one loop is the `k`-th power of that of another", which holds for some paths, holds up to
conjugation for all paths.

* `FundamentalGroup.isConj_holonomy`
-/

open CategoryTheory

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {x x' y z : X}

/-- If, for some paths from a base point, the holonomy of `M` is the `k`-th power of that of `L`,
then it is conjugate to it for any paths from any base point. -/
theorem isConj_holonomy {δ' : Path x' y} {ε' : Path x' z} {L : Path y y} {M : Path z z} {k : ℤ}
    (h : holonomy ε' M = holonomy δ' L ^ k) (δ : Path x y) (ε : Path x z) :
    IsConj (holonomy δ L ^ k) (holonomy ε M) := by
  let m {a b : X} (p : Path a b) : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b :=
    FundamentalGroupoid.fromPath (.mk p)
  let φ := ((Groupoid.isoEquivHom _ _).symm (m δ' ≫ Groupoid.inv (m δ))).conj
  have h1 : φ (holonomy δ' L) = holonomy δ L := by
    change Groupoid.inv (m δ' ≫ Groupoid.inv (m δ)) ≫ (m δ' ≫ m L ≫ Groupoid.inv (m δ')) ≫
      m δ' ≫ Groupoid.inv (m δ) = m δ ≫ m L ≫ Groupoid.inv (m δ)
    simp
  have h2 := congrArg φ h
  rw [map_zpow, h1] at h2
  rw [← h2]
  refine isConj_iff.2 ⟨(m δ ≫ Groupoid.inv (m δ') ≫ m ε' ≫ Groupoid.inv (m ε) :
    FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x), ?_⟩
  change Groupoid.inv (m δ ≫ Groupoid.inv (m δ') ≫ m ε' ≫ Groupoid.inv (m ε)) ≫
    (Groupoid.inv (m δ' ≫ Groupoid.inv (m δ)) ≫ (m ε' ≫ m M ≫ Groupoid.inv (m ε')) ≫
      m δ' ≫ Groupoid.inv (m δ)) ≫ m δ ≫ Groupoid.inv (m δ') ≫ m ε' ≫ Groupoid.inv (m ε) =
        m ε ≫ m M ≫ Groupoid.inv (m ε)
  simp

end FundamentalGroup
