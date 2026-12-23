import Canon.Lemmas.HigherFusion.Ribbon.Bun.Basic
import Canon.Lemmas.HigherFusion.Ribbon.Strata.SimplexMaps

/-!
# Operators on spaces over the simplex

Spaces over the parameters and the simplex with a smooth structure restrict along smooth maps of the
parameters and along the operators of the simplex.

## Main definitions

* `HigherFusion.SmoothSpace.pull`, `HigherFusion.SmoothSpace.reindex`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube IsSmooth)
open Region (unzipMap unzipMap_mem)
open ConstructibleBundle (isSmooth_pullParam isSmooth_unzipParam)

variable {P Q : ParameterSpace} {i j k m n : ℕ}

/-- A map to the same places over the image of its base under a smooth map. -/
def Plot.along (c : Plot P i k) {g : (P.prod (cube i)).Point → (Q.prod (cube j)).Point}
    (hg : IsSmooth g) (h : MapsTo g (overCube P i) (overCube Q j)) : Plot Q j k where
  domain := c.domain
  base v := ⟨g (c.base v), h (c.base v).2⟩
  place := c.place
  contDiffOn := (ContDiff.comp_contDiffOn hg c.contDiffOn).congr fun _ _ =>
    congrArg (fun b => (Q.prod (cube j)).vec (g b)) ((P.prod (cube i)).retract_vec _).symm

namespace SmoothSpace

/-- The restriction of a space along a smooth map of the parameters. -/
def pull (X : SmoothSpace Q n) (g : P.Point → Q.Point) (hg : IsSmooth g) : SmoothSpace P n where
  space := {x | ((g x.1.1, x.1.2), x.2) ∈ X.space}
  wall := {x | ((g x.1.1, x.1.2), x.2) ∈ X.wall}
  smooth j k := {c | c.along (isSmooth_pullParam hg j) (fun _ h => h) ∈ X.smooth j k}
  wall_subset _ h := X.wall_subset h
  mem_space j k c hc v hv := X.mem_space j k _ hc v hv
  mem_smooth j k c h := X.mem_smooth j k _ fun v hv => by
    obtain ⟨d, hd, H⟩ := h v hv
    exact ⟨_, hd, H.mono fun w hw => ⟨hw.1, Subtype.ext (congrArg
      (fun b : overCube P j => (g b.1.1, b.1.2)) hw.2.1), hw.2.2⟩⟩

/-- The restriction of a space along an operator of the simplex. -/
def reindex (θ : Fin (m + 1) →o Fin (n + 1)) (X : SmoothSpace P n) : SmoothSpace P m where
  space := {x | ((x.1.1, stdSimplex.map θ x.1.2), x.2) ∈ X.space}
  wall := {x | ((x.1.1, stdSimplex.map θ x.1.2), x.2) ∈ X.wall}
  smooth j k := {c | c.along (isSmooth_unzipParam θ j) (fun _ h => unzipMap_mem θ j h) ∈
    X.smooth (θ j) k}
  wall_subset _ h := X.wall_subset h
  mem_space j k c hc v hv := by
    have := X.mem_space (θ j) k _ hc v hv
    exact (congrArg (fun s => (((c.base v).1.1, s), c.place v) ∈ X.space)
      (Region.simplexPoint_unzipMap θ j ⟨_, (c.base v).2⟩)).mp this
  mem_smooth j k c h := X.mem_smooth (θ j) k _ fun v hv => by
    obtain ⟨d, hd, H⟩ := h v hv
    exact ⟨_, hd, H.mono fun w hw => ⟨hw.1, Subtype.ext (congrArg
      (fun b : overCube P j => (b.1.1, unzipMap θ j b.1.2)) hw.2.1), hw.2.2⟩⟩

end SmoothSpace

end HigherFusion

end
