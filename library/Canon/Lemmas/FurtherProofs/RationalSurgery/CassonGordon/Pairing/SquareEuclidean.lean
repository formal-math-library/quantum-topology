/-
The complex orientation of the square of the Fermat surface in real coordinates.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.CyclicSurface.DedekindValue
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Model.SquareCorners
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.FindSyntax

/-!
# The square in real coordinates

The orientation of the square of the Fermat surface, carried over to the real coordinates, is
kept by the action, reads as one orientation of `ℝ⁴` at all corners and for all weights, and has
the orientation on chains of the complex one.  So the invariant signature in real coordinates is
the Dedekind sum.

## Main definitions and results

* `Knot.CassonGordon.SquareSurface.coordOrientation`, `realOrientation`.
* `Knot.CassonGordon.SquareSurface.preservesAt_corner`.
* `Knot.CassonGordon.SquareSurface.exists_sign_forall_realOrientation`.
-/

open Set Function Topology Manifold AlgebraicTopology
  FurtherProofs.RationalSurgery.AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon.SquareSurface

open _root_.Knot.CassonGordon _root_.Knot.CassonGordon.SquareSurface

/-- The product of the orientations of two complex lines, in real coordinates. -/
def coordOrientation : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
    (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))) :=
  _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4))
    (finCongr pairEquiv.toLinearEquiv.finrank_eq)
    (_root_.Orientation.map (Fin (Module.finrank ℝ (ℂ × ℂ))) pairEquiv.toLinearEquiv
      (_root_.Orientation.prod CyclicSurface.lineOrientation CyclicSurface.lineOrientation))

variable {N : ℕ} [NeZero N] [Fact (1 < N)] {b : ZMod N}

/-- The square in real coordinates is a manifold of class one. -/
theorem isManifold_one_modelChange : IsManifold (𝓡 4) 1
    (Manifold.ModelChange modelCoords (SquareSurface N b) mem_source_modelCoords) :=
  Manifold.ModelChange.isManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡 4)
    (contMDiffOn_modelCoords.of_le (by simp)) (contMDiffOn_modelCoords_symm.of_le (by simp))
    (SquareSurface N b) mem_source_modelCoords

/-- The orientation of the square in real coordinates. -/
def realOrientation : Manifold.Orientation (𝓡 4) (SquareSurface N b) :=
  haveI := isManifold_one_modelChange (N := N) (b := b)
  Manifold.ModelChange.orientation (h := mem_source_modelCoords (N := N) (b := b))
    (contMDiffOn_modelCoords.of_le (by simp)) (contMDiffOn_modelCoords_symm.of_le (by simp))
    (orientation (N := N) (b := b))

/-- The identity preserves the orientations. -/
theorem preserves_id_realOrientation :
    (orientation (N := N) (b := b)).Preserves (realOrientation (N := N) (b := b)) id :=
  haveI := isManifold_one_modelChange (N := N) (b := b)
  Manifold.ModelChange.preserves_equiv (h := mem_source_modelCoords (N := N) (b := b))
    (contMDiffOn_modelCoords.of_le (by simp)) (contMDiffOn_modelCoords_symm.of_le (by simp)) _

/-- The identity back preserves the orientations. -/
theorem preserves_id_realOrientation' :
    (realOrientation (N := N) (b := b)).Preserves (orientation (N := N) (b := b)) id :=
  haveI := isManifold_one_modelChange (N := N) (b := b)
  Manifold.ModelChange.preserves_equiv_symm (h := mem_source_modelCoords (N := N) (b := b))
    (contMDiffOn_modelCoords.of_le (by simp)) (contMDiffOn_modelCoords_symm.of_le (by simp)) _

/-- The identity is smooth between the two structures. -/
theorem contMDiff_id_euclidean :
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ (id : SquareSurface N b → SquareSurface N b) ∧
      ContMDiff (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (id : SquareSurface N b → SquareSurface N b) :=
  Manifold.ModelChange.contMDiff_equiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡 4) contMDiffOn_modelCoords
    contMDiffOn_modelCoords_symm (SquareSurface N b) mem_source_modelCoords

/-- The action keeps the orientation. -/
theorem preserves_smul_realOrientation (g : Multiplicative (ZMod N)) :
    (realOrientation (N := N) (b := b)).Preserves realOrientation fun p => g • p := fun p => by
  have h := contMDiff_id_euclidean (N := N) (b := b)
  have h1 : (realOrientation (N := N) (b := b)).PreservesAt orientation
      ((fun p => g • p) ∘ id) p :=
    Orientation.PreservesAt.comp (g := fun p : SquareSurface N b => g • p) (f := id)
      (preserves_smul g p) (preserves_id_realOrientation' p)
      ((SquareSurface.contMDiff_smul g).mdifferentiable (by simp) _) (h.2.mdifferentiable (by simp)
          _)
  exact Orientation.PreservesAt.comp (g := id) (f := (fun p : SquareSurface N b => g • p) ∘ id)
    (preserves_id_realOrientation _) h1 (h.1.mdifferentiable (by simp) _)
    (((SquareSurface.contMDiff_smul g).comp h.2).mdifferentiable (by simp) _)

/-- The orientation at a point reads as the product of those of two complex lines. -/
theorem orientation_toFun (p : SquareSurface N b) :
    (orientation (N := N) (b := b)).toFun p =
      _root_.Orientation.prod CyclicSurface.lineOrientation CyclicSurface.lineOrientation := by
  refine (Manifold.Orientation.prod_toFun (M := CyclicSurface N) (N := CyclicSurface N)
    CyclicSurface.orientation CyclicSurface.orientation p).trans ?_
  exact congrArg₂ (fun u v => _root_.Orientation.prod u v)
    (CyclicSurface.orientation_apply p.1) (CyclicSurface.orientation_apply p.2)

/-- **The orientation at the corners** is the same for all weights. -/
theorem preservesAt_corner (x y : ZMod N) :
    (realOrientation (N := N) (b := b)).PreservesAt (Orientation.ofModel (𝓡 4) coordOrientation)
      (chartAt (EuclideanSpace ℝ (Fin 4)) (cornerPoint x y : SquareSurface N b))
      (cornerPoint x y) := by
  set c : SquareSurface N b := cornerPoint x y
  set oP : Manifold.Orientation 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) := Orientation.ofModel 𝓘(ℝ, ℂ × ℂ)
    (_root_.Orientation.prod CyclicSurface.lineOrientation CyclicSurface.lineOrientation)
  have hc : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ)
      (extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) c) c :=
    mdifferentiableAt_extChartAt (mem_chart_source _ c)
  have hA : (orientation (N := N) (b := b)).PreservesAt oP
      (extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) c) c := by
    refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩
    · rw [mfderiv_extChartAt_self]
      rfl
    · refine (Orientation.reindex_finCongr_self _ _).trans ?_
      exact (Manifold.Orientation.map_refl_apply (V := ℂ × ℂ) _).trans (orientation_toFun c)
  have hL : oP.PreservesAt (Orientation.ofModel (𝓡 4) coordOrientation) pairEquiv
      (extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) c c) := by
    refine ⟨pairEquiv.toLinearEquiv, fun v => ?_, rfl⟩
    rw [mfderiv_eq_fderiv, pairEquiv.fderiv]
    rfl
  have hLd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) pairEquiv
      (extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) c c) := pairEquiv.differentiableAt.mdifferentiableAt
  have h := contMDiff_id_euclidean (N := N) (b := b)
  have h1 : (realOrientation (N := N) (b := b)).PreservesAt oP
      (extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) c ∘ id) c :=
    Orientation.PreservesAt.comp (f := id) hA (preserves_id_realOrientation' c) hc
      (h.2.mdifferentiable (by simp) _)
  exact Orientation.PreservesAt.comp (g := pairEquiv)
    (f := extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) c ∘ id) hL h1 hLd
    (MDifferentiableAt.comp (g := extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) c) (f := id) _ hc
      (h.2.mdifferentiable (by simp) _))

/-- The orientation on chains in real coordinates. -/
theorem isOrientation_realOrientation : IsOrientation
    fun (z : singularChain (SquareSurface N b) 4) p => IsLocalCycleAt realOrientation z p :=
  Manifold.isOrientation_isLocalCycleAt _ (by simp) (by norm_num)
    fun p => BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := p)

/-- The two orientations on chains give one form. -/
theorem selfPairing_realOrientation :
    Oriented.selfPairing (isOrientation_realOrientation (N := N) (b := b)) (k := 2) rfl =
      Oriented.selfPairing (isOrientation_chainOrientation (N := N) (b := b)) (k := 2) rfl := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq x
  obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq y
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain
    (isOrientation_chainOrientation (N := N) (b := b)) isCompact_univ
  have hv : IsVanishingOn ψ (univ : Set (SquareSurface N b))ᶜ := by
    rw [compl_univ]
    exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim
  have hid : singularChainPush 4 (ContinuousMap.id (SquareSurface N b)) z = z := by
    rw [singularChainPush, Finsupp.lmapDomain_apply,
      show singularSimplexMap 4 (ContinuousMap.id (SquareSurface N b)) = id from
        funext fun s => SingularSimplex.ext_toMap fun _ => rfl, Finsupp.mapDomain_id]
  have hz' : IsOrientedFundamentalChain
      (fun (z : singularChain (SquareSurface N b) 4) p => IsLocalCycleAt realOrientation z p)
      (univ : Set (SquareSurface N b)) z := ⟨hz.1, fun p hp => by
    show IsLocalCycleAt realOrientation z p
    rw [← hid]
    exact Manifold.IsLocalCycleAt.push (o' := realOrientation (N := N) (b := b))
      (by rw [Module.finrank_prod, Complex.finrank_real_complex]) (ContinuousMap.id _)
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (x := p))
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 4))
      ((contMDiff_id_euclidean (N := N) (b := b)).1.mdifferentiable (by simp) p)
      (preserves_id_realOrientation p) (fun _ h => h) (hz.2 p hp)⟩
  rw [Oriented.selfPairing_mk_eq _ rfl hφ hψ isCompact_univ hv hz',
    Oriented.selfPairing_mk_eq _ rfl hφ hψ isCompact_univ hv hz]

/-- **The invariant signature in real coordinates.** -/
theorem exists_sign_forall_realOrientation :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ q : ℤ,
      (((Oriented.selfPairing (isOrientation_realOrientation (N := N) (b := (q : ZMod N)))
          (k := 2) rfl).signatureOn
        (LinearMap.BilinForm.fixedPart (⊤ : Subgroup (Multiplicative (ZMod N)))
          (cohomologyRep (Multiplicative (ZMod N)) (SquareSurface N (q : ZMod N)) 2)) : ℤ) : ℚ) =
        -(4 * ε * (N : ℚ) ^ 2 * dedekindSum q N) ∧
      (Oriented.selfPairing (isOrientation_realOrientation (N := N) (b := (q : ZMod N)))
          (k := 2) rfl).signatureOn ⊤ = 0 := by
  obtain ⟨ε, hε, h⟩ := exists_sign_forall_fixedPart (N := N)
  exact ⟨ε, hε, fun q => by rw [selfPairing_realOrientation]; exact h q⟩

end FurtherProofs.RationalSurgery.Knot.CassonGordon.SquareSurface
