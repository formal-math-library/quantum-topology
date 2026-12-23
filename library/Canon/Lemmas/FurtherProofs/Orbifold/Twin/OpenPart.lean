/-
Bundles with twin traces over open parts of an orbifold.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationMap
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.OpenPart
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Pull
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.System

/-!
# Twin traces over open parts

A bundle over an orbifold of dimension three with a trivialisation over a part and signs of closed
curves is restricted to an open part of the orbifold.  Perturbations by twin traces over the open
part are perturbations over the orbifold.

## Main definitions

* `FurtherProofs.Orbifold.RegularPart.partOver`: the part of a set of regular points over an open
  part, with the inclusion `FurtherProofs.Orbifold.RegularPart.partInclusion`.
* `FurtherProofs.Orbifold.TwinBundle.onPart`: the restriction of a bundle.
* `FurtherProofs.Orbifold.TwinData.ofPart`: data over an open part as data over the orbifold.

## Main result

* `FurtherProofs.Orbifold.TwinBundle.eval_onPart`: the function of a perturbation.
-/

open scoped ContDiff Quaternion
open Set Manifold TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {O : Opens X}

namespace RegularPart

variable (U O) in
/-- The part of `U` over the open part `O` of the orbifold. -/
def partOver : Opens (RegularPart (𝓡 3) O) :=
  ⟨ofPart ⁻¹' U, U.isOpen.preimage isOpenEmbedding_ofPart.continuous⟩

/-- The inclusion of this part. -/
def partInclusion (x : partOver U O) : U := ⟨ofPart x.1, x.2⟩

theorem isLocalDiffeomorph_partInclusion :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (partInclusion : partOver U O → U) :=
  isLocalDiffeomorph_codRestrict_opens (f := fun x : partOver U O => ofPart x.1)
    (fun x => IsLocalDiffeomorphAt.comp (𝓡 3) (RegularPart (𝓡 3) X)
      (isLocalDiffeomorph_subtype_val _ x) (isLocalDiffeomorph_ofPart x.1)) U fun x => x.2

theorem isOpenEmbedding_partInclusion :
    Topology.IsOpenEmbedding (partInclusion : partOver U O → U) :=
  .of_comp _ U.isOpenEmbedding' (isOpenEmbedding_ofPart.comp (partOver U O).isOpenEmbedding')

/-- Full parts over an open part. -/
theorem IsFull.partOver (hU : IsFull U) : IsFull (partOver U O) :=
  hU.preimage_val (coverOver (𝓡 3) O)

end RegularPart

variable {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {R : Set X}

/-- The trivialisation over an open part. -/
def QuaternionBundle.Trivialization.onPart {F : QuaternionBundle T} (V : F.Trivialization e)
    (O : Opens X) (h : Nonempty (partOver U O)) :
    (F.onPart O).Trivialization (pullFrame e isLocalDiffeomorph_partInclusion) where
  nonempty := h
  toFibre x := V.toFibre (partInclusion x)
  matrix x := V.matrix (partInclusion x)
  matrix_mem x := V.matrix_mem _
  potential x := V.potential (partInclusion x)
  isBundleMap := by
    have : Nonempty (RegularPart (𝓡 3) O) := h.map Subtype.val
    let i := isOpenEmbedding_partInclusion.toOpenPartialHomeomorph
      (partInclusion : partOver U O → U)
    let j := isOpenEmbedding_ofPart.toOpenPartialHomeomorph
      (ofPart : RegularPart (𝓡 3) O → RegularPart (𝓡 3) X)
    have hi : (InstantonKnot.QuaternionBundle.trivial (.ofFrame (pullFrame e
        isLocalDiffeomorph_partInclusion).isFrame)).IsIdentification
          (InstantonKnot.QuaternionBundle.trivial (.ofFrame e.isFrame)).toMetricBundle i :=
      InstantonKnot.MetricBundle.isIdentification_pull (F := InstantonKnot.MetricBundle.trivial _ _)
        isLocalDiffeomorph_partInclusion fun _ _ => rfl
    have hj : (F.onPart O).onRegular.IsIdentification F.onRegular.toMetricBundle j :=
      F.toMetricBundle.isIdentification_ofPart fun _ _ => rfl
    have h1 := (hi.isBundleMap.trans V.isBundleMap).trans
      (InstantonKnot.MetricBundle.IsIdentification.isBundleMap (F := (F.onPart O).onRegular)
        (F' := F.onRegular) hj.symm)
    have h2 : (partOver U O).openPartialHomeomorphSubtypeCoe h ≈
        (i ≫ₕ U.openPartialHomeomorphSubtypeCoe V.nonempty) ≫ₕ j.symm := by
      have hj1 (x : RegularPart (𝓡 3) O) : x ∈ j.source := by simp [j]
      have h3 (x : partOver U O) : ofPart x.1 ∈ j.target := j.map_source (hj1 x.1)
      have h4 : ((i ≫ₕ U.openPartialHomeomorphSubtypeCoe V.nonempty) ≫ₕ j.symm).source = univ :=
        eq_univ_of_forall fun x => ⟨⟨by simp [i], mem_univ _⟩, h3 x⟩
      exact ⟨h4.symm, fun x _ => (j.left_inv (hj1 x.1)).symm⟩
    simpa using! h1.congr h2

/-- **The restriction** of a bundle with twin traces to an open part. -/
def TwinBundle.onPart (Y : TwinBundle T e R) (O : Opens X) (h : Nonempty (partOver U O)) :
    TwinBundle (T.onPart O) (pullFrame e isLocalDiffeomorph_partInclusion)
      (Subtype.val ⁻¹' R : Set O) where
  bundle := Y.bundle.onPart O
  trivialization := Y.trivialization.onPart O h
  sign c := Y.sign fun t => partInclusion (c t)
  isSign := Y.isSign.comp isLocalDiffeomorph_partInclusion fun _ hx => hx

/-- Data over an open part are data over the orbifold. -/
def TwinData.ofPart (D : TwinData {y : partOver U O | y.1.1 ∈ (Subtype.val ⁻¹' R : Set O)}) :
    TwinData {y : U | y.1.1 ∈ R} :=
  D.map isLocalDiffeomorph_partInclusion fun _ hx => hx

/-- **The function of a perturbation** over an open part. -/
theorem TwinBundle.eval_onPart (Y : TwinBundle T e R) (h : Nonempty (partOver U O))
    (π : List (ℝ × TwinData {y : partOver U O | y.1.1 ∈ (Subtype.val ⁻¹' R : Set O)}))
    (a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    (Y.onPart O h).eval π (fun x => a x.1) = Y.eval (π.map fun t => (t.1, t.2.ofPart)) a := by
  rw [eval, eval, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => congrArg (t.1 * ·) ?_)
  have h1 : (Y.onPart O h).trivialization.connection (fun x => a x.1) =
    fun i x => Y.trivialization.connection a i (partInclusion x) := rfl
  rw [h1]
  exact (t.2.eval_map e isLocalDiffeomorph_partInclusion (R := {y : U | y.1.1 ∈ R})
    (fun _ hx => hx) Y.sign (Y.trivialization.connection a)).symm

end FurtherProofs.Orbifold
