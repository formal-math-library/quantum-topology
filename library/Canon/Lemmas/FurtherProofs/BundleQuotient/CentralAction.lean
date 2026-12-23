/-
Central elements of a group act on its torsors.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.HomMaps
import Canon.Lemmas.FurtherProofs.BundleQuotient.Blocks
import Canon.Lemmas.FurtherProofs.BundleQuotient.IrreducibleBlocks
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The action of central elements

A central element of an affine group acts on each torsor by an automorphism.  In a representation
with irreducible blocks it is a scalar on each block, so it acts by scalars on the sections in the
blocks.

## Main definitions

* `HopfAlgebra.IsCentralPoint`: central elements.
* `HopfAlgebra.AffineTorsor.centralHom`, `ClassicalLanglands.BunG.TwoChartTorsor.centralHom`: their
  action on torsors and on families of torsors on a curve.

## Main results

* `BundleQuotient.BlockRepresentation.IsIrreducible.exists_apply_eq`: Schur's lemma.
* `BundleQuotient.BlockRepresentation.mapPair_centralHom`: the action on sections.
-/

noncomputable section

universe u

open Coalgebra TensorProduct WithConv RightComodule
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {g : WithConv (H →ₐ[k] k)}

/-- A point of a group as a point with values in an algebra. -/
def extendPoint (T : Type*) [CommRing T] [Algebra k T] (g : WithConv (H →ₐ[k] k)) :
    WithConv (H →ₐ[k] T) := toConv ((Algebra.ofId k T).comp g.ofConv)

/-- The extension of points is natural. -/
theorem comp_extendPoint {T T' : Type*} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    (f : T →ₐ[k] T') : toConv (f.comp (extendPoint T g).ofConv) = extendPoint T' g :=
  WithConv.ext (AlgHom.ext fun a => by simp [extendPoint, Algebra.ofId_apply])

/-- The point `g` commutes with all points with values in algebras. -/
def IsCentralPoint (g : WithConv (H →ₐ[k] k)) : Prop :=
  extendPoint H g * toConv (AlgHom.id k H) = toConv (AlgHom.id k H) * extendPoint H g

/-- Central elements commute with all points. -/
theorem IsCentralPoint.mul_eq_mul (hg : IsCentralPoint g) {T : Type*} [CommRing T] [Algebra k T]
    (h : WithConv (H →ₐ[k] T)) : extendPoint T g * h = h * extendPoint T g := by
  have h1 := congrArg (fun x : WithConv (H →ₐ[k] H) => toConv (h.ofConv.comp x.ofConv)) hg
  simpa only [AlgHom.comp_convMul_distrib, comp_extendPoint, toConv_ofConv, ofConv_toConv,
    AlgHom.comp_id] using h1

namespace AffineTorsor

variable {B : Type u} [CommRing B] [Algebra k B]

/-- The action of a central element of the group on a torsor. -/
def centralHom (P : AffineTorsor k H B) (hg : IsCentralPoint g) : Hom (AlgHom.id k B) P P where
  toAlgHom := P.isAlgebraCoaction.act (AlgHom.id k P.A) (extendPoint _ g)
  isEquivariant := by
    let i : P.A →ₐ[k] P.A ⊗[k] H := Algebra.TensorProduct.includeLeft
    let h : WithConv (H →ₐ[k] P.A ⊗[k] H) := toConv Algebra.TensorProduct.includeRight
    have hP := P.isAlgebraCoaction
    have e : hP.algHom = hP.act i h := hP.algHom_eq_act
    have h1 : hP.algHom.comp (hP.act (AlgHom.id k P.A) (extendPoint _ g)) =
        hP.act i (h * extendPoint _ g) := by
      rw [hP.comp_act, comp_extendPoint, AlgHom.comp_id, e, hP.act_act]
    have h2 : (Algebra.TensorProduct.map (hP.act (AlgHom.id k P.A) (extendPoint _ g))
        (AlgHom.id k H)).comp hP.algHom = hP.act i (extendPoint _ g * h) := by
      rw [e, hP.comp_act, ← hP.act_act]
      congr 1
      · refine Eq.trans (b := i.comp (hP.act (AlgHom.id k P.A) (extendPoint _ g))) ?_ ?_
        · exact AlgHom.ext fun a => by simp [i]
        · rw [hP.comp_act, comp_extendPoint, AlgHom.comp_id]
      · exact WithConv.ext (AlgHom.ext fun a => by simp [h])
    rw [hg.mul_eq_mul, ← h1] at h2
    exact congrArg AlgHom.toLinearMap h2
  map_algebraMap b := P.isAlgebraCoaction.act_algebraMap P.isTorsor.isInvariantOver _ _ b

end AffineTorsor

end HopfAlgebra

namespace ClassicalLanglands.BunG.TwoChartTorsor

open HopfAlgebra (IsCentralPoint extendPoint AffineTorsor)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {g : WithConv (H →ₐ[k] k)}
  {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]

/-- The action of a central element of the group on a family. -/
def centralHom (T : TwoChartTorsor H C R) (hg : IsCentralPoint g) : Hom (AlgHom.id k R) T T where
  map₀ := (T.P₀.centralHom hg).toAlgHom
  map₁ := (T.P₁.centralHom hg).toAlgHom
  map := (T.P.centralHom hg).toAlgHom
  map_algebraMap₀ b := by
    rw [Algebra.TensorProduct.map_id]
    exact (T.P₀.centralHom hg).map_algebraMap b
  map_algebraMap₁ b := by
    rw [Algebra.TensorProduct.map_id]
    exact (T.P₁.centralHom hg).map_algebraMap b
  map_algebraMap b := by
    rw [Algebra.TensorProduct.map_id]
    exact (T.P.centralHom hg).map_algebraMap b
  isEquivariant₀ := (T.P₀.centralHom hg).isEquivariant
  isEquivariant₁ := (T.P₁.centralHom hg).isEquivariant
  isEquivariant := (T.P.centralHom hg).isEquivariant
  comm₀ := by
    refine (T.P₀.isAlgebraCoaction.act_comp_of_isEquivariant T.P.isAlgebraCoaction
      T.ι₀.isEquivariant _ _).trans (Eq.trans ?_ (T.P₀.isAlgebraCoaction.comp_act _ _ _).symm)
    rw [HopfAlgebra.comp_extendPoint, AlgHom.comp_id, AlgHom.id_comp]
  comm₁ := by
    refine (T.P₁.isAlgebraCoaction.act_comp_of_isEquivariant T.P.isAlgebraCoaction
      T.ι₁.isEquivariant _ _).trans (Eq.trans ?_ (T.P₁.isAlgebraCoaction.comp_act _ _ _).symm)
    rw [HopfAlgebra.comp_extendPoint, AlgHom.comp_id, AlgHom.id_comp]

end ClassicalLanglands.BunG.TwoChartTorsor

namespace BundleQuotient.BlockRepresentation

open HopfAlgebra (IsCentralPoint extendPoint AffineTorsor PointDerivation)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {g : WithConv (H →ₐ[k] k)}
  {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R] {V : BlockRepresentation k H}

/-- **Schur's lemma.** A central element is a scalar on each block. -/
theorem IsIrreducible.exists_apply_eq [IsAlgClosed k] (hV : V.IsIrreducible)
    (hg : IsCentralPoint g) :
    ∃ c : ℕ → k, ∀ i j, g.ofConv (V.c i j) = if i = j then c (V.block i) else 0 := by
  have hcomm : ∀ i j, ∑ l, g.ofConv (V.c i l) • V.c l j = ∑ l, g.ofConv (V.c l j) • V.c i l :=
    fun i j => by
    have h := DFunLike.congr_fun (congrArg WithConv.ofConv hg) (V.c i j)
    rw [AlgHom.convMul_apply, AlgHom.convMul_apply, V.isComatrix.1] at h
    simpa [extendPoint, Algebra.ofId_apply, Algebra.smul_def, mul_comm] using h
  have key : ∀ b, ∃ c : k, ∀ i, V.block i = b → ∀ j, g.ofConv (V.c i j) = if i = j then c else 0 :=
    fun b => by
    -- the vectors in the block
    let W : Submodule k (Fin V.n → k) :=
      { carrier := {u | ∀ i, V.block i ≠ b → u i = 0}
        add_mem' := fun hu hv i hi => by simp [hu i hi, hv i hi]
        zero_mem' := fun i _ => rfl
        smul_mem' := fun r u hu i hi => by simp [hu i hi] }
    let M : Matrix (Fin V.n) (Fin V.n) k := Matrix.of fun i j => g.ofConv (V.c i j)
    have hM : ∀ u ∈ W, M.vecMulLinear u ∈ W := fun u hu j hj => by
      change ∑ i, u i * M i j = 0
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : V.block i = b
      · simp [M, V.eq_zero_of_block_ne i j fun h => hj (h.symm.trans hi)]
      · simp [hu i hi]
    by_cases hW : W = ⊥
    · refine ⟨0, fun i hi => ?_⟩
      have h1 : Pi.single i 1 ∈ W := fun j hj =>
        Pi.single_eq_of_ne (fun h => hj ((congrArg V.block h).trans hi)) _
      rw [hW, Submodule.mem_bot] at h1
      simpa using congrFun h1 i
    · have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (M.vecMulLinear.restrict hM)
      obtain ⟨w, hw, hw0⟩ := hc.exists_hasEigenvector
      let U : Submodule k (Fin V.n → k) := W ⊓ LinearMap.ker (M.vecMulLinear - c • LinearMap.id)
      have hU : ∀ {u}, u ∈ U ↔ u ∈ W ∧ Matrix.vecMul u M = c • u := fun {u} => by
        simp [U, sub_eq_zero]
      have hwU : w.1 ∈ U := hU.2 ⟨w.2, congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hw)⟩
      have hstab : ∀ ξ : PointDerivation k H, ∀ u ∈ U,
          (fun j => ∑ i, u i * PointDerivation.toForm k H ξ (V.c i j)) ∈ U := fun ξ u hu => by
        refine hU.2 ⟨fun j hj => Finset.sum_eq_zero fun i _ => ?_, ?_⟩
        · by_cases hi : V.block i = b
          · rw [V.eq_zero_of_block_ne i j fun h => hj (h.symm.trans hi), map_zero, mul_zero]
          · rw [(hU.1 hu).1 i hi, zero_mul]
        · let N : Matrix (Fin V.n) (Fin V.n) k :=
            Matrix.of fun i j => PointDerivation.toForm k H ξ (V.c i j)
          have hN : N * M = M * N := Matrix.ext fun i j => by
            have h := congrArg (PointDerivation.toForm k H ξ) (hcomm i j)
            simp only [map_sum, map_smul, smul_eq_mul] at h
            simp only [Matrix.mul_apply, mul_comm (N i _)]
            exact h.symm
          change Matrix.vecMul (Matrix.vecMul u N) M = c • Matrix.vecMul u N
          rw [Matrix.vecMul_vecMul, hN, ← Matrix.vecMul_vecMul, (hU.1 hu).2, Matrix.smul_vecMul]
      obtain h | h := hV.eq_bot_or_forall_mem b U (fun u hu => (hU.1 hu).1) hstab
      · rw [h, Submodule.mem_bot] at hwU
        exact absurd (Subtype.ext hwU) hw0
      · refine ⟨c, fun i hi j => ?_⟩
        have h1 := congrFun (hU.1 (h (Pi.single i 1) fun j hj =>
          Pi.single_eq_of_ne (fun h => hj ((congrArg V.block h).trans hi)) _)).2 j
        simpa [M, Pi.single_apply, eq_comm] using h1
  choose c hc using key
  exact ⟨c, fun i => hc _ i rfl⟩

/-- A central element acts on sections over a chart in a block by a scalar. -/
theorem mapRows_centralHom {B : Type u} [CommRing B] [Algebra k B] (P : AffineTorsor k H B)
    (hg : IsCentralPoint g) {c : ℕ → k}
    (hc : ∀ i j, g.ofConv (V.c i j) = if i = j then c (V.block i) else 0) {b : ℕ} {v : P.rows V.c}
    (hv : V.rowComponent P b v = v) : (P.centralHom hg).mapRows v = algebraMap k B (c b) • v := by
  refine Subtype.ext (funext fun l => ?_)
  have h := (IsAlgebraCoaction.mem_equivariantRows _ _).1 v.2 l
  refine (congrArg (Algebra.TensorProduct.lift (AlgHom.id k P.A) (extendPoint _ g).ofConv
    fun _ _ => .all _ _) h).trans ?_
  simp only [map_sum, Algebra.TensorProduct.lift_tmul]
  have h1 : ∀ i, AlgHom.id k P.A (v.1 i) * (extendPoint P.A g).ofConv (V.c i l) =
      if i = l then algebraMap k P.A (c b) * v.1 l else 0 := fun i => by
    simp only [extendPoint, AlgHom.comp_apply, hc, Algebra.ofId_apply, AlgHom.id_apply]
    split_ifs with hi
    · subst hi
      by_cases hb : V.block i = b
      · rw [hb, mul_comm]
      · rw [V.rowComponent_eq_self_iff.1 hv i hb, zero_mul, mul_zero]
    · rw [map_zero, mul_zero]
  refine (Finset.sum_congr rfl fun i _ => h1 i).trans ?_
  simp [Algebra.smul_def]

/-- A central element acts on sections in a block by a scalar. -/
theorem mapPair_centralHom (T : TwoChartTorsor H C R) (hg : IsCentralPoint g) {c : ℕ → k}
    (hc : ∀ i j, g.ofConv (V.c i j) = if i = j then c (V.block i) else 0) {b : ℕ}
    {x : T.P₀.rows V.c × T.P₁.rows V.c} (hx : V.component T b x = x) :
    (T.centralHom hg).mapPair x = T.baseSMul V.c (algebraMap k R (c b)) x :=
  Prod.ext (V.mapRows_centralHom T.P₀ hg hc (congrArg Prod.fst hx))
    (V.mapRows_centralHom T.P₁ hg hc (congrArg Prod.snd hx))

end BundleQuotient.BlockRepresentation
