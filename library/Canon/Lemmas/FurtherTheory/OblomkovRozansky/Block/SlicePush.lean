/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.BaseChange
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.FibreProduct
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.ParabolicStep
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.UpperSlice
import Canon.OblomkovRozansky.KoszulMatrices.Inclusion

/-!
# The push-forward on the full space

The points `(X, g, Y₁, Y₂)` of `𝒳_2°` with `X` upper triangular are the products of the points of
the reduced space and the matrices `Y₁`.  So the push-forward from a parabolic subgroup on the
reduced space, pulled back to these points, is a push-forward there.

## Main results

* `FurtherTheory.isUniversalInclusion_slice`: the values.
* `FurtherTheory.exists_universal_push`: the functors.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory.GSlice (SlicePoint sliceSpace slicePotential)
open EquivariantFactorization (ofPotentialEqObj)
open scoped TensorProduct

namespace FurtherTheory

variable {n : ℕ}

/-- The point `(X, g, A, Y)` of `𝒳_2°` over the point `(X, g, Y)` of the reduced space. -/
def pointOver (r : (reducedSpace n).Point) (A : (sliceFibre n).Point) : SlicePoint n 1 where
  X := r.X
  g _ := r.g
  Y := ![A.1, r.Y]
  Y_strict k i j h := by
    fin_cases k
    · exact A.2 i j h
    · exact r.strictlyUpper i j h

theorem fibrePoint_smul (h : EquivGroup Unit n 2) (r : (reducedSpace n).Point)
    (A : (sliceFibre n).Point) : pointOver (h • r) (h • A) = h • pointOver r A := by
  refine SlicePoint.ext rfl (funext fun k => ?_) (funext fun k => ?_)
  · obtain rfl := Subsingleton.elim k 0
    rfl
  · fin_cases k <;> rfl

theorem fibrePoint_inj {r r' : (reducedSpace n).Point} {A A' : (sliceFibre n).Point}
    (h : pointOver r A = pointOver r' A') : r = r' ∧ A = A' :=
  ⟨ReducedPoint.ext (congrArg SlicePoint.X h) (congrArg (SlicePoint.g · 0) h)
    (congrArg (SlicePoint.Y · 1) h), Subtype.ext (congrArg (SlicePoint.Y · 0) h)⟩

theorem comp_fibrePoint_mem {P : Type*} {R : Subalgebra ℂ (P → ℂ)} {r : P → (reducedSpace n).Point}
    (hr : ∀ a ∈ (reducedSpace n).ring, (fun p => a (r p)) ∈ R) {a : SlicePoint n 1 → ℂ}
    (ha : a ∈ SlicePoint.functions n 1) :
    (fun q : P × (sliceFibre n).Point => a (pointOver (r q.1) q.2)) ∈
      prodRing R (sliceFibre n).ring := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨k, rfl⟩) | ⟨⟨k, i, j⟩, rfl⟩
    · exact fst_mem_prodRing (hr _ (X_mem_reducedRing p.1 p.2))
    · exact fst_mem_prodRing (hr _ (g_mem_reducedRing p.2.1 p.2.2))
    · exact fst_mem_prodRing (hr _ detInv_mem_reducedRing)
    · fin_cases k
      · exact snd_mem_prodRing (entry_mem_strictRing i j)
      · exact fst_mem_prodRing (hr _ (Y_mem_reducedRing i j))
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The matrix `Y₁` of a point. -/
def sliceFibrePoint (z : SlicePoint n 1) : (sliceFibre n).Point :=
  ⟨z.Y 0, z.Y_strict 0⟩

/-- A space of points of `𝒳_2°` that consists of all `pointOver r A`, for the points `r` of a part
of the reduced space, is the product of this part and `𝔫`. -/
theorem isFibreProduct_of_pointOver {V : SubMulAction (EquivGroup Unit n 2) (reducedSpace n).Point}
    [Fact ((reducedSpace n).IsClosedLocus V)] {S : BorelSpace Unit unitFunctions n 2}
    (p : Morphism S ((reducedSpace n).restrictSpace V)) {s : S.Point → SlicePoint n 1}
    (hs : Function.Injective s) (hsmul : ∀ (h : EquivGroup Unit n 2) z, s (h • z) = h • s z)
    (hring : ∀ a ∈ S.ring, ∃ c ∈ SlicePoint.functions n 1, a = fun z => c (s z))
    (hmem : ∀ c ∈ SlicePoint.functions n 1, (fun z => c (s z)) ∈ S.ring)
    (hp : ∀ z, pointOver (p.toFun z).1 (sliceFibrePoint (s z)) = s z)
    {mk : ((reducedSpace n).restrictSpace V).Point → (sliceFibre n).Point → S.Point}
    (hmk : ∀ r A, s (mk r A) = pointOver r.1 A) :
    IsFibreProduct ((reducedSpace n).restrictSpace V) S mk p.toFun
      fun z => sliceFibrePoint (s z) where
  mk_base z := hs ((hmk _ _).trans (hp z))
  base_mk r A := Subtype.ext (fibrePoint_inj ((hp _).trans (hmk r A))).1
  fibre_mk r A := (fibrePoint_inj ((hp _).trans (hmk r A))).2
  mk_smul h r A := hs (by rw [hsmul, hmk, hmk, ← fibrePoint_smul]; rfl)
  mk_mem a ha := by
    obtain ⟨c, hc, rfl⟩ := hring a ha
    simp only [hmk]
    exact comp_fibrePoint_mem ((reducedSpace n).inclusion V).regular hc
  base_mem := p.regular
  fibre_mem a ha := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      exact hmem _ (SlicePoint.Y_mem 0 _ _)
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy

section

variable {b : Fin n → ℕ} (hb : Monotone b)

/-- The inclusion of the points with `g` block upper triangular: operators extend, and the entries
of `g` below the diagonal blocks are a regular sequence. -/
theorem extendsOperators_upperFullInclusion : ExtendsOperators (upperFullInclusion b hb) ∧
    IsKoszulExact (upperFullInclusion b hb).toFun
      (fun k : outerRoots b => ⟨fun z => lowerG k.1 ((sliceProjection n).toFun z),
        (sliceProjection n).regular (lowerG k.1) (g_mem_reducedRing _ _)⟩)
      fun k s => lowerTwist k.1 (strongIncl Unit n 2 s) := by
  have hV : ∀ z, z ∈ parabolicLocus (fun _ : Fin n => 0) monotone_const :=
    fun z _ _ h => absurd h (lt_irrefl _)
  have hY : ∀ z : SlicePoint n 1, ∀ hz, pointOver (sliceBase z hz) (sliceFibrePoint z) = z :=
    fun z hz => SlicePoint.ext rfl (funext fun k => by
      obtain rfl := Subsingleton.elim k 0
      rfl) (funext fun k => by fin_cases k <;> rfl)
  have hS := isFibreProduct_of_pointOver ((sliceProjection n).comp (toWhole (reducedSpace n) hV))
    (s := Subtype.val) Subtype.val_injective (fun _ _ => rfl)
    (fun _ ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩) (fun a ha => ⟨a, ha, rfl⟩) (fun z => hY z.1 z.2)
    (mk := fun r A => ⟨pointOver r.1 A, r.1.upper⟩) fun _ _ => rfl
  let mk (r : (parabolicSpace b hb).Point) (A : (sliceFibre n).Point) :
      (upperFullSpace b hb).Point :=
    ⟨⟨pointOver r.1 A, fun _ _ h => r.1.upper (hb.reflect_lt h), r.2⟩, r.1.upper⟩
  have hZ := isFibreProduct_of_pointOver (upperFullProjection b hb) (s := fun z => z.1.1)
    (Subtype.val_injective.comp Subtype.val_injective) (fun _ _ => rfl)
    (by
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, rfl⟩) (fun a ha => ⟨_, ⟨a, ha, rfl⟩, rfl⟩) (fun z => hY z.1.1 z.2)
    (mk := mk) fun _ _ => rfl
  obtain ⟨hi, hQ⟩ := isParabolicStep monotone_const hb (fun k hk => by simp [outerRoots] at hk)
    fun z _ => hV z
  exact ⟨hi.fibreProduct hS hZ fun _ _ => rfl, (hQ (e := fun k : outerRoots b => k.1)
    Subtype.val_injective (by simp [outerRoots])).fibreProduct hS fun r A => ⟨mk r A, rfl⟩⟩

/-- **The push-forward on the full space** is the push-forward on the reduced space, pulled back to
the points with `X` upper triangular. -/
theorem isUniversalInclusion_slice (N : LargeHomotopyCategory (split := false)
      (parabolicSpace b hb) fun z => -reducedPotential n ((parabolicInclusion b hb).toFun z)) :
    IsUniversalInclusion (F := fun z => slicePotential n z.1) (upperFullInclusion b hb)
      (ofPotentialEqObj (fun z => slicePotential_upper ((upperFullInclusion b hb).toFun z))
        ((upperFullProjection b hb).pullbackObj N.as))
      (ofPotentialEqObj slicePotential_upper ((sliceProjection n).pullbackObj
        (pushObj neg_reducedPotential_mem_span hb N).as))
      ((pushGens neg_reducedPotential_mem_span hb N).toLinearMap ∘ₗ
        TensorProduct.mk ℂ (ExteriorAlgebra ℂ (outerRoots b → ℂ)) N.as.carrier 1) := by
  let P := (pushObj neg_reducedPotential_mem_span hb N).as
  let M : MixedFactorization (upperFullSpace b hb) fun z =>
      slicePotential n ((upperFullInclusion b hb).toFun z).1 :=
    ofPotentialEqObj (fun z => slicePotential_upper ((upperFullInclusion b hb).toFun z))
      ((upperFullProjection b hb).pullbackObj N.as)
  let K : MixedFactorization (upperSliceSpace n) fun z => slicePotential n z.1 :=
    ofPotentialEqObj slicePotential_upper ((sliceProjection n).pullbackObj P)
  let gens : ExteriorAlgebra ℂ (outerRoots b → ℂ) ⊗[ℂ] M.carrier ≃ₗ[ℂ] K.carrier :=
    pushGens neg_reducedPotential_mem_span hb N
  have H := isKoszulComplex_pushGens neg_reducedPotential_mem_span hb N
  obtain ⟨hi, hQ⟩ := extendsOperators_upperFullInclusion hb
  have hF : (fun z : (upperSliceSpace n).Point => slicePotential n z.1) ∈
      (upperSliceSpace n).ring :=
    funext slicePotential_upper ▸ (sliceProjection n).regular _ neg_reducedPotential_mem
  have hK (T) (z : (upperSliceSpace n).Point) (w : K.carrier) :
      K.diff T z w = P.diff T ((sliceProjection n).toFun z) w :=
    LinearMap.congr_fun (comap_apply (sliceProjection n) P.diff T z) w
  have hM (T) (z : (upperFullSpace b hb).Point) (w : M.carrier) :
      M.diff T z w = N.as.diff T ((upperFullProjection b hb).toFun z) w :=
    LinearMap.congr_fun (comap_apply (upperFullProjection b hb) N.as.diff T z) w
  have hρ : ∀ h ω v, K.rep h (gens (ω ⊗ₜ v)) = gens (ExteriorAlgebra.map
      (LinearMap.mulLeft ℂ fun k => (lowerTwist k.1 h : ℂ)) ω ⊗ₜ M.rep h v) := fun h ω v => by
    rw [show K.rep = P.rep from pullbackObj_rep _, show M.rep = N.as.rep from pullbackObj_rep _]
    exact H.rep_gens h ω v
  exact isUniversalInclusion_of_gens (i := upperFullInclusion b hb) (M := M) (K := K)
    (F := fun z : (upperSliceSpace n).Point => slicePotential n z.1) (gens := gens)
    (χ := fun k : outerRoots b => lowerTwist k.1)
    (g := fun k z => lowerG k.1 ((sliceProjection n).toFun z)) hi hF
    (fun k => (sliceProjection n).regular (lowerG k.1) (g_mem_reducedRing _ _)) hQ hρ H.sign_gens
    (fun T z k ω hω v => by
      rw [hK]
      exact H.diff_sub_mem T _ k ω hω v)
    fun T z v => by
      rw [hK, hM]
      exact H.diff_gens_one T ((upperFullProjection b hb).toFun z) v

/-- **The push-forward and the pullback to the full space.**  The natural maps from the pullback of
a factorization to the restriction of the pullback of its push-forward are universal. -/
theorem exists_universal_push :
    ∃ η : upperFullPullback hb ⟶ (parabolicPushForward neg_reducedPotential_mem_span hb ⋙
        upperSlicePullback n) ⋙ (upperFullInclusion b hb).pullbackHomotopy,
      ∀ N X, Function.Bijective fun f : (parabolicPushForward neg_reducedPotential_mem_span hb ⋙
        upperSlicePullback n).obj N ⟶ X =>
          η.app N ≫ (upperFullInclusion b hb).pullbackHomotopy.map f :=
  exists_universal_baseChange (k := upperFullInclusion b hb) (π := sliceProjection n)
    (p := upperFullProjection b hb) (j := parabolicInclusion b hb) (fun _ => rfl)
    (F := fun z => -reducedPotential n z) (F' := fun z => slicePotential n z.1)
    (L := parabolicPushForward neg_reducedPotential_mem_span hb)
    slicePotential_upper (fun z => slicePotential_upper ((upperFullInclusion b hb).toFun z))
    { app := pushInclusion neg_reducedPotential_mem_span hb
      naturality := fun _ _ f => (pushInclusion_map neg_reducedPotential_mem_span f).symm }
    fun N => ⟨_, (isKoszulComplex_pushGens neg_reducedPotential_mem_span hb N).isConstantMap, rfl,
      isUniversalInclusion_slice hb N⟩

end

end FurtherTheory
