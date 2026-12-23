/-
The locally finite-dimensional objects of `Rep_q(G)` form a rigid tensor category in `Pr_c`.
-/
import Canon.CategoryTheory.Monoidal.Module.Rigid
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepCompact
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Underlying
import Canon.Lemmas.PrTensor.CommAlgebra
import Canon.Lemmas.QuantumGroup.LusztigRep.Pivotal

/-!
# The locally finite-dimensional objects of `Rep_q(G)` as a rigid tensor category

Let `q` be a unit of a field `k`, for instance a root of unity.

* `repCat G k q`: the locally finite-dimensional objects of `Rep_q(G)`, as an object of `Pr_c`, the
  compactly generated presentable `k`-linear categories.
* `isTensorCategory_repCat`: their tensor product makes them a tensor category in `Pr_c`.
* `isRigid_repCat`: this tensor category is rigid.

These are the hypotheses on the coefficients of
`GluingPattern.nonempty_iso_internalEnd_algebra`, with `exists_abelian` of the file `RepAbelian`.
-/

universe u

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace FurtherNotions.ModuliAlgebra

open QuantumGroup

variable {I : Type u} [Fintype I] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}

/-- A functor between locally finite-dimensional objects of `Rep_q(G)` preserves colimits if it
does so on the underlying vector spaces. -/
theorem preservesColimits_of_underlying {F : LocallyFiniteLusztigRep G k q ⥤
      LocallyFiniteLusztigRep G k q} {T : ModuleCat.{u} k ⥤ ModuleCat.{u} k}
    [PreservesColimitsOfSize.{u, u} T] (e : underlying G k q ⋙ T ≅ F ⋙ underlying G k q) :
    PreservesColimitsOfSize.{u, u} F := by
  have := preservesColimits_underlying G k q
  have : PreservesColimitsOfSize.{u, u} (F ⋙ underlying G k q) :=
    preservesColimits_of_natIso e
  exact ⟨fun {_ _} => ⟨fun {K} => ⟨fun {s} hs => ⟨isColimitOfUnderlying _
    (isColimitOfPreserves (F ⋙ underlying G k q) hs)⟩⟩⟩⟩

variable (X : LocallyFiniteLusztigRep G k q)

/-- Tensoring with an object on the left preserves colimits. -/
theorem preservesColimits_tensorLeft : PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
  have := PrTensorLemmas.preservesColimits_tensorLeft_moduleCat_commRing
    ((underlying G k q).obj X)
  preservesColimits_of_underlying (T := tensorLeft ((underlying G k q).obj X))
    (NatIso.ofComponents fun _ => Iso.refl _)

/-- Tensoring with an object on the right preserves colimits. -/
theorem preservesColimits_tensorRight : PreservesColimitsOfSize.{u, u} (tensorRight X) :=
  have := PrTensorLemmas.preservesColimits_tensorRight_moduleCat_commRing
    ((underlying G k q).obj X)
  preservesColimits_of_underlying (T := tensorRight ((underlying G k q).obj X))
    (NatIso.ofComponents fun _ => Iso.refl _)

variable (G k q) in
/-- The category of locally finite-dimensional objects of `Rep_q(G)`, as a compactly generated
presentable category over `k`. -/
@[reducible] def repCat : LFPCat.{u, u, u + 1} k :=
  @LFPCat.mk _ _ ⟨LocallyFiniteLusztigRep G k q⟩ (isLocallyFinitelyPresentable G k q)

variable (G k q) in
/-- **The locally finite-dimensional objects of `Rep_q(G)` form a tensor category in `Pr_c`.** -/
theorem isTensorCategory_repCat :
    @LFPCat.IsTensorCategory k _ (repCat G k q) inferInstance where
  isBilinearCocontinuous_tensor :=
    ⟨fun X => ⟨(inferInstance : (tensorLeft (X : LocallyFiniteLusztigRep G k q)).Additive),
        (inferInstance : (tensorLeft (X : LocallyFiniteLusztigRep G k q)).Linear k),
        preservesColimits_tensorLeft X⟩,
      fun Y => ⟨(inferInstance : (tensorRight (Y : LocallyFiniteLusztigRep G k q)).Additive),
        (inferInstance : (tensorRight (Y : LocallyFiniteLusztigRep G k q)).Linear k),
        preservesColimits_tensorRight Y⟩⟩
  isFinitelyPresentable_tensorUnit := (isFinitelyPresentable_iff_finite _).2
    (inferInstanceAs (Module.Finite k k))
  isFinitelyPresentable_tensorObj {X Y} hX hY := by
    have := (isFinitelyPresentable_iff_finite (X : LocallyFiniteLusztigRep G k q)).1 hX
    have := (isFinitelyPresentable_iff_finite (Y : LocallyFiniteLusztigRep G k q)).1 hY
    exact (isFinitelyPresentable_iff_finite
      ((X : LocallyFiniteLusztigRep G k q) ⊗ (Y : LocallyFiniteLusztigRep G k q))).2
      (Module.Finite.tensorProduct k X.obj.V Y.obj.V)

variable (G k q) in
/-- **The locally finite-dimensional objects of `Rep_q(G)` form a rigid tensor category**: the
compact ones have duals on both sides. -/
theorem isRigid_repCat :
    @LFPCat.IsRigid k _ (repCat G k q) inferInstance (isTensorCategory_repCat G k q) :=
  fun X hX => by
    have := (isFinitelyPresentable_iff_finite (X : LocallyFiniteLusztigRep G k q)).1 hX
    let X₀ : FreeLusztigRep G k q := ⟨X.obj, this, Module.Free.of_divisionRing k _⟩
    let _ : ExactPairing (X₀ᘁ : FreeLusztigRep G k q) X₀ :=
      exactPairingCongrRight (FreeLusztigRep.pivotalIso 0 (fun _ => rfl) X₀)
    exact ⟨⟨ofFree (X₀ᘁ : FreeLusztigRep G k q), ⟨exactPairingOfFree X₀ _⟩⟩,
      ofFree (X₀ᘁ : FreeLusztigRep G k q), ⟨exactPairingOfFree _ X₀⟩⟩

end FurtherNotions.ModuliAlgebra

end
