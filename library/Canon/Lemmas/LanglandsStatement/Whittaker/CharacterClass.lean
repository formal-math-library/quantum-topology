import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterFunctions

/-!
# The class of a point of `Bun_{N,F}` at a simple root

Let `U₀`, `U₁` be affine opens with affine intersection, `e₀`, `e₁` frames of `L_α` and `γ e₀` a
section on the intersection spanning the Čech classes of `L_α`. A point over `R` has crossed
functions on the two pieces of its bundle whose difference is `s γ e₀` for exactly one `s` in `R`,
which is natural in the point.

## Main results

* `LanglandsStatement.exists_hasClass`, `LanglandsStatement.HasClass.unique`,
  `LanglandsStatement.HasClass.map`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry ClassicalLanglands HopfAlgebra BunUnipotent.Cospan
open PositiveGradedBialgebra
open scoped TensorProduct MonObj

namespace LanglandsStatement

/-- Restriction of functions on the curve. -/
abbrev curveRes {k : Type u} [Field k] {C : Over (Spec (CommRingCat.of k))} {U V : C.left.Opens}
    (h : V ≤ U) : overSections C.hom U →ₗ[k] overSections C.hom V :=
  (overMap (𝟙 C.left) (Category.id_comp C.hom) h).toLinearMap

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor P.torusGroup C} {α : X} (ξ a : H ⧸ P.borel) (U₀ U₁ : C.left.Opens)
  (c : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁))

/-- The crossed functions on the two pieces of the bundle of a point differ by `s` times the
section `c`. -/
def HasClass (A : BunUnipotentPoint P C F) (s : A.borel.algebra) : Prop :=
  ∃ (f₀ : borelFunctions A U₀) (f₁ : borelFunctions A U₁),
    A.borel.torsor.IsCrossed ξ a (preimageOpen A U₀) f₀ ∧
      A.borel.torsor.IsCrossed ξ a (preimageOpen A U₁) f₁ ∧
      totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) f₀ -
          totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A (inf_le_right : U₀ ⊓ U₁ ≤ U₁))
            f₁ =
        scalarFunctions A (U₀ ⊓ U₁) s * pullFixed A (U₀ ⊓ U₁) (lineFunction c)

variable {ξ a U₀ U₁} {e₀ : Γ(F.associatedBundle (FDComod.character k α), U₀)}
  {e₁ : Γ(F.associatedBundle (FDComod.character k α), U₁)} {u γ : overSections C.hom (U₀ ⊓ U₁)}
  (heu : Scheme.Modules.sectionRes _ (inf_le_right : U₀ ⊓ U₁ ≤ U₁) e₁ =
    (show Γ(C.left, U₀ ⊓ U₁) from u) •
      Scheme.Modules.sectionRes _ (inf_le_left : U₀ ⊓ U₁ ≤ U₀) e₀)
  (he₀ : IsUnit (lineFunction e₀)) (he₁ : IsUnit (lineFunction e₁))
  {ℓ : overSections C.hom (U₀ ⊓ U₁) →ₗ[k] k} (hγ : ℓ γ = 1)
  (A : BunUnipotentPoint P C F)

/-- The function of a multiple of the frame on the overlap, on the bundle. -/
theorem pullFixed_smul_frame (o : overSections C.hom (U₀ ⊓ U₁)) :
    pullFixed A (U₀ ⊓ U₁) (lineFunction ((show Γ(C.left, U₀ ⊓ U₁) from o) •
        Scheme.Modules.sectionRes _ (inf_le_left : U₀ ⊓ U₁ ≤ U₀) e₀)) =
      baseFunctions A (U₀ ⊓ U₁) (o ⊗ₜ 1) *
        totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_left)
          (pullFixed A U₀ (lineFunction e₀)) := by
  rw [lineFunction_smul, lineFunction_res, map_mul, baseFunctions_tmul, map_one, mul_one,
    totalRes_pullFixed A inf_le_left]

/-- A multiple of a section on the overlap as a tensor times the frame. -/
theorem scalarFunctions_mul_pullFixed (o : overSections C.hom (U₀ ⊓ U₁)) (s : A.borel.algebra) :
    scalarFunctions A (U₀ ⊓ U₁) s *
        pullFixed A (U₀ ⊓ U₁) (lineFunction ((show Γ(C.left, U₀ ⊓ U₁) from o) •
          Scheme.Modules.sectionRes _ (inf_le_left : U₀ ⊓ U₁ ≤ U₀) e₀)) =
      baseFunctions A (U₀ ⊓ U₁) (o ⊗ₜ s) *
        totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_left)
          (pullFixed A U₀ (lineFunction e₀)) := by
  rw [pullFixed_smul_frame, baseFunctions_tmul, baseFunctions_tmul, map_one, mul_one]
  ring

include heu in
/-- The transition of the frames on the bundle. -/
theorem totalRes_pullFixed_frame :
    totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_right)
        (pullFixed A U₁ (lineFunction e₁)) =
      baseFunctions A (U₀ ⊓ U₁) (u ⊗ₜ 1) *
        totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_left)
          (pullFixed A U₀ (lineFunction e₀)) := by
  rw [totalRes_pullFixed A inf_le_right, ← lineFunction_res, heu, pullFixed_smul_frame]

variable {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel} (hinj : Function.Injective P.productHom)
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)

include hinj hr in
/-- A twisted function on a piece is a function of the base times the frame. -/
theorem exists_eq_baseFunctions_mul {U : C.left.Opens} (hU : IsAffineOpen U)
    {e : Γ(F.associatedBundle (FDComod.character k α), U)} (he : IsUnit (lineFunction e))
    {d : borelFunctions A U}
    (hd : A.borel.torsor.IsTwisted (r (AddMonoidAlgebra.single α 1)) (preimageOpen A U) d) :
    ∃ Q, d = baseFunctions A U Q * pullFixed A U (lineFunction e) := by
  obtain ⟨v, hv⟩ := he.map (pullFixed A U)
  obtain ⟨z, hz, -⟩ := SchemeTorsor.existsUnique_twisted_eq hd
    (isTwisted_pullFixed_lineFunction A hinj hr e) (e' := (↑v⁻¹ : borelFunctions A U))
    (by rw [← hv]; exact v.mul_inv)
  obtain ⟨Q, hQ⟩ := exists_baseFunctions_eq A hU z
  exact ⟨Q, hz.trans (congrArg (· * pullFixed A U (lineFunction e)) hQ.symm)⟩

include hinj hr in
/-- A function of the base times the frame is twisted. -/
theorem isTwisted_baseFunctions_mul {U : C.left.Opens}
    (e : Γ(F.associatedBundle (FDComod.character k α), U))
    (Q : overSections C.hom U ⊗[k] A.borel.algebra) :
    A.borel.torsor.IsTwisted (r (AddMonoidAlgebra.single α 1)) (preimageOpen A U)
      (baseFunctions A U Q * pullFixed A U (lineFunction e)) :=
  (isTwisted_pullFixed_lineFunction A hinj hr e).toTotal_mul _

omit [IsAlgClosed k] in
include hγ in
/-- Every tensor on the overlap is a multiple of `γ` up to a difference. -/
theorem exists_tensor_decomposition {R : Type u} [CommRing R] [Algebra k R]
    (hker : ∀ o, ℓ o = 0 → ∃ o₀ o₁, o =
      curveRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) o₀ - u * curveRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) o₁)
    (Q : overSections C.hom (U₀ ⊓ U₁) ⊗[k] R) :
    ∃ (s : R) (Q₀ : overSections C.hom U₀ ⊗[k] R) (Q₁ : overSections C.hom U₁ ⊗[k] R),
      Q = γ ⊗ₜ s + (curveRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).rTensor R Q₀ -
        (u ⊗ₜ 1) * (curveRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).rTensor R Q₁ := by
  induction Q using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, 0, by simp⟩
  | add x y hx hy =>
    obtain ⟨s, x₀, x₁, rfl⟩ := hx
    obtain ⟨t, y₀, y₁, rfl⟩ := hy
    exact ⟨s + t, x₀ + y₀, x₁ + y₁, by
      rw [TensorProduct.tmul_add, map_add, map_add, mul_add]; abel⟩
  | tmul o s =>
    obtain ⟨o₀, o₁, ho⟩ := hker (o - ℓ o • γ) (by rw [map_sub, map_smul, hγ, smul_eq_mul, mul_one,
      sub_self])
    refine ⟨ℓ o • s, o₀ ⊗ₜ s, o₁ ⊗ₜ s, ?_⟩
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', add_sub_assoc,
      ← TensorProduct.sub_tmul, ← ho, ← TensorProduct.add_tmul, add_sub_cancel]

include heu he₀ he₁ hinj hr in
/-- A functional that is zero on the Čech differences has one value at the differences of the
crossed functions of a point. -/
theorem lid_rTensor_eq_of_isCrossed (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
    (h₀₁ : IsAffineOpen (U₀ ⊓ U₁))
    (hℓ₀ : ∀ o, ℓ (curveRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) o) = 0)
    (hℓ₁ : ∀ o, ℓ (u * curveRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) o) = 0)
    {f₀ g₀ : borelFunctions A U₀} {f₁ g₁ : borelFunctions A U₁}
    (hf₀ : A.borel.torsor.IsCrossed (r (AddMonoidAlgebra.single α 1)) a (preimageOpen A U₀) f₀)
    (hf₁ : A.borel.torsor.IsCrossed (r (AddMonoidAlgebra.single α 1)) a (preimageOpen A U₁) f₁)
    (hg₀ : A.borel.torsor.IsCrossed (r (AddMonoidAlgebra.single α 1)) a (preimageOpen A U₀) g₀)
    (hg₁ : A.borel.torsor.IsCrossed (r (AddMonoidAlgebra.single α 1)) a (preimageOpen A U₁) g₁)
    {Q Q' : overSections C.hom (U₀ ⊓ U₁) ⊗[k] A.borel.algebra}
    (hf : totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_left) f₀ -
        totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_right) f₁ =
      baseFunctions A (U₀ ⊓ U₁) Q * totalRes _ A.borel.torsor.proj.left
        (preimageOpen_mono A inf_le_left) (pullFixed A U₀ (lineFunction e₀)))
    (hg : totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_left) g₀ -
        totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_right) g₁ =
      baseFunctions A (U₀ ⊓ U₁) Q' * totalRes _ A.borel.torsor.proj.left
        (preimageOpen_mono A inf_le_left) (pullFixed A U₀ (lineFunction e₀))) :
    TensorProduct.lid k A.borel.algebra (ℓ.rTensor A.borel.algebra Q) =
      TensorProduct.lid k A.borel.algebra (ℓ.rTensor A.borel.algebra Q') := by
  obtain ⟨Q₀, hQ₀⟩ := exists_eq_baseFunctions_mul A hinj hr h₀ he₀ (hf₀.sub hg₀)
  obtain ⟨Q₁, hQ₁⟩ := exists_eq_baseFunctions_mul A hinj hr h₁ he₁ (hf₁.sub hg₁)
  set E₀ := totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_left)
    (pullFixed A U₀ (lineFunction e₀)) with hE₀
  have hunit : IsUnit E₀ := (he₀.map (pullFixed A U₀)).map _
  have e₀' := congrArg (totalRes _ A.borel.torsor.proj.left
    (preimageOpen_mono A (inf_le_left : U₀ ⊓ U₁ ≤ U₀))) hQ₀
  have e₁' := congrArg (totalRes _ A.borel.torsor.proj.left
    (preimageOpen_mono A (inf_le_right : U₀ ⊓ U₁ ≤ U₁))) hQ₁
  rw [map_sub, map_mul, totalRes_baseFunctions A (inf_le_left : U₀ ⊓ U₁ ≤ U₀), ← hE₀] at e₀'
  rw [map_sub, map_mul, totalRes_baseFunctions A (inf_le_right : U₀ ⊓ U₁ ≤ U₁),
    totalRes_pullFixed_frame heu, ← hE₀, ← mul_assoc, ← map_mul] at e₁'
  have key : Q - Q' = (curveRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).rTensor A.borel.algebra Q₀ -
      (curveRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).rTensor A.borel.algebra Q₁ * (u ⊗ₜ 1) := by
    refine baseFunctions_injective A h₀₁ (hunit.mul_right_cancel ?_)
    rw [map_sub, sub_mul, ← hf, ← hg, map_sub, sub_mul, ← e₀', ← e₁']
    ring
  have hz₀ : ∀ Q : overSections C.hom U₀ ⊗[k] A.borel.algebra, TensorProduct.lid k A.borel.algebra
      (ℓ.rTensor A.borel.algebra
        ((curveRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).rTensor _ Q)) = 0 := fun Q ↦ by
    induction Q using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]
    | tmul o z => rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hℓ₀, TensorProduct.zero_tmul,
        map_zero]
  have hz₁ : ∀ Q : overSections C.hom U₁ ⊗[k] A.borel.algebra, TensorProduct.lid k A.borel.algebra
      (ℓ.rTensor A.borel.algebra
        ((curveRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).rTensor _ Q * (u ⊗ₜ 1))) = 0 := fun Q ↦ by
    induction Q using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, add_mul, map_add, map_add, hx, hy, add_zero]
    | tmul o z => rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        LinearMap.rTensor_tmul, mul_comm, hℓ₁, TensorProduct.zero_tmul, map_zero]
  have := congrArg (fun x ↦ TensorProduct.lid k A.borel.algebra (ℓ.rTensor A.borel.algebra x)) key
  simp only [map_sub, hz₀, hz₁, sub_zero] at this
  exact sub_eq_zero.1 this

include heu he₀ he₁ hγ hinj hr in
/-- **A class is unique.** -/
theorem HasClass.unique (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
    (h₀₁ : IsAffineOpen (U₀ ⊓ U₁))
    (hℓ₀ : ∀ o, ℓ (curveRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) o) = 0)
    (hℓ₁ : ∀ o, ℓ (u * curveRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) o) = 0) {s t : A.borel.algebra}
    (hc : c = (show Γ(C.left, U₀ ⊓ U₁) from γ) •
      Scheme.Modules.sectionRes _ (inf_le_left : U₀ ⊓ U₁ ≤ U₀) e₀)
    (hs : HasClass (r (AddMonoidAlgebra.single α 1)) a U₀ U₁ c A s)
    (ht : HasClass (r (AddMonoidAlgebra.single α 1)) a U₀ U₁ c A t) : s = t := by
  obtain ⟨f₀, f₁, hf₀, hf₁, hf⟩ := hs
  obtain ⟨g₀, g₁, hg₀, hg₁, hg⟩ := ht
  subst hc
  rw [scalarFunctions_mul_pullFixed] at hf hg
  simpa [hγ] using lid_rTensor_eq_of_isCrossed heu he₀ he₁ A hinj hr h₀ h₁ h₀₁ hℓ₀ hℓ₁ hf₀ hf₁ hg₀
    hg₁ hf hg

variable [CharZero k] [Algebra.FiniteType k H] [DecidableEq X] {deg : X →+ ℤ}
  (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)

include he₀ hinj hr hA in
/-- Every point has crossed functions whose difference is a tensor times the frame. -/
theorem exists_isCrossed_sub_eq (ha : Coalgebra.comul (R := k) a =
      r (AddMonoidAlgebra.single α 1) ⊗ₜ[k] a + a ⊗ₜ[k] 1)
    (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) (h₀₁ : IsAffineOpen (U₀ ⊓ U₁))
    (σ₀ : openOver U₀ ⟶ F.tot) (hσ₀ : σ₀ ≫ F.proj = openι U₀)
    (σ₁ : openOver U₁ ⟶ F.tot) (hσ₁ : σ₁ ≫ F.proj = openι U₁) :
    ∃ (f₀ : borelFunctions A U₀) (f₁ : borelFunctions A U₁)
      (Q : overSections C.hom (U₀ ⊓ U₁) ⊗[k] A.borel.algebra),
      A.borel.torsor.IsCrossed (r (AddMonoidAlgebra.single α 1)) a (preimageOpen A U₀) f₀ ∧
        A.borel.torsor.IsCrossed (r (AddMonoidAlgebra.single α 1)) a (preimageOpen A U₁) f₁ ∧
        totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_left) f₀ -
            totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_right) f₁ =
          baseFunctions A (U₀ ⊓ U₁) Q * totalRes _ A.borel.torsor.proj.left
            (preimageOpen_mono A inf_le_left) (pullFixed A U₀ (lineFunction e₀)) := by
  obtain ⟨f₀, hf₀⟩ := exists_isCrossed_preimageOpen A hA hinj hr ha h₀ σ₀ hσ₀
  obtain ⟨f₁, hf₁⟩ := exists_isCrossed_preimageOpen A hA hinj hr ha h₁ σ₁ hσ₁
  obtain ⟨Q, hQ⟩ := exists_eq_baseFunctions_mul A hinj hr h₀₁
    (e := Scheme.Modules.sectionRes _ (inf_le_left : U₀ ⊓ U₁ ≤ U₀) e₀)
    (by rw [lineFunction_res]; exact he₀.map _)
    ((hf₀.res (preimageOpen_mono A (inf_le_left : U₀ ⊓ U₁ ≤ U₀))).sub
      (hf₁.res (preimageOpen_mono A (inf_le_right : U₀ ⊓ U₁ ≤ U₁))))
  rw [lineFunction_res, ← totalRes_pullFixed A inf_le_left] at hQ
  exact ⟨f₀, f₁, Q, hf₀, hf₁, hQ⟩

include heu he₀ hγ hinj hr hA in
/-- **Every point has a class.** -/
theorem exists_hasClass (ha : Coalgebra.comul (R := k) a =
      r (AddMonoidAlgebra.single α 1) ⊗ₜ[k] a + a ⊗ₜ[k] 1)
    (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) (h₀₁ : IsAffineOpen (U₀ ⊓ U₁))
    (σ₀ : openOver U₀ ⟶ F.tot) (hσ₀ : σ₀ ≫ F.proj = openι U₀)
    (σ₁ : openOver U₁ ⟶ F.tot) (hσ₁ : σ₁ ≫ F.proj = openι U₁)
    (hker : ∀ o, ℓ o = 0 → ∃ o₀ o₁, o =
      curveRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) o₀ - u * curveRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) o₁)
    (hc : c = (show Γ(C.left, U₀ ⊓ U₁) from γ) •
      Scheme.Modules.sectionRes _ (inf_le_left : U₀ ⊓ U₁ ≤ U₀) e₀) :
    ∃ s, HasClass (r (AddMonoidAlgebra.single α 1)) a U₀ U₁ c A s := by
  obtain ⟨f₀, f₁, Q, hf₀, hf₁, hQ⟩ :=
    exists_isCrossed_sub_eq he₀ A hinj hr hA ha h₀ h₁ h₀₁ σ₀ hσ₀ σ₁ hσ₁
  set E₀ := totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_left)
    (pullFixed A U₀ (lineFunction e₀)) with hE₀
  obtain ⟨s, Q₀, Q₁, rfl⟩ := exists_tensor_decomposition hγ hker Q
  refine ⟨s, f₀ + baseFunctions A U₀ (-Q₀) * pullFixed A U₀ (lineFunction e₀),
    f₁ + baseFunctions A U₁ (-Q₁) * pullFixed A U₁ (lineFunction e₁),
    hf₀.add_twisted (isTwisted_baseFunctions_mul A hinj hr e₀ _),
    hf₁.add_twisted (isTwisted_baseFunctions_mul A hinj hr e₁ _), ?_⟩
  subst hc
  rw [pullFixed_smul_frame, ← hE₀, map_add, map_add, map_mul, map_mul,
    totalRes_baseFunctions A inf_le_left, totalRes_baseFunctions A inf_le_right,
    totalRes_pullFixed_frame heu, ← hE₀, map_neg, map_neg, map_neg, map_neg]
  rw [map_sub, map_add, map_mul, show baseFunctions A (U₀ ⊓ U₁) (γ ⊗ₜ[k] s) =
    baseFunctions A (U₀ ⊓ U₁) (γ ⊗ₜ[k] 1) * scalarFunctions A (U₀ ⊓ U₁) s by
      rw [baseFunctions_tmul, baseFunctions_tmul, map_one, mul_one]] at hQ
  linear_combination hQ

end LanglandsStatement
