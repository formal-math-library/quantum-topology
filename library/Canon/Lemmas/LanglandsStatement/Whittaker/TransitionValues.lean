import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterPullback
import Canon.Lemmas.LanglandsStatement.Whittaker.PointValues
import Canon.Lemmas.LanglandsStatement.Whittaker.RadicalCoordinate

/-!
# The coordinate of the transition of a point of `Bun_{N,F}`

On two charts of the curve a point of `Bun_{N,F}` is given by a point `g` of the unipotent radical
on the overlap. Crossed functions for a simple root on the two pieces, whose difference is `s` times
a section of the line of the root, give the value of the coordinate of the root at `g`: up to a Čech
difference it is the value of the section times `-s`.

## Main results

* `LanglandsStatement.exists_coordinate_eq`: the value.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra BunUnipotent
open HopfAlgebra.BorelTorus BunUnipotent.Cospan PositiveGradedBialgebra
open scoped TensorProduct

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

section Values

variable {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor P.torusGroup C} {A : BunUnipotentPoint P C F} {U : C.left.Opens}
  {R : CommAlgCat.{u} k} {x : affineBase R ⟶ A.borel.torsor.tot}
  {hx : ⊤ ≤ (x ≫ A.borel.torsor.proj).left ⁻¹ᵁ preimageOpen A U}

/-- The values of a function pulled back from the fixed bundle. -/
theorem valueAt_pullFixed (hx' : ⊤ ≤ ((x ≫ A.toFixed) ≫ F.proj).left ⁻¹ᵁ U)
    (f : totalSections C.hom F.proj.left U) :
    valueAt x hx (pullFixed A U f) = valueAt (x ≫ A.toFixed) hx' f :=
  BunG.specPullback_overMap f

/-- The values of the scalars. -/
theorem valueAt_scalarFunctions {φ : A.borel.algebra ⟶ R}
    (h : x ≫ A.borel.torsor.proj ≫ snd C (affineBase A.borel.algebra) = affineMap φ)
    (s : A.borel.algebra) : valueAt x hx (scalarFunctions A U s) = φ s := by
  have h' : x.left ≫ (A.borel.torsor.proj ≫ snd C (affineBase A.borel.algebra)).left =
      Spec.map (CommRingCat.ofHom φ.hom.toRingHom) := congrArg CommaMorphism.left h
  have hh : (A.borel.torsor.proj ≫ snd C (affineBase A.borel.algebra)).left ≫
      Spec.map (CommRingCat.ofHom (algebraMap k A.borel.algebra)) =
        A.borel.torsor.proj.left ≫ (C ⊗ affineBase A.borel.algebra).hom :=
    (Over.w (A.borel.torsor.proj ≫ snd C (affineBase A.borel.algebra))).trans
      (Over.w A.borel.torsor.proj).symm
  exact (BunG.specPullback_overMap (hh := hh) (toSpecSections A.borel.algebra s)).trans
    (BunG.specPullback_toSpecSections φ.hom h' s)

end Values

variable {P : Pinning k H X} {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor P.toBorelTorus.torusGroup C} {R₀ R₁ R : CommAlgCat.{u} k}
  {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R} {c : TwoCharts X C F R₀ R₁ R a₀ a₁} {U₀ U₁ : C.left.Opens}
  (h₀ : ⊤ ≤ c.chart₀.left ⁻¹ᵁ U₀) (h₁ : ⊤ ≤ c.chart₁.left ⁻¹ᵁ U₁)

include h₀ h₁ in
/-- The overlap of the charts. -/
theorem top_le_overlap : ⊤ ≤ ((affineMap a₀ ≫ c.sect₀) ≫ F.proj).left ⁻¹ᵁ (U₀ ⊓ U₁) := by
  rw [Category.assoc, c.sect₀_proj]
  refine fun x _ ↦ ⟨h₀ trivial, ?_⟩
  have h := congrArg CommaMorphism.left c.isPullback.w
  change (affineMap a₀ ≫ c.chart₀).left x ∈ U₁
  rw [c.isPullback.w]
  exact h₁ trivial

variable {α : X} {ξ a : H ⧸ P.borel} (ha : IsSimpleRootCoordinate P α ξ a)
  (hξ : P.toBorelTorus.radicalRestriction ξ = 1) {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel}
  {A : BunUnipotentPoint P.toBorelTorus C F}
  {x₀ : (c.frame A.borel.algebra).piece₀ ⟶ A.borel.torsor.tot}
  {x₁ : (c.frame A.borel.algebra).piece₁ ⟶ A.borel.torsor.tot}
  {g : Points k (H ⧸ P.radical) (R ⊗[k] A.borel.algebra)}
  (hE : (c.frame A.borel.algebra).IsTransition (borelProjection r) P.toBorelTorus.torusInclusion
    P.toBorelTorus.radicalInclusion A.borel.torsor A.toFixed x₀ x₁
      (radicalPoint ((chartFunctor R).obj A.borel.algebra) g))
  {f₀ : borelFunctions A U₀} {f₁ : borelFunctions A U₁} (hf₁ : IsUnitLift A ξ a U₁ f₁)

include hE ha hξ hf₁ in
/-- **The coordinate of the transition of a point**, when the crossed functions differ by a
combination of sections. -/
theorem exists_coordinate_eq_sum {n : ℕ} {s : Fin n → A.borel.algebra}
    {q : Fin n → Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁)}
    (hf : totalRes _ A.borel.torsor.proj.left
            ((TopologicalSpace.Opens.map (fst C _).left.base).map (homOfLE inf_le_left)).le f₀ -
          totalRes _ A.borel.torsor.proj.left
            ((TopologicalSpace.Opens.map (fst C _).left.base).map (homOfLE inf_le_right)).le f₁ =
        ∑ j, scalarFunctions A (U₀ ⊓ U₁) (s j) * pullFixed A (U₀ ⊓ U₁) (lineFunction (q j))) :
    ∃ (φ₀ : R₀ ⊗[k] A.borel.algebra) (φ₁ : R₁ ⊗[k] A.borel.algebra),
      pointHom g (P.toBorelTorus.radicalRestriction a) =
        (chartMap a₀).app A.borel.algebra φ₀ -
          (c.point (Multiplicative.ofAdd α) ⊗ₜ 1) * (chartMap a₁).app A.borel.algebra φ₁ -
            ∑ j, valueAt (affineMap a₀ ≫ c.sect₀) (top_le_overlap h₀ h₁) (lineFunction (q j)) ⊗ₜ
              s j := by
  let T := A.borel.torsor
  let S := (chartFunctor R).obj A.borel.algebra
  obtain ⟨β, hβ, hβξ, hβa⟩ := ha.exists_mul_point hξ (S := S) g
    ((chartLeft R A.borel.algebra).hom.toRingHom.toMonoidHom.comp c.point)
  rw [← affineMap_charPoint] at hβ
  replace hβξ : β ξ = c.point (Multiplicative.ofAdd α) ⊗ₜ 1 := hβξ
  have hx₀ : ⊤ ≤ (x₀ ≫ T.proj).left ⁻¹ᵁ preimageOpen A U₀ := by
    intro x _
    change ((x₀ ≫ T.proj) ≫ fst C _).left x ∈ U₀
    rw [hE.lift₀_proj]
    change (chartIncl c.chart₀ A.borel.algebra ≫ fst C _).left x ∈ U₀
    rw [chartIncl_fst]
    exact h₀ trivial
  have hx₁ : ⊤ ≤ (x₁ ≫ T.proj).left ⁻¹ᵁ preimageOpen A U₁ := by
    intro x _
    change ((x₁ ≫ T.proj) ≫ fst C _).left x ∈ U₁
    rw [hE.lift₁_proj]
    change (chartIncl c.chart₁ A.borel.algebra ≫ fst C _).left x ∈ U₁
    rw [chartIncl_fst]
    exact h₁ trivial
  let y₀ : affineBase S ⟶ T.tot := affineMap ((chartMap a₀).app A.borel.algebra) ≫ x₀
  let y₁ : affineBase S ⟶ T.tot := affineMap ((chartMap a₁).app A.borel.algebra) ≫ x₁
  have hy : y₁ = lift y₀ (algHomEquivSpec β) ≫ T.act := hE.transition.trans (by rw [hβ])
  have hpt : y₀ ≫ A.toFixed = affineMap (chartLeft R A.borel.algebra) ≫ affineMap a₀ ≫ c.sect₀ := by
    have h := congrArg (affineMap ((chartMap a₀).app A.borel.algebra) ≫ ·) hE.lift₀_map
    refine (Category.assoc _ _ _).trans (h.trans ?_)
    change affineMap _ ≫ affineMap _ ≫ c.sect₀ = _
    rw [← affineMap_comp_assoc, chartLeft_chartMap, affineMap_comp_assoc]
  have hy₀' : ⊤ ≤ ((y₀ ≫ A.toFixed) ≫ F.proj).left ⁻¹ᵁ (U₀ ⊓ U₁) := by
    rw [hpt]
    exact fun x _ ↦ top_le_overlap h₀ h₁ trivial
  have hy₀ : ⊤ ≤ (y₀ ≫ T.proj).left ⁻¹ᵁ preimageOpen A (U₀ ⊓ U₁) := by
    have h : (y₀ ≫ A.toFixed) ≫ F.proj = (y₀ ≫ T.proj) ≫ fst C _ :=
      (Category.assoc _ _ _).trans
        ((congrArg (y₀ ≫ ·) A.fixed.comp_proj).trans (Category.assoc _ _ _).symm)
    rw [h] at hy₀'
    exact hy₀'
  have hy₁ : ⊤ ≤ (y₁ ≫ T.proj).left ⁻¹ᵁ preimageOpen A (U₀ ⊓ U₁) := by
    have h : y₁ ≫ T.proj = y₀ ≫ T.proj :=
      (congrArg (· ≫ T.proj) hy).trans (T.lift_act_proj y₀ (algHomEquivSpec β))
    rw [h]
    exact hy₀
  have hy₁' : ⊤ ≤ ((lift y₀ (algHomEquivSpec β) ≫ T.act) ≫ T.proj).left ⁻¹ᵁ
      preimageOpen A (U₀ ⊓ U₁) := hy ▸ hy₁
  have e₁ := (IsCrossed.res (preimageOpen_mono A inf_le_right) hf₁).valueAt_act
    (x := y₀) (hx := hy₀) β hy₁'
  rw [valueAt_congr hy.symm hy₁] at e₁
  have e₂ := congrArg (valueAt y₀ hy₀) hf
  have hsnd : y₀ ≫ T.proj ≫ snd C (affineBase A.borel.algebra) =
      affineMap (chartRight R A.borel.algebra) := by
    refine (Category.assoc _ _ _).trans ((congrArg (affineMap _ ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd C _) hE.lift₀_proj))).trans ?_)
    change affineMap _ ≫ chartIncl c.chart₀ A.borel.algebra ≫ snd C _ = _
    rw [chartIncl_snd, ← affineMap_comp, chartRight_chartMap]
  have hv (j) : valueAt y₀ hy₀ (scalarFunctions A (U₀ ⊓ U₁) (s j) *
      pullFixed A (U₀ ⊓ U₁) (lineFunction (q j))) =
        valueAt (affineMap a₀ ≫ c.sect₀) (top_le_overlap h₀ h₁) (lineFunction (q j)) ⊗ₜ s j := by
    rw [map_mul, valueAt_pullFixed hy₀', valueAt_congr hpt (by rw [← hpt]; exact hy₀'),
      valueAt_comp (x := affineMap a₀ ≫ c.sect₀) (hx := top_le_overlap h₀ h₁),
      valueAt_scalarFunctions hsnd]
    exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [one_mul, mul_one])
  rw [map_sub, map_sum, Finset.sum_congr rfl fun j _ ↦ hv j] at e₂
  have hz₀ : ⊤ ≤ (y₀ ≫ T.proj).left ⁻¹ᵁ preimageOpen A U₀ := fun x _ ↦ (hy₀ trivial).1
  have hz₁ : ⊤ ≤ (y₁ ≫ T.proj).left ⁻¹ᵁ preimageOpen A U₁ := fun x _ ↦ (hy₁ trivial).2
  have hf₀' : valueAt y₀ hy₀ (totalRes _ T.proj.left (preimageOpen_mono A inf_le_left) f₀) =
      (chartMap a₀).app A.borel.algebra (valueAt x₀ hx₀ f₀) := by
    rw [valueAt_totalRes (hx := hz₀)]
    exact valueAt_comp ((chartMap a₀).app A.borel.algebra) hz₀ f₀
  have hf₁' : valueAt y₁ hy₁ (totalRes _ T.proj.left (preimageOpen_mono A inf_le_right) f₁) =
      (chartMap a₁).app A.borel.algebra (valueAt x₁ hx₁ f₁) := by
    rw [valueAt_totalRes (hx := hz₁)]
    exact valueAt_comp ((chartMap a₁).app A.borel.algebra) hz₁ f₁
  refine ⟨valueAt x₀ hx₀ f₀, valueAt x₁ hx₁ f₁, ?_⟩
  rw [← hβa, ← hβξ, ← hf₀', ← hf₁']
  rw [← e₂, ← e₁]
  ring

include hE ha hξ hf₁ in
/-- **The coordinate of the transition of a point.** -/
theorem exists_coordinate_eq {s : A.borel.algebra}
    {q : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁)}
    (hf : totalRes _ A.borel.torsor.proj.left
            ((TopologicalSpace.Opens.map (fst C _).left.base).map (homOfLE inf_le_left)).le f₀ -
          totalRes _ A.borel.torsor.proj.left
            ((TopologicalSpace.Opens.map (fst C _).left.base).map (homOfLE inf_le_right)).le f₁ =
        scalarFunctions A (U₀ ⊓ U₁) s * pullFixed A (U₀ ⊓ U₁) (lineFunction q)) :
    ∃ (φ₀ : R₀ ⊗[k] A.borel.algebra) (φ₁ : R₁ ⊗[k] A.borel.algebra),
      pointHom g (P.toBorelTorus.radicalRestriction a) =
        (chartMap a₀).app A.borel.algebra φ₀ -
          (c.point (Multiplicative.ofAdd α) ⊗ₜ 1) * (chartMap a₁).app A.borel.algebra φ₁ -
            valueAt (affineMap a₀ ≫ c.sect₀) (top_le_overlap h₀ h₁) (lineFunction q) ⊗ₜ s := by
  simpa using exists_coordinate_eq_sum h₀ h₁ ha hξ hE hf₁ (n := 1) (s := fun _ ↦ s)
    (q := fun _ ↦ q) (by simpa using hf)

end LanglandsStatement
