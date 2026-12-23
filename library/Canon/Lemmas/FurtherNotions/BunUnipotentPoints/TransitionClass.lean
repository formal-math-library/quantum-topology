import Canon.Lemmas.FurtherNotions.BunUnipotentPoints.Extensions
import Canon.Lemmas.FurtherNotions.BunUnipotentPoints.Frames
import Canon.Lemmas.FurtherNotions.BunUnipotentPoints.Transitions
import Canon.Lemmas.FurtherNotions.BunUnipotentPoints.UnitFrames

/-!
# The class of a point and its transition point

Over two affine charts a point of `Bun_{N,F}` has a transition point in the unipotent group, and the
multiple of an extension given by the point is a class of a cocycle. The two are related by an
equation over the overlap of the charts.

## Main results

* `FurtherNotions.BunUnipotent.overlapValue_notMem_range`: the value of a cocycle is no difference.
* `FurtherNotions.BunUnipotent.exists_eq_transition`: the class of a point in its transition point.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory MonoidalCategory AlgebraicGeometry ClassicalLanglands
open BunUnipotent BunUnipotent.Cospan HopfAlgebra HopfAlgebra.BorelTorus LanglandsStatement
open AlgebraicGeometry.SplitTorus CurveBridge PositiveGradedBialgebra
open AlgebraicGeometry.Scheme.Modules (sectionRes)
open scoped TensorProduct MonObj

namespace FurtherNotions.BunUnipotent

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C} {U₀ U₁ : C.left.Opens}
  (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) (h₀₁ : IsAffineOpen (U₀ ⊓ U₁))
  (c : TwoCharts X C F (chartAlg C.hom U₀) (chartAlg C.hom U₁) (chartAlg C.hom (U₀ ⊓ U₁))
    (chartAlgRes C.hom inf_le_left) (chartAlgRes C.hom inf_le_right))
  (hc₀ : c.chart₀ = chartι h₀) (hc₁ : c.chart₁ = chartι h₁)

omit [IsAlgClosed k] in
/-- The difference of two functions on the charts. -/
theorem lineDifference_apply {R₀ R₁ R : CommAlgCat.{u} k} (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R) (t : R)
    (x : R₀) (y : R₁) : lineDifference a₀ a₁ t (x, y) = a₀ x - t * a₁ y :=
  (sub_eq_add_neg _ _).symm

/-- The section on the overlap. -/
abbrev overlapSection : affineBase (chartAlg C.hom (U₀ ⊓ U₁)) ⟶ F.tot :=
  affineMap (chartAlgRes C.hom inf_le_left) ≫ c.sect₀

include hc₀ in
/-- The section on the overlap lies over it. -/
theorem overlapSection_proj : overlapSection c ≫ F.proj = chartι h₀₁ := by
  rw [Category.assoc, c.sect₀_proj, hc₀]
  exact chartRes_chartι h₀ h₀₁ inf_le_left

/-- The value of a section of the line of a character on the overlap. -/
def overlapValue {α : X} (z : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁)) :
    chartAlg C.hom (U₀ ⊓ U₁) :=
  valueAt (E := F) (overlapSection c)
    (le_preimage_of_section h₀₁ (overlapSection_proj h₀ h₀₁ c hc₀)) (lineFunction z)

include h₁ hc₁ in
/-- A section that is no difference has a value that is no difference. -/
theorem overlapValue_notMem_range {α : X}
    {z : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁)}
    (hz : ∀ p q, sectionRes _ inf_le_left p - sectionRes _ inf_le_right q ≠ z) :
    overlapValue h₀ h₀₁ c hc₀ z ∉ LinearMap.range (lineDifference (chartAlgRes C.hom inf_le_left)
      (chartAlgRes C.hom inf_le_right) (c.point (Multiplicative.ofAdd α))) := by
  rintro ⟨⟨b₀, b₁⟩, hb⟩
  have hσ₀ : c.sect₀ ≫ F.proj = chartι h₀ := c.sect₀_proj.trans hc₀
  have hσ₁ : c.sect₁ ≫ F.proj = chartι h₁ := c.sect₁_proj.trans hc₁
  have hσ := overlapSection_proj h₀ h₀₁ c hc₀
  obtain ⟨e₀, -, hv₀⟩ := exists_unitFrame h₀ hσ₀ α
  obtain ⟨e₁, -, hv₁⟩ := exists_unitFrame h₁ hσ₁ α
  obtain ⟨e, he, hv⟩ := exists_unitFrame h₀₁ hσ α
  let L := F.associatedBundle (FDComod.character k α)
  let p : Γ(L, U₀) := (show Γ(C.left, U₀) from b₀) • e₀
  let q : Γ(L, U₁) := (show Γ(C.left, U₁) from b₁) • e₁
  have hp₁ := le_preimage_of_section h₀₁ hσ
  have hp₂ : ⊤ ≤ (overlapSection c).left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U₀) :=
    hp₁.trans fun _ hx => inf_le_left (a := U₀) (b := U₁) hx
  have hV₀ : overlapValue h₀ h₀₁ c hc₀ (sectionRes L inf_le_left p) =
      chartAlgRes C.hom inf_le_left b₀ := by
    unfold overlapValue
    rw [lineFunction_res, valueAt_totalRes inf_le_left _ _ hp₂,
      valueAt_affineMap (chartAlgRes C.hom inf_le_left) c.sect₀ _ rfl
        (le_preimage_of_section h₀ hσ₀)]
    exact congrArg _ (hv₀ b₀)
  let σ' : affineBase (chartAlg C.hom (U₀ ⊓ U₁)) ⟶ F.tot :=
    affineMap (chartAlgRes C.hom inf_le_right) ≫ c.sect₁
  have hσ' : σ' ≫ F.proj = chartι h₀₁ := by
    rw [Category.assoc, hσ₁]
    exact chartRes_chartι h₁ h₀₁ inf_le_right
  have hp₃ := le_preimage_of_section h₀₁ hσ'
  have hp₄ : ⊤ ≤ σ'.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U₁) :=
    hp₃.trans fun _ hx => inf_le_right (a := U₀) (b := U₁) hx
  have hV₁ : overlapValue h₀ h₀₁ c hc₀ (sectionRes L inf_le_right q) =
      chartAlgRes C.hom inf_le_right b₁ * c.point (Multiplicative.ofAdd α) := by
    unfold overlapValue
    rw [← valueAt_lineFunction _ _ σ' c.point c.transition hp₁ hp₃,
      lineFunction_res, valueAt_totalRes inf_le_right _ _ hp₄,
      valueAt_affineMap (chartAlgRes C.hom inf_le_right) c.sect₁ _ rfl
        (le_preimage_of_section h₁ hσ₁)]
    exact congrArg (fun b => chartAlgRes C.hom inf_le_right b * _) (hv₁ b₁)
  obtain ⟨o, ho⟩ := (he (U₀ ⊓ U₁) le_rfl).2
    (sectionRes L inf_le_left p - sectionRes L inf_le_right q - z)
  have hsub : ∀ s t : Γ(L, U₀ ⊓ U₁), overlapValue h₀ h₀₁ c hc₀ (s - t) =
      overlapValue h₀ h₀₁ c hc₀ s - overlapValue h₀ h₀₁ c hc₀ t := fun s t => by
    unfold overlapValue
    rw [lineFunction_sub, map_sub]
  have hoe : o • e = sectionRes L inf_le_left p - sectionRes L inf_le_right q - z :=
    (congrArg (o • ·) (Scheme.Modules.sectionRes_self L e).symm).trans ho
  have h0 : o = 0 := by
    refine (hv o).symm.trans ?_
    change overlapValue h₀ h₀₁ c hc₀ (o • e) = 0
    rw [hoe, hsub, hsub, hV₀, hV₁, ← hb, lineDifference_apply]
    ring
  rw [h0] at hoe
  exact hz p q (sub_eq_zero.1 (hoe.symm.trans (zero_smul Γ(C.left, U₀ ⊓ U₁) e)))

/-- A point of the bundle over an affine open lies over it. -/
theorem le_preimage_of_chart {y : BunUnipotentPoint P C F} {U : C.left.Opens} (hU : IsAffineOpen U)
    {B : CommAlgCat.{u} k} (x : affineBase B ⟶ y.borel.torsor.tot)
    (ψ : affineBase B ⟶ affineBase (chartAlg C.hom U))
    (e : x ≫ y.borel.torsor.proj ≫ fst C (affineBase y.borel.algebra) = ψ ≫ chartι hU) :
    ⊤ ≤ x.left ⁻¹ᵁ (y.borel.torsor.proj.left ⁻¹ᵁ preimageOpen y U) := by
  have h : x.left ≫ y.borel.torsor.proj.left ≫ (fst C (affineBase y.borel.algebra)).left =
      ψ.left ≫ hU.fromSpec := congrArg CommaMorphism.left e
  have h₁ : (ψ.left ≫ hU.fromSpec) ⁻¹ᵁ U = ⊤ :=
    (Scheme.Hom.comp_preimage _ _ _).trans (congrArg (ψ.left ⁻¹ᵁ ·) hU.fromSpec_preimage_self)
  exact ((congrArg (· ⁻¹ᵁ U) h).trans h₁).ge

omit [IsAlgClosed k] in
/-- The restriction of a map on a chart of the product with a parameter. -/
theorem chartMap_chartLeft {R R' : CommAlgCat.{u} k} (a : R ⟶ R')
    {Z : Over (Spec (CommRingCat.of k))} {j : affineBase R ⟶ Z} {j' : affineBase R' ⟶ Z}
    (e : affineMap a ≫ j = j') (B : CommAlgCat.{u} k) :
    affineMap ((chartMap a).app B) ≫ affineMap (chartLeft R B) ≫ j =
      affineMap (chartLeft R' B) ≫ j' := by
  rw [← affineMap_comp_assoc, chartLeft_chartMap, affineMap_comp_assoc, e]

omit [IsAlgClosed k] in
/-- The restriction of a chart of the curve, on the product with a parameter. -/
theorem chartMap_chartι {U V : C.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (B : CommAlgCat.{u} k) :
    affineMap ((chartMap (chartAlgRes C.hom h)).app B) ≫
      affineMap (chartLeft (chartAlg C.hom U) B) ≫ chartι hU =
        affineMap (chartLeft (chartAlg C.hom V) B) ≫ chartι hV :=
  chartMap_chartLeft (chartAlgRes C.hom h) (chartRes_chartι hU hV h) B

/-- A point of a preimage. -/
theorem le_preimage_mono {y : BunUnipotentPoint P C F} {U V : C.left.Opens} (h : V ≤ U)
    {D : CommAlgCat.{u} k} {p : affineBase D ⟶ y.borel.torsor.tot}
    (hp : ⊤ ≤ p.left ⁻¹ᵁ (y.borel.torsor.proj.left ⁻¹ᵁ preimageOpen y V)) :
    ⊤ ≤ p.left ⁻¹ᵁ (y.borel.torsor.proj.left ⁻¹ᵁ preimageOpen y U) :=
  hp.trans fun _ hx => h hx

/-- The values of the crossed functions of a class. -/
theorem exists_valueAt_eq {y : BunUnipotentPoint P C F} {α : X} {ξ a : H ⧸ P.borel}
    (hξ : Coalgebra.comul (R := k) ξ = ξ ⊗ₜ[k] ξ)
    (hξT : Ideal.Quotient.liftₐ P.borel (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
      P.borel_le_ker_torus ξ = AddMonoidAlgebra.single α 1)
    (ha : Coalgebra.comul (R := k) a = ξ ⊗ₜ[k] a + a ⊗ₜ[k] 1)
    (haT : Ideal.Quotient.liftₐ P.borel (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
      P.borel_le_ker_torus a = 0)
    {z : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁)} {s : y.borel.algebra}
    (hs : HasClass ξ a U₀ U₁ z y s) {D : CommAlgCat.{u} k}
    {p p' : affineBase D ⟶ y.borel.torsor.tot} {q : affineBase D ⟶ F.tot} (e : p ≫ y.toFixed = q)
    {σ : y.borel.algebra ⟶ D}
    (hσ : p ≫ y.borel.torsor.proj ≫ snd C (affineBase y.borel.algebra) = affineMap σ)
    {n : Points k (H ⧸ P.radical) D}
    (hn : n.val.ofConv (Ideal.Quotient.factorₐ k P.isUnipotentRadical.1.1 ξ) = 1)
    {t : Multiplicative X →* D}
    (ht : p' = lift p ((BorelTorus.radicalPoint D n ≫ P.radicalInclusion) *
      (charPoint t ≫ P.torusInclusion)) ≫ y.borel.torsor.act)
    (hp : ⊤ ≤ p.left ⁻¹ᵁ (y.borel.torsor.proj.left ⁻¹ᵁ preimageOpen y (U₀ ⊓ U₁)))
    (hp' : ⊤ ≤ p'.left ⁻¹ᵁ (y.borel.torsor.proj.left ⁻¹ᵁ preimageOpen y (U₀ ⊓ U₁)))
    (hq : ⊤ ≤ q.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ (U₀ ⊓ U₁))) :
    ∃ (f₀ : borelFunctions y U₀) (f₁ : borelFunctions y U₁),
      valueAt p (le_preimage_mono inf_le_left hp) f₀ -
        t (Multiplicative.ofAdd α) * valueAt p' (le_preimage_mono inf_le_right hp') f₁ =
      n.val.ofConv (Ideal.Quotient.factorₐ k P.isUnipotentRadical.1.1 a) +
        σ s * valueAt (E := F) q hq (lineFunction z) := by
  obtain ⟨f₀, f₁, -, hf₁, hf⟩ := hs
  refine ⟨f₀, f₁, ?_⟩
  have h := congrArg (valueAt p hp) hf
  rw [map_sub, map_mul, valueAt_scalarFunctions p hp σ hσ s, valueAt_pullFixed p q e hp hq,
    valueAt_totalRes _ p hp (le_preimage_mono inf_le_left hp),
    valueAt_totalRes _ p hp (le_preimage_mono inf_le_right hp),
    ← valueAt_of_transition hξ hξT ha haT hf₁ p p' n hn t ht _ (le_preimage_mono inf_le_right hp')]
    at h
  rw [← h]
  ring

section Points

variable {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}
  (c : TwoCharts X C F R₀ R₁ R a₀ a₁) {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel}

/-- The two lifts of the sections of the torus bundle, as points of the bundle. -/
theorem HasTransition.exists_points {y : BunUnipotentPoint P C F}
    {g : Points k (H ⧸ P.radical) ((chartFunctor R).obj y.borel.algebra)}
    (hy : HasTransition c r y g) :
    ∃ (x₀ : affineBase ((chartFunctor R₀).obj y.borel.algebra) ⟶ y.borel.torsor.tot)
      (x₁ : affineBase ((chartFunctor R₁).obj y.borel.algebra) ⟶ y.borel.torsor.tot),
      x₀ ≫ y.borel.torsor.proj = chartIncl c.chart₀ y.borel.algebra ∧
      x₁ ≫ y.borel.torsor.proj = chartIncl c.chart₁ y.borel.algebra ∧
      x₀ ≫ y.toFixed = affineMap (chartLeft R₀ y.borel.algebra) ≫ c.sect₀ ∧
      affineMap ((chartMap a₁).app y.borel.algebra) ≫ x₁ =
        lift (affineMap ((chartMap a₀).app y.borel.algebra) ≫ x₀)
          ((radicalPoint _ g ≫ P.radicalInclusion) *
            (charPoint ((chartLeft R y.borel.algebra).hom.toRingHom.toMonoidHom.comp c.point) ≫
              P.torusInclusion)) ≫ y.borel.torsor.act := by
  obtain ⟨x₀, x₁, h⟩ := hy
  refine ⟨x₀, x₁, h.lift₀_proj, h.lift₁_proj, h.lift₀_map, ?_⟩
  rw [← affineMap_charPoint]
  exact h.transition

end Points

variable {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel}

include h₁ hc₁ in
/-- **The class of a point in its transition point.** -/
theorem exists_eq_transition {y : BunUnipotentPoint P C F}
    {g : Points k (H ⧸ P.radical) ((chartFunctor (chartAlg C.hom (U₀ ⊓ U₁))).obj y.borel.algebra)}
    (hy : HasTransition c r y g) {α : X} {ξ a : H ⧸ P.borel}
    (hξ : Coalgebra.comul (R := k) ξ = ξ ⊗ₜ[k] ξ)
    (hξT : Ideal.Quotient.liftₐ P.borel (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
      P.borel_le_ker_torus ξ = AddMonoidAlgebra.single α 1)
    (ha : Coalgebra.comul (R := k) a = ξ ⊗ₜ[k] a + a ⊗ₜ[k] 1)
    (haT : Ideal.Quotient.liftₐ P.borel (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
      P.borel_le_ker_torus a = 0)
    (hg : g.val.ofConv (Ideal.Quotient.factorₐ k P.isUnipotentRadical.1.1 ξ) = 1)
    {z : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁)} {s : y.borel.algebra}
    (hs : HasClass ξ a U₀ U₁ z y s) :
    ∃ b₀ b₁, (chartMap (chartAlgRes C.hom (inf_le_left : U₀ ⊓ U₁ ≤ U₀))).app y.borel.algebra b₀ -
        chartLeft _ y.borel.algebra (c.point (Multiplicative.ofAdd α)) *
          (chartMap (chartAlgRes C.hom (inf_le_right : U₀ ⊓ U₁ ≤ U₁))).app y.borel.algebra b₁ =
      g.val.ofConv (Ideal.Quotient.factorₐ k P.isUnipotentRadical.1.1 a) +
        chartRight _ y.borel.algebra s *
          chartLeft _ y.borel.algebra (overlapValue h₀ h₀₁ c hc₀ z) := by
  obtain ⟨x₀, x₁, hx₀, hx₁, hm, ht⟩ := hy.exists_points
  have q₀ : x₀ ≫ y.borel.torsor.proj ≫ fst C (affineBase y.borel.algebra) =
      affineMap (chartLeft _ y.borel.algebra) ≫ chartι h₀ := by
    rw [reassoc_of% hx₀, chartIncl_fst, hc₀]
  have q₁ : x₁ ≫ y.borel.torsor.proj ≫ fst C (affineBase y.borel.algebra) =
      affineMap (chartLeft _ y.borel.algebra) ≫ chartι h₁ := by
    rw [reassoc_of% hx₁, chartIncl_fst, hc₁]
  have hp := le_preimage_of_chart h₀₁ (affineMap ((chartMap (chartAlgRes C.hom inf_le_left)).app
    y.borel.algebra) ≫ x₀) (affineMap (chartLeft _ y.borel.algebra))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) q₀).trans
      (chartMap_chartι h₀ h₀₁ inf_le_left _)))
  have hp' := le_preimage_of_chart h₀₁ (affineMap ((chartMap (chartAlgRes C.hom inf_le_right)).app
    y.borel.algebra) ≫ x₁) (affineMap (chartLeft _ y.borel.algebra))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) q₁).trans
      (chartMap_chartι h₁ h₀₁ inf_le_right _)))
  have hσ := le_preimage_of_section h₀₁ (overlapSection_proj h₀ h₀₁ c hc₀)
  have hq : ⊤ ≤ (affineMap (chartLeft _ y.borel.algebra) ≫ overlapSection c).left ⁻¹ᵁ
      (F.proj.left ⁻¹ᵁ (U₀ ⊓ U₁)) := fun x _ => hσ (Set.mem_univ _)
  have hx₀' := le_preimage_of_chart h₀ x₀ _ q₀
  have hx₁' := le_preimage_of_chart h₁ x₁ _ q₁
  obtain ⟨f₀, f₁, h⟩ := exists_valueAt_eq hξ hξT ha haT hs
    (q := affineMap (chartLeft _ y.borel.algebra) ≫ overlapSection c)
    (σ := chartRight _ y.borel.algebra)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hm).trans
      (chartMap_chartLeft (chartAlgRes C.hom inf_le_left) rfl _)))
    (by rw [Category.assoc, reassoc_of% hx₀, chartIncl_snd, ← BunUnipotent.affineMap_comp,
          chartRight_chartMap])
    hg ht hp hp' hq
  have e₀ := valueAt_affineMap (E := y.borel.torsor) (U := preimageOpen y U₀)
    ((chartMap (chartAlgRes C.hom inf_le_left)).app y.borel.algebra) x₀ _ rfl hx₀'
    (le_preimage_mono inf_le_left hp) f₀
  have e₁ := valueAt_affineMap (E := y.borel.torsor) (U := preimageOpen y U₁)
    ((chartMap (chartAlgRes C.hom inf_le_right)).app y.borel.algebra) x₁ _ rfl hx₁'
    (le_preimage_mono inf_le_right hp') f₁
  have e₂ := valueAt_affineMap (E := F) (U := U₀ ⊓ U₁) (chartLeft _ y.borel.algebra)
    (overlapSection c) _ rfl hσ hq (lineFunction z)
  exact ⟨valueAt x₀ hx₀' f₀, valueAt x₁ hx₁' f₁, (congrArg₂ (· - chartLeft _ y.borel.algebra
    (c.point (Multiplicative.ofAdd α)) * ·) e₀ e₁).symm.trans (h.trans (congrArg (_ + _ * ·) e₂))⟩

end FurtherNotions.BunUnipotent

end
