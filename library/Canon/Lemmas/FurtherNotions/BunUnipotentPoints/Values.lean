import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Functions
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalPoints
import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterLifts

/-!
# Values of crossed functions on a torsor

A function on a torsor has a value at every point of it with values in an algebra. For a function
with `ξ (g) f (p g) + a (g) = f (p)` the values at `p` and `p g` are related by this equation.

## Main results

* `FurtherNotions.BunUnipotent.valueAt`: the value of a function at a point.
* `FurtherNotions.BunUnipotent.valueAt_of_transition`: the values of a crossed function.
-/

noncomputable section

universe u

open CategoryTheory Limits CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open ClassicalLanglands.BunG BunUnipotent BunUnipotent.Cospan HopfAlgebra PositiveGradedBialgebra
open scoped TensorProduct MonObj

namespace FurtherNotions.BunUnipotent

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y : Over (Spec (CommRingCat.of k))}
  {E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {U : Y.left.Opens}

/-- A function on a torsor pulled back along a map to the torsor. -/
def pullTotal {Z : Over (Spec (CommRingCat.of k))} (p : Z ⟶ E.tot)
    (hp : ⊤ ≤ p.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U)) :
    totalSections Y.hom E.proj.left U →ₐ[k] overSections Z.hom ⊤ :=
  overMap p.left (by rw [Over.w E.proj, Over.w p]) hp

/-- Pulling a crossed function back along the translate of a map. -/
theorem pullTotal_of_isCrossed {ξ a : H} {f : totalSections Y.hom E.proj.left U}
    (hf : E.IsCrossed ξ a U f) {Z : Over (Spec (CommRingCat.of k))} (p p' : Z ⟶ E.tot)
    (b : Z ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    (e : p' = lift p b ≫ E.act) (hp : ⊤ ≤ p.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U))
    (hp' : ⊤ ≤ p'.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U)) :
    pullTotal p' hp' f * pointFunctions b ξ + pointFunctions b a = pullTotal p hp f := by
  let q : Z.left ⟶ Limits.pullback (E.proj.left ≫ Y.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap k H))) :=
    Limits.pullback.lift p.left (show Z.left ⟶ Spec (CommRingCat.of H) from b.left) (by
      rw [Over.w E.proj, Over.w p]; exact (Over.w b).symm)
  have hq₁ : q ≫ Limits.pullback.fst _ _ = p.left := Limits.pullback.lift_fst _ _ _
  have hq₂ : q ≫ Limits.pullback.snd _ _ = b.left := Limits.pullback.lift_snd _ _ _
  let Q : Z ⟶ E.groupProdOver := Over.homMk q (by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ E.proj.left ≫ Y.hom) hq₁).trans ?_)
    rw [Over.w E.proj, Over.w p])
  have hQ : Q ≫ E.groupProdAct = p' := by
    rw [E.groupProdAct_eq, comp_lift_assoc, e]
    exact congrArg (· ≫ E.act)
      (congrArg₂ lift (Over.OverMorphism.ext hq₁) (Over.OverMorphism.ext hq₂))
  have hqU : ⊤ ≤ q ⁻¹ᵁ (Limits.pullback.fst (E.proj.left ≫ Y.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U)) := by
    rw [← Scheme.Hom.comp_preimage, hq₁]
    exact hp
  have hqw : q ≫ Limits.pullback.fst (E.proj.left ≫ Y.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap k H))) ≫ E.proj.left ≫ Y.hom = Z.hom := Over.w Q
  have hg : ∀ c : H, overMap q hqw hqU (groupMap (H := H) Y.hom E.proj.left U c) =
      pointFunctions b c := fun c =>
    (overMap_comp (Limits.pullback.snd _ _) Limits.pullback.condition.symm q hqw le_top hqU
      (toSpecSections H c)).trans (overMap_congr hq₂ _ (Over.w b) _ le_top _)
  have h := congrArg (overMap q hqw hqU) hf
  rw [map_add, map_mul, hg, hg] at h
  refine Eq.trans (congrArg (· * _ + _) ?_) (h.trans ?_)
  · exact ((overMap_comp E.schemeAct _ q hqw _ hqU f).trans
      (overMap_congr (congrArg CommaMorphism.left hQ) _ _ _ _ _)).symm
  · exact (overMap_comp (Limits.pullback.fst _ _) rfl q hqw le_rfl hqU f).trans
      (overMap_congr hq₁ _ _ _ _ _)

variable {B : CommAlgCat.{u} k}

/-- The elements of an algebra as functions on its spectrum. -/
def specFunctions (B : CommAlgCat.{u} k) : B ≃ₐ[k] overSections (affineBase B).hom ⊤ :=
  AlgEquiv.ofBijective (toSpecSections B) bijective_toSpecSections_algebra

/-- The value of a function on a torsor at a point with values in an algebra. -/
def valueAt (p : affineBase B ⟶ E.tot) (hp : ⊤ ≤ p.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U)) :
    totalSections Y.hom E.proj.left U →ₐ[k] B :=
  (specFunctions B).symm.toAlgHom.comp (pullTotal p hp)

/-- The value as a global function on the spectrum. -/
theorem specFunctions_valueAt (p : affineBase B ⟶ E.tot)
    (hp : ⊤ ≤ p.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U)) (f : totalSections Y.hom E.proj.left U) :
    specFunctions B (valueAt p hp f) = pullTotal p hp f :=
  (specFunctions B).apply_symm_apply _

/-- The functions of a point with values in an algebra. -/
theorem pointFunctions_algHomEquivSpec (b : H →ₐ[k] B) (c : H) :
    pointFunctions (algHomEquivSpec b) c = specFunctions B (b c) :=
  overMap_toSpecSections b (Over.w (algHomEquivSpec b)) c

section Transition

variable [IsAlgClosed k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {E : SchemeTorsor P.borelGroup Y}

/-- The values of a crossed function at two points that differ by a point of the radical and one of
the torus. -/
theorem valueAt_of_transition {α : X} {ξ a : H ⧸ P.borel}
    (hξ : Coalgebra.comul (R := k) ξ = ξ ⊗ₜ[k] ξ)
    (hξT : Ideal.Quotient.liftₐ P.borel (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
      P.borel_le_ker_torus ξ = AddMonoidAlgebra.single α 1)
    (ha : Coalgebra.comul (R := k) a = ξ ⊗ₜ[k] a + a ⊗ₜ[k] 1)
    (haT : Ideal.Quotient.liftₐ P.borel (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
      P.borel_le_ker_torus a = 0)
    {f : totalSections Y.hom E.proj.left U} (hf : E.IsCrossed ξ a U f) (p p' : affineBase B ⟶ E.tot)
    (n : Points k (H ⧸ P.radical) B)
    (hn : n.val.ofConv (Ideal.Quotient.factorₐ k P.isUnipotentRadical.1.1 ξ) = 1)
    (t : Multiplicative X →* B)
    (e : p' = lift p ((BorelTorus.radicalPoint B n ≫ P.radicalInclusion) *
      (charPoint t ≫ P.torusInclusion)) ≫ E.act)
    (hp : ⊤ ≤ p.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U)) (hp' : ⊤ ≤ p'.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U)) :
    valueAt p' hp' f * t (Multiplicative.ofAdd α) +
      n.val.ofConv (Ideal.Quotient.factorₐ k P.isUnipotentRadical.1.1 a) = valueAt p hp f := by
  have h₁ : ∀ c, pointFunctions (BorelTorus.radicalPoint B n ≫ P.radicalInclusion) c =
      specFunctions B (n.val.ofConv (Ideal.Quotient.factorₐ k P.isUnipotentRadical.1.1 c)) :=
    fun c => (congrArg (pointFunctions · c) (algHomEquivSpec_comp (n.val.ofConv)
      (Ideal.Quotient.factorₐ k P.isUnipotentRadical.1.1)).symm).trans
        (pointFunctions_algHomEquivSpec _ c)
  have h₂ : ∀ c, pointFunctions (charPoint t ≫ P.torusInclusion) c =
      specFunctions B (AddMonoidAlgebra.lift k B X t (Ideal.Quotient.liftₐ P.borel
        (P.torus : H →ₐ[k] AddMonoidAlgebra k X) P.borel_le_ker_torus c)) :=
    fun c => (congrArg (pointFunctions · c) (algHomEquivSpec_comp (AddMonoidAlgebra.lift k B X t)
      (Ideal.Quotient.liftₐ P.borel (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
        P.borel_le_ker_torus)).symm).trans (pointFunctions_algHomEquivSpec _ c)
  refine (specFunctions B).injective ?_
  have h := pullTotal_of_isCrossed hf p p' _ e hp hp'
  rw [pointFunctions_mul, pointFunctions_mul, hξ, ha] at h
  simp only [map_add, Algebra.TensorProduct.lift_tmul, h₁, h₂, hn, hξT, haT, map_one, one_mul,
    map_zero, zero_add, mul_one, AddMonoidAlgebra.lift_single, one_smul] at h
  rw [map_add, map_mul, specFunctions_valueAt, specFunctions_valueAt]
  exact h

end Transition

end FurtherNotions.BunUnipotent

end
