import Canon.Comodule.Monoidal
import Canon.Lemmas.ClassicalLanglands.BunDeterminant.AdjointPoint
import Canon.Lemmas.LanglandsStatement.RhoTorsor.GLTwo
import Canon.Lemmas.LanglandsStatement.Whittaker.RhoTorsorExists
import Canon.Lemmas.SatakeTheory.TorusTorsors.Characters

/-!
# Line bundles associated with torus bundles

The line bundle of a torus bundle and a character is determined by how its generators change with
the sections of the torus bundle. For `GL₂` the torus acts on the upper triangular `n` through the
root `(1, -1)`, so the bundle of `n` at the torus bundle `ρ(ω)` is `ω`.

## Main results

* `FurtherNotions.TwistedBundle.nonempty_associatedBundle_character_iso`
* `FurtherNotions.TwistedBundle.nonempty_character_iso_radicalComodule`
* `FurtherNotions.TwistedBundle.nonempty_associatedBundle_radical_iso`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.SplitTorus AlgebraicGeometry.Scheme.Modules
open ClassicalLanglands hiding associatedBundle
open LanglandsStatement HopfAlgebra WithConv
open scoped TensorProduct

namespace FurtherNotions.TwistedBundle

/-- A line bundle `N` whose generators change with the sections of a torus bundle `F` through the
character `χ` is the line bundle associated with `F` and `χ`. -/
theorem nonempty_associatedBundle_character_iso {k : Type u} [Field k] {M : Type u}
    [AddCommGroup M] [Module.Free ℤ M] {Y : Over (Spec (CommRingCat.of k))}
    [IsLocallyNoetherian Y.left] (F : SchemeTorsor (scheme k M) Y) (χ : M) {N : Y.left.Modules}
    (φ : ∀ {U : Y.left.Opens} (σ : openOver U ⟶ F.tot), σ ≫ F.proj = openι U → Γ(N, U))
    (hφ : ∀ {U : Y.left.Opens} (σ : openOver U ⟶ F.tot) (hσ : σ ≫ F.proj = openι U),
      N.IsTrivializingSection (φ σ hσ))
    (hres : ∀ {U U' : Y.left.Opens} (h : U' ≤ U) (σ : openOver U ⟶ F.tot)
      (hσ : σ ≫ F.proj = openι U) (hσ' : (openRes h ≫ σ) ≫ F.proj = openι U'),
      φ (openRes h ≫ σ) hσ' = sectionRes N h (φ σ hσ))
    (hact : ∀ {U : Y.left.Opens} (σ σ' : openOver U ⟶ F.tot) (τ : openOver U ⟶ scheme k M)
      (hσ : σ ≫ F.proj = openι U) (hσ' : σ' ≫ F.proj = openι U), lift σ τ ≫ F.act = σ' →
        φ σ' hσ' = charFun U τ (Multiplicative.ofAdd χ) • φ σ hσ) :
    Nonempty (F.associatedBundle (FDComod.character k χ) ≅ N) := by
  choose U hU s hs using exists_local_sections F
  have hs' : ∀ {V : Y.left.Opens} (y : Y.left) (h : V ≤ U y),
      (openRes h ≫ s y) ≫ F.proj = openι V :=
    fun y h => by rw [Category.assoc, hs, openRes_openι]
  choose τ hτ _ using fun y z ↦ F.existsUnique_translation
    (openRes (inf_le_left : U y ⊓ U z ≤ U y) ≫ s y)
    (openRes (inf_le_right : U y ⊓ U z ≤ U z) ≫ s z)
    (by rw [hs', hs'])
  obtain ⟨e, -⟩ := exists_iso_of_trivializingSections (fun x ↦ ⟨x, hU x⟩)
    (fun y ↦ isTrivializingSection_sectionFrame F (hs y) χ) (fun y ↦ hφ (s y) (hs y))
    fun y z ↦ ⟨charFun _ (τ y z) (Multiplicative.ofAdd χ),
      sectionRes_sectionFrame F (hs y) (hs z) (hτ y z) χ, by
        rw [← hres inf_le_right (s z) (hs z) (hs' z _), ← hres inf_le_left (s y) (hs y) (hs' y _)]
        exact hact _ _ _ _ _ (hτ y z)⟩
  exact ⟨e⟩

section Character

variable {k : Type u} [Field k] [CharZero k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]

/-- The points of a torus separate its functions. -/
theorem eq_of_forall_point {a b : AddMonoidAlgebra k X}
    (h : ∀ s : Multiplicative X →* k,
      AddMonoidAlgebra.lift k k X s a = AddMonoidAlgebra.lift k k X s b) : a = b := by
  let χ : X → (Multiplicative X →* k) →* k := fun x =>
    { toFun := fun s => s (Multiplicative.ofAdd x), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hχ : Function.Injective χ := fun a b hab =>
    BorelTorus.eq_of_forall_character fun s => DFunLike.congr_fun hab s
  refine sub_eq_zero.mp (AddMonoidAlgebra.ext (Finsupp.ext fun x => ?_))
  by_cases hx : x ∈ (a - b).coeff.support
  · refine linearIndependent_iff'.1 ((linearIndependent_monoidHom (Multiplicative X →* k) k).comp
      χ hχ) (a - b).coeff.support (fun y => (a - b).coeff y) (funext fun s => ?_) x hx
    have hs := sub_eq_zero.mpr (h s)
    rw [← map_sub, AddMonoidAlgebra.lift_apply, Finsupp.sum] at hs
    simpa [χ, Finset.sum_apply] using hs
  · simpa using hx

/-- A one-dimensional representation of a torus on which the determinant of each point is its value
at `χ` is that of the character `χ`. -/
theorem nonempty_character_iso {V : FDComod.{u, u} k (AddMonoidAlgebra k X)}
    (hV : Module.finrank k V = 1) {χ : X}
    (h : ∀ s : Multiplicative X →* k, LinearMap.det (pointOp V
      (toConv (AddMonoidAlgebra.lift k k X s))) = s (Multiplicative.ofAdd χ)) :
    Nonempty (FDComod.character k χ ≅ V) := by
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.mp hV
  have hs : ∀ z : V ⊗[k] AddMonoidAlgebra k X, ∃ a, z = v ⊗ₜ[k] a := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, (TensorProduct.tmul_add _ _ _).symm⟩
    | tmul w a =>
      obtain ⟨c, rfl⟩ := hspan w
      exact ⟨c • a, TensorProduct.smul_tmul _ _ _⟩
  obtain ⟨a, ha⟩ := hs (V.coact v)
  have hp : ∀ s : Multiplicative X →* k, pointOp V (toConv (AddMonoidAlgebra.lift k k X s)) =
      AddMonoidAlgebra.lift k k X s a • LinearMap.id := fun s => LinearMap.ext fun w => by
    obtain ⟨c, rfl⟩ := hspan w
    rw [LinearMap.map_smul, LinearMap.map_smul]
    refine congrArg (c • ·) ?_
    show TensorProduct.rid k V ((AddMonoidAlgebra.lift k k X s).toLinearMap.lTensor V
      (V.coact v)) = _
    rw [ha, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    rfl
  have hchar : a = AddMonoidAlgebra.single χ 1 := eq_of_forall_point fun s => by
    have := h s
    rw [hp, LinearMap.det_smul, hV, LinearMap.det_id, pow_one, mul_one] at this
    rw [this, AddMonoidAlgebra.lift_single, one_smul]
  subst hchar
  refine ⟨FDComod.isoOfLinearEquiv (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k V v)
    ⟨fun c d hcd => smul_left_injective k hv hcd, fun w => hspan w⟩) (LinearMap.ext_ring ?_)⟩
  show V.coact ((1 : k) • v) = ((1 : k) • v) ⊗ₜ[k] AddMonoidAlgebra.single χ 1
  rw [one_smul, ha]

end Character

section GLTwo

open GLTwoBorelTorus HopfPoint

variable {k : Type} [Field k] [IsAlgClosed k]

/-- The Lie algebra `n` of `GL₂` is a line. -/
theorem finrank_radicalComodule : Module.finrank k (glTwo k).radicalComodule = 1 := by
  refine finrank_eq_one (⟨_, unitTangent_mem_radicalLie⟩ : (glTwo k).radicalLie)
    (fun h => unitTangent_ne_zero (k := k) 0 1 (congrArg Subtype.val h)) fun ξ => ?_
  have hξ := (glTwo k).mem_radicalLie.mp ξ.2
  have h1 : PointDerivation.toForm k (G k) ξ.1 ((1 : k) ⊗ₜ[k] (1 : GLTwo k)) = 0 :=
    PointDerivation.toForm_one ξ.1
  have h10 : entry 1 0 ξ.1 = 0 := hξ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp)))
  have h00 : entry 0 0 ξ.1 = 0 := by
    simpa [Algebra.TensorProduct.includeRight_apply, TensorProduct.tmul_sub, h1, entry] using
      hξ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (show GLTwo.x 0 0 - 1 ∈ _ by simp)))
  have h11 : entry 1 1 ξ.1 = 0 := by
    simpa [Algebra.TensorProduct.includeRight_apply, TensorProduct.tmul_sub, h1, entry] using
      hξ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (show GLTwo.x 1 1 - 1 ∈ _ by simp)))
  refine ⟨entry 0 1 ξ.1, Subtype.ext (ext_entry fun i j => ?_)⟩
  have hsmul : entry i j (entry 0 1 ξ.1 • unitTangent (k := k) 0 1) =
      entry 0 1 ξ.1 * entry i j (unitTangent (k := k) 0 1) := by simp [entry]
  refine hsmul.trans ?_
  rw [entry_unitTangent]
  fin_cases i <;> fin_cases j <;> simp [h10, h00, h11]

variable [CharZero k]

/-- The torus of `GL₂` acts on `n` through the root `(1, -1)`. -/
theorem nonempty_character_iso_radicalComodule :
    Nonempty (FDComod.character k ((1, -1) : ℤ × ℤ) ≅ (glTwo k).radicalComodule) :=
  nonempty_character_iso finrank_radicalComodule det_pointOp_radicalComodule

/-- For the torus bundle `ρ(ω)` of `GL₂` the bundle of `n` is `θ ⊗ θ`. -/
theorem nonempty_associatedBundle_radical_iso {Y : Over (Spec (CommRingCat.of k))}
    {θ : Y.left.Modules} {F : SchemeTorsor (glTwo k).torusGroup Y}
    (hF : IsRhoTorsor (glTwo k) θ F) :
    Nonempty (F.associatedBundle (glTwo k).radicalComodule ≅ tensorObj θ θ) := by
  obtain ⟨e⟩ := nonempty_character_iso_radicalComodule (k := k)
  obtain ⟨a⟩ := hF (1, -1)
  have h : (∑ᶠ l ∈ (glTwo k).positiveCoroots, l (1, -1)) = ((2 : ℕ) : ℤ) := by
    rw [positiveCoroots_eq, finsum_mem_singleton]
    rfl
  rw [h] at a
  exact ⟨((associatedBundleFunctor Y.hom F.proj.left F.schemeAct F.schemeAct_proj).mapIso e).symm ≪≫
    a ≪≫ tensorMapIso (tensorUnitIso θ) (Iso.refl θ)⟩

end GLTwo

end FurtherNotions.TwistedBundle

end
