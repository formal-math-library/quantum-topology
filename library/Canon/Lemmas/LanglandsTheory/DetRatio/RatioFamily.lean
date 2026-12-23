import Canon.Lemmas.LanglandsTheory.DetRatio.RunRatioExists
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.SemilinearLines
import Canon.Lemmas.LanglandsSpectral.HK.Segal.RatioMaps

/-!
# Ratios of a line along runs

Maps of the values of a line at two bundles on the curve extend to the bundles over the algebra of
the discs, semilinearly and with spanning image, so sending a map to the ratio along the run of
its extension is semilinear and its image spans.

## Main results

* `LanglandsTheory.exists_semilinear_carries`
* `LanglandsTheory.exists_ratioMap`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

section Extension

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S} {M M' N N' : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module S N]
  [AddCommGroup N'] [Module S N'] [Module.Invertible R M] [Module.Invertible S N]

/-- Maps of invertible modules go to their extensions along two semilinear maps with spanning
images, semilinearly and with spanning image. -/
theorem exists_semilinear_carries {i : M →ₛₗ[σ] N} (hi : Submodule.span S (Set.range i) = ⊤)
    {j : M' →ₛₗ[σ] N'} (hj : Submodule.span S (Set.range j) = ⊤) :
    ∃ β : (M →ₗ[R] M') →ₛₗ[σ] (N →ₗ[S] N'), Submodule.span S (Set.range β) = ⊤ ∧
      ∀ (a : M →ₗ[R] M') (b : N →ₗ[S] N'), (∀ x, b (i x) = j (a x)) → β a = b := by
  choose β hβ hu using fun a : M →ₗ[R] M' =>
    existsUnique_semilinear_extension (τ := RingHom.id S) (ν := σ) hi (fun _ => rfl) (j.comp a)
  have he : ∀ a b, (∀ x, b (i x) = j (a x)) → β a = b := fun a b h => (hu a b h).symm
  let β' : (M →ₗ[R] M') →ₛₗ[σ] (N →ₗ[S] N') :=
    { toFun := β
      map_add' := fun a a' => he _ _ fun x => by
        rw [LinearMap.add_apply, LinearMap.add_apply, hβ, hβ, map_add]
        rfl
      map_smul' := fun r a => he _ _ fun x => by
        rw [LinearMap.smul_apply, LinearMap.smul_apply, hβ, map_smulₛₗ]
        rfl }
  refine ⟨β', ?_, he⟩
  obtain ⟨n, ξ, e, hone⟩ := exists_sum_dual_eq_one R M
  choose ξ' hξ' using fun l => (existsUnique_semilinear_extension (τ := RingHom.id S) (ν := σ) hi
    (fun _ => rfl) ({ toFun := fun x => σ (ξ l x)
                      map_add' := fun x y => by rw [map_add, map_add]
                      map_smul' := fun r x => by rw [map_smul, smul_eq_mul, map_mul]; rfl } :
      M →ₛₗ[σ] S)).exists
  refine top_unique fun v _ => ?_
  have hv : v = ∑ l, (ξ' l).smulRight (v (i (e l))) := LinearMap.ext_on hi fun _ hy => by
    obtain ⟨x, rfl⟩ := hy
    conv_lhs => rw [← one_smul R x, ← hone, Finset.sum_smul, map_sum, map_sum]
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LinearMap.smulRight_apply, hξ', ← dual_smul_comm, map_smulₛₗ, map_smul]
    rfl
  rw [hv]
  refine Submodule.sum_mem _ fun l _ => ?_
  suffices H : ∀ y : N', (ξ' l).smulRight y ∈ Submodule.span S (Set.range β') from H _
  intro y
  induction hj.ge (Submodule.mem_top (x := y)) using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl⟩ := hy
    refine Submodule.subset_span ⟨(ξ l).smulRight z, he _ _ fun x => ?_⟩
    rw [LinearMap.smulRight_apply, LinearMap.smulRight_apply, hξ', map_smulₛₗ]
    rfl
  | zero =>
    rw [show (ξ' l).smulRight (0 : N') = 0 from LinearMap.ext fun _ => smul_zero _]
    exact zero_mem _
  | add y y' _ _ hy hy' =>
    rw [show (ξ' l).smulRight (y + y') = (ξ' l).smulRight y + (ξ' l).smulRight y' from
      LinearMap.ext fun _ => smul_add _ _ _]
    exact add_mem hy hy'
  | smul t y _ hy =>
    rw [show (ξ' l).smulRight (t • y) = t • (ξ' l).smulRight y from
      LinearMap.ext fun _ => smul_comm _ _ _]
    exact Submodule.smul_mem _ t hy

omit [Module.Invertible R M] [Module.Invertible S N] in
/-- Following a spanning map by a surjection gives a spanning map. -/
theorem span_range_comp {P : Type u} [AddCommGroup P] [Module S P] {β : M →ₛₗ[σ] N}
    (hβ : Submodule.span S (Set.range β) = ⊤) {Ω : N →ₗ[S] P} (hΩ : Function.Surjective Ω) :
    Submodule.span S (Set.range (Ω.comp β)) = ⊤ := by
  rw [LinearMap.coe_comp, Set.range_comp, Submodule.span_image, hβ, Submodule.map_top,
    LinearMap.range_eq_top.2 hΩ]

end Extension

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {U₀ U₁ : X.left.affineOpens}
  (hcov : U₀.1 ⊔ U₁.1 = ⊤) (ev : DetEval L U₀ U₁) (hH : IsReductive k H)

section Run

variable {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
  (f : CrossChain A B) (D : RootSet B.chain.operation)

include hH in
/-- The ratios along a run of the extensions form a semilinear map with spanning image. -/
theorem exists_ratioMap : ∃ χ : f.RatioMap L D,
    Submodule.span B.chain.algebra (Set.range χ) = ⊤ ∧
    ∀ (a : f.LineRatio L D.before D.after rfl rfl)
      (b : L.module (baseCutPoint f D.before rfl) →ₗ[B.chain.algebra]
        L.module (baseCutPoint f D.after rfl)),
      L.Carries (toBaseCut f D.before rfl) (toBaseCut f D.after rfl) a b →
        IsRunRatio hcov ev f D b (χ a) := by
  have : Module.Invertible A.algebra (f.cutLine L D.before rfl) :=
    L.invertible (f.cutPoint D.before rfl)
  have : Module.Invertible B.chain.algebra (L.module (baseCutPoint f D.before rfl)) :=
    L.invertible (baseCutPoint f D.before rfl)
  let i : f.cutLine L D.before rfl →ₛₗ[f.map.hom.toRingHom]
      L.module (baseCutPoint f D.before rfl) :=
    { toFun := L.map (toBaseCut f D.before rfl)
      map_add' := map_add _
      map_smul' := fun r x => L.map_smul (toBaseCut f D.before rfl) r x }
  let j : f.cutLine L D.after rfl →ₛₗ[f.map.hom.toRingHom]
      L.module (baseCutPoint f D.after rfl) :=
    { toFun := L.map (toBaseCut f D.after rfl)
      map_add' := map_add _
      map_smul' := fun r x => L.map_smul (toBaseCut f D.after rfl) r x }
  obtain ⟨β, hβ, he⟩ := exists_semilinear_carries (i := i) (L.span_range_map _) (j := j)
    (L.span_range_map _)
  obtain ⟨Ω, hsurj, hΩ⟩ := exists_runRatioMap hcov ev f D hH
  exact ⟨Ω.comp β, span_range_comp hβ hsurj, fun a b h =>
    (congrArg (IsRunRatio hcov ev f D b)
      ((LinearMap.comp_apply Ω β a).trans (congrArg Ω (he a b h)))).mpr (hΩ b)⟩

end Run

end LanglandsTheory

end
