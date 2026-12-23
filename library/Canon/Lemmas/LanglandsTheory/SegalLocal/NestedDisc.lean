import Canon.Lemmas.LanglandsStatement.Hecke.DiscGlue
import Canon.Lemmas.LanglandsStatement.Hecke.PuncturedAt

/-!
# Gluing charts for a disc inside a disc

Let the disc around a tuple `x'` map to the disc around a tuple `x` over the product, where the
ideal of the graphs of `x` lies in that of `x'`.  Over small opens the smaller disc is a completion
of the larger one along an equation of the graphs of `x'`.  So the disc of `x` punctured at `x'`
and the disc of `x'` have gluing charts in the disc of `x`.

## Main results

* `BeilinsonDrinfeldGrassmannian.IsPowerCompletion.of_tower`
* `BeilinsonDrinfeldGrassmannian.IsPowerCompletion.localization`
* `ClassicalLanglands.IsDiscInclusion.hasGlueCharts_nested`
-/

noncomputable section

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TopologicalSpace (Opens)

namespace BeilinsonDrinfeldGrassmannian

/-- A completion along a divisor of the equation is one of a completion along the equation. -/
theorem IsPowerCompletion.of_tower {A S T : Type*} [CommRing A] [CommRing S] [CommRing T]
    [Algebra A S] [Algebra A T] [Algebra S T] [IsScalarTower A S T] {a b c : A} (habc : a = b * c)
    (hS : IsPowerCompletion a S) (hT : IsPowerCompletion b T) :
    IsPowerCompletion (algebraMap A S b) T ∧
      ∀ s, algebraMap A S b * s = 0 → s = 0 := by
  have e : ∀ x, algebraMap S T (algebraMap A S x) = algebraMap A T x :=
    fun x => (IsScalarTower.algebraMap_apply A S T x).symm
  refine ⟨⟨fun t ht => hT.regular t (by rwa [← e]), fun n t => ?_, fun n s hs => ?_⟩,
    fun s hs => hS.regular s ?_⟩
  · obtain ⟨x, hx⟩ := hT.surjective n t
    exact ⟨algebraMap A S x, by rwa [e, e]⟩
  · obtain ⟨x, hx⟩ := hS.surjective n s
    have hle : Ideal.span {algebraMap A S a ^ n} ≤ Ideal.span {algebraMap A S b ^ n} := by
      rw [Ideal.span_singleton_le_span_singleton, habc, map_mul, mul_pow]
      exact dvd_mul_right _ _
    have hdiff := hle hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 hdiff
    have hxT : algebraMap A T x ∈ Ideal.span {algebraMap A T b ^ n} := by
      have : algebraMap A T x =
          algebraMap S T s - algebraMap A T b ^ n * algebraMap S T y := by
        rw [← e b, ← map_pow, ← map_mul, ← hy, map_sub, e x, sub_sub_cancel]
      rw [this, ← e b]
      exact sub_mem hs (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    have hxS : algebraMap A S x ∈ Ideal.span {algebraMap A S b ^ n} := by
      have := Ideal.mem_map_of_mem (algebraMap A S) (hT.dvd n x hxT)
      rwa [Ideal.map_span, Set.image_singleton, map_pow] at this
    simpa using add_mem hdiff hxS
  · rw [habc, map_mul, mul_assoc, mul_left_comm, hs, mul_zero]

/-- Localisation preserves completions along an equation. -/
theorem IsPowerCompletion.localization {S T S' T' : Type*} [CommRing S] [CommRing T] [CommRing S']
    [CommRing T'] [Algebra S T] [Algebra S S'] [Algebra T T'] [Algebra S' T'] [Algebra S T']
    [IsScalarTower S T T'] [IsScalarTower S S' T'] (r : S) [IsLocalization.Away r S']
    [IsLocalization.Away (algebraMap S T r) T'] {f : S} (hT : IsPowerCompletion f T) :
    IsPowerCompletion (algebraMap S S' f) T' := by
  have e : ∀ x, algebraMap S' T' (algebraMap S S' x) = algebraMap T T' (algebraMap S T x) :=
    fun x => (IsScalarTower.algebraMap_apply S S' T' x).symm.trans
      (IsScalarTower.algebraMap_apply S T T' x)
  have hflat : Module.Flat T T' := IsLocalization.flat _ (Submonoid.powers (algebraMap S T r))
  have hunit : IsUnit (algebraMap S' T' (algebraMap S S' r)) := by
    rw [e]
    exact IsLocalization.Away.algebraMap_isUnit _
  refine ⟨fun t ht => ?_, fun n t => ?_, fun n s hs => ?_⟩
  · have hreg : IsSMulRegular T (algebraMap S T f) := fun x y hxy =>
      sub_eq_zero.1 (hT.regular _ (by rw [mul_sub]; exact sub_eq_zero.2 hxy))
    have hreg' := IsSMulRegular.of_flat (S := T') hreg
    rw [e] at ht
    exact hreg'.right_eq_zero_of_smul (by simpa [Algebra.smul_def] using ht)
  · obtain ⟨m, x, hx⟩ := IsLocalization.Away.surj (algebraMap S T r) t
    obtain ⟨s, hs⟩ := hT.surjective n x
    obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit (S := S') r).pow m
    refine ⟨algebraMap S S' s * ↑u⁻¹, ?_⟩
    refine (Ideal.unit_mul_mem_iff_mem _ (hunit.pow m)).1 ?_
    have hsT := Ideal.mem_map_of_mem (algebraMap T T') hs
    rw [Ideal.map_span, Set.image_singleton, map_pow, map_sub, ← hx, ← e, ← e] at hsT
    have h2 : algebraMap S' T' (algebraMap S S' r) ^ m * algebraMap S' T' (↑u⁻¹) = 1 := by
      rw [← map_pow, ← map_mul, ← hu, Units.mul_inv, map_one]
    rw [mul_sub, map_mul, mul_left_comm, h2, mul_one, mul_comm, e s]
    exact hsT
  · obtain ⟨m, x, hx⟩ := IsLocalization.Away.surj r s
    have hxs : algebraMap T T' (algebraMap S T x) ∈
        (Ideal.span {algebraMap S T f ^ n}).map (algebraMap T T') := by
      rw [Ideal.map_span, Set.image_singleton, map_pow, ← e, ← e, ← hx, map_mul]
      exact Ideal.mul_mem_right _ _ hs
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers (algebraMap S T r)) T' _ _).1 hxs
    have hl' : algebraMap S T (r ^ l * x) ∈ Ideal.span {algebraMap S T f ^ n} := by
      rw [map_mul, map_pow]
      exact hl
    have hS := Ideal.mem_map_of_mem (algebraMap S S') (hT.dvd n _ hl')
    rw [Ideal.map_span, Set.image_singleton, map_pow, map_mul, map_pow, ← hx] at hS
    have hu := (IsLocalization.Away.algebraMap_isUnit (S := S') r)
    refine (Ideal.unit_mul_mem_iff_mem _ (hu.pow m)).1 ((Ideal.unit_mul_mem_iff_mem _ (hu.pow l)).1 ?_)
    rwa [mul_comm (algebraMap S S' r ^ m) s]

end BeilinsonDrinfeldGrassmannian

namespace ClassicalLanglands

open BeilinsonDrinfeldGrassmannian

variable {k : Type u} [Field k] {X S : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [IsAffine S.left] {ι : Type v} [Fintype ι] {x : ι → (S ⟶ X)} {κ : Type w} [Fintype κ]
  {x' : κ → (S ⟶ X)} {i : Spec (discRing x) ⟶ pullback X.hom S.hom}

/-- The map of discs over the product as a map over the ground field. -/
abbrev nestedDiscHom (g : Spec (discRing x') ⟶ Spec (discRing x))
    (i : Spec (discRing x) ⟶ pullback X.hom S.hom) : discTupleOver (g ≫ i) ⟶ discTupleOver i :=
  Over.homMk g (Category.assoc _ _ _).symm

/-- **The disc punctured at a smaller tuple and the disc of this tuple have gluing charts in the
disc.** -/
theorem IsDiscInclusion.hasGlueCharts_nested (hi : IsDiscInclusion x i)
    {g : Spec (discRing x') ⟶ Spec (discRing x)} (hi' : IsDiscInclusion x' (g ≫ i))
    (hle : graphsIdeal x ≤ graphsIdeal x')
    (hloc : ∀ y, ∃ W : (pullback X.hom S.hom).affineOpens, y ∈ W.1 ∧
      ∃ f, IsSMulRegular Γ(pullback X.hom S.hom, W.1) f ∧ (graphsIdeal x).ideal W = Ideal.span {f})
    (hloc' : ∀ y, ∃ W : (pullback X.hom S.hom).affineOpens, y ∈ W.1 ∧
      ∃ f, IsSMulRegular Γ(pullback X.hom S.hom, W.1) f ∧ (graphsIdeal x').ideal W = Ideal.span {f})
    {U : Over (Spec (CommRingCat.of k))} (jU : U ⟶ discTupleOver i) [IsOpenImmersion jU.left]
    (hjU : jU.left.opensRange = i ⁻¹ᵁ graphsComplementOpens x') :
    HasGlueCharts jU (nestedDiscHom g i) := by
  refine ⟨inferInstance, fun O z hz => ?_⟩
  obtain ⟨W₁, hzW₁, f₁, hreg₁, hf₁⟩ := hloc (i z)
  obtain ⟨W₂, hzW₂, f₂, hreg₂, hf₂⟩ := hloc' (i z)
  obtain ⟨a₁, a₂, ha, hza⟩ := exists_basicOpen_le_affine_inter W₁.2 W₂.2 (i z) ⟨hzW₁, hzW₂⟩
  let W : (pullback X.hom S.hom).affineOpens :=
    ⟨(pullback X.hom S.hom).basicOpen a₂, W₂.2.basicOpen a₂⟩
  have hW₂ : W.1 ≤ W₂.1 := (pullback X.hom S.hom).basicOpen_le a₂
  have hW₁ : W.1 ≤ W₁.1 := ha.ge.trans ((pullback X.hom S.hom).basicOpen_le a₁)
  let fx : Γ(pullback X.hom S.hom, W.1) :=
    (pullback X.hom S.hom).presheaf.map (homOfLE hW₁).op f₁
  let fy : Γ(pullback X.hom S.hom, W.1) :=
    (pullback X.hom S.hom).presheaf.map (homOfLE hW₂).op f₂
  have hfx : (graphsIdeal x).ideal W = Ideal.span {fx} := by
    rw [← (graphsIdeal x).map_ideal (V := W₁) (U := W) hW₁, hf₁, Ideal.map_span,
      Set.image_singleton]
    rfl
  have hfy : (graphsIdeal x').ideal W = Ideal.span {fy} := by
    rw [← (graphsIdeal x').map_ideal (V := W₂) (U := W) hW₂, hf₂, Ideal.map_span,
      Set.image_singleton]
    rfl
  obtain ⟨c, hc⟩ : fy ∣ fx := by
    rw [← Ideal.span_singleton_le_span_singleton, ← hfx, ← hfy]
    exact hle W
  have hV : IsAffineOpen (i ⁻¹ᵁ W.1) := by
    have := isSeparated_pullback (X := X) (S := S)
    have : IsAffineHom i :=
      MorphismProperty.of_postcomp (W' := @IsSeparated) _ i (terminal.from _) inferInstance
        inferInstance
    exact W.2.preimage i
  have hVg : IsAffineOpen (g ⁻¹ᵁ (i ⁻¹ᵁ W.1)) := hV.preimage g
  let _ : Algebra Γ(pullback X.hom S.hom, W.1) Γ(Spec (discRing x), i ⁻¹ᵁ W.1) :=
    (i.app W.1).hom.toAlgebra
  let _ : Algebra Γ(pullback X.hom S.hom, W.1) Γ(Spec (discRing x'), g ⁻¹ᵁ (i ⁻¹ᵁ W.1)) :=
    ((g ≫ i).app W.1).hom.toAlgebra
  let _ : Algebra Γ(Spec (discRing x), i ⁻¹ᵁ W.1)
      Γ(Spec (discRing x'), g ⁻¹ᵁ (i ⁻¹ᵁ W.1)) := (g.app (i ⁻¹ᵁ W.1)).hom.toAlgebra
  have : IsScalarTower Γ(pullback X.hom S.hom, W.1) Γ(Spec (discRing x), i ⁻¹ᵁ W.1)
      Γ(Spec (discRing x'), g ⁻¹ᵁ (i ⁻¹ᵁ W.1)) := .of_algebraMap_eq fun _ => rfl
  have hT₀ : IsPowerCompletion fy Γ(Spec (discRing x'), g ⁻¹ᵁ (i ⁻¹ᵁ W.1)) := by
    let _ : Algebra Γ(pullback X.hom S.hom, W.1) Γ(Spec (discRing x'), (g ≫ i) ⁻¹ᵁ W.1) :=
      ((g ≫ i).app W.1).hom.toAlgebra
    exact hi'.isPowerCompletion_app W hVg hfy hloc'
  obtain ⟨hT, hreg⟩ := IsPowerCompletion.of_tower hc
    (hi.isPowerCompletion_app W hV hfx hloc) hT₀
  obtain ⟨r, hrO, hzr⟩ := hV.exists_basicOpen_le (⟨z, hz⟩ : O) (show i z ∈ W.1 from ha.le hza)
  let V' : (Spec (discRing x)).Opens := (Spec (discRing x)).basicOpen r
  have hV' : IsAffineOpen V' := hV.basicOpen r
  have hpre : g ⁻¹ᵁ V' = (Spec (discRing x')).basicOpen (g.app (i ⁻¹ᵁ W.1) r) :=
    Scheme.preimage_basicOpen g r
  have hVg' : IsAffineOpen (g ⁻¹ᵁ V') := hV'.preimage g
  have hle' : V' ≤ i ⁻¹ᵁ W.1 := (Spec (discRing x)).basicOpen_le r
  have hleg : g ⁻¹ᵁ V' ≤ g ⁻¹ᵁ (i ⁻¹ᵁ W.1) := fun _ h => hle' h
  let ρ := (Spec (discRing x)).presheaf.map (homOfLE hle').op
  let ρg := (Spec (discRing x')).presheaf.map (homOfLE hleg).op
  let _ : Algebra Γ(Spec (discRing x), i ⁻¹ᵁ W.1) Γ(Spec (discRing x), V') := ρ.hom.toAlgebra
  let _ : Algebra Γ(Spec (discRing x'), g ⁻¹ᵁ (i ⁻¹ᵁ W.1)) Γ(Spec (discRing x'), g ⁻¹ᵁ V') :=
    ρg.hom.toAlgebra
  let _ : Algebra Γ(Spec (discRing x), V') Γ(Spec (discRing x'), g ⁻¹ᵁ V') :=
    (g.app V').hom.toAlgebra
  let _ : Algebra Γ(Spec (discRing x), i ⁻¹ᵁ W.1) Γ(Spec (discRing x'), g ⁻¹ᵁ V') :=
    (g.app (i ⁻¹ᵁ W.1) ≫ ρg).hom.toAlgebra
  have : IsScalarTower Γ(Spec (discRing x), i ⁻¹ᵁ W.1)
      Γ(Spec (discRing x'), g ⁻¹ᵁ (i ⁻¹ᵁ W.1)) Γ(Spec (discRing x'), g ⁻¹ᵁ V') :=
    .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Γ(Spec (discRing x), i ⁻¹ᵁ W.1) Γ(Spec (discRing x), V')
      Γ(Spec (discRing x'), g ⁻¹ᵁ V') :=
    .of_algebraMap_eq fun t => DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (g.naturality (homOfLE hle').op).symm) t
  have : IsLocalization.Away r Γ(Spec (discRing x), V') :=
    hV.isLocalization_of_eq_basicOpen r _ rfl
  have : IsLocalization.Away
      (algebraMap Γ(Spec (discRing x), i ⁻¹ᵁ W.1) Γ(Spec (discRing x'), g ⁻¹ᵁ (i ⁻¹ᵁ W.1)) r)
      Γ(Spec (discRing x'), g ⁻¹ᵁ V') :=
    hVg.isLocalization_of_eq_basicOpen _ _ hpre
  have hT' := hT.localization (S' := Γ(Spec (discRing x), V'))
    (T' := Γ(Spec (discRing x'), g ⁻¹ᵁ V')) r
  let f : Γ(Spec (discRing x), V') := ρ (i.app W.1 fy)
  have hfreg : IsSMulRegular Γ(Spec (discRing x), V') f := by
    have : Module.Flat Γ(Spec (discRing x), i ⁻¹ᵁ W.1) Γ(Spec (discRing x), V') :=
      IsLocalization.flat _ (Submonoid.powers r)
    exact IsSMulRegular.of_flat fun a b hab =>
      sub_eq_zero.1 (hreg _ (by rw [mul_sub]; exact sub_eq_zero.2 hab))
  let σ : CommRingCat.of k ⟶ Γ(Spec (discRing x), V') :=
    (Scheme.ΓSpecIso (.of k)).inv ≫ (discTupleOver i).hom.appLE ⊤ V' le_top
  let _ : Algebra k Γ(Spec (discRing x), V') := σ.hom.toAlgebra
  let _ : Algebra k Γ(Spec (discRing x'), g ⁻¹ᵁ V') := (σ ≫ g.app V').hom.toAlgebra
  have : IsScalarTower k Γ(Spec (discRing x), V') Γ(Spec (discRing x'), g ⁻¹ᵁ V') :=
    .of_algebraMap_eq fun _ => rfl
  have hσ : Spec.map σ = hV'.fromSpec ≫ (discTupleOver i).hom := by
    rw [Spec.map_comp, ← (isAffineOpen_top (Spec (CommRingCat.of k))).SpecMap_appLE_fromSpec
      (discTupleOver i).hom hV' le_top, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  have hgV : Spec.map (g.app V') ≫ hV'.fromSpec = hVg'.fromSpec ≫ g := by
    rw [Scheme.Hom.app_eq_appLE]
    exact hV'.SpecMap_appLE_fromSpec g hVg' le_rfl
  let c₀ : (Spec (.of Γ(Spec (discRing x), V'))).asOver (Spec (.of k)) ⟶ discTupleOver i :=
    Over.homMk hV'.fromSpec hσ.symm
  let e : (Spec (.of Γ(Spec (discRing x'), g ⁻¹ᵁ V'))).asOver (Spec (.of k)) ⟶
      discTupleOver (g ≫ i) :=
    Over.homMk hVg'.fromSpec (by
      show hVg'.fromSpec ≫ (g ≫ i) ≫ (X ⊗ S).hom = Spec.map (σ ≫ g.app V')
      rw [Spec.map_comp, hσ, ← Category.assoc, ← Category.assoc, ← Category.assoc, hgV]
      simp only [Category.assoc]
      rfl)
  have : IsOpenImmersion c₀.left := inferInstanceAs (IsOpenImmersion hV'.fromSpec)
  have : IsOpenImmersion e.left := inferInstanceAs (IsOpenImmersion hVg'.fromSpec)
  have hU : ∀ t ∈ V', t ∈ i ⁻¹ᵁ graphsComplementOpens x' ↔
      t ∈ (Spec (discRing x)).basicOpen f := fun t ht => by
    have htW : i t ∈ W.1 := hle' ht
    rw [show (Spec (discRing x)).basicOpen f = _ from Scheme.basicOpen_res _ _ _,
      ← Scheme.preimage_basicOpen]
    refine (not_congr ((graphsIdeal x').mem_support_iff_of_mem htW)).trans ?_
    rw [hfy, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]
    exact not_not.trans ⟨fun h => ⟨ht, h⟩, And.right⟩
  have hloc₀ := PrimeSpectrum.localization_away_comap_range (Localization.Away f) f
  have : IsOpenImmersion
      (specInclusion k Γ(Spec (discRing x), V') (Localization.Away f)).left :=
    IsOpenImmersion.of_isLocalization (R := Γ(Spec (discRing x), V'))
      (S := Localization.Away f) f
  have hmem : ∀ p, c₀.left p ∈ jU.left.opensRange ↔
      p ∈ Set.range (specInclusion k Γ(Spec (discRing x), V') (Localization.Away f)).left :=
    fun p => by
      rw [hjU]
      refine (hU _ (hV'.range_fromSpec.subset ⟨p, rfl⟩)).trans ?_
      refine Iff.trans ?_ (Set.ext_iff.1 hloc₀ p).symm
      show p ∈ hV'.fromSpec ⁻¹ᵁ (Spec (discRing x)).basicOpen f ↔ _
      rw [hV'.fromSpec_preimage_basicOpen]
      rfl
  let v : (Spec (.of (Localization.Away f))).asOver (Spec (.of k)) ⟶ U :=
    Over.homMk (IsOpenImmersion.lift jU.left
      (specInclusion k Γ(Spec (discRing x), V') (Localization.Away f) ≫ c₀).left (by
        rintro _ ⟨q, rfl⟩
        exact (hmem _).2 ⟨q, rfl⟩))
      (by
        rw [← Over.w jU]
        exact (IsOpenImmersion.lift_fac_assoc _ _ _ _).trans
          (Over.w (specInclusion k Γ(Spec (discRing x), V') (Localization.Away f) ≫ c₀)))
  have hv : v ≫ jU = specInclusion k Γ(Spec (discRing x), V') (Localization.Away f) ≫ c₀ :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  refine ⟨Γ(Spec (discRing x), V'), Γ(Spec (discRing x'), g ⁻¹ᵁ V'), _, _, _, _, _,
    inferInstance, f, c₀, v, e, inferInstance, hV'.range_fromSpec.subset.trans hrO,
    hV'.range_fromSpec.ge hzr, hfreg, hT',
    (isPullback_of_preimage hv.symm fun p q hq => (hmem p).1 ⟨q, hq⟩).flip,
    isPullback_of_preimage (Over.OverMorphism.ext hgV.symm) fun t q hq => ?_⟩
  exact hVg'.range_fromSpec.ge (show g t ∈ V' from hq ▸ hV'.range_fromSpec.subset ⟨q, rfl⟩)

omit [IsAffine S.left] in
/-- An isomorphism of schemes over the base is one over the base. -/
theorem isIso_over_of_isIso_left {B : Scheme.{u}} {Y Z : Over B} (f : Y ⟶ Z) [IsIso f.left] :
    IsIso f :=
  have : IsIso ((Over.forget B).map f) := inferInstanceAs (IsIso f.left)
  isIso_of_reflects_iso f (Over.forget B)

/-- The disc punctured at the smaller tuple meets the disc of this tuple in its punctured disc. -/
theorem IsDiscInclusion.isPullback_nested
    {g : Spec (discRing x') ⟶ Spec (discRing x)} (hi' : IsDiscInclusion x' (g ≫ i))
    {U P : Over (Spec (CommRingCat.of k))} {jU : U ⟶ discTupleOver i} [IsOpenImmersion jU.left]
    (hjU : jU.left.opensRange = i ⁻¹ᵁ graphsComplementOpens x')
    {jP : P ⟶ discTupleOver (g ≫ i)} [IsOpenImmersion jP.left]
    (hjP : jP.left.opensRange = puncturedAt x' (Set.range id)) {u : P ⟶ U}
    (w : u ≫ jU = jP ≫ nestedDiscHom g i) : IsPullback u jP jU (nestedDiscHom g i) := by
  refine (isPullback_of_preimage w.symm fun z y hy => ?_).flip
  have h : g z ∈ i ⁻¹ᵁ graphsComplementOpens x' := by
    rw [← hjU]
    exact ⟨y, hy⟩
  have hz : z ∈ jP.left.opensRange := by
    rw [hjP, ← hi'.preimage_graphsComplementOpens]
    exact h
  exact hz

end ClassicalLanglands

end
