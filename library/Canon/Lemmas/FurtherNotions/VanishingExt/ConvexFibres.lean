/-
Cohomology with supports in a closed set with compact convex fibres.
-/
import Canon.Lemmas.MicrolocalSheaf.Estimates.Projection
import Canon.Lemmas.MicrolocalSheaf.Manifold.ConstantSheaf
import Canon.Lemmas.FurtherNotions.VanishingExt.RelativeClasses

/-!
# Closed sets with convex fibres

The cohomology of a product with a vector space, with constant coefficients and supports in a closed
set with compact convex fibres, vanishes below the dimension of the vector space.

## Main results

* `FurtherNotions.VanishingExt.classesVanish_of_interval`: closed sets with interval fibres.
* `FurtherNotions.VanishingExt.classesVanish_of_convexFibres`: closed sets with convex fibres.
-/

universe w w' v u

open CategoryTheory Limits TopologicalSpace Opposite Set Function Topology TopCat.SheafComplex
open TopCat.CohomologicalSystem MicrolocalSheaf

noncomputable section

namespace FurtherNotions.VanishingExt

/-! ### Interval fibres

Let `D` be an open subset of `X × ℝ` with interval fibres over an open subset `V` of `X`, and `Z` a
closed subset of `D` with compact interval fibres.  The complement of `Z` in `D` is the union of the
part below and the part above `Z`, which have interval fibres over `V`, and meet over the points
with empty fibre.  So the cohomology of `D` with supports in `Z` is that of `V` with supports in the
projection of `Z`, one degree lower. -/

section Fibres

variable {E : Type u} [TopologicalSpace E]

/-- The open set `D` lies over `V` with nonempty interval fibres. -/
structure LiesOver (D : Opens (E × ℝ)) (V : Opens E) : Prop where
  le : D ≤ Opens.comap ContinuousMap.fst V
  nonempty : ∀ x ∈ V, ∃ t, (x, t) ∈ D
  ordConnected : ∀ x, {t | (x, t) ∈ D}.OrdConnected

variable {A : TopCat.CohomologicalSystem.{w} E} {B : TopCat.CohomologicalSystem.{v} (E × ℝ)}
  {φ : Comparison A B ContinuousMap.fst} (hφ : φ.IsFibrewiseBijective ⊤ ⊤) {V V₀ : Opens E}
  {D U₁ U₂ : Opens (E × ℝ)}

include hφ in
/-- The comparison of the cohomology of the base with that of an open set with interval fibres is
bijective. -/
theorem LiesOver.bijective (h : LiesOver D V) (i : ℤ) :
    Bijective fun a : A.H i V => B.res i h.le (φ.app i V a) :=
  hφ i V le_top D h.le le_top h.nonempty h.ordConnected

include hφ in
/-- Restriction to the union of two open sets with interval fibres that meet over `V₀` is bijective,
one degree above a degree in which restriction from `V` to `V₀` is. -/
theorem injective_and_surjective_res_sup (hV : V₀ ≤ V) (hD : LiesOver D V) (h₁ : LiesOver U₁ V)
    (h₂ : LiesOver U₂ V) (h₀ : LiesOver (U₁ ⊓ U₂) V₀) (hle : U₁ ⊔ U₂ ≤ D) {i : ℤ}
    (hinj : Injective (A.res (i + 1) hV)) (hsurj : Surjective (A.res i hV)) :
    Injective (B.res (i + 1 + 1) hle) ∧ Surjective (B.res (i + 1) hle) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun b hb => ?_, fun c => ?_⟩
  · obtain ⟨a, rfl⟩ := (hD.bijective hφ _).2 b
    have h : (fun a : A.H (i + 1 + 1) V => B.res _ h₁.le (φ.app _ V a)) a =
        (fun a : A.H (i + 1 + 1) V => B.res _ h₁.le (φ.app _ V a)) 0 := by
      have := congrArg (B.res (i + 1 + 1) (le_sup_left : U₁ ≤ U₁ ⊔ U₂)) hb
      simpa [B.res_res] using this
    rw [(h₁.bijective hφ _).1 h]
    simp
  obtain ⟨a₁, h₁c⟩ := (h₁.bijective hφ _).2 (B.res (i + 1) le_sup_left c)
  obtain ⟨a₂, h₂c⟩ := (h₂.bijective hφ _).2 (B.res (i + 1) le_sup_right c)
  have hres : ∀ (a : A.H (i + 1) V) {U : Opens (E × ℝ)} (hU : U₁ ⊓ U₂ ≤ U)
      (h : U ≤ Opens.comap ContinuousMap.fst V),
      B.res (i + 1) h₀.le (φ.app (i + 1) V₀ (A.res (i + 1) hV a)) =
        B.res (i + 1) hU (B.res (i + 1) h (φ.app (i + 1) V a)) := fun a U hU h => by
    rw [φ.app_res, B.res_res, B.res_res]
  obtain rfl : a₁ = a₂ := by
    refine hinj ((h₀.bijective hφ _).1 ?_)
    dsimp only at h₁c h₂c ⊢
    rw [hres a₁ inf_le_left h₁.le, hres a₂ inf_le_right h₂.le, h₁c, h₂c, B.res_res, B.res_res]
  dsimp only at h₁c h₂c
  refine ⟨B.res (i + 1) hD.le (φ.app (i + 1) V a₁), ?_⟩
  obtain ⟨a, ha⟩ := B.exists_δ_eq i U₁ U₂
    (B.res (i + 1) hle (B.res (i + 1) hD.le (φ.app (i + 1) V a₁)) - c)
    (by rw [map_sub, B.res_res, B.res_res, h₁c, sub_self])
    (by rw [map_sub, B.res_res, B.res_res, h₂c, sub_self])
  rw [← sub_eq_zero, ← ha, B.δ_eq_zero_iff]
  obtain ⟨a₀, rfl⟩ := (h₀.bijective hφ _).2 a
  obtain ⟨a', rfl⟩ := hsurj a₀
  refine ⟨B.res i h₁.le (φ.app i V a'), 0, ?_⟩
  dsimp only
  rw [map_zero, sub_zero, φ.app_res, B.res_res, B.res_res]

end Fibres

section Geometry

variable {E : Type u} [TopologicalSpace E] {Z : Set (E × ℝ)} {R : ℝ}

/-- An open condition on all points of the fibres of a closed set with bounded fibres is open. -/
theorem isOpen_setOf_forall_fibre {P : Type*} [TopologicalSpace P] {q : P → E} (hq : Continuous q)
    {T : Set E} (hT : IsOpen T) (hZ : IsOpen (T ×ˢ univ \ Z)) (hR : ∀ p ∈ Z, p.2 ∈ Icc (-R) R)
    {Q : P → ℝ → Prop} (hQ : IsOpen {z : P × ℝ | Q z.1 z.2}) :
    IsOpen {p : P | q p ∈ T ∧ ∀ v, (q p, v) ∈ Z → Q p v} := by
  refine isOpen_iff_mem_nhds.2 fun p₀ hp₀ => ?_
  have h : ∀ᶠ p in 𝓝 p₀, ∀ v ∈ Icc (-R) R, (q p, v) ∈ Z → Q p v := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun v _ => ?_
    by_cases hv : (q p₀, v) ∈ Z
    · filter_upwards [hQ.mem_nhds (show (p₀, v) ∈ _ from hp₀.2 v hv)] with z hz _ using hz
    · have hc : Continuous fun z : P × ℝ => (q z.1, z.2) := by fun_prop
      filter_upwards [(hZ.preimage hc).mem_nhds (show (p₀, v) ∈ _ from ⟨⟨hp₀.1, trivial⟩, hv⟩)]
        with z hz h
      exact (hz.2 h).elim
  filter_upwards [(hT.preimage hq).mem_nhds hp₀.1, h] with p hp h
  exact ⟨hp, fun v hv => h v (hR _ hv) hv⟩

variable {D : Opens (E × ℝ)} {V : Opens E}

/-- The complement of a closed set with compact interval fibres is the union of the part below and
the part above it. -/
theorem exists_liesOver_sup (hD : LiesOver D V) (hZD : Z ⊆ D)
    (hZ : IsOpen ((V : Set E) ×ˢ univ \ Z)) (hR : ∀ p ∈ Z, p.2 ∈ Icc (-R) R)
    (hc : ∀ x, {t | (x, t) ∈ Z}.OrdConnected) {V₀ : Opens E}
    (hV₀ : (V₀ : Set E) = {x ∈ V | ∀ t, (x, t) ∉ Z}) :
    ∃ U₁ U₂ : Opens (E × ℝ), LiesOver U₁ V ∧ LiesOver U₂ V ∧ LiesOver (U₁ ⊓ U₂) V₀ ∧
      ((U₁ ⊔ U₂ : Opens (E × ℝ)) : Set (E × ℝ)) = (D : Set (E × ℝ)) \ Z := by
  have hS : ∀ x ∈ V, IsCompact {t | (x, t) ∈ Z} := by
    refine fun x hx => isCompact_Icc.of_isClosed_subset ?_ (s := Icc (-R) R) fun t ht => hR _ ht
    have : {t | (x, t) ∈ Z}ᶜ = (fun t => (x, t)) ⁻¹' ((V : Set E) ×ˢ univ \ Z) := by
      ext t
      simp [hx]
    exact isOpen_compl_iff.1 (this ▸ hZ.preimage (by fun_prop))
  have hint : ∀ x t, (x, t) ∈ D → ∀ᶠ s in 𝓝 t, (x, s) ∈ D := fun x t h =>
    (D.isOpen.preimage (by fun_prop : Continuous fun s : ℝ => (x, s))).mem_nhds h
  have h₁ : IsOpen {p : E × ℝ | p.1 ∈ V ∧ ∀ t, (p.1, t) ∈ Z → p.2 < t} :=
    isOpen_setOf_forall_fibre continuous_fst V.isOpen hZ hR
      (isOpen_lt (by fun_prop) (by fun_prop))
  have h₂ : IsOpen {p : E × ℝ | p.1 ∈ V ∧ ∀ t, (p.1, t) ∈ Z → t < p.2} :=
    isOpen_setOf_forall_fibre continuous_fst V.isOpen hZ hR
      (isOpen_lt (by fun_prop) (by fun_prop))
  refine ⟨D ⊓ ⟨_, h₁⟩, D ⊓ ⟨_, h₂⟩, ⟨fun p hp => hp.2.1, fun x hx => ?_, fun x => ?_⟩,
    ⟨fun p hp => hp.2.1, fun x hx => ?_, fun x => ?_⟩,
    ⟨fun p hp => ?_, fun x hx => ?_, fun x => ?_⟩, ?_⟩
  · rcases {t | (x, t) ∈ Z}.eq_empty_or_nonempty with he | hne
    · obtain ⟨t, ht⟩ := hD.nonempty x hx
      exact ⟨t, ht, hx, fun s hs => (he.subset hs).elim⟩
    · obtain ⟨t, ht, hle⟩ := (hS x hx).exists_isLeast hne
      obtain ⟨s, hs, hst⟩ := (((hint x t (hZD ht)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Iio t))).exists
      exact ⟨s, hs, hx, fun r hr => lt_of_lt_of_le hst (hle hr)⟩
  · exact ⟨fun a ha b hb c hc => ⟨(hD.ordConnected x).out ha.1 hb.1 hc, ha.2.1,
      fun t ht => lt_of_le_of_lt hc.2 (hb.2.2 t ht)⟩⟩
  · rcases {t | (x, t) ∈ Z}.eq_empty_or_nonempty with he | hne
    · obtain ⟨t, ht⟩ := hD.nonempty x hx
      exact ⟨t, ht, hx, fun s hs => (he.subset hs).elim⟩
    · obtain ⟨t, ht, hle⟩ := (hS x hx).exists_isGreatest hne
      obtain ⟨s, hs, hst⟩ := (((hint x t (hZD ht)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi t))).exists
      exact ⟨s, hs, hx, fun r hr => lt_of_le_of_lt (hle hr) hst⟩
  · exact ⟨fun a ha b hb c hc => ⟨(hD.ordConnected x).out ha.1 hb.1 hc, ha.2.1,
      fun t ht => (ha.2.2 t ht).trans_le hc.1⟩⟩
  · exact hV₀.symm.subset ⟨hp.1.2.1, fun t ht => lt_asymm (hp.1.2.2 t ht) (hp.2.2.2 t ht)⟩
  · obtain ⟨hxV, h⟩ := hV₀.subset hx
    obtain ⟨t, ht⟩ := hD.nonempty x hxV
    exact ⟨t, ⟨ht, hxV, fun s hs => (h s hs).elim⟩, ht, hxV, fun s hs => (h s hs).elim⟩
  · exact ⟨fun a ha b hb c hc => ⟨⟨(hD.ordConnected x).out ha.1.1 hb.1.1 hc, ha.1.2.1,
      fun t ht => lt_of_le_of_lt hc.2 (hb.1.2.2 t ht)⟩, (hD.ordConnected x).out ha.1.1 hb.1.1 hc,
      ha.1.2.1, fun t ht => (ha.2.2.2 t ht).trans_le hc.1⟩⟩
  · ext ⟨x, t⟩
    constructor
    · rintro (h | h)
      · exact ⟨h.1, fun hz => lt_irrefl _ (h.2.2 t hz)⟩
      · exact ⟨h.1, fun hz => lt_irrefl _ (h.2.2 t hz)⟩
    · rintro ⟨h, hz⟩
      by_contra hno
      have h₁ : ¬ ∀ s, (x, s) ∈ Z → t < s := fun h' => hno (Or.inl ⟨h, hD.le h, h'⟩)
      have h₂ : ¬ ∀ s, (x, s) ∈ Z → s < t := fun h' => hno (Or.inr ⟨h, hD.le h, h'⟩)
      push Not at h₁ h₂
      obtain ⟨a, ha, hat⟩ := h₁
      obtain ⟨b, hb, htb⟩ := h₂
      exact hz ((hc x).out ha hb ⟨hat, htb⟩)

end Geometry

section Constant

variable {k : Type u} [Ring k] {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X]
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of X))]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (X × ℝ)))]

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

/-- The cohomology of an open set with interval fibres, with supports in a closed subset with
compact interval fibres, vanishes one degree above a degree in which that of the base with supports
in the projection of the subset vanishes. -/
theorem classesVanish_of_interval (A : ModuleCat.{u} k) {V Ω₀ : Opens X} {D Ω : Opens (X × ℝ)}
    {Z : Set (X × ℝ)} {R : ℝ} (hD : LiesOver D V) (hZD : Z ⊆ D)
    (hZ : IsOpen ((V : Set X) ×ˢ univ \ Z)) (hR : ∀ p ∈ Z, p.2 ∈ Icc (-R) R)
    (hc : ∀ x, {t | (x, t) ∈ Z}.OrdConnected)
    (hΩ₀ : (V : Set X) ∩ Ω₀ = {x ∈ V | ∀ t, (x, t) ∉ Z})
    (hΩ : (D : Set (X × ℝ)) ∩ Ω = (D : Set (X × ℝ)) \ Z) {i : ℤ}
    (h : ClassesVanish ((DerivedCategory.singleFunctor _ 0).obj
      (constantSheafObj k (TopCat.of X) A)) i Ω₀ V) :
    ClassesVanish ((DerivedCategory.singleFunctor _ 0).obj
      (constantSheafObj k (TopCat.of (X × ℝ)) A)) (i + 1) Ω D := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨I, n, hIb, hIi, hIK, ⟨e⟩⟩ := exists_injective_complex
    ⟨(DerivedCategory.singleFunctor _ 0).obj (constantSheafObj k (TopCat.of X) A), 0, inferInstance⟩
  obtain ⟨J, m, u, hJb, hJi, hJK, hu⟩ := exists_projection_model hIb
  have hflI : ∀ i, (I.X i).IsFlasque := fun i => isFlasque_of_injective (I.X i)
  have hflJ : ∀ i, (J.X i).IsFlasque := fun i => isFlasque_of_injective (J.X i)
  have : IsIso (DerivedCategory.Q.map ((projComplexAdjunction.homEquiv I J).symm u)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hu
  let e' : DerivedCategory.Q.obj J ≅ (DerivedCategory.singleFunctor _ 0).obj
      (constantSheafObj k (TopCat.of (X × ℝ)) A) :=
    (asIso (DerivedCategory.Q.map ((projComplexAdjunction.homEquiv I J).symm u))).symm ≪≫
      ((TopCat.Sheaf.pullback (ModuleCat.{u} k)
        (projMap X)).mapDerivedCategoryFactors.app I).symm ≪≫
      (derivedInverseImage k (projMap X)).mapIso e ≪≫ derivedInverseImageConstantIso k (projMap X) A
  obtain ⟨U₁, U₂, h₁, h₂, h₀, hU⟩ := exists_liesOver_sup hD hZD hZ hR hc (V₀ := V ⊓ Ω₀) hΩ₀
  have hle : U₁ ⊔ U₂ ≤ D := fun p hp => (hU.subset hp).1
  refine ClassesVanish.of_iso (classesVanish_Q_iff.2 ?_) e'
  have h' := (forall_isRelCoboundary_iff hflI inf_le_left rfl).1
    (classesVanish_Q_iff.1 (h.of_iso e.symm))
  exact (forall_isRelCoboundary_iff hflJ hle (Opens.ext (hΩ.trans hU.symm))).2
    (injective_and_surjective_res_sup (isFibrewiseBijective_projection hflI hIb hflJ hJb hu)
      inf_le_left hD h₁ h₂ h₀ hle h'.1 h'.2)

end Constant

/-! ### Convex fibres

Let `Z` be a closed subset of `O × V`, where `O` is an open subset of a normed space `N`, whose
fibres over `O` are convex and lie in one compact subset of an open convex set `B`.  Then the
cohomology of `O × B` with supports in `Z` and constant coefficients vanishes below the dimension of
`V`, for it is that of `O` with supports in the projection of `Z`, in the degree lowered by the
dimension. -/

variable {k : Type u} [Ring k] {N : Type u} [NormedAddCommGroup N] [NormedSpace ℝ N]
  [FiniteDimensional ℝ N]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- The cohomology with supports in a closed set with compact convex fibres vanishes below the
dimension of the fibres. -/
theorem classesVanish_of_convexFibres (A : ModuleCat.{u} k) {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {O : Opens N} {B C : Set V} (hB : IsOpen B)
    (hBc : Convex ℝ B) (hC : IsCompact C) (hCB : C ⊆ B) {Z : Set (N × V)}
    (hZ : IsOpen ((O : Set N) ×ˢ univ \ Z)) (hZC : Z ⊆ (O : Set N) ×ˢ C)
    (hc : ∀ y, Convex ℝ {v | (y, v) ∈ Z}) {Ω D : Opens (N × V)}
    (hD : (D : Set (N × V)) = (O : Set N) ×ˢ B)
    (hΩ : (D : Set (N × V)) ∩ Ω = (D : Set (N × V)) \ Z) {i : ℤ} (hi : i < Module.finrank ℝ V) :
    ClassesVanish ((DerivedCategory.singleFunctor _ 0).obj
      (constantSheafObj k (TopCat.of (N × V)) A)) i Ω D := by
  induction hn : Module.finrank ℝ V generalizing V i with
  | zero => exact classesVanish_of_neg inferInstance (by omega)
  | succ n ih =>
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℝ hv
  let l : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f
  obtain ⟨e, he⟩ : ∃ e : V, l e = 1 := ⟨(l v)⁻¹ • v, by simp [l, hf]⟩
  obtain ⟨Φ, hΦ⟩ := exists_splitting (N := N) l he
  have hsymm : ∀ (w : l.ker) (t : ℝ), Φ.symm ((0 : N), (w : V) + t • e) = ((0, w), t) := fun w t =>
    Φ.symm_apply_eq.2 (hΦ ((0, w), t)).symm
  have hsplit : ∀ v : V, ((Φ.symm (0, v)).1.2 : V) + (Φ.symm (0, v)).2 • e = v := fun v =>
    congrArg Prod.snd ((hΦ (Φ.symm (0, v))).symm.trans (Φ.apply_symm_apply _))
  have hcomb : ∀ (a b t t' : ℝ) (w w' : l.ker), a • ((w : V) + t • e) + b • ((w' : V) + t' • e) =
      ((a • w + b • w' : l.ker) : V) + (a * t + b * t') • e := fun a b t t' w w' => by
    simp only [Submodule.coe_add, Submodule.coe_smul]
    module
  let B₁ : Set l.ker := {w | ∃ t : ℝ, (w : V) + t • e ∈ B}
  let C₁ : Set l.ker := (fun v : V => (Φ.symm (0, v)).1.2) '' C
  let Z₁ : Set (N × l.ker) := {x | ∃ t, Φ (x, t) ∈ Z}
  have hB₁ : IsOpen B₁ := by
    have : B₁ = ⋃ t : ℝ, (fun w : l.ker => (w : V) + t • e) ⁻¹' B := by
      ext w
      simp [B₁]
    exact this ▸ isOpen_iUnion fun t => hB.preimage (by fun_prop)
  have hBc₁ : Convex ℝ B₁ := by
    rintro w ⟨t, ht⟩ w' ⟨t', ht'⟩ a b ha hb hab
    exact ⟨a * t + b * t', (hcomb a b t t' w w').subst (motive := (· ∈ B)) (hBc ht ht' ha hb hab)⟩
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn (f := fun v : V => (Φ.symm (0, v)).2)
    (by fun_prop)
  have hopen : IsOpen ((((O : Set N) ×ˢ (univ : Set l.ker)) ×ˢ (univ : Set ℝ)) \ Φ ⁻¹' Z) := by
    have : (((O : Set N) ×ˢ (univ : Set l.ker)) ×ˢ (univ : Set ℝ)) \ Φ ⁻¹' Z =
        Φ ⁻¹' ((O : Set N) ×ˢ univ \ Z) := by
      ext z
      simp [hΦ]
    exact this ▸ hZ.preimage Φ.continuous
  have hmem : ∀ {x : N × l.ker} {t : ℝ}, Φ (x, t) ∈ Z →
      x.1 ∈ O ∧ (x.2 : V) + t • e ∈ C := fun {x t} h => by
    have := hZC h
    rw [hΦ] at this
    exact this
  have hZR : ∀ p ∈ Φ ⁻¹' Z, p.2 ∈ Icc (-R) R := fun p hp => by
    have := hR _ (hmem hp).2
    rw [hsymm] at this
    exact abs_le.1 this
  let D₁ : Opens (N × l.ker) := ⟨(O : Set N) ×ˢ B₁, O.isOpen.prod hB₁⟩
  have hΩ₁ : IsOpen {x : N × l.ker | x ∈ (O : Set N) ×ˢ univ ∧ ∀ t, (x, t) ∈ Φ ⁻¹' Z → False} :=
    isOpen_setOf_forall_fibre continuous_id (O.isOpen.prod isOpen_univ) hopen hZR
      (by simp)
  have hdiff : {x : N × l.ker | x ∈ (O : Set N) ×ˢ univ ∧ ∀ t, (x, t) ∈ Φ ⁻¹' Z → False} =
      (O : Set N) ×ˢ univ \ Z₁ := by
    ext x
    simp [Z₁]
  have hD₁ : (D₁ : Set (N × l.ker)) ∩ (⟨_, hΩ₁⟩ : Opens (N × l.ker)) =
      {x ∈ D₁ | ∀ t, (x, t) ∉ Φ ⁻¹' Z} := by
    ext x
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨h.1.1, trivial⟩, h.2⟩⟩
  have hfin : Module.finrank ℝ l.ker = n := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero (f := (l : V →ₗ[ℝ] ℝ))
      (fun h => one_ne_zero (he.symm.trans (congrArg (fun g : V →ₗ[ℝ] ℝ => g e) h)))
    omega
  have hCB₁ : C₁ ⊆ B₁ := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨(Φ.symm (0, v)).2, by rw [hsplit]; exact hCB hv⟩
  have hZC₁ : Z₁ ⊆ (O : Set N) ×ˢ C₁ := by
    rintro ⟨y, w⟩ ⟨t, ht⟩
    exact ⟨(hmem ht).1, _, (hmem ht).2, congrArg (fun z => z.1.2) (hsymm w t)⟩
  have hc₁ : ∀ y, Convex ℝ {w | (y, w) ∈ Z₁} := by
    rintro y w ⟨t, ht⟩ w' ⟨t', ht'⟩ a b ha hb hab
    refine ⟨a * t + b * t', ?_⟩
    rw [hΦ] at ht ht' ⊢
    exact (hcomb a b t t' w w').subst (motive := fun v => (y, v) ∈ Z) (hc y ht ht' ha hb hab)
  have h₁ := ih (i := i - 1) hB₁ hBc₁
    (hC.image (f := fun v : V => (Φ.symm (0, v)).1.2) (by fun_prop)) hCB₁
    (show IsOpen ((O : Set N) ×ˢ univ \ Z₁) from hdiff ▸ hΩ₁) hZC₁ hc₁
    (rfl : (D₁ : Set (N × l.ker)) = (O : Set N) ×ˢ B₁) (Ω := ⟨_, hΩ₁⟩)
    (hD₁.trans (by ext x; simp [Z₁])) (by omega) hfin
  have hmemD : ∀ {x : N × l.ker} {t : ℝ}, Φ (x, t) ∈ D ↔ x.1 ∈ O ∧ (x.2 : V) + t • e ∈ B :=
    fun {x t} => by
      rw [hΦ, ← SetLike.mem_coe, hD]
      rfl
  have hconv : ∀ {S : Set V}, Convex ℝ S → ∀ w : l.ker,
      {t : ℝ | (w : V) + t • e ∈ S}.OrdConnected :=
    fun {S} hS w => Convex.ordConnected fun t ht t' ht' a b ha hb hab => by
      have := (hcomb a b t t' w w).subst (motive := (· ∈ S)) (hS ht ht' ha hb hab)
      rwa [← add_smul, hab, one_smul] at this
  have h₂ := classesVanish_of_interval A (D := ⟨Φ ⁻¹' D, D.isOpen.preimage Φ.continuous⟩)
    (Ω := ⟨Φ ⁻¹' Ω, Ω.isOpen.preimage Φ.continuous⟩) (V := D₁) (Z := Φ ⁻¹' Z) (R := R)
    ⟨fun p hp => ⟨(hmemD.1 hp).1, p.2, (hmemD.1 hp).2⟩, fun x ⟨hx, t, ht⟩ => ⟨t, hmemD.2 ⟨hx, ht⟩⟩,
      fun x => ?_⟩ (fun p hp => hmemD.2 ⟨(hmem hp).1, hCB (hmem hp).2⟩) ?_ hZR (fun x => ?_) hD₁
      (congrArg (Φ ⁻¹' ·) hΩ) h₁
  · rw [sub_add_cancel] at h₂
    have hj : Topology.IsOpenEmbedding (TopCat.ofHom (Φ : C((N × l.ker) × ℝ, N × V))) :=
      Φ.toHomeomorph.isOpenEmbedding
    have := (classesVanish_inverseImage_iff rfl hj _).1 (h₂.of_iso
      (derivedInverseImageConstantIso k (TopCat.ofHom (Φ : C((N × l.ker) × ℝ, N × V))) A).symm)
    convert this
    exact Opens.ext (image_preimage_eq _ Φ.surjective).symm
  · by_cases hx : x.1 ∈ O
    · convert hconv hBc x.2 using 3
      exact (hmemD.trans (and_iff_right hx))
    · convert ordConnected_empty
      exact eq_empty_of_forall_notMem fun t ht => hx (hmemD.1 ht).1
  · convert (D₁.isOpen.prod isOpen_univ).inter hopen using 1
    ext z
    exact ⟨fun h => ⟨h.1, ⟨⟨h.1.1.1, trivial⟩, trivial⟩, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  · convert hconv (hc x.1) x.2 using 3
    exact iff_of_eq (congrArg (· ∈ Z) (hΦ _))

end FurtherNotions.VanishingExt

end
