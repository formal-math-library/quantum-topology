/-
Products with the class of the divisor at infinity.
-/
import Canon.Lemmas.FurtherNotions.ChernClass.InfinityBundle

/-!
# Products with the class of the divisor at infinity

A class of the projective completion is zero on the divisor at infinity when its product with the
class of this divisor is zero.  For the product lifts to a class relative to the finite part, to
which every class of this part extends, and near the divisor the Thom isomorphism holds.

## Main definitions

* `FurtherNotions.ChernClass.infinityLine`: the divisor at infinity.

## Main results

* `FurtherNotions.ChernClass.eq_zero_of_cup_eq_zero`: a product with a Thom class.
* `FurtherNotions.ChernClass.pullback_infinityLine_eq_zero`.
* `FurtherNotions.ChernClass.eq_zero_of_pullback_mul`: the case of a line bundle.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon OpenCochains GromovWitten

noncomputable section

namespace FurtherNotions.ChernClass

/-- The product of a coboundary with a relative cocycle is the coboundary of a relative cochain. -/
theorem exists_singularCoboundary_eq_cup {W : Type} [TopologicalSpace W] {D : Set W} {n : ℕ}
    {φ : singularCochain W ℂ n} (hφ : φ ∈ singularCoboundariesB ℂ W ℂ n)
    (η : relativeCocycles ℂ W ℂ D 2) :
    ∃ e : relativeCochains ℂ W ℂ D (n + 1), singularCoboundary ℂ W ℂ (n + 1) e.1 =
      cochainCupAux (LinearMap.mul ℂ ℂ) n 2 (n + 2) φ η.1 := by
  cases n with
  | zero =>
    rw [show φ = 0 from hφ]
    exact ⟨0, by simp⟩
  | succ n =>
    obtain ⟨ψ, rfl⟩ := hφ
    exact ⟨⟨cochainCupAux (LinearMap.mul ℂ ℂ) n 2 (n + 2) ψ η.1,
      cochainCupAux_mem_relativeCochains_right _ η.2.1 _ _ _⟩,
      singularCoboundary_cochainCupAux_of_cocycle ψ η.2.2⟩

/-- **A class whose product with a Thom class is zero**: the product is taken on a larger space,
whose classes have to restrict to all classes of the part where the Thom class vanishes. -/
theorem eq_zero_of_cup_eq_zero {P W B : Type} [TopologicalSpace P] [TopologicalSpace W]
    [TopologicalSpace B] {S : Set P} {D : Set W} {ι : C(W, P)} (hι : MapsTo ι D S) {q : C(W, B)}
    {η : relativeCocycles ℂ P ℂ S 2}
    (h : HasThomIso q (k := 1) (relativeCocycleMap ℂ ℂ 2 ι hι η)) {n : ℕ}
    (hsurj : Function.Surjective (singularCohomologyB.map ℂ ℂ (n + 1)
      ((ContinuousMap.id P).restrict S)))
    {a : singularCohomologyB ℂ P ℂ n} (ha : cupProductB (LinearMap.mul ℂ ℂ) a
      (absoluteClass (k := 2) η) = 0) {b : singularCohomologyB ℂ B ℂ n}
    (hb : singularCohomologyB.map ℂ ℂ n ι a = singularCohomologyB.map ℂ ℂ n q b) : b = 0 := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨β, rfl⟩ := singularCohomologyB.exists_mk_eq b
  rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk,
    singularCohomologyB.mk_eq_mk_iff] at hb
  obtain ⟨e, he⟩ := exists_singularCoboundary_eq_cup hb (relativeCocycleMap ℂ ℂ 2 ι hι η)
  obtain ⟨w, hw⟩ := (mem_singularCoboundaries_succ_iff (n := n + 1)).1
    (singularCohomologyB.mk_eq_zero_iff.1 ha)
  change singularCoboundary ℂ P ℂ (n + 1) w = cochainCupAux (LinearMap.mul ℂ ℂ) n 2
    (n + 2) φ.1 η.1 at hw
  have hD : cochainCupAux (LinearMap.mul ℂ ℂ) n 2 (n + 2) φ.1 η.1 ∈
      relativeCochains ℂ P ℂ S (n + 2) := cochainCupAux_mem_relativeCochains_right _ η.2.1 _ _ _
  obtain ⟨γ, hγ⟩ := hsurj (Submodule.Quotient.mk ⟨singularCochainMap ℂ ℂ (n + 1)
    ((ContinuousMap.id P).restrict S) w, LinearMap.mem_ker.2 (by
      rw [← singularCochainMap_singularCoboundary, hw]
      exact mem_relativeCochains_iff_restrict_eq_zero.1 hD)⟩)
  obtain ⟨θ, rfl⟩ := singularCohomologyB.exists_mk_eq γ
  rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_mk_iff, coe_singularCocycleMap] at hγ
  obtain ⟨v, hv, hvD⟩ := exists_cocycle_restrict_eq (W := P) hγ
  have hw' : w - θ.1 + v ∈ relativeCochains ℂ P ℂ S (n + 1) := by
    rw [mem_relativeCochains_iff_restrict_eq_zero, map_add, map_sub, hvD, sub_add_sub_cancel,
      sub_self]
  refine singularCohomologyB.mk_eq_zero_iff.2 (h.injective n β (⟨_,
    singularCochainMap_mem_relativeCochains_of_mapsTo ℂ ℂ (n + 1) ι hι hw'⟩ - e) ?_)
  change singularCoboundary ℂ W ℂ (n + 1) (singularCochainMap ℂ ℂ (n + 1) ι _ - e.1) = _
  rw [map_sub, he, ← singularCochainMap_singularCoboundary, map_add, map_sub, hw, hv,
    LinearMap.mem_ker.1 θ.2, sub_zero, add_zero, singularCochainMap_cochainCupAux]
  change _ - cochainCupAux _ _ _ _ (singularCochainMap ℂ ℂ n ι φ.1 -
    singularCochainMap ℂ ℂ n q β.1) _ = _
  rw [map_sub (cochainCupAux _ _ _ _), LinearMap.sub_apply]
  exact sub_sub_cancel _ _

/-- The components of a product with a homogeneous class. -/
theorem mul_of_apply {X : Type} [TopologicalSpace X] (a : ComplexCohomology X) {k : ℕ}
    (b : singularCohomologyB ℂ X ℂ k) (n : ℕ) :
    (a * ComplexCohomology.of k b) (n + k) = cupProductB (LinearMap.mul ℂ ℂ) (a n) b := by
  classical
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [add_mul, DirectSum.add_apply, DirectSum.add_apply, hx, hy, map_add,
      LinearMap.add_apply]
  | of l a =>
    rw [show DirectSum.of _ l a * ComplexCohomology.of k b =
      DirectSum.of (fun n => singularCohomologyB ℂ X ℂ n) (l + k)
        (cupProductB (LinearMap.mul ℂ ℂ) a b) from DirectSum.of_mul_of _ _]
    by_cases h : l = n
    · subst h
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ (Ne.symm h),
        map_zero, LinearMap.zero_apply]

/-- Every class on the line bundle of a character is the pull-back of its restriction along a
section. -/
theorem map_map_characterSection {G : Type} [Group G] {Q : Type} [TopologicalSpace Q]
    [MulAction G Q] {K : Subgroup G} {χ : K →* ℂˣ} [ContinuousConstSMul G Q]
    (F : CharacterFrame Q K χ) {f : C(Q, ℂ)} (hf : ∀ (k : K) x, f (k • x) = (χ k : ℂ) * f x)
    {n : ℕ} (a : singularCohomologyB ℂ (CharacterLine K χ Q) ℂ n) :
    singularCohomologyB.map ℂ ℂ n characterLineProj
      (singularCohomologyB.map ℂ ℂ n (characterSection hf) a) = a := by
  have h (b : singularCohomologyB ℂ (OrbitSpace K Q) ℂ n) : singularCohomologyB.map ℂ ℂ n
      (characterSection hf) (singularCohomologyB.map ℂ ℂ n characterLineProj b) = b := by
    rw [singularCohomologyB.map_map, characterLineProj_comp_characterSection,
      singularCohomologyB.map_id, LinearMap.id_apply]
  rw [← map_map_section (R := ℂ) F.lineAtlas.zeroSection_comp_homotopic a, h]

variable (V : Type) [MulAction ℂ V] [TopologicalSpace V]

/-- The lines in the fibres as the points of the divisor at infinity. -/
def infinityLine :
    C(OrbitSpace (⊤ : Subgroup (Unit → ℂˣ)) (NonzeroVector V), ProjectiveCompletion V) :=
  (infinityBundleMap V).comp (characterSection (χ := scalarCharacter)
    (f := (0 : C(NonzeroVector V, ℂ))) fun _ _ => (mul_zero _).symm)

variable {V} {B : Type} [ContinuousSMul ℂ V] [TopologicalSpace B] {p : C(V, B)} {z : C(B, V)}
  {π : C(ProjectiveCompletion V, B)}

/-- The vectors contract to the zero vectors. -/
theorem comp_homotopic_id (hz : ∀ x, z (p x) = (0 : ℂ) • x) :
    (z.comp p).Homotopic (ContinuousMap.id V) :=
  ⟨⟨⟨fun q => ((q.1 : ℝ) : ℂ) • q.2, by fun_prop⟩, fun x => by simp [hz], fun x => by simp⟩⟩

/-- The cohomology of the base maps onto the cohomology of the finite part. -/
theorem surjective_pullToComplement_finitePart (hz : ∀ x, z (p x) = (0 : ℂ) • x)
    (hπ : ∀ x t h, π (.mk x t h) = p x) (n : ℕ) :
    Function.Surjective (pullToComplement ℂ π (ProjectiveCompletion.finitePart V) n) := fun y => by
  have he := singularCohomologyB.bijective_map_of_homotopyEquiv (R := ℂ) (A := ℂ)
    ((isHomeomorph_finiteLine V).homeomorph _).toHomotopyEquiv (finiteLine V) rfl n
  refine ⟨singularCohomologyB.map ℂ ℂ n z (singularCohomologyB.map ℂ ℂ n (finiteLine V) y),
    he.1 ?_⟩
  rw [pullToComplement, singularCohomologyB.map_map, singularCohomologyB.map_map,
    show z.comp ((π.comp ((ContinuousMap.id _).restrict (ProjectiveCompletion.finitePart V))).comp
      (finiteLine V)) = z.comp p from ContinuousMap.ext fun x => congrArg z (hπ _ _ _),
    singularCohomologyB.map_apply_eq_of_homotopic n (comp_homotopic_id hz),
    singularCohomologyB.map_id]
  rfl

/-- **A class whose product with the class of the divisor at infinity is zero** is zero on this
divisor. -/
theorem pullback_infinityLine_eq_zero (F : CharacterFrame (NonzeroVector V) ⊤ scalarCharacter)
    (hz : ∀ x, z (p x) = (0 : ℂ) • x) (hπ : ∀ x t h, π (.mk x t h) = p x)
    {ζ : ComplexCohomology (ProjectiveCompletion V)} (hζ : ProjectiveCompletion.IsInfinityClass ζ)
    {a : ComplexCohomology (ProjectiveCompletion V)} (h : a * ζ = 0) :
    ComplexCohomology.pullback (infinityLine V) a = 0 := by
  obtain ⟨c, hc, rfl⟩ := isInfinityClass_iff.1 hζ
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine DFinsupp.ext fun n => ?_
  have h1 := congrArg (fun b => b (n + 2)) h
  rw [mul_of_apply] at h1
  refine (StableMappingClass.ComplexCohomology.pullback_apply _ _ _).trans
    (eq_zero_of_cup_eq_zero (mapsTo_infinityBundleMap V)
    (hasThomIso_of_thomHom (F.lineAtlas.isExactAt_cone_thomHom _ (map_infinityBundleMap_eq F hc)))
    (fun y => ?_) h1 ?_)
  · obtain ⟨b, hb⟩ := surjective_pullToComplement_finitePart hz hπ (n + 1) y
    exact ⟨singularCohomologyB.map ℂ ℂ (n + 1) π b, (singularCohomologyB.map_map ..).trans hb⟩
  · rw [infinityLine, ← singularCohomologyB.map_map]
    exact (map_map_characterSection F _ _).symm

/-- The projection of the lines in the fibres. -/
def orbitProj (hp : ∀ (a : ℂ) x, p (a • x) = p x) :
    C(OrbitSpace (⊤ : Subgroup (Unit → ℂˣ)) (NonzeroVector V), B) :=
  ⟨Quotient.lift (fun x => p x.1) fun _ _ ⟨_, ht⟩ => ht ▸ hp _ _,
    (p.continuous.comp continuous_subtype_val).quotient_lift _⟩

/-- **A class of the base is zero** when its product with the class of the divisor at infinity is
so. -/
theorem eq_zero_of_pullback_mul (F : CharacterFrame (NonzeroVector V) ⊤ scalarCharacter)
    (hp : ∀ (a : ℂ) x, p (a • x) = p x) (hz : ∀ x, z (p x) = (0 : ℂ) • x)
    (hπ : ∀ x t h, π (.mk x t h) = p x)
    {s : C(B, OrbitSpace (⊤ : Subgroup (Unit → ℂˣ)) (NonzeroVector V))}
    (hs : (orbitProj hp).comp s = ContinuousMap.id B)
    {ζ : ComplexCohomology (ProjectiveCompletion V)} (hζ : ProjectiveCompletion.IsInfinityClass ζ)
    {a : ComplexCohomology B} (h : ComplexCohomology.pullback π a * ζ = 0) : a = 0 := by
  have hk : π.comp (infinityLine V) = orbitProj hp := ContinuousMap.ext fun w => by
    obtain ⟨w, rfl⟩ := Quotient.mk_surjective w
    exact hπ _ _ _
  have h1 := congrArg (ComplexCohomology.pullback s) (pullback_infinityLine_eq_zero F hz hπ hζ h)
  rwa [ComplexCohomology.pullback, singularCohomologyRingMap_map, ComplexCohomology.pullback,
    singularCohomologyRingMap_map, ← ContinuousMap.comp_assoc, hk, hs, singularCohomologyRingMap_id,
    map_zero] at h1

end FurtherNotions.ChernClass
