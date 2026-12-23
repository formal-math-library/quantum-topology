/-
The degree of a map from a nodal curve to the projective line.
-/
import Canon.Lemmas.FurtherTheory.ProjectiveLine.RiemannSphere
import Canon.Lemmas.GromovWitten.PointSurface.OpenSets
import Canon.Lemmas.FurtherNotions.StableMap.Criterion
import Canon.Lemmas.RingTheory.ReducedFibrePoints

/-!
# The degree of a map to the projective line

A morphism from a nodal curve to the projective line has degree `d` if and only if almost all fibres
of the map of complex points have `d` points.

## Main results

* `GromovWitten.IsPointSurface.finrank_eq_iff`: the degree, for the surface of the complex points.
-/

open CategoryTheory AlgebraicGeometry Function Set StableMappingClass.Moduli FurtherNotions.StableMap
open StatementNotions (lineSphere)
open StatementNotions.SchemePoints

noncomputable section

namespace StatementNotions.SchemePoints

variable {K : Type*} [Field K] [TopologicalSpace K] {X Y : Over (Spec (CommRingCat.of K))}
  {φ : X ⟶ Y} {p : analyticPoints X} {r : analyticPoints Y}

/-- The image of a point lies in an open set if the point lies in the preimage. -/
theorem mem_pointsIn_preimage_iff (h : toHom r = toHom p ≫ φ.left) {V : Y.left.Opens} :
    p ∈ pointsIn (φ.left ⁻¹ᵁ V) ↔ r ∈ pointsIn V := by
  rw [mem_pointsIn_iff, mem_pointsIn_iff, basePoint, basePoint, h]
  rfl

/-- The values of functions at the image of a point. -/
theorem evalHom_comp_app (h : toHom r = toHom p ≫ φ.left) {V : Y.left.Opens}
    (hp : p ∈ pointsIn (φ.left ⁻¹ᵁ V)) (hr : r ∈ pointsIn V) :
    (evalHom p hp).comp (φ.left.app V).hom = evalHom r hr := by
  have key (m : Spec (CommRingCat.of K) ⟶ Y.left) (hm : ⊤ ≤ m ⁻¹ᵁ V) (e : m = toHom p ≫ φ.left) :
      φ.left.app V ≫ (toHom p).appLE (φ.left ⁻¹ᵁ V) ⊤ (le_preimage hp) = m.appLE V ⊤ hm := by
    subst e
    exact (Scheme.Hom.comp_appLE _ _ _ _ _).symm
  exact congrArg (fun m => (m ≫ (Scheme.ΓSpecIso (.of K)).hom).hom)
    (key (toHom r) (le_preimage hr) h)

/-- The image of a point. -/
theorem exists_toHom_eq (φ : X ⟶ Y) (p : analyticPoints X) :
    ∃ r : analyticPoints Y, toHom r = toHom p ≫ φ.left :=
  ⟨⟨toHom p ≫ φ.left, by
    have h := toHom_comp p
    rw [← Over.w φ] at h
    simpa using h⟩, rfl⟩

/-- A point of an affine open set is the image of the points at which functions have its values. -/
theorem toHom_eq_of_evalHom_comp_app {V : Y.left.Opens} (hV : IsAffineOpen V)
    (hp : p ∈ pointsIn (φ.left ⁻¹ᵁ V)) (hr : r ∈ pointsIn V)
    (h : (evalHom p hp).comp (φ.left.app V).hom = evalHom r hr) : toHom r = toHom p ≫ φ.left := by
  obtain ⟨r', hr'⟩ := exists_toHom_eq φ p
  have h' := (mem_pointsIn_preimage_iff hr').1 hp
  rw [← hr', ← eq_specMap_evalHom hV r hr, ← eq_specMap_evalHom hV r' h', ← h,
    evalHom_comp_app hr' hp h']

omit [TopologicalSpace K] in
/-- The constants of a target are the constants. -/
theorem app_comp_constHom (φ : X ⟶ Y) (V : Y.left.Opens) :
    (φ.left.app V).hom.comp (constHom V) = constHom (φ.left ⁻¹ᵁ V) := by
  have key (m : X.left ⟶ Spec (CommRingCat.of K)) (hm : φ.left ⁻¹ᵁ V ≤ m ⁻¹ᵁ ⊤)
      (e : φ.left ≫ Y.hom = m) :
      Y.hom.appLE ⊤ V (le_preimage_top V) ≫ φ.left.app V = m.appLE ⊤ (φ.left ⁻¹ᵁ V) hm := by
    subst e
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun m => ((Scheme.ΓSpecIso (.of K)).inv ≫ m).hom)
    (key X.hom (le_preimage_top _) (Over.w φ))

end StatementNotions.SchemePoints

namespace GromovWitten.IsPointSurface

variable {n : ℕ} {N : NodalCurve n} {X : Over (Spec (CommRingCat.of ℂ))}
  {q : N.carrier → analyticPoints X}

/-- **The number of points of almost all fibres.** -/
theorem finite_setOf_ncard_ne_finrank [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x)
    (h : IsPointSurface N q) {φ : X ⟶ projectiveLine ℂ} {f : N.carrier → OnePoint ℂ}
    (hf : ∀ x, toHom (lineSphere (f x)) = toHom (q x) ≫ φ.left) {η : (projectiveLine ℂ).left}
    (hη : IsGenericPoint η univ) : {z | (f ⁻¹' {z}).ncard ≠ φ.left.finrank η}.Finite := by
  have hφ : φ.left ≫ (projectiveLine ℂ).hom = X.hom := Over.w φ
  have : IsReduced X.left := isReduced_of_hasAxesChart hX
  have : IsProper (φ.left ≫ (projectiveLine ℂ).hom) := hφ ▸ inferInstance
  have : IsProper φ.left := .of_comp φ.left (projectiveLine ℂ).hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  have := isIntegral_projectiveLine ℂ hη
  obtain ⟨a, -, hηV, haff, ⟨hfree, hfin⟩, hrank⟩ :=
    exists_free_chart φ.left (topologicalKrullDim_le_of_hasAxesChart hX) hη
  set V := (projectiveLine ℂ).left.basicOpen a
  have hV : IsAffineOpen V := (isAffineOpen_standardChart ℂ 0).basicOpen a
  have : Nonempty V := ⟨⟨η, hηV⟩⟩
  let := (φ.left.app V).hom.toAlgebra
  have : CharZero Γ((projectiveLine ℂ).left, V) :=
    charZero_of_injective_ringHom (constHom (X := projectiveLine ℂ) V).injective
  obtain ⟨g, hg, hcard⟩ := Algebra.exists_card_ringHom_eq_finrank (Ω := ℂ)
    (A := Γ((projectiveLine ℂ).left, V)) (B := Γ(X.left, φ.left ⁻¹ᵁ V))
  have hfin' : {z | lineSphere z ∉ pointsIn (X := projectiveLine ℂ)
      ((projectiveLine ℂ).left.basicOpen g)}.Finite := by
    have := projectiveLine.isSmoothProjectiveCurve_hom ℂ
    have := LocallyOfFiniteType.isLocallyNoetherian (projectiveLine ℂ).hom
    have : CompactSpace (projectiveLine ℂ).left :=
      QuasiCompact.compactSpace_of_compactSpace (projectiveLine ℂ).hom
    have : IsNoetherian (projectiveLine ℂ).left := {}
    refine ((StatementNotions.GromovWitten.finite_of_isClosed
      (topologicalKrullDim_le_of_hasAxesChart (hasAxesChart_of_smooth (projectiveLine ℂ).hom))
      ((projectiveLine ℂ).left.basicOpen g).isOpen.isClosed_compl fun h => hg ?_).preimage
        (injective_basePoint.comp lineSphere.injective).injOn).subset fun z hz =>
          fun h => hz (mem_pointsIn_iff.2 h)
    exact (basicOpen_eq_bot_iff g).1 (TopologicalSpace.Opens.ext (compl_univ_iff.1 h))
  refine (hfin'.union ((finite_range N.branch).image f)).subset fun z hz => ?_
  by_contra hz'
  rw [mem_union, not_or, mem_ofPred_eq, not_not] at hz'
  refine hz (Eq.trans ?_ hrank)
  have hzV := pointsIn_mono ((projectiveLine ℂ).left.basicOpen_le g) hz'.1
  refine Eq.trans ?_ (hcard (evalHom (lineSphere z) hzV)
    ((mem_pointsIn_basicOpen hV g _ hzV).1 hz'.1))
  have hq (x : f ⁻¹' {z}) : toHom (lineSphere z) = toHom (q x) ≫ φ.left :=
    (congrArg (fun w => toHom (lineSphere w)) (show f x = z from x.2)).symm.trans (hf x)
  refine (Nat.card_coe_set_eq _).symm.trans (Nat.card_eq_of_bijective
    (fun x => ⟨evalHom (q x) ((mem_pointsIn_preimage_iff (hq x)).2 hzV),
      evalHom_comp_app (hq x) _ hzV⟩) ⟨fun x y hxy => ?_, fun ⟨β, hβ⟩ => ?_⟩)
  · have hxy' : q x = q y := toHom_injective <| by
      rw [← eq_specMap_evalHom haff (q x) ((mem_pointsIn_preimage_iff (hq x)).2 hzV),
        ← eq_specMap_evalHom haff (q y) ((mem_pointsIn_preimage_iff (hq y)).2 hzV)]
      exact congr(Spec.map (CommRingCat.ofHom $(congrArg Subtype.val hxy)) ≫ _)
    refine Subtype.ext ((h.apply_eq_iff.1 hxy').resolve_right fun ⟨k, hk⟩ => hz'.2 ⟨x, ?_, x.2⟩)
    rcases Sym2.mem_iff.1 (hk ▸ Sym2.mem_mk_left x.1 y.1) with h | h
    exacts [⟨(k, false), h.symm⟩, ⟨(k, true), h.symm⟩]
  · have hβ' : β.comp (constHom (φ.left ⁻¹ᵁ V)) = RingHom.id ℂ := by
      rw [← app_comp_constHom, ← RingHom.comp_assoc]
      exact (congrArg (RingHom.comp · _) hβ).trans (evalHom_comp_constHom _ _)
    obtain ⟨x, hx⟩ := h.surjective (pointOfHom haff β hβ')
    have hp := pointOfHom_mem haff β hβ'
    have he := evalHom_pointOfHom haff β hβ' hp
    have hx' := toHom_eq_of_evalHom_comp_app hV hp hzV
      ((congrArg (RingHom.comp · _) he).trans hβ)
    refine ⟨⟨x, lineSphere.injective (toHom_injective ?_)⟩, Subtype.ext ?_⟩
    · rw [hf, hx, hx']
    · exact (congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono haff.fromSpec).1
        ((eq_specMap_evalHom haff (q x) (hx ▸ hp)).trans (congrArg toHom hx)))) :)

/-- **The degree.**  A morphism to the projective line has degree `d` if and only if almost all
fibres of the map of complex points have `d` points. -/
theorem finrank_eq_iff [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x) (h : IsPointSurface N q)
    {φ : X ⟶ projectiveLine ℂ} {f : N.carrier → OnePoint ℂ}
    (hf : ∀ x, toHom (lineSphere (f x)) = toHom (q x) ≫ φ.left) {d : ℕ} :
    {z | (f ⁻¹' {z}).ncard ≠ d}.Finite ↔
      ∀ η : (projectiveLine ℂ).left, IsGenericPoint η univ → φ.left.finrank η = d := by
  refine ⟨fun hd η hη => ?_, fun hd => ?_⟩
  · have : Infinite (OnePoint ℂ) := Infinite.of_injective _ OnePoint.coe_injective
    obtain ⟨z, hz⟩ := (hd.union (h.finite_setOf_ncard_ne_finrank hX hf hη)).infinite_compl.nonempty
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_not] at hz
    exact hz.2.symm.trans hz.1
  · obtain ⟨η, hη⟩ := StatementNotions.GromovWitten.exists_isGenericPoint_projectiveLine
    exact hd η hη ▸ h.finite_setOf_ncard_ne_finrank hX hf hη

end GromovWitten.IsPointSurface

end
