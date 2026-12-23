/-
The maps of unions of cobordisms on the two sides of a plane.
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.Carried
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.OfCobordism
import Canon.Lemmas.Lasagna.GlTwo.Split.Beside
import Canon.Lemmas.Lasagna.GlTwo.Split.Surfaces

/-!
# Maps of unions

In a link homology of space the map of a union depends only on its parts, stacks of parts give
composites, and the two parts can be run one after the other, already up to isotopy.  Products
give isomorphisms that commute with regroupings of unions.

## Main results

* `Lasagna.GlTwo.isotopicB_union_interchange`.
* `Lasagna.GlTwo.SpaceTheory.map_eq_of_isUnionOf`, `.map_union_stack`, `.map_union_interchange`.
* `Lasagna.GlTwo.SpaceTheory.map_eq_of_isProductOver`, `.map_bijective_of_isProductOver`,
  `.map_comp_isProductOver`.
-/

open Set Filter
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna.GlTwo

variable {k : Type} [Field k] {L L' L'' K K' K'' U U' U'' V V' : SpaceLink}

/-- **The two parts can be run one after the other**, in either order, up to isotopy. -/
theorem isotopicB_union_interchange {c : ℝ} {S : Knot.LinkCobordism L.2 L'.2}
    {S' : Knot.LinkCobordism K.2 K'.2} (hS : ∀ p ∈ S.carrier, p.1 0 < c)
    (hS' : ∀ p ∈ S'.carrier, c < p.1 0) {T : Knot.LinkCobordism U.2 U'.2}
    (hT : IsUnionOf T S S') :
    (∀ {h : IsSeparated L' K} {T₁ : Knot.LinkCobordism U.2 (L'.join K h).2}
      {T₂ : Knot.LinkCobordism (L'.join K h).2 U'.2},
      IsUnionOf T₁ (K := K) (K' := K) S (Knot.LinkCobordism.cylinder K.2) →
      IsUnionOf T₂ (L := L') (L' := L') (Knot.LinkCobordism.cylinder L'.2) S' →
        T.IsotopicB (T₁.stack T₂)) ∧
    ∀ {h : IsSeparated L K'} {T₁ : Knot.LinkCobordism U.2 (L.join K' h).2}
      {T₂ : Knot.LinkCobordism (L.join K' h).2 U'.2},
      IsUnionOf T₁ (L := L) (L' := L) (Knot.LinkCobordism.cylinder L.2) S' →
      IsUnionOf T₂ (K := K') (K' := K') S (Knot.LinkCobordism.cylinder K'.2) →
        T.IsotopicB (T₁.stack T₂) := by
  obtain ⟨τ, -, -, -, -, -, -, -, hγ, hP⟩ := LevelFamily.exists_profile S
  obtain ⟨τ', -, -, -, -, -, -, -, hγ', hP'⟩ := LevelFamily.exists_profile S'
  have hb : ∀ {W : LevelFamily ℝ} {γ : ℝ → ℝ} {M N : SpaceLink}
      {P : Knot.LinkCobordism M.2 N.2} (hW : W.IsTransversal γ), W.IsPathCobordism γ P →
      W.IsRegular (γ 0) ∧ W.IsRegular (γ 1) ∧
      W.IsPathCobordism (pathJoin (fun _ => γ 0) γ)
        ((Knot.LinkCobordism.cylinder M.2).stack P) ∧
      W.IsPathCobordism (pathJoin γ fun _ => γ 1)
        (P.stack (Knot.LinkCobordism.cylinder N.2)) := by
    intro W γ M N P hW hP₀
    obtain ⟨ε, hε, hb, ht⟩ := hW.2.1
    have hr0 : W.IsRegular (γ 0) := hW.isRegular (by
      rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds hε) hb), deriv_const])
    have hr1 : W.IsRegular (γ 1) := hW.isRegular (by
      rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem
        (Ioi_mem_nhds (show 1 - ε < 1 by linarith)) ht), deriv_const])
    exact ⟨hr0, hr1,
      (LevelFamily.isPathCobordism_cylinder hr0 (hP₀.isLevelLink_zero hW)).stack hP₀
        hr0.isTransversal_const hW rfl,
      hP₀.stack (LevelFamily.isPathCobordism_cylinder hr1 (hP₀.isLevelLink_one hW)) hW
        hr1.isTransversal_const rfl⟩
  obtain ⟨hr0, hr1, hPl, hPr⟩ := hb hγ hP
  obtain ⟨hr0', hr1', hPl', hPr'⟩ := hb hγ' hP'
  obtain ⟨σl, hl, hld, hlr, hle⟩ := LevelFamily.exists_time_pathJoin_left hγ
  obtain ⟨σr, hr, hrd, hrr, hre⟩ := LevelFamily.exists_time_pathJoin_right hγ
  obtain ⟨σl', hl', hld', hlr', hle'⟩ := LevelFamily.exists_time_pathJoin_left hγ'
  obtain ⟨σr', hr', hrd', hrr', hre'⟩ := LevelFamily.exists_time_pathJoin_right hγ'
  have tl := hle ▸ hr0.isTransversal_const.join hγ rfl
  have tr := hre ▸ hγ.join hr1.isTransversal_const rfl
  have tl' := hle' ▸ hr0'.isTransversal_const.join hγ' rfl
  have tr' := hre' ▸ hγ'.join hr1'.isTransversal_const rfl
  rw [hle] at hPl
  rw [hre] at hPr
  rw [hle'] at hPl'
  rw [hre'] at hPr'
  have hL : (∀ x ∈ L.2.carrier, x 0 < c) ∧ ∀ x ∈ L'.2.carrier, x 0 < c :=
    ends_subset (P := fun x => x 0 < c) hS
  have hK : (∀ x ∈ K.2.carrier, c < x 0) ∧ ∀ x ∈ K'.2.carrier, c < x 0 :=
    ends_subset (P := fun x => c < x 0) hS'
  have h₁ : ∀ p ∈ (LevelFamily.ofCobordism S).carrier, p.2 0 < c := fun p hp => hS _ hp
  have h₂ : ∀ p ∈ (LevelFamily.ofCobordism S').carrier, c < p.2 0 := fun p hp => hS' _ hp
  constructor
  · intro h T₁ T₂ hT₁ hT₂
    exact LevelFamily.isotopicB_union_of_time hγ hγ' hr hl' hrd hld' tr tl' hrr hlr' h₁ h₂ hP hP'
      hT hPr hPl' (hT₁.stack hS (fun p hp => hL.2 _ hp) (fun p hp => hK.1 _ hp) hS' hT₂)
  · intro h T₁ T₂ hT₁ hT₂
    exact LevelFamily.isotopicB_union_of_time hγ hγ' hl hr' hld hrd' tl tr' hlr hrr' h₁ h₂ hP hP'
      hT hPl hPr' (hT₁.stack (fun p hp => hL.1 _ hp) hS hS' (fun p hp => hK.2 _ hp) hT₂)

namespace SpaceTheory

variable (A : SpaceTheory k)

/-- **A union has one map.** -/
theorem map_eq_of_isUnionOf {S : Knot.LinkCobordism L.2 L'.2} {S' : Knot.LinkCobordism K.2 K'.2}
    {T T' : Knot.LinkCobordism U.2 U'.2} (h : IsUnionOf T S S') (h' : IsUnionOf T' S S') :
    A.map T = A.map T' :=
  A.map_isotopic' T T' (isotopicB_of_cover (h.cover h').1 (h.cover h').2)

/-- **A product has one map.** -/
theorem map_eq_of_isProductOver {C C' : Knot.LinkCobordism L.2 L'.2} (h : IsProductOver C)
    (h' : IsProductOver C') : A.map C = A.map C' :=
  A.map_isotopic' C C' (h.isotopicB h')

/-- A product from a link to itself has the identity. -/
theorem map_isProductOver_self {C : Knot.LinkCobordism L.2 L.2} (h : IsProductOver C) (n : ℤ) :
    A.map (L := L) (M := L) C n = LinearMap.id := by
  rw [A.map_eq_of_isProductOver (L := L) (L' := L) h (isProductOver_cylinder L), A.map_cylinder']

/-- The map of a product is an isomorphism. -/
theorem map_bijective_of_isProductOver {C : Knot.LinkCobordism L.2 L'.2} (h : IsProductOver C)
    (n : ℤ) : Function.Bijective (A.map C n) := by
  refine Function.bijective_iff_has_inverse.2 ⟨A.map (L := L') (M := L) C.reverse n,
    fun x => ?_, fun x => ?_⟩
  · exact DFunLike.congr_fun ((A.map_stack' (L := L) (M := L') (N := L) C C.reverse n).symm.trans
      (A.map_isProductOver_self (h.stack h.reverse) n)) x
  · exact DFunLike.congr_fun ((A.map_stack' (L := L') (M := L) (N := L') C.reverse C n).symm.trans
      (A.map_isProductOver_self (h.reverse.stack h) n)) x

/-- **Products commute with two cobordisms of one surface and orientation.** -/
theorem map_comp_isProductOver {T : Knot.LinkCobordism U.2 U'.2}
    {T' : Knot.LinkCobordism V.2 V'.2} (hcar : T.carrier = T'.carrier)
    (hcov : ∀ p ∈ T.carrier, ∃ O ξ, Knot.IsPositiveChart T.carrier T.coframe O ξ ∧
      Knot.IsPositiveChart T'.carrier T'.coframe O ξ ∧ p ∈ ξ '' O)
    {C : Knot.LinkCobordism U.2 V.2} {D : Knot.LinkCobordism U'.2 V'.2} (hC : IsProductOver C)
    (hD : IsProductOver D) (n : ℤ) : A.map T' n ∘ₗ A.map C n = A.map D n ∘ₗ A.map T n := by
  obtain ⟨τ, -, -, -, -, -, -, -, hτ, hT⟩ := LevelFamily.exists_profile T
  have hcov' : ∀ p ∈ T.carrier, ∃ O ξ, Knot.IsPositiveChart T.carrier T'.coframe O ξ ∧
      Knot.IsPositiveChart T.carrier T.coframe O ξ ∧ p ∈ ξ '' O := fun p hp => by
    obtain ⟨O, ξ, h1, h2, h3⟩ := hcov p hp
    exact ⟨O, ξ, by rwa [← hcar] at h2, h1, h3⟩
  have hT' : (LevelFamily.ofCobordism T).IsPathCobordism τ T' :=
    ⟨hcar ▸ hT.1, fun O ξ hξ => hT.2 O ξ (isPositiveChart_of_cover hcov' (hcar ▸ hξ))⟩
  have hU := hT.isLevelLink_zero hτ
  have hU' := hT.isLevelLink_one hτ
  have hV := hT'.isLevelLink_zero hτ
  have hV' := hT'.isLevelLink_one hτ
  obtain ⟨ε, hε, hb, ht⟩ := hτ.2.1
  have hr0 : (LevelFamily.ofCobordism T).IsRegular (τ 0) := hτ.isRegular (by
    rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds hε) hb), deriv_const])
  have hr1 : (LevelFamily.ofCobordism T).IsRegular (τ 1) := hτ.isRegular (by
    rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem
      (Ioi_mem_nhds (show 1 - ε < 1 by linarith)) ht), deriv_const])
  have hrel : ∀ {q : ℝ} (hq : (LevelFamily.ofCobordism T).IsRegular q) {M N : SpaceLink}
      (hM : (LevelFamily.ofCobordism T).IsLevelLink q M)
      (hN : (LevelFamily.ofCobordism T).IsLevelLink q N) {E : Knot.LinkCobordism M.2 N.2},
      IsProductOver E → A.map E n = A.relabel hq hM hN n := by
    intro q hq M N hM hN E hE
    obtain ⟨E₀, hE₀⟩ := LevelFamily.exists_pathCobordism hq.isTransversal_const hM hN
    rw [relabel, A.pathMap_eq _ _ _ hE₀,
      A.map_eq_of_isProductOver hE (C' := E₀) fun t x => by rw [hE₀.1, hM.1]; rfl]
  rw [hrel hr0 hU hV hC, hrel hr1 hU' hV' hD, ← A.pathMap_eq hτ hV hV' hT',
    ← A.pathMap_eq hτ hU hU' hT, A.pathMap_comp_relabel, A.relabel_comp_pathMap]

/-- **Stacks of the parts give the composite.** -/
theorem map_union_stack {c : ℝ} {S : Knot.LinkCobordism L.2 L'.2}
    {S₂ : Knot.LinkCobordism L'.2 L''.2} {S' : Knot.LinkCobordism K.2 K'.2}
    {S₂' : Knot.LinkCobordism K'.2 K''.2} {h : IsSeparated L' K'}
    {T : Knot.LinkCobordism U.2 U''.2} {T₁ : Knot.LinkCobordism U.2 (L'.join K' h).2}
    {T₂ : Knot.LinkCobordism (L'.join K' h).2 U''.2}
    (hS : ∀ p ∈ S.carrier, p.1 0 < c) (hS₂ : ∀ p ∈ S₂.carrier, p.1 0 < c)
    (hS' : ∀ p ∈ S'.carrier, c < p.1 0) (hS₂' : ∀ p ∈ S₂'.carrier, c < p.1 0)
    (hT : IsUnionOf T (S.stack S₂) (S'.stack S₂')) (hT₁ : IsUnionOf T₁ S S')
    (hT₂ : IsUnionOf T₂ S₂ S₂') (n : ℤ) : A.map T n = A.map T₂ n ∘ₗ A.map T₁ n := by
  rw [← A.map_stack',
    A.map_eq_of_isUnionOf hT (hT₁.stack hS hS₂ hS' hS₂' hT₂)]

/-- A union of products is the identity. -/
theorem map_union_cylinder {h : IsSeparated L K}
    {T : Knot.LinkCobordism (L.join K h).2 (L.join K h).2}
    (hT : IsUnionOf (L := L) (L' := L) (K := K) (K' := K) (U := L.join K h) (U' := L.join K h) T
      (Knot.LinkCobordism.cylinder L.2) (Knot.LinkCobordism.cylinder K.2)) (n : ℤ) :
    A.map (L := L.join K h) (M := L.join K h) T n = LinearMap.id := by
  rw [A.map_eq_of_isUnionOf hT (isUnionOf_cylinder h.disjoint)]
  exact A.map_cylinder' (L.join K h) n

/-- **The two parts can be run one after the other**, in either order. -/
theorem map_union_interchange {c : ℝ} {S : Knot.LinkCobordism L.2 L'.2}
    {S' : Knot.LinkCobordism K.2 K'.2} (hS : ∀ p ∈ S.carrier, p.1 0 < c)
    (hS' : ∀ p ∈ S'.carrier, c < p.1 0) {T : Knot.LinkCobordism U.2 U'.2} (hT : IsUnionOf T S S')
    (n : ℤ) :
    (∀ {h : IsSeparated L' K} {T₁ : Knot.LinkCobordism U.2 (L'.join K h).2}
      {T₂ : Knot.LinkCobordism (L'.join K h).2 U'.2},
      IsUnionOf T₁ (K := K) (K' := K) S (Knot.LinkCobordism.cylinder K.2) →
      IsUnionOf T₂ (L := L') (L' := L') (Knot.LinkCobordism.cylinder L'.2) S' →
        A.map T n = A.map T₂ n ∘ₗ A.map T₁ n) ∧
    ∀ {h : IsSeparated L K'} {T₁ : Knot.LinkCobordism U.2 (L.join K' h).2}
      {T₂ : Knot.LinkCobordism (L.join K' h).2 U'.2},
      IsUnionOf T₁ (L := L) (L' := L) (Knot.LinkCobordism.cylinder L.2) S' →
      IsUnionOf T₂ (K := K') (K' := K') S (Knot.LinkCobordism.cylinder K'.2) →
        A.map T n = A.map T₂ n ∘ₗ A.map T₁ n := by
  refine ⟨fun hT₁ hT₂ => ?_, fun hT₁ hT₂ => ?_⟩
  · rw [← A.map_stack']
    exact congrFun (A.map_isotopic' T _ ((isotopicB_union_interchange hS hS' hT).1 hT₁ hT₂)) n
  · rw [← A.map_stack']
    exact congrFun (A.map_isotopic' T _ ((isotopicB_union_interchange hS hS' hT).2 hT₁ hT₂)) n

end SpaceTheory

end Lasagna.GlTwo

end
