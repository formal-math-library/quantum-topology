import Canon.Bridge.Proofs.WRT.OhtsukiSeries.RationalHomologySphere
import Canon.Lemmas.FloerTheory.SlopeFillings.Order
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.FloerInputs
import Canon.Lemmas.FloerAnalysis.LSP.Proofs.HatRank
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.HatBridge
import Canon.Lemmas.Links2.ExactTriangle
import Canon.Lemmas.Manifold3.DehnSurgeryManifold
import Canon.Published2.HatFloer
import Canon.Surgery.UnknotCharacterisation.Proofs.LensLSpace

/-!
# Hat ranks and hat triangles

The proofs about surgeries use the dimension of the hat homology for all admissible Heegaard
diagrams of an oriented manifold and generic paths of almost complex structures.  The official rank
uses the combinatorial homology of one nice diagram.  On closed connected manifolds the two ranks
agree.

The proofs also say of three manifolds that their hat homologies form an exact triangle with some
maps, so that each dimension is at most the sum of the other two.  The official surgery triangle
consists of the surgeries on one framed knot and of definite maps.  It gives a triangle of the
proofs, which says less: three real projective spaces have one, but they are the surgeries of no
framed knot.

## Main results

* `Published2.Links.HatFloer.isHatRank_iff`: the two notions of rank agree.
* `Published2.Links.HatFloer.hasHatTriangle_iff`: what a triangle of the proofs is.
* `Published2.Links.HatFloer.hasHatTriangle_of_hasExactTriangle`: surgery triangles have one.
* `Published2.Links.HatFloer.exists_equiv_of_hasExactTriangle`: the surgery triangle is unique.
* `Published2.Links.HatFloer.hasHatTriangle_projectiveSpace`,
  `Published2.Links.HatFloer.not_hasExactTriangle_projectiveSpace`: a triangle of the proofs that
  is no surgery triangle.
-/

open FloerAnalysis FloerAnalysis.Surgery Function HeegaardFloer Manifold3 Module Set
open scoped ContDiff Manifold

namespace Published2.Links.HatFloer

section Rank

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The dimension of a combinatorial hat homology of a closed connected oriented manifold is its hat
rank. -/
theorem isHatRank_finrank (o : Manifold.Orientation (𝓡 3) M) {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (hV : IsHatHomology M V) : IsHatRank o (finrank (ZMod 2) V) :=
  isHatRank_of_isHatHomology BDC.moveInputs (moves_connect_pointed_diagrams_proved o).2.2
    BDC.countsPolygons_of_nice (fun _ => CodeCells.indexOneDomainsArePolygons) hV

/-- **Hat ranks**: on closed connected oriented manifolds the rank of the proofs is the official
rank. -/
theorem isHatRank_iff (o : Manifold.Orientation (𝓡 3) M) {r : ℕ} :
    IsHatRank o r ↔ HatFloer.HasRank M r := by
  constructor
  · intro h
    obtain ⟨V, _, _, hV⟩ := exists_isHatHomology_of_smooth o
    exact ⟨V, _, _, hV, (isHatRank_finrank o hV).unique h⟩
  · rintro ⟨V, _, _, hV, rfl⟩
    exact isHatRank_finrank o hV

end Rank

/-- A combinatorial hat homology has finite dimension. -/
theorem finite_of_isHatHomology {Y V : Type*} [TopologicalSpace Y] [T2Space Y] [AddCommGroup V]
    [Module (ZMod 2) V] (h : IsHatHomology Y V) : Module.Finite (ZMod 2) V := by
  obtain ⟨_, _, _, _, _, _, _, edge, circ, P, -, -, -, -, ⟨e⟩⟩ := h
  have : Module.Finite (ZMod 2) (hatHomology edge circ P) := by
    unfold hatHomology
    infer_instance
  exact .equiv e.symm

/-- Exact triangles can be carried over to other vector spaces of the same finite dimensions. -/
theorem exists_exact_of_finrank_eq {K V₁ V₂ V₃ W₁ W₂ W₃ : Type*} [Field K] [AddCommGroup V₁]
    [AddCommGroup V₂] [AddCommGroup V₃] [AddCommGroup W₁] [AddCommGroup W₂] [AddCommGroup W₃]
    [Module K V₁] [Module K V₂] [Module K V₃] [Module K W₁] [Module K W₂] [Module K W₃]
    [FiniteDimensional K V₁] [FiniteDimensional K V₂] [FiniteDimensional K V₃]
    [FiniteDimensional K W₁] [FiniteDimensional K W₂] [FiniteDimensional K W₃]
    (h₁ : finrank K V₁ = finrank K W₁) (h₂ : finrank K V₂ = finrank K W₂)
    (h₃ : finrank K V₃ = finrank K W₃) {f : V₁ →ₗ[K] V₂} {g : V₂ →ₗ[K] V₃} {k : V₃ →ₗ[K] V₁}
    (hfg : Exact f g) (hgk : Exact g k) (hkf : Exact k f) :
    ∃ (f' : W₁ →ₗ[K] W₂) (g' : W₂ →ₗ[K] W₃) (k' : W₃ →ₗ[K] W₁),
      Exact f' g' ∧ Exact g' k' ∧ Exact k' f' := by
  let e₁ := LinearEquiv.ofFinrankEq V₁ W₁ h₁
  let e₂ := LinearEquiv.ofFinrankEq V₂ W₂ h₂
  let e₃ := LinearEquiv.ofFinrankEq V₃ W₃ h₃
  refine ⟨e₂ ∘ₗ f ∘ₗ e₁.symm, e₃ ∘ₗ g ∘ₗ e₂.symm, e₁ ∘ₗ k ∘ₗ e₃.symm,
    .of_ladder_linearEquiv_of_exact (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) ?_ ?_ hfg,
    .of_ladder_linearEquiv_of_exact (e₁ := e₂) (e₂ := e₃) (e₃ := e₁) ?_ ?_ hgk,
    .of_ladder_linearEquiv_of_exact (e₁ := e₃) (e₂ := e₁) (e₃ := e₂) ?_ ?_ hkf⟩ <;>
    ext <;> simp

section Triangle

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P] [ConnectedSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]

/-- **Hat triangles**: closed connected oriented manifolds have an exact triangle in the sense of
the proofs exactly when combinatorial hat homologies of them form one, with any maps. -/
theorem hasHatTriangle_iff (o : Manifold.Orientation (𝓡 3) M) (o₀ : Manifold.Orientation (𝓡 3) N)
    (o₁ : Manifold.Orientation (𝓡 3) P) :
    HasHatTriangle o o₀ o₁ ↔ ∃ (V V₀ V₁ : Type) (_ : AddCommGroup V) (_ : AddCommGroup V₀)
      (_ : AddCommGroup V₁) (_ : Module (ZMod 2) V) (_ : Module (ZMod 2) V₀)
      (_ : Module (ZMod 2) V₁), IsHatHomology M V ∧ IsHatHomology N V₀ ∧ IsHatHomology P V₁ ∧
        ∃ (f : V →ₗ[ZMod 2] V₀) (g : V₀ →ₗ[ZMod 2] V₁) (k : V₁ →ₗ[ZMod 2] V),
          IsExactTriangle f g k := by
  constructor
  · intro ht
    obtain ⟨V, _, _, hV⟩ := exists_isHatHomology_of_smooth o
    obtain ⟨V₀, _, _, hV₀⟩ := exists_isHatHomology_of_smooth o₀
    obtain ⟨V₁, _, _, hV₁⟩ := exists_isHatHomology_of_smooth o₁
    obtain ⟨D, hk, hA, hD, ⟨A⟩⟩ := Diag.exists_isDiagramOf_isAdmissible o
    obtain ⟨D₀, hk₀, hA₀, hD₀, ⟨A₀⟩⟩ := Diag.exists_isDiagramOf_isAdmissible o₀
    obtain ⟨D₁, hk₁, hA₁, hD₁, ⟨A₁⟩⟩ := Diag.exists_isDiagramOf_isAdmissible o₁
    obtain ⟨J, hJ, hr⟩ := INV.exists_and A.toNearlySymmetricData
      (ht D D₀ D₁ hk hk₀ hk₁ hA hA₀ hA₁ hD hD₀ hD₁ A A₀ A₁) (isHatRank_finrank o hV D hk hD hA A)
    obtain ⟨J₀, hJ₀, hr₀⟩ := INV.exists_and A₀.toNearlySymmetricData hJ
      (isHatRank_finrank o₀ hV₀ D₀ hk₀ hD₀ hA₀ A₀)
    obtain ⟨J₁, ⟨f, g, k, hfg, hgk, hkf⟩, hr₁⟩ := INV.exists_and A₁.toNearlySymmetricData hJ₀
      (isHatRank_finrank o₁ hV₁ D₁ hk₁ hD₁ hA₁ A₁)
    have := finite_hatFloerHomology_diagram D J
    have := finite_hatFloerHomology_diagram D₀ J₀
    have := finite_hatFloerHomology_diagram D₁ J₁
    have := finite_of_isHatHomology hV
    have := finite_of_isHatHomology hV₀
    have := finite_of_isHatHomology hV₁
    obtain ⟨f', g', k', h⟩ := exists_exact_of_finrank_eq hr hr₀ hr₁ hfg hgk hkf
    exact ⟨V, V₀, V₁, _, _, _, _, _, _, hV, hV₀, hV₁, f', g', k', ⟨h.1, h.2.1, h.2.2⟩⟩
  · rintro ⟨V, V₀, V₁, _, _, _, _, _, _, hV, hV₀, hV₁, f, g, k, h⟩
    have := finite_of_isHatHomology hV
    have := finite_of_isHatHomology hV₀
    have := finite_of_isHatHomology hV₁
    intro D D₀ D₁ hk hk₀ hk₁ hA hA₀ hA₁ hD hD₀ hD₁ A A₀ A₁
    obtain ⟨G, hG, hd, hr⟩ := isHatRank_finrank o hV D hk hD hA A
    refine ⟨G, hG, hd, fun J hJ => ?_⟩
    obtain ⟨G₀, hG₀, hd₀, hr₀⟩ := isHatRank_finrank o₀ hV₀ D₀ hk₀ hD₀ hA₀ A₀
    refine ⟨G₀, hG₀, hd₀, fun J₀ hJ₀ => ?_⟩
    obtain ⟨G₁, hG₁, hd₁, hr₁⟩ := isHatRank_finrank o₁ hV₁ D₁ hk₁ hD₁ hA₁ A₁
    refine ⟨G₁, hG₁, hd₁, fun J₁ hJ₁ => ?_⟩
    have := finite_hatFloerHomology_diagram D J.1
    have := finite_hatFloerHomology_diagram D₀ J₀.1
    have := finite_hatFloerHomology_diagram D₁ J₁.1
    exact exists_exact_of_finrank_eq (hr J hJ).symm (hr₀ J₀ hJ₀).symm (hr₁ J₁ hJ₁).symm
      h.exact_left h.exact_middle h.exact_right

/-- **Surgery triangles**: the surgeries on a framed knot have an exact triangle in the sense of the
proofs. -/
theorem hasHatTriangle_of_hasExactTriangle (o : Manifold.Orientation (𝓡 3) M)
    (o₀ : Manifold.Orientation (𝓡 3) N) (o₁ : Manifold.Orientation (𝓡 3) P)
    {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K} {V₁ V₀ V : Type} [AddCommGroup V₁]
    [AddCommGroup V₀] [AddCommGroup V] [Module (ZMod 2) V₁] [Module (ZMod 2) V₀] [Module (ZMod 2) V]
    {f : V₁ →ₗ[ZMod 2] V₀} {g : V₀ →ₗ[ZMod 2] V} {k : V →ₗ[ZMod 2] V₁}
    (h : HatFloer.HasExactTriangle T P N f g k) : HasHatTriangle o₁ o₀ o :=
  (hasHatTriangle_iff o₁ o₀ o).2 ⟨_, _, _, _, _, _, _, _, _, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, _, _, _, h.2.2.2.2.2.1⟩

/-- **The surgery triangle is unique**: two surgery exact triangles with the same surgeries are
isomorphic, so that the type D structure of the exterior does not matter. -/
theorem exists_equiv_of_hasExactTriangle (o : Manifold.Orientation (𝓡 3) M)
    (o₀ : Manifold.Orientation (𝓡 3) N) (o₁ : Manifold.Orientation (𝓡 3) P)
    {K K' : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K} {T' : Knot.Tube K'} {V₁ V₀ V W₁ W₀ W : Type*}
    [AddCommGroup V₁] [AddCommGroup V₀] [AddCommGroup V] [AddCommGroup W₁] [AddCommGroup W₀]
    [AddCommGroup W] [Module (ZMod 2) V₁] [Module (ZMod 2) V₀] [Module (ZMod 2) V]
    [Module (ZMod 2) W₁] [Module (ZMod 2) W₀] [Module (ZMod 2) W] {f : V₁ →ₗ[ZMod 2] V₀}
    {g : V₀ →ₗ[ZMod 2] V} {k : V →ₗ[ZMod 2] V₁} {f' : W₁ →ₗ[ZMod 2] W₀} {g' : W₀ →ₗ[ZMod 2] W}
    {k' : W →ₗ[ZMod 2] W₁} (h : HatFloer.HasExactTriangle T P N f g k)
    (h' : HatFloer.HasExactTriangle T' P N f' g' k') :
    ∃ (e₁ : V₁ ≃ₗ[ZMod 2] W₁) (e₀ : V₀ ≃ₗ[ZMod 2] W₀) (e : V ≃ₗ[ZMod 2] W),
      (∀ v, e₀ (f v) = f' (e₁ v)) ∧ (∀ v, e (g v) = g' (e₀ v)) ∧ ∀ v, e₁ (k v) = k' (e v) := by
  obtain ⟨-, -, h₁, h₀, h, he, -⟩ := h
  obtain ⟨-, -, h₁', h₀', h', he', -⟩ := h'
  have := finite_of_isHatHomology h₁
  have := finite_of_isHatHomology h₀
  have := finite_of_isHatHomology h
  have := finite_of_isHatHomology h₁'
  have := finite_of_isHatHomology h₀'
  have := finite_of_isHatHomology h'
  exact he.exists_equiv he' ((isHatRank_finrank o₁ h₁).unique (isHatRank_finrank o₁ h₁'))
    ((isHatRank_finrank o₀ h₀).unique (isHatRank_finrank o₀ h₀'))
    ((isHatRank_finrank o h).unique (isHatRank_finrank o h'))

end Triangle

/-- **Orders in a surgery triangle**: for a framed knot in a rational homology sphere one of the
orders of the first homology groups of the three manifolds is the sum of the other two. -/
theorem exists_firstHomologyOrder_eq_natAbs {M M₀ M₁ : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M₀]
    [TopologicalSpace M₁] (o : Manifold.Orientation (𝓡 3) M) (hM : IsRationalHomologySphere (𝓡 3) M)
    {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}
    (h₁ : IsDehnSurgery T (fun _ => -1) (fun _ => 1) M₁)
    (h₀ : IsDehnSurgery T (fun _ => 0) (fun _ => 1) M₀) :
    ∃ a b : ℤ, firstHomologyOrder M = a.natAbs ∧ firstHomologyOrder M₀ = b.natAbs ∧
      firstHomologyOrder M₁ = (b - a).natAbs := by
  have := hM.2.2.1
  obtain ⟨o', hT⟩ : ∃ o' : Manifold.Orientation (𝓡 3) M, T.PreservesOrientation o' := by
    rcases T.preserves_or_preserves_neg 0 o stdOrientationRealComplex with h | h
    · exact ⟨o, fun i => by rwa [Subsingleton.elim i 0]⟩
    · exact ⟨-o, fun i => by rwa [Subsingleton.elim i 0]⟩
  obtain ⟨d, hd, hfill⟩ := FloerTheory.SlopeFillings.exists_slopeOrder
    (Y := { carrier := M, orientation := o' }) hM hT
  have key (p : ℤ) (W : Type) [TopologicalSpace W]
      (hW : IsDehnSurgery T (fun _ => p) (fun _ => 1) W) :
      firstHomologyOrder W = (d (p, 1)).natAbs := by
    obtain ⟨_, _⟩ := hW.compactSpace_and_t2Space
    obtain ⟨N, _, _, _, oN, hN, ⟨e⟩⟩ := hW.exists_isOrientedDehnSurgery o' hT
    have := e.t2Space
    have := e.compactSpace
    exact (firstHomologyOrder_congr e).trans (hfill p 1 { carrier := N, orientation := oN } hN).1
  refine ⟨d (1, 0), d (0, 1), hd.symm, key 0 M₀ h₀, ?_⟩
  rw [key (-1) M₁ h₁, ← map_sub]
  norm_num

section Projective

variable {M : Type} [TopologicalSpace M] [T2Space M]

/-- The hat homology and the first homology of real projective three-space, the lens space
`L(2, 1)`. -/
theorem isHatHomology_projectiveSpace (e : LensSpace 2 1 ≃ₜ M) :
    IsHatHomology M (Fin 2 → ZMod 2) ∧ firstHomologyOrder M = 2 := by
  have := LensTorus.t2Space_lensSpace (p := 2) (q := 1)
  constructor
  · obtain ⟨V, _, _, hV, hV2⟩ := exists_isHatHomology_lensSpace 2 1 isCoprime_one_right
    obtain ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, h1, h2, h3, h4, ⟨f⟩⟩ :=
      Knot.isHatHomology_of_homeomorph hV e
    have : FiniteDimensional (ZMod 2) V := .of_finrank_pos (by omega)
    exact ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, h1, h2, h3, h4,
      ⟨(LinearEquiv.ofFinrankEq _ _ (by rw [hV2, finrank_fin_fun])).trans f⟩⟩
  · obtain ⟨f⟩ := Surgery.Unknot.nonempty_homologyOne_linearEquiv_of_isDehnSurgery
      ((Surgery.Unknot.isDehnSurgery_tube_zero_lensSpace_iff 2 two_pos 1 isCoprime_one_right).2 ⟨e⟩)
      (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
    rw [firstHomologyOrder, Nat.card_congr f.toEquiv, Nat.card_zmod]
    rfl

variable [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Three copies of real projective three-space have an exact triangle in the sense of the
proofs. -/
theorem hasHatTriangle_projectiveSpace [CompactSpace M] (e : LensSpace 2 1 ≃ₜ M)
    (o : Manifold.Orientation (𝓡 3) M) : HasHatTriangle o o o := by
  have h := (isHatHomology_projectiveSpace e).1
  let f : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) := LinearMap.pi ![0, LinearMap.proj 0]
  have hf : Exact f f := fun v => by
    constructor
    · intro h
      refine ⟨fun _ => v 1, funext fun i => ?_⟩
      fin_cases i
      · exact (congrFun h 1).symm
      · rfl
    · rintro ⟨w, rfl⟩
      exact funext fun i => by fin_cases i <;> rfl
  exact (hasHatTriangle_iff o o o).2 ⟨_, _, _, _, _, _, _, _, _, h, h, h, f, f, f, hf, hf, hf⟩

/-- Three copies of real projective three-space are the surgeries `-1`, `0` and `∞` of no framed
knot. -/
theorem not_hasExactTriangle_projectiveSpace [CompactSpace M] (e : LensSpace 2 1 ≃ₜ M)
    (o : Manifold.Orientation (𝓡 3) M) {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)
    {V₁ V₀ V : Type*} [AddCommGroup V₁] [AddCommGroup V₀] [AddCommGroup V] [Module (ZMod 2) V₁]
    [Module (ZMod 2) V₀] [Module (ZMod 2) V] (f : V₁ →ₗ[ZMod 2] V₀) (g : V₀ →ₗ[ZMod 2] V)
    (k : V →ₗ[ZMod 2] V₁) : ¬ HatFloer.HasExactTriangle T M M f g k := by
  intro h
  have h2 := (isHatHomology_projectiveSpace e).2
  obtain ⟨a, b, ha, hb, hab⟩ := exists_firstHomologyOrder_eq_natAbs o
    ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
      Nat.finite_of_card_ne_zero (by rw [← firstHomologyOrder, h2]; norm_num)⟩ h.1
    h.2.1
  rw [h2] at ha hb hab
  omega

end Projective

end Published2.Links.HatFloer
