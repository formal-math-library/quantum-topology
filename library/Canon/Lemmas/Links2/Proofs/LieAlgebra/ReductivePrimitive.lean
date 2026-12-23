/-
Primitive vectors of a reductive group and highest weight representations of its derived algebra.
-/
import Canon.Lemmas.Lie.ReductiveDecomposition
import Canon.Lemmas.Links2.Proofs.LieAlgebra.PrimitiveVector

/-!
# Primitive vectors of a reductive group

Let `T` be a maximal torus of a reductive subgroup `G` of `GL n ℂ`.  The Lie algebra of `G` is the
sum of its centre and its derived algebra, which is semisimple, and the torus meets the latter in a
Cartan subalgebra.  The official highest weight representations are those of semisimple Lie
algebras.  A vector of a weight `l` of the torus is primitive exactly when it generates one for the
derived algebra, whose highest weight is the restriction of `l`.

## Main results

* `Published2.Links.PrimitiveVector.isKilling_derived`: the derived algebra is semisimple.
* `Published2.Links.PrimitiveVector.isCartanSubalgebra_derivedTorus`: its Cartan subalgebra.
* `Published2.Links.PrimitiveVector.isPrimitive_iff_isHighestWeightModule_derived`: the comparison.
-/

open LieAlgebra.IsKilling LieAlgebra Module LinearAlgebraicGroup

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace Published2.Links.PrimitiveVector

variable {n : Type*} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}

variable (G) in
/-- The derived algebra of the Lie algebra of `G`. -/
abbrev derived : LieIdeal ℂ (lieAlgebra G) := derivedSeries ℂ (lieAlgebra G) 1

variable (G T) in
/-- The elements of the derived algebra that lie in the Lie algebra of the torus. -/
abbrev derivedTorus : LieSubalgebra ℂ (derived G) := (lieSubalgebra G T).comap (derived G).incl

/-- Brackets lie in the derived algebra. -/
theorem lie_mem_derived (A B : lieAlgebra G) : ⁅A, B⁆ ∈ derived G := by
  rw [derived, derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top A) (LieSubmodule.mem_top B)

/-- The derived algebra of a reductive group is semisimple. -/
theorem isKilling_derived (hG : IsReductive G) : IsKilling ℂ (derived G) := by
  have := hasTrivialRadical_derivedSeries_of_radical_eq_center hG.radical_eq_center
  infer_instance

/-- Central elements have bracket zero with all others. -/
theorem lie_eq_zero_of_mem_center {z : lieAlgebra G} (hz : z ∈ center ℂ (lieAlgebra G))
    (A : lieAlgebra G) : ⁅z, A⁆ = 0 := by
  rw [← lie_skew, (LieModule.mem_maxTrivSubmodule ℂ _ _ _).1 hz A, neg_zero]

/-- Elements that differ by a central one have the same brackets. -/
theorem lie_eq_of_sub_mem_center {A B : lieAlgebra G} (h : A - B ∈ center ℂ (lieAlgebra G))
    (C : lieAlgebra G) : ⁅A, C⁆ = ⁅B, C⁆ := by
  rw [← sub_eq_zero, ← sub_lie, lie_eq_zero_of_mem_center h]

/-- Elements of the derived algebra that differ by a central one are equal. -/
theorem eq_of_sub_mem_center (hG : IsReductive G) {x y : derived G}
    (h : (x : lieAlgebra G) - y ∈ center ℂ (lieAlgebra G)) : x = y := by
  have hd := (isCompl_center_derivedSeries_of_radical_eq_center hG.radical_eq_center).inf_eq_bot
  exact Subtype.ext (sub_eq_zero.1 ((LieSubmodule.mem_bot _).1
    (hd.le ((LieSubmodule.mem_inf _ _ _).2 ⟨h, sub_mem x.2 y.2⟩))))

/-- Up to a central element, every element lies in the derived algebra. -/
theorem exists_projection (hG : IsReductive G) :
    ∃ p : lieAlgebra G →ₗ[ℂ] derived G, ∀ A, A - p A ∈ center ℂ (lieAlgebra G) := by
  have h := (LieSubmodule.isCompl_toSubmodule.2
    (isCompl_center_derivedSeries_of_radical_eq_center hG.radical_eq_center)).symm
  exact ⟨Submodule.projectionOnto _ _ h, fun A => Submodule.sub_projection_mem h A⟩

/-- Up to a central element, every element of the torus lies in the derived algebra. -/
theorem exists_torusProjection (hT : IsMaximalTorus G T) (hG : IsReductive G) :
    ∃ p : lieSubalgebra G T →ₗ[ℂ] derivedTorus G T,
      ∀ H : lieSubalgebra G T,
        (H : lieAlgebra G) - (p H : derived G) ∈ center ℂ (lieAlgebra G) := by
  obtain ⟨p, hp⟩ := exists_projection hG
  have h : ∀ H : lieSubalgebra G T, p (H : lieAlgebra G) ∈ derivedTorus G T := fun H => by
    have h1 := sub_mem H.2 (mem_lieSubalgebra_of_mem_center hT hG (hp H))
    rwa [sub_sub_cancel] at h1
  exact ⟨(p ∘ₗ (lieSubalgebra G T).toSubmodule.subtype).codRestrict
    (derivedTorus G T).toSubmodule h, fun H => hp H⟩

/-- The torus meets the derived algebra in a Cartan subalgebra. -/
theorem isCartanSubalgebra_derivedTorus (hT : IsMaximalTorus G T) (hG : IsReductive G) :
    (derivedTorus G T).IsCartanSubalgebra := by
  have := hT.isLieAbelian
  have hab : IsLieAbelian (derivedTorus G T) := by
    refine ⟨fun x y => Subtype.ext (Subtype.ext ?_)⟩
    have h := trivial_lie_zero (lieSubalgebra G T) (lieSubalgebra G T) ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
    exact congrArg (fun z : lieSubalgebra G T => (z : lieAlgebra G)) h
  refine ⟨inferInstance, le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)⟩
  have hC := hT.isCartanSubalgebra hG
  change (x : lieAlgebra G) ∈ lieSubalgebra G T
  rw [← hC.self_normalizing, LieSubalgebra.mem_normalizer_iff']
  intro y hy
  obtain ⟨p, hp⟩ := exists_torusProjection hT hG
  rw [lie_eq_of_sub_mem_center (hp ⟨y, hy⟩)]
  exact (LieSubalgebra.mem_normalizer_iff' _ _).1 hx _ (p ⟨y, hy⟩).2

/-- An element of the Cartan subalgebra of the derived algebra as an element of the Lie algebra of
the torus. -/
def toTorus : derivedTorus G T →ₗ[ℂ] lieSubalgebra G T where
  toFun x := ⟨x.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The root vectors of the derived algebra have a weight for the torus. -/
theorem mem_torusEigen_of_mem_rootSpace [IsKilling ℂ (derived G)]
    [(derivedTorus G T).IsCartanSubalgebra] {p : lieSubalgebra G T →ₗ[ℂ] derivedTorus G T}
    (hp : ∀ H : lieSubalgebra G T,
      (H : lieAlgebra G) - (p H : derived G) ∈ center ℂ (lieAlgebra G))
    {α : Module.Dual ℂ (derivedTorus G T)} {x : derived G}
    (hx : x ∈ rootSpace (derivedTorus G T) (α : _ → ℂ)) :
    (x : lieAlgebra G) ∈ torusEigen T (adAction G) (α ∘ₗ p) := by
  refine mem_torusEigen.2 fun H => ?_
  change ⁅(H : lieAlgebra G), (x : lieAlgebra G)⁆ = _
  rw [lie_eq_of_sub_mem_center (hp H)]
  exact congrArg Subtype.val (lie_eq_smul_of_mem_rootSpace hx (p H))

/-- A vector of the derived algebra that has a weight for the torus is a root vector. -/
theorem mem_rootSpace_of_mem_torusEigen [IsKilling ℂ (derived G)]
    [(derivedTorus G T).IsCartanSubalgebra] {β : Module.Dual ℂ (lieSubalgebra G T)} {x : derived G}
    (hx : (x : lieAlgebra G) ∈ torusEigen T (adAction G) β) :
    x ∈ rootSpace (derivedTorus G T) (β ∘ₗ toTorus : derivedTorus G T → ℂ) :=
  LieModule.weightSpace_le_genWeightSpace _ _ ((LieModule.mem_weightSpace _ _).2 fun h =>
    Subtype.ext (mem_torusEigen.1 hx (toTorus h)))

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V}
  {l : Module.Dual ℂ (lieSubalgebra G T)} {u : V} {S : Submodule ℂ V}

/-- On a module that a vector of weight `l` generates, central elements act by the values of `l`. -/
theorem apply_eq_smul_of_mem_center (hu : u ∈ torusEigen T σ l)
    (hmin : ∀ S', IsStable σ S' → u ∈ S' → S ≤ S') {H : lieSubalgebra G T}
    (hH : (H : lieAlgebra G) ∈ center ℂ (lieAlgebra G)) {w : V} (hw : w ∈ S) :
    σ (H : lieAlgebra G) w = l H • w := by
  have hst : IsStable σ ((σ (H : lieAlgebra G)).eigenspace (l H)) := fun A v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have h : σ (H : lieAlgebra G) * σ A = σ A * σ (H : lieAlgebra G) := by
      rw [← sub_eq_zero, ← LieRing.of_associative_ring_bracket, ← LieHom.map_lie,
        lie_eq_zero_of_mem_center hH, map_zero]
    rw [← Module.End.mul_apply, h, Module.End.mul_apply, hv, map_smul]
  exact Module.End.mem_eigenspace_iff.1
    (hmin _ hst (Module.End.mem_eigenspace_iff.2 (mem_torusEigen.1 hu H)) hw)

variable [IsKilling ℂ (derived G)] [(derivedTorus G T).IsCartanSubalgebra]

/-- The base `b` has as positive roots those that take a value of positive real part at the
component of `H₀` in the derived algebra. -/
def IsDerivedBaseOf (b : (rootSystem (derivedTorus G T)).Base) (H₀ : lieSubalgebra G T) : Prop :=
  ∃ h₀ : derivedTorus G T, (H₀ : lieAlgebra G) - (h₀ : derived G) ∈ center ℂ (lieAlgebra G) ∧
    ∀ α : (derivedTorus G T).root, b.IsPos α ↔ 0 < ((α.1 : derivedTorus G T → ℂ) h₀).re

/-- Every generic element of the Lie algebra of the torus gives a base. -/
theorem exists_isDerivedBaseOf (hT : IsMaximalTorus G T) (hG : IsReductive G)
    {H₀ : lieSubalgebra G T} (hH : IsGeneric H₀) :
    ∃ b : (rootSystem (derivedTorus G T)).Base, IsDerivedBaseOf b H₀ := by
  obtain ⟨p, hp⟩ := exists_torusProjection hT hG
  obtain ⟨b, hb⟩ := exists_base_isPos_iff_re (H := derivedTorus G T) (h := p H₀) fun α => by
    obtain ⟨A, hA, hA0⟩ := α.1.exists_ne_zero
    refine hH A (fun h => hA0 (Subtype.ext h)) _
      (mem_torusEigen_of_mem_rootSpace hp (α := α.1.toLinear) hA) fun h0 => ?_
    have hα := α.2
    simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and] at hα
    refine hα (funext fun x => ?_)
    have h1 := LinearMap.congr_fun h0 (toTorus x)
    rwa [LinearMap.comp_apply, ← Subtype.ext (eq_of_sub_mem_center hG (hp (toTorus x)))] at h1
  exact ⟨b, p H₀, hp H₀, hb⟩

variable {b : (rootSystem (derivedTorus G T)).Base} {H₀ : lieSubalgebra G T}

/-- A vector is primitive exactly when it has the given weight and the root vectors of the positive
roots of the derived algebra kill it. -/
theorem isPrimitive_iff_derived (hT : IsMaximalTorus G T) (hG : IsReductive G)
    (hb : IsDerivedBaseOf b H₀) :
    IsPrimitive σ H₀ l u ↔ u ∈ torusEigen T σ l ∧
      ∀ α : (derivedTorus G T).root, b.IsPos α →
        ∀ x ∈ rootSpace (derivedTorus G T) (α.1 : derivedTorus G T → ℂ), σ x u = 0 := by
  obtain ⟨h₀, hh, hb⟩ := hb
  refine and_congr_right fun _ => ⟨fun h α hα x hx => ?_, fun h A β hA hβ => ?_⟩
  · obtain ⟨p, hp⟩ := exists_torusProjection hT hG
    refine h x _ (mem_torusEigen_of_mem_rootSpace hp (α := α.1.toLinear) hx) ?_
    have e : (p H₀ : derived G) = h₀ := eq_of_sub_mem_center hG (by
      simpa using sub_mem hh (hp H₀))
    rw [LinearMap.comp_apply, Subtype.ext e]
    exact (hb α).1 hα
  · rcases eq_or_ne A 0 with rfl | hA0
    · simp
    have hH : ⁅(H₀ : lieAlgebra G), A⁆ = β H₀ • A := mem_torusEigen.1 hA H₀
    have e : β (toTorus h₀) = β H₀ := smul_left_injective ℂ hA0 <|
      (mem_torusEigen.1 hA (toTorus h₀)).symm.trans ((lie_eq_of_sub_mem_center hh A).symm.trans hH)
    have hβ0 : β H₀ ≠ 0 := fun h0 => by simp [h0] at hβ
    have hAd : A ∈ derived G := by
      rw [← inv_smul_smul₀ hβ0 A, ← hH]
      exact (derived G).smul_mem _ (lie_mem_derived _ _)
    have hx := mem_rootSpace_of_mem_torusEigen (x := ⟨A, hAd⟩) hA
    let α : LieModule.Weight ℂ (derivedTorus G T) (derived G) :=
      ⟨β ∘ₗ toTorus, fun h0 => hA0 (congrArg Subtype.val ((LieSubmodule.mem_bot _).1
        ((show rootSpace (derivedTorus G T) (β ∘ₗ toTorus : derivedTorus G T → ℂ) = ⊥ from
          h0).le hx)))⟩
    have hα : α ∈ (derivedTorus G T).root := by
      simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h0 => hβ0 (e.symm.trans (congrFun h0 h₀))
    exact h ⟨α, hα⟩ ((hb ⟨α, hα⟩).2 (e ▸ hβ)) ⟨A, hAd⟩ hx

/-- **Primitive vectors are highest weight vectors**: let `S` be the module that a non-zero vector
`u` of weight `l` generates. Then `u` is primitive exactly when `S` is an official highest weight
representation of the derived algebra, with the restriction of `l` as highest weight. -/
theorem isPrimitive_iff_isHighestWeightModule_derived (hT : IsMaximalTorus G T)
    (hG : IsReductive G) (hH : IsGeneric H₀) (hb : IsDerivedBaseOf b H₀) (hu0 : u ≠ 0)
    (hu : u ∈ torusEigen T σ l) (hS : IsStable σ S) (huS : u ∈ S)
    (hmin : ∀ S', IsStable σ S' → u ∈ S' → S ≤ S') :
    IsPrimitive σ H₀ l u ↔ IsHighestWeightModule (derivedTorus G T) b
      (hS.restrict.comp (derived G).incl : derived G →ₗ[ℂ] Module.End ℂ S) (l ∘ₗ toTorus) := by
  rw [IsHighestWeightModule, and_iff_right]
  swap
  · exact fun x y => hS.restrict.map_lie x y
  constructor
  · intro h
    refine ⟨⟨u, huS⟩, fun e => hu0 (congrArg Subtype.val e), fun α hα x hx =>
      Subtype.ext (((isPrimitive_iff_derived hT hG hb).1 h).2 α hα x hx),
      fun h => Subtype.ext (mem_torusEigen.1 hu (toTorus h)), fun W hW huW => ?_⟩
    refine eq_top_of_isStable_restrict hS huS hmin (fun A w hw => ?_) huW
    obtain ⟨p, hp⟩ := exists_projection hG
    have hA := mem_lieSubalgebra_of_mem_center hT hG (hp A)
    have e : hS.restrict A w = hS.restrict (p A) w + l ⟨A - p A, hA⟩ • w := by
      rw [← sub_eq_iff_eq_add', ← LinearMap.sub_apply, ← map_sub]
      exact Subtype.ext (apply_eq_smul_of_mem_center hu hmin (H := ⟨A - p A, hA⟩) (hp A) w.2)
    rw [e]
    exact add_mem (hW _ w hw) (W.smul_mem _ hw)
  · rintro ⟨v, -, hv, hvl, hgen⟩
    refine isPrimitive_of_restrict hT hG hH hS ((isPrimitive_iff_derived hT hG hb).2
      ⟨mem_torusEigen.2 fun H => ?_, hv⟩) (fun W hW => hgen W fun x => hW x) huS hu
    obtain ⟨p, hp⟩ := exists_torusProjection hT hG
    have hA := mem_lieSubalgebra_of_mem_center hT hG (hp H)
    have h1 : hS.restrict ((H : lieAlgebra G) - (p H : derived G)) v =
        l (H - toTorus (p H)) • v :=
      Subtype.ext (apply_eq_smul_of_mem_center hu hmin (H := H - toTorus (p H)) (hp H) v.2)
    have h2 : hS.restrict (p H : derived G) v = l (toTorus (p H)) • v := hvl (p H)
    rw [map_sub, LinearMap.sub_apply, h2, map_sub, sub_smul, sub_left_inj] at h1
    exact h1

end Published2.Links.PrimitiveVector

end
