/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveVertex
import Canon.Lemmas.KTheory.FHT.PointRestrict

/-!
# The groups of the parts over a point of the alcove

For a twisting of a level, the suspended group of a part over a point of the alcove, for the
torus, is identified in even degree with the functions on the weights, by the weights along the
field of splittings.  Restriction to it from the part for the centraliser of a point of a face
through the point is injective, and its image is that of the invariants of the walls of the face.

## Main results

* `LieStrata.IsFactorFrame.exists_bijective_partWeights`: the group for the torus.
* `LieStrata.IsFactorFrame.injective_pullK_and_range_eq`: restriction from a centraliser.
-/

noncomputable section

open Module LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator ZeroAtInfty

namespace LieStrata.IsFactorFrame

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (h : IsFactorFrame (matrixSubmonoid G) φ C B θ)
  {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P}
  {Λ : ((Σ j, I j) → ℝ) → τ.SplittingClass h.toIsCompactFrame.torusElement}
  (hΛ : IsSplittingField (fun y => Conjugation.mk (h.toIsCompactFrame.torusElement y))
    Set.univ Λ)
  (hΛ₀ : ∀ (g : G) (A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ))
    (hg : ∀ y, h.toIsCompactFrame.torusElement (A y) =
      g * h.toIsCompactFrame.torusElement y * g⁻¹)
    (hA : ∀ m : (Σ j, I j) → ℤ, ∃ m' : (Σ j, I j) → ℤ,
      A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)),
    (∀ y, toMatrix G g * torusDir B φ y * (toMatrix G g).adjugate = torusDir B φ (A y)) →
      (Λ 0).map g A hg hA = Λ 0)
  {ℓ : (Σ j, I j) → (Σ j, I j) → ℤ}
  (hℓ : ∀ y, τ.HasLoopMonodromy h.toIsCompactFrame.torusElement
    (fun s => Conjugation.mk (h.toIsCompactFrame.torusElement (Pi.single y s)))
    fun y' => (ℓ y y' : ℝ))
  {k : J → ℤ} (hk : ∀ j, ∑ y, wallCoroot C ⟨j, none⟩ y • ℓ y =
    Function.extend (Sigma.mk j) (k j • (C j).toWeight (C j).highestRoot) 0)
  {Δ X' P' : Type*} [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ]
  [T2Space Δ] [TopologicalSpace X'] [MulAction Δ X'] [ContinuousSMul Δ X'] [TopologicalSpace P']
  [MulAction Δ P'] {τ' : CompactOperatorBundle Δ X' K P'} {incT : Δ →* G}
  {g' : X' → Conjugation G} {F' : P' → P} (hbT : IsBundleMapAlong incT τ' τ g' F')
  (hincT : Continuous incT) (hinjT : Function.Injective incT)
  (hrangeT : Set.range incT = Set.range h.toIsCompactFrame.torusElement)
  {S' : SubMulAction Δ X'} [Subsingleton S'] {z : (Σ j, I j) → ℝ}
  (hS' : ∀ u ∈ S', g' u = Conjugation.mk (h.toIsCompactFrame.torusElement z))
  (q₀ : τ'.frames S') {j m : ℕ} (hj : j = 2 * m)

include h in
/-- There is a point of the alcove with no wall through it, and its centraliser is the torus. -/
theorem exists_faceGroup_eq_range :
    ∃ x ∈ h.toIsCompactFrame.alcoveSystem.alcove, wallSet C x = ∅ ∧
      (h.toIsCompactFrame.faceGroup x : Set G) = Set.range h.toIsCompactFrame.torusElement := by
  obtain ⟨x, hx, hw⟩ := h.exists_wallSet_eq
    (P := ∅) (isCell_iff.2 fun j => ⟨none, Finset.notMem_empty _⟩)
  exact ⟨x, hx, hw, Set.ext fun g => h.mem_faceGroup_iff_of_wallSet_eq_empty hx hw⟩

include hΛ hΛ₀ hℓ hk in
/-- In even degree the weights identify the group of a point, for a group mapped onto the torus,
with the functions on the weights. -/
theorem exists_bijective_pointWeights {Γ₀ X₀ P₀ : Type*} [Group Γ₀] [TopologicalSpace Γ₀]
    [IsTopologicalGroup Γ₀] [CompactSpace Γ₀] [T2Space Γ₀] [TopologicalSpace X₀] [Subsingleton X₀]
    [MulAction Γ₀ X₀] [ContinuousSMul Γ₀ X₀] [TopologicalSpace P₀] [MulAction Γ₀ P₀]
    {τ₀ : CompactOperatorBundle Γ₀ X₀ K P₀} {inc : Γ₀ →* G} {F : P₀ → P}
    (hF : IsPointMap τ₀ τ inc F (Conjugation.mk (h.toIsCompactFrame.torusElement z)))
    (hrange : Set.range inc = Set.range h.toIsCompactFrame.torusElement) (p₀ : P₀) :
    ∃ t : ((∀ j, I j → ℤ) →₀ ℤ) →+
        (τ₀.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0,
      Function.Bijective t ∧
      ∀ f, HasPointWeights h.toIsCompactFrame.torusElement (Λ z) inc F p₀
        (τ₀.pointEquiv p₀ hj (t f)).1 (f.mapDomain Sigma.uncurry) := by
  obtain ⟨x, hx, hw, hxT⟩ := h.exists_faceGroup_eq_range
  obtain ⟨Φ, hinj, hrangeΦ, hΦ⟩ := h.exists_pointWeights hF (hrange.trans hxT.symm) p₀ hx
    (by rw [hw]; exact Finset.empty_subset _) hΛ hΛ₀ hℓ hk hj
  have hsurj : Function.Surjective Φ := fun f => by
    refine AddMonoidHom.mem_range.1 ?_
    rw [hrangeΦ, Submodule.mem_toAddSubgroup, mem_invariants_iff, hw]
    exact fun w hw => absurd hw (Finset.notMem_empty _)
  let e := AddEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  refine ⟨e.symm.toAddMonoidHom, e.symm.bijective, fun f => ?_⟩
  have := hΦ (e.symm f)
  rwa [show Φ (e.symm f) = f from e.apply_symm_apply f] at this

section

variable {Γ₀ Δ₀ X₀ X₀' P₀ P₀' : Type*} [Group Γ₀] [TopologicalSpace Γ₀] [IsTopologicalGroup Γ₀]
  [CompactSpace Γ₀] [T2Space Γ₀] [TopologicalSpace X₀] [Subsingleton X₀] [MulAction Γ₀ X₀]
  [ContinuousSMul Γ₀ X₀] [TopologicalSpace P₀] [MulAction Γ₀ P₀]
  {τ₀ : CompactOperatorBundle Γ₀ X₀ K P₀} [Group Δ₀] [TopologicalSpace Δ₀] [IsTopologicalGroup Δ₀]
  [CompactSpace Δ₀] [T2Space Δ₀] [TopologicalSpace X₀'] [Subsingleton X₀'] [MulAction Δ₀ X₀']
  [ContinuousSMul Δ₀ X₀'] [TopologicalSpace P₀'] [MulAction Δ₀ P₀']
  {τ₀' : CompactOperatorBundle Δ₀ X₀' K P₀'} {inc : Γ₀ →* G} {F : P₀ → P}
  (hF : IsPointMap τ₀ τ inc F (Conjugation.mk (h.toIsCompactFrame.torusElement z)))
  {x : (Σ j, I j) → ℝ} (hincx : Set.range inc = h.toIsCompactFrame.faceGroup x)
  (hx : x ∈ h.toIsCompactFrame.alcoveSystem.alcove) (hxz : wallSet C x ⊆ wallSet C z)
  {ψ : Δ₀ →* Γ₀} {f : X₀' → X₀} {Fψ : P₀' → P₀} (hb : IsBundleMapAlong ψ τ₀' τ₀ f Fψ)
  (hψ : Continuous ψ) (hf : IsProperMap f)
  (hF' : IsPointMap τ₀' τ (inc.comp ψ) (F ∘ Fψ)
    (Conjugation.mk (h.toIsCompactFrame.torusElement z)))
  (hrange' : Set.range (inc.comp ψ) = Set.range h.toIsCompactFrame.torusElement) (q : P₀')
  {t : ((∀ j, I j → ℤ) →₀ ℤ) →+
    (τ₀'.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0}
  (htw : ∀ f, HasPointWeights h.toIsCompactFrame.torusElement (Λ z) (inc.comp ψ) (F ∘ Fψ) q
    (τ₀'.pointEquiv q hj (t f)).1 (f.mapDomain Sigma.uncurry))

include hΛ hF' hrange' htw in
omit [DecidableEq J] [∀ j, DecidableEq (I j)] in
/-- A class with given weights restricts to the class with these weights. -/
theorem restrict_eq_apply {v : (τ₀.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0}
    {g : (∀ j, I j → ℤ) →₀ ℤ}
    (hv : HasPointWeights h.toIsCompactFrame.torusElement (Λ z) inc F (Fψ q)
      (τ₀.pointEquiv (Fψ q) hj v).1 (g.mapDomain Sigma.uncurry)) :
    AlgAction.suspendedRestrict (hb.isEquivariant_pullback hψ hf) (hb.continuous_pullback hf)
      (EuclideanSpace ℝ (Fin j)) v = t g := by
  classical
  refine (τ₀'.pointEquiv q hj).injective (Subtype.ext ?_)
  refine Exists.elim h.exists_faceGroup_eq_range fun x₀ hx₀ => ?_
  exact h.eq_of_hasPointWeights hF' (hrange'.trans hx₀.2.2.symm) q hΛ (Subtype.prop _)
    (Subtype.prop _) (hb.hasPointWeights_pullback hψ hf hj hv) (htw g)

include hΛ hΛ₀ hℓ hk hF hincx hx hxz hF' hrange' htw in
/-- Over a point, restriction from a group mapped onto the centraliser of a face to one mapped
onto the torus is injective, with image the invariants of the walls of the face. -/
theorem injective_restrict_and_range_eq (ht : Function.Bijective t) :
    Function.Injective (AlgAction.suspendedRestrict (hb.isEquivariant_pullback hψ hf)
        (hb.continuous_pullback hf) (EuclideanSpace ℝ (Fin j))) ∧
      (AlgAction.suspendedRestrict (hb.isEquivariant_pullback hψ hf)
        (hb.continuous_pullback hf) (EuclideanSpace ℝ (Fin j))).range =
        (invariants C k (wallSet C x)).toAddSubgroup.map t := by
  obtain ⟨Φ, hΦinj, hrange, hΦ⟩ :=
    h.exists_pointWeights hF hincx (Fψ q) hx hxz hΛ hΛ₀ hℓ hk hj
  have key := fun v => h.restrict_eq_apply hΛ hj hb hψ hf hF' hrange' q htw (hΦ v)
  refine ⟨fun v v' hv => hΦinj (ht.1 ((key v).symm.trans (hv.trans (key v')))), ?_⟩
  rw [← hrange]
  ext u
  simp only [AddMonoidHom.mem_range, AddSubgroup.mem_map]
  exact ⟨fun ⟨v, hv⟩ => ⟨Φ v, ⟨v, rfl⟩, (key v).symm.trans hv⟩,
    fun ⟨_, ⟨v, hv⟩, hu⟩ => ⟨v, (key v).trans ((congrArg t hv).trans hu)⟩⟩

end

include hΛ hΛ₀ hℓ hk hbT hincT hinjT hrangeT hS'

/-- **The group of a part over a point, for the torus**: in even degree it is the functions on
the weights, by their weights along the field. -/
theorem exists_bijective_partWeights :
    ∃ t : ((∀ j, I j → ℤ) →₀ ℤ) →+ τ'.PartK S' j, Function.Bijective t ∧
      ∀ f, HasPointWeights h.toIsCompactFrame.torusElement (Λ z) incT (fun p => F' p.1) q₀
        ((τ'.restrict S').pointEquiv q₀ hj (t f)).1 (f.mapDomain Sigma.uncurry) := by
  exact h.exists_bijective_pointWeights hΛ hΛ₀ hℓ hk hj
    (hbT.isPointMap_restrict hincT hinjT hS') hrangeT q₀

variable {Γ X₁ P₁ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [T2Space Γ] [TopologicalSpace X₁] [MulAction Γ X₁] [ContinuousSMul Γ X₁] [TopologicalSpace P₁]
  [MulAction Γ P₁] {τ₁ : CompactOperatorBundle Γ X₁ K P₁} {inc : Γ →* G}
  {g₁ : X₁ → Conjugation G} {F₁ : P₁ → P} (hb₁ : IsBundleMapAlong inc τ₁ τ g₁ F₁)
  (hinc : Continuous inc) (hinj : Function.Injective inc) {x : (Σ j, I j) → ℝ}
  (hincx : Set.range inc = h.toIsCompactFrame.faceGroup x)
  (hx : x ∈ h.toIsCompactFrame.alcoveSystem.alcove) (hxz : wallSet C x ⊆ wallSet C z)
  {S : SubMulAction Γ X₁} [Subsingleton S]
  (hS : ∀ u ∈ S, g₁ u = Conjugation.mk (h.toIsCompactFrame.torusElement z))
  {ψ : Δ →* Γ} {f : X' → X₁} {Fψ : P' → P₁} (hb : IsBundleMapAlong ψ τ' τ₁ f Fψ)
  (hψ : Continuous ψ) (hincψ : inc.comp ψ = incT) (hFψ : F₁ ∘ Fψ = F')
  (hmaps : Set.MapsTo f S' S) (hp : IsProperMap (hmaps.restrict f (S' : Set X') (S : Set X₁)))

include hb₁ hinc hinj hincx hx hxz hS hincψ hFψ

/-- **Restriction from the centraliser of a face to the torus at a point** is injective, with
image the invariants of the walls of the face, for any map `t` as in
`exists_bijective_partWeights`. -/
theorem injective_pullK_and_range_eq {t : ((∀ j, I j → ℤ) →₀ ℤ) →+ τ'.PartK S' j}
    (ht : Function.Bijective t)
    (htw : ∀ f, HasPointWeights h.toIsCompactFrame.torusElement (Λ z) incT (fun p => F' p.1) q₀
      ((τ'.restrict S').pointEquiv q₀ hj (t f)).1 (f.mapDomain Sigma.uncurry)) :
    Function.Injective (hb.pullK hψ hmaps hp j) ∧
      (hb.pullK hψ hmaps hp j).range =
        (invariants C k (wallSet C x)).toAddSubgroup.map t := by
  subst hincψ hFψ
  exact h.injective_restrict_and_range_eq hΛ hΛ₀ hℓ hk hj
    (hb₁.isPointMap_restrict hinc hinj hS) hincx hx hxz (hb.restrictParts hmaps) hψ hp
    (hbT.isPointMap_restrict hincT hinjT hS') hrangeT q₀ htw ht

end LieStrata.IsFactorFrame
