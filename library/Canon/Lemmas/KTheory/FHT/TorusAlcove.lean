/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveVertexPart
import Canon.Lemmas.KTheory.Sections.HalfSpace
import Canon.Lemmas.KTheory.FHT.TorusCoordinates
import Canon.Lemmas.KTheory.FHT.TorusWeights

/-!
# The classes of the open alcove that die on the torus

Let the classes of the open alcove in the torus be identified with the functions on the weights
so that characters of the torus translate them.  Extended by zero to the coordinate space they
are the classes there, so the ones whose extension to the torus vanishes are the relations of
the translations by the monodromies of the coroot loops, when these are independent.

## Main results

* `KTheory.CompactOperatorBundle.bijective_pushK_whole`: a bounded convex open set.
* `LieStrata.IsFactorFrame.pushTop_openAlcove_eq_zero_iff`: the kernel to the torus.
-/

open Topology Function Set Module LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle LieStrata
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Verlinde.AlcoveComplex

/-- An additive map of the indices carries relations of translations to relations of the images
of the translations. -/
theorem mapDomain_mem_translationRelations {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ']
    (e : Λ →+ Λ') {T : Set Λ} {f : Λ →₀ ℤ} (hf : f ∈ translationRelations T) :
    f.mapDomain e ∈ translationRelations (e '' T) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨x, t, ht, rfl⟩ := hg
    refine Submodule.subset_span ⟨e x, e t, ⟨t, ht, rfl⟩, ?_⟩
    rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single, map_add]
  | zero => rw [Finsupp.mapDomain_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [Finsupp.mapDomain_add]; exact add_mem ha hb
  | smul r a _ ha => rw [Finsupp.mapDomain_smul]; exact Submodule.smul_mem _ r ha

/-- Functions on families of weights are functions on weights of the sum of the indices. -/
private theorem exists_bijective_uncurried {J : Type*} {I : J → Type*} {A : Type*} [AddCommGroup A]
    {W : A → (((Σ j, I j) → ℤ) →₀ ℤ) → Prop}
    (h : ∃ t : ((∀ j, I j → ℤ) →₀ ℤ) →+ A, Function.Bijective t ∧
      ∀ f, W (t f) (f.mapDomain Sigma.uncurry)) :
    ∃ t : (((Σ j, I j) → ℤ) →₀ ℤ) →+ A, Function.Bijective t ∧ ∀ f, W (t f) f := by
  obtain ⟨t, ht, hw⟩ := h
  refine ⟨t.comp (Finsupp.domCongr (Equiv.piCurry fun j (_ : I j) => ℤ)).toAddMonoidHom,
    ht.comp (AddEquiv.bijective _), fun f => ?_⟩
  have h1 := hw (Finsupp.domCongr (Equiv.piCurry fun j (_ : I j) => ℤ) f)
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp,
    show Sigma.uncurry ∘ (Equiv.piCurry fun j (_ : I j) => ℤ) = id from
      funext (Equiv.piCurry fun j (_ : I j) => ℤ).symm_apply_apply, Finsupp.mapDomain_id] at h1
  show W (t (Finsupp.domCongr (Equiv.piCurry fun j (_ : I j) => ℤ) f)) f
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]
  exact h1

end Verlinde.AlcoveComplex

namespace KTheory.CompactOperatorBundle

variable {G ι H Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace Q] [MulAction G Q]
  {σ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) H Q}

/-- **Extension by zero from a bounded convex open set to the coordinate space is bijective.** -/
theorem bijective_pushK_whole {U : Set (ι → ℝ)} (hUc : Convex ℝ U) (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUn : U.Nonempty)
    {S : SubMulAction G (WithTrivialAction G (ι → ℝ))} (hS : ∀ x, x ∈ S ↔ x.out ∈ U)
    (hW : (S : Set (WithTrivialAction G (ι → ℝ))) ⊆
      coordBox (G := G) (axisBox (∅ : Finset ι) univ))
    (hWo : IsOpenEmbedding (Set.inclusion hW)) (j : ℕ) :
    Bijective (σ.isBundleMap_id.pushK hW hWo j) := by
  obtain ⟨M, hM⟩ := hUb.subset_ball 0
  let r := max M 1
  have hr : 0 < r := lt_max_of_lt_right one_pos
  let t : ι → Set ℝ := fun _ => Ioo (-r) r
  have hUt : U ⊆ Set.univ.pi t := fun x hx i _ => by
    have h := mem_ball_zero_iff.1 (Metric.ball_subset_ball (le_max_left M 1) (hM hx))
    have hi := (pi_norm_lt_iff hr).1 h i
    rw [Real.norm_eq_abs, abs_lt] at hi
    exact hi
  let c : WithTrivialAction G (ι → ℝ) ≃ₜ (ι → ℝ) := Homeomorph.refl (ι → ℝ)
  have hc : ∀ (g : G) x, c (g • x) = c x := fun _ _ => rfl
  have e₁ : coordPart c hc U = S := SetLike.ext fun x => ((hS x).trans Iff.rfl).symm
  have e₂ : coordPart c hc (Set.univ.pi t) = coordBox (G := G) t :=
    SetLike.ext fun x => by simp [mem_coordPart, mem_coordBox]; rfl
  have hexc := isPushBijective_of_convex (τ := σ) hc (hasCubeExcision σ) hUc hUo hUn
    (convex_pi fun i _ => convex_Ioo _ _) (isOpen_set_pi finite_univ fun i _ => isOpen_Ioo)
    (Metric.isBounded_ball.subset (t := Metric.ball (0 : ι → ℝ) r) fun x hx =>
      mem_ball_zero_iff.2 ((pi_norm_lt_iff hr).2 fun i => by
        rw [Real.norm_eq_abs, abs_lt]
        exact hx i (mem_univ i))) hUt
  rw [e₁, e₂] at hexc
  have hSt : (S : Set (WithTrivialAction G (ι → ℝ))) ⊆ coordBox (G := G) t := fun x hx =>
    mem_coordBox.2 fun i => hUt ((hS x).1 hx) i (mem_univ i)
  have hSto : IsOpenEmbedding (Set.inclusion hSt) := IsOpenEmbedding.inclusion hSt <| by
    rw [show (S : Set (WithTrivialAction G (ι → ℝ))) = c ⁻¹' U from Set.ext hS]
    exact (hUo.preimage c.continuous).preimage continuous_subtype_val
  have htW : ∀ i, t i ⊆ axisBox (∅ : Finset ι) univ i := fun i _ _ => by simp [axisBox]
  have htWo : ∀ i, ∃ V, IsOpen V ∧ t i = axisBox (∅ : Finset ι) univ i ∩ V := fun i =>
    ⟨t i, isOpen_Ioo, by simp [axisBox]⟩
  have hcube : Bijective (σ.boxPush htW htWo j) := by
    -- both the unit cell and the space are reached from the unit cell
    let u : ι → Set ℝ := axisBox (∅ : Finset ι) (Ioo 0 1)
    have hu : ∀ i, u i = Ioo 0 1 := fun i => by simp [u, axisBox]
    have hut : ∀ i, u i ⊆ t i := fun i x hx => by
      rw [hu] at hx
      exact ⟨(neg_neg_of_pos hr).trans hx.1, hx.2.trans_le (le_max_right M 1)⟩
    have huto : ∀ i, ∃ V, IsOpen V ∧ u i = t i ∩ V := fun i =>
      ⟨u i, hu i ▸ isOpen_Ioo, (inter_eq_right.2 (hut i)).symm⟩
    have hexc₂ := isPushBijective_of_convex (τ := σ) hc (hasCubeExcision σ)
      (s := Set.univ.pi u) (convex_pi fun i _ => (hu i).symm ▸ convex_Ioo _ _)
      (isOpen_set_pi finite_univ fun i _ => hu i ▸ isOpen_Ioo)
      (univ_pi_nonempty_iff.2 fun i => hu i ▸ nonempty_Ioo.2 one_pos)
      (convex_pi fun i _ => convex_Ioo _ _) (isOpen_set_pi finite_univ fun i _ => isOpen_Ioo)
      (Metric.isBounded_ball.subset (t := Metric.ball (0 : ι → ℝ) r) fun x hx =>
        mem_ball_zero_iff.2 ((pi_norm_lt_iff hr).2 fun i => by
          rw [Real.norm_eq_abs, abs_lt]
          exact hx i (mem_univ i))) fun x hx i _ => hut i (hx i (mem_univ i))
    rw [e₂, show coordPart c hc (Set.univ.pi u) = coordBox (G := G) u from
      SetLike.ext fun x => by simp [mem_coordPart, mem_coordBox]; rfl] at hexc₂
    have h₁ : Bijective (σ.boxPush hut huto j) :=
      hexc₂ j (coordBox_mono hut) (isOpenEmbedding_coordBox hut huto)
    refine (Bijective.of_comp_iff _ h₁).1 ?_
    have h₂ := σ.bijective_boxPush_axisBox σ.halfBoxesVanish (∅ : Finset ι)
      (fun i => (hut i).trans (htW i))
      (fun i => ⟨u i, hu i ▸ isOpen_Ioo, (inter_eq_right.2 ((hut i).trans (htW i))).symm⟩) j
    exact (show σ.boxPush htW htWo j ∘ σ.boxPush hut huto j = _ from
      funext fun x => σ.boxPush_boxPush hut huto htW htWo _ _ j x) ▸ h₂
  convert hcube.comp (hexc j hSt hSto)
  exact funext fun x => (σ.isBundleMap_id.pushK_pushK σ.isBundleMap_id (coordBox_mono htW)
    (isOpenEmbedding_coordBox htW htWo) hSt hSto hWo j x).symm

section Kernel

variable {ι G X K P Δ Q : Type*} [Fintype ι] [DecidableEq ι] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X K P} {a : (ι → ℝ) → G}
  [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ] [T2Space Δ]
  [TopologicalSpace Q] [MulAction Δ Q]
  {σ : CompactOperatorBundle Δ (WithTrivialAction Δ (ι → ℝ)) K Q} {inc : Δ →* G}
  {γ : (ι → ℝ) → X} {Fσ : Q → P}
  (hb : IsBundleMapAlong inc σ τ (fun x => γ x.out) Fσ)
  (hacont : Continuous a) (ha_add : ∀ y y', a (y + y') = a y * a y')
  (ha_int : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1)
  (hker : ∀ z z', a z = a z' → ∃ m : ι → ℤ, z' = z + fun i => (m i : ℝ))
  (hinc : Continuous inc) (hinj : Injective inc) (hrange : range inc = range a)
  {Λ : (ι → ℝ) → τ.SplittingClass a} (hΛ : IsSplittingField γ univ Λ)
  (q₀ : σ.frames (coordBox (pointBox (0 : ι → ℝ) Finset.univ)))
  {T : ι → WithTrivialAction Δ (ι → ℝ) → WithTrivialAction Δ (ι → ℝ)} {Ft : ι → Q → Q}
  (hT : ∀ c, IsBundleMap σ σ (T c) (Ft c))
  (hTc : ∀ c x i, (T c x).out i = x.out i + (Pi.single c (1 : ℝ) : ι → ℝ) i)
  (hTF : ∀ c, Fσ ∘ Ft c = Fσ) {ℓ : ι → ι → ℤ}
  (hℓ : ∀ c, Λ (0 + Pi.single c 1) = (Λ 0).shift (-ℓ c))
  (hwt : ∀ (p : ι → ℝ) (m m' : ℕ) (hm : m = 2 * m')
    (x : σ.PartK (coordBox (pointBox p Finset.univ)) m) q,
    ∃ g, HasPointWeights a (Λ p) inc (fun e => Fσ e.1) q
      ((σ.restrict _).pointEquiv q hm x).1 g)
  (hind : LinearIndependent ℤ ℓ)
  (hpts : ∀ (m m' : ℕ) (hj : m = 2 * m'),
    ∃ t : ((ι → ℤ) →₀ ℤ) →+ σ.PartK (coordBox (pointBox (0 : ι → ℝ) Finset.univ)) m, Bijective t ∧
      ∀ f, HasPointWeights a (Λ 0) inc (fun e => Fσ e.1) q₀
        ((σ.restrict _).pointEquiv q₀ hj (t f)).1 f)
  {X' P' : Type*} [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X']
  [MulAction Δ X'] [ContinuousSMul Δ X'] [TopologicalSpace P'] [MulAction Δ P']
  {τ' : CompactOperatorBundle Δ X' K P'} {p : WithTrivialAction Δ (ι → ℝ) → X'}
  {L : ι → SubMulAction Δ X'} {Fπ : Q → P'} (hπ : IsBundleMap σ τ' p Fπ)
  (hp : IsLatticeQuotient p L) (hTπ : ∀ c, Fπ ∘ Ft c = Fπ)
  (hex : ∀ m : ι → ℤ, ∃ f F, IsBundleMap σ σ f F ∧
    (∀ x i, (f x).out i = x.out i + (m i : ℝ)) ∧ Fπ ∘ F = Fπ)

include hb hacont ha_add ha_int hker hinc hinj hrange hΛ q₀ hT hTc hTF hℓ hwt hind hpts hπ hp hTπ
  hex

/-- **The classes of an open part in the torus over a convex cell that die on the torus**: when
characters translate them as functions on the weights, they are the relations of the
translations by the monodromies. -/
theorem pushTop_eq_zero_iff_of_twistPart {U : Set (ι → ℝ)} (hUc : Convex ℝ U) (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUn : U.Nonempty)
    {V : SubMulAction Δ X'} (hV : IsOpen (V : Set X'))
    {S : SubMulAction Δ (WithTrivialAction Δ (ι → ℝ))} (hS : ∀ x, x ∈ S ↔ x.out ∈ U)
    (hm₁ : MapsTo p S V) (ho₁ : IsOpenEmbedding (hm₁.restrict p S V))
    (hsurj : Surjective (hm₁.restrict p S V)) {d m' : ℕ} (hd : Fintype.card ι ≤ d)
    (hm : d + Fintype.card ι = 2 * m')
    (c : ((ι → ℤ) →₀ ℤ) →+ τ'.PartK V d) (hcb : Bijective c)
    (hc : ∀ (μ : ι → ℤ) (ν : Δ →* ℂ) (hν : Continuous ν),
      (∀ k z, inc k = a z → ν k = weightExp μ z) →
      ∀ g, twistPart hν τ' V d (c g) = c (g.mapDomain (· + μ))) (g : (ι → ℤ) →₀ ℤ) :
    τ'.pushTop hV d (c g) = 0 ↔ g ∈ translationRelations (Set.range ℓ) := by
  have := locallyCompactSpace_coords (G := Δ) (ι := ι)
  have hσ : σ.HalfBoxesVanish := σ.halfBoxesVanish
  have hW : (S : Set (WithTrivialAction Δ (ι → ℝ))) ⊆
      coordBox (G := Δ) (axisBox (∅ : Finset ι) univ) :=
    fun x _ => mem_coordBox.2 fun i => by simp [axisBox]
  have hSo : IsOpen (S : Set (WithTrivialAction Δ (ι → ℝ))) := by
    rw [show (S : Set (WithTrivialAction Δ (ι → ℝ))) =
      (fun x : WithTrivialAction Δ (ι → ℝ) => x.out) ⁻¹' U from Set.ext hS]
    exact hUo.preimage continuous_id
  have hWo : IsOpenEmbedding (Set.inclusion hW) :=
    IsOpenEmbedding.inclusion hW (hSo.preimage continuous_subtype_val)
  let e := (AddEquiv.ofBijective _ (hπ.bijective_pushK hm₁ ho₁ hsurj d)).symm
  let E : ((ι → ℤ) →₀ ℤ) →+ σ.PartK (coordBox (axisBox (∅ : Finset ι) univ)) d :=
    ((σ.isBundleMap_id.pushK hW hWo d).comp e.toAddMonoidHom).comp c
  have hes : ∀ y, hπ.pushK hm₁ ho₁ d (e y) = y := fun y =>
    (AddEquiv.ofBijective _ (hπ.bijective_pushK hm₁ ho₁ hsurj d)).apply_symm_apply y
  have hEb : Bijective E :=
    ((bijective_pushK_whole hUc hUo hUb hUn hS hW hWo d).comp e.bijective).comp hcb
  have hE : ∀ (μ : ι → ℤ) (ν : Δ →* ℂ) (hν : Continuous ν),
      (∀ k z, inc k = a z → ν k = weightExp μ z) →
      ∀ g, twistPart hν σ _ d (E g) = E (g.mapDomain (· + μ)) := fun μ ν hν hνμ g => by
    have h1 : twistPart hν σ S d (e (c g)) = e (c (g.mapDomain (· + μ))) := by
      refine (hπ.bijective_pushK hm₁ ho₁ hsurj d).1 ?_
      rw [hπ.pushK_twistPart hν hm₁ ho₁, hes, hes, hc μ ν hν hνμ]
    exact (σ.isBundleMap_id.pushK_twistPart hν hW hWo d _).symm.trans (congrArg _ h1)
  have hker' := toTorus_wholeWeights_eq_zero_iff hb hacont ha_add ha_int hker hinc hinj hrange hΛ
    hσ q₀ hT hTc hTF hℓ hwt hind hpts hπ hp hTπ hd rfl hm hEb hE g
  have hinj' := unitShift_relations_injective hb hacont ha_add ha_int hker hinc hinj hrange hΛ hσ
    q₀ hT hTc hTF hℓ hwt hind hpts
  have hVt : (V : Set X') ⊆ (⊤ : SubMulAction Δ X') := fun _ _ => trivial
  have hto : IsOpenEmbedding (Set.inclusion hVt) :=
    IsOpenEmbedding.inclusion hVt (hV.preimage continuous_subtype_val)
  have hm₂ : MapsTo p S ((⊤ : SubMulAction Δ X') : Set X') := fun _ _ => trivial
  have ho₂ : IsOpenEmbedding (hm₂.restrict p S ((⊤ : SubMulAction Δ X') : Set X')) :=
    hto.comp ho₁
  have hval : toTorus hπ hp hσ d (E g) = τ'.pushTop hV d (c g) := by
    refine (toTorus_pushK hπ hp hT hTc hTπ hσ hinj' hex hd hUc hUo hUb hUn hS hW hWo hm₂ ho₂
      _).trans ?_
    refine Eq.trans ?_ (congrArg (τ'.pushTop hV d) (hes (c g)))
    exact (τ'.isBundleMap_id.pushK_pushK hπ hVt hto hm₁ ho₁ ho₂ d _).symm
  rw [← hval, hker']

end Kernel

end KTheory.CompactOperatorBundle

namespace LieStrata.IsFactorFrame

-- the search for the actions on invariant parts passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (h : IsFactorFrame (matrixSubmonoid G) φ C B θ)
  {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P]

omit [CompactSpace G] in
/-- The open alcove is convex. -/
theorem convex_cellSet_empty : Convex ℝ (h.cellSet ∅) := by
  rintro x ⟨hx, hxw⟩ y ⟨hy, hyw⟩ a b ha hb hab
  refine ⟨h.toIsCompactFrame.alcoveSystem.convex_alcove hx hy ha hb hab,
    Finset.eq_empty_of_forall_notMem fun w hw => ?_⟩
  have hx' : wallForm C w x ≠ wallLevel w := fun e =>
    Finset.notMem_empty w (hxw ▸ mem_wallSet.2 e)
  have hy' : wallForm C w y ≠ wallLevel w := fun e =>
    Finset.notMem_empty w (hyw ▸ mem_wallSet.2 e)
  have he := mem_wallSet.1 hw
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
  have hx1 := h.mem_alcove_iff.1 hx
  have hy1 := h.mem_alcove_iff.1 hy
  obtain ⟨j, (_ | i)⟩ := w
  · have h1 : wallForm C ⟨j, none⟩ x < 1 := lt_of_le_of_ne (hx1.2 j) hx'
    have h2 : wallForm C ⟨j, none⟩ y < 1 := lt_of_le_of_ne (hy1.2 j) hy'
    have h3 : (wallLevel (⟨j, none⟩ : Σ j, Option (I j)) : ℝ) = 1 := rfl
    rw [h3] at he
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      subst hab
      linarith
    · linarith [mul_lt_of_lt_one_right ha' h1, mul_le_of_le_one_right hb h2.le]
  · have h1 : 0 < wallForm C ⟨j, some i⟩ x := lt_of_le_of_ne (hx1.1 j i) (Ne.symm hx')
    have h2 : 0 < wallForm C ⟨j, some i⟩ y := lt_of_le_of_ne (hy1.1 j i) (Ne.symm hy')
    have h3 : (wallLevel (⟨j, some i⟩ : Σ j, Option (I j)) : ℝ) = 0 := rfl
    rw [h3] at he
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      subst hab
      linarith
    · linarith [mul_pos ha' h1, mul_nonneg hb h2.le]

omit [CompactSpace G] in
/-- The coordinates are injective on the open alcove. -/
theorem injOn_torusMap_cellSet_empty :
    InjOn h.toIsCompactFrame.torusMap (h.cellSet ∅) := fun _ hx _ hy he =>
  (h.toIsCompactFrame.alcoveSystem.eq_and_mem_of_mem_alcove
    (h.toIsCompactFrame.alcoveSystem.weyl.one_mem) hx.1 hy.1
    (h.toIsCompactFrame.torusMap_eq_iff.1 he)).1

omit [CompactSpace G] in
/-- The open alcove is nonempty. -/
theorem nonempty_cellSet_empty : (h.cellSet ∅).Nonempty :=
  (h.exists_wallSet_eq (P := ∅) (isCell_iff.2 fun _ => ⟨none, Finset.notMem_empty _⟩)).imp
    fun _ hx => ⟨hx.1, hx.2⟩

omit [CompactSpace G] in
/-- The coordinates map the open alcove homeomorphically onto its part of the torus. -/
theorem isOpenEmbedding_restrict_torusMap
    {S : SubMulAction h.toIsCompactFrame.torusGroup
      (WithTrivialAction h.toIsCompactFrame.torusGroup ((Σ j, I j) → ℝ))}
    (hS : ∀ x, x ∈ S ↔ x.out ∈ h.cellSet ∅)
    (hm : MapsTo (fun y => h.toIsCompactFrame.coordinateMap.1 y)
      (S : Set (WithTrivialAction h.toIsCompactFrame.torusGroup ((Σ j, I j) → ℝ)))
      (h.toIsCompactFrame.torusImage (h.cellSet ∅) : Set h.toIsCompactFrame.torusPart)) :
    IsOpenEmbedding (hm.restrict (fun y => h.toIsCompactFrame.coordinateMap.1 y) _ _) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((h.toIsCompactFrame.coordinateMap.1.continuous.comp continuous_subtype_val).subtype_mk _)
    (fun x y e => Subtype.ext
      (h.injOn_torusMap_cellSet_empty ((hS _).1 x.2) ((hS _).1 y.2) (congrArg Subtype.val e)))
    fun U hU => ?_
  have hSo : IsOpen (S : Set (WithTrivialAction h.toIsCompactFrame.torusGroup
      ((Σ j, I j) → ℝ))) := by
    rw [show (S : Set (WithTrivialAction h.toIsCompactFrame.torusGroup ((Σ j, I j) → ℝ))) =
      (fun x : WithTrivialAction h.toIsCompactFrame.torusGroup ((Σ j, I j) → ℝ) => x.out) ⁻¹'
        h.cellSet ∅ from Set.ext hS]
    exact h.isOpen_cellSet_empty.preimage continuous_id
  rw [IsInducing.subtypeVal.isOpen_iff]
  refine ⟨h.toIsCompactFrame.torusMap '' (Subtype.val '' U),
    h.toIsCompactFrame.isOpenQuotientMap_torusMap.isOpenMap _ (hSo.isOpenMap_subtype_val _ hU),
    Set.ext fun z => ?_⟩
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
    exact ⟨x, hx, Subtype.ext hz⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩

omit [CompactSpace G] in
/-- The coordinates reach the part of the open alcove in the torus. -/
theorem surjective_restrict_torusMap
    {S : SubMulAction h.toIsCompactFrame.torusGroup
      (WithTrivialAction h.toIsCompactFrame.torusGroup ((Σ j, I j) → ℝ))}
    (hS : ∀ x, x ∈ S ↔ x.out ∈ h.cellSet ∅)
    (hm : MapsTo (fun y => h.toIsCompactFrame.coordinateMap.1 y)
      (S : Set (WithTrivialAction h.toIsCompactFrame.torusGroup ((Σ j, I j) → ℝ)))
      (h.toIsCompactFrame.torusImage (h.cellSet ∅) : Set h.toIsCompactFrame.torusPart)) :
    Surjective (hm.restrict (fun y => h.toIsCompactFrame.coordinateMap.1 y) _ _) := by
  rintro ⟨_, y, hy, rfl⟩
  exact ⟨⟨WithTrivialAction.mk y, (hS _).2 hy⟩, rfl⟩

variable {τ : CompactOperatorBundle G (Conjugation G) K P}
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
  (hind : LinearIndependent ℤ ℓ)

include hΛ

omit [CompactSpace G] in
/-- Every class over a point of the coordinates has weights. -/
theorem exists_coordinateWeights {Δ Q : Type*} [Group Δ] [TopologicalSpace Δ]
    [IsTopologicalGroup Δ] [CompactSpace Δ] [T2Space Δ] [TopologicalSpace Q] [MulAction Δ Q]
    {σ : CompactOperatorBundle Δ (WithTrivialAction Δ ((Σ j, I j) → ℝ)) K Q} {inc : Δ →* G}
    {Fσ : Q → P} (hb : IsBundleMapAlong inc σ τ
      (fun x => Conjugation.mk (h.toIsCompactFrame.torusElement x.out)) Fσ)
    (hinc : Continuous inc) (hinj : Injective inc)
    (hrange : range inc = range h.toIsCompactFrame.torusElement) (z : (Σ j, I j) → ℝ)
    {m m' : ℕ} (hm : m = 2 * m') (x : σ.PartK (coordBox (pointBox z Finset.univ)) m) (q) :
    ∃ g, HasPointWeights h.toIsCompactFrame.torusElement (Λ z) inc (fun e => Fσ e.1) q
      ((σ.restrict _).pointEquiv q hm x).1 g := by
  classical
  exact Exists.elim h.exists_faceGroup_eq_range fun x₀ hx₀ =>
    h.exists_hasPointWeights (hb.isPointMap_restrict hinc hinj fun u hu => by
        rw [(coe_coordBox_pointBox (Δ := Δ) z).le hu]
        rfl)
      (hrange.trans hx₀.2.2.symm) q hΛ (Subtype.prop _)

include hΛ₀ hℓ hk

omit [CompactSpace G] in
/-- The classes over the origin of the coordinates are the functions on the weights. -/
theorem exists_bijective_coordinateWeights {Δ Q : Type*} [Group Δ] [TopologicalSpace Δ]
    [IsTopologicalGroup Δ] [CompactSpace Δ] [T2Space Δ] [TopologicalSpace Q] [MulAction Δ Q]
    {σ : CompactOperatorBundle Δ (WithTrivialAction Δ ((Σ j, I j) → ℝ)) K Q} {inc : Δ →* G}
    {Fσ : Q → P} (hb : IsBundleMapAlong inc σ τ
      (fun x => Conjugation.mk (h.toIsCompactFrame.torusElement x.out)) Fσ)
    (hinc : Continuous inc) (hinj : Injective inc)
    (hrange : range inc = range h.toIsCompactFrame.torusElement)
    (q₀ : σ.frames (coordBox (pointBox (0 : (Σ j, I j) → ℝ) Finset.univ)))
    {m m' : ℕ} (hj : m = 2 * m') :
    ∃ t : (((Σ j, I j) → ℤ) →₀ ℤ) →+
        σ.PartK (coordBox (pointBox (0 : (Σ j, I j) → ℝ) Finset.univ)) m, Bijective t ∧
      ∀ g, HasPointWeights h.toIsCompactFrame.torusElement (Λ 0) inc (fun e => Fσ e.1) q₀
        ((σ.restrict _).pointEquiv q₀ hj (t g)).1 g :=
  exists_bijective_uncurried
    (W := fun x g => HasPointWeights h.toIsCompactFrame.torusElement (Λ 0) inc (fun e => Fσ e.1)
      q₀ ((σ.restrict (coordBox (pointBox (0 : (Σ j, I j) → ℝ) Finset.univ))).pointEquiv q₀ hj x).1
      g)
    (h.exists_bijective_partWeights hΛ hΛ₀ hℓ hk hb hinc hinj hrange
      (S' := coordBox (pointBox (0 : (Σ j, I j) → ℝ) Finset.univ)) (z := 0)
      (fun u hu => by rw [(coe_coordBox_pointBox (Δ := Δ) 0).le hu]; rfl) q₀ hj)

include hind

omit [CompactSpace G] in
/-- **The kernel to the torus of classes translated by characters**, for any twisting over the
coordinates and lattice quotient of them. -/
theorem pushTop_eq_zero_iff_of_coordinates {Δ Q X' P' : Type*} [Group Δ] [TopologicalSpace Δ]
    [IsTopologicalGroup Δ] [CompactSpace Δ] [T2Space Δ] [TopologicalSpace Q] [MulAction Δ Q]
    {σ : CompactOperatorBundle Δ (WithTrivialAction Δ ((Σ j, I j) → ℝ)) K Q} {inc : Δ →* G}
    {Fσ : Q → P} (hb : IsBundleMapAlong inc σ τ
      (fun x => Conjugation.mk (h.toIsCompactFrame.torusElement x.out)) Fσ)
    (hinc : Continuous inc) (hinj : Injective inc)
    (hrange : range inc = range h.toIsCompactFrame.torusElement)
    (hlift : ∀ m : (Σ j, I j) → ℤ, ∃ T F, IsBundleMap σ σ T F ∧
      (∀ x i, (T x).out i = x.out i + (m i : ℝ)) ∧ Fσ ∘ F = Fσ)
    [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X'] [MulAction Δ X']
    [ContinuousSMul Δ X'] [TopologicalSpace P'] [MulAction Δ P']
    {τ' : CompactOperatorBundle Δ X' K P'} {p : WithTrivialAction Δ ((Σ j, I j) → ℝ) → X'}
    {W : (Σ j, I j) → SubMulAction Δ X'} {Fπ : Q → P'} (hπ : IsBundleMap σ τ' p Fπ)
    (hp : IsLatticeQuotient p W)
    (hπlift : ∀ T F, IsBundleMap σ σ T F → Fσ ∘ F = Fσ → p ∘ T = p → Fπ ∘ F = Fπ)
    {U : Set ((Σ j, I j) → ℝ)} (hUc : Convex ℝ U) (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUn : U.Nonempty)
    {V : SubMulAction Δ X'} (hV : IsOpen (V : Set X'))
    {S : SubMulAction Δ (WithTrivialAction Δ ((Σ j, I j) → ℝ))} (hS : ∀ x, x ∈ S ↔ x.out ∈ U)
    (hm₁ : MapsTo p S V) (ho₁ : IsOpenEmbedding (hm₁.restrict p S V))
    (hsurj : Surjective (hm₁.restrict p S V)) {d m' : ℕ} (hd : Fintype.card (Σ j, I j) ≤ d)
    (hm : d + Fintype.card (Σ j, I j) = 2 * m')
    (c : (((Σ j, I j) → ℤ) →₀ ℤ) →+ τ'.PartK V d) (hcb : Bijective c)
    (hc : ∀ (μ : (Σ j, I j) → ℤ) (ν : Δ →* ℂ) (hν : Continuous ν),
      (∀ g z, inc g = h.toIsCompactFrame.torusElement z → ν g = weightExp μ z) →
      ∀ f, twistPart hν τ' V d (c f) = c (f.mapDomain (· + μ))) (f : ((Σ j, I j) → ℤ) →₀ ℤ) :
    τ'.pushTop hV d (c f) = 0 ↔ f ∈ translationRelations (Set.range ℓ) := by
  classical
  have hF := h.toIsCompactFrame
  have hper : ∀ z (m : (Σ j, I j) → ℤ), Conjugation.mk
      (hF.torusElement (z + fun i => (m i : ℝ))) = Conjugation.mk (hF.torusElement z) :=
    fun z m => by rw [hF.torusElement_add, hF.torusElement_intCast, mul_one]
  have hsingle : ∀ x : Σ j, I j,
      (fun i => (((Pi.single x 1 : (Σ j, I j) → ℤ) i : ℤ) : ℝ)) = Pi.single x (1 : ℝ) := fun x =>
    funext fun i => by rcases eq_or_ne i x with rfl | hi <;> simp [*]
  have hℓ' : ∀ x, Λ (0 + Pi.single x 1) = (Λ 0).shift (-ℓ x) := fun x => by
    have h1 := hΛ.apply_add_intCast hper hℓ 0 (Pi.single x 1)
    rw [hsingle] at h1
    rw [h1]
    refine congrArg (fun z => SplittingClass.shift (-z) (Λ 0)) ?_
    rw [Fintype.sum_eq_single x fun i hi => by rw [Pi.single_eq_of_ne hi, zero_smul],
      Pi.single_eq_same, one_smul]
  have hker : ∀ z z', hF.torusElement z = hF.torusElement z' →
      ∃ m : (Σ j, I j) → ℤ, z' = z + fun i => (m i : ℝ) := fun z z' he => by
    choose m hm using hF.torusElement_eq_iff.1 he.symm
    exact ⟨m, funext fun i => by rw [Pi.add_apply, ← hm i, add_sub_cancel]⟩
  obtain ⟨q₁, hq₁⟩ := σ.surjective_proj (WithTrivialAction.mk (0 : (Σ j, I j) → ℝ))
  let q₀ : σ.frames (coordBox (pointBox (0 : (Σ j, I j) → ℝ) Finset.univ)) :=
    ⟨q₁, (coe_coordBox_pointBox (Δ := Δ) (0 : (Σ j, I j) → ℝ)).ge hq₁⟩
  choose T F hTF using hlift
  have hpT : ∀ m, p ∘ T m = p := fun m => funext fun x => (hp.eq_iff _ _).2 fun i =>
    ⟨m i, by rw [(hTF m).2.1]; ring⟩
  exact pushTop_eq_zero_iff_of_twistPart hb hF.continuous_torusElement hF.torusElement_add
    hF.torusElement_intCast hker hinc hinj hrange hΛ q₀
    (T := fun x => T (Pi.single x 1)) (fun x => (hTF _).1)
    (fun x y i => by rw [(hTF _).2.1]; exact congrArg (y.out i + ·) (congrFun (hsingle x) i))
    (fun x => (hTF _).2.2) hℓ'
    (fun z m m' hm x q => h.exists_coordinateWeights hΛ hb hinc hinj hrange z hm x q) hind
    (fun m m' hj => h.exists_bijective_coordinateWeights hΛ hΛ₀ hℓ hk hb hinc hinj hrange q₀ hj)
    hπ hp (fun x => hπlift _ _ (hTF _).1 (hTF _).2.2 (hpT _))
    (fun m => ⟨T m, F m, (hTF m).1, (hTF m).2.1, hπlift _ _ (hTF m).1 (hTF m).2.2 (hpT m)⟩)
    hUc hUo hUb hUn hV hS hm₁ ho₁ hsurj hd hm c hcb hc f

omit [CompactSpace G] in
/-- **The classes of the open alcove that die on the torus** are the relations of the
translations by the monodromies. -/
theorem pushTop_openAlcove_eq_zero_iff {d m' : ℕ} (hd : Fintype.card (Σ j, I j) ≤ d)
    (hm : d + Fintype.card (Σ j, I j) = 2 * m')
    (c : ((∀ j, I j → ℤ) →₀ ℤ) →+ (h.toIsCompactFrame.torusTwisting τ).PartK
      (h.toIsCompactFrame.torusImage (h.cellSet ∅)) d) (hcb : Bijective c)
    (hc : ∀ (μ : (Σ j, I j) → ℤ) (ν : h.toIsCompactFrame.torusGroup →* ℂ) (hν : Continuous ν),
      (∀ (g : h.toIsCompactFrame.torusGroup) z,
        (g : G) = h.toIsCompactFrame.torusElement z → ν g = weightExp μ z) →
      ∀ f, twistPart hν (h.toIsCompactFrame.torusTwisting τ) _ d (c f) =
        c (f.mapDomain fun y j i => y j i + μ ⟨j, i⟩))
    (f : (∀ j, I j → ℤ) →₀ ℤ) :
    (h.toIsCompactFrame.torusTwisting τ).pushTop
        (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) d (c f) = 0 ↔
      f ∈ translationRelations (Set.range fun x j i => ℓ x ⟨j, i⟩) := by
  classical
  let e := Equiv.piCurry fun j (_ : I j) => ℤ
  let M : (((Σ j, I j) → ℤ) →₀ ℤ) ≃+ ((∀ j, I j → ℤ) →₀ ℤ) := Finsupp.domCongr e
  have hMe : ∀ g, M g = g.mapDomain e := fun g =>
    (Finsupp.domCongr_apply _ _).trans (Finsupp.equivMapDomain_eq_mapDomain _ _)
  refine Exists.elim (M.surjective f) fun g hg => ?_
  let S : SubMulAction h.toIsCompactFrame.torusGroup
      (WithTrivialAction h.toIsCompactFrame.torusGroup ((Σ j, I j) → ℝ)) :=
    invariantPart WithTrivialAction.out (fun _ _ => rfl) (h.cellSet ∅)
  have hS : ∀ x, x ∈ S ↔ x.out ∈ h.cellSet ∅ := fun _ => Iff.rfl
  have hm₁ : MapsTo (fun y => h.toIsCompactFrame.coordinateMap.1 y)
      (S : Set (WithTrivialAction h.toIsCompactFrame.torusGroup ((Σ j, I j) → ℝ)))
      (h.toIsCompactFrame.torusImage (h.cellSet ∅) : Set h.toIsCompactFrame.torusPart) :=
    fun x hx => ⟨x.out, hx, rfl⟩
  refine (iff_of_eq (congrArg (fun y => (h.toIsCompactFrame.torusTwisting τ).pushTop
    (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) d (c y) = 0) hg.symm)).trans ?_
  refine (h.pushTop_eq_zero_iff_of_coordinates hΛ hΛ₀ hℓ hk hind
    (h.toIsCompactFrame.isBundleMapAlong_coordinate τ) continuous_subtype_val Subtype.val_injective
    Subtype.range_coe_subtype
    (fun m => ⟨_, _, h.toIsCompactFrame.isBundleMap_latticeFrames τ m,
      h.toIsCompactFrame.latticeMap_out m, rfl⟩)
    (h.toIsCompactFrame.isBundleMap_coordinate τ) h.toIsCompactFrame.isLatticeQuotient_torusMap
    (fun _ _ _ hF' _ => funext fun q => Subtype.ext (congrFun hF' q))
    h.convex_cellSet_empty h.isOpen_cellSet_empty
    (h.toIsCompactFrame.alcoveSystem.isCompact_alcove.isBounded.subset fun _ hx => hx.1)
    h.nonempty_cellSet_empty (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) hS hm₁
    (h.isOpenEmbedding_restrict_torusMap hS hm₁) (h.surjective_restrict_torusMap hS hm₁) hd hm
    (c.comp M.toAddMonoidHom) (hcb.comp M.bijective)
    (fun μ ν hν hνμ g => (hc μ ν hν hνμ (M g)).trans (congrArg c (by
      show (M g).mapDomain _ = M (g.mapDomain (· + μ))
      rw [hMe, hMe, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      rfl))) g).trans ?_
  rw [← hg, hMe]
  let cu : ((Σ j, I j) → ℤ) →+ (∀ j, I j → ℤ) := AddMonoidHom.mk' e fun _ _ => rfl
  let uc : (∀ j, I j → ℤ) →+ ((Σ j, I j) → ℤ) := AddMonoidHom.mk' e.symm fun _ _ => rfl
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · have h1 := mapDomain_mem_translationRelations cu hg
    rwa [← Set.range_comp] at h1
  · have h1 := mapDomain_mem_translationRelations uc hg
    rw [← Set.range_comp, ← Finsupp.mapDomain_comp] at h1
    rwa [show ⇑uc ∘ e = id from funext e.symm_apply_apply, Finsupp.mapDomain_id] at h1

end LieStrata.IsFactorFrame

end
