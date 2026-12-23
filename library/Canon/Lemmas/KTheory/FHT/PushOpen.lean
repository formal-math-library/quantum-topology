/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing
import Canon.Lemmas.KTheory.Banach.Functorial
import Canon.Lemmas.KTheory.Banach.Near
import Canon.Lemmas.KTheory.Sections.Product

/-!
# Push-forwards along isotopic open embeddings

For open embeddings `j t` of `Y` in `Z` over `X`, depending on the point `t` of a compact,
connected space `T` so that `(y, t) ↦ (j t y, t)` is an open embedding of `Y × T` in `Z × T`,
the extensions by zero of a section form a continuous family.  So the push-forwards along all
`j t` agree on the twisted groups.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMap.continuous_extend_of_isotopy`: the continuous family.
* `KTheory.CompactOperatorBundle.pushOpen_eq_of_isotopy`: equal push-forwards.
* `KTheory.CompactOperatorBundle.pushOpen_pushOpen`: the push-forward of a composite.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

section family

variable {X' X P' P : Type*} [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [TopologicalSpace P'] [MulAction G P'] [TopologicalSpace P] [MulAction G P]
  {τ' : CompactOperatorBundle G X' H P'} {τ : CompactOperatorBundle G X H P}
  {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
  {j : T → X' → X} {F : T → P' → P}

/-- **Extensions by zero along isotopic open embeddings form a continuous family.** -/
theorem IsBundleMap.continuous_extend_of_isotopy (hb : ∀ t, IsBundleMap τ' τ (j t) (F t))
    (hj : ∀ t, IsOpenEmbedding (j t)) (hF : Continuous fun q : P' × T => F q.2 q.1)
    (hJ : IsOpenEmbedding fun q : X' × T => (j q.2 q.1, q.2)) (s : τ'.Sections) :
    Continuous fun t => (hb t).extend (hj t) s := by
  have hJb : IsBundleMap (τ'.prodSpace (WithTrivialAction G T))
      (τ.prodSpace (WithTrivialAction G T))
      (fun q : X' × WithTrivialAction G T => ((j q.2 q.1, q.2) : X × WithTrivialAction G T))
      (fun q : P' × WithTrivialAction G T => ((F q.2 q.1, q.2) : P × WithTrivialAction G T)) :=
    { continuous_map := Continuous.prodMk hF continuous_snd
      proj_map := fun q => Prod.ext ((hb q.2).proj_map q.1) rfl
      map_act := fun q u => Prod.ext ((hb q.2).map_act q.1 u) rfl
      map_smul := fun g q => Prod.ext ((hb q.2).map_smul g q.1) rfl }
  have hfst : IsBundleMap (τ'.prodSpace (WithTrivialAction G T)) τ' Prod.fst Prod.fst :=
    ⟨continuous_fst, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have : CompactSpace (WithTrivialAction G T) := ‹CompactSpace T›
  have hproper : IsProperMap (Prod.fst : X' × WithTrivialAction G T → X') :=
    isProperMap_fst_of_compactSpace
  set S := hJb.extend hJ (hfst.pullback hproper s)
  refine (continuous_fibreSection S).congr fun t => Sections.ext fun q => ?_
  by_cases h : τ.proj q ∈ Set.range (j t)
  · obtain ⟨p, rfl⟩ : q ∈ Set.range (F t) := (hb t).range_eq ▸ h
    rw [(hb t).extend_apply_map, fibreSection_apply]
    exact (hJb.extend_apply_map hJ _ (p, t)).trans (hfst.pullback_apply hproper s (p, t))
  · rw [(hb t).extend_apply_of_not_mem (hj t) s h, fibreSection_apply]
    refine hJb.extend_apply_of_not_mem hJ _ ?_
    rintro ⟨⟨y, t'⟩, hy⟩
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hy
    exact h ⟨y, by rw [← h1, h2]⟩

end family

variable {X Y Z W P : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  (a : EquivariantMap G Y X) (b : EquivariantMap G Z X)

omit [T2Space Z] in
/-- The map of frames over an equivariant map over `X` is a map of twistings. -/
theorem isBundleMap_frameMap (j : EquivariantMap G Y Z) (hab : ∀ y, b.1 (j.1 y) = a.1 y) :
    IsBundleMap (τ.pullback a) (τ.pullback b) j.1 (τ.frameMap a b j hab) where
  continuous_map := ((j.1.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g q := Subtype.ext (Prod.ext (j.2 g q.1.1) rfl)

/-- The push-forward depends only on the map. -/
theorem pushOpen_congr {j j' : EquivariantMap G Y Z} (h : ∀ y, j.1 y = j'.1 y)
    (hab : ∀ y, b.1 (j.1 y) = a.1 y) (hab' : ∀ y, b.1 (j'.1 y) = a.1 y)
    (hj : IsOpenEmbedding j.1) (hj' : IsOpenEmbedding j'.1)
    (z : equivariantK0 (τ.pullback a).action) :
    τ.pushOpen a b j hab hj z = τ.pushOpen a b j' hab' hj' z := by
  obtain rfl : j = j' := Subtype.ext (ContinuousMap.ext h)
  rfl

variable [IsTopologicalGroup G] [CompactSpace G]

-- The twisted group and the `K_0` of the Banach algebra of sections agree by unfolding.
set_option maxHeartbeats 1000000 in
/-- The push-forward of a class in a twisted group is in the twisted group. -/
theorem pushOpen_mem_twistedK (j : EquivariantMap G Y Z) (hab : ∀ y, b.1 (j.1 y) = a.1 y)
    (hj : IsOpenEmbedding j.1) {z : equivariantK0 (τ.pullback a).action}
    (hz : z ∈ (τ.pullback a).twistedK) : τ.pushOpen a b j hab hj z ∈ (τ.pullback b).twistedK :=
  ((τ.pullback b).twistedKEquiv
    (AlgAction.k0Map ((τ.isBundleMap_frameMap a b j hab).extend hj)
      ((τ.isBundleMap_frameMap a b j hab).isEquivariant_extend hj) ⟨z, hz⟩)).2

-- The twisted group and the `K_0` of the Banach algebra of sections agree by unfolding.
set_option maxHeartbeats 1000000 in
/-- **Isotopic open embeddings over `X` have equal push-forwards on the twisted groups.** -/
theorem pushOpen_eq_of_isotopy {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [PreconnectedSpace T] (j : T → EquivariantMap G Y Z)
    (hab : ∀ t y, b.1 ((j t).1 y) = a.1 y) (hj : ∀ t, IsOpenEmbedding (j t).1)
    (hJ : IsOpenEmbedding fun q : Y × T => ((j q.2).1 q.1, q.2))
    {z : equivariantK0 (τ.pullback a).action} (hz : z ∈ (τ.pullback a).twistedK) (s t : T) :
    τ.pushOpen a b (j s) (hab s) (hj s) z = τ.pushOpen a b (j t) (hab t) (hj t) z := by
  have hb := fun t => τ.isBundleMap_frameMap a b (j t) (hab t)
  have hF : Continuous fun q : τ.PullbackFrames a × T =>
      τ.frameMap a b (j q.2) (hab q.2) q.1 :=
    ((continuous_fst.comp (hJ.continuous.comp
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd))).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  have h := AlgAction.k0Map_eq_of_homotopy (fun t => (hb t).extend (hj t))
    (fun σ => IsBundleMap.continuous_extend_of_isotopy hb hj hF hJ σ)
    (fun t => (hb t).isEquivariant_extend (hj t)) s t
  exact congrArg Subtype.val (DFunLike.congr_fun h ⟨z, hz⟩)

variable [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
  (c : EquivariantMap G W X)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The push-forward along a composite is the composite of the push-forwards. -/
theorem pushOpen_pushOpen (j : EquivariantMap G Y Z) (k : EquivariantMap G Z W)
    (hab : ∀ y, b.1 (j.1 y) = a.1 y) (hbc : ∀ z, c.1 (k.1 z) = b.1 z) (hj : IsOpenEmbedding j.1)
    (hk : IsOpenEmbedding k.1) (l : EquivariantMap G Y W) (hl : ∀ y, l.1 y = k.1 (j.1 y))
    (hac : ∀ y, c.1 (l.1 y) = a.1 y) (hlo : IsOpenEmbedding l.1)
    (x : equivariantK0 (τ.pullback a).action) :
    τ.pushOpen b c k hbc hk (τ.pushOpen a b j hab hj x) = τ.pushOpen a c l hac hlo x := by
  refine k0_map_map_eq _ _ _ _ _ _ (fun r => ?_) x
  have hF : ∀ q, τ.frameMap a c l hac q = τ.frameMap b c k hbc (τ.frameMap a b j hab q) :=
    fun q => Subtype.ext (Prod.ext (hl q.1.1) rfl)
  refine DFunLike.congr_fun (f := (τ.extendUnit b c k hbc hk).comp (τ.extendUnit a b j hab hj))
    (g := τ.extendUnit a c l hac hlo) (Unitization.algHom_ext'' fun s => ?_) r
  simp only [AlgHom.comp_apply, extendUnit, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply,
    Unitization.fst_inr, Unitization.snd_inr, map_zero, zero_add, NonUnitalAlgHom.comp_apply,
    Unitization.inrNonUnitalAlgHom_toFun]
  refine congrArg _ (Subtype.ext (funext fun w => ?_))
  change Function.extend (τ.frameMap b c k hbc) (Function.extend (τ.frameMap a b j hab) s.1 0) 0 w =
    Function.extend (τ.frameMap a c l hac) s.1 0 w
  have hek := (τ.isOpenEmbedding_frameMap b c k hbc hk).injective
  have hej := (τ.isOpenEmbedding_frameMap a b j hab hj).injective
  by_cases h : ∃ q, τ.frameMap a c l hac q = w
  · obtain ⟨q, rfl⟩ := h
    rw [(τ.isOpenEmbedding_frameMap a c l hac hlo).injective.extend_apply, hF, hek.extend_apply,
      hej.extend_apply]
  · rw [Function.extend_apply' _ _ _ h]
    by_cases h' : ∃ r, τ.frameMap b c k hbc r = w
    · obtain ⟨r, rfl⟩ := h'
      rw [hek.extend_apply, Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => h ⟨q, by rw [hF, hq]⟩]
      rfl
    · rw [Function.extend_apply' _ _ _ h']

end KTheory.CompactOperatorBundle
