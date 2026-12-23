/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.LineSection
import Canon.Lemmas.KTheory.FHT.SplittingField
import Canon.Lemmas.KTheory.Sections.ClosedBox

/-!
# Transport of classes along a field of splittings

A torus that is the whole group fixes the base, which a coordinate map embeds, and a field of
splitting classes runs over a closed box in the coordinates.  Restricted to a point of the box a
class has a character function, at the lifts of the torus that a splitting over the point gives.
At the splittings of the field this function does not depend on the point.

## Main definitions

* `KTheory.CompactOperatorBundle.TorusSplitting.restrict`: a splitting over a subset of the base.
* `KTheory.CompactOperatorBundle.boxCharacter`: the character function of a class over a point.

## Main results

* `KTheory.CompactOperatorBundle.IsSplittingField.boxCharacter_res_eq`: the function is the same
  at all points of the box.
-/

open Filter Function InnerProductSpace LieStrata Set Topology
open scoped ZeroAtInfty Matrix.Norms.Operator

noncomputable section

namespace KTheory

/-- A neighbourhood of a point in a box contains a box that is a neighbourhood of it. -/
theorem exists_Icc_mem_nhdsWithin {κ : Type*} [Fintype κ] {a₀ b₀ p₀ : κ → ℝ}
    (hp₀ : p₀ ∈ Icc a₀ b₀) {U : Set (κ → ℝ)} (hU : U ∈ 𝓝[Icc a₀ b₀] p₀) :
    ∃ l r, a₀ ≤ l ∧ l ≤ p₀ ∧ p₀ ≤ r ∧ r ≤ b₀ ∧ Icc l r ⊆ U ∧ Icc l r ∈ 𝓝[Icc a₀ b₀] p₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hU
  refine ⟨a₀ ⊔ fun k => p₀ k - ε / 2, b₀ ⊓ fun k => p₀ k + ε / 2, le_sup_left,
    sup_le hp₀.1 fun k => by linarith, le_inf hp₀.2 fun k => by linarith, inf_le_left,
    fun p hp => hball ⟨?_, Icc_subset_Icc le_sup_left inf_le_left hp⟩,
    mem_of_superset (inter_mem_nhdsWithin _ (Metric.closedBall_mem_nhds p₀ (half_pos hε)))
      fun p ⟨hp, hd⟩ => ⟨sup_le hp.1 fun k => ?_, le_inf hp.2 fun k => ?_⟩⟩
  · refine lt_of_le_of_lt ((dist_pi_le_iff (half_pos hε).le).2 fun k => ?_) (half_lt_self hε)
    have h₁ := le_sup_right.trans hp.1
    have h₂ := hp.2.trans inf_le_right
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [h₁ k, h₂ k]
  all_goals
    have h := (dist_le_pi_dist p p₀ k).trans hd
    rw [Real.dist_eq, abs_le] at h
    linarith [h.1, h.2]

namespace CompactOperatorBundle

variable {G X P H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
  {a : (ι → ℝ) → G}

/-- A splitting over an invariant subset of the base that contains its point. -/
def TorusSplitting.restrict (S : τ.TorusSplitting a) {T : SubMulAction G X} (h : S.point ∈ T) :
    (τ.restrict T).TorusSplitting a where
  frame := ⟨S.frame, h⟩
  rep := S.rep
  continuous_rep := S.continuous_rep
  rep_add := S.rep_add
  rep_int := S.rep_int
  smul_frame y := Subtype.ext (S.smul_frame y)

omit [CompleteSpace H] [Nontrivial H] in
/-- The projection onto the line of a unit vector has rank one. -/
theorem finrank_range_rankOne_self {v : H} (hv : ‖v‖ = 1) :
    Module.finrank ℂ (rankOne ℂ v v : H →ₗ[ℂ] H).range = 1 := by
  rw [show (rankOne ℂ v v : H →ₗ[ℂ] H).range = ℂ ∙ v from ?_]
  · exact finrank_span_singleton fun h => by rw [h, norm_zero] at hv; exact zero_ne_one hv
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨v, ?_⟩)
  · rintro _ ⟨w, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨_, rfl⟩
  · show inner ℂ v v • v = v
    rw [inner_self_eq_one_of_norm_eq_one hv, one_smul]

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Fintype κ] {c : X → κ → ℝ}
  {hG : ∀ (g : G) x, c (g • x) = c x}

variable (hG) in
omit [TopologicalSpace G] [ContinuousSMul G X] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [Fintype κ] in
/-- The preimage of a point under an embedding has one point. -/
theorem subsingleton_boxSet_self (hc : IsEmbedding c) (p : κ → ℝ) :
    Subsingleton (boxSet hG p p) :=
  ⟨fun u v => Subtype.ext (hc.injective
    ((le_antisymm u.2.2 u.2.1).trans (le_antisymm v.2.2 v.2.1).symm))⟩

/-- The character function of a class over a point of the coordinates, at the lifts of the torus
of a splitting over the point. -/
def boxCharacter (hG : ∀ (g : G) x, c (g • x) = c x) (hc : IsEmbedding c) {j m : ℕ}
    (hj : j = 2 * m) (S : τ.TorusSplitting a) {p : κ → ℝ} (hS : c S.point = p)
    (z : τ.BoxK hG j p p) (y : ι → ℝ) : ℂ :=
  haveI := subsingleton_boxSet_self hG hc p
  let S' := S.restrict (T := boxSet hG p p) (show c S.point ∈ Icc p p from ⟨hS.ge, hS.le⟩)
  equivariantK0.character (S'.lift y) ((τ.restrict (boxSet hG p p)).pointEquiv S'.frame hj z :
    equivariantK0 (1 : (τ.restrict (boxSet hG p p)).FrameExtension S'.frame →* (ℂ →ₐ[ℂ] ℂ)))

variable [T2Space X] [LocallyCompactSpace X] [Fintype ι] {a₀ b₀ : κ → ℝ} {γ : (κ → ℝ) → X}
  {Λ : (κ → ℝ) → τ.SplittingClass a}

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Fintype κ] [T2Space X]
  [LocallyCompactSpace X] [Fintype ι] in
/-- A splitting of a field lies over the point of its coordinates. -/
theorem IsSplittingField.coord_point (hΛ : IsSplittingField γ (Icc a₀ b₀) Λ)
    (hγ : ∀ p ∈ Icc a₀ b₀, c (γ p) = p) {p : κ → ℝ} (hp : p ∈ Icc a₀ b₀)
    {S : τ.TorusSplitting a} (hS : S.toClass = Λ p) : c S.point = p := by
  rw [show S.point = γ p from (congrArg SplittingClass.point hS).trans (hΛ.point_eq p hp), hγ p hp]

variable {B : SubMulAction G X} {φ : Matrix (Fin 1) (Fin 1) ℂ →ₙₐ[ℂ] (τ.restrict B).Sections}
  (hφ : (AlgAction.scalarMatrixAction G).IsEquivariant (τ.restrict B).sectionsAction φ)
  (hφc : Continuous φ)

omit [T2Space X] [LocallyCompactSpace X] [Fintype κ] in
/-- The character function of the classes of a line, over a point of the line. -/
theorem boxCharacter_boxSplitHom (hsurj : Surjective a) (hc : IsEmbedding c) {p : κ → ℝ}
    {T : τ.TorusSplitting a} (hT : c T.point = p) (hpB : (boxSet hG p p : Set X) ⊆ B) {v : H}
    (hv : ‖v‖ = 1) {ν : ι → ℤ} (heig : ∀ y, (T.rep y : H →L[ℂ] H) v = (weightExp ν y : ℂ) • v)
    (hval : ∀ M (h : T.frame ∈ τ.frames B), φ M ⟨T.frame, h⟩ = M 0 0 • rankOne ℂ v v) (m : ℕ)
    (u : (AlgAction.scalarMatrixAction G).k0) (y : ι → ℝ) :
    boxCharacter hG hc rfl T hT (τ.boxSplitHom hG hφ hφc hc.continuous hpB
        ((AlgAction.scalarMatrixAction G).k0EquivEuclideanEven m u)) y =
      (weightExp ν y : ℂ) * equivariantK0.character (a y) (AlgAction.scalarClass G
        (u : equivariantK0 (AlgAction.scalarMatrixAction G).unitAction)) :=
  haveI := subsingleton_boxSet_self hG hc p
  character_lift_pointEquiv
    ((τ.isEquivariant_restrictMap hpB (isClosed_boxSet hG hc.continuous _ _)).comp hφ)
    ((τ.continuous_restrictMap hpB (isClosed_boxSet hG hc.continuous _ _)).comp hφc) hsurj
    (T.restrict (T := boxSet hG p p) (show c T.point ∈ Icc p p from ⟨hT.ge, hT.le⟩)) hv heig
    (fun M => hval M (hpB (show c T.point ∈ Icc p p from ⟨hT.ge, hT.le⟩))) m u y

omit [Fintype ι] in
/-- Over a box round a point of the line, all classes are those of the line. -/
theorem exists_boxSplitHom_eq (hc : IsEmbedding c) (hrange : Icc a₀ b₀ ⊆ range c) {l r : κ → ℝ}
    (hla : a₀ ≤ l) (hrb : r ≤ b₀) (hlr : (boxSet hG l r : Set X) ⊆ B) (f : τ.frames B)
    (hl : l ≤ c (τ.proj f.1)) (hr : c (τ.proj f.1) ≤ r)
    (hrank : Module.finrank ℂ (φ 1 f : H →ₗ[ℂ] H).range = 1) {m : ℕ}
    (z : τ.BoxK hG (2 * m) a₀ b₀) :
    ∃ u, (τ.boxRestriction hG hc.continuous).res hla hrb z =
      τ.boxSplitHom hG hφ hφc hc.continuous hlr
        ((AlgAction.scalarMatrixAction G).k0EquivEuclideanEven m u) := by
  classical
  have hp := (boxSet_mono hG hl hr).trans hlr
  obtain ⟨w, hw⟩ := (τ.bijective_boxSplitHom hG hc hφ hφc (j := 2 * m) one_ne_zero f rfl hrank
    hp).2 ((τ.boxRestriction hG hc.continuous).res (hla.trans hl) (hr.trans hrb) z)
  obtain ⟨u, rfl⟩ := ((AlgAction.scalarMatrixAction G).k0EquivEuclideanEven m).surjective w
  refine ⟨u, ((τ.isPointwise_boxRestriction hG hc hrange hla (hl.trans hr) hrb)
    (2 * m) _ hl hr).1 ?_⟩
  rw [(τ.boxRestriction hG hc.continuous).res_res,
    τ.res_boxSplitHom hG hφ hφc hc.continuous hl hr hlr hp]
  exact hw.symm

omit [T2Space X] [LocallyCompactSpace X] [Fintype κ] in
/-- The character function at a point of a box of a class that the line gives over the box. -/
theorem boxCharacter_res_of_line (hsurj : Surjective a) (hc : IsEmbedding c) {l r p : κ → ℝ}
    (hlr : (boxSet hG l r : Set X) ⊆ B) {m : ℕ} {u : (AlgAction.scalarMatrixAction G).k0}
    {z : τ.BoxK hG (2 * m) a₀ b₀} (hla : a₀ ≤ l) (hrb : r ≤ b₀)
    (hz : (τ.boxRestriction hG hc.continuous).res hla hrb z =
      τ.boxSplitHom hG hφ hφc hc.continuous hlr
        ((AlgAction.scalarMatrixAction G).k0EquivEuclideanEven m u))
    (hp : p ∈ Icc l r) {T : τ.TorusSplitting a} (hT : c T.point = p) {v : H} (hv : ‖v‖ = 1)
    {ν : ι → ℤ} (heig : ∀ y, (T.rep y : H →L[ℂ] H) v = (weightExp ν y : ℂ) • v)
    (hval : ∀ M (h : T.frame ∈ τ.frames B), φ M ⟨T.frame, h⟩ = M 0 0 • rankOne ℂ v v)
    (h₁ : a₀ ≤ p) (h₂ : p ≤ b₀) (y : ι → ℝ) :
    boxCharacter hG hc rfl T hT ((τ.boxRestriction hG hc.continuous).res h₁ h₂ z) y =
      (weightExp ν y : ℂ) * equivariantK0.character (a y) (AlgAction.scalarClass G
        (u : equivariantK0 (AlgAction.scalarMatrixAction G).unitAction)) := by
  have hpB := (boxSet_mono hG hp.1 hp.2).trans hlr
  rw [← (τ.boxRestriction hG hc.continuous).res_res hla hrb hp.1 hp.2, hz,
    τ.res_boxSplitHom hG hφ hφc hc.continuous hp.1 hp.2 hlr hpB]
  exact boxCharacter_boxSplitHom hφ hφc hsurj hc hT hpB hv heig hval m u y

omit [T2Space G] [T2Space X] [LocallyCompactSpace X] in
/-- Near a point a field has a line of eigenvectors of one weight over a box of coordinates. -/
theorem IsSplittingField.exists_line (hsurj : Surjective a) (hc : IsEmbedding c)
    (hrange : Icc a₀ b₀ ⊆ range c) (hΛ : IsSplittingField γ (Icc a₀ b₀) Λ)
    (hγ : ∀ p ∈ Icc a₀ b₀, c (γ p) = p) {p₀ : κ → ℝ} (hp₀ : p₀ ∈ Icc a₀ b₀) :
    ∃ (l r : κ → ℝ) (ν : ι → ℤ)
      (φ : Matrix (Fin 1) (Fin 1) ℂ →ₙₐ[ℂ] (τ.restrict (boxSet hG l r)).Sections),
      (AlgAction.scalarMatrixAction G).IsEquivariant
        (τ.restrict (boxSet hG l r)).sectionsAction φ ∧ Continuous φ ∧
      (a₀ ≤ l ∧ p₀ ∈ Icc l r ∧ r ≤ b₀) ∧ Icc l r ∈ 𝓝[Icc a₀ b₀] p₀ ∧
      ∀ p ∈ Icc l r, ∀ T : τ.TorusSplitting a, T.toClass = Λ p → ∃ v : H, ‖v‖ = 1 ∧
        (∀ y, (T.rep y : H →L[ℂ] H) v = (weightExp ν y : ℂ) • v) ∧
        ∀ M (h : T.frame ∈ τ.frames (boxSet hG l r)),
          φ M ⟨T.frame, h⟩ = M 0 0 • rankOne ℂ v v := by
  classical
  obtain ⟨N, S, hN, hS, hSe⟩ := hΛ.exists_family p₀ hp₀
  obtain ⟨M, hM, ν, v, hv, hvM⟩ := hS.exists_eigenvector ⟨p₀, mem_of_mem_nhdsWithin hp₀ hN⟩
  have hMN : Subtype.val '' M ∈ 𝓝[Icc a₀ b₀] p₀ :=
    nhdsWithin_le_of_mem hN (by
      rw [← map_nhds_subtype_val ⟨p₀, mem_of_mem_nhdsWithin hp₀ hN⟩]
      exact image_mem_map hM)
  obtain ⟨l, r, hla, hl, hr, hrb, hlrM, hnhds⟩ := exists_Icc_mem_nhdsWithin hp₀ hMN
  have hsub : Icc l r ⊆ Icc a₀ b₀ := Icc_subset_Icc hla hrb
  have hlrN : ∀ p ∈ Icc l r, ∃ h : p ∈ N, (⟨p, h⟩ : N) ∈ M := fun p hp => by
    obtain ⟨q, hqM, rfl⟩ := hlrM hp
    exact ⟨q.2, hqM⟩
  let q : boxSet hG l r → N := fun x => ⟨c x, (hlrN _ x.2).1⟩
  have hq : Continuous q := (hc.continuous.comp continuous_subtype_val).subtype_mk _
  have hpt : ∀ x : boxSet hG l r, (S (q x)).point = x := fun x =>
    hc.injective (hΛ.coord_point hγ (hsub x.2) (hSe (q x)))
  let SB : boxSet hG l r → (τ.restrict (boxSet hG l r)).TorusSplitting a := fun x =>
    (S (q x)).restrict ((hpt x).symm ▸ x.2)
  have hSB : IsContinuousFamily SB :=
    ⟨(hS.continuous_frame.comp hq).subtype_mk _, fun w =>
      (hS.continuous_rep w).comp ((hq.comp continuous_fst).prodMk continuous_snd)⟩
  have hBc : IsCompact (boxSet hG l r : Set X) := hc.isInducing.isCompact_iff.2 (by
    rw [show c '' (boxSet hG l r : Set X) = Icc l r from
      image_preimage_eq_of_subset (hsub.trans hrange)]
    exact isCompact_Icc)
  have : CompactSpace (boxSet hG l r) := isCompact_iff_compactSpace.1 hBc
  obtain ⟨φ, hφ, hφc, hval⟩ := exists_lineHom hsurj hSB (fun x => Subtype.ext (hpt x))
    (hv.comp_continuous hq fun x => (hlrN _ x.2).2) (fun x => (hvM _ (hlrN _ x.2).2).1)
    (fun x => (hvM _ (hlrN _ x.2).2).2)
  refine ⟨l, r, ν, φ, hφ, hφc, ⟨hla, ⟨hl, hr⟩, hrb⟩, hnhds, fun p hp T hT => ?_⟩
  obtain ⟨x, rfl⟩ := hrange (hsub hp)
  obtain ⟨w, rfl⟩ := TorusSplitting.toClass_eq_iff.1
    (show (S (q ⟨x, hp⟩)).toClass = T.toClass from (hSe _).trans hT.symm)
  have hv' := hvM _ (hlrN _ hp).2
  refine ⟨star (w : H →L[ℂ] H) (v (q ⟨x, hp⟩)),
    by rw [← Unitary.coe_star, Unitary.norm_map, hv'.1], fun y => ?_,
    fun A _ => hval A ⟨x, hp⟩ w⟩
  show (w⁻¹ * (S (q ⟨x, hp⟩)).rep y * w : unitary (H →L[ℂ] H)).1 _ = _
  rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    apply_star_apply, hv'.2, map_smul, ← Unitary.star_eq_inv, Unitary.coe_star]

/-- Near a point the character function does not depend on the point. -/
theorem IsSplittingField.eventually_boxCharacter_res_eq (hsurj : Surjective a) (hc : IsEmbedding c)
    (hrange : Icc a₀ b₀ ⊆ range c) (hΛ : IsSplittingField γ (Icc a₀ b₀) Λ)
    (hγ : ∀ p ∈ Icc a₀ b₀, c (γ p) = p) {j m : ℕ} (hj : j = 2 * m) (z : τ.BoxK hG j a₀ b₀)
    {p₀ : κ → ℝ} (hp₀ : p₀ ∈ Icc a₀ b₀) {S₀ : τ.TorusSplitting a} (hS₀ : S₀.toClass = Λ p₀) :
    ∀ᶠ p in 𝓝[Icc a₀ b₀] p₀, ∀ (hp : p ∈ Icc a₀ b₀) (S : τ.TorusSplitting a)
      (hS : S.toClass = Λ p) (y : ι → ℝ),
      boxCharacter hG hc hj S (hΛ.coord_point hγ hp hS)
          ((τ.boxRestriction hG hc.continuous).res hp.1 hp.2 z) y =
        boxCharacter hG hc hj S₀ (hΛ.coord_point hγ hp₀ hS₀)
          ((τ.boxRestriction hG hc.continuous).res hp₀.1 hp₀.2 z) y := by
  subst hj
  obtain ⟨l, r, ν, φ, hφ, hφc, ⟨hla, hlr, hrb⟩, hnhds, hline⟩ :=
    hΛ.exists_line (hG := hG) hsurj hc hrange hγ hp₀
  obtain ⟨v, hv, heig, hval⟩ := hline p₀ hlr S₀ hS₀
  have hS₀p := hΛ.coord_point hγ hp₀ hS₀
  have hmem : S₀.frame ∈ τ.frames (boxSet hG l r) := show c S₀.point ∈ Icc l r from hS₀p ▸ hlr
  obtain ⟨u, hu⟩ := exists_boxSplitHom_eq hφ hφc hc hrange hla hrb subset_rfl ⟨S₀.frame, hmem⟩
    (hlr.1.trans hS₀p.ge) (hS₀p.le.trans hlr.2) (by
      rw [show φ 1 ⟨S₀.frame, hmem⟩ = rankOne ℂ v v by simpa using hval 1 hmem]
      exact finrank_range_rankOne_self hv) z
  filter_upwards [hnhds] with p hpl hp T hT y
  obtain ⟨v', hv', heig', hval'⟩ := hline p hpl T hT
  rw [boxCharacter_res_of_line hφ hφc hsurj hc subset_rfl hla hrb hu hpl
      (hΛ.coord_point hγ hp hT) hv' heig' hval' hp.1 hp.2 y,
    boxCharacter_res_of_line hφ hφc hsurj hc subset_rfl hla hrb hu hlr
      hS₀p hv heig hval hp₀.1 hp₀.2 y]

/-- **Along a field the character function of a class is the same at all points of the box.** -/
theorem IsSplittingField.boxCharacter_res_eq (hsurj : Surjective a) (hc : IsEmbedding c)
    (hrange : Icc a₀ b₀ ⊆ range c) (hΛ : IsSplittingField γ (Icc a₀ b₀) Λ)
    (hγ : ∀ p ∈ Icc a₀ b₀, c (γ p) = p) {j m : ℕ} (hj : j = 2 * m) (z : τ.BoxK hG j a₀ b₀)
    {p p' : κ → ℝ} (hp : p ∈ Icc a₀ b₀) (hp' : p' ∈ Icc a₀ b₀) {S S' : τ.TorusSplitting a}
    (hS : S.toClass = Λ p) (hS' : S'.toClass = Λ p') (y : ι → ℝ) :
    boxCharacter hG hc hj S (hΛ.coord_point hγ hp hS)
        ((τ.boxRestriction hG hc.continuous).res hp.1 hp.2 z) y =
      boxCharacter hG hc hj S' (hΛ.coord_point hγ hp' hS')
        ((τ.boxRestriction hG hc.continuous).res hp'.1 hp'.2 z) y := by
  choose R hR using fun q : Icc a₀ b₀ => (Λ q).exists_toClass_eq
  let f : Icc a₀ b₀ → ℂ := fun q => boxCharacter hG hc hj (R q) (hΛ.coord_point hγ q.2 (hR q))
    ((τ.boxRestriction hG hc.continuous).res q.2.1 q.2.2 z) y
  have hlc : IsLocallyConstant f := IsLocallyConstant.iff_eventually_eq _ |>.2 fun q => by
    have h := hΛ.eventually_boxCharacter_res_eq hsurj hc hrange hγ hj z q.2 (hR q)
    rw [← map_nhds_subtype_val, eventually_map] at h
    filter_upwards [h] with q' hq'
    exact hq' q'.2 _ (hR q') y
  have : PreconnectedSpace (Icc a₀ b₀) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_Icc a₀ b₀).isPreconnected
  have hev : ∀ {q : κ → ℝ} (hq : q ∈ Icc a₀ b₀) {T : τ.TorusSplitting a} (hT : T.toClass = Λ q),
      boxCharacter hG hc hj T (hΛ.coord_point hγ hq hT)
        ((τ.boxRestriction hG hc.continuous).res hq.1 hq.2 z) y = f ⟨q, hq⟩ := fun {q} hq {T} hT =>
    (hΛ.eventually_boxCharacter_res_eq hsurj hc hrange hγ hj z hq (hR ⟨q, hq⟩)).self_of_nhdsWithin
      hq hq T hT y
  rw [hev hp hS, hev hp' hS', hlc.apply_eq_of_preconnectedSpace ⟨p, hp⟩ ⟨p', hp'⟩]

end CompactOperatorBundle

end KTheory
