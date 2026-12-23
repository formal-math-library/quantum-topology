/-
Extending an isotopy over collars.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.Assembly
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.DomainImage
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.Order.ProjIcc

/-!
# Extending an isotopy over collars

A compact surface is cut along finitely many collars in its interior.  An isotopy of what is left,
which ends at the identity, keeps the rims of the collars, by invariance of domain.  So it extends
over the collars: at height `r` below the middle turn by the lower rim at the time scaled down by
`1 - 2 r`, above the middle by the upper rim.  The extension keeps the level circles.

## Main results

* `FurtherTheorems.FibredClass.IsCollarFamily.mem_rim_iff`: the rims are kept.
* `FurtherTheorems.FibredClass.IsCollarFamily.exists_extension`: the extension.
-/

open Set Function Topology unitInterval
open Homeomorph (IsotopicThrough)
open TopManifold (IsTopologicalManifold)

namespace FurtherTheorems.FibredClass

variable {S J : Type*} [TopologicalSpace S] {κ : J → I × Circle → S} {Q : Set S}

/-- Off the open collars lie only their rims. -/
theorem IsCollarFamily.apply_mem_compl_iff (hκ : IsCollarFamily κ)
    (hQ : Q = (⋃ j, κ j '' (Ioo 0 1 ×ˢ univ))ᶜ) {j : J} {r : I} {z : Circle} :
    κ j (r, z) ∈ Q ↔ r ∈ ({0, 1} : Set I) := by
  rw [hQ, mem_compl_iff, mem_iUnion, not_exists]
  constructor
  · intro h
    by_contra hr
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hr
    exact h j ⟨(r, z), ⟨⟨lt_of_le_of_ne' bot_le hr.1, lt_of_le_of_ne le_top hr.2⟩, trivial⟩, rfl⟩
  · rintro hr i ⟨⟨r', z'⟩, ⟨hr', -⟩, h⟩
    obtain ⟨-, h'⟩ := Prod.mk.inj (@hκ.injective (i, (r', z')) (j, (r, z)) h)
    obtain ⟨rfl, -⟩ := Prod.mk.inj h'
    rcases hr with rfl | rfl
    exacts [hr'.1.false, hr'.2.false]

/-- An isotopy off finitely many collars that keeps their rims extends over them. -/
theorem IsCollarFamily.exists_extension_of_mem_rim_iff [CompactSpace S] [T2Space S] [Finite J]
    (hκ : IsCollarFamily κ) (hQ : Q = (⋃ j, κ j '' (Ioo 0 1 ×ˢ univ))ᶜ) {e : I → Q ≃ₜ Q}
    (he : Continuous fun p : I × Q => e p.1 p.2) (he0 : ∀ x, e 0 x = x)
    (hrim : ∀ j, ∀ r ∈ ({0, 1} : Set I), ∀ s x, (e s x : S) ∈ κ j '' ({r} ×ˢ univ) ↔
      (x : S) ∈ κ j '' ({r} ×ˢ univ)) :
    ∃ E : I → S ≃ₜ S, (Continuous fun p : I × S => E p.1 p.2) ∧ (∀ x, E 0 x = x) ∧
      (∀ s (x : Q), E s x = e s x) ∧ ∀ s, E s ∈ levelPreserving κ := by
  classical
  have hki : ∀ j {p q}, κ j p = κ j q → p = q := fun j p q h =>
    (hκ.isClosedEmbedding j).injective h
  have hmemQ : ∀ j r z, κ j (r, z) ∈ Q ↔ r ∈ ({0, 1} : Set I) := fun j r z =>
    hκ.apply_mem_compl_iff hQ
  have hnotQ : ∀ x, x ∉ Q → ∃ j r z, κ j (r, z) = x ∧ r ∉ ({0, 1} : Set I) := by
    intro x hx
    have hx' := hx
    rw [hQ, notMem_compl_iff, mem_iUnion] at hx
    obtain ⟨j, ⟨r, z⟩, -, rfl⟩ := hx
    exact ⟨j, r, z, rfl, fun h => hx' ((hmemQ j r z).2 h)⟩
  -- the isotopy turns every rim
  have hex : ∀ (j : J) (r s : I) (z : Circle), ∃ z', r ∈ ({0, 1} : Set I) →
      ∀ h : κ j (r, z) ∈ Q, (e s ⟨_, h⟩ : S) = κ j (r, z') := by
    intro j r s z
    by_cases hr : r ∈ ({0, 1} : Set I)
    · obtain ⟨⟨_, w⟩, ⟨rfl, -⟩, h⟩ := (hrim j r hr s ⟨κ j (r, z), (hmemQ j r z).2 hr⟩).2
        ⟨(r, z), ⟨rfl, trivial⟩, rfl⟩
      exact ⟨w, fun _ _ => h.symm⟩
    · exact ⟨z, fun h => absurd h hr⟩
  choose ρ hρ using hex
  have hρc : ∀ j r, r ∈ ({0, 1} : Set I) → Continuous fun p : I × Circle => ρ j r p.1 p.2 := by
    intro j r hr
    have h : Continuous fun p : I × Circle => κ j (r, ρ j r p.1 p.2) :=
      (continuous_subtype_val.comp (he.comp (continuous_fst.prodMk (((hκ.continuous j).comp
        (continuous_const.prodMk continuous_snd)).subtype_mk fun p => (hmemQ j r p.2).2 hr)))).congr
        fun p => hρ j r p.1 p.2 hr _
    exact continuous_snd.comp ((hκ.isClosedEmbedding j).isEmbedding.continuous_iff.2 h)
  have hρ0 : ∀ j r z, r ∈ ({0, 1} : Set I) → ρ j r 0 z = z := fun j r z hr => by
    have h := hρ j r 0 z hr ((hmemQ j r z).2 hr)
    rw [he0] at h
    exact (congrArg Prod.snd (hki j h)).symm
  have hρb : ∀ j r s, r ∈ ({0, 1} : Set I) → Bijective (ρ j r s) := by
    intro j r s hr
    refine ⟨fun z z' h => ?_, fun z => ?_⟩
    · have h1 := (hρ j r s z hr ((hmemQ j r z).2 hr)).trans
        ((congrArg (fun w => κ j (r, w)) h).trans (hρ j r s z' hr ((hmemQ j r z').2 hr)).symm)
      exact congrArg Prod.snd (hki j (congrArg Subtype.val ((e s).injective (Subtype.ext h1))))
    · let y : Q := ⟨κ j (r, z), (hmemQ j r z).2 hr⟩
      obtain ⟨⟨r', z'⟩, ⟨hr', -⟩, h⟩ := (hrim j r hr s ((e s).symm y)).1 (by
        rw [(e s).apply_symm_apply]
        exact ⟨(r, z), ⟨rfl, trivial⟩, rfl⟩)
      obtain rfl : r = r' := hr'.symm
      have h1 := hρ j r s z' hr ((hmemQ j r z').2 hr)
      rw [show (⟨κ j (r, z'), (hmemQ j r z').2 hr⟩ : Q) = (e s).symm y from Subtype.ext h,
        (e s).apply_symm_apply] at h1
      exact ⟨z', (congrArg Prod.snd (hki j h1)).symm⟩
  -- the turning of the collars
  let m : ℝ → I := projIcc 0 1 zero_le_one
  have hm : Continuous m := continuous_projIcc
  let F : J → I → I → Circle → Circle := fun j s r z =>
    ρ j 1 (s * m (2 * r - 1)) (ρ j 0 (s * m (1 - 2 * r)) z)
  have h0 : (0 : I) ∈ ({0, 1} : Set I) := .inl rfl
  have h1 : (1 : I) ∈ ({0, 1} : Set I) := .inr rfl
  have hFc : ∀ j, Continuous fun p : I × I × Circle => F j p.1 p.2.1 p.2.2 := fun j =>
    (hρc j 1 h1).comp (((continuous_fst.mul (hm.comp (by fun_prop)))).prodMk
      ((hρc j 0 h0).comp ((continuous_fst.mul (hm.comp (by fun_prop))).prodMk (by fun_prop))))
  have hFb : ∀ j s r, Bijective (F j s r) := fun j s r => (hρb j 1 _ h1).comp (hρb j 0 _ h0)
  have hF0 : ∀ j r z, F j 0 r z = z := fun j r z => by
    simp only [F, zero_mul, hρ0 j _ _ h0, hρ0 j _ _ h1]
  have hFr : ∀ j s r z, r ∈ ({0, 1} : Set I) → F j s r z = ρ j r s z := by
    rintro j s r z (rfl | rfl)
    · have e1 : m (2 * ((0 : I) : ℝ) - 1) = 0 := projIcc_of_le_left _ (by norm_num)
      have e2 : m (1 - 2 * ((0 : I) : ℝ)) = 1 := projIcc_of_right_le _ (by norm_num)
      simp only [F, e1, e2, mul_zero, mul_one, hρ0 j _ _ h1]
    · have e1 : m (2 * ((1 : I) : ℝ) - 1) = 1 := projIcc_of_right_le _ (by norm_num)
      have e2 : m (1 - 2 * ((1 : I) : ℝ)) = 0 := projIcc_of_le_left _ (by norm_num)
      simp only [F, e1, e2, mul_zero, mul_one, hρ0 j _ _ h0]
  -- the extension
  let g : I → S → S := fun s => extend (fun z : J × (I × Circle) => κ z.1 z.2)
    (fun p => κ p.1 (p.2.1, F p.1 s p.2.1 p.2.2)) fun x => if h : x ∈ Q then e s ⟨x, h⟩ else x
  have hgK : ∀ s j r z, g s (κ j (r, z)) = κ j (r, F j s r z) := fun s j r z =>
    hκ.injective.extend_apply _ _ (j, (r, z))
  have hgQ : ∀ s (x : Q), g s x = e s x := by
    rintro s ⟨x, hx⟩
    by_cases h : ∃ p : J × (I × Circle), κ p.1 p.2 = x
    · obtain ⟨⟨j, r, z⟩, rfl⟩ := h
      have hr := (hmemQ j r z).1 hx
      exact (hgK s j r z).trans (by rw [hFr j s r z hr]; exact (hρ j r s z hr hx).symm)
    · exact (extend_apply' _ _ _ h).trans (dif_pos hx)
  have hgb : ∀ s, Bijective (g s) := by
    intro s
    have hnot : ∀ x, x ∉ Q → g s x ∉ Q := fun x hx => by
      obtain ⟨j, r, z, rfl, hr⟩ := hnotQ x hx
      rw [hgK]
      exact fun h => hr ((hmemQ j r _).1 h)
    have hin : ∀ x, x ∈ Q → g s x ∈ Q := fun x hx => (hgQ s ⟨x, hx⟩).symm ▸ (e s ⟨x, hx⟩).2
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · by_cases hx : x ∈ Q
      · have hy : y ∈ Q := by_contra fun hy => hnot y hy (hxy ▸ hin x hx)
        have h := (hgQ s ⟨x, hx⟩).symm.trans (hxy.trans (hgQ s ⟨y, hy⟩))
        exact congrArg Subtype.val ((e s).injective (Subtype.ext h))
      · have hy : y ∉ Q := fun hy => hnot x hx (hxy ▸ hin y hy)
        obtain ⟨j, r, z, rfl, -⟩ := hnotQ x hx
        obtain ⟨i, r', z', rfl, -⟩ := hnotQ y hy
        rw [hgK, hgK] at hxy
        obtain ⟨rfl, h2⟩ := Prod.mk.inj (@hκ.injective (j, (r, _)) (i, (r', _)) hxy)
        obtain ⟨rfl, h3⟩ := Prod.mk.inj h2
        rw [(hFb j s r).1 h3]
    · by_cases hy : y ∈ Q
      · exact ⟨(e s).symm ⟨y, hy⟩, by rw [hgQ, (e s).apply_symm_apply]⟩
      · obtain ⟨j, r, z, rfl, -⟩ := hnotQ y hy
        obtain ⟨z', rfl⟩ := (hFb j s r).2 z
        exact ⟨κ j (r, z'), hgK s j r z'⟩
  have hgc : Continuous fun p : I × S => g p.1 p.2 := by
    have : CompactSpace Q := isCompact_iff_compactSpace.1 <| IsClosed.isCompact <| by
      rw [hQ]
      exact (isOpen_iUnion hκ.isOpen).isClosed_compl
    let Φ : (I × Q) ⊕ (Σ _ : J, I × I × Circle) → I × S :=
      Sum.elim (fun p => (p.1, p.2)) fun p => (p.2.1, κ p.1 p.2.2)
    have hΦ : Continuous Φ := continuous_sum_dom.2
      ⟨continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd), continuous_sigma fun j =>
        continuous_fst.prodMk ((hκ.continuous j).comp continuous_snd)⟩
    have hΦs : Surjective Φ := by
      rintro ⟨s, x⟩
      by_cases hx : x ∈ Q
      · exact ⟨.inl (s, ⟨x, hx⟩), rfl⟩
      · obtain ⟨j, r, z, rfl, -⟩ := hnotQ x hx
        exact ⟨.inr ⟨j, s, r, z⟩, rfl⟩
    refine (IsQuotientMap.of_surjective_continuous hΦs hΦ).continuous_iff.2
      (continuous_sum_dom.2 ⟨?_, continuous_sigma fun j => ?_⟩)
    · exact (continuous_subtype_val.comp he).congr fun p => (hgQ p.1 p.2).symm
    · exact ((hκ.continuous j).comp ((continuous_fst.comp continuous_snd).prodMk (hFc j))).congr
        fun p => (hgK p.1 j p.2.1 p.2.2).symm
  let E : I → S ≃ₜ S := fun s => Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (g s) (hgb s)) (hgc.comp (continuous_const.prodMk continuous_id))
  have hE : ∀ s x, E s x = g s x := fun s x => rfl
  refine ⟨E, hgc, fun x => ?_, hgQ, fun s j r => subset_antisymm ?_ ?_⟩
  · rw [hE]
    by_cases hx : x ∈ Q
    · exact (hgQ 0 ⟨x, hx⟩).trans (by rw [he0])
    · obtain ⟨j, r, z, rfl, -⟩ := hnotQ x hx
      rw [hgK, hF0]
  · rintro _ ⟨_, ⟨⟨r', z⟩, ⟨hr, -⟩, rfl⟩, rfl⟩
    exact ⟨(r', F j s r' z), ⟨hr, trivial⟩, (hgK s j r' z).symm⟩
  · rintro _ ⟨⟨r', z⟩, ⟨hr, -⟩, rfl⟩
    obtain ⟨z', rfl⟩ := (hFb j s r').2 z
    exact ⟨_, ⟨(r', z'), ⟨hr, trivial⟩, rfl⟩, hgK s j r' z'⟩

/-- A continuous injective map of a subset of a manifold to itself keeps the points of the interior
of the subset that have charts in `ℝⁿ`. -/
theorem mem_interior_and_exists_chart {n : ℕ} (hS : IsTopologicalManifold n S) {e : Q → Q}
    (he : Continuous e) (hi : Injective e) {x : Q} (hx : (x : S) ∈ interior Q)
    (hc : ∃ ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin n)), (x : S) ∈ ψ.source) :
    (e x : S) ∈ interior Q ∧
      ∃ ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin n)), (e x : S) ∈ ψ.source := by
  classical
  obtain ⟨ψ, hψ⟩ := hc
  let U := ψ.target ∩ ψ.symm ⁻¹' interior Q
  have hU : ∀ v ∈ U, ψ.symm v ∈ Q := fun v hv => interior_subset hv.2
  let f : EuclideanSpace ℝ (Fin n) → S := fun v => if h : ψ.symm v ∈ Q then e ⟨_, h⟩ else x
  have hf : ∀ v (hv : v ∈ U), f v = e ⟨_, hU v hv⟩ := fun v hv => dif_pos (hU v hv)
  obtain ⟨h1, h2⟩ := TopManifold.isOpen_image_and_exists_chart_of_injOn hS
    (ψ.isOpen_inter_preimage_symm isOpen_interior) (f := f) (by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp (he.comp ((continuousOn_iff_continuous_domRestrict.1
        (ψ.continuousOn_symm.mono inter_subset_left)).subtype_mk fun v => hU v v.2))).congr
        fun v => (hf v v.2).symm) fun v hv w hw h => by
      rw [hf v hv, hf w hw] at h
      exact ψ.symm.injOn hv.1 hw.1 (congrArg Subtype.val (hi (Subtype.ext h)))
  have hm : (e x : S) ∈ f '' U := by
    have hxU : ψ x ∈ U := ⟨ψ.map_source hψ, by rwa [mem_preimage, ψ.left_inv hψ]⟩
    refine ⟨ψ x, hxU, (hf _ hxU).trans (congrArg (fun y => (e y : S)) (Subtype.ext ?_))⟩
    exact ψ.left_inv hψ
  refine ⟨interior_maximal ?_ h1 hm, h2 _ hm⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hf v hv ▸ (e _).2

/-- **An isotopy off collars in the interior of a surface keeps every rim**, if it starts at the
identity. -/
theorem IsCollarFamily.mem_rim_iff [Finite J] (hS : IsTopologicalManifold 2 S)
    (hκ : IsCollarFamily κ) (hint : ∀ j z, κ j z ∉ TopManifold.boundary 2 S)
    (hQ : Q = (⋃ j, κ j '' (Ioo 0 1 ×ˢ univ))ᶜ) {e : I → Q ≃ₜ Q}
    (he : Continuous fun p : I × Q => e p.1 p.2) (he0 : ∀ x, e 0 x = x) (j : J) {r : I}
    (hr : r ∈ ({0, 1} : Set I)) (s : I) (x : Q) :
    (e s x : S) ∈ κ j '' ({r} ×ˢ univ) ↔ (x : S) ∈ κ j '' ({r} ×ˢ univ) := by
  have := hS.2.1
  let D : Set Q := {y | (y : S) ∈ interior Q ∧
    ∃ ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), (y : S) ∈ ψ.source}
  have hD : ∀ (t : I) (y : Q), e t y ∈ D ↔ y ∈ D := fun t y => by
    refine ⟨fun h => ?_, fun h =>
      mem_interior_and_exists_chart hS (e t).continuous (e t).injective h.1 h.2⟩
    have h1 : (e t).symm (e t y) ∈ D :=
      mem_interior_and_exists_chart hS (e t).symm.continuous (e t).symm.injective h.1 h.2
    rwa [(e t).symm_apply_apply] at h1
  -- the rim, and the other rims with the boundary of the surface
  let v : Set S := (⋃ i, κ i '' ({r' | r' ∈ ({0, 1} : Set I) ∧ (i = j → r' ≠ r)} ×ˢ univ)) ∪
    (⋃ ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), ψ.source)ᶜ
  have hu : IsClosed (κ j '' ({r} ×ˢ univ)) :=
    ((isCompact_singleton.prod isCompact_univ).image (hκ.continuous j)).isClosed
  have hv : IsClosed v := (isClosed_iUnion_of_finite fun i =>
    ((((toFinite {0, 1}).subset fun _ h => h.1).isCompact.prod isCompact_univ).image
      (hκ.continuous i)).isClosed).union (isOpen_iUnion fun ψ => ψ.open_source).isClosed_compl
  have huv : ∀ y ∈ κ j '' ({r} ×ˢ univ), y ∉ v := by
    rintro _ ⟨⟨r', w⟩, ⟨hr', -⟩, rfl⟩ (hy | hy)
    · obtain ⟨i, ⟨r'', w'⟩, ⟨⟨-, h1⟩, -⟩, h⟩ := mem_iUnion.1 hy
      obtain ⟨h2, h3⟩ := Prod.mk.inj (@hκ.injective (i, (r'', w')) (j, (r', w)) h)
      exact h1 h2 ((Prod.mk.inj h3).1.trans hr')
    · exact hy (mem_iUnion.2 ((hS.2.2 _).resolve_right fun ⟨_, Φ, h1, h2⟩ => hint j _ ⟨Φ, h1, h2⟩))
  have hrim : ∀ y : Q, (y : S) ∈ κ j '' ({r} ×ˢ univ) → y ∉ D := by
    rintro ⟨_, hyQ⟩ ⟨⟨r', w⟩, -, rfl⟩ ⟨hy, -⟩
    have hκ' := hκ.continuous j
    have hcl : r' ∈ closure (Ioo (0 : I) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨bot_le, le_top⟩
    obtain ⟨t, ht, htI⟩ := mem_closure_iff.1 hcl ((fun t => κ j (t, w)) ⁻¹' interior Q)
      (isOpen_interior.preimage (by fun_prop)) hy
    rcases (hκ.apply_mem_compl_iff hQ).1 (interior_subset ht) with rfl | rfl
    exacts [htI.1.false, htI.2.false]
  have hcov : ∀ y : Q, y ∉ D → (y : S) ∈ κ j '' ({r} ×ˢ univ) ∪ v := by
    intro y hy
    by_cases hψ : ∃ ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), (y : S) ∈ ψ.source
    swap
    · exact .inr (.inr fun h => hψ (mem_iUnion.1 h))
    have h1 : closure Qᶜ ⊆ ⋃ i, range (κ i) := closure_minimal
      (by rw [hQ, compl_compl]; exact iUnion_mono fun i => image_subset_range _ _)
      (isClosed_iUnion_of_finite fun i => (isCompact_range (hκ.continuous i)).isClosed)
    obtain ⟨i, ⟨r', w⟩, h⟩ := mem_iUnion.1 (h1 (by
      rw [closure_compl]
      exact fun h => hy ⟨h, hψ⟩))
    have hr' := (hκ.apply_mem_compl_iff hQ).1 (h.symm ▸ y.2)
    by_cases hi : i = j ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := hi
      exact .inl ⟨(r', w), ⟨rfl, trivial⟩, h⟩
    · exact .inr (.inl (mem_iUnion.2
        ⟨i, (r', w), ⟨⟨hr', fun h1 h2 => hi ⟨h1, h2⟩⟩, trivial⟩, h⟩))
  -- a point of the rim moves in the rim
  have key : ∀ t t', (e t x : S) ∈ κ j '' ({r} ×ˢ univ) → (e t' x : S) ∈ κ j '' ({r} ×ˢ univ) := by
    intro t t' ht
    have hx : x ∉ D := fun h => hrim _ ht ((hD t x).2 h)
    refine ((isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range
      (continuous_subtype_val.comp (he.comp (continuous_id.prodMk continuous_const)))) _ _ hu hv
      ?_ ?_).resolve_right fun h => huv _ ht (h ⟨t, rfl⟩)) ⟨t', rfl⟩
    · rintro _ ⟨t, rfl⟩
      exact hcov _ fun h => hx ((hD t x).1 h)
    · exact eq_empty_of_forall_notMem fun y h => huv y h.2.1 h.2.2
  exact ⟨fun h => he0 x ▸ key s 0 h, fun h => key 0 s (by rwa [he0])⟩

/-- **An isotopy off collars in the interior of a compact surface extends over them** and keeps
their level circles. -/
theorem IsCollarFamily.exists_extension [CompactSpace S] [Finite J] (hS : IsTopologicalManifold 2 S)
    (hκ : IsCollarFamily κ) (hint : ∀ j z, κ j z ∉ TopManifold.boundary 2 S)
    (hQ : Q = (⋃ j, κ j '' (Ioo 0 1 ×ˢ univ))ᶜ) {e : Q ≃ₜ Q} (he : IsotopicThrough ⊤ e 1) :
    ∃ E : S ≃ₜ S, IsotopicThrough (levelPreserving κ) E 1 ∧ ∀ x : Q, E x = e x := by
  have := hS.2.1
  obtain ⟨F, hF0, hF1, hF⟩ := Homeomorph.isotopicThrough_iff.1 he.symm
  choose f _ hf using hF
  have hfc : Continuous fun p : I × Q => f p.1 p.2 := F.continuous.congr fun p => (hf p.1 p.2).symm
  have hf0 : ∀ x, f 0 x = x := fun x => (hf 0 x).trans (hF0 x)
  obtain ⟨E, hE, hE0, hEQ, hEκ⟩ := hκ.exists_extension_of_mem_rim_iff hQ hfc hf0
    fun j r hr s x => hκ.mem_rim_iff hS hint hQ hfc hf0 j hr s x
  refine ⟨E 1, .symm (Homeomorph.isotopicThrough_iff.2 ⟨⟨_, hE⟩, hE0, fun x => rfl,
    fun t => ⟨E t, hEκ t, fun x => rfl⟩⟩), fun x => ?_⟩
  rw [hEQ, hf, hF1]

end FurtherTheorems.FibredClass
