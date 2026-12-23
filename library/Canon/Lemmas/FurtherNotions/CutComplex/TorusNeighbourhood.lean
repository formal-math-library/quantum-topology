/-
Holed tori round curves of a closed surface.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.HumphriesChain
import Canon.Lemmas.FurtherNotions.CutComplex.OpenedSurface
import Canon.Lemmas.FurtherNotions.CutComplex.SmallCircles
import Canon.Lemmas.Surface.ArcPlane
import Canon.Lemmas.Surface.DualCurveComplement
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Surface.Puncture

/-!
# Holed tori round curves

In the surface opened along a curve `e` the curves that cross `e` once are arcs with common ends.  A
neighbourhood of genus zero of these arcs is a holed torus in the surface itself.

## Main definitions

* `FurtherNotions.CutComplex.reopen j N`: the part of the surface that a part `N` of the opened surface
  comes from.

## Main results

* `FurtherNotions.CutComplex.exists_oneHoledTorus`: round two curves that cross once.
* `FurtherNotions.CutComplex.exists_twoHoledTorus`: round two disjoint curves and one that crosses both.
-/

open Set Topology Surface Function

noncomputable section

namespace FurtherNotions.CutComplex

universe u

/-- Two embeddings with the same range have homeomorphic domains. -/
theorem nonempty_homeomorph_of_range_eq {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Z} {g : Y → Z} (hf : IsEmbedding f) (hg : IsEmbedding g)
    (h : range f = range g) : Nonempty (X ≃ₜ Y) :=
  ⟨hf.toHomeomorph.trans ((Homeomorph.setCongr h).trans hg.toHomeomorph.symm)⟩

/-- Cutting a surface along a curve that does not separate it lowers the genus by one and makes two
more ends. -/
theorem exists_isOfType_compl_curve {V : Type*} [TopologicalSpace V] {a b : ℕ}
    (hV : IsOfType V a 0 b) {e : Set V} (he : IsSimpleClosedCurve e) (hconn : IsConnected eᶜ) :
    ∃ h, h + 1 = a ∧ IsOfType ↥eᶜ h 0 (b + 2) := by
  classical
  obtain ⟨D, P, -, -, -, rfl, ⟨k⟩⟩ := hV
  let f : V → standard a := fun x => k x
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp k.isEmbedding
  have hfr : range f = (P : Set (standard a))ᶜ := by
    rw [show f = Subtype.val ∘ k from rfl, k.surjective.range_comp, Subtype.range_val]
    simp
  have hM := isOfType_of_homeomorph_standard (Homeomorph.refl (standard a))
  have := hM.t2Space
  have hpl : ∀ x : standard a, IsPlanarAt x := StandardModel.exists_chart a
  have hfe : f '' eᶜ = (f '' e)ᶜ ∩ (P : Set (standard a))ᶜ := by
    rw [← hfr, image_compl_eq_range_sdiff_image hf.injective, sdiff_eq, inter_comm]
  have hcl : IsClosed (f '' e) := by
    obtain ⟨γ, hγ, hr⟩ := he.image hf
    exact hr ▸ (isCompact_range hγ.continuous).isClosed
  have hconn' : IsConnected (⋃ _ : Unit, f '' e)ᶜ := by
    rw [iUnion_const]
    refine (hconn.image f hf.continuous.continuousOn).subset_closure (hfe ▸ inter_subset_left) ?_
    rw [hfe]
    exact (PunctureExtension.dense_compl_of_charts (by rw [← Module.finrank_eq_rank]; simp)
      P.finite_toSet fun x _ => hpl x).open_subset_closure_inter hcl.isOpen_compl
  obtain ⟨h, hh, ht⟩ := FurtherTheory.CutPieces.exists_isOfType_compl hM
    (fun _ : Unit => he.image hf) Subsingleton.pairwise hconn'
  refine ⟨h, by simpa using hh, ?_⟩
  have hP : ∀ x ∈ P, x ∈ (⋃ _ : Unit, f '' e)ᶜ := by
    rw [iUnion_const]
    rintro x hx ⟨y, -, rfl⟩
    exact hfr.le (mem_range_self y) hx
  have h1 := ht.compl_finset (P.subtype (· ∈ (⋃ _ : Unit, f '' e)ᶜ))
  rw [Finset.card_subtype, Finset.filter_true_of_mem hP, Nat.card_unique, mul_one,
    add_comm] at h1
  obtain ⟨k'⟩ := nonempty_homeomorph_of_range_eq (X := ↥eᶜ)
    (Y := {x : ↥(⋃ _ : Unit, f '' e)ᶜ // x ∉ P.subtype (· ∈ (⋃ _ : Unit, f '' e)ᶜ)})
    (hf.comp IsEmbedding.subtypeVal) (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal) (by
      rw [range_comp, Subtype.range_val, hfe]
      ext x
      simp [and_comm])
  exact h1.of_homeomorph k'.symm

/-- A piece of a closed surface that is bounded by disjoint curves is of finite type. -/
theorem exists_isOfType_of_frontier {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : IsOfType S g 0 0) {ι : Type*} [Finite ι] {w : ι → Set S}
    (hw : ∀ i, IsSimpleClosedCurve (w i)) (hwd : Pairwise (Disjoint on w)) {U : Set S}
    (hU : IsOpen U) (hUc : IsConnected U) (hf : frontier U = ⋃ i, w i) :
    ∃ a b, IsOfType ↥U a 0 b := by
  obtain ⟨A, hA, hAd, hAw⟩ := FurtherTheory.CutPieces.exists_annuli hS hw hwd
  obtain ⟨J, _, K, a, b, hK, hKd, hKu, hKt, -, -⟩ :=
    FurtherTheory.CutPieces.exists_pieces hS hA hAd
  simp only [hAw, ← hf] at hKu
  have hUf : Disjoint U (frontier U) := by
    rw [hU.frontier_eq]
    exact disjoint_sdiff_right
  obtain ⟨j, hj⟩ := FurtherTheory.CutPieces.exists_subset_of_isPreconnected hK hKd hUc
    (hKu ▸ subset_compl_iff_disjoint_right.2 hUf)
  have hKj : K j = U := by
    have := (hKt j).connectedSpace
    have h1 : Disjoint (frontier U) (K j) :=
      disjoint_left.2 fun z hz hzj => hKu.le (mem_iUnion.2 ⟨j, hzj⟩) hz
    obtain ⟨x, hx⟩ := hUc.nonempty
    have h2 := (isClopen_preimage_val hU h1).eq_univ ⟨⟨x, hj hx⟩, hx⟩
    exact subset_antisymm (fun y hy => (h2.ge (mem_univ (⟨y, hy⟩ : K j)) : y ∈ U)) hj
  exact ⟨_, _, hKj ▸ hKt j⟩

/-- Two types of one surface without boundary agree. -/
theorem isOfType_unique {V : Type*} [TopologicalSpace V] {a b a' b' : ℕ} (h : IsOfType V a 0 b)
    (h' : IsOfType V a' 0 b') : a = a' ∧ b = b' := by
  have h1 := h.genus_unique h'
  have h2 := h.eulerCharacteristic_eq_of_punctured.symm.trans h'.eulerCharacteristic_eq_of_punctured
  omega

section Reopen

variable {S : Type*} {e : Set S} {T : Type*} {j : ↥eᶜ → T} {p q : T} {N : Set T}

/-- The curve `e` together with the points outside it that `j` maps to `N`. -/
def reopen (j : ↥eᶜ → T) (N : Set T) : Set S := (Subtype.val '' (j ⁻¹' Nᶜ))ᶜ

theorem preimage_reopen : Subtype.val ⁻¹' reopen j N = j ⁻¹' N := by
  rw [reopen, preimage_compl, preimage_image_eq _ Subtype.val_injective, preimage_compl,
    compl_compl]

theorem subset_reopen : e ⊆ reopen j N := by
  rintro x hx ⟨y, -, rfl⟩
  exact y.2 hx

variable [TopologicalSpace S] [TopologicalSpace T]

theorem isOpen_reopen [T2Space S] [CompactSpace T] (hj : IsEmbedding j) (hN : IsOpen N)
    (hcov : (range j)ᶜ ⊆ N) : IsOpen (reopen j N) :=
  (((hj.isInducing.isCompact_preimage_iff (compl_subset_comm.1 hcov)).2
    hN.isClosed_compl.isCompact).image continuous_subtype_val).isClosed.isOpen_compl

theorem frontier_reopen [T2Space S] [CompactSpace T] (he : IsClosed e) (hj : IsOpenEmbedding j)
    (hN : IsOpen N) (hcov : (range j)ᶜ ⊆ N) :
    frontier (reopen j N) = Subtype.val '' (j ⁻¹' frontier N) := by
  have h1 : frontier (reopen j N) ⊆ range (Subtype.val : ↥eᶜ → S) := by
    rw [(isOpen_reopen hj.isEmbedding hN hcov).frontier_eq, Subtype.range_val]
    exact fun x hx hxe => hx.2 (subset_reopen hxe)
  rw [← image_preimage_eq_of_subset h1,
    he.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val, preimage_reopen,
    hj.isOpenMap.preimage_frontier_eq_frontier_preimage hj.continuous]

/-- **A handle.** Let a surface `N` of genus zero contain the two points that are missing in the
opened surface.  With the curve `e` in their place it has genus one and as many ends. -/
theorem isOfType_reopen {g : ℕ} (hS : IsOfType S g 0 0) (he : IsSimpleClosedCurve e) [T2Space T]
    [CompactSpace T] (hj : IsOpenEmbedding j) (hpq : p ≠ q) (hcov : (range j)ᶜ = {p, q})
    (hN : IsOpen N) (hp : p ∈ N) (hq : q ∈ N) {k : ℕ} (hNk : IsOfType ↥N 0 0 k) {ι : Type*}
    [Finite ι] {w : ι → Set S} (hw : ∀ i, IsSimpleClosedCurve (w i))
    (hwd : Pairwise (Disjoint on w)) (hf : frontier (reopen j N) = ⋃ i, w i) :
    IsConnected (reopen j N) ∧ IsOfType ↥(reopen j N) 1 0 k := by
  classical
  have := hS.t2Space
  have hcl : IsClosed e := by
    obtain ⟨γ, hγ, rfl⟩ := he
    exact (isCompact_range hγ.continuous).isClosed
  have hcN : (range j)ᶜ ⊆ N := by
    rw [hcov]
    rintro _ (rfl | rfl)
    exacts [hp, hq]
  set U := reopen j N with hU
  have hUo : IsOpen U := isOpen_reopen hj.isEmbedding hN hcN
  -- the piece without the curve
  have h1 : IsOfType ↥(j ⁻¹' N) 0 0 (k + 2) := by
    have h2 := hNk.compl_finset {⟨p, hp⟩, ⟨q, hq⟩}
    rw [Finset.card_pair (by simpa using hpq)] at h2
    obtain ⟨f⟩ := nonempty_homeomorph_of_range_eq (X := ↥(j ⁻¹' N))
      (Y := {x : ↥N // x ∉ ({⟨p, hp⟩, ⟨q, hq⟩} : Finset ↥N)})
      (hj.isEmbedding.comp IsEmbedding.subtypeVal)
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal) (by
        rw [range_comp, Subtype.range_val, image_preimage_eq_inter_range, ← compl_compl (range j),
          hcov]
        ext x
        simp [and_comm, and_assoc])
    exact h2.of_homeomorph f.symm
  -- it is dense in the piece
  have hdense : Dense eᶜ := by
    refine interior_eq_empty_iff_dense_compl.1 (eq_empty_of_forall_notMem fun x hx => ?_)
    obtain ⟨γ, hγ, rfl⟩ := he
    exact (hS.isPlanarAt_of_closed x).not_subset_range (mem_interior_iff_mem_nhds.1 hx) hγ
      Subset.rfl
  have hE : Subtype.val '' (j ⁻¹' N) = U ∩ eᶜ := by
    rw [← preimage_reopen, image_preimage_eq_inter_range, Subtype.range_val]
  have := h1.connectedSpace
  have hUc : IsConnected U := by
    refine ((isConnected_iff_connectedSpace.2 this).image _
      continuous_subtype_val.continuousOn).subset_closure (hE ▸ inter_subset_left) ?_
    rw [hE]
    exact hdense.open_subset_closure_inter hUo
  refine ⟨hUc, ?_⟩
  obtain ⟨a, b, hab⟩ := exists_isOfType_of_frontier hS hw hwd hUo hUc hf
  have he' : IsSimpleClosedCurve (Subtype.val ⁻¹' e : Set ↥U) := by
    obtain ⟨γ, hγ, rfl⟩ := he
    have hmem : ∀ z, γ z ∈ U := fun z => subset_reopen (mem_range_self z)
    refine ⟨fun z => ⟨γ z, hmem z⟩, hγ.codRestrict _ hmem, ?_⟩
    ext x
    simp [Subtype.ext_iff]
  obtain ⟨f⟩ := nonempty_homeomorph_of_range_eq (X := ↥(j ⁻¹' N))
    (Y := ↥(Subtype.val ⁻¹' e : Set ↥U)ᶜ) (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal) (by
      rw [range_comp, Subtype.range_val, range_comp, Subtype.range_val, hE, ← preimage_compl,
        image_preimage_eq_inter_range, Subtype.range_val, inter_comm])
  have h2 := h1.of_homeomorph f
  obtain ⟨h, rfl, h3⟩ := exists_isOfType_compl_curve hab he'
    (isConnected_iff_connectedSpace.2 h2.connectedSpace)
  obtain ⟨rfl, h4⟩ := isOfType_unique h3 h2
  obtain rfl : b = k := by omega
  exact hab

end Reopen

/-- The curve of the surface that a curve of the opened surface comes from. -/
theorem isSimpleClosedCurve_preimage {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    {e : Set S} {j : ↥eᶜ → T} (hj : IsEmbedding j) {v : Set T} (hv : IsSimpleClosedCurve v)
    (h : v ⊆ range j) : IsSimpleClosedCurve (Subtype.val '' (j ⁻¹' v)) := by
  obtain ⟨γ, hγ, rfl⟩ := hv
  have hr : ∀ z, γ z ∈ range j := fun z => h (mem_range_self z)
  refine ⟨fun z => hj.toHomeomorph.symm ⟨γ z, hr z⟩, IsEmbedding.subtypeVal.comp
    (hj.toHomeomorph.symm.isEmbedding.comp (hγ.codRestrict _ hr)), ?_⟩
  have hs : ∀ z, j (hj.toHomeomorph.symm ⟨γ z, hr z⟩) = γ z := fun z =>
    congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply ⟨γ z, hr z⟩)
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨z, (hs z).symm⟩, rfl⟩
  · rintro ⟨y, ⟨z, hz⟩, rfl⟩
    exact ⟨z, congrArg Subtype.val (hj.injective ((hs z).trans hz))⟩

/-- A closed surface has charts in the complex plane. -/
theorem exists_complexChart {S : Type*} [TopologicalSpace S] {g : ℕ} (hS : IsOfType S g 0 0)
    (x : S) : ∃ f : OpenPartialHomeomorph S ℂ, x ∈ f.source := by
  obtain ⟨f, hf⟩ := hS.isPlanarAt_of_closed x
  exact ⟨f.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph,
    by simpa using hf⟩

/-- A curve that another one crosses once does not separate. -/
theorem isConnected_compl_of_crossOnce {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : IsOfType S g 0 0) {c e : Set S} (hc : IsSimpleClosedCurve c) (he : IsSimpleClosedCurve e)
    (hec : CrossOnce e c) : IsConnected eᶜ := by
  have := hS.t2Space
  have := hS.connectedSpace
  refine ⟨?_, isPreconnected_compl_of_crossOnce (exists_complexChart hS) he hc hec⟩
  obtain ⟨φ, -, -, hφ, -⟩ := hec
  exact ⟨φ (0, 1), fun h => one_ne_zero (α := ℝ) (hφ.le h)⟩

/-- A piece `N` of genus zero of the opened surface that contains the two missing points gives a
holed torus round the curve `e`. -/
theorem exists_holedTorus_of_opened {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {g : ℕ}
    (hS : IsOfType S g 0 0) {e K : Set S} (he : IsSimpleClosedCurve e) [T2Space T] [CompactSpace T]
    {j : ↥eᶜ → T} (hj : IsOpenEmbedding j) {p q : T} (hpq : p ≠ q) (hcov : (range j)ᶜ = {p, q})
    {N : Set T} (hN : IsOpen N) (hp : p ∈ N) (hq : q ∈ N) {k : ℕ} (hNk : IsOfType ↥N 0 0 k)
    {ι : Type*} [Finite ι] {v : ι → Set T} (hv : ∀ i, IsSimpleClosedCurve (v i))
    (hvd : Pairwise (Disjoint on v)) (hf : frontier N = ⋃ i, v i) (heK : Disjoint e K)
    (hK : Disjoint (closure N) (j '' (Subtype.val ⁻¹' K))) :
    ∃ (U : Set S) (w : ι → Set S), (∀ i, IsSimpleClosedCurve (w i)) ∧ Pairwise (Disjoint on w) ∧
      IsOpen U ∧ IsConnected U ∧ e ⊆ U ∧ (∀ x : ↥eᶜ, j x ∈ N → (x : S) ∈ U) ∧
        frontier U = ⋃ i, w i ∧ Disjoint (closure U) K ∧ IsOfType ↥U 1 0 k := by
  have := hS.t2Space
  have hcl : IsClosed e := by
    obtain ⟨γ, hγ, rfl⟩ := he
    exact (isCompact_range hγ.continuous).isClosed
  have hcN : (range j)ᶜ ⊆ N := by
    rw [hcov]
    rintro _ (rfl | rfl)
    exacts [hp, hq]
  have hvr : ∀ i, v i ⊆ range j := fun i x hx => by
    by_contra hxj
    have h1 : x ∈ frontier N := hf ▸ mem_iUnion.2 ⟨i, hx⟩
    rw [hN.frontier_eq] at h1
    exact h1.2 (hcN hxj)
  have hU := isOpen_reopen hj.isEmbedding hN hcN
  have hUf := frontier_reopen hcl hj hN hcN
  have hwf : frontier (reopen j N) = ⋃ i, Subtype.val '' (j ⁻¹' v i) := by
    rw [hUf, hf, preimage_iUnion, image_iUnion]
  have hw : ∀ i, IsSimpleClosedCurve (Subtype.val '' (j ⁻¹' v i)) := fun i =>
    isSimpleClosedCurve_preimage hj.isEmbedding (hv i) (hvr i)
  have hwd : Pairwise (Disjoint on fun i => Subtype.val '' (j ⁻¹' v i)) := fun i i' h =>
    (disjoint_image_iff Subtype.val_injective).2 ((hvd h).preimage j)
  obtain ⟨hc, ht⟩ := isOfType_reopen hS he hj hpq hcov hN hp hq hNk hw hwd hwf
  refine ⟨reopen j N, _, hw, hwd, hU, hc, subset_reopen, fun x hx => ?_, hwf, ?_, ht⟩
  · rwa [← mem_preimage (f := j), ← preimage_reopen] at hx
  · refine disjoint_left.2 fun x hx hxK => ?_
    have hxe : x ∈ eᶜ := fun h => disjoint_left.1 heK h hxK
    refine disjoint_left.1 hK ?_ ⟨⟨x, hxe⟩, hxK, rfl⟩
    rw [closure_eq_self_union_frontier, hUf] at hx
    rw [closure_eq_self_union_frontier]
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact Or.inl (by rwa [← mem_preimage (f := j), ← preimage_reopen])
    · exact Or.inr hy

/-- What `j` makes of a closed set outside the curve `e` is closed. -/
theorem isClosed_image_opened {S T : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace T] [T2Space T] {e K : Set S} {j : ↥eᶜ → T} (hj : Continuous j)
    (hK : IsClosed K) (heK : Disjoint e K) : IsClosed (j '' (Subtype.val ⁻¹' K)) := by
  refine (((IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 hK.isCompact).image hj).isClosed
  rw [Subtype.range_val]
  exact subset_compl_iff_disjoint_left.2 heK

section Arcs

variable {S T : Type*} {c e K : Set S} {j : ↥eᶜ → T} {δ : ℝ → T}

/-- An arc that comes from a curve outside `K` misses what comes from `K`. -/
theorem arc_notMem (hj : Injective j) (hcov : (range j)ᶜ = {δ 0, δ 1})
    (hδ : δ '' Ioo 0 1 = j '' {x | (x : S) ∈ c}) (hcK : Disjoint c K) :
    ∀ t ∈ Icc (0 : ℝ) 1, δ t ∈ (j '' (Subtype.val ⁻¹' K))ᶜ := by
  rintro t ht ⟨x, hx, hxt⟩
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
  · exact hcov.ge (Or.inl rfl) ⟨x, hxt⟩
  · exact hcov.ge (Or.inr rfl) ⟨x, hxt⟩
  · obtain ⟨y, hy, hyt⟩ := hδ.le (mem_image_of_mem δ ht)
    exact disjoint_left.1 hcK (hj (hxt.trans hyt.symm) ▸ hy) hx

/-- The piece that belongs to a neighbourhood of the arc contains the curve. -/
theorem subset_of_arc (hδ : δ '' Ioo 0 1 = j '' {x | (x : S) ∈ c}) {N : Set T}
    (hN : δ '' Icc 0 1 ⊆ N) {U : Set S} (heU : e ⊆ U) (hjU : ∀ x : ↥eᶜ, j x ∈ N → (x : S) ∈ U) :
    c ⊆ U := fun x hx => by
  by_cases hxe : x ∈ e
  · exact heU hxe
  · exact hjU ⟨x, hxe⟩ (hN (image_mono Ioo_subset_Icc_self (hδ.ge ⟨⟨x, hxe⟩, hx, rfl⟩)))

end Arcs

/-- **A torus round two curves.** Two curves of a closed surface that cross once lie in a torus with
one hole, away from a given closed set. -/
theorem exists_oneHoledTorus {S : Type u} [TopologicalSpace S] {g : ℕ} (hS : IsOfType S g 0 0)
    {c e K : Set S} (hc : IsSimpleClosedCurve c) (he : IsSimpleClosedCurve e) (hec : CrossOnce e c)
    (hK : IsClosed K) (hcK : Disjoint c K) (heK : Disjoint e K) :
    ∃ U w, IsSimpleClosedCurve w ∧ IsOpen U ∧ IsConnected U ∧ c ⊆ U ∧ e ⊆ U ∧ frontier U = w ∧
      Disjoint (closure U) K ∧ IsOfType ↥U 1 0 1 := by
  have := hS.compactSpace
  obtain ⟨T, _, h, j, p, q, hT, hj, hpq, hcov, harc⟩ :=
    exists_opening hS he (isConnected_compl_of_crossOnce hS hc he hec)
  have := hT.t2Space
  have := hT.compactSpace
  obtain ⟨δ, hδ, hδi, rfl, rfl, hδc⟩ := harc c hc hec
  have hK' := isClosed_image_opened hj.continuous hK heK
  obtain ⟨f, hf, hfr, hf0, hf1, hfs⟩ := exists_segmentChart (exists_complexChart hT) hδ hδi
    hK'.isOpen_compl (arc_notMem hj.injective hcov hδc hcK)
  -- the arc lies in a round disc
  let f' : ℂ → T := fun z => f (z + 2⁻¹)
  have hf' : IsOpenEmbedding f' := hf.comp (Homeomorph.addRight (2⁻¹ : ℂ)).isOpenEmbedding
  have hseg : δ '' Icc 0 1 ⊆ f' '' Metric.ball 0 1 := by
    rw [← hfs]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t - 2⁻¹, ?_, by simp [f']⟩
    rw [mem_ball_zero_iff, show (t : ℂ) - 2⁻¹ = ((t - 2⁻¹ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hcl : closure (f' '' Metric.ball 0 1) = f' '' Metric.closedBall 0 1 := by
    refine subset_antisymm (closure_minimal (image_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall _ _).image hf'.continuous).isClosed) ?_
    rw [← closure_ball _ one_ne_zero]
    exact image_closure_subset_closure_image hf'.continuous
  have hN : IsOpen (f' '' Metric.ball 0 1) := hf'.isOpenMap _ Metric.isOpen_ball
  obtain ⟨k⟩ := nonempty_homeomorph_of_range_eq (X := ℂ) (Y := ↥(f' '' Metric.ball 0 1))
    (hf'.comp ((OpenPartialHomeomorph.univBall (0 : ℂ) 1).isOpenEmbedding
      (OpenPartialHomeomorph.univBall_source _ _))).isEmbedding IsEmbedding.subtypeVal (by
      rw [range_comp, ← image_univ (f := OpenPartialHomeomorph.univBall (0 : ℂ) 1),
        ← OpenPartialHomeomorph.univBall_source (0 : ℂ) 1,
        OpenPartialHomeomorph.image_source_eq_target,
        OpenPartialHomeomorph.univBall_target _ one_pos, Subtype.range_val])
  obtain ⟨U, w, hw, -, hU, hUc, heU, hjU, hUf, hUK, hUt⟩ :=
    exists_holedTorus_of_opened hS he hj hpq hcov hN
    (hseg ⟨0, by simp, rfl⟩) (hseg ⟨1, by simp, rfl⟩) (isOfType_complex.of_homeomorph k)
    (v := fun _ : Unit => f' '' Metric.sphere 0 1)
    (fun _ => isSimpleClosedCurve_unit_circle.image hf'.isEmbedding) Subsingleton.pairwise (by
      rw [hN.frontier_eq, hcl, ← image_sdiff hf'.injective, Metric.closedBall_sdiff_ball,
        iUnion_const]) heK (by
      rw [hcl]
      exact disjoint_left.2 fun x hx hxK =>
        hfr ((image_subset_range f' _ hx).elim fun z hz => ⟨_, hz⟩) hxK)
  exact ⟨U, w (), hw (), hU, hUc, subset_of_arc hδc hseg heU hjU, heU,
    hUf.trans (iUnion_const (w ())), hUK, hUt⟩

/-- **A torus round three curves.** Two disjoint curves of a closed surface and a curve that crosses
both once lie in a torus with two holes, away from a given closed set. -/
theorem exists_twoHoledTorus {S : Type u} [TopologicalSpace S] {g : ℕ} (hS : IsOfType S g 0 0)
    {c d e K : Set S} (hc : IsSimpleClosedCurve c) (hd : IsSimpleClosedCurve d)
    (he : IsSimpleClosedCurve e) (hcd : Disjoint c d) (hec : CrossOnce e c) (hed : CrossOnce e d)
    (hK : IsClosed K) (hcK : Disjoint c K) (hdK : Disjoint d K) (heK : Disjoint e K) :
    ∃ U w w', IsSimpleClosedCurve w ∧ IsSimpleClosedCurve w' ∧ Disjoint w w' ∧ IsOpen U ∧
      IsConnected U ∧ c ⊆ U ∧ d ⊆ U ∧ e ⊆ U ∧ frontier U = w ∪ w' ∧ Disjoint (closure U) K ∧
        IsOfType ↥U 1 0 2 := by
  have := hS.compactSpace
  obtain ⟨T, _, h, j, p, q, hT, hj, hpq, hcov, harc⟩ :=
    exists_opening hS he (isConnected_compl_of_crossOnce hS hc he hec)
  have := hT.t2Space
  have := hT.compactSpace
  obtain ⟨δ, hδ, hδi, rfl, rfl, hδc⟩ := harc c hc hec
  obtain ⟨ε, hε, hεi, hε0, hε1, hεd⟩ := harc d hd hed
  have hK' := isClosed_image_opened hj.continuous hK heK
  -- the two arcs make a curve
  have hp : ∀ t ∈ Ioo (0 : ℝ) 1, δ t ∈ range j ∧ ε t ∈ range j := fun t ht =>
    ⟨(image_subset_range _ _) (hδc.le (mem_image_of_mem δ ht)),
      (image_subset_range _ _) (hεd.le (mem_image_of_mem ε ht))⟩
  have hcurve := BordismPresentation.Generation.isSimpleClosedCurve_of_two_arcs hδ hε hδi hεi
    hε0.symm hε1.symm fun s hs t ht hst => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
      · exact ⟨hεi (left_mem_Icc.2 zero_le_one) ht (hε0.trans hst), Or.inl rfl⟩
      · exact ⟨hεi (right_mem_Icc.2 zero_le_one) ht (hε1.trans hst), Or.inr rfl⟩
      · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
        · exact (hcov.ge (Or.inl (hst.trans hε0)) (hp s hs').1).elim
        · exact (hcov.ge (Or.inr (hst.trans hε1)) (hp s hs').1).elim
        · obtain ⟨x, hx, hxs⟩ := hδc.le (mem_image_of_mem δ hs')
          obtain ⟨y, hy, hyt⟩ := hεd.le (mem_image_of_mem ε ht')
          exact (disjoint_left.1 hcd hx
            (hj.injective (hxs.trans (hst.trans hyt.symm)) ▸ hy)).elim
  obtain ⟨A, hA, -, hAr⟩ := FurtherTheory.CutPieces.exists_annuli hT (fun _ : Unit => hcurve)
    Subsingleton.pairwise
  obtain ⟨B, hB, hBr, hBA⟩ := FurtherTheory.CutPieces.exists_thin_annulus (hA ()) hK'.isOpen_compl
    fun z => by
      rcases (hAr ()).le (mem_range_self z) with ⟨t, ht, h⟩ | ⟨t, ht, h⟩ <;> rw [← h]
      exacts [arc_notMem hj.injective hcov hδc hcK t ht,
        arc_notMem hj.injective (by rwa [hε0, hε1]) hεd hdK t ht]
  -- an annulus round this curve
  have hBc : δ '' Icc 0 1 ∪ ε '' Icc 0 1 ⊆ B '' (univ ×ˢ Ioo (-1) 1) := by
    rw [← hAr ()]
    rintro _ ⟨z, rfl⟩
    exact ⟨(z, 0), by simp, hBA z⟩
  have hcl : closure (B '' (univ ×ˢ Ioo (-1 : ℝ) 1)) = B '' (univ ×ˢ Icc (-1 : ℝ) 1) := by
    refine subset_antisymm (closure_minimal (image_mono (prod_mono_right Ioo_subset_Icc_self))
      ((isCompact_univ.prod isCompact_Icc).image hB.continuous).isClosed) ?_
    rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1), ← closure_univ, ← closure_prod_eq, closure_univ]
    exact image_closure_subset_closure_image hB.continuous
  have hN : IsOpen (B '' (univ ×ˢ Ioo (-1 : ℝ) 1)) := hB.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  obtain ⟨k⟩ := nonempty_homeomorph_of_range_eq (X := Circle × ℝ)
    (Y := ↥(B '' (univ ×ˢ Ioo (-1 : ℝ) 1)))
    (hB.isEmbedding.comp (IsEmbedding.id.prodMap (IsEmbedding.subtypeVal.comp
      (orderIsoIooNegOneOne ℝ).toHomeomorph.isEmbedding))) IsEmbedding.subtypeVal (by
      rw [range_comp, range_prodMap, range_id, (Homeomorph.surjective _).range_comp,
        Subtype.range_val, Subtype.range_val])
  have hv : ∀ i : Bool, IsSimpleClosedCurve (B '' (univ ×ˢ {cond i 1 (-1)})) := fun i =>
    ⟨fun z => B (z, cond i 1 (-1)), hB.isEmbedding.comp (isEmbedding_prodMkLeft _), by
      ext
      simp⟩
  obtain ⟨U, w, hw, hwd, hU, hUc, heU, hjU, hUf, hUK, hUt⟩ :=
    exists_holedTorus_of_opened hS he hj hpq hcov hN
    (hBc (Or.inl ⟨0, by simp, rfl⟩)) (hBc (Or.inl ⟨1, by simp, rfl⟩))
    (isOfType_circle_prod_real.of_homeomorph k) hv (by
      refine fun b b' hb => (disjoint_image_iff hB.injective).2 (disjoint_left.2 ?_)
      rintro ⟨z, t⟩ ⟨-, rfl⟩ ⟨-, h⟩
      cases b <;> cases b' <;> first | exact hb rfl | norm_num at h) (by
      rw [hN.frontier_eq, hcl, ← image_sdiff hB.injective, ← image_iUnion]
      congr 1
      ext ⟨z, t⟩
      simp only [mem_sdiff, mem_prod, mem_univ, true_and, mem_Icc, mem_Ioo, mem_iUnion,
        mem_singleton_iff, Bool.exists_bool, cond_false, cond_true, not_and, not_lt]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rcases h1.eq_or_lt with h | h
        exacts [Or.inl h.symm, Or.inr (le_antisymm h2 (h3 h))]
      · rintro (rfl | rfl) <;> norm_num) heK (by
      rw [hcl]
      exact disjoint_left.2 fun x hx hxK => hBr (image_subset_range _ _ hx) hxK)
  exact ⟨U, w true, w false, hw _, hw _, hwd (by decide), hU, hUc,
    subset_of_arc hδc (subset_union_left.trans hBc) heU hjU,
    subset_of_arc hεd (subset_union_right.trans hBc) heU hjU, heU,
    hUf.trans (union_eq_iUnion.symm ▸ iUnion_congr fun b => by cases b <;> rfl), hUK, hUt⟩

end FurtherNotions.CutComplex
