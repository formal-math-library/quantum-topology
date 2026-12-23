import Canon.FactorizationHomology.CollarGluing.Sanity
import Canon.FactorizationHomology.Excision
import Canon.Lemmas.FactorizationHomology.ComponentsGluing
import Canon.Lemmas.FurtherTheory.GluedManifold.Circle

/-!
# Spaces glued from disks by collar-gluings

The least class of spaces that contains the finite disjoint unions of copies of `ℝ^n` and, with
the two pieces and the collar of a collar-gluing, the glued manifold.  Its members are topological
manifolds; it is closed under homeomorphisms and finite disjoint unions, and for a collar-gluing
whose pieces and collar it contains it contains the preimage of every disc-like subset of the
interval.

## Main definitions

* `FurtherTheory.GluedManifold.IsGluedClass n P`: `P` is this class.

## Main results

* `IsGluedClass.isManifold`, `IsGluedClass.of_homeomorph`, `IsGluedClass.sum`,
  `IsGluedClass.sigma`, `IsGluedClass.of_disjoint_cover`, `IsGluedClass.preimage_discLike`.
* `exists_isOpenEmbedding_euclidean`: the charts of a topological manifold as open embeddings.
-/

universe u

open FactorizationHomology Set Topology TopologicalSpace

namespace FurtherTheory.GluedManifold

/-- The property `P` of topological spaces is that of being *glued from disks* of dimension `n`:
it is the least one that the finite disjoint unions of copies of `ℝ^n` have and that a manifold
with a collar-gluing has as soon as the two pieces and the collar have it. -/
structure IsGluedClass (n : ℕ) (P : ∀ (M : Type u) [TopologicalSpace M], Prop) : Prop where
  /-- Finite disjoint unions of copies of `ℝ^n` are glued from disks. -/
  disks : ∀ (M : Type u) [TopologicalSpace M] (k : ℕ),
    (M ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)) → P M
  /-- A manifold with a collar-gluing is glued from disks if its pieces and its collar are. -/
  glue : ∀ (M : Type u) [TopologicalSpace M] (f : C(M, ℝ)), IsCollarGluing n f →
    P (f ⁻¹' Ico (-1 : ℝ) 1) → P (f ⁻¹' Ioc (-1 : ℝ) 1) → P ((f ⁻¹' {(0 : ℝ)}) × ℝ) → P M
  /-- Every property with these two closure rules holds for the spaces glued from disks. -/
  least : ∀ Q : ∀ (M : Type u) [TopologicalSpace M], Prop,
    (∀ (M : Type u) [TopologicalSpace M] (k : ℕ),
      (M ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)) → Q M) →
    (∀ (M : Type u) [TopologicalSpace M] (f : C(M, ℝ)), IsCollarGluing n f →
      Q (f ⁻¹' Ico (-1 : ℝ) 1) → Q (f ⁻¹' Ioc (-1 : ℝ) 1) → Q ((f ⁻¹' {(0 : ℝ)}) × ℝ) → Q M) →
    ∀ (M : Type u) [TopologicalSpace M], P M → Q M

/-- A function on a manifold with values in `[-1, 1]` whose part over the open interval is a copy
of that of a collar-gluing is a collar-gluing. -/
theorem isCollarGluing_of_homeomorph_collar {n : ℕ} {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {f : C(M, ℝ)} (hf : IsCollarGluing n f) (g : C(N, ℝ))
    (hN : IsCollarGluing.IsManifold n N) (hg : ∀ x, g x ∈ Icc (-1 : ℝ) 1)
    (e : (g ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ (f ⁻¹' Ioo (-1 : ℝ) 1)) (he : ∀ x, f (e x) = g x) :
    IsCollarGluing n g := by
  obtain ⟨φ, hφ⟩ := hf.exists_homeomorph_prod_Ioo
  exact isCollarGluing_of_homeomorph_prod g hN hg hf.2.2.1.2.2
    ((e.trans φ).trans (Homeomorph.prodComm _ _)) fun x => (hφ (e x)).trans (he x)

/-- The function of a collar-gluing continued by `-1` over a second manifold: a collar-gluing of
the disjoint union. -/
theorem isCollarGluing_sumElim {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {f : C(M, ℝ)} (hf : IsCollarGluing n f) (hN : IsCollarGluing.IsManifold n (N ⊕ M)) :
    IsCollarGluing n (⟨Sum.elim (fun _ => -1) f, continuous_const.sumElim f.continuous⟩ :
      C(N ⊕ M, ℝ)) := by
  let g : C(N ⊕ M, ℝ) := ⟨Sum.elim (fun _ => -1) f, continuous_const.sumElim f.continuous⟩
  have hr : ∀ x ∈ g ⁻¹' Ioo (-1 : ℝ) 1, ∃ y ∈ f ⁻¹' Ioo (-1 : ℝ) 1, (Sum.inr y : N ⊕ M) = x := by
    rintro (x | x) hx
    · exact (lt_irrefl _ hx.1).elim
    · exact ⟨x, hx, rfl⟩
  let e : (f ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ (g ⁻¹' Ioo (-1 : ℝ) 1) :=
    (IsEmbedding.inr.comp IsEmbedding.subtypeVal |>.codRestrict _
      (fun x : f ⁻¹' Ioo (-1 : ℝ) 1 => x.2)).toHomeomorphOfSurjective (by
        rintro ⟨x, hx⟩
        obtain ⟨y, hy, rfl⟩ := hr x hx
        exact ⟨⟨y, hy⟩, rfl⟩)
  refine isCollarGluing_of_homeomorph_collar hf g hN ?_ e.symm fun x => ?_
  · rintro (x | x)
    · exact ⟨le_rfl, (by norm_num : (-1 : ℝ) ≤ 1)⟩
    · exact hf.2.1 x
  · obtain ⟨y, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    rfl

/-- A topological manifold has at every point a chart that is an open embedding of `ℝ^n` centred
at the point. -/
theorem exists_isOpenEmbedding_euclidean {n : ℕ} {M : Type*} [TopologicalSpace M]
    (h : IsCollarGluing.IsManifold n M) (p : M) :
    ∃ χ : EuclideanSpace ℝ (Fin n) → M, IsOpenEmbedding χ ∧ χ 0 = p := by
  obtain ⟨-, -, ⟨_⟩⟩ := h
  let φ := chartAt (EuclideanSpace ℝ (Fin n)) p
  have hp : φ p ∈ φ.target := φ.map_source (mem_chart_source _ p)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ hp
  let b : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    OpenPartialHomeomorph.univBall (φ p) r
  have hb : b.target ⊆ φ.target := by rwa [OpenPartialHomeomorph.univBall_target _ hr]
  refine ⟨b.trans φ.symm, OpenPartialHomeomorph.isOpenEmbedding _ ?_, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    have hx : x ∈ b.source := by simp [b]
    exact ⟨hx, hb (b.map_source hx)⟩
  · have h0 : b 0 = φ p := OpenPartialHomeomorph.univBall_apply_zero _ _
    simp [h0, φ]

namespace IsGluedClass

variable {n : ℕ} {P : ∀ (M : Type u) [TopologicalSpace M], Prop} (hP : IsGluedClass n P)
  {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

include hP

/-- A space glued from disks is a topological manifold. -/
theorem isManifold (h : P M) : IsCollarGluing.IsManifold n M :=
  hP.least (fun M _ => IsCollarGluing.IsManifold n M)
    (fun _ _ k e => ((isFinitaryManifold_fin_prod_euclidean k n).of_homeomorph e.symm).isManifold)
    (fun _ _ _ hf _ _ _ => hf.1) M h

/-- A space homeomorphic to one glued from disks is glued from disks. -/
theorem of_homeomorph (h : P M) (e : M ≃ₜ N) : P N := by
  refine hP.least (fun M _ => ∀ (N : Type u) [TopologicalSpace N], (M ≃ₜ N) → P N)
    (fun M _ k e N _ e' => hP.disks N k (e'.symm.trans e))
    (fun M _ f hf h₁ h₂ h₀ N _ e => ?_) M h N e
  exact hP.glue N _ (isCollarGluing_comp_homeomorph hf e.symm)
    (h₁ _ (e.subtype fun x => by simp)) (h₂ _ (e.subtype fun x => by simp))
    (h₀ _ ((e.subtype fun x => by simp).prodCongr (Homeomorph.refl ℝ)))

/-- The empty space is glued from disks. -/
theorem of_isEmpty [IsEmpty M] : P M :=
  hP.disks M 0 (Homeomorph.empty)

/-- The disjoint union with a manifold `N` whose disjoint unions with disks are glued from
disks. -/
theorem sum_of_disks (hN : IsCollarGluing.IsManifold n N)
    (h : ∀ (D : Type u) [TopologicalSpace D] (k : ℕ), (D ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)) →
      P (N ⊕ D)) (hM : P M) : P (N ⊕ M) := by
  refine (hP.least (fun M _ => P M ∧ P (N ⊕ M)) (fun D _ k e => ⟨hP.disks D k e, h D k e⟩)
    (fun M _ f hf h₁ h₂ h₀ => ?_) M hM).2
  have hM : P M := hP.glue M f hf h₁.1 h₂.1 h₀.1
  refine ⟨hM, ?_⟩
  let g : C(N ⊕ M, ℝ) := ⟨Sum.elim (fun _ => -1) f, continuous_const.sumElim f.continuous⟩
  have hg : IsCollarGluing n g := isCollarGluing_sumElim hf (hN.sum hf.1)
  -- a part of the union that misses `N` is the part of `M`
  have key : ∀ S : Set ℝ, (-1 : ℝ) ∉ S → Nonempty ((f ⁻¹' S) ≃ₜ (g ⁻¹' S)) := fun S hS =>
    ⟨(IsEmbedding.inr.comp IsEmbedding.subtypeVal |>.codRestrict _
      (fun x : f ⁻¹' S => x.2)).toHomeomorphOfSurjective (by
        rintro ⟨x | x, hx⟩
        · exact (hS hx).elim
        · exact ⟨⟨x, hx⟩, rfl⟩)⟩
  obtain ⟨e₂⟩ := key (Ioc (-1 : ℝ) 1) (by simp)
  obtain ⟨e₀⟩ := key {(0 : ℝ)} (by simp)
  let e₁ : (N ⊕ (f ⁻¹' Ico (-1 : ℝ) 1)) ≃ₜ (g ⁻¹' Ico (-1 : ℝ) 1) :=
    ((SumMapEmbedding.isEmbedding_sumMap (IsEmbedding.id (X := N))
      (IsEmbedding.subtypeVal (p := (· ∈ f ⁻¹' Ico (-1 : ℝ) 1)))).codRestrict
        (g ⁻¹' Ico (-1 : ℝ) 1) (by
        rintro (x | x)
        · exact ⟨le_rfl, (by norm_num : (-1 : ℝ) < 1)⟩
        · exact x.2)).toHomeomorphOfSurjective (by
        rintro ⟨x | x, hx⟩
        · exact ⟨.inl x, rfl⟩
        · exact ⟨.inr ⟨x, hx⟩, rfl⟩)
  exact hP.glue _ g hg (hP.of_homeomorph h₁.2 e₁) (hP.of_homeomorph h₂.1 e₂)
    (hP.of_homeomorph h₀.1 (e₀.prodCongr (Homeomorph.refl ℝ)))

/-- The disjoint union of two spaces glued from disks is glued from disks. -/
theorem sum (hM : P M) (hN : P N) : P (M ⊕ N) := by
  refine hP.sum_of_disks (hP.isManifold hM) (fun D _ k e => ?_) hN
  refine hP.of_homeomorph (hP.sum_of_disks (hP.isManifold (hP.disks D k e))
    (fun D' _ k' e' => ?_) hM) (Homeomorph.sumComm D M)
  exact hP.disks _ (k + k') ((e.sumCongr e').trans (Homeomorph.sumProdDistrib.symm.trans
    (finSumFinEquiv.toHomeomorphOfDiscrete.prodCongr (Homeomorph.refl _))))

/-- A finite disjoint union of spaces glued from disks is glued from disks. -/
theorem sigma_fin {k : ℕ} {X : Fin k → Type u} [∀ i, TopologicalSpace (X i)]
    (h : ∀ i, P (X i)) : P (Σ i, X i) := by
  induction k with
  | zero => exact hP.of_isEmpty
  | succ k ih =>
    have e : ((Σ i : Fin k, X i.castSucc) ⊕ X (Fin.last k)) ≃ₜ Σ i, X i := by
      refine Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective
        (Sum.elim (fun x => ⟨x.1.castSucc, x.2⟩) fun x => ⟨Fin.last k, x⟩) ⟨?_, ?_⟩) ?_ ?_
      · rintro (⟨i, x⟩ | x) (⟨j, y⟩ | y) hxy
        · obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 hxy
          obtain rfl : i = j := Fin.castSucc_injective _ h₁
          exact congrArg (fun x => Sum.inl (Sigma.mk i x)) (eq_of_heq h₂)
        · exact ((Fin.castSucc_lt_last i).ne (Sigma.mk.inj_iff.1 hxy).1).elim
        · exact ((Fin.castSucc_lt_last j).ne' (Sigma.mk.inj_iff.1 hxy).1).elim
        · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.1 hxy).2)
      · rintro ⟨i, x⟩
        induction i using Fin.lastCases with
        | last => exact ⟨.inr x, rfl⟩
        | cast i => exact ⟨.inl ⟨i, x⟩, rfl⟩
      · exact (continuous_sigma fun i => continuous_sigmaMk).sumElim continuous_sigmaMk
      · exact (isOpenMap_sigma.2 fun i => isOpenMap_sigmaMk).sumElim isOpenMap_sigmaMk
    exact hP.of_homeomorph (hP.sum (ih fun i => h i.castSucc) (h (Fin.last k))) e

/-- A space with a finite cover by disjoint open subsets glued from disks is glued from disks. -/
theorem of_disjoint_cover {ι : Type*} [Finite ι] (W : ι → Set M) (ho : ∀ i, IsOpen (W i))
    (hd : Pairwise (Function.onFun Disjoint W)) (hc : ⋃ i, W i = univ) (h : ∀ i, P (W i)) :
    P M := by
  obtain ⟨k, ⟨s⟩⟩ := Finite.exists_equiv_fin ι
  refine hP.of_homeomorph (hP.sigma_fin fun i => h (s.symm i)) (Equiv.toHomeomorphOfContinuousOpen
    (Equiv.ofBijective (fun x : Σ i, W (s.symm i) => (x.2 : M)) ⟨?_, fun x => ?_⟩)
    (continuous_sigma fun i => continuous_subtype_val)
    (isOpenMap_sigma.2 fun i => (ho _).isOpenMap_subtype_val))
  · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
    obtain rfl : i = j := by_contra fun hij =>
      Set.disjoint_left.1 (hd (s.symm.injective.ne hij)) x.2
        (by rw [show (x : M) = y from hxy]; exact y.2)
    exact congrArg (Sigma.mk i) (Subtype.ext hxy)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hc.symm ▸ mem_univ x)
    obtain ⟨i, rfl⟩ := s.symm.surjective i
    exact ⟨⟨i, x, hi⟩, rfl⟩

/-- A finite disjoint union of spaces glued from disks is glued from disks. -/
theorem sigma {ι : Type*} [Finite ι] {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
    (h : ∀ i, P (X i)) (e : (Σ i, X i) ≃ₜ M) : P M := by
  have hr : ∀ i, IsOpenEmbedding fun x : X i => e ⟨i, x⟩ := fun i =>
    e.isOpenEmbedding.comp .sigmaMk
  refine hP.of_disjoint_cover (fun i => range fun x : X i => e ⟨i, x⟩)
    (fun i => (hr i).isOpen_range) ?_ ?_ fun i =>
      hP.of_homeomorph (h i) (hr i).toIsEmbedding.toHomeomorph
  · intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact hij (Sigma.mk.inj_iff.1 (e.injective hy)).1.symm
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨⟨i, x⟩, rfl⟩ := e.surjective x
    exact mem_iUnion.2 ⟨i, x, rfl⟩

section CollarGluing

variable {f : C(M, ℝ)}

/-- For a collar-gluing with pieces and collar glued from disks the preimage of an interval of
⊗-excision is glued from disks: it is a copy of one of the two pieces or of the collar. -/
theorem preimage_collarInterval (hf : IsCollarGluing n f) (h₁ : P (f ⁻¹' Ico (-1 : ℝ) 1))
    (h₂ : P (f ⁻¹' Ioc (-1 : ℝ) 1)) (h₀ : P ((f ⁻¹' {(0 : ℝ)}) × ℝ)) {I : Set ℝ}
    (hI : IsExcisive.IsCollarInterval I) : P (f ⁻¹' I) := by
  have flip : ∀ r : ℝ, (-f) ⁻¹' Ico (-1 : ℝ) (-r) = f ⁻¹' Ioc r 1 := fun r ↦ Set.ext fun x ↦ by
    simp only [Set.mem_preimage, mem_Ioc, mem_Ico, ContinuousMap.coe_neg, Pi.neg_apply,
      neg_le_neg_iff, neg_lt_neg_iff, and_comm]
  rcases hI with ⟨a, ha, ha', rfl⟩ | ⟨a, b, ha, hab, hb, rfl⟩ | ⟨b, hb, hb', rfl⟩
  · exact hP.of_homeomorph h₁ (hf.nonempty_homeomorph_preimage_Ico ha ha').some
  · exact hP.of_homeomorph h₀ (hf.nonempty_homeomorph_prod_real.some.symm.trans
      (hf.nonempty_homeomorph_preimage_Ioo ha hab hb).some)
  · have e := (hf.neg.nonempty_homeomorph_preimage_Ico (a := -b) (by linarith) (by linarith)).some
    have e₁ : f ⁻¹' Ioc (-1 : ℝ) 1 = (-f) ⁻¹' Ico (-1 : ℝ) 1 := by rw [← flip, neg_neg]
    exact hP.of_homeomorph h₂
      ((Homeomorph.setCongr e₁).trans (e.trans (Homeomorph.setCongr (flip b))))

/-- For a collar-gluing with pieces and collar glued from disks the preimage of every disc-like
set is glued from disks. -/
theorem preimage_discLike (hf : IsCollarGluing n f) (h₁ : P (f ⁻¹' Ico (-1 : ℝ) 1))
    (h₂ : P (f ⁻¹' Ioc (-1 : ℝ) 1)) (h₀ : P ((f ⁻¹' {(0 : ℝ)}) × ℝ)) {U : Set ℝ}
    (hU : IsExcisive.IsDiscLike U) : P (f ⁻¹' U) := by
  obtain ⟨k, I, hI, hd, rfl⟩ := hU
  refine hP.of_disjoint_cover
    (fun i ↦ (Subtype.val ⁻¹' (f ⁻¹' I i) : Set (f ⁻¹' ⋃ j, I j)))
    (fun i ↦ (IsExcisive.isOpen_preimage_of_isCollarInterval hf.2.1 (hI i)).preimage
      continuous_subtype_val)
    (fun _ _ hij ↦ ((hd hij).preimage f).preimage _)
    (eq_univ_of_forall fun x ↦ ?_) fun i ↦ ?_
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (show f x.1 ∈ ⋃ j, I j from x.2)
    exact mem_iUnion.2 ⟨j, hj⟩
  exact hP.of_homeomorph (hP.preimage_collarInterval hf h₁ h₂ h₀ (hI i))
    (Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (s := f ⁻¹' I i)
      (fun x hx ↦ ⟨⟨x, mem_iUnion.2 ⟨i, hx⟩⟩, rfl⟩)).symm

end CollarGluing

end IsGluedClass

end FurtherTheory.GluedManifold
