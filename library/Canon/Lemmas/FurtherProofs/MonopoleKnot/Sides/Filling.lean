/-
Filling boundary circles of a surface with discs.
-/
import Canon.Lemmas.BordismPresentation.Markings.Decomposition.Circles
import Canon.Lemmas.Surface.TypeBoundary

/-!
# Filling boundary circles with discs

A compact surface with boundary circles lies in a closed surface as the complement of open discs.
Keeping only some of the discs away fills the other circles.

## Main definitions

* `MonopoleKnot.Sides.IsFilling`: a space is a surface with discs glued in along circles.

## Main results

* `MonopoleKnot.Sides.exists_isFilling`: any set of boundary circles can be filled, with the same
  genus.
* `MonopoleKnot.Sides.IsFilling.exists_glue`: maps on the surface and on the discs glue.
-/

open Set Function Metric Topology Surface

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

variable {T T₀ : Type} [TopologicalSpace T] [TopologicalSpace T₀] {n : ℕ} {κ : Type}

/-- The space `T₀` is `T` with discs glued in along some of the circles `edge i`: the disc `d i`
has the circle as its rim, parametrised by `w i`. -/
structure IsFilling (edge : κ → C(Circle, T)) (j : T → T₀) (d : κ → closedBall (0 : ℂ) 1 → T₀)
    (w : κ → Circle → Circle) : Prop where
  /-- The surface is embedded. -/
  isClosedEmbedding : IsClosedEmbedding j
  /-- So are the discs. -/
  isClosedEmbedding_disc : ∀ i, IsClosedEmbedding (d i)
  /-- The parametrisations of the rims are continuous. -/
  continuous_rim : ∀ i, Continuous (w i)
  /-- They are injective. -/
  injective_rim : ∀ i, Injective (w i)
  /-- The rims are glued to the circles. -/
  rim : ∀ i (v : closedBall (0 : ℂ) 1) (z : Circle), (v : ℂ) = z → d i v = j (edge i (w i z))
  /-- The discs meet the surface in the rims only. -/
  norm_eq : ∀ i v y, d i v = j y → ‖(v : ℂ)‖ = 1
  /-- Different discs are disjoint. -/
  disjoint : Pairwise fun i i' => Disjoint (range (d i)) (range (d i'))
  /-- Together they make up the space. -/
  cover : range j ∪ ⋃ i, range (d i) = univ

/-- Maps on the surface and on the discs that agree on the rims are one map of the filled
surface; all maps may depend on a parameter. -/
theorem IsFilling.exists_glue [CompactSpace T] [T2Space T₀] [Finite κ]
    {edge : κ → C(Circle, T)} {j : T → T₀} {d : κ → closedBall (0 : ℂ) 1 → T₀}
    {w : κ → Circle → Circle} (h : IsFilling edge j d w) {A Y : Type*} [TopologicalSpace A]
    [CompactSpace A] [T2Space A] [TopologicalSpace Y] (a : C(A × T, Y))
    (b : κ → C(A × closedBall (0 : ℂ) 1, Y))
    (hab : ∀ i t (v : closedBall (0 : ℂ) 1) (z : Circle), (v : ℂ) = z →
      b i (t, v) = a (t, edge i (w i z))) :
    ∃ G : C(A × T₀, Y), (∀ t y, G (t, j y) = a (t, y)) ∧ ∀ i t v, G (t, d i v) = b i (t, v) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let q : (A × T) ⊕ (Σ _ : κ, A × closedBall (0 : ℂ) 1) → A × T₀ :=
    Sum.elim (Prod.map id j) fun p => Prod.map id (d p.1) p.2
  have hq : Continuous q := continuous_sumElim.2
    ⟨continuous_id.prodMap h.isClosedEmbedding.continuous,
      continuous_sigma fun i => continuous_id.prodMap (h.isClosedEmbedding_disc i).continuous⟩
  have hqs : Surjective q := by
    rintro ⟨t, p⟩
    rcases h.cover.superset (mem_univ p) with ⟨y, rfl⟩ | hp
    · exact ⟨.inl (t, y), rfl⟩
    · obtain ⟨i, v, rfl⟩ := mem_iUnion.1 hp
      exact ⟨.inr ⟨i, t, v⟩, rfl⟩
  let g : C((A × T) ⊕ (Σ _ : κ, A × closedBall (0 : ℂ) 1), Y) :=
    ⟨Sum.elim a fun p => b p.1 p.2, continuous_sumElim.2 ⟨a.continuous,
      continuous_sigma fun i => (b i).continuous⟩⟩
  have hrim : ∀ i v y t, d i v = j y → b i (t, v) = a (t, y) := fun i v y t hv => by
    let z : Circle := ⟨v, mem_sphere_zero_iff_norm.2 (h.norm_eq i v y hv)⟩
    rw [hab i t v z rfl, h.isClosedEmbedding.injective (hv.symm.trans (h.rim i v z rfl))]
  have hg : FactorsThrough g q := by
    rintro (⟨t, y⟩ | ⟨i, t, v⟩) (⟨t', y'⟩ | ⟨i', t', v'⟩) he <;>
      obtain ⟨rfl, he⟩ := Prod.ext_iff.1 he
    · exact congrArg (fun y => a (t, y)) (h.isClosedEmbedding.injective he)
    · exact (hrim i' v' y t he.symm).symm
    · exact hrim i v y' t he
    · obtain rfl : i = i' := by
        by_contra hne
        exact disjoint_left.1 (h.disjoint hne) (mem_range_self v) ⟨v', he.symm⟩
      exact congrArg (fun v => b i (t, v)) ((h.isClosedEmbedding_disc i).injective he)
  have hqq := IsQuotientMap.of_surjective_continuous hqs hq
  refine ⟨IsQuotientMap.lift (f := ⟨q, hq⟩) hqq g hg, fun t y => ?_, fun i t v => ?_⟩
  · exact DFunLike.congr_fun (IsQuotientMap.lift_comp (f := ⟨q, hq⟩) hqq g hg) (.inl (t, y))
  · exact DFunLike.congr_fun (IsQuotientMap.lift_comp (f := ⟨q, hq⟩) hqq g hg) (.inr ⟨i, t, v⟩)

/-- The discs of the closed surface at the boundary circles of a surface. -/
theorem exists_discs_of_boundary_eq {g : ℕ} (hT : IsOfType T g n 0) {edge : Fin n → C(Circle, T)}
    (hemb : ∀ i, IsEmbedding (edge i))
    (hdisj : Pairwise fun i j => Disjoint (range (edge i)) (range (edge j)))
    (hbd : TopManifold.boundary 2 T = ⋃ i, range (edge i)) :
    ∃ (D : Fin n → EuclideanSpace ℝ (Fin 2) → standard g) (ψ : T → standard g),
      (∀ i, IsOpenEmbedding (D i)) ∧
      (Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)) ∧
      IsClosedEmbedding ψ ∧ range ψ = (⋃ i, D i '' ball 0 1)ᶜ ∧
      ∀ i, range (ψ ∘ edge i) = D i '' sphere 0 1 := by
  obtain ⟨D, P, hD, hd, hDP, hP, ⟨e⟩⟩ := hT
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  let ψ : T → standard g := fun y => e y
  have hψ : IsEmbedding ψ := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hM : ∀ x : standard g, IsPlanarAt x := StandardModel.exists_chart g
  have hbdry := mem_boundary_compl_discs_iff D ((∅ : Finset (standard g)) : Set (standard g)) hM hD
    hd (Finset.finite_toSet _) hDP
  have hsphere : ∀ i, range (D i ∘ circlePlane) = D i '' sphere 0 1 := fun i => by
    rw [range_comp, range_circlePlane]
  have hcirc : ∀ i, ∃ j, range (ψ ∘ edge i) = range (D j ∘ circlePlane) := fun i => by
    refine BordismPresentation.Markings.exists_range_eq_of_subset_iUnion
      (fun j => (hD j).continuous.comp continuous_circlePlane)
      (fun j => (hD j).injective.comp injective_circlePlane) (fun j j' h => ?_)
      (hψ.continuous.comp (edge i).continuous) (hψ.injective.comp (hemb i).injective) ?_
    · show Disjoint (range (D j ∘ circlePlane)) (range (D j' ∘ circlePlane))
      rw [hsphere, hsphere]
      exact (hd h).mono (image_mono sphere_subset_closedBall) (image_mono sphere_subset_closedBall)
    · rintro _ ⟨z, rfl⟩
      have hz : edge i z ∈ TopManifold.boundary 2 T := hbd ▸ mem_iUnion.2 ⟨i, mem_range_self z⟩
      rw [← TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding, hbdry] at hz
      simp only [hsphere]
      exact hz
  choose σ hσ using hcirc
  have hσi : Injective σ := fun i i' h => by
    by_contra hne
    obtain ⟨z, hz⟩ := ((hσ i).trans (h ▸ (hσ i').symm)).subset (mem_range_self 1)
    exact disjoint_left.1 (hdisj hne) (mem_range_self 1) ⟨z, hψ.injective hz⟩
  have hσs : Surjective σ := Finite.injective_iff_surjective.1 hσi
  have hrange : range ψ = (⋃ i, D (σ i) '' ball 0 1)ᶜ := by
    rw [hσs.iUnion_comp fun j => D j '' ball 0 1]
    refine (e.surjective.range_comp Subtype.val).trans (Subtype.range_coe.trans ?_)
    rw [Finset.coe_empty, union_empty]
  refine ⟨fun i => D (σ i), ψ, fun i => hD _, fun i i' h => hd (hσi.ne h), ⟨hψ, ?_⟩, hrange,
    fun i => (hσ i).trans (hsphere _)⟩
  rw [hrange, isClosed_compl_iff]
  exact isOpen_iUnion fun i => (hD _).isOpenMap _ isOpen_ball

/-- **Filling boundary circles.**  Gluing discs to all boundary circles of a surface but some `m`
gives a surface of the same genus with `m` boundary circles. -/
theorem exists_isFilling {g m : ℕ} (hT : IsOfType T g n 0) {edge : Fin n → C(Circle, T)}
    (hemb : ∀ i, IsEmbedding (edge i))
    (hdisj : Pairwise fun i j => Disjoint (range (edge i)) (range (edge j)))
    (hbd : TopManifold.boundary 2 T = ⋃ i, range (edge i)) {k : Fin m → Fin n} (hk : Injective k) :
    ∃ (T₀ : Type) (_ : TopologicalSpace T₀) (j : T → T₀)
      (d : {i // i ∉ range k} → closedBall (0 : ℂ) 1 → T₀)
      (w : {i // i ∉ range k} → Circle → Circle),
      IsFilling (fun i => edge i.1) j d w ∧ IsOfType T₀ g m 0 ∧
        TopManifold.boundary 2 T₀ = ⋃ i, range (j ∘ edge (k i)) := by
  obtain ⟨D, ψ, hD, hd, hψ, hψr, hψe⟩ := exists_discs_of_boundary_eq hT hemb hdisj hbd
  let A : Set (standard g) :=
    ((⋃ i, D (k i) '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ
  have hA : A = (⋃ i, D (k i) '' ball 0 1)ᶜ := by simp [A]
  let L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hT₀ : IsOfType A g m 0 := ⟨fun i => D (k i), ∅, fun i => hD _, fun i i' h => hd (hk.ne h),
    fun i => by simp, rfl, ⟨Homeomorph.refl _⟩⟩
  have hAc : IsClosed A := by
    rw [hA, isClosed_compl_iff]
    exact isOpen_iUnion fun i => (hD _).isOpenMap _ isOpen_ball
  have hjA : ∀ y, ψ y ∈ A := fun y => by
    rw [hA]
    exact fun h => hψr.subset (mem_range_self y) (iUnion_mono' (fun i => ⟨k i, subset_rfl⟩) h)
  have hL : ∀ v : closedBall (0 : ℂ) 1, L v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun v => mem_closedBall_zero_iff.2 ((L.norm_map v).trans_le (mem_closedBall_zero_iff.1 v.2))
  have hdA : ∀ (i : {i // i ∉ range k}) (v : closedBall (0 : ℂ) 1), D i (L v) ∈ A := fun i v => by
    rw [hA]
    intro h
    obtain ⟨i', hi'⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hd fun e => i.2 ⟨i', e.symm⟩) (mem_image_of_mem _ (hL v))
      (image_mono ball_subset_closedBall hi')
  have hw : ∀ (i : {i // i ∉ range k}) (z : Circle), ∃ z', ψ (edge i z') = D i (L z) := fun i z =>
    (hψe i).superset (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2
      ((L.norm_map z).trans (Circle.norm_coe z))))
  choose w hw using hw
  have hwe : ∀ i, Continuous (w i) ∧ Injective (w i) := fun i => by
    have h : (ψ ∘ edge i) ∘ w i = fun z : Circle => D i (L z) := funext (hw i)
    refine ⟨(hψ.isEmbedding.comp (hemb i)).continuous_iff.2 ?_, fun z z' h' => ?_⟩
    · rw [h]
      exact (hD _).continuous.comp (L.continuous.comp continuous_subtype_val)
    · exact Circle.ext (L.injective ((hD i).injective
        ((hw i z).symm.trans ((congrArg (fun u => ψ (edge i u)) h').trans (hw i z')))))
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨A, inferInstance, fun y => ⟨ψ y, hjA y⟩, fun i v => ⟨D i (L v), hdA i v⟩, w,
    { isClosedEmbedding := (hAc.isClosedEmbedding_subtypeVal.of_comp_iff).1 hψ
      isClosedEmbedding_disc := fun i => Continuous.isClosedEmbedding
        (((hD i).continuous.comp (L.continuous.comp continuous_subtype_val)).subtype_mk _)
        fun v v' h => Subtype.ext (L.injective ((hD i).injective (congrArg Subtype.val h)))
      continuous_rim := fun i => (hwe i).1
      injective_rim := fun i => (hwe i).2
      rim := fun i v z h => Subtype.ext ((congrArg (fun u => D i (L u)) h).trans (hw i z).symm)
      norm_eq := fun i v y h => ?_
      disjoint := fun i i' h => ?_
      cover := eq_univ_of_forall fun x => ?_ }, hT₀, ?_⟩
  · by_contra hne
    have h' : D i (L v) ∈ (⋃ i, D i '' ball 0 1)ᶜ := hψr.subset ⟨y, (congrArg Subtype.val h).symm⟩
    exact h' (mem_iUnion.2 ⟨i, mem_image_of_mem _ (mem_ball_zero_iff.2 ((L.norm_map v).trans_lt
      ((mem_closedBall_zero_iff.1 v.2).lt_of_ne hne)))⟩)
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, rfl⟩ ⟨v', h'⟩
    exact disjoint_left.1 (hd fun e => h (Subtype.ext e)) (mem_image_of_mem _ (hL v))
      ⟨L v', hL v', congrArg Subtype.val h'⟩
  · by_cases hx : (x : standard g) ∈ range ψ
    · obtain ⟨y, hy⟩ := hx
      exact .inl ⟨y, Subtype.ext hy⟩
    · rw [hψr, notMem_compl_iff] at hx
      obtain ⟨i, v, hv, hvx⟩ := mem_iUnion.1 hx
      have hi : i ∉ range k := by
        rintro ⟨i', rfl⟩
        exact hA.subset x.2 (mem_iUnion.2 ⟨i', v, hv, hvx⟩)
      refine .inr (mem_iUnion.2 ⟨⟨i, hi⟩, ⟨L.symm v, mem_closedBall_zero_iff.2
        ((L.symm.norm_map v).trans_le (mem_ball_zero_iff.1 hv).le)⟩, Subtype.ext ?_⟩)
      exact (congrArg (D i) (L.apply_symm_apply v)).trans hvx
  · have hM : ∀ x : standard g, IsPlanarAt x := StandardModel.exists_chart g
    have hb := mem_boundary_compl_discs_iff (fun i => D (k i))
      ((∅ : Finset (standard g)) : Set (standard g)) hM (fun i => hD _)
      (fun i i' h => hd (hk.ne h)) (Finset.finite_toSet _) fun i => by simp
    refine Set.ext fun x => (hb x).trans ?_
    rw [mem_iUnion, mem_iUnion]
    refine exists_congr fun i => ?_
    rw [← hψe]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩, fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩⟩

end FurtherProofs.MonopoleKnot.Sides
