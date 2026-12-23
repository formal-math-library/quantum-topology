/-
Chart data of a projective scheme from sections of the twisting sheaf.
-/
import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.ClosedImmersion

/-!
# Chart data from sections that span the coordinates

On a scheme with projective chart data a section `z` of the twisting sheaf is a family of functions,
its ratios to the coordinates on their charts.  If finitely many sections span the coordinates over
the base ring, then their ratios are the homogeneous coordinates of another embedding in projective
space, and the loci where the sections are not zero are the charts.

## Main results

* `AlgebraicGeometry.ProjectiveChartData.exists_of_sections`
-/

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace ProjectiveChartData

variable {A : Type u} [CommRing A] {Y : Scheme.{u}} {t : Y ⟶ Spec (.of A)}
  (D : ProjectiveChartData t)

/-- Ratios multiply at a point. -/
theorem germ_ratio_mul {j k : D.index} (l : D.index) {y : Y} (hj : y ∈ D.chart j)
    (hk : y ∈ D.chart k) :
    Y.presheaf.germ _ y hj (D.ratio j k) * Y.presheaf.germ _ y hk (D.ratio k l) =
      Y.presheaf.germ _ y hj (D.ratio j l) := by
  have hy : y ∈ D.chart j ⊓ D.chart k := ⟨hj, hk⟩
  have h := congrArg (Y.presheaf.germ _ y hy) (D.ratio_mul j k l)
  rwa [map_mul, Y.presheaf.germ_res_apply, Y.presheaf.germ_res_apply,
    Y.presheaf.germ_res_apply] at h

/-- The germ of an element of the base ring does not depend on the open. -/
theorem germ_baseHom {t' : Y ⟶ Spec (.of A)} (h : t' = t) {U V : Y.Opens} {y : Y} (hU : y ∈ U)
    (hV : y ∈ V) (a : A) :
    Y.presheaf.germ U y hU (baseHom t U a) = Y.presheaf.germ V y hV (baseHom t' V a) := by
  rw [h, ← map_baseHom t (le_top : U ≤ ⊤), ← map_baseHom t (le_top : V ≤ ⊤),
    Y.presheaf.germ_res_apply, Y.presheaf.germ_res_apply]

variable {J : Type} [Finite J] (f : J → D.index)

/-- If some coordinates span the coordinate `k` at each point, on some chart, then they do so on all
charts. -/
theorem ratio_eq_of_germ {k : D.index} {c : J → A}
    (h : ∀ y : Y, ∃ i, ∃ hi : y ∈ D.chart i, Y.presheaf.germ _ y hi (D.ratio i k) =
      ∑ᶠ a, Y.presheaf.germ _ y hi (baseHom t (D.chart i) (c a)) *
        Y.presheaf.germ _ y hi (D.ratio i (f a))) (j : D.index) :
    D.ratio j k = ∑ᶠ a, baseHom t (D.chart j) (c a) * D.ratio j (f a) := by
  have := Fintype.ofFinite J
  refine TopCat.Presheaf.section_ext Y.sheaf _ _ _ fun y hy => ?_
  obtain ⟨i, hi, hk⟩ := h y
  change Y.presheaf.germ _ y hy (D.ratio j k) = Y.presheaf.germ _ y hy _
  rw [← D.germ_ratio_mul k hy hi, hk, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, germ_baseHom rfl hi hy, ← D.germ_ratio_mul (f a) hy hi]
  ring

/-- Chart data from some of the coordinates, if they span all of them. -/
noncomputable def ofSpan (h : ∀ k, ∃ c : J → A, ∀ j,
      D.ratio j k = ∑ᶠ a, baseHom t (D.chart j) (c a) * D.ratio j (f a)) :
    ProjectiveChartData t where
  index := J
  chart a := D.chart (f a)
  isAffineOpen_chart a := D.isAffineOpen_chart (f a)
  iSup_chart := by
    have := Fintype.ofFinite J
    refine top_le_iff.1 fun y _ => Opens.mem_iSup.2 ?_
    obtain ⟨k, hk⟩ := Opens.mem_iSup.1 (D.iSup_chart.ge (Opens.mem_top y))
    obtain ⟨c, hc⟩ := h k
    by_contra! hf
    have h1 : ∀ a, Y.presheaf.germ _ y hk (D.ratio k (f a)) ∈
        IsLocalRing.maximalIdeal (Y.presheaf.stalk y) := fun a => by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen,
        D.basicOpen_ratio]
      exact fun hy => hf a hy.2
    refine (IsLocalRing.maximalIdeal.isMaximal (Y.presheaf.stalk y)).ne_top
      ((Ideal.eq_top_iff_one _).2 ?_)
    rw [← map_one (Y.presheaf.germ _ y hk).hom, ← D.ratio_self k, hc k, finsum_eq_sum_of_fintype,
      map_sum]
    refine Ideal.sum_mem _ fun a _ => ?_
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (h1 a)
  ratio a b := D.ratio (f a) (f b)
  ratio_self a := D.ratio_self (f a)
  basicOpen_ratio a b := D.basicOpen_ratio (f a) (f b)
  ratio_mul a b c := D.ratio_mul (f a) (f b) (f c)
  closure_eq_top a := by
    have := Fintype.ofFinite J
    rw [eq_top_iff, ← D.closure_eq_top (f a), Subring.closure_le]
    rintro _ (⟨r, rfl⟩ | ⟨k, rfl⟩)
    · exact Subring.subset_closure (.inl ⟨r, rfl⟩)
    · obtain ⟨c, hc⟩ := h k
      rw [SetLike.mem_coe, hc, finsum_eq_sum_of_fintype]
      exact Subring.sum_mem _ fun b _ => Subring.mul_mem _ (Subring.subset_closure (.inl ⟨c b, rfl⟩))
        (Subring.subset_closure (.inr ⟨b, rfl⟩))

end ProjectiveChartData

namespace ProjectiveCoordinates

variable {A : Type u} [CommRing A] {Y : Scheme.{u}} {t : Y ⟶ Spec (.of A)} {n : ℕ}
  (C : ProjectiveCoordinates t n)

/-- The ratio of a coordinate of projective space to a pivot, pulled back, at a point. -/
theorem germ_app_coordinateRatio {i : C.index} (l : Fin (n + 1)) {y : Y} (hy : y ∈ C.chart i)
    (hy' : y ∈ C.toProjectiveSpace ⁻¹ᵁ (projectiveSpaceChartData n A).chart (C.pivot i)) :
    Y.presheaf.germ _ y hy' (C.toProjectiveSpace.app _
      ((projectiveSpaceChartData n A).ratio (C.pivot i) l)) =
        Y.presheaf.germ _ y hy (C.ratio i l) := by
  have h := congrArg (Y.presheaf.germ _ y hy) (C.appLE_coordinateRatio i l)
  rw [Scheme.Hom.appLE, ConcreteCategory.comp_apply] at h
  exact (Y.presheaf.germ_res_apply _ _ _ _).symm.trans h

/-- If some of the coordinates of a closed subscheme of projective space span all of them, then the
loci where these are not zero are the charts of projective chart data. -/
theorem exists_chartData_of_span [IsClosedImmersion C.toProjectiveSpace] {J : Type} [Finite J]
    (f : J → Fin (n + 1)) (h : ∀ l, ∃ c : J → A, ∀ i,
      C.ratio i l = ∑ᶠ a, baseHom t (C.chart i) (c a) * C.ratio i (f a)) :
    ∃ (D : ProjectiveChartData t) (e : D.index ≃ J), ∀ a i,
      C.chart i ⊓ D.chart a = Y.basicOpen (C.ratio i (f (e a))) := by
  have key : ∃ (D : ProjectiveChartData (C.toProjectiveSpace ≫ projectiveSpaceToBase n A))
      (e : D.index ≃ J), ∀ a i, C.chart i ⊓ D.chart a = Y.basicOpen (C.ratio i (f (e a))) := by
    refine ⟨((projectiveSpaceChartData n A).ofIsClosedImmersion C.toProjectiveSpace).ofSpan f
      fun l => ?_, .refl _, fun a i => C.chart_inf_preimage_basicOpen i (f a)⟩
    obtain ⟨c, hc⟩ := h l
    refine ⟨c, ProjectiveChartData.ratio_eq_of_germ _ _ fun y => ?_⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (C.iSup_chart.ge (Opens.mem_top y))
    refine ⟨C.pivot i, (C.preimage_basicOpen i).ge hi, ?_⟩
    refine (C.germ_app_coordinateRatio l hi _).trans ?_
    have := Fintype.ofFinite J
    rw [hc i, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    exact congrArg₂ (· * ·) (ProjectiveChartData.germ_baseHom C.toProjectiveSpace_toBase hi _ _)
      (C.germ_app_coordinateRatio (f a) hi _).symm
  rwa [C.toProjectiveSpace_toBase] at key

end ProjectiveCoordinates

namespace ProjectiveChartData

variable {A : Type u} [CommRing A] {Y : Scheme.{u}} {t : Y ⟶ Spec (.of A)}
  (D : ProjectiveChartData t) {J : Type} [Finite J]

/-- The coordinates together with finitely many sections and with zero. -/
noncomputable def addSections {n : ℕ} (e : Option (D.index ⊕ J) ≃ Fin (n + 1))
    (z : ∀ j, J → Γ(Y, D.chart j))
    (hz : ∀ j l a, Y.presheaf.map (homOfLE (inf_le_left : D.chart j ⊓ D.chart l ≤ D.chart j)).op
        (D.ratio j l) *
      Y.presheaf.map (homOfLE (inf_le_right : D.chart j ⊓ D.chart l ≤ D.chart l)).op (z l a) =
        Y.presheaf.map (homOfLE (inf_le_left : D.chart j ⊓ D.chart l ≤ D.chart j)).op (z j a)) :
    ProjectiveCoordinates t n where
  index := D.index
  pivot j := e (some (.inl j))
  chart := D.chart
  iSup_chart := D.iSup_chart
  ratio j l := (e.symm l).elim 0 (Sum.elim (D.ratio j) (z j))
  ratio_pivot j := by simp [D.ratio_self]
  basicOpen_ratio j k := by simp [D.basicOpen_ratio]
  ratio_mul j k l := by
    simp only [Equiv.symm_apply_apply, Option.elim_some, Sum.elim_inl]
    rcases e.symm l with _ | l | a
    · simp
    · exact D.ratio_mul j k l
    · exact hz j k a

/-- **Charts from sections**: if finitely many sections of the twisting sheaf span the coordinates,
then the loci where they are not zero are the charts of projective chart data. -/
theorem exists_of_sections [IsProper t] (z : ∀ j, J → Γ(Y, D.chart j))
    (hz : ∀ j l a, Y.presheaf.map (homOfLE (inf_le_left : D.chart j ⊓ D.chart l ≤ D.chart j)).op
        (D.ratio j l) *
      Y.presheaf.map (homOfLE (inf_le_right : D.chart j ⊓ D.chart l ≤ D.chart l)).op (z l a) =
        Y.presheaf.map (homOfLE (inf_le_left : D.chart j ⊓ D.chart l ≤ D.chart j)).op (z j a))
    (hspan : ∀ k, ∃ c : J → A, ∀ j,
      D.ratio j k = ∑ᶠ a, baseHom t (D.chart j) (c a) * z j a) :
    ∃ (D' : ProjectiveChartData t) (e : D'.index ≃ J), ∀ a j,
      D'.chart a ⊓ D.chart j = Y.basicOpen (z j (e a)) := by
  have := Fintype.ofFinite J
  classical
  let e : Option (D.index ⊕ J) ≃ Fin (Nat.card (D.index ⊕ J) + 1) :=
    Finite.equivFinOfCardEq Finite.card_option
  let C := D.addSections e z hz
  have hC (j : D.index) (l) : C.ratio j (e l) = l.elim 0 (Sum.elim (D.ratio j) (z j)) := by
    simp [C, addSections]
  have : IsClosedImmersion C.toProjectiveSpace := C.isClosedImmersion D.isAffineOpen_chart fun i =>
    top_le_iff.1 <| (D.closure_eq_top i).ge.trans <| Subring.closure_mono <|
      Set.union_subset_union_right _ <| Set.range_subset_iff.2 fun k => ⟨e (some (.inl k)), hC i _⟩
  obtain ⟨D', e', h⟩ := C.exists_chartData_of_span (fun a => e (some (.inr a))) fun l => by
    obtain ⟨l, rfl⟩ := e.surjective l
    rcases l with _ | k | b
    · exact ⟨0, fun j => (hC j none).trans (finsum_eq_zero_of_forall_eq_zero fun a => by
        rw [Pi.zero_apply, map_zero, zero_mul]).symm⟩
    · obtain ⟨c, hc⟩ := hspan k
      exact ⟨c, fun j => (hC j _).trans ((hc j).trans
        (finsum_congr fun a => congrArg (_ * ·) (hC j (some (.inr a))).symm))⟩
    · refine ⟨Pi.single b 1, fun j => ?_⟩
      rw [finsum_eq_sum_of_fintype, Finset.sum_eq_single b (fun a _ ha => by simp [ha]) (by simp)]
      simp
  exact ⟨D', e', fun a j => (inf_comm _ _).trans ((h a j).trans (congrArg Y.basicOpen (hC j _)))⟩

end ProjectiveChartData

end AlgebraicGeometry
