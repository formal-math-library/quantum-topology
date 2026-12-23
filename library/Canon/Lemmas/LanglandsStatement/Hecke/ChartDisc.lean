import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Chart
import Canon.Lemmas.ClassicalLanglands.DiscInclusion.Completion

/-!
# The disc in a chart around the graphs

An open containing the graphs contains the disc, as the first kernel of restriction lies in the
radical. In a chart around the graphs the equation of the chart generates their ideal.

## Main results

* `ClassicalLanglands.IsDiscInclusion.top_le_preimage`
* `AlgebraicGeometry.BeilinsonDrinfeld.Chart.comap_graphsIdeal`
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ClassicalLanglands

variable {B : Scheme.{u}} {X S : Over B} {ι : Type v} [Fintype ι] {x : ι → (S ⟶ X)}
  [IsProper X.hom] [IsAffine S.left]

/-- A function congruent to one modulo the first kernel of restriction is a unit on the disc. -/
theorem isUnit_one_add_of_mem_discKer {r : discRing x} (hr : r ∈ discKer x 0) :
    IsUnit (1 + r) := by
  let s : ℕ → discRing x := fun n => ∑ m ∈ Finset.range (n + 1), (-r) ^ m
  have hpow : ∀ n, (-r) ^ (n + 1) ∈ discKer x n := fun n =>
    discKer_zero_pow_le x n (Ideal.pow_mem_pow (neg_mem hr) _)
  obtain ⟨C, hC⟩ := exists_sub_mem_discKer x s fun n => by
    show s (n + 1) - s n ∈ _
    rw [show s (n + 1) = s n + (-r) ^ (n + 1) from Finset.sum_range_succ _ _, add_sub_cancel_left]
    exact hpow n
  refine IsUnit.of_mul_eq_one C (sub_eq_zero.1 (eq_zero_of_forall_mem_discKer x _ fun n => ?_))
  have hgeo : (1 + r) * s n - 1 = -(-r) ^ (n + 1) := by
    have := mul_neg_geom_sum (-r) (n + 1)
    rw [sub_neg_eq_add] at this
    show (1 + r) * ∑ m ∈ Finset.range (n + 1), (-r) ^ m - 1 = _
    rw [this]
    ring
  rw [show (1 + r) * C - 1 = (1 + r) * (C - s n) + ((1 + r) * s n - 1) by ring, hgeo]
  exact add_mem (Ideal.mul_mem_left _ _ (hC n)) (neg_mem (hpow n))

/-- An open containing the graphs contains the disc. -/
theorem IsDiscInclusion.top_le_preimage {i : Spec (discRing x) ⟶ pullback X.hom S.hom}
    (hi : IsDiscInclusion x i) (W : (pullback X.hom S.hom).Opens)
    (hW : ((graphsIdeal x).support : Set ↑(pullback X.hom S.hom)) ⊆ W) : ⊤ ≤ i ⁻¹ᵁ W := by
  intro p _
  by_contra hp
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  let q : PrimeSpectrum (discRing x) := ⟨m, hm.isPrime⟩
  have hq : q ∉ i ⁻¹ᵁ W := fun hqW => hp <|
    ((PrimeSpectrum.le_iff_specializes p q).1 hpm).mem_open (i ⁻¹ᵁ W).isOpen hqW
  have hq' : q ∈ i ⁻¹ᵁ (graphsIdeal x).support.compl := fun h => hq (hW h)
  rw [hi.preimage_compl_support] at hq'
  refine hq' fun r hr => ?_
  change r ∈ discKer x 0 at hr
  by_contra hrm
  obtain ⟨a, t, ht, hat⟩ := hm.exists_inv hrm
  refine hm.ne_top (Ideal.eq_top_of_isUnit_mem _ ht ?_)
  rw [show t = 1 + -(a * r) by rw [← hat]; ring]
  exact isUnit_one_add_of_mem_discKer (neg_mem (Ideal.mul_mem_left _ _ hr))

end ClassicalLanglands

namespace AlgebraicGeometry.BeilinsonDrinfeld

open MonoidalCategory ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {I : Type u} [Fintype I]
  {R : Type u} [CommRing R] [Algebra k R] {𝒲 : ChartFamily X}
  {x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I} (C : Chart 𝒲 x) [IsProper X.hom]

/-- The map of a chart to the product as a map of schemes. -/
abbrev Chart.map : Spec (.of C.S) ⟶
    pullback X.hom ((Spec (.of R)).asOver (Spec (.of k))).hom :=
  (chartMap R (𝒲.w C.h) C.a).left

instance Chart.isOpenImmersion_map : IsOpenImmersion C.map :=
  C.isPointChart.isOpenImmersion

/-- A chart contains the graphs. -/
theorem Chart.support_subset :
    ((graphsIdeal (coord x)).support : Set ↑(pullback X.hom
      ((Spec (.of R)).asOver (Spec (.of k))).hom)) ⊆ C.map.opensRange := by
  rw [support_graphsIdeal]
  refine Set.iUnion_subset fun i => ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨_, congrArg (fun f : (Spec (.of R)).asOver (Spec (.of k)) ⟶ _ => f.left t)
    (C.isPointChart.graph_eq i).symm⟩

/-- The section cuts out the graph in the chart. -/
theorem Chart.comap_ker_graph (i : I) :
    ((pullback.lift (coord x i).left (𝟙 _) ((Over.w (coord x i)).trans (Category.id_comp _).symm) :
        ((Spec (.of R)).asOver (Spec (.of k))).left ⟶ pullback X.hom _).ker.comap C.map).ideal
      ⟨⊤, isAffineOpen_top (Spec (.of C.S))⟩ =
    (Ideal.span {C.coordinate - algebraMap R C.S (C.σ i C.coordinate)}).map
      (Scheme.ΓSpecIso (.of C.S)).inv.hom := by
  have := isClosedImmersion_graph (coord x i)
  set g := (pullback.lift (coord x i).left (𝟙 _) ((Over.w (coord x i)).trans (Category.id_comp _).symm) :
    ((Spec (.of R)).asOver (Spec (.of k))).left ⟶ pullback X.hom _)
  let σ : Spec (.of R) ⟶ Spec (.of C.S) := Spec.map (CommRingCat.ofHom (C.σ i).toRingHom)
  have hg : g = σ ≫ C.map := congrArg (fun f => f.left) (C.isPointChart.graph_eq i)
  have hpb : IsPullback σ (𝟙 _) C.map g := IsPullback.of_vert_isIso_mono ⟨by rw [hg]; simp⟩
  have hker : g.ker.comap C.map = σ.ker :=
    (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion _ _).symm.trans
      ((congrArg Scheme.Hom.ker hpb.isoPullback_inv_fst).symm.trans
        (Scheme.Hom.ker_comp_of_isIso _ _))
  have hσ : (σ.ker).ideal ⟨⊤, isAffineOpen_top (Spec (.of C.S))⟩ = RingHom.ker σ.appTop.hom := by
    rw [Scheme.ker_of_isAffine]
    exact Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply _
  rw [hker, hσ]
  have hspan : RingHom.ker (C.σ i).toRingHom =
      Ideal.span {C.coordinate - algebraMap R C.S (C.σ i C.coordinate)} :=
    le_antisymm (C.isGraphChart_coordinate.ker_le _ (C.mem_sections.2 ⟨i, rfl⟩))
      ((Ideal.span_singleton_le_iff_mem _).2 (by simp))
  have e : σ.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom =
      (Scheme.ΓSpecIso (.of C.S)).hom ≫ CommRingCat.ofHom (C.σ i).toRingHom :=
    Scheme.ΓSpecIso_naturality _
  have hiso : Function.Injective (Scheme.ΓSpecIso (.of R)).hom :=
    (ConcreteCategory.bijective_of_isIso _).1
  rw [← hspan]
  refine le_antisymm (fun a ha => ?_) (Ideal.map_le_iff_le_comap.2 fun a ha => ?_)
  · have h1 : (C.σ i) ((Scheme.ΓSpecIso (.of C.S)).hom a) = 0 := by
      refine (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) a).symm.trans ?_
      show (Scheme.ΓSpecIso (.of R)).hom (σ.appTop a) = 0
      rw [show σ.appTop a = 0 from ha, map_zero]
    have h2 := Ideal.mem_map_of_mem (Scheme.ΓSpecIso (.of C.S)).inv.hom
      (show (Scheme.ΓSpecIso (.of C.S)).hom a ∈ RingHom.ker (C.σ i).toRingHom from h1)
    have hcancel := DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso (.of C.S)).hom_inv_id) a
    rwa [show (Scheme.ΓSpecIso (.of C.S)).inv.hom ((Scheme.ΓSpecIso (.of C.S)).hom a) = a
      from hcancel] at h2
  · refine hiso ?_
    rw [map_zero]
    refine (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) _).trans ?_
    have hcancel := DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso (.of C.S)).inv_hom_id) a
    exact (congrArg (C.σ i) hcancel).trans ha

open Polynomial in
/-- The equation of a chart generates the ideal of the graphs. -/
theorem Chart.comap_graphsIdeal :
    ((graphsIdeal (coord x)).comap C.map).ideal ⟨⊤, isAffineOpen_top (Spec (.of C.S))⟩ =
      (Ideal.span {C.eqn}).map (Scheme.ΓSpecIso (.of C.S)).inv.hom := by
  classical
  have heqn : C.eqn = ∏ i, (C.coordinate - algebraMap R C.S (C.σ i C.coordinate)) := by
    rw [Chart.eqn, BeilinsonDrinfeldGrassmannian.graphPoly, map_list_prod, Chart.sections,
      List.map_map, List.map_map, Finset.prod_map_toList]
    exact Finset.prod_congr (Finset.ext fun a => iff_of_true (by simp) (Finset.mem_univ a))
      fun i _ => by simp
  rw [heqn, ← Ideal.prod_span_singleton]
  have key : ∀ s : Finset I, ((∏ i ∈ s, (pullback.lift (coord x i).left (𝟙 _) ((Over.w (coord x i)).trans (Category.id_comp _).symm) :
      ((Spec (.of R)).asOver (Spec (.of k))).left ⟶ pullback X.hom _).ker :
        (pullback X.hom ((Spec (.of R)).asOver (Spec (.of k))).hom).IdealSheafData).comap
          C.map).ideal ⟨⊤, isAffineOpen_top (Spec (.of C.S))⟩ =
      (∏ i ∈ s, Ideal.span {C.coordinate - algebraMap R C.S (C.σ i C.coordinate)}).map
        (Scheme.ΓSpecIso (.of C.S)).inv.hom := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Ideal.map_top]
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, Scheme.IdealSheafData.comap_mul,
        Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ih, C.comap_ker_graph, Ideal.map_mul]
  exact key Finset.univ

end AlgebraicGeometry.BeilinsonDrinfeld
