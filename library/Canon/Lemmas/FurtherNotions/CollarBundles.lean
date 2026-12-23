import Canon.FactorizationHomology.IntervalLocallyConstant
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.FurtherNotions.FinitaryClass
import Canon.Lemmas.FurtherNotions.GluedExcision.Algebra
import Canon.Lemmas.Topology.BundleOverLine
import Canon.Lemmas.Topology.LineOrCircle

/-!
# Bundles over an interval and locally constant preimages

A preimage functor belongs to a function `f` on a manifold with values in an interval `J` that is a
bundle over the interior of `J`.  Such a bundle is a product.  This file has examples.

* A function whose values are all end points of `J` is a bundle with an empty fibre over the
  interior of `J`.
* The function `collapse` on the line collapses the interval `[0, 1]` to a point.  Its preimages are
  locally constant, but it is not a bundle: its level set over `0` is an interval, and the others
  are points.

## Main definition and result

* `ComparisonTheorems.IntervalModules.collapse`
* `ComparisonTheorems.IntervalModules.exists_homeomorph_prod`: a bundle over an open interval is a
  product.
-/

universe u

open CategoryTheory FactorizationHomology FurtherTheory FurtherNotions Set InfinityCat

namespace ComparisonTheorems.IntervalModules

/-- The projection of a product is a trivial bundle. -/
theorem exists_trivialization {X B Y : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace Y] {p : X → B} (e : X ≃ₜ Y × B) (he : ∀ x, (e x).2 = p x) (b : B) :
    ∃ e : Bundle.Trivialization Y p, b ∈ e.baseSet :=
  ⟨{ toOpenPartialHomeomorph := (e.trans (Homeomorph.prodComm _ _)).toOpenPartialHomeomorph
     baseSet := univ
     open_baseSet := isOpen_univ
     source_eq := rfl
     target_eq := by simp
     proj_toFun := fun x _ => he x }, mem_univ b⟩

/-- The fibres of a bundle over a connected space are homeomorphic. -/
theorem exists_trivialization_fibre {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [PreconnectedSpace B] {p : X → B} (h : ∀ b, ∃ (Y : Type u) (_ : TopologicalSpace Y)
      (e : Bundle.Trivialization Y p), b ∈ e.baseSet) (a b : B) :
    ∃ e : Bundle.Trivialization (p ⁻¹' {a}) p, b ∈ e.baseSet := by
  have key : ∀ s t : B, Nonempty ((p ⁻¹' {s}) ≃ₜ (p ⁻¹' {t})) :=
    PreconnectedSpace.induction₂' _ (fun s => by
      obtain ⟨Y, _, e, hs⟩ := h s
      filter_upwards [e.open_baseSet.mem_nhds hs] with t ht
      have φ := (e.preimageSingletonHomeomorph hs).trans (e.preimageSingletonHomeomorph ht).symm
      exact ⟨⟨φ⟩, ⟨φ.symm⟩⟩) ⟨fun _ _ _ ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩
  obtain ⟨Y, _, e, hb⟩ := h b
  obtain ⟨φ⟩ := key b a
  exact ⟨e.transFiberHomeomorph ((e.preimageSingletonHomeomorph hb).symm.trans φ), hb⟩

/-- A bundle over an open interval is a product. -/
theorem exists_homeomorph_prod {X : Type u} [TopologicalSpace X] {s : Set ℝ} (ho : IsOpen s)
    (hs : s.OrdConnected) {p : X → s} (h : ∀ t, ∃ (Y : Type u) (_ : TopologicalSpace Y)
      (e : Bundle.Trivialization Y p), t ∈ e.baseSet) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (e : X ≃ₜ Y × s), ∀ x, (e x).2 = p x := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have : IsEmpty X := ⟨fun x => (p x).2⟩
    exact ⟨PEmpty, inferInstance, Homeomorph.empty, isEmptyElim⟩
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs.isPreconnected
  obtain ⟨σ⟩ := OpenArc.nonempty_homeomorph_of_isOpen_isConnected ho ⟨hne, hs.isPreconnected⟩
  obtain ⟨φ, hφ⟩ := Bundle.Trivialization.exists_homeomorph_of_forall_exists_mem_baseSet
    (proj := σ ∘ p) fun b =>
      let ⟨e, he⟩ := exists_trivialization_fibre h ⟨_, hne.some_mem⟩ (σ.symm b)
      ⟨e.homeomorphComp σ, he⟩
  refine ⟨_, inferInstance, φ.trans ((Homeomorph.prodComm _ _).trans
    ((Homeomorph.refl _).prodCongr σ.symm)), fun x => ?_⟩
  exact (congrArg σ.symm (hφ x)).trans (σ.symm_apply_apply _)

/-- Over a set without values a function is a bundle with an empty fibre. -/
theorem exists_trivialization_of_forall_notMem {n : ℕ} {W : Type u} [TopologicalSpace W]
    {f : C(W, ℝ)} {s : Set ℝ} (h : ∀ x, f x ∉ s) (t : s) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (e : Bundle.Trivialization Y (s.restrictPreimage f)),
      IsCollarGluing.IsManifold n Y ∧ t ∈ e.baseSet := by
  have : IsEmpty (f ⁻¹' s) := ⟨fun x => h _ x.2⟩
  obtain ⟨e, he⟩ := exists_trivialization (p := s.restrictPreimage f) (Y := PEmpty.{u + 1})
    Homeomorph.empty isEmptyElim t
  exact ⟨PEmpty, inferInstance, e, ⟨inferInstance, inferInstance, ⟨ChartedSpace.empty _ _⟩⟩, he⟩

/-- A disk in the line is a finitary manifold. -/
theorem isGluedManifold_of_isDiscLike {U : Set ℝ} (hU : IntervalOp.IsDiscLike univ U) :
    IsGluedManifold 1 U := by
  obtain ⟨k, I, hI, hd, rfl⟩ := hU
  refine .of_disjoint_cover (fun i => (Subtype.val ⁻¹' I i : Set (⋃ j, I j)))
    (fun i => (IntervalOp.isBasic_univ_iff.1 (hI i)).2.2.preimage continuous_subtype_val)
    (fun _ _ hij => (hd hij).preimage _) ?_ fun i => ?_
  · exact eq_univ_of_forall fun x => mem_iUnion.2 ((mem_iUnion.1 x.2).imp fun _ h => h)
  obtain ⟨hne, hc, ho⟩ := IntervalOp.isBasic_univ_iff.1 (hI i)
  obtain ⟨e⟩ := OpenArc.nonempty_homeomorph_of_isOpen_isConnected ho ⟨hne, hc.isPreconnected⟩
  exact .disks 1 ((((Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (s := I i) fun x hx =>
    ⟨⟨x, mem_iUnion.2 ⟨i, hx⟩⟩, rfl⟩).trans e).trans ((EuclideanSpace.equiv (Fin 1)
      ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)).symm).trans
        (Homeomorph.uniqueProd (Fin 1) _).symm)

/-- The function that collapses the interval `[0, 1]` to the point `0`, and that moves the numbers
greater than `1` down by `1`. -/
def collapse : C(ℝ, ℝ) :=
  ⟨fun x => min x 0 + max (x - 1) 0, by fun_prop⟩

theorem monotone_collapse : Monotone collapse := fun _ _ h =>
  add_le_add (min_le_min_right _ h) (max_le_max_right _ (sub_le_sub_right h 1))

theorem surjective_collapse : Function.Surjective collapse := fun t => by
  rcases le_total t 0 with h | h
  · exact ⟨t, by simp [collapse, h, h.trans zero_le_one]⟩
  · exact ⟨t + 1, by simp [collapse, h, add_nonneg h zero_le_one]⟩

theorem isBasic_preimage_collapse {I : Set ℝ} (hI : IntervalOp.IsBasic univ I) :
    IntervalOp.IsBasic univ (collapse ⁻¹' I) := by
  obtain ⟨hne, hc, ho⟩ := IntervalOp.isBasic_univ_iff.1 hI
  exact IntervalOp.isBasic_univ_iff.2 ⟨hne.preimage surjective_collapse,
    hc.preimage_mono monotone_collapse, ho.preimage collapse.continuous⟩

/-- The preimages of disks under the collapse are disks, and finitary manifolds. -/
theorem isGluedManifold_preimage_collapse {U : Set ℝ} (hU : IntervalOp.IsDiscLike univ U) :
    IsGluedManifold 1 (collapse ⁻¹' U) := by
  obtain ⟨k, I, hI, hd, rfl⟩ := hU
  exact isGluedManifold_of_isDiscLike ⟨k, _, fun i => isBasic_preimage_collapse (hI i),
    fun _ _ hij => (hd hij).preimage _, preimage_iUnion⟩

/-- The preimages of isotopy equivalences under the collapse are isotopy equivalences. -/
theorem isIsotopyEquivalence_preimage_collapse {U V : Set ℝ}
    (h : IntervalOp.IsIsotopyEquivalence univ U V) :
    IntervalOp.IsIsotopyEquivalence univ (collapse ⁻¹' U) (collapse ⁻¹' V) := by
  obtain ⟨k, I, I', hI, hd, rfl, rfl⟩ := h
  refine ⟨k, _, _, fun i => ⟨isBasic_preimage_collapse (hI i).1,
    isBasic_preimage_collapse (hI i).2.1, preimage_mono (hI i).2.2.1, fun x _ hx => ?_⟩,
    fun _ _ hij => (hd hij).preimage _, preimage_iUnion, preimage_iUnion⟩
  exact hx.elim (fun h => (not_isBot x fun y => h.2 (mem_univ y)).elim)
    fun h => (not_isTop x fun y => h.2 (mem_univ y)).elim

/-- The preimages of disks under the collapse are locally constant. -/
theorem isLocallyConstant_collapse (hW : IsGluedManifold 1 ℝ) : IntervalOp.IsLocallyConstant univ
    (GluedExcision.preimageMap (P := finitaryClass 1) (M := ⟨TopCat.of ℝ, hW⟩) collapse
      fun _ => isGluedManifold_preimage_collapse) := by
  intro U V hUV
  have h := isIsotopyEquivalence_preimage_collapse hUV
  let e : ((ContinuousMap.id ℝ) ⁻¹' interior univ) ≃ₜ Unit × interior (univ : Set ℝ) :=
    (Homeomorph.uniqueProd Unit _).symm
  let M : GluedHomology.Mfld (finitaryClass 1) := ⟨TopCat.of ℝ, hW⟩
  let A : IntervalOp.Disc.{0} univ := ⟨⟨U, hUV.isDiscLike_left⟩⟩
  let B : IntervalOp.Disc.{0} univ := ⟨⟨V, hUV.isDiscLike_right⟩⟩
  let a : A ⟶ B := ⟨⟨hUV.subset⟩⟩
  let A' : IntervalOp.Disc.{0} univ := ⟨⟨_, h.isDiscLike_left⟩⟩
  let B' : IntervalOp.Disc.{0} univ := ⟨⟨_, h.isDiscLike_right⟩⟩
  let a' : A' ⟶ B' := ⟨⟨h.subset⟩⟩
  refine isInvertibleEdge_of_edge_eq ?_
    (GluedExcision.isInvertibleEdge_map_preimageMap (M := M) (p := ContinuousMap.id ℝ)
      (fun _ => isGluedManifold_of_isDiscLike) ordConnected_univ (e := e) (fun _ => rfl)
      (fun _ => mem_univ _) h)
  refine (GluedExcision.preimageMap_app_mk₁ (M := M) (ContinuousMap.id ℝ) _
    ((IntervalOp.Disc.single univ).map a')).trans (Eq.trans ?_
      (GluedExcision.preimageMap_app_mk₁ (M := M) collapse _
        ((IntervalOp.Disc.single univ).map a)).symm)
  rfl

end ComparisonTheorems.IntervalModules
