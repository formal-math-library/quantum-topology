import Canon.Bordism.Higher.ClosedTopMorphism
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.ClosedTopExamples

/-!
# The ends and the manifold of a morphism of bordisms

A bordism crosses the intervals of its first direction, so near a point at the height of such an
interval it has points slightly lower and slightly higher, with the same coordinates in the other
directions.  Hence a 1-morphism lies strictly between its two intervals exactly when its two faces
are empty.  Its space is homeomorphic to its manifold in some `ℝ^r × ℝ^(m + 1)`.  If it is closed
it is compact over compact sets of the other directions, so for `m = 0` it is compact.

## Main results

* `FurtherTheory.isClosedMorphism_iff_faces`: closed morphisms are those with empty faces.
* `FurtherTheory.mem_interval_of_mem_support`: there is a single interval in the other directions.
* `FurtherTheory.nonempty_homeomorph_morphismSpace`: the space is the manifold.
* `FurtherTheory.isCompact_of_isClosedMorphism`: closed morphisms are compact over compact sets of
  the other directions.
* `FurtherTheory.compactSpace_of_isClosedMorphism`: with one direction closed morphisms are compact.
* `FurtherTheory.isEmpty_of_compactSpace`: with more directions only empty morphisms are.
* `FurtherTheory.morphism_eq_of_support`: in dimension zero a morphism structured by the point
  has no datum besides its intervals and its points.
* `FurtherTheory.exists_morphism_of_simplex`: every embedded bordism underlies a morphism.
-/

open CategoryTheory Opposite Simplicial Bundle HigherCat Filter
open scoped Topology

noncomputable section

namespace FurtherTheory

open HigherBord

/-- Near a point at the height of an interval of the first direction a bordism has points at every
nearby height, with the same coordinates in the other directions. -/
theorem exists_mem_height {r n m : ℕ} {k : Fin (m + 1) → ℕ} (σ : PBordSimplex r n (m + 1) k 0)
    {x : Total r (m + 1) 0} (hx : x ∈ σ.M) {j}
    (ha : (σ.I 0).a j x.2.2 ≤ x.2.1 0) (hb : x.2.1 0 ≤ (σ.I 0).b j x.2.2) :
    ∀ᶠ t in 𝓝 (x.2.1 0), ∃ y ∈ σ.M, y.2.1 = Function.update x.2.1 0 t := by
  let q : ℝ → ({i : Fin (m + 1) // 0 ≤ i} → ℝ) × ExtSimplex 0 := fun t =>
    (fun i => Function.update x.2.1 0 t i.1, x.2.2)
  have hq : Continuous q := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_const
    exact (continuous_apply i.1).comp
      ((continuous_const (y := x.2.1)).update 0 (continuous_id (X := ℝ)))
  have hq0 : q (x.2.1 0) = upperCoords 0 x.2 := by
    simp only [q, Function.update_eq_self]
    rfl
  filter_upwards [hq.continuousAt.preimage_mem_nhds
    (hq0.symm ▸ σ.image_upperCoords_mem_nhds 0 j hx ha hb)] with t ht
  obtain ⟨y, hy, hyt⟩ := ht
  exact ⟨y, hy, funext fun i => congrFun (congrArg Prod.fst hyt) ⟨i, Fin.zero_le i⟩⟩

/-- The inclusion of `ℝ^r × ℝ^d` in `ℝ^∞ × ℝ^d` is continuous. -/
theorem continuous_toInf {r d l : ℕ} : Continuous (Total.toInf (r := r) (d := d) (l := l)) := by
  refine (continuous_pi fun i => ?_).prodMk continuous_snd
  unfold extendZero
  by_cases h : i < r
  · simp only [dif_pos h]
    exact (continuous_apply _).comp continuous_fst
  · simp only [dif_neg h]
    exact continuous_const

/-- The inclusion of `ℝ^r × ℝ^d` in `ℝ^∞ × ℝ^d` is an embedding. -/
theorem isEmbedding_toInf {r d l : ℕ} :
    _root_.Topology.IsEmbedding (Total.toInf (r := r) (d := d) (l := l)) :=
  Function.LeftInverse.isEmbedding (f := fun y => ((fun i : Fin r => y.1 i), y.2))
    (fun x => Prod.ext (funext fun i => by simp [Total.toInf, extendZero]) rfl)
    (by fun_prop) continuous_toInf

variable {n m : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] (p : PBordStrGamma.Morphism n F E m)

/-- A morphism is the graph of a structured bordism in some `ℝ^r × ℝ^(m + 1)`. -/
theorem exists_strSimplex : ∃ (r : ℕ) (σ : StrSimplex F E r n (m + 1)
      (fun i => (NUpleSimplicialSpace.loopIndex 1 (zeroIndex m) i).len) 0),
    σ.I = p.1.1 ∧ σ.graphInf = p.1.2 0 ∧
      GraphInf.support F E (p.1.2 0) = Total.toInf '' σ.M := by
  obtain ⟨r, h⟩ := p.2.1
  obtain ⟨σ, hI, hG⟩ := h 0
  exact ⟨r, σ, hI, hG, hG ▸ σ.image_graphInf⟩

/-- In each direction but the first the manifold of a morphism lies over a single interval. -/
theorem mem_interval_of_mem_support {y : TotalInf (m + 1) 0}
    (hy : y ∈ GraphInf.support F E (p.1.2 0)) (i : Fin m) :
    (p.1.1 i.succ).a 0 (ExtSimplex.vertex 0) < y.2.1 i.succ ∧
      y.2.1 i.succ < (p.1.1 i.succ).b 0 (ExtSimplex.vertex 0) := by
  obtain ⟨r, σ, hI, -, hM⟩ := exists_strSimplex p
  rw [hM] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hbox := σ.subset_box x hx i.succ
  rw [hI, Subsingleton.elim x.2.2 (ExtSimplex.vertex 0)] at hbox
  exact hbox

/-- The space of a morphism is its manifold in some `ℝ^r × ℝ^(m + 1)`. -/
theorem nonempty_homeomorph_morphismSpace : ∃ (r : ℕ) (σ : StrSimplex F E r n (m + 1)
      (fun i => (NUpleSimplicialSpace.loopIndex 1 (zeroIndex m) i).len) 0),
    σ.I = p.1.1 ∧ σ.graphInf = p.1.2 0 ∧
      Nonempty (σ.M ≃ₜ PBordStrGamma.morphismSpace p) := by
  obtain ⟨r, σ, hI, hG, hM⟩ := exists_strSimplex p
  exact ⟨r, σ, hI, hG,
    ⟨(isEmbedding_toInf.homeomorphImage σ.M).trans (Homeomorph.setCongr hM.symm)⟩⟩

variable (m) in
/-- The map that picks the first interval of the first direction. -/
abbrev firstEnd : zeroIndex (m + 1) ⟶ NUpleSimplicialSpace.loopIndex 1 (zeroIndex m) :=
  fun i => SimplexCategory.const ⦋0⦌ (NUpleSimplicialSpace.loopIndex 1 (zeroIndex m) i) 0

variable (m) in
/-- The map that picks the last interval of the first direction. -/
abbrev lastEnd : zeroIndex (m + 1) ⟶ NUpleSimplicialSpace.loopIndex 1 (zeroIndex m) :=
  fun i => SimplexCategory.const ⦋0⦌ (NUpleSimplicialSpace.loopIndex 1 (zeroIndex m) i)
    (Fin.last _)

/-- The graph of an end of a morphism: its face at the given map. -/
abbrev endGraph (φ : zeroIndex (m + 1) ⟶ NUpleSimplicialSpace.loopIndex 1 (zeroIndex m)) :
    Set (GraphInf F E (m + 1) 0) :=
  ((((PBordStrGamma F E n (m + 1)).obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) p).1.2 0

/-- A morphism lies strictly between its intervals exactly when its source and its target, the
faces at its first and at its last interval, are empty. -/
theorem isClosedMorphism_iff_faces :
    PBordStrGamma.IsClosedMorphism p ↔
      endGraph p (firstEnd m) = ∅ ∧ endGraph p (lastEnd m) = ∅ := by
  constructor
  · intro h
    constructor <;> refine Set.eq_empty_iff_forall_notMem.2 ?_ <;> rintro z ⟨hz, hbox⟩ <;>
      have hb := hbox 0
    · have h1 : z.1.1.2.1 0 < (p.1.1 0).b 0 z.1.1.2.2 := hb.2
      rw [Subsingleton.elim z.1.1.2.2 (ExtSimplex.vertex 0)] at h1
      exact lt_asymm h1 (h _ ⟨z, hz, rfl⟩).1
    · have h1 : (p.1.1 0).a (Fin.last _) z.1.1.2.2 < z.1.1.2.1 0 := hb.1
      rw [Subsingleton.elim z.1.1.2.2 (ExtSimplex.vertex 0)] at h1
      exact lt_asymm h1 (h _ ⟨z, hz, rfl⟩).2
  · rintro ⟨hfirst, hlast⟩ y hy
    obtain ⟨r, σ, hI, hG, hM⟩ := exists_strSimplex p
    rw [hM] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hs : x.2.2 = ExtSimplex.vertex 0 := Subsingleton.elim _ _
    have hxbox := σ.subset_box x hx 0
    rw [hI, hs] at hxbox
    -- a point of the manifold in the open box of an interval gives a point of that face
    have hmem : ∀ (φ : zeroIndex (m + 1) ⟶ NUpleSimplicialSpace.loopIndex 1 (zeroIndex m)),
        ∀ w ∈ σ.M, (p.1.1 0).a ((φ 0).toOrderHom 0) (ExtSimplex.vertex 0) < w.2.1 0 →
        w.2.1 0 < (p.1.1 0).b ((φ 0).toOrderHom 0) (ExtSimplex.vertex 0) →
        endGraph p φ ≠ ∅ := by
      intro φ w hw h1 h2 he
      obtain ⟨z, hz, hzw⟩ : w.toInf ∈ (fun z : GraphInf F E (m + 1) 0 => z.1.1) '' σ.graphInf :=
        σ.image_graphInf ▸ Set.mem_image_of_mem _ hw
      have hz' : z ∈ endGraph p φ := by
        refine ⟨hG ▸ hz, fun i => ?_⟩
        change z.1.1 = w.toInf at hzw
        rw [hzw, show w.toInf.2 = w.2 from rfl, Subsingleton.elim w.2.2 (ExtSimplex.vertex 0)]
        refine Fin.cases ⟨h1, h2⟩ (fun i => ?_) i
        have hbox := σ.subset_box w hw i.succ
        rw [hI, Subsingleton.elim w.2.2 (ExtSimplex.vertex 0)] at hbox
        have hj : ∀ j : Fin ((NUpleSimplicialSpace.loopIndex 1 (zeroIndex m) i.succ).len + 1),
            j = 0 := fun j => Subsingleton.elim (α := Fin 1) j 0
        change (p.1.1 i.succ).a ((φ i.succ).toOrderHom 0) _ < _ ∧
          _ < (p.1.1 i.succ).b ((φ i.succ).toOrderHom 0) _
        rw [hj ((φ i.succ).toOrderHom 0)]
        rwa [hj (Fin.last _)] at hbox
      exact Set.eq_empty_iff_forall_notMem.1 he z hz'
    refine ⟨lt_of_not_ge fun hle => ?_, lt_of_not_ge fun hle => ?_⟩
    · change x.2.1 0 ≤ (p.1.1 0).b 0 (ExtSimplex.vertex 0) at hle
      rcases hle.lt_or_eq with hlt | heq
      · exact hmem (firstEnd m) x hx hxbox.1 hlt hfirst
      · have hlt := (p.1.1 0).lt 0 (ExtSimplex.vertex 0)
        have hev := exists_mem_height σ.toPBordSimplex hx (j := 0)
          (by rw [hI, hs]; exact hxbox.1.le) (by rw [hI, hs]; exact hle)
        obtain ⟨t, ⟨w, hw, hwt⟩, ht⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
          (Ioo_mem_nhdsLT (show (p.1.1 0).a 0 (ExtSimplex.vertex 0) < x.2.1 0 by
            rw [heq]; exact hlt))).exists
        obtain rfl : w.2.1 0 = t := by rw [hwt, Function.update_self]
        exact hmem (firstEnd m) w hw ht.1 (ht.2.trans_eq heq) hfirst
    · change (p.1.1 0).a (Fin.last _) (ExtSimplex.vertex 0) ≤ x.2.1 0 at hle
      rcases hle.lt_or_eq with hlt | heq
      · exact hmem (lastEnd m) x hx hlt hxbox.2 hlast
      · have hlt := (p.1.1 0).lt (Fin.last _) (ExtSimplex.vertex 0)
        have hev := exists_mem_height σ.toPBordSimplex hx (j := Fin.last _)
          (by rw [hI, hs]; exact hle) (by rw [hI, hs]; exact hxbox.2.le)
        obtain ⟨t, ⟨w, hw, hwt⟩, ht⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
          (Ioo_mem_nhdsGT (show x.2.1 0 < (p.1.1 0).b (Fin.last _) (ExtSimplex.vertex 0) by
            rw [← heq]; exact hlt))).exists
        obtain rfl : w.2.1 0 = t := by rw [hwt, Function.update_self]
        exact hmem (lastEnd m) w hw (heq.trans_lt ht.1) ht.2 hlast

/-- A closed morphism is compact over every compact set of the other directions that lies in their
boxes: its manifold is proper over the box. -/
theorem isCompact_of_isClosedMorphism (h : PBordStrGamma.IsClosedMorphism p)
    {K : Set (Fin m → ℝ)} (hK : IsCompact K)
    (hKbox : ∀ t ∈ K, ∀ i, (p.1.1 i.succ).a 0 (ExtSimplex.vertex 0) < t i ∧
      t i < (p.1.1 i.succ).b 0 (ExtSimplex.vertex 0)) :
    IsCompact {y : PBordStrGamma.morphismSpace p | (fun i => y.1.2.1 i.succ) ∈ K} := by
  obtain ⟨r, σ, hI, -, hM⟩ := exists_strSimplex p
  let C : Set ((Fin (m + 1) → ℝ) × ExtSimplex 0) :=
    (fun q : ℝ × (Fin m → ℝ) => (Fin.cons q.1 q.2, ExtSimplex.vertex 0)) ''
      (Set.Icc ((p.1.1 0).b 0 (ExtSimplex.vertex 0))
        ((p.1.1 0).a (Fin.last _) (ExtSimplex.vertex 0)) ×ˢ K)
  have hC : IsCompact C := (isCompact_Icc.prod hK).image (by fun_prop)
  have hsub : C ⊆ boxFamily σ.I := by
    rintro _ ⟨q, ⟨hq0, hq⟩, rfl⟩
    rw [hI]
    refine fun i => Fin.cases ?_ (fun i => ?_) i
    · exact ⟨((p.1.1 0).lt 0 _).trans_le hq0.1, hq0.2.trans_lt ((p.1.1 0).lt (Fin.last _) _)⟩
    · exact hKbox q.2 hq i
  have hCM : ∀ x ∈ σ.M, x.2 ∈ C ↔ (fun i => x.2.1 i.succ) ∈ K := fun x hx => by
    refine ⟨?_, fun hxK => ⟨(x.2.1 0, fun i => x.2.1 i.succ), ⟨?_, hxK⟩,
      Prod.ext (Fin.cons_self_tail x.2.1) (Subsingleton.elim _ _)⟩⟩
    · rintro ⟨q, ⟨-, hq⟩, hqx⟩
      rw [← hqx]
      exact hq
    · have := h x.toInf (hM ▸ Set.mem_image_of_mem _ hx)
      exact ⟨this.1.le, this.2.le⟩
  have hKM : Subtype.val '' {y : PBordStrGamma.morphismSpace p | (fun i => y.1.2.1 i.succ) ∈ K} =
      Total.toInf '' (σ.M ∩ Prod.snd ⁻¹' C) := by
    ext y
    constructor
    · rintro ⟨⟨y, hy⟩, hyK, rfl⟩
      rw [hM] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, ⟨hx, (hCM x hx).2 hyK⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxC⟩, rfl⟩
      exact ⟨⟨x.toInf, hM ▸ Set.mem_image_of_mem _ hx⟩, (hCM x hx).1 hxC, rfl⟩
  exact Subtype.isCompact_iff.2
    ((congrArg IsCompact hKM).mpr ((σ.proper C hsub hC).image continuous_toInf))

/-- With one direction a closed morphism is compact. -/
theorem compactSpace_of_isClosedMorphism (p : PBordStrGamma.Morphism n F E)
    (h : PBordStrGamma.IsClosedMorphism p) : CompactSpace (PBordStrGamma.morphismSpace p) :=
  ⟨isCompact_of_isClosedMorphism p h isCompact_univ fun _ _ i => i.elim0⟩

/-- With a further direction the space of a morphism is compact only if it is empty: over the single
interval of that direction the manifold has points beyond each of its points. -/
theorem isEmpty_of_compactSpace (p : PBordStrGamma.Morphism n F E (m + 1))
    [CompactSpace (PBordStrGamma.morphismSpace p)] : IsEmpty (PBordStrGamma.morphismSpace p) := by
  obtain ⟨r, σ, hI, -, hM⟩ := exists_strSimplex p
  by_contra hne
  rw [not_isEmpty_iff] at hne
  have hf : Continuous fun y : PBordStrGamma.morphismSpace p => y.1.2.1 1 :=
    (continuous_apply _).comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  obtain ⟨⟨y, hy⟩, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  rw [hM] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hbox := σ.subset_box x hx 1
  let q : ℝ → ({i : Fin (m + 1 + 1) // 1 ≤ i} → ℝ) × ExtSimplex 0 := fun t =>
    (fun i => Function.update x.2.1 1 t i.1, x.2.2)
  have hq : Continuous q := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_const
    exact (continuous_apply i.1).comp
      ((continuous_const (y := x.2.1)).update 1 (continuous_id (X := ℝ)))
  have hq1 : q (x.2.1 1) = upperCoords 1 x.2 := by
    simp only [q, Function.update_eq_self]
    rfl
  have hev : ∀ᶠ t in 𝓝 (x.2.1 1), ∃ w ∈ σ.M, upperCoords 1 w.2 = q t := by
    filter_upwards [hq.continuousAt.preimage_mem_nhds
      (hq1.symm ▸ σ.image_upperCoords_mem_nhds 1 0 hx hbox.1.le hbox.2.le)] with t ht using ht
  obtain ⟨t, ⟨w, hw, hwt⟩, ht⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (x.2.1 1)))).exists
  have hwt' : w.2.1 1 = t := (congrFun (congrArg Prod.fst hwt) ⟨1, le_rfl⟩).trans
    (Function.update_self (β := fun _ : Fin (m + 1 + 1) => ℝ) 1 t x.2.1)
  have hle := hmax (a := ⟨w.toInf, hM ▸ Set.mem_image_of_mem _ hw⟩) (Set.mem_univ _)
  exact absurd (hwt' ▸ (ht : x.2.1 1 < t)) (not_lt.2 hle)

/-- In dimension zero, for the point with its zero bundle, a morphism is an embedded bordism: it
has no datum besides its intervals and its points. -/
theorem morphism_eq_of_support
    {p q : PBordStrGamma.Morphism 0 (EuclideanSpace ℝ (Fin 0))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0)))}
    (hI : p.1.1 = q.1.1)
    (hM : GraphInf.support _ _ (p.1.2 0) = GraphInf.support _ _ (q.1.2 0)) : p = q := by
  refine Subtype.ext (Prod.ext hI (funext fun β => ?_))
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨r, σ, -, hσ, -⟩ := exists_strSimplex p
  obtain ⟨r', τ, -, hτ, -⟩ := exists_strSimplex q
  have key : ∀ {r r' : ℕ} {k : Fin (0 + 1) → ℕ}
      (σ : StrSimplex (EuclideanSpace ℝ (Fin 0))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) r 0 (0 + 1) k 0)
      (τ : StrSimplex (EuclideanSpace ℝ (Fin 0))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) r' 0 (0 + 1) k 0),
      GraphInf.support _ _ σ.graphInf ⊆ GraphInf.support _ _ τ.graphInf →
        σ.graphInf ⊆ τ.graphInf := by
    intro r r' k σ τ hsub z hz
    obtain ⟨w, hw, hwz⟩ := hsub ⟨z, hz, rfl⟩
    refine Eq.subst (motive := (· ∈ τ.graphInf)) ?_ hw
    have hzero : ∀ {r : ℕ} (σ : StrSimplex (EuclideanSpace ℝ (Fin 0))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) r 0 (0 + 1) k 0) (z),
        z ∈ σ.graphInf → z.1.2 = 0 := by
      rintro r σ _ ⟨u, rfl⟩
      have : Subsingleton (verticalSpace σ.M u.1.1) :=
        Module.finrank_zero_iff.1 (σ.finrank_verticalSpace u.2.1)
      have hu : u.1.2 = 0 := congrArg Subtype.val
        (Subsingleton.elim (⟨u.1.2, u.2.2⟩ : verticalSpace σ.M u.1.1) 0)
      show (extendZero r u.1.2.1, u.1.2.2) = 0
      rw [hu]
      exact Prod.ext (funext fun i => by simp [extendZero]) rfl
    refine Prod.ext (Prod.ext hwz ((hzero τ w hw).trans (hzero σ z hz).symm)) ?_
    obtain ⟨⟨⟩, v⟩ := w.2
    obtain ⟨⟨⟩, v'⟩ := z.2
    exact TotalSpace.ext rfl (heq_of_eq (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _))
  rw [← hσ, ← hτ] at hM ⊢
  exact (key σ τ hM.le).antisymm (key τ σ hM.ge)

/-- Every embedded bordism with two intervals in the first direction and one in each of the others
underlies a morphism, structured by the tautological bundle of the planes of its surrounding
space. -/
theorem exists_morphism_of_simplex {r : ℕ}
    (σ : PBordSimplex r n (m + 1) (Fin.cons 1 fun _ => 0) 0) :
    ∃ p : PBordStrGamma.Morphism n (EuclideanSpace ℝ (Fin n))
        (RealGrassmannian.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin (m + 1)))) m,
      GraphInf.support _ _ (p.1.2 0) = Total.toInf '' σ.M ∧
        ∀ i s, (p.1.1 i).b 0 s = (σ.I i).b 0 s ∧
          (p.1.1 i).a (Fin.last _) s = (σ.I i).a (Fin.last _) s := by
  suffices h : ∀ (k : Fin (m + 1) → ℕ) (τ : PBordSimplex r n (m + 1) k 0)
      (_ : k = fun i => (NUpleSimplicialSpace.loopIndex 1 (zeroIndex m) i).len),
      ∃ p : PBordStrGamma.Morphism n (EuclideanSpace ℝ (Fin n))
          (RealGrassmannian.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin (m + 1)))) m,
        GraphInf.support _ _ (p.1.2 0) = Total.toInf '' τ.M ∧
          ∀ i s, (p.1.1 i).b 0 s = (τ.I i).b 0 s ∧
            (p.1.1 i).a (Fin.last _) s = (τ.I i).a (Fin.last _) s from
    h _ σ (funext fun i => Fin.cases rfl (fun _ => rfl) i)
  rintro _ τ rfl
  exact ⟨⟨(τ.I, fun _ => τ.gaussStr.graphInf), ⟨r, fun _ => ⟨τ.gaussStr, rfl, rfl⟩⟩,
    Subsingleton.pairwise⟩, τ.gaussStr.image_graphInf, fun _ _ => ⟨rfl, rfl⟩⟩

end FurtherTheory

end
