import Canon.Lemmas.Links2.FlatPair.IntervalProduct
import Canon.Other.Proofs.Lemmas.Topology.FlatBox
import Canon.Published2.FlatPair.Chart
import Mathlib.Analysis.Complex.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Flat boxes and submanifolds of codimension two

The proofs describe a locally flat subset `D` of codimension two through flat boxes: open sets with
a homeomorphism onto a product of intervals that turns `D` into the vanishing of two coordinates,
whose intervals are neighbourhoods of zero (`Canon.IsFlatBox`).  Officially `D` is a submanifold:
near each of its points it is a coordinate plane of codimension two in `ℝⁿ`, or in a half-space of
`ℝⁿ` if the point lies on the boundary (`TopManifold.HasFlatChartAt`,
`TopManifold.HasBoundaryChartAt`).  The two descriptions agree.  Flat boxes may have corners, which
are straightened.  They have no boundary points of `D` in the interior of the space, so the third
kind of submanifold charts does not occur.

## Main results

* `isFlatBox_source`: the domain of a flat chart with values in `ℂ × H`
  (`Published2.FlatPair.IsFlatChart`) is a flat box if its image is a rectangle about `0` times `H`,
  for a product `H` of intervals.
* `exists_isFlatChart`: conversely a flat box is the domain of a flat chart, up to points away from
  `D`, which have to be left out if an interval of the two coordinates is not open.
* `hasFlatBoxes_iff`: arbitrarily small flat boxes about each point of `D` exist exactly when each
  point of `D` has a submanifold chart of codimension two.
* `isProperSubmanifold_iff`: in a topological manifold the closed subsets with flat boxes are the
  proper submanifolds of codimension two.
-/

open Set Topology Published2.FlatPair
open scoped Manifold

noncomputable section

namespace Published2.Links.FlatPair

/-- The coordinates of `ℝⁿ`, two of them as a complex number and the others as a point of `ℝᵏ`. -/
def coordinates {k n : ℕ} (σ : Option (Option (Fin k)) ≃ Fin n) :
    ℂ × (Fin k → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun p i := (σ.symm i).elim p.1.re fun o => o.elim p.1.im p.2
  invFun x := (⟨x (σ none), x (σ (some none))⟩, fun j => x (σ (some (some j))))
  left_inv p := by ext <;> simp
  right_inv x := by
    funext i
    obtain ⟨o, rfl⟩ := σ.surjective i
    rcases o with _ | _ | j <;> simp
  continuous_toFun := continuous_pi fun i => by
    obtain ⟨o, rfl⟩ := σ.surjective i
    rcases o with _ | _ | j <;> simp <;> fun_prop
  continuous_invFun := ((Complex.equivRealProdCLM.symm.continuous.comp
    (.prodMk (continuous_apply _) (continuous_apply _)))).prodMk
      (continuous_pi fun j => continuous_apply _)

/-- The values of the coordinates. -/
theorem coordinates_apply {k n : ℕ} (σ : Option (Option (Fin k)) ≃ Fin n) (p : ℂ × (Fin k → ℝ))
    (o : Option (Option (Fin k))) :
    coordinates σ p (σ o) = o.elim p.1.re fun o => o.elim p.1.im p.2 :=
  congrArg (fun o : Option (Option (Fin k)) => o.elim p.1.re fun o => o.elim p.1.im p.2)
    (σ.symm_apply_apply o)

/-- Any two different coordinates of `ℝⁿ` can be taken for the complex one. -/
theorem exists_equiv {n : ℕ} {a b : Fin n} (h : a ≠ b) :
    ∃ (k : ℕ) (σ : Option (Option (Fin k)) ≃ Fin n), σ none = a ∧ σ (some none) = b := by
  classical
  obtain ⟨k, ⟨f⟩⟩ := Finite.exists_equiv_fin {j : {i // i ≠ a} // j ≠ ⟨b, h.symm⟩}
  exact ⟨k, (Equiv.optionCongr ((Equiv.optionCongr f.symm).trans
    (Equiv.optionSubtypeNe (⟨b, h.symm⟩ : {i // i ≠ a})))).trans (Equiv.optionSubtypeNe a),
    rfl, rfl⟩

variable {X : Type*} [TopologicalSpace X] {D V : Set X}

/-- The part of a flat chart over a product of intervals is a flat box. -/
theorem isFlatBox_preimage {k : ℕ} {K L : Fin k → Set ℝ} {P Q : Set ℝ}
    {e : OpenPartialHomeomorph X (ℂ × univ.pi K)} (he : IsFlatChart D e) (hP : Convex ℝ P)
    (hQ : Convex ℝ Q) (hL : ∀ i, Convex ℝ (L i)) (hP0 : P ∈ 𝓝 0) (hQ0 : Q ∈ 𝓝 0)
    (hLK : ∀ i, L i ⊆ K i) {O : Set (ℂ × univ.pi K)} (hO : IsOpen O) (hOe : O ⊆ e.target)
    (h : ∀ p, p ∈ O ↔ p.1.re ∈ P ∧ p.1.im ∈ Q ∧ ∀ i, (p.2 : Fin k → ℝ) i ∈ L i) :
    Canon.IsFlatBox D (e.source ∩ e ⁻¹' O) := by
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (Option (Option (Fin k)))
  let J : Fin n → Set ℝ := fun i => (σ.symm i).elim P fun o => o.elim Q L
  let g : ↥(e.source ∩ e ⁻¹' O) → Fin n → ℝ := fun y => coordinates σ ((e y).1, (e y).2)
  have hg : IsEmbedding g := (coordinates σ).isEmbedding.comp
    ((IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp (IsEmbedding.subtypeVal.comp
      (e.toHomeomorphSourceTarget.isEmbedding.comp (IsEmbedding.inclusion inter_subset_left))))
  have hrange : range g = univ.pi J := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨y, rfl⟩ i -
      have hy := (h _).1 y.2.2
      obtain ⟨o, rfl⟩ := σ.surjective i
      rcases o with _ | _ | j <;> simp [J, g, coordinates_apply, hy]
    · have hJ : ∀ o, x (σ o) ∈ o.elim P fun o => o.elim Q L := fun o => by
        simpa [J] using hx (σ o) trivial
      let p : ℂ × univ.pi K := (⟨x (σ none), x (σ (some none))⟩,
        ⟨fun j => x (σ (some (some j))), fun j _ => hLK j (hJ (some (some j)))⟩)
      have hp : p ∈ O := (h p).2 ⟨hJ none, hJ (some none), fun j => hJ (some (some j))⟩
      have hr := e.right_inv (hOe hp)
      refine ⟨⟨e.symm p, e.map_target (hOe hp), by rwa [mem_preimage, hr]⟩, ?_⟩
      show coordinates σ ((e (e.symm p)).1, (e (e.symm p)).2) = x
      rw [hr]
      exact (coordinates σ).apply_symm_apply x
  refine ⟨e.isOpen_inter_preimage hO, n, J, σ none, σ (some none),
    hg.toHomeomorph.trans (Homeomorph.setCongr hrange), by simp, fun i => ?_, ?_, ?_, fun y => ?_⟩
  · obtain ⟨o, rfl⟩ := σ.surjective i
    rcases o with _ | _ | j <;> simp [J, hP, hQ, hL]
  · simpa [J] using hP0
  · simpa [J] using hQ0
  · have hy : ∀ o, g y (σ o) = _ := coordinates_apply σ ((e y).1, (e y).2)
    refine (he y.2.1).symm.trans (Iff.trans ?_ (and_congr (iff_of_eq (congrArg (· = (0 : ℝ))
      (hy none).symm)) (iff_of_eq (congrArg (· = (0 : ℝ)) (hy (some none)).symm))))
    simp [Complex.ext_iff]

/-- The domain of a flat chart whose image is a rectangle about `0` times a product of intervals is
a flat box. -/
theorem isFlatBox_source {k : ℕ} {K : Fin k → Set ℝ} {P Q : Set ℝ}
    {e : OpenPartialHomeomorph X (ℂ × univ.pi K)} (he : IsFlatChart D e) (hP : Convex ℝ P)
    (hQ : Convex ℝ Q) (hK : ∀ i, Convex ℝ (K i)) (hP0 : P ∈ 𝓝 0) (hQ0 : Q ∈ 𝓝 0)
    (h : e.target = (P ×ℂ Q) ×ˢ univ) : Canon.IsFlatBox D e.source := by
  have := isFlatBox_preimage he hP hQ hK hP0 hQ0 (fun _ => subset_rfl) e.open_target subset_rfl
    fun p => by
      rw [h]
      exact ⟨fun hp => ⟨hp.1.1, hp.1.2, fun i => p.2.2 i trivial⟩,
        fun hp => ⟨⟨hp.1, hp.2.1⟩, trivial⟩⟩
  rwa [inter_eq_left.2 (show e.source ⊆ e ⁻¹' e.target from e.mapsTo)] at this

/-- About every point of `D` in a flat chart modelled on a product of intervals there are
arbitrarily small flat boxes. -/
theorem exists_isFlatBox {k : ℕ} {K : Fin k → Set ℝ} (hK : ∀ i, Convex ℝ (K i))
    {e : OpenPartialHomeomorph X (ℂ × univ.pi K)} (he : IsFlatChart D e) {x : X}
    (hx : x ∈ e.source) (hxD : x ∈ D) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ V ⊆ U, x ∈ V ∧ Canon.IsFlatBox D V := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (e.open_target.mem_nhds (e.map_source hx)) (e.tendsto_symm hx hU))
  have hx0 : (e x).1 = 0 := ((he hx).2 hxD).1
  let q : Fin k → ℝ := (e x).2
  let O : Set (ℂ × univ.pi K) := {p | |p.1.re| < r / 2 ∧ |p.1.im| < r / 2 ∧
    ∀ i, |(p.2 : Fin k → ℝ) i - q i| < r}
  have hO : IsOpen O := by
    refine (isOpen_lt (by fun_prop) continuous_const).and
      ((isOpen_lt (by fun_prop) continuous_const).and ?_)
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt ((((continuous_apply i).comp
      continuous_subtype_val).comp continuous_snd).sub continuous_const).abs continuous_const
  have hOball : O ⊆ Metric.ball (e x) r := fun p hp => by
    refine max_lt ?_ ((dist_pi_lt_iff hr).2 hp.2.2)
    rw [hx0, dist_zero_right]
    linarith [Complex.norm_le_abs_re_add_abs_im p.1, hp.1, hp.2.1]
  refine ⟨e.source ∩ e ⁻¹' O, fun y hy => ?_, ⟨hx, ?_⟩, isFlatBox_preimage he
    (P := Ioo (-(r / 2)) (r / 2)) (Q := Ioo (-(r / 2)) (r / 2))
    (L := fun i => K i ∩ Ioo (q i - r) (q i + r)) (convex_Ioo _ _) (convex_Ioo _ _)
    (fun i => (hK i).inter (convex_Ioo _ _)) (Ioo_mem_nhds (by linarith) (by linarith))
    (Ioo_mem_nhds (by linarith) (by linarith)) (fun i => inter_subset_left) hO
    (fun p hp => (hball (hOball hp)).1) fun p => ?_⟩
  · have := (hball (hOball hy.2)).2
    rwa [mem_preimage, e.left_inv hy.1] at this
  · simp [O, hx0, q, hr]
  · have hK' : ∀ i, (p.2 : Fin k → ℝ) i ∈ K i := fun i => p.2.2 i trivial
    simp [O, abs_lt, hK', sub_lt_iff_lt_add', neg_lt_sub_iff_lt_add]

/-- A nonempty flat box contains the domain of a flat chart modelled on a product of intervals, and
this domain contains all points of `D` in the box. -/
theorem exists_isFlatChart (h : Canon.IsFlatBox D V) (hV : V.Nonempty) :
    ∃ (k : ℕ) (K : Fin k → Set ℝ) (e : OpenPartialHomeomorph X (ℂ × univ.pi K)),
      (∀ i, Convex ℝ (K i)) ∧ IsFlatChart D e ∧ e.source ⊆ V ∧ D ∩ V ⊆ e.source := by
  obtain ⟨hVo, n, J, a, b, f, hab, hJ, ha, hb, hD⟩ := h
  obtain ⟨k, σ, rfl, rfl⟩ := exists_equiv hab
  let K : Fin k → Set ℝ := fun j => J (σ (some (some j)))
  let g : V → ℂ × univ.pi K := fun y =>
    (⟨(f y : Fin n → ℝ) (σ none), (f y : Fin n → ℝ) (σ (some none))⟩,
      ⟨fun j => (f y : Fin n → ℝ) (σ (some (some j))), fun j _ => (f y).2 _ trivial⟩)
  have hg : IsEmbedding g := ((IsEmbedding.id.prodMap IsEmbedding.subtypeVal).of_comp_iff).1
    ((coordinates σ).symm.isEmbedding.comp (IsEmbedding.subtypeVal.comp f.isEmbedding))
  let O : Set (ℂ × univ.pi K) := {p | p.1.re ∈ interior (J (σ none)) ∧
    p.1.im ∈ interior (J (σ (some none)))}
  have hO : IsOpen O := (isOpen_interior.preimage (Complex.continuous_re.comp continuous_fst)).inter
    (isOpen_interior.preimage (Complex.continuous_im.comp continuous_fst))
  have hOg : ∀ p ∈ O, ∃ y, g y = p := fun p hp => by
    refine ⟨f.symm ⟨coordinates σ (p.1, p.2), fun i _ => ?_⟩, ?_⟩
    · obtain ⟨o, rfl⟩ := σ.surjective i
      rw [coordinates_apply]
      rcases o with _ | _ | j
      exacts [interior_subset hp.1, interior_subset hp.2, p.2.2 j trivial]
    · ext <;> simp [g, coordinates_apply]
  have hO0 : ∀ p : ℂ × univ.pi K, p.1 = 0 → p ∈ O := fun p hp => by
    simp [O, hp, mem_interior_iff_mem_nhds, ha, hb]
  let j : g ⁻¹' O → X := fun y => y.1
  have hj : IsOpenEmbedding j := hVo.isOpenEmbedding_subtypeVal.comp
    (hO.preimage hg.continuous).isOpenEmbedding_subtypeVal
  let g₀ : g ⁻¹' O → ℂ × univ.pi K := fun y => g y
  have hg₀ : IsOpenEmbedding g₀ := ⟨hg.comp IsEmbedding.subtypeVal, by
    convert hO
    refine Subset.antisymm (range_subset_iff.2 fun y => y.2) fun p hp => ?_
    obtain ⟨y, rfl⟩ := hOg p hp
    exact ⟨⟨y, hp⟩, rfl⟩⟩
  have : Nonempty (g ⁻¹' O) := by
    obtain ⟨v, hv⟩ := hV
    obtain ⟨y, hy⟩ := hOg (0, (g ⟨v, hv⟩).2) (hO0 _ rfl)
    exact ⟨⟨y, by rw [mem_preimage, hy]; exact hO0 _ rfl⟩⟩
  let e := (hj.toOpenPartialHomeomorph j).symm.trans (hg₀.toOpenPartialHomeomorph g₀)
  have hej : ∀ y, e (j y) = g y := fun y => congrArg g₀ hj.toOpenPartialHomeomorph_left_inv
  have hes : e.source = range j := by
    simp [e]
  refine ⟨k, K, e, fun i => hJ _, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := hes ▸ hx
    rw [hej]
    refine Iff.trans ?_ (hD y).symm
    simp [g, Complex.ext_iff]
  · rw [hes]
    exact range_subset_iff.2 fun y => y.1.2
  · rw [hes]
    refine ⟨⟨⟨x, hx.2⟩, hO0 _ ?_⟩, rfl⟩
    obtain ⟨h1, h2⟩ := (hD ⟨x, hx.2⟩).1 hx.1
    exact Complex.ext h1 h2

open TopManifold

/-- Charts of type (α) for a subset pull back along charts that carry another subset to it. -/
theorem hasFlatChartAt_of_isImage {Z : Type*} [TopologicalSpace Z] {n k : ℕ} {T : Set Z}
    {e : OpenPartialHomeomorph X Z} (he : e.IsImage D T) {x : X} (hx : x ∈ e.source)
    (h : HasFlatChartAt n k T (e x)) : HasFlatChartAt n k D x := by
  obtain ⟨Φ, hxΦ, hΦ⟩ := h
  exact ⟨e.trans Φ, ⟨hx, hxΦ⟩, OpenPartialHomeomorph.IsImage.image_eq fun y hy =>
    (OpenPartialHomeomorph.IsImage.of_image_eq hΦ hy.2).trans (he hy.1)⟩

/-- Charts of type (β) for a subset pull back along charts that carry another subset to it. -/
theorem hasBoundaryChartAt_of_isImage {Z : Type*} [TopologicalSpace Z] {n k : ℕ} [NeZero n]
    {T : Set Z} {e : OpenPartialHomeomorph X Z} (he : e.IsImage D T) {x : X} (hx : x ∈ e.source)
    (h : HasBoundaryChartAt n k T (e x)) : HasBoundaryChartAt n k D x := by
  obtain ⟨hk, Φ, hxΦ, h0, hΦ⟩ := h
  exact ⟨hk, e.trans Φ, ⟨hx, hxΦ⟩, h0, OpenPartialHomeomorph.IsImage.image_eq fun y hy =>
    (OpenPartialHomeomorph.IsImage.of_image_eq hΦ hy.2).trans (he hy.1)⟩

/-- A point of `D` in a flat chart modelled on a product of intervals has a chart of a submanifold
of codimension two, of type (α) or (β). -/
theorem exists_submanifoldChart {k : ℕ} {K : Fin k → Set ℝ} (hK : ∀ i, Convex ℝ (K i))
    {e : OpenPartialHomeomorph X (ℂ × univ.pi K)} (he : IsFlatChart D e) {x : X}
    (hx : x ∈ e.source) (hxD : x ∈ D) :
    ∃ m, HasFlatChartAt (m + 2) m D x ∨ HasBoundaryChartAt (m + 2) m D x := by
  obtain ⟨m, hm⟩ := exists_isTopologicalManifold_pi hK
  let φ : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hφ : φ 0 = 0 := map_zero Complex.orthonormalBasisOneI.repr
  have he' : (e.transHomeomorph (.prodComm _ _)).IsImage D (univ ×ˢ {0}) := fun y hy => by
    rw [← he hy]
    simp
  have hex : e.transHomeomorph (.prodComm _ _) x = ((e x).2, 0) :=
    Prod.ext rfl ((he hx).2 hxD).1
  refine ⟨m, ?_⟩
  rcases eq_or_ne m 0 with rfl | h
  · obtain ⟨ψ, hψ⟩ := hm.exists_chart_zero (e x).2
    exact .inl (hasFlatChartAt_of_isImage he' hx (hex ▸
      hasFlatChartAt_prod_singleton ψ φ.toOpenPartialHomeomorph hψ (mem_univ _) hφ))
  · have : NeZero m := ⟨h⟩
    have := isProperSubmanifold_prod_singleton_of_halfSpace (k := m) (m := 2) (p := (0 : ℂ))
      hm.exists_halfSpace_chart ⟨φ.toOpenPartialHomeomorph, mem_univ _⟩
    exact (this.2.2 ((e x).2, 0) ⟨mem_univ _, rfl⟩).imp
      (fun h => hasFlatChartAt_of_isImage he' hx (hex ▸ h))
      fun h => hasBoundaryChartAt_of_isImage he' hx (hex ▸ h)

/-- The points of `ℝᵏ⁺²` whose first `k` coordinates lie in given sets, with the last two
coordinates as a complex number. -/
def slabHomeomorph {k : ℕ} (K : Fin k → Set ℝ) :
    {y : EuclideanSpace ℝ (Fin (k + 2)) | ∀ i : Fin k, y (i.castAdd 2) ∈ K i} ≃ₜ
      ℂ × univ.pi K where
  toFun y := (⟨y.1 (Fin.natAdd k 0), y.1 (Fin.natAdd k 1)⟩,
    ⟨fun i => y.1 (i.castAdd 2), fun i _ => y.2 i⟩)
  invFun p := ⟨euclideanAppend k 2 (WithLp.toLp 2 p.2.1, !₂[p.1.re, p.1.im]), fun i => by
    rw [euclideanAppend_apply, Fin.append_left]
    exact p.2.2 i trivial⟩
  left_inv y := Subtype.ext <| by
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [euclideanAppend_apply, Fin.append_left]
    · rw [euclideanAppend_apply, Fin.append_right]
      fin_cases i <;> rfl
  right_inv p := by
    refine Prod.ext (Complex.ext ?_ ?_) (Subtype.ext (funext fun i => ?_))
    · exact Fin.append_right _ _ (0 : Fin 2)
    · exact Fin.append_right _ _ (1 : Fin 2)
    · exact Fin.append_left _ _ i
  continuous_toFun := (Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun y : {y : EuclideanSpace ℝ (Fin (k + 2)) |
      ∀ i : Fin k, y (i.castAdd 2) ∈ K i} => (y.1 (Fin.natAdd k 0), y.1 (Fin.natAdd k 1)))).prodMk
      (Continuous.subtype_mk (by fun_prop) _)
  continuous_invFun := Continuous.subtype_mk ((euclideanAppend k 2).continuous.comp
    (by fun_prop)) _

/-- In these coordinates the coordinate plane of codimension two is the axis. -/
theorem slabHomeomorph_fst_eq_zero_iff {k : ℕ} (K : Fin k → Set ℝ)
    (y : {y : EuclideanSpace ℝ (Fin (k + 2)) | ∀ i : Fin k, y (i.castAdd 2) ∈ K i}) :
    (slabHomeomorph K y).1 = 0 ↔ y.1 ∈ coordPlane (k + 2) k := by
  constructor
  · intro h i
    refine Fin.addCases (fun i hi => absurd hi (not_le.2 i.2)) (fun i _ => ?_) i
    fin_cases i
    exacts [congrArg Complex.re h, congrArg Complex.im h]
  · exact fun h => Complex.ext (h _ (Nat.le_add_right k _)) (h _ (Nat.le_add_right k _))

/-- About a point of `D` in a chart that carries `D` to the coordinate plane of codimension two
there are arbitrarily small flat boxes, if its image is given by conditions on the other
coordinates one by one. -/
theorem exists_isFlatBox_of_slab {k : ℕ} {K : Fin k → Set ℝ} (hK : ∀ i, Convex ℝ (K i))
    {Z : Type*} [TopologicalSpace Z]
    (j : Z ≃ₜ {y : EuclideanSpace ℝ (Fin (k + 2)) | ∀ i : Fin k, y (i.castAdd 2) ∈ K i})
    {Φ : OpenPartialHomeomorph X Z} (hΦ : Φ.IsImage D {z | (j z).1 ∈ coordPlane (k + 2) k}) {x : X}
    (hx : x ∈ Φ.source) (hxD : x ∈ D) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ V ⊆ U, x ∈ V ∧ Canon.IsFlatBox D V :=
  exists_isFlatBox hK (e := Φ.transHomeomorph (j.trans (slabHomeomorph K))) (fun y hy => by
    rw [← hΦ hy]
    refine Iff.trans ?_ (slabHomeomorph_fst_eq_zero_iff K _)
    exact and_iff_left (mem_univ _)) hx hxD hU

/-- **Flat boxes and submanifolds of codimension two.**  The subset `D` has arbitrarily small flat
boxes about each of its points exactly when each of its points has a chart of type (α) or (β) of a
submanifold of codimension two. -/
theorem hasFlatBoxes_iff : Canon.HasFlatBoxes D ↔
    ∀ x ∈ D, ∃ k, HasFlatChartAt (k + 2) k D x ∨ HasBoundaryChartAt (k + 2) k D x := by
  refine forall₂_congr fun x hx => ⟨fun h => ?_, ?_⟩
  · obtain ⟨V, -, hxV, hV⟩ := h univ Filter.univ_mem
    obtain ⟨k, K, e, hK, he, -, hDe⟩ := exists_isFlatChart hV ⟨x, hxV⟩
    exact exists_submanifoldChart hK he (hDe ⟨hx, hxV⟩) hx
  · rintro ⟨k, ⟨Φ, hxΦ, hΦ⟩ | ⟨hk, Φ, hxΦ, -, hΦ⟩⟩ U hU
    · exact exists_isFlatBox_of_slab (K := fun _ => univ) (fun _ => convex_univ)
        ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr (by simp)))
        (OpenPartialHomeomorph.IsImage.of_image_eq hΦ) hxΦ hx hU
    · have h0 : (⟨0, hk⟩ : Fin k).castAdd 2 = 0 := rfl
      exact exists_isFlatBox_of_slab (K := fun i => if i = ⟨0, hk⟩ then Ici 0 else univ)
        (fun i => by split_ifs; exacts [convex_Ici 0, convex_univ])
        (Homeomorph.setCongr (s := {y | 0 ≤ y 0}) (by
          ext y
          refine ⟨fun h i => ?_, fun h => by simpa [h0] using h ⟨0, hk⟩⟩
          split_ifs with hi
          exacts [hi ▸ h, mem_univ _]))
        (OpenPartialHomeomorph.IsImage.of_image_eq hΦ) hxΦ hx hU

/-- **Flat boxes in a manifold.**  In a topological manifold of dimension `k + 2` the closed subsets
with arbitrarily small flat boxes about each of their points are the proper submanifolds of
dimension `k`. -/
theorem isProperSubmanifold_iff {k : ℕ} (hX : IsTopologicalManifold (k + 2) X) :
    IsProperSubmanifold (k + 2) k D ↔ IsClosed D ∧ Canon.HasFlatBoxes D := by
  rw [hasFlatBoxes_iff]
  refine ⟨fun h => ⟨h.2.1, fun x hx => ⟨k, h.2.2 x hx⟩⟩, fun ⟨hD, h⟩ =>
    ⟨Nat.le_add_right k 2, hD, fun x hx => ?_⟩⟩
  obtain ⟨m, h⟩ := h x hx
  obtain rfl : m = k := by
    obtain ⟨Ψ, hΨ⟩ := hX.exists_halfSpace_chart x
    have key : m + 2 = k + 2 := by
      rcases h with ⟨Φ, hΦ, -⟩ | ⟨-, Φ, hΦ, -⟩
      · simpa using Brouwer.finrank_eq_of_mem_source (𝓡 (m + 2)) (𝓡∂ (k + 2)) Φ Ψ hΦ hΨ
      · simpa using Brouwer.finrank_eq_of_mem_source (𝓡∂ (m + 2)) (𝓡∂ (k + 2)) Φ Ψ hΦ hΨ
    omega
  exact h

end Published2.Links.FlatPair
