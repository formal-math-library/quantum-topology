/-
Coordinate two-tori of the flat three-torus as closed bicollared surfaces.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration
import Canon.Lemmas.InstantonFloer.SurfaceOrientation
import Canon.Lemmas.InstantonFloer.TorusAxis

/-!
# Coordinate two-tori of the flat three-torus

A level set `{q | q j = c}` of a coordinate of the flat torus `ℝ³ / ℤ³` is a two-torus with a
product neighbourhood.  It is the simplest closed surface of a closed three-manifold that is
transverse to a link: a coordinate circle in the direction `j` crosses it once, and the circles
in the other directions that miss it stay away from it.

## Main results

* `InstantonFloer.isTransverseSurface_of_homeomorph_prod`: in a space homeomorphic to a product
  `C × T` of a space `C` with a compact space `T` that is locally a plane, the slice over a point
  of `C` with a neighbourhood that is a line is a bicollared surface; it is transverse to every
  set that is a union of finitely many lines of the product near the slice.
* `InstantonFloer.TorusSlice.isTransverseSurface`: the level set `{q | q j = c}` of the flat
  three-torus is transverse to a set which, near the level, consists of the points that agree
  with finitely many points of the level in the two other coordinates.
* `InstantonFloer.TorusSlice.isTransverseSurface_circle`: the two-torus `{q | q 0 = 0}` meets the
  coordinate circle through the origin in the first direction once, transversely.
-/

open Set Topology
open scoped Manifold
open Manifold (FlatTorus)

noncomputable section

namespace InstantonFloer

/-- **Slices of a product are bicollared surfaces.**  Let `h` be a homeomorphism of `Y` onto a
product `C × T`, where `T` is compact, Hausdorff and orientable and every point of `T` lies in
the image of an open embedding of the plane, and let `e` be an open embedding of the line in `C`
with `e 0 = p₀`.  Then
the slice of `Y` over `p₀` is a compact surface with the collar `(x, t) ↦ h⁻¹ (e t, h(x)₂)`.  If
a set `K` consists, over the image of `e`, of the points whose `T`-coordinate is that of a point
of the finite set `F` of the slice, then the slice is transverse to `K` with the points of
intersection `F`. -/
theorem isTransverseSurface_of_homeomorph_prod {Y T : Type} {C : Type*} [TopologicalSpace Y]
    [TopologicalSpace C] [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (h : Y ≃ₜ C × T) {e : ℝ → C}
    (he : IsOpenEmbedding e) {p₀ : C} (hp : e 0 = p₀)
    (hT : ∀ τ : T, ∃ ψ : EuclideanSpace ℝ (Fin 2) → T, IsOpenEmbedding ψ ∧ τ ∈ range ψ)
    (hν : Nonempty (TopManifold.ROrientation ℤ 2 T))
    (K : Set Y) (F : Finset {y : Y | (h y).1 = p₀})
    (hK : ∀ y, (h y).1 ∈ range e → (y ∈ K ↔ ∃ x ∈ F, (h (x : Y)).2 = (h y).2)) :
    IsTransverseSurface K {y : Y | (h y).1 = p₀} F := by
  -- the slice is homeomorphic to `T`
  have hmem : ∀ τ : T, h.symm (p₀, τ) ∈ {y : Y | (h y).1 = p₀} := fun τ => by simp
  let σ : T ≃ₜ {y : Y | (h y).1 = p₀} :=
    { toFun := fun τ => ⟨h.symm (p₀, τ), hmem τ⟩
      invFun := fun x => (h (x : Y)).2
      left_inv := fun τ => by simp
      right_inv := fun x => by
        refine Subtype.ext ?_
        have hx : (h (x : Y)).1 = p₀ := x.2
        have hx' : (p₀, (h (x : Y)).2) = h (x : Y) := Prod.ext hx.symm rfl
        change h.symm (p₀, (h (x : Y)).2) = (x : Y)
        rw [hx', h.symm_apply_apply]
      continuous_toFun :=
        (h.symm.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk hmem
      continuous_invFun := continuous_snd.comp (h.continuous.comp continuous_subtype_val) }
  have hσ : ∀ x : {y : Y | (h y).1 = p₀}, σ.symm x = (h (x : Y)).2 := fun _ => rfl
  refine ⟨?_, nonempty_rOrientation_of_homeomorph σ.symm hν, fun x => ?_,
    fun p => h.symm (e p.2, (h (p.1 : Y)).2), ?_, fun x => ?_, ?_⟩
  · have hS : {y : Y | (h y).1 = p₀} = h.symm '' ({p₀} ×ˢ univ) := by
      rw [h.image_symm]
      ext y
      simp
    rw [hS]
    exact (isCompact_singleton.prod isCompact_univ).image h.symm.continuous
  · obtain ⟨ψ, hψ, u, hu⟩ := hT (σ.symm x)
    exact ⟨σ ∘ ψ, σ.isOpenEmbedding.comp hψ, u, by simp [hu]⟩
  · have hc : (fun p : {y : Y | (h y).1 = p₀} × ℝ => h.symm (e p.2, (h (p.1 : Y)).2)) =
        h.symm ∘ Prod.map e (id : T → T) ∘ Homeomorph.prodComm T ℝ ∘
          (σ.symm.prodCongr (Homeomorph.refl ℝ)) := by
      funext p
      rfl
    rw [hc]
    exact h.symm.isOpenEmbedding.comp ((he.prodMap (IsOpenEmbedding.id (X := T))).comp
      ((Homeomorph.prodComm T ℝ).isOpenEmbedding.comp
        (σ.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding))
  · have hx : (h (x : Y)).1 = p₀ := x.2
    have hx' : (e 0, (h (x : Y)).2) = h (x : Y) := Prod.ext (hp.trans hx.symm) rfl
    change h.symm (e 0, (h (x : Y)).2) = (x : Y)
    rw [hx', h.symm_apply_apply]
  · ext ⟨x, t⟩
    simp only [mem_preimage, mem_prod, Finset.mem_coe, mem_univ, and_true]
    have hr : (h (h.symm (e t, (h (x : Y)).2))).1 ∈ range e := by
      rw [h.apply_symm_apply]
      exact mem_range_self t
    rw [hK (h.symm (e t, (h (x : Y)).2)) hr]
    constructor
    · rintro ⟨x', hx', hxx'⟩
      have h1 : σ.symm x' = σ.symm x := by
        rw [hσ, hσ, hxx']
        simp
      rwa [← σ.symm.injective h1]
    · intro hx
      exact ⟨x, hx, by simp⟩

namespace TorusSlice

/-- The homeomorphism of the product of circles onto the product of its `j`-th factor with the
product of the other factors. -/
def split (j : Fin 3) :
    FlatTorus 3 ≃ₜ AddCircle (1 : ℝ) × (Fin 2 → AddCircle (1 : ℝ)) where
  toFun q := (q j, fun i => q (j.succAbove i))
  invFun p := j.insertNth (α := fun _ => AddCircle (1 : ℝ)) p.1 p.2
  left_inv q := Fin.insertNth_self_removeNth (α := fun _ => AddCircle (1 : ℝ)) j q
  right_inv p := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · exact Fin.insertNth_apply_same (α := fun _ => AddCircle (1 : ℝ)) j p.1 p.2
    · exact Fin.insertNth_apply_succAbove (α := fun _ => AddCircle (1 : ℝ)) j p.1 p.2 i
  continuous_toFun :=
    (continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) j).prodMk
      (continuous_pi fun i =>
        continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) (j.succAbove i))
  continuous_invFun :=
    Continuous.finInsertNth (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) j continuous_fst
      continuous_snd

/-- The first component of `split j` is the `j`-th coordinate. -/
@[simp]
theorem split_apply_fst (j : Fin 3) (q : FlatTorus 3) : (split j q).1 = q j :=
  rfl

/-- The second component of `split j` lists the coordinates other than the `j`-th. -/
@[simp]
theorem split_apply_snd (j : Fin 3) (q : FlatTorus 3) (i : Fin 2) :
    (split j q).2 i = q (j.succAbove i) :=
  rfl

/-- Two real numbers at distance less than one have the same class modulo one only when they
are equal. -/
theorem coe_eq_coe_iff {x y : ℝ} (h : |x - y| < 1) :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) ↔ x = y := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    simp only [zsmul_eq_mul, mul_one] at hn
    rw [← hn] at h
    have h0 : n = 0 := by
      have h1 : ((|n| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
        rw [Int.cast_abs, Int.cast_one]
        exact h
      exact Int.abs_lt_one_iff.1 (Int.cast_lt.1 h1)
    rw [h0] at hn
    simpa [sub_eq_zero] using hn.symm
  · intro h
    exact ⟨0, by simp [h]⟩

/-- A real number of absolute value less than one is an integer only when it is zero. -/
theorem coe_eq_zero_iff {x : ℝ} (h : |x| < 1) : (x : AddCircle (1 : ℝ)) = 0 ↔ x = 0 := by
  have h' : |x - 0| < 1 := by simpa using h
  simpa using coe_eq_coe_iff h'

/-- The open embedding of the line in the circle `ℝ / ℤ` onto the arc of half-length `r`
around the class of `c`. -/
def arcMap (c r : ℝ) (t : ℝ) : AddCircle (1 : ℝ) :=
  ((OpenPartialHomeomorph.univBall c r t : ℝ) : AddCircle (1 : ℝ))

/-- The arc map sends the origin to the class of `c`. -/
theorem arcMap_zero (c r : ℝ) : arcMap c r 0 = (c : AddCircle (1 : ℝ)) := by
  rw [arcMap, OpenPartialHomeomorph.univBall_apply_zero]

/-- The points of the image of the arc map are the classes of the real numbers at distance less
than `r` from `c`. -/
theorem range_arcMap (c : ℝ) {r : ℝ} (hr : 0 < r) :
    range (arcMap c r) = {p | ∃ s : ℝ, |s - c| < r ∧ p = (s : AddCircle (1 : ℝ))} := by
  have h1 : range (OpenPartialHomeomorph.univBall c r) = Metric.ball c r := by
    rw [← OpenPartialHomeomorph.univBall_target c hr,
      ← (OpenPartialHomeomorph.univBall c r).image_source_eq_target,
      OpenPartialHomeomorph.univBall_source, image_univ]
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    have h2 : OpenPartialHomeomorph.univBall c r t ∈ Metric.ball c r := h1 ▸ mem_range_self t
    exact ⟨_, by simpa [Real.dist_eq] using h2, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    have h2 : s ∈ range (OpenPartialHomeomorph.univBall c r) := by
      rw [h1]
      simpa [Real.dist_eq] using hs
    obtain ⟨t, rfl⟩ := h2
    exact ⟨t, rfl⟩

/-- The arc map of half-length at most `1/2` is an open embedding of the line in the circle. -/
theorem isOpenEmbedding_arcMap (c : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) :
    IsOpenEmbedding (arcMap c r) := by
  have hu : IsOpenEmbedding (OpenPartialHomeomorph.univBall c r : ℝ → ℝ) :=
    (OpenPartialHomeomorph.univBall c r).isOpenEmbedding
      (OpenPartialHomeomorph.univBall_source c r)
  have hb : ∀ t : ℝ, |OpenPartialHomeomorph.univBall c r t - c| < r := by
    intro t
    have h2 : OpenPartialHomeomorph.univBall c r t ∈ Metric.ball c r := by
      rw [← OpenPartialHomeomorph.univBall_target c hr]
      exact (OpenPartialHomeomorph.univBall c r).map_source
        (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ t)
    simpa [Real.dist_eq] using h2
  refine ((AddCircle.isLocalHomeomorph_coe (1 : ℝ)).comp
    hu.isLocalHomeomorph).isOpenEmbedding_of_injective fun s t hst => hu.injective ?_
  have h3 : |OpenPartialHomeomorph.univBall c r s - OpenPartialHomeomorph.univBall c r t| < 1 := by
    have h4 := hb s
    have h5 := hb t
    rw [abs_lt] at h4 h5 ⊢
    constructor <;> linarith
  exact (coe_eq_coe_iff h3).1 hst

/-- Every point of the two-torus `(ℝ / ℤ)²` lies in the image of an open embedding of the
plane. -/
theorem exists_isOpenEmbedding_plane (τ : Fin 2 → AddCircle (1 : ℝ)) :
    ∃ ψ : EuclideanSpace ℝ (Fin 2) → (Fin 2 → AddCircle (1 : ℝ)),
      IsOpenEmbedding ψ ∧ τ ∈ range ψ := by
  have hτ : ∀ i, ∃ c : ℝ, (c : AddCircle (1 : ℝ)) = τ i := fun i =>
    QuotientAddGroup.mk_surjective (τ i)
  choose c hc using hτ
  refine ⟨Pi.map (fun i => arcMap (c i) (1 / 2)) ∘ (EuclideanSpace.equiv (Fin 2) ℝ),
    (IsOpenEmbedding.piMap fun i => isOpenEmbedding_arcMap (c i) (by norm_num) le_rfl).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isOpenEmbedding, 0, ?_⟩
  funext i
  simp [Pi.map, arcMap_zero, hc]

/-- **Coordinate two-tori are transverse surfaces.**  Let `K` be a set of points of the flat
three-torus and `F` a finite set of points of the level set `{q | q j = c}` such that, among the
points whose `j`-th coordinate is at distance less than `r ≤ 1/2` from `c`, those of `K` are the
ones agreeing with a point of `F` in the two other coordinates.  Then the level set is a compact
bicollared surface transverse to `K`, which it meets in the points of `F`. -/
theorem isTransverseSurface (j : Fin 3) (c : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2)
    (K : Set (FlatTorus 3)) (F : Finset {q : FlatTorus 3 | q j = (c : AddCircle (1 : ℝ))})
    (hK : ∀ (y : FlatTorus 3) (s : ℝ), |s - c| < r → y j = (s : AddCircle (1 : ℝ)) →
      (y ∈ K ↔ ∃ x ∈ F, ∀ i : Fin 2, (x : FlatTorus 3) (j.succAbove i) = y (j.succAbove i))) :
    IsTransverseSurface K {q : FlatTorus 3 | q j = (c : AddCircle (1 : ℝ))} F := by
  refine isTransverseSurface_of_homeomorph_prod (split j) (isOpenEmbedding_arcMap c hr hr')
    (arcMap_zero c r) exists_isOpenEmbedding_plane nonempty_rOrientation_torus K F fun y hy => ?_
  rw [range_arcMap c hr] at hy
  obtain ⟨s, hs, hys⟩ := hy
  rw [hK y s hs hys]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  constructor
  · intro h
    funext i
    exact h i
  · intro h i
    exact congrFun h i

/-- The two-torus `{q | q 0 = 0}` of the flat three-torus meets the coordinate circle through the
origin in the first direction in one point, transversely. -/
theorem isTransverseSurface_circle :
    ∃ F : Finset {q : FlatTorus 3 | q 0 = 0},
      IsTransverseSurface (range (TorusAxis.circle 0 0)) {q : FlatTorus 3 | q 0 = 0} F ∧
        F.card = 1 := by
  refine ⟨{⟨0, rfl⟩}, ?_, Finset.card_singleton _⟩
  refine isTransverseSurface 0 0 (r := 1 / 2) (by norm_num) le_rfl _ _ fun y s _ _ => ?_
  rw [TorusAxis.range_circle_zero]
  simp only [Finset.mem_singleton, exists_eq_left, Fin.forall_fin_two]
  change y 1 = _ ∧ y 2 = _ ↔ (0 : AddCircle (1 : ℝ)) = y 1 ∧ (0 : AddCircle (1 : ℝ)) = y 2
  simp [eq_comm]

end TorusSlice

end InstantonFloer
