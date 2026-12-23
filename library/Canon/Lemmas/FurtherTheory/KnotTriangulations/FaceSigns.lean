/-
The local signs of glued tetrahedra in an oriented 3-manifold.
-/
import Canon.Lemmas.Ptolemy.SignPairing
import Canon.Lemmas.SpineCalculus.TruncatedSpace

/-!
# Signs of glued tetrahedra

Let a subset of an oriented 3-manifold be triangulated by tetrahedra, some of whose corners may be
cut off.  In the coordinates at the vertices `1`, `2`, `3` each tetrahedron has a local sign at its
barycentre, and the signs of two tetrahedra with a common face differ by `-sign σ`, where `σ` is
the gluing map of the face.

## Main definitions

* `FurtherTheory.TriangulationSigns.pieceMap`: a tetrahedron in the coordinates at `1`, `2`, `3`.

## Main results

* `FurtherTheory.TriangulationSigns.exists_hasLocalSign_pieceMap`: the signs exist.
* `FurtherTheory.TriangulationSigns.sign_side_true`: the signs across a face.
-/

noncomputable section

open Set Topology Filter Ptolemy SpineCalculus
open scoped Manifold

namespace FurtherTheory.TriangulationSigns

open TuraevViro (GluedTetrahedra GlueStep)

variable {M : Type*} [TopologicalSpace M] {S : Set M} (T : GluedTetrahedra ↥S)

/-- The barycentre of a tetrahedron is not cut off. -/
theorem const_mem_truncated (I : Fin 4 → Prop) :
    (fun _ => 1 / 4 : Fin 4 → ℝ) ∈ TuraevViro.truncatedTetrahedron I :=
  ⟨⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_four]⟩, fun _ _ => by norm_num⟩

/-- The map of a tetrahedron in the coordinates at the labels `1, 2, 3`, extended by the value at
the barycentre. -/
def pieceMap (t : T.Tet) (y : EuclideanSpace ℝ (Fin 3)) : M :=
  open scoped Classical in
  if h : simplexPoint y ∈ TuraevViro.truncatedTetrahedron (T.ideal t) then
    (T.homeo (Quot.mk _ ⟨t, ⟨_, h⟩⟩) : M)
  else (T.homeo (Quot.mk _ ⟨t, ⟨_, const_mem_truncated _⟩⟩) : M)

/-- The coordinates of the points of a tetrahedron. -/
def domain (t : T.Tet) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | simplexPoint y ∈ TuraevViro.truncatedTetrahedron (T.ideal t)}

theorem pieceMap_of_mem {t : T.Tet} {y : EuclideanSpace ℝ (Fin 3)} (h : y ∈ domain T t) :
    pieceMap T t y = (T.homeo (Quot.mk _ ⟨t, ⟨simplexPoint y, h⟩⟩) : M) :=
  dif_pos h

theorem continuousOn_pieceMap (t : T.Tet) : ContinuousOn (pieceMap T t) (domain T t) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : Continuous fun y : domain T t =>
      (T.homeo (Quot.mk _ ⟨t, ⟨simplexPoint y.1, y.2⟩⟩) : M) :=
    continuous_subtype_val.comp (T.homeo.continuous.comp (continuous_quot_mk.comp
      ((continuous_sigmaMk (i := t)
        (σ := fun t : T.Tet => ↥(TuraevViro.truncatedTetrahedron (T.ideal t)))).comp
        ((continuous_simplexPoint.comp continuous_subtype_val).subtype_mk _))))
  exact he.congr fun y => (pieceMap_of_mem T y.2).symm

/-- Points with one image are glued in the space of whole tetrahedra. -/
theorem mk_eq_of_pieceMap_eq {t t' : T.Tet} {y y' : EuclideanSpace ℝ (Fin 3)}
    (h : y ∈ domain T t) (h' : y' ∈ domain T t') (e : pieceMap T t y = pieceMap T t' y') :
    (Quot.mk _ ⟨t, ⟨simplexPoint y, h.1⟩⟩ : (pairedGluing T).space) =
      Quot.mk _ ⟨t', ⟨simplexPoint y', h'.1⟩⟩ := by
  rw [pieceMap_of_mem T h, pieceMap_of_mem T h'] at e
  exact congrArg (wholeMap T) (T.homeo.injective (Subtype.ext e))

/-- A point inside a tetrahedron has the image of no other point. -/
theorem eq_of_pieceMap_eq {t t' : T.Tet} {y y' : EuclideanSpace ℝ (Fin 3)}
    (hy : ∀ i, simplexPoint y i ≠ 0) (h : y ∈ domain T t) (h' : y' ∈ domain T t')
    (e : pieceMap T t y = pieceMap T t' y') : t = t' ∧ y = y' := by
  have h1 := TetrahedralGluing.eq_of_mk_eq_of_interior (p := ⟨t, ⟨simplexPoint y, h.1⟩⟩) hy
    (mk_eq_of_pieceMap_eq T h h' e)
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h1
  exact ⟨rfl, simplexPoint_injective (congrArg Subtype.val (eq_of_heq h2))⟩

/-- The points inside a tetrahedron away from its vertices. -/
def coreNhd : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | ∀ i, 0 < simplexPoint y i ∧ simplexPoint y i < 2 / 3}

theorem isOpen_coreNhd : IsOpen coreNhd := by
  simp only [coreNhd, ofPred_forall, ofPred_and]
  have h : ∀ c, Continuous fun y => simplexPoint y c :=
    fun c => (continuous_apply c).comp continuous_simplexPoint
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (h i)).inter (isOpen_lt (h i) continuous_const)

theorem convex_coreNhd : Convex ℝ coreNhd := by
  intro y hy z hz r s hr hs hrs i
  rw [simplexPoint_combination _ _ hrs]
  exact ⟨convex_Ioi (0 : ℝ) (hy i).1 (hz i).1 hr hs hrs,
    convex_Iio (2 / 3 : ℝ) (hy i).2 (hz i).2 hr hs hrs⟩

theorem coreNhd_subset (t : T.Tet) : coreNhd ⊆ domain T t := fun y hy =>
  ⟨⟨fun i => (hy i).1.le, sum_simplexPoint y⟩, fun a _ => (hy a).2.le⟩

theorem injOn_pieceMap (t : T.Tet) : InjOn (pieceMap T t) coreNhd := fun _ hy _ hz e =>
  (eq_of_pieceMap_eq T (fun i => (hy i).1.ne') (coreNhd_subset T t hy) (coreNhd_subset T t hz) e).2

/-- The barycentre in the coordinates at the labels `1, 2, 3`. -/
def centre : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun _ => 1 / 4

theorem simplexPoint_centre (c : Fin 4) : simplexPoint centre c = 1 / 4 :=
  congrFun (simplexPoint_toLp (x := fun _ : Fin 4 => (1 / 4 : ℝ))
    (by norm_num [Fin.sum_univ_four])) c

theorem centre_mem : centre ∈ coreNhd := fun i => by
  rw [simplexPoint_centre]
  norm_num

/-- A neighbourhood of the centre of the face `a`, away from the vertices. -/
def sideNhd (a : Fin 4) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | -(1 / 48) < simplexPoint y a ∧ simplexPoint y a < 1 / 48 ∧
    ∀ c, c ≠ a → 1 / 4 < simplexPoint y c}

variable {a : Fin 4} {σ : Equiv.Perm (Fin 4)}

theorem isOpen_sideNhd : IsOpen (sideNhd a) := by
  simp only [sideNhd, ofPred_and, ofPred_forall]
  have h : ∀ c, Continuous fun y => simplexPoint y c :=
    fun c => (continuous_apply c).comp continuous_simplexPoint
  exact (isOpen_lt continuous_const (h a)).inter ((isOpen_lt (h a) continuous_const).inter
    (isOpen_iInter_of_finite fun c => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (h c)))

theorem convex_sideNhd : Convex ℝ (sideNhd a) := by
  intro y ⟨hy1, hy2, hy3⟩ z ⟨hz1, hz2, hz3⟩ r s hr hs hrs
  simp only [sideNhd, mem_ofPred_eq, simplexPoint_combination _ _ hrs]
  exact ⟨convex_Ioi (-(1 / 48) : ℝ) (x := simplexPoint y a) hy1
      (y := simplexPoint z a) hz1 hr hs hrs,
    convex_Iio (1 / 48 : ℝ) (x := simplexPoint y a) hy2 (y := simplexPoint z a) hz2 hr hs hrs,
    fun c hc => convex_Ioi (1 / 4 : ℝ) (x := simplexPoint y c) (hy3 c hc)
      (y := simplexPoint z c) (hz3 c hc) hr hs hrs⟩

theorem nearFacePoint_mem_sideNhd {s : ℝ} (h : -(1 / 48) < s) (h' : s < 1 / 48) :
    nearFacePoint a s ∈ sideNhd a := by
  simp only [sideNhd, mem_ofPred_eq, simplexPoint_nearFacePoint, if_true]
  exact ⟨h, h', fun c hc => by rw [if_neg hc]; linarith⟩

/-- Near the centre of a face the three other coordinates are less than `11/20`. -/
theorem lt_of_mem_sideNhd {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ sideNhd a) {c : Fin 4}
    (hc : c ≠ a) : simplexPoint y c < 11 / 20 := by
  obtain ⟨h1, h2, h3⟩ := hy
  have hs := sum_simplexPoint y
  obtain ⟨d, e, hd, he, hcd, hce, hde, hsum⟩ := (by decide : ∀ a c : Fin 4, c ≠ a →
    ∃ d e : Fin 4, d ≠ a ∧ e ≠ a ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      ({a, c, d, e} : Finset (Fin 4)) = Finset.univ) a c hc
  rw [← hsum, Finset.sum_insert (by simp [hc.symm, hd.symm, he.symm]),
    Finset.sum_insert (by simp [hcd, hce]), Finset.sum_pair hde] at hs
  linarith [h3 d hd, h3 e he]

/-- The reflected coordinates near the centre of a face. -/
theorem reflectCoord_bounds {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ sideNhd a) {c : Fin 4}
    (hc : c ≠ a) : 1 / 24 < reflectCoord σ a (simplexPoint y) (σ c) ∧
      reflectCoord σ a (simplexPoint y) (σ c) < 2 / 3 := by
  have h4 := lt_of_mem_sideNhd hy hc
  obtain ⟨h1, h2, h3⟩ := hy
  have := h3 c hc
  rw [reflectCoord_apply, reflectShear, if_neg hc]
  split_ifs <;> push_cast <;> constructor <;> linarith

theorem mem_domain_of_nonneg {t : T.Tet} {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ sideNhd a)
    (h : 0 ≤ simplexPoint y a) : y ∈ domain T t := by
  refine ⟨⟨fun c => ?_, sum_simplexPoint y⟩, fun c _ => ?_⟩
  · rcases eq_or_ne c a with rfl | hc
    · exact h
    · exact le_trans (by norm_num) (hy.2.2 c hc).le
  · rcases eq_or_ne c a with rfl | hc
    · exact hy.2.1.le.trans (by norm_num)
    · exact (lt_of_mem_sideNhd hy hc).le.trans (by norm_num)

theorem mem_domain_reflectThrough {t : T.Tet} {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ sideNhd a)
    (h : simplexPoint y a ≤ 0) : reflectThrough σ a y ∈ domain T t := by
  refine ⟨⟨fun i => ?_, sum_simplexPoint _⟩, fun i _ => ?_⟩ <;>
    obtain ⟨c, rfl⟩ := σ.surjective i <;> rw [simplexPoint_reflectThrough] <;>
    rcases eq_or_ne c a with rfl | hc
  · rw [reflectCoord_self]; linarith
  · exact le_trans (by norm_num) (reflectCoord_bounds hy hc).1.le
  · rw [reflectCoord_self]; linarith [hy.1]
  · exact (reflectCoord_bounds hy hc).2.le

theorem reflectThrough_mem_coreNhd {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ sideNhd a)
    (h : simplexPoint y a < 0) : reflectThrough σ a y ∈ coreNhd := fun i => by
  obtain ⟨c, rfl⟩ := σ.surjective i
  rw [simplexPoint_reflectThrough]
  rcases eq_or_ne c a with rfl | hc
  · rw [reflectCoord_self]
    exact ⟨by linarith, by linarith [hy.1]⟩
  · exact ⟨lt_trans (by norm_num) (reflectCoord_bounds hy hc).1, (reflectCoord_bounds hy hc).2⟩

/-- The two tetrahedra at a face in the coordinates of the first. -/
def crossMap (f : T.Face) (y : EuclideanSpace ℝ (Fin 3)) : M :=
  if 0 ≤ simplexPoint y (T.side (f, false)).2 then pieceMap T (T.side (f, false)).1 y
  else pieceMap T (T.side (f, true)).1 (reflectThrough (T.perm f) (T.side (f, false)).2 y)

theorem continuousOn_crossMap (f : T.Face) :
    ContinuousOn (crossMap T f) (sideNhd (T.side (f, false)).2) := by
  have hx : Continuous fun y => simplexPoint y (T.side (f, false)).2 :=
    (continuous_apply _).comp continuous_simplexPoint
  refine ContinuousOn.if (fun y hy => ?_) ?_ ?_
  · have h0 : simplexPoint y (T.side (f, false)).2 = 0 :=
      ((frontier_le_subset_eq continuous_const hx) hy.2).symm
    rw [pieceMap_of_mem T (mem_domain_of_nonneg T hy.1 h0.ge),
      pieceMap_of_mem T (mem_domain_reflectThrough T hy.1 h0.le)]
    refine congrArg Subtype.val (congrArg T.homeo (Quot.sound ⟨f, rfl, h0, rfl, ?_⟩))
    show simplexPoint (reflectThrough (T.perm f) (T.side (f, false)).2 y) = _
    rw [simplexPoint_reflectThrough, reflectCoord_of_eq_zero h0]
  · refine (continuousOn_pieceMap T _).mono fun y hy => ?_
    exact mem_domain_of_nonneg T hy.1 ((isClosed_le continuous_const hx).closure_subset hy.2)
  · refine (continuousOn_pieceMap T _).comp ?_ fun y hy => ?_
    · exact (((reflectLinear (T.perm f) (T.side (f, false)).2).continuous.add
        continuous_const).congr fun y => (reflectThrough_eq y).symm).continuousOn
    · refine mem_domain_reflectThrough T hy.1 ?_
      have hsub : closure {z | ¬0 ≤ simplexPoint z (T.side (f, false)).2} ⊆
          {z | simplexPoint z (T.side (f, false)).2 ≤ 0} :=
        closure_minimal (fun z hz => le_of_not_ge hz) (isClosed_le hx continuous_const)
      exact hsub hy.2

theorem injOn_crossMap (f : T.Face) :
    InjOn (crossMap T f) (sideNhd (T.side (f, false)).2) := by
  intro y hy z hz e
  have hne : T.side (f, true) ≠ T.side (f, false) := fun h => by
    simpa using T.side.injective h
  have key : ∀ y z : EuclideanSpace ℝ (Fin 3), y ∈ sideNhd (T.side (f, false)).2 →
      z ∈ sideNhd (T.side (f, false)).2 → 0 ≤ simplexPoint y (T.side (f, false)).2 →
      simplexPoint z (T.side (f, false)).2 < 0 → pieceMap T (T.side (f, false)).1 y ≠
        pieceMap T (T.side (f, true)).1 (reflectThrough (T.perm f) (T.side (f, false)).2 z) := by
    intro y z hy hz hy0 hz0 e
    have hR := reflectThrough_mem_coreNhd (σ := T.perm f) hz hz0
    obtain ⟨ht, hy'⟩ := eq_of_pieceMap_eq T (fun i => (hR i).1.ne') (coreNhd_subset T _ hR)
      (mem_domain_of_nonneg T hy hy0) e.symm
    obtain ⟨c, hc⟩ := (T.perm f).surjective (T.side (f, false)).2
    have hca : c ≠ (T.side (f, false)).2 := fun hca => hne (Prod.ext ht
      ((T.perm_apex f).symm.trans (hca ▸ hc)))
    have h1 := (reflectCoord_bounds (σ := T.perm f) hz hca).1
    rw [← simplexPoint_reflectThrough, hc, hy'] at h1
    linarith [hy.2.1]
  unfold crossMap at e
  split_ifs at e with hy0 hz0 hz0
  · have hy' := mem_domain_of_nonneg T (t := (T.side (f, false)).1) hy hy0
    have hz' := mem_domain_of_nonneg T (t := (T.side (f, false)).1) hz hz0
    by_cases hy1 : simplexPoint y (T.side (f, false)).2 = 0
    · by_cases hz1 : simplexPoint z (T.side (f, false)).2 = 0
      · refine simplexPoint_injective (congrArg Subtype.val
          (TetrahedralGluing.eq_of_mk_eq_of_face (x := ⟨_, hy'.1⟩) (y := ⟨_, hz'.1⟩)
            (a := (T.side (f, false)).2) (fun c => ⟨fun h0 => ?_, fun hc => hc ▸ hy1⟩) hz1
            (mk_eq_of_pieceMap_eq T hy' hz' e)))
        by_contra hc
        exact absurd h0 (ne_of_gt (lt_trans (by norm_num) (hy.2.2 c hc)))
      · refine ((eq_of_pieceMap_eq T (fun c => ?_) hz' hy' e.symm).2).symm
        rcases eq_or_ne c (T.side (f, false)).2 with rfl | hc
        · exact hz1
        · exact ne_of_gt (lt_trans (by norm_num) (hz.2.2 c hc))
    · refine (eq_of_pieceMap_eq T (fun c => ?_) hy' hz' e).2
      rcases eq_or_ne c (T.side (f, false)).2 with rfl | hc
      · exact hy1
      · exact ne_of_gt (lt_trans (by norm_num) (hy.2.2 c hc))
  · exact absurd e (key y z hy hz hy0 (not_le.1 hz0))
  · exact absurd e.symm (key z y hz hy hz0 (not_le.1 hy0))
  · have hy' := reflectThrough_mem_coreNhd (σ := T.perm f) hy (not_le.1 hy0)
    have hz' := reflectThrough_mem_coreNhd (σ := T.perm f) hz (not_le.1 hz0)
    have h1 := congrArg simplexPoint (injOn_pieceMap T _ hy' hz' e)
    rw [simplexPoint_reflectThrough, simplexPoint_reflectThrough] at h1
    exact simplexPoint_injective (reflectCoord_injective h1)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- Every tetrahedron has a local sign at its barycentre. -/
theorem exists_hasLocalSign_pieceMap (o : Manifold.Orientation (𝓡 3) M) (t : T.Tet) :
    ∃ s, o.HasLocalSign (pieceMap T t) centre s :=
  Manifold.Orientation.exists_hasLocalSign (by norm_num) o isOpen_coreNhd
    ((continuousOn_pieceMap T t).mono (coreNhd_subset T t)) (injOn_pieceMap T t) centre_mem

variable {T} in
/-- A tetrahedron with the local sign `s` at its barycentre has it as a map of the barycentric
coordinates at the vertices `1`, `2`, `3`. -/
theorem exists_hasLocalSign_of_pieceMap {t : T.Tet} {s : ℤ}
    (h : o.HasLocalSign (pieceMap T t) centre s) : ∃ g : EuclideanSpace ℝ (Fin 3) → M,
      (∀ (y : EuclideanSpace ℝ (Fin 3)) (x : TuraevViro.truncatedTetrahedron (T.ideal t)),
        (∀ i : Fin 3, (x : Fin 4 → ℝ) i.succ = y i) → g y = (T.homeo (Quot.mk _ ⟨t, x⟩) : M)) ∧
      o.HasLocalSign g (WithLp.toLp 2 fun _ => 1 / 4) s := by
  refine ⟨pieceMap T t, fun y x hx => ?_, h⟩
  obtain rfl : y = WithLp.toLp 2 fun i => (x : Fin 4 → ℝ) i.succ := by
    ext i
    exact (hx i).symm
  have hs := simplexPoint_toLp (x := (x : Fin 4 → ℝ)) x.2.1.2
  have hm : (WithLp.toLp 2 fun i : Fin 3 => (x : Fin 4 → ℝ) i.succ) ∈ domain T t := by
    rw [domain, mem_ofPred_eq, hs]
    exact x.2
  rw [pieceMap_of_mem T hm]
  exact congrArg (fun z => (T.homeo (Quot.mk _ ⟨t, z⟩) : M)) (Subtype.ext hs)

/-- A tetrahedron has one local sign at its barycentre. -/
theorem hasLocalSign_pieceMap_unique {t : T.Tet} {s s' : ℤ}
    (h : o.HasLocalSign (pieceMap T t) centre s) (h' : o.HasLocalSign (pieceMap T t) centre s') :
    s = s' :=
  h.unique isOpen_coreNhd ((continuousOn_pieceMap T t).mono (coreNhd_subset T t))
    (injOn_pieceMap T t) centre_mem h'

/-- The sign at the barycentre is the sign at every point inside. -/
theorem hasLocalSign_pieceMap {t : T.Tet} {s : ℤ} (h : o.HasLocalSign (pieceMap T t) centre s)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ coreNhd) : o.HasLocalSign (pieceMap T t) y s :=
  h.of_isPreconnected (by norm_num) isOpen_coreNhd
    ((continuousOn_pieceMap T t).mono (coreNhd_subset T t)) (injOn_pieceMap T t)
    convex_coreNhd.isPreconnected subset_rfl centre_mem hy

/-- **Two faces that are glued have opposite induced signs**, when the gluing keeps the order of
the vertices. -/
theorem sign_side_true {f : T.Face}
    (hord : ∀ b c, b ≠ (T.side (f, false)).2 → c ≠ (T.side (f, false)).2 → b < c →
      T.perm f b < T.perm f c) {s s' : ℤ}
    (h : o.HasLocalSign (pieceMap T (T.side (f, false)).1) centre s)
    (h' : o.HasLocalSign (pieceMap T (T.side (f, true)).1) centre s') :
    s' * (-1) ^ ((T.side (f, true)).2 : ℕ) = -(s * (-1) ^ ((T.side (f, false)).2 : ℕ)) := by
  set σ := T.perm f with hσ
  have hdet := det_reflectMatrix σ (T.side (f, false)).2 hord
  rw [hσ, T.perm_apex f, ← hσ] at hdet
  set a := (T.side (f, false)).2 with ha
  set D := reflectLinear σ a with hD
  set d : ℤ := -(-1) ^ ((a : ℕ) + ((T.side (f, true)).2 : ℕ)) with hd
  have hD' : D.det = (d : ℝ) := by rw [hD, det_reflectLinear, hdet]
  have hd1 : d = 1 ∨ d = -1 := by
    rcases neg_one_pow_eq_or ℤ ((a : ℕ) + ((T.side (f, true)).2 : ℕ)) with h | h <;> simp [d, h]
  have hne : D.det ≠ 0 := by
    rw [hD']
    rcases hd1 with h | h <;> norm_num [h]
  let L := D.toContinuousLinearEquivOfDetNeZero hne
  -- the sign on the far side
  set q := nearFacePoint a (-(1 / 96)) with hq
  have hqN : q ∈ sideNhd a := nearFacePoint_mem_sideNhd (by norm_num) (by norm_num)
  have hqa : simplexPoint q a = -(1 / 96) := by simp [hq, simplexPoint_nearFacePoint]
  have hfar := hasLocalSign_pieceMap T h'
    (reflectThrough_mem_coreNhd (σ := σ) hqN (by rw [hqa]; norm_num))
  rw [reflectThrough_eq] at hfar
  have hsq : o.HasLocalSign (crossMap T f) q (d * s') := by
    refine (Manifold.Orientation.HasLocalSign.comp_linear_add (d := d) L _ ?_ hfar).congr ?_
    · have e : LinearMap.det L.toLinearEquiv.toLinearMap = (d : ℝ) := hD'
      rcases hd1 with h | h
      · exact Or.inl ⟨h, by rw [e, h]; norm_num⟩
      · exact Or.inr ⟨h, by rw [e, h]; norm_num⟩
    · have hev : ∀ᶠ w in 𝓝 q, simplexPoint w a < 0 :=
        ((continuous_apply a).comp continuous_simplexPoint).continuousAt.eventually
          (gt_mem_nhds (by show simplexPoint q a < 0; rw [hqa]; norm_num))
      filter_upwards [hev] with w hw
      rw [crossMap, ← ha, if_neg hw.not_ge, ← hσ, reflectThrough_eq w]
      rfl
  -- the sign on the near side
  set p := nearFacePoint a (1 / 96) with hp
  have hpN : p ∈ sideNhd a := nearFacePoint_mem_sideNhd (by norm_num) (by norm_num)
  have hpT : p ∈ coreNhd := fun i => by
    rw [hp, simplexPoint_nearFacePoint]
    dsimp only
    split_ifs <;> norm_num
  have hsp : o.HasLocalSign (crossMap T f) p s := by
    refine (hasLocalSign_pieceMap T h hpT).congr ?_
    filter_upwards [isOpen_coreNhd.mem_nhds hpT] with w hw
    rw [crossMap, if_pos (hw _).1.le]
  have hkey := hsp.unique isOpen_sideNhd (continuousOn_crossMap T f) (injOn_crossMap T f) hpN
    (hsq.of_isPreconnected (by norm_num) isOpen_sideNhd (continuousOn_crossMap T f)
      (injOn_crossMap T f) convex_sideNhd.isPreconnected subset_rfl hqN hpN)
  rw [hkey, hd, pow_add]
  have hsq1 : ((-1 : ℤ) ^ (a : ℕ)) * (-1) ^ (a : ℕ) = 1 := by rw [← mul_pow]; simp
  linear_combination (-s' * (-1) ^ ((T.side (f, true)).2 : ℕ)) * hsq1

end FurtherTheory.TriangulationSigns

end
