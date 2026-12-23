import Canon.DefectTQFT.Gray.Presentation
import Canon.Lemmas.DefectTQFT.Examples.Plane.Theory
import Canon.Lemmas.DefectTQFT.Gray.Engine.DrawnComplex

/-!
# Colourings of charted complexes

In a chart on a picture the lines and points of a complex occupy the part of the picture marked
so. When this part consists of finitely many disjoint segments, a colouring of the complex is the
choice of one colour for each segment.

## Main results

* `FurtherTheory.DefectColours.exists_rodEquiv`: this bijection.
* `FurtherTheory.DefectColours.valueAt_port`: the colours at the ends of a bordism.
-/

open Finset Topology DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.ColourModel

noncomputable section

universe u

namespace FurtherTheory.DefectColours

variable {D : DefectTQFT.DefectData.{u} 3} {c : ℕ} {P : StratifiedComplex D.Label c}
  {S : Set (Fin 3 → ℝ)} {μ : (Fin 3 → ℝ) → Mark D.Label}
  {nrm : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} {Γ : Type} [Inhabited Γ]

/-- The part of the picture that shows lines and points. -/
def lineSet (S : Set (Fin 3 → ℝ)) (μ : (Fin 3 → ℝ) → Mark D.Label) : Set (Fin 3 → ℝ) :=
  {q | q ∈ S ∧ ((μ q).stratum.1 : ℕ) ≤ 1}

/-- A point of the complex is in a stratum of index at most one exactly where the picture shows a
line or a point. -/
theorem isLow_iff (φ : P.PictureIso S μ nrm) (y : P.Space) :
    IsLow P (P.support y.1) ↔ (φ.toHomeomorph y).1 ∈ lineSet S μ := by
  have h := φ.labelAt_eq y
  rw [labelAt] at h
  constructor
  · rintro ⟨x, hx, hx1⟩
    rw [h] at hx
    exact ⟨(φ.toHomeomorph y).2, by rwa [Option.some.inj hx]⟩
  · rintro ⟨-, h1⟩
    exact ⟨_, h, h1⟩

/-- A point of a low simplex is joined to each of its vertices by a path in low simplices. -/
theorem exists_lowPath (hP : P.Frontier) {x : P.Space} (hx : IsLow P (P.support x.1)) {a : ℕ}
    (ha : a ∈ P.support x.1) :
    ∃ (hav : a ∈ P.vertices) (γ : unitInterval → P.Space), Continuous γ ∧
      γ 0 = vertexPoint hav ∧ γ 1 = x ∧ ∀ t, IsLow P (P.support (γ t).1) := by
  have hav : a ∈ P.vertices := (hx.singleton hP ha).mem_vertices
  set δ : ℕ → ℝ := Pi.single a 1
  have hδ : ∀ q, 0 ≤ δ q := fun q => by rcases eq_or_ne q a with rfl | hq <;> simp [δ, *]
  have hsum : ∑ q ∈ P.support x.1, x.1 q = 1 := sum_eq_one P x (filter_subset _ _) subset_rfl
  have hmem : ∀ t : unitInterval, (fun q => (1 - t.1) * δ q + t.1 * x.1 q) ∈ P.points := fun t =>
    mem_points_of_mem_faces x.2.2.2.1
      (fun q => add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) (hδ q)) (mul_nonneg t.2.1 (x.2.1 q)))
      (fun q hq => by
        have hqa : q ≠ a := fun h => hq (h ▸ ha)
        simp [δ, hqa, eq_zero_of_support_subset x subset_rfl hq])
      (by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum, sum_pi_single' a (1 : ℝ) _, if_pos ha]
          ring)
  refine ⟨hav, fun t => ⟨_, hmem t⟩,
    Continuous.subtype_mk (continuous_pi fun q => by fun_prop) _,
    Subtype.ext (funext fun q => by simp [δ]), Subtype.ext (funext fun q => by simp), fun t => ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · have h0 : (⟨_, hmem 0⟩ : P.Space) = vertexPoint hav :=
      Subtype.ext (funext fun q => by simp [δ])
    show IsLow P (P.support (⟨_, hmem 0⟩ : P.Space).1)
    rw [h0, support_vertexPoint]
    exact hx.singleton hP ha
  · have ht' : 0 < t.1 := lt_of_le_of_ne t.2.1 fun h => ht (Subtype.ext h.symm)
    have : P.support (fun q => (1 - t.1) * δ q + t.1 * x.1 q) = P.support x.1 :=
      filter_congr fun q _ => by
        refine ⟨fun h hq => h ?_, fun h => (add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.2 t.2.2) (hδ q))
          (mul_pos ht' (lt_of_le_of_ne (x.2.1 q) (Ne.symm h)))).ne'⟩
        have hqa : q ≠ a := fun h' => (mem_filter.1 ha).2 (h' ▸ hq)
        simp [δ, hqa, hq]
    exact this ▸ hx

variable {ι : Type} [Finite ι] {p q : ι → Fin 3 → ℝ}

/-- The lines and points of a picture are the disjoint segments from `p i` to `q i`. -/
structure IsRods (L : Set (Fin 3 → ℝ)) (p q : ι → Fin 3 → ℝ) : Prop where
  mem_iff : ∀ r, r ∈ L ↔ ∃ i, r ∈ segment ℝ (p i) (q i)
  unique : ∀ i j r, r ∈ segment ℝ (p i) (q i) → r ∈ segment ℝ (p j) (q j) → i = j

omit [Finite ι] in
/-- A segment of a rod system lies in it. -/
theorem IsRods.mem {L : Set (Fin 3 → ℝ)} (h : IsRods L p q) {i : ι} {r : Fin 3 → ℝ}
    (hr : r ∈ segment ℝ (p i) (q i)) : r ∈ L :=
  (h.mem_iff r).2 ⟨i, hr⟩

/-- The colourings of a charted complex whose lines and points are disjoint segments are the
choices of a colour for each segment. -/
theorem exists_rodEquiv (φ : P.PictureIso S μ nrm) (hP : P.Frontier) (h : IsRods (lineSet S μ) p q) :
    ∃ e : Colouring P Γ ≃ (ι → Γ), ∀ (f : Colouring P Γ) (y : P.Space) (i : ι),
      (φ.toHomeomorph y).1 ∈ segment ℝ (p i) (q i) → f.valueAt y = e f i := by
  classical
  have hS : ∀ i r, r ∈ segment ℝ (p i) (q i) → r ∈ S := fun i r hr => (h.mem hr).1
  set pre : ∀ i r, r ∈ segment ℝ (p i) (q i) → P.Space := fun i r hr =>
    φ.toHomeomorph.symm ⟨r, hS i r hr⟩ with hpre
  have hpre' : ∀ i r hr, (φ.toHomeomorph (pre i r hr)).1 = r := fun i r hr =>
    congrArg Subtype.val (φ.toHomeomorph.apply_symm_apply _)
  have hpreLow : ∀ i r hr, IsLow P (P.support (pre i r hr).1) := fun i r hr => by
    rw [isLow_iff φ, hpre' i r hr]
    exact h.mem hr
  -- a colouring is constant on each segment
  have const : ∀ (f : Colouring P Γ) (y : P.Space) (i : ι),
      (φ.toHomeomorph y).1 ∈ segment ℝ (p i) (q i) →
        f.valueAt y = f.valueAt (pre i (p i) (left_mem_segment ℝ _ _)) := by
    intro f y i hy
    let γ : segment ℝ (p i) (q i) → P.Space := fun r => pre i r.1 r.2
    have hγ : Continuous γ := φ.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk
      continuous_subtype_val _)
    have : PreconnectedSpace (segment ℝ (p i) (q i)) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_segment _ _).isPreconnected
    have hg : IsLocallyConstant fun r => f.valueAt (γ r) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun r =>
        (hγ.continuousAt.eventually (f.eventually_valueAt_eq _)).mono fun r' hr' =>
          hr' (hpreLow i r'.1 r'.2)
    have hy' : pre i (φ.toHomeomorph y).1 hy = y := by simp [hpre]
    have := hg.apply_eq_of_preconnectedSpace ⟨_, hy⟩ ⟨p i, left_mem_segment ℝ _ _⟩
    simp only [γ, hy'] at this
    exact this
  -- the segment of a low point
  have hidx : ∀ y : P.Space, IsLow P (P.support y.1) →
      ∃ i, (φ.toHomeomorph y).1 ∈ segment ℝ (p i) (q i) := fun y hy =>
    (h.mem_iff _).1 ((isLow_iff φ y).1 hy)
  choose idx hidx using hidx
  have hclosed : ∀ i, IsClosed (⋃ j ∈ {j | j ≠ i}, segment ℝ (p j) (q j)) := fun i =>
    (Set.toFinite _).isClosed_biUnion fun j _ =>
      by
        rw [← convexHull_pair]
        exact (Set.toFinite _).isClosed_convexHull ℝ
  have hpath : ∀ (x : P.Space) (hx : IsLow P (P.support x.1)) (a : ℕ) (hav : a ∈ P.vertices)
      (hl : IsLow P (P.support (vertexPoint hav).1)), a ∈ P.support x.1 →
        idx (vertexPoint hav) hl = idx x hx := by
    intro x hx a hav hl ha
    obtain ⟨_, γ, hγ, h0, h1, hlow⟩ := exists_lowPath hP hx ha
    have hg : IsLocallyConstant fun t => idx (γ t) (hlow t) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
      have hout : (φ.toHomeomorph (γ t)).1 ∈
          (⋃ j ∈ {j | j ≠ idx (γ t) (hlow t)}, segment ℝ (p j) (q j))ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
        exact fun j hj hm => hj (h.unique _ _ _ hm (hidx (γ t) (hlow t)))
      have hc : Continuous fun t => (φ.toHomeomorph (γ t)).1 :=
        continuous_subtype_val.comp (φ.toHomeomorph.continuous.comp hγ)
      filter_upwards [hc.continuousAt ((hclosed _).isOpen_compl.mem_nhds hout)] with t' ht'
      by_contra hne
      exact ht' (Set.mem_biUnion hne (hidx (γ t') (hlow t')))
    have := hg.apply_eq_of_preconnectedSpace (0 : unitInterval) 1
    simpa only [h0, h1] using this
  let inv : (ι → Γ) → Colouring P Γ := fun g =>
    { toFun := fun v => if hv : IsLow P {v} then
          g (idx (vertexPoint hv.mem_vertices) (by rwa [support_vertexPoint])) else default
      eq_default := fun v hv => dif_neg hv
      eq_of_mem := fun s hs a ha b hb => by
        obtain ⟨x, hx⟩ := exists_support_eq hs.mem_faces
        rw [dif_pos (hs.singleton hP ha), dif_pos (hs.singleton hP hb),
          hpath x (hx ▸ hs) a _ _ (hx ▸ ha), hpath x (hx ▸ hs) b _ _ (hx ▸ hb)] }
  have hval : ∀ g (y : P.Space) (hy : IsLow P (P.support y.1)),
      (inv g).valueAt y = g (idx y hy) := fun g y hy => by
    obtain ⟨a, ha⟩ := nonempty_of_mem_faces y.2.2.2.1
    rw [Colouring.valueAt_eq _ hy ha]
    exact (dif_pos (hy.singleton hP ha)).trans (congrArg g (hpath y hy a _ _ ha))
  refine ⟨⟨fun f i => f.valueAt (pre i (p i) (left_mem_segment ℝ _ _)), inv, fun f => ?_,
    fun g => funext fun i => ?_⟩, fun f y i hy => const f y i hy⟩
  · refine Colouring.ext_low fun v hv => (dif_pos hv).trans ?_
    have hlv : IsLow P (P.support (vertexPoint hv.mem_vertices).1) := by
      rwa [support_vertexPoint]
    dsimp only
    rw [← const f (vertexPoint hv.mem_vertices) _ (hidx _ hlv)]
    exact Colouring.valueAt_eq f hlv (by rw [support_vertexPoint]; simp)
  · dsimp only
    rw [hval g _ (hpreLow i _ (left_mem_segment ℝ _ _))]
    refine congrArg g (h.unique _ _ _ (hidx _ _) ?_)
    rw [hpre' i (p i) (left_mem_segment ℝ _ _)]
    exact left_mem_segment ℝ _ _

variable {W : StratifiedComplex D.Label 0} {N : DefectObj D}

omit [Finite ι] in
/-- The colour that a colouring gives, through a map of vertices, to a point of an object is
that at the place where the point sits. -/
theorem valueAt_port (φ : W.PictureIso S μ nrm)
    {e : Colouring W Γ ≃ (ι → Γ)}
    (he : ∀ (f : Colouring W Γ) (y : W.Space) (i : ι),
      (φ.toHomeomorph y).1 ∈ segment ℝ (p i) (q i) → f.valueAt y = e f i)
    (h : IsRods (lineSet S μ) p q) {m : ℕ → ℕ} (f : Colouring W Γ) {x : N.complex.Space}
    (hx : IsLow N.complex (N.complex.support x.1)) {r : Fin 3 → ℝ}
    (hr : φ.SitsAt m x r) {i : ι} (hi : r ∈ segment ℝ (p i) (q i)) :
    (State.ofFun N fun v => f.toFun (m v)).valueAt x = e f i := by
  obtain ⟨y, hy, rfl⟩ := hr
  obtain ⟨v, hv⟩ := exists_eq_singleton_of_isLow hx
  have hvm : v ∈ N.complex.support x.1 := by simp [hv]
  rw [Colouring.valueAt_eq _ hx hvm, State.ofFun_apply _ (hv ▸ hx)]
  have hlow : IsLow W (W.support y.1) := (isLow_iff φ y).2 (h.mem hi)
  rw [← he f y i hi]
  refine (Colouring.valueAt_eq f hlow (mem_filter.2 ?_)).symm
  have hne : y.1 (m v) ≠ 0 := by
    rw [hy, hv]
    have hv0 : x.1 v ≠ 0 := (mem_filter.1 hvm).2
    simpa [markPoint, filter_singleton] using hv0
  exact ⟨by by_contra h'; exact hne (y.2.2.1 _ h'), hne⟩

end FurtherTheory.DefectColours

end
