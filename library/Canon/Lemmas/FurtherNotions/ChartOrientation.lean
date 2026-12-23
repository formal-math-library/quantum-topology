/-
Isomorphisms onto pictures from orientations at barycentres.
-/
import Canon.Lemmas.DefectTQFT.Bord.SubdivisionIso
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints
import Canon.Lemmas.DefectTQFT.Gray.Engine.DrawnComplex

/-!
# Piecewise linear homeomorphisms onto pictures

A piecewise linear homeomorphism onto a picture is linear on the simplices of a subdivision. So it
is an isomorphism onto the picture if it keeps strata and decorations and preserves orientations. It
is enough to compare these at the barycentre of every straight frame: each point inside a straight
frame is the barycentre of a smaller parallel frame.

## Main statements

* `FurtherNotions.ChartOrientation.orientValue_smul`: scaling the vectors of a frame.
* `FurtherNotions.ChartOrientation.orientation_pos`: orientations preserved at barycentres are preserved
  at every point inside a straight frame.
* `DefectTQFT.StratifiedComplex.PictureIso.ofBarycentres`: the isomorphism onto a picture of a
  homeomorphism that preserves orientations at barycentres.
-/

universe u

namespace FurtherNotions.ChartOrientation

open DefectTQFT DefectTQFT.StratifiedComplex Finset

variable {L : Fin 4 → Type u}

/-- If the first vectors of a frame are multiplied by a number, its value is multiplied by the
power of this number. -/
theorem orientValue_smul (m : Mark L) (r : ℝ) (us vs : List (Fin 3 → ℝ)) :
    m.orientValue (us.map (r • ·) ++ vs) = r ^ us.length * m.orientValue (us ++ vs) := by
  rcases us with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, us⟩⟩⟩⟩
  · simp
  · rcases vs with _ | ⟨a', _ | ⟨b', _ | ⟨d', vs⟩⟩⟩ <;> cases m <;>
      simp [Mark.orientValue, Matrix.det_fin_three] <;> ring
  · rcases vs with _ | ⟨a', _ | ⟨b', vs⟩⟩ <;> cases m <;>
      simp [Mark.orientValue, Matrix.det_fin_three] <;> ring
  · rcases vs with _ | ⟨a', vs⟩ <;> cases m <;>
      simp [Mark.orientValue, Matrix.det_fin_three]
    ring
  · cases m <;> simp [Mark.orientValue]

variable {c : ℕ} {P : StratifiedComplex L c} {S : Set (Fin 3 → ℝ)}
  {mark : (Fin 3 → ℝ) → Mark L} {normal : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}

variable (h : P.Space ≃ₜ S)

/-- The homeomorphism `h` onto the picture preserves the orientation of every straight frame at its
barycentre. -/
def PreservesBarycentres (mark : (Fin 3 → ℝ) → Mark L)
    (normal : (Fin 3 → ℝ) → List (Fin 3 → ℝ)) : Prop :=
  ∀ (s : Finset ℕ) (k : ℕ) (hs : s.card = k + 1) (p : Fin (k + 1) → P.Space),
    P.IsTop s → (∀ a, P.support (p a).1 ⊆ s) → IsAffineOnHullInto (fun y => (h y).1) p →
    frameDet s hs (fun a => (p a).1) ≠ 0 → ∀ x : P.Space,
    x.1 = ∑ a, ((k : ℝ) + 1)⁻¹ • (p a).1 →
    0 < ((P.orient s : ℤ) : ℝ) * frameDet s hs (fun a => (p a).1) *
      (mark (h x).1).orientValue
        ((List.ofFn fun a : Fin k => (h (p a.succ)).1 - (h (p 0)).1) ++ normal (h x).1)

variable {h}

/-- **Orientations preserved at barycentres are preserved at every point.** Let the homeomorphism be
affine on the hull of the points `p` of a top simplex `s`, which form a frame. At every point inside
this hull, not only at its barycentre, the orientation of the frame agrees with the mark. -/
theorem orientation_pos (H : PreservesBarycentres h mark normal) {s : Finset ℕ} {k : ℕ}
    (hs : s.card = k + 1) (p : Fin (k + 1) → P.Space) (htop : P.IsTop s)
    (hps : ∀ a, P.support (p a).1 ⊆ s) (hp : IsAffineOnHullInto (fun y => (h y).1) p)
    (h0 : frameDet s hs (fun a => (p a).1) ≠ 0) {w : Fin (k + 1) → ℝ} (hw : ∀ a, 0 < w a)
    (hw1 : ∑ a, w a = 1) {x : P.Space} (hx : x.1 = ∑ a, w a • (p a).1) :
    0 < ((P.orient s : ℤ) : ℝ) * frameDet s hs (fun a => (p a).1) *
      (mark (h x).1).orientValue
        ((List.ofFn fun a : Fin k => (h (p a.succ)).1 - (h (p 0)).1) ++ normal (h x).1) := by
  obtain ⟨a₀, -, ha₀⟩ := exists_min_image univ w univ_nonempty
  set ε := w a₀
  have hε : 0 < ε := hw a₀
  set n : ℝ := (k : ℝ) + 1 with hn
  have hn0 : 0 < n := by positivity
  have hn1 : 1 ≤ n := by rw [hn]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  let W : Fin (k + 1) → Fin (k + 1) → ℝ := fun i l => w l + ε * (if l = i then 1 else 0) - ε / n
  have hcard : (Fintype.card (Fin (k + 1)) : ℝ) = n := by simp [hn]
  have hW1 : ∀ i, ∑ l, W i l = 1 := fun i => by
    simp only [W, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, if_true, hw1,
      sum_const, card_univ, nsmul_eq_mul, hcard]
    field_simp
    ring
  have hW0 : ∀ i l, 0 ≤ W i l := fun i l => by
    have h1 : ε ≤ w l := ha₀ l (mem_univ l)
    have h2 : ε / n ≤ ε := div_le_self hε.le hn1
    have h3 : 0 ≤ ε * (if l = i then (1 : ℝ) else 0) := by split_ifs <;> simp [hε.le]
    show 0 ≤ w l + _ - _
    linarith
  have hWs : ∀ i, W i ∈ stdSimplex ℝ (Fin (k + 1)) := fun i => ⟨hW0 i, hW1 i⟩
  choose r hr hφr using fun i => hp (W i) (hWs i)
  have hcomp : ∀ u ∈ stdSimplex ℝ (Fin (k + 1)),
      (∑ i, u i • W i) ∈ stdSimplex ℝ (Fin (k + 1)) := fun u hu =>
    (convex_stdSimplex ℝ (Fin (k + 1))).sum_mem (fun i _ => hu.1 i) hu.2 fun i _ => hWs i
  have hra : IsAffineOnHullInto (fun y => (h y).1) r := fun u hu => by
    obtain ⟨y, hy, hφy⟩ := hp _ (hcomp u hu)
    refine ⟨y, hy.trans ?_, hφy.trans ?_⟩
    · simp only [hr]
      exact (sum_smul_sum u W fun a => (p a).1).symm
    · simp only [hφr]
      exact (sum_smul_sum u W fun a => (h (p a)).1).symm
  have hrs : ∀ i, P.support (r i).1 ⊆ s := fun i v hv => by
    by_contra hvs
    refine (mem_filter.1 hv).2 ?_
    rw [hr i, Finset.sum_apply]
    exact sum_eq_zero fun l _ => by simp [eq_zero_of_support_subset (p l) (hps l) hvs]
  have hdet : frameDet s hs (fun i => (r i).1) = ε ^ k * frameDet s hs fun a => (p a).1 := by
    have h1 : (fun i => (r i).1) = fun i => ∑ l, W i l • (p l).1 := funext hr
    rw [h1, frameDet_sum_smul s hs (fun l => (p l).1) W, det_eq_det_differences (Matrix.of W) hW1]
    congr 1
    have h2 : (Matrix.of fun i j : Fin k => (Matrix.of W) i.succ j.succ - (Matrix.of W) 0 j.succ) =
        ε • (1 : Matrix (Fin k) (Fin k) ℝ) := by
      ext i j
      simp only [Matrix.of_apply, W, Fin.succ_inj, Fin.succ_ne_zero, if_false, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, eq_comm (a := j)]
      ring
    rw [h2, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hdiff : ∀ a : Fin k, (h (r a.succ)).1 - (h (r 0)).1 =
      ε • ((h (p a.succ)).1 - (h (p 0)).1) := fun a => by
    rw [show (h (r a.succ)).1 = _ from hφr _, show (h (r 0)).1 = _ from hφr _, ← sum_sub_distrib]
    have h1 : ∀ l, W a.succ l • (h (p l)).1 - W 0 l • (h (p l)).1 =
        (if l = a.succ then ε • (h (p l)).1 else 0) -
          if l = 0 then ε • (h (p l)).1 else 0 := fun l => by
      rw [← sub_smul]
      simp only [W]
      split_ifs <;> simp
    simp only [h1, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, smul_sub]
  have hxr : x.1 = ∑ a, ((k : ℝ) + 1)⁻¹ • (r a).1 := by
    simp only [hr]
    refine hx.trans (.trans ?_ (sum_smul_sum (fun _ => ((k : ℝ) + 1)⁻¹) W fun a => (p a).1).symm)
    refine sum_congr rfl fun l _ => congrArg (· • (p l).1) ?_
    simp only [W, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← mul_sum, sum_sub_distrib,
      sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, sum_ite_eq, mem_univ, if_true]
    field_simp
    ring
  have hr0 : frameDet s hs (fun i => (r i).1) ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero _ hε.ne') h0
  have key := H s k hs r htop hrs hra hr0 x hxr
  have hlist : (List.ofFn fun a : Fin k =>
      (h (r a.succ)).1 - (h (r 0)).1) =
      (List.ofFn fun a : Fin k =>
        (h (p a.succ)).1 - (h (p 0)).1).map (ε • ·) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext hdiff)
  rw [hlist, orientValue_smul, List.length_ofFn, hdet] at key
  have hpos : 0 < ε ^ k * ε ^ k := by positivity
  refine pos_of_mul_pos_right (lt_of_lt_of_eq key ?_) hpos.le
  ring

/-- A homeomorphism onto a picture that keeps strata and decorations, and orientations at the
barycentres of straight frames, is an isomorphism followed by a straight drawing. -/
theorem exists_iso_of_preservesBarycentres
    (hPL : ∀ x, PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ h) x)
    (hlab : ∀ x, P.labelAt x = some (mark (h x).1).stratum)
    (H : PreservesBarycentres h mark normal) :
    ∃ (Q : StratifiedComplex L c) (g : ℕ → Fin 3 → ℝ) (e : P.Iso Q), Q.IsDrawnAs g mark normal ∧
      ∀ x, (h x).1 = ∑ v ∈ Q.vertexFinset, (e.toHomeomorph x).1 v • g v := by
  classical
  -- space inside the space of barycentric coordinates, and back
  let ι : (Fin 3 → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    LinearMap.pi fun k => if h : k < 3 then LinearMap.proj ⟨k, h⟩ else 0
  let π : (ℕ → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi fun k => LinearMap.proj k.1
  have hπι : ∀ v, π (ι v) = v := fun v => funext fun k => by simp [π, ι]
  choose U hU A hA using hPL
  obtain ⟨K, -, hK⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => hU x
  obtain ⟨R, g, C, hC, hClab, hmem, hpiece, htop⟩ := exists_linear_subdivision P
    (fun z => ι (h z).1)
    (ι.continuous_of_finiteDimensional.comp (continuous_subtype_val.comp h.continuous))
    (Finset.range 3) (fun z k hk => by simp [ι, show ¬k < 3 by simpa using hk])
    ((K.biUnion A).image fun a => ι.toAffineMap.comp a) fun z => by
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hK (Set.mem_univ z))
      obtain ⟨a, ha, hza⟩ := hA x z hzx
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨x, hx, ha⟩), congrArg ι hza⟩
  -- the subdivision is isomorphic to the complex
  have hlabel : ∀ t ∈ R.faces, R.label t = P.label (t.biUnion fun v => P.support (g v)) := by
    intro t ht
    obtain ⟨x, rfl⟩ := exists_support_eq ht
    have h1 := hClab x
    rw [labelAt, labelAt, hC, evalAt_eq_sum R g x (subset_vertexFinset ht) subset_rfl,
      support_sum_smul (S := P) (fun v hv => (x.2.1 v).lt_of_ne' (mem_support.1 hv).2)
        fun v hv => hmem v (mem_vertices_of_mem ht hv)] at h1
    exact h1.symm
  obtain ⟨e, he⟩ := exists_iso_of_subdivision (P := P) (Q := R) (g := g)
    (fun x y hxy => C.injective (Subtype.ext (by rw [hC, hC, hxy])))
    (Set.Subset.antisymm (Set.range_subset_iff.2 fun x => hC x ▸ (C x).2) fun z hz =>
      ⟨C.symm ⟨z, hz⟩, by rw [← hC, C.apply_symm_apply]⟩) hlabel
    fun s t k hs ht _ htT hts => by
      obtain ⟨V, hV, -, -, hVne, hsgn⟩ := htop t k ht htT
      obtain rfl : V = s := eq_of_subset_of_card_le (fun l hl => by
        obtain ⟨j, hj⟩ := hVne l hl
        have hjt := orderEmbOfFin_mem t ht j
        exact hts _ hjt ((ne_zero_iff_mem_support
          ⟨_, hmem _ (mem_vertices_of_mem htT.mem_faces hjt)⟩ l).1 hj)) (by omega)
      rwa [mul_comm ((P.orient V : ℤ) : ℝ)]
  have hCe : ∀ x, C (e.toHomeomorph x) = x := fun x => Subtype.ext ((hC _).trans (he x))
  -- the homeomorphism is linear on its simplices
  let g' : ℕ → Fin 3 → ℝ := fun i => if hi : g i ∈ P.points then (h ⟨g i, hi⟩).1 else 0
  have hg' : ∀ i (z : P.Space), z.1 = g i → (h z).1 = g' i := fun i z hz => by
    simp only [g', dif_pos (hz ▸ z.2 : g i ∈ P.points)]
    exact congrArg (fun y => (h y).1) (Subtype.ext hz)
  have heval : ∀ z, (h (C z)).1 = evalAt R g' z := fun z => by
    rw [evalAt_eq_sum R g' z (subset_vertexFinset z.2.2.2.1) subset_rfl, ← hπι (h _).1,
      hpiece _ z.2.2.2.1 z subset_rfl (fun i => ι (g' i)) fun i _ y hy => congrArg ι (hg' i y hy)]
    simp [hπι]
  refine ⟨R, g', e, fun x q hq => ?_, fun x => by rw [← evalAt, ← heval, hCe]⟩
  obtain rfl : q = (h (C x)).1 := hq.trans (heval x).symm
  refine ⟨(hClab x).symm.trans (hlab _), fun k hk hT => ?_⟩
  obtain ⟨V, hV, hVT, hVs, -, hsgn⟩ := htop _ _ hk hT
  set t := R.support x.1
  have ht : t ∈ R.faces := hT.mem_faces
  let p : Fin (k + 1) → P.Space := fun a =>
    ⟨g (t.orderEmbOfFin hk a), hmem _ (mem_vertices_of_mem ht (orderEmbOfFin_mem t hk a))⟩
  have hmean : ∀ z : R.Space, R.support z.1 ⊆ t →
      (C z).1 = ∑ a, z.1 (t.orderEmbOfFin hk a) • (p a).1 ∧
        (h (C z)).1 = ∑ a, z.1 (t.orderEmbOfFin hk a) • (h (p a)).1 := fun z hz => by
    constructor
    · rw [hC, evalAt_eq_sum R g z (subset_vertexFinset ht) hz]
      conv_lhs => rw [← map_orderEmbOfFin_univ t hk, sum_map]
      rfl
    · rw [heval, evalAt_eq_sum R g' z (subset_vertexFinset ht) hz]
      conv_lhs => rw [← map_orderEmbOfFin_univ t hk, sum_map]
      exact sum_congr rfl fun a _ => congrArg _ (hg' _ (p a) rfl).symm
  have haff : IsAffineOnHullInto (fun y => (h y).1) p := fun w hw => by
    let v : Fin (k + 1) → R.Space := fun a => ⟨Pi.single (t.orderEmbOfFin hk a) 1,
      single_mem_points (mem_vertices_of_mem ht (orderEmbOfFin_mem t hk a))⟩
    have hv : ∀ a, R.support (v a).1 ⊆ t := fun a l hl => by
      by_contra hlt
      refine (mem_support.1 hl).2 (Pi.single_eq_of_ne ?_ _)
      rintro rfl
      exact hlt (orderEmbOfFin_mem t hk a)
    let z : R.Space := ⟨_, mean_mem_points ht v hv hw⟩
    have hz : ∀ a, z.1 (t.orderEmbOfFin hk a) = w a := fun a => by
      simp [z, v, Finset.sum_apply, Pi.single_apply]
    have hzt : R.support z.1 ⊆ t := fun l hl => by
      by_contra hlt
      refine (mem_support.1 hl).2 ?_
      simp only [z, Finset.sum_apply, Pi.smul_apply]
      exact sum_eq_zero fun a _ => by rw [eq_zero_of_support_subset (v a) (hv a) hlt, smul_zero]
    have := hmean z hzt
    simp only [hz] at this
    exact ⟨C z, this⟩
  have key := orientation_pos H hV p hVT
    (fun a l hl => by_contra fun hlV => (mem_support.1 hl).2 (hVs a l hlV)) haff
    (fun h0 => hsgn.ne' (mul_eq_zero_of_right _ h0)) (w := fun a => x.1 (t.orderEmbOfFin hk a))
    (fun a => (x.2.1 _).lt_of_ne' (mem_support.1 (orderEmbOfFin_mem t hk a)).2)
    (by
      have h1 := sum_eq_one R x (subset_vertexFinset ht) subset_rfl
      rwa [← map_orderEmbOfFin_univ t hk, sum_map] at h1) (hmean x subset_rfl).1
  simp only [hg' _ (p _) rfl] at key
  refine pos_of_mul_pos_right (a := (((P.orient V : ℤ) : ℝ) *
    frameDet V hV fun j => g (t.orderEmbOfFin hk j)) ^ 2) ?_ (sq_nonneg _)
  refine (mul_pos hsgn key).trans_eq ?_
  ring

/-- A piecewise linear homeomorphism onto a picture that keeps strata and decorations, and
orientations at the barycentres of straight frames, is an isomorphism onto the picture. -/
def _root_.DefectTQFT.StratifiedComplex.PictureIso.ofBarycentres (h : P.Space ≃ₜ S)
    (isPL : ∀ x, PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ h) x)
    (labelAt_eq : ∀ x, P.labelAt x = some (mark (h x).1).stratum)
    (H : PreservesBarycentres h mark normal) : P.PictureIso S mark normal where
  toHomeomorph := h
  exists_iso := exists_iso_of_preservesBarycentres isPL labelAt_eq H

end FurtherNotions.ChartOrientation
