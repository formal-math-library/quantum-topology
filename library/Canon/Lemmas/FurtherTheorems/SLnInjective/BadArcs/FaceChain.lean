/-
Arcs that cut off the corners of a chain of faces, and their quantum traces.
-/
import Canon.Lemmas.FurtherTheorems.QuantumTraceNaturality.ArcLifts
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.Product
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.StateSum
import Canon.Lemmas.QuantumTrace.SLn.Classical.CornerArcValue
import Canon.Lemmas.QuantumTrace.SLn.TraceArcValues

/-!
# Arcs through a chain of faces

An arc of a triangulated surface that crosses the interior edges transversally is cut by them into
arcs of the faces.  If all these arcs cut off corners on the same side of the arc, then the state
sum of a quantum trace is a product of triangular matrices, so the trace of the arc vanishes for
states in the wrong order.

## Main definitions

* `FurtherTheorems.SLnInjective.IsFaceChain`: the pieces of an arc in the faces.

## Main results

* `FurtherTheorems.SLnInjective.IsFaceChain.trace_mk_riseWeb_eq_zero`: the trace vanishes.
-/

open scoped Manifold ContDiff
open Set Function Surface Surface.IdealTriangulation

universe u v t

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein SLnTriangle RiseArcs QuantumTraceNaturality

/-- The arc `c` consists of `m` pieces of equal duration, the piece `l` being the arc `x l` of the
face `a l`, from the side `p l` to the side `q l`. -/
structure IsFaceChain {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    {F E : Type*} (lam : IdealTriangulation S F E) (c : ℝ → S) {m : ℕ} (a : Fin m → F)
    (p q : Fin m → Fin 3) (x : Fin m → ℝ → idealTriangle) : Prop where
  isArcs : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c
  continuousOn : ∀ l, ContinuousOn (x l) (Icc 0 1)
  faceMap_eq : ∀ l, ∀ r ∈ Icc (0 : ℝ) 1, lam.faceMap (a l) (x l r) = c ((l + r) / m)
  exists_eq : ∀ f y, lam.faceMap f y ∈ c '' Icc 0 1 → ∃ l, a l = f ∧ ∃ r ∈ Icc (0 : ℝ) 1, x l r = y
  start : ∀ l, (x l 0 : Fin 3 → ℝ) (p l + 2) = 0
  stop : ∀ l, (x l 1 : Fin 3 → ℝ) (q l + 2) = 0
  pos : ∀ l, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ k, 0 < (x l r : Fin 3 → ℝ) k
  side_ne : ∀ l, p l ≠ q l
  next_ne : ∀ l l' : Fin m, (l : ℕ) + 1 = l' → (a l, q l) ≠ (a l', p l')
  isTransverseAtB : ∀ r ∈ Ioo (0 : ℝ) 1, c r ∈ lam.interiorEdgeSet →
    IsTransverseAtB (𝓡∂ 2) lam.interiorEdgeSet c r

namespace IsFaceChain

section Lift

variable {S D : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {F E E₀ : Type*} {lam : IdealTriangulation S F E} {c : ℝ → S} {m : ℕ}
  {a : Fin m → F} {p q : Fin m → Fin 3} {x : Fin m → ℝ → idealTriangle}

/-- A web over the arc whose height is proportional to the time is transverse to the interior
edges. -/
theorem isTransverse_riseWeb (h : IsFaceChain lam c a p q x) {ε : ℝ} (hε : ε ≠ 0)
    {above : Fin 1 → Fin 1 → Prop}
    (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ t => ε * t) above) {n : ℕ}
    (s : Fin 1 → Bool → Fin n) : (riseWeb h.isArcs hs s).IsTransverse lam.interiorEdgeSet := by
  refine ⟨0, 1, _, _, s, isWebParam h.isArcs hs.isApart, rfl, rfl, rfl, fun y hy => ?_,
    fun i => i.elim0, fun _ r hr hA => ⟨h.isTransverseAtB r hr hA, 0, 1, one_pos, ?_⟩, ?_⟩
  · refine disjoint_left.1 lam.disjoint_interiorEdgeSet_boundary hy ?_
    exact (h.isArcs.mem_boundary_iff 0 _ (endTime_mem_Icc y.2)).2 (by cases y.2 <;> simp [endTime])
  · rw [zero_smul, zero_add]
    rfl
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ _ _ _ he
    simp only [webFrames, mem_union, mem_iUnion, IsEmpty.exists_iff, false_or] at hy hz
    obtain ⟨_, r, _, _, _, _, _, _, rfl⟩ := hy
    obtain ⟨_, r', _, _, _, _, _, _, rfl⟩ := hz
    obtain rfl : r = r' := mul_left_cancel₀ hε he
    rfl

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The arc meets the edges and the boundary exactly at the ends of its pieces. -/
theorem mem_boundary_or_mem_iff (h : IsFaceChain lam c a p q x) (l : Fin m) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : (c ((l + r) / m) ∈ (𝓡∂ 2).boundary S ∨
      c ((l + r) / m) ∈ lam.interiorEdgeSet) ↔ r = 0 ∨ r = 1 := by
  have h1 : (c ((l + r) / m) ∈ (𝓡∂ 2).boundary S ∨ c ((l + r) / m) ∈ lam.interiorEdgeSet) ↔
      ∃ e, c ((l + r) / m) ∈ lam.edgeSet e := by
    rw [lam.mem_interiorEdgeSet_iff]
    refine ⟨?_, fun he => or_iff_not_imp_left.2 fun hb => ⟨he, hb⟩⟩
    rintro (hb | ⟨he, -⟩)
    · obtain ⟨e, -, he⟩ := mem_boundary_iff.1 hb
      exact ⟨e, he⟩
    · exact he
  rw [h1, ← h.faceMap_eq l r hr, lam.exists_faceMap_mem_edgeSet_iff]
  constructor
  · rintro ⟨k, hk⟩
    by_contra hne
    push Not at hne
    exact (h.pos l r ⟨lt_of_le_of_ne hr.1 hne.1.symm, lt_of_le_of_ne hr.2 hne.2⟩ (k + 2)).ne' hk
  · rintro (rfl | rfl)
    exacts [⟨_, h.start l⟩, ⟨_, h.stop l⟩]

/-- The times of a piece. -/
theorem affineTime_div (l r : ℝ) : affineTime (l / m) ((l + 1) / m) r = (l + r) / m := by
  simp only [affineTime]
  ring

variable {τ : IdealTriangulation D F E₀} {pr : D → S}

/-- **The pieces of the arc in disjoint triangles.** -/
theorem isPieces (h : IsFaceChain lam c a p q x) {A : Set S} (hj : IsCutMap pr A)
    (hpr : ∀ f x, pr (τ.faceMap f x) = lam.faceMap f x) :
    IsPieces pr c (fun l : Fin m => (l : ℝ) / m) (fun l => ((l : ℝ) + 1) / m)
      fun l r => τ.faceMap (a l) (x l r) := by
  have hm : ∀ l : Fin m, (0 : ℝ) < m := fun l => Nat.cast_pos.2 (l.pos)
  have hl : ∀ l : Fin m, ((l : ℕ) : ℝ) + 1 ≤ m := fun l => by exact_mod_cast l.2
  have hsub : ∀ l : Fin m, Icc ((l : ℝ) / m) (((l : ℝ) + 1) / m) ⊆ Icc 0 1 := fun l =>
    Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) (hm l).le) ((div_le_one (hm l)).2 (hl l))
  have hlt : ∀ l : Fin m, (l : ℝ) / m < ((l : ℝ) + 1) / m := fun l =>
    div_lt_div_of_pos_right (lt_add_one _) (hm l)
  have hmap : ∀ l, ∀ r ∈ Icc (0 : ℝ) 1, pr (τ.faceMap (a l) (x l r)) =
      c (affineTime ((l : ℝ) / m) (((l : ℝ) + 1) / m) r) := fun l r hr => by
    rw [hpr, h.faceMap_eq l r hr, affineTime_div]
  refine ⟨hlt, hsub, fun l => ?_, hmap, fun z ⟨t, ht, hz⟩ => ?_⟩
  · refine contMDiffOn_of_comp hj.contMDiff hj.injective_mfderiv
      ((τ.continuous_faceMap _).comp_continuousOn (h.continuousOn l)) ?_
    have haff : ContDiff ℝ ∞ (affineTime ((l : ℝ) / m) (((l : ℝ) + 1) / m)) := by
      unfold affineTime
      fun_prop
    exact ((h.isArcs.contMDiffOn 0).comp haff.contMDiff.contMDiffOn fun r hr =>
      hsub l (image_affineTime (hlt l) ▸ mem_image_of_mem _ hr)).congr fun r hr => hmap l r hr
  · obtain ⟨f, y, rfl⟩ := τ.exists_faceMap_eq z
    rw [hpr] at hz
    obtain ⟨l, rfl, r, hr, rfl⟩ := h.exists_eq f y ⟨t, ht, hz⟩
    exact ⟨l, r, hr, rfl⟩

end Lift

section Order

variable {S D : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D] {F E E₀ : Type*}
  {lam : IdealTriangulation S F E} {c : ℝ → S} {m : ℕ}
  {a : Fin m → F} {p q : Fin m → Fin 3} {x : Fin m → ℝ → idealTriangle}
  {τ : IdealTriangulation D F E₀}

/-- The side on which a piece ends. -/
def endSide (a : Fin m → F) (p q : Fin m → Fin 3) (y : Fin m × Bool) : F × Fin 3 :=
  (a y.1, bif y.2 then q y.1 else p y.1)

/-- Ends of pieces on one wall are ends on one side. -/
theorem endSide_eq (h : IsFaceChain lam c a p q x)
    (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2) {y z : Fin m × Bool}
    (he : connectedComponentIn ((𝓡∂ 2).boundary D) (τ.faceMap (a y.1) (x y.1 (endTime y.2))) =
      connectedComponentIn ((𝓡∂ 2).boundary D) (τ.faceMap (a z.1) (x z.1 (endTime z.2)))) :
    endSide a p q y = endSide a p q z := by
  have hmem : ∀ y : Fin m × Bool, τ.faceMap (a y.1) (x y.1 (endTime y.2)) ∈
      τ.edgeSet (τ.side (endSide a p q y).1 (endSide a p q y).2) := fun ⟨l, b⟩ =>
    τ.faceMap_mem_edgeSet (by
      cases b
      exacts [h.start l, h.stop l])
  have hb := fun y : Fin m × Bool => connectedComponentIn_boundary_eq
    (isBoundaryEdge_of_injective hinj _) (hmem y)
  rw [hb, hb] at he
  exact hinj (eq_of_mem_edgeSet (hmem y) (he ▸ hmem y))

/-- The ends of one piece lie on different sides. -/
theorem eq_of_endSide_eq (h : IsFaceChain lam c a p q x) {y z : Fin m × Bool}
    (he : endSide a p q y = endSide a p q z) (h1 : y.1 = z.1) : y = z := by
  obtain ⟨l, b⟩ := y
  obtain ⟨l', b'⟩ := z
  obtain rfl : l = l' := h1
  have e := congrArg Prod.snd he
  cases b <;> cases b'
  exacts [rfl, absurd e (h.side_ne l), absurd e.symm (h.side_ne l), rfl]

/-- Ends of different pieces on one side are passed in the order of the pieces. -/
theorem lt_iff_of_endSide_eq (h : IsFaceChain lam c a p q x) {y z : Fin m × Bool}
    (he : endSide a p q y = endSide a p q z) :
    ((y.1 : ℝ) + endTime y.2) / m < ((z.1 : ℝ) + endTime z.2) / m ↔ (y.1 : ℝ) < z.1 := by
  rw [div_lt_div_iff_of_pos_right (Nat.cast_pos.2 y.1.pos)]
  have key : ∀ {y z : Fin m × Bool}, endSide a p q y = endSide a p q z → (y.1 : ℕ) < z.1 →
      (y.1 : ℝ) + endTime y.2 < (z.1 : ℝ) + endTime z.2 := by
    rintro ⟨l, b⟩ ⟨l', b'⟩ he hlt
    have h0 := endTime_mem_Icc b
    have h1 := endTime_mem_Icc b'
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with e | hlt'
    · have e' : ((l : ℕ) : ℝ) + 1 = l' := by exact_mod_cast e
      have e0 : endTime false = 0 := rfl
      have e1 : endTime true = 1 := rfl
      cases b <;> cases b'
      exacts [by linarith, by linarith, absurd he (h.next_ne l l' e), by linarith]
    · have e' : ((l : ℕ) : ℝ) + 1 < l' := by exact_mod_cast hlt'
      show (l : ℝ) + endTime b < (l' : ℝ) + endTime b'
      linarith [h0.2, h1.1]
  rcases lt_trichotomy (y.1 : ℕ) z.1 with hlt | heq | hlt
  · exact iff_of_true (key he hlt) (by exact_mod_cast hlt)
  · obtain rfl := h.eq_of_endSide_eq he (Fin.ext heq)
    simp
  · have h1 : ((z.1 : ℕ) : ℝ) < y.1 := by exact_mod_cast hlt
    exact iff_of_false (key he.symm hlt).not_gt h1.not_gt

/-- The pieces do not meet in disjoint triangles. -/
theorem faceMap_ne (h : IsFaceChain lam c a p q x)
    (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2) {pr : D → S}
    (hpr : ∀ f x, pr (τ.faceMap f x) = lam.faceMap f x) {l l' : Fin m} (hne : l ≠ l') {r r' : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1) :
    τ.faceMap (a l) (x l r) ≠ τ.faceMap (a l') (x l' r') := by
  wlog hlt : (l : ℕ) < l' generalizing l l' r r'
  · exact (this hne.symm hr' hr (by have := Fin.val_ne_of_ne hne; omega)).symm
  intro e
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 l.pos
  have hmem : ∀ (l : Fin m) {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → ((l : ℝ) + r) / m ∈ Icc (0 : ℝ) 1 :=
    fun l r hr => by
      have h1 : ((l : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast l.2
      exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hr.1) hm.le,
        (div_le_one hm).2 (by linarith [hr.2])⟩
  have e1 := h.isArcs.injOn 0 (hmem l hr) (hmem l' hr')
    (by rw [← h.faceMap_eq l r hr, ← h.faceMap_eq l' r' hr', ← hpr, ← hpr, e])
  rw [div_left_inj' hm.ne'] at e1
  have h2 : ((l : ℕ) : ℝ) + 1 ≤ l' := by exact_mod_cast hlt
  obtain rfl : r = 1 := by linarith [hr.2, hr'.1]
  obtain rfl : r' = 0 := by linarith [hr'.1]
  exact h.next_ne l l' (by exact_mod_cast e1.trans (add_zero _))
    (h.endSide_eq hinj (y := (l, true)) (z := (l', false)) (congrArg _ e))

/-- Heights of the pieces which are different at ends on one side separate them. -/
theorem isSeparated (h : IsFaceChain lam c a p q x)
    (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2) {pr : D → S}
    (hpr : ∀ f x, pr (τ.faceMap f x) = lam.faceMap f x) {η : Fin m → ℝ → ℝ}
    (hη : ∀ l, ContDiffOn ℝ ∞ (η l) (Icc 0 1))
    (hne : ∀ y z : Fin m × Bool, endSide a p q y = endSide a p q z → (y.1 : ℝ) ≠ z.1 →
      η y.1 (endTime y.2) ≠ η z.1 (endTime z.2)) :
    IsSeparated (𝓡∂ 2) (fun l r => τ.faceMap (a l) (x l r)) η fun _ _ => False :=
  ⟨hη, fun _ _ hll _ hr _ hr' e => absurd e (h.faceMap_ne hinj hpr hll hr hr'),
    fun _ _ => False.elim, fun y z hyz e => by
      have he := h.endSide_eq hinj e
      exact hne y z he fun e1 => hyz (h.eq_of_endSide_eq he (Fin.ext (Nat.cast_injective e1)))⟩

end Order

section Trace

variable {n : ℕ} {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o → (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n)}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t} [Fintype F]
  {lam : IdealTriangulation S F E} {c : ℝ → S} {m : ℕ} {a : Fin m → F} {p q : Fin m → Fin 3}
  {x : Fin m → ℝ → idealTriangle}

/-- **The quantum trace of an arc that cuts off corners with states in the wrong order vanishes.**
The corners are all on the left of the arc and its first state is smaller than the last, or they are
all on its right and the last state is smaller than the first. -/
theorem trace_mk_riseWeb_eq_zero (hn : 2 ≤ n) (hTr : IsSLnQuantumTrace n w Tr)
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (h : IsFaceChain lam c a p q x) {ε : ℝ} (hε : ε ≠ 0)
    {above : Fin 1 → Fin 1 → Prop}
    (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ t => ε * t) above)
    (s : Fin 1 → Bool → Fin n)
    (hdir : (∀ l, q l = p l + 2) ∧ s 0 false < s 0 true ∨
      (∀ l, p l = q l + 2) ∧ s 0 true < s 0 false) :
    Tr S o F E lam hlam (StatedSLnSkein.mk o R (w ^ n) (riseWeb h.isArcs hs s)) = 0 := by
  refine toFaceTorus_injective lam w ?_
  obtain ⟨D, _, _, _, oD, E₀, τ, hτ, pr, hpr, hinj, hsm, hpres, hsum⟩ :=
    exists_triangles_sum_lifts hn hTr S o E lam hlam
  rw [map_zero, hsum _ (h.isTransverse_riseWeb hε hs s)]
  refine finsum_mem_eq_zero_of_forall_eq_zero fun U hU => ?_
  have hj : IsCutMap pr lam.interiorEdgeSet := isCutMap_of_faceMap hinj hsm hpres hpr
  have hP := h.isPieces hj hpr
  have hgA := hP.isArcs hj h.isArcs fun l r hr => by
    rw [affineTime_div]
    exact h.mem_boundary_or_mem_iff l hr
  -- the heights of the pieces and constant heights in the same order
  have haff : ∀ l : Fin m, ContDiffOn ℝ ∞ ((fun t => ε * t) ∘
      affineTime ((l : ℝ) / m) (((l : ℝ) + 1) / m)) (Icc 0 1) := fun l => by
    unfold affineTime
    exact ContDiff.contDiffOn (by fun_prop)
  have hlt : ∀ {y z : Fin m × Bool}, endSide a p q y = endSide a p q z →
      (ε * (((y.1 : ℝ) + endTime y.2) / m) < ε * (((z.1 : ℝ) + endTime z.2) / m) ↔
        ε * (y.1 : ℝ) < ε * z.1) := fun {y z} e => by
    rcases lt_or_gt_of_ne hε with h0 | h0
    · rw [mul_lt_mul_left_of_neg h0, mul_lt_mul_left_of_neg h0, h.lt_iff_of_endSide_eq e.symm]
    · rw [mul_lt_mul_iff_right₀ h0, mul_lt_mul_iff_right₀ h0, h.lt_iff_of_endSide_eq e]
  have hsep := h.isSeparated hinj hpr haff fun y z e hne => by
    simp only [comp_apply, affineTime_div]
    rcases lt_or_gt_of_ne (mul_right_injective₀ hε |>.ne hne) with h1 | h1
    exacts [((hlt e).2 h1).ne, ((hlt e.symm).2 h1).ne']
  have hup := h.isSeparated hinj hpr (η := fun l _ => ε * (l : ℝ)) (fun _ => contDiffOn_const)
    fun y z _ hne => mul_right_injective₀ hε |>.ne hne
  have hfr : (riseWeb h.isArcs hs s).frames =
      framedPoints (verticalCurve (𝓡∂ 2) c fun t => ε * t) (Icc 0 1) := by
    show webFrames _ _ = _
    rw [webFrames, iUnion_of_empty, empty_union, iUnion_const]
  have hb : ∀ b : Bool, c (endTime b) ∈ (𝓡∂ 2).boundary S := fun b =>
    (h.isArcs.mem_boundary_iff 0 _ (endTime_mem_Icc b)).2 (by cases b <;> simp [endTime])
  have hv : (riseWeb h.isArcs hs s).vertices = ∅ := by
    refine eq_empty_of_forall_notMem fun p ⟨hp, z, hz⟩ => ?_
    rw [← hz, ← (𝓡∂ 2).compl_boundary] at hp
    exact hp (hb z.2)
  rw [hP.lifts_eq_image hj h.isArcs (contDiff_const.mul contDiff_id).contDiffOn hgA hsep hfr hv]
    at hU
  obtain ⟨σ, ⟨h1, h2⟩, rfl⟩ := hU
  -- the states along the arc
  have hend : ∀ (l : Fin m) (b : Bool), pr (τ.faceMap (a l) (x l (endTime b))) =
      c (((l : ℝ) + endTime b) / m) := fun l b => by
    rw [hpr, h.faceMap_eq l _ (endTime_mem_Icc b)]
  have hstate : ∀ (l : Fin m) (b b' : Bool), ((l : ℝ) + endTime b) / m = endTime b' →
      σ l b = s 0 b' := fun l b b' e => by
    have h3 := h1 l b (by rw [hend, e]; exact hb b')
    rw [hend, affineTime_div, e] at h3
    exact (FramedWeb.existsUnique_states _ (FramedWeb.states_subset _ h3).1 (hb b')).unique h3
      ⟨hb b', (0, b'), rfl, rfl⟩
  have hchain : ∀ r : Fin n → Fin n → Prop, (∀ i j k, r i j → r j k → r i k) →
      (∀ l, r (σ l false) (σ l true)) → r (s 0 false) (s 0 true) := by
    intro r hr hl
    have hm : 0 < m := by
      obtain ⟨f, y, hy⟩ := lam.exists_faceMap_eq (c 0)
      obtain ⟨l, -⟩ := h.exists_eq f y ⟨0, by simp, hy.symm⟩
      exact l.pos
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have key : ∀ k (hk : k < m), r (s 0 false) (σ ⟨k, hk⟩ true) := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [← hstate ⟨0, hk⟩ false false (by simp [endTime])]
        exact hl _
      | succ k ih =>
        intro hk
        refine hr _ _ _ (ih (by omega)) ?_
        rw [h2 ⟨k, by omega⟩ true ⟨k + 1, hk⟩ false (by rw [hend, hend]; simp [endTime])]
        exact hl _
    have h3 := key (m - 1) (by omega)
    rwa [hstate ⟨m - 1, by omega⟩ true true (by
      simp only [endTime]
      rw [div_eq_one_iff_eq hm', Nat.cast_sub hm, Nat.cast_one, sub_add_cancel])] at h3
  have hmem : ∀ l, τ.faceMap (a l) (x l 0) ∈ τ.edgeSet (τ.side (a l) (p l)) ∧
      τ.faceMap (a l) (x l 1) ∈ τ.edgeSet (τ.side (a l) (q l)) := fun l =>
    ⟨τ.faceMap_mem_edgeSet (h.start l), τ.faceMap_mem_edgeSet (h.stop l)⟩
  have hzero : ∀ l, Tr D oD F E₀ τ hτ (StatedSLnSkein.mk oD R (w ^ n)
      (riseWeb (hgA.comp fun _ : Fin 1 => l) (hup.comp (injective_of_subsingleton _))
        fun _ => σ l)) = 0 → toFaceTorus n τ w (Tr D oD F E₀ τ hτ
          (StatedSLnSkein.mk oD R (w ^ n) (riseWeb hgA hsep σ))) = 0 := fun l h0 => by
    rw [StatedSLnSkein.mk_eq_of_isotopic (isotopic_riseWeb hgA hsep hup (fun y z e => by
        simp only [comp_apply, affineTime_div]
        exact hlt (h.endSide_eq hinj e)) σ),
      map_mk_riseWeb_eq_zero _ hgA hup σ (z := fun l => ε * (l : ℝ)) (fun l l' e =>
        Fin.ext (Nat.cast_injective (mul_right_injective₀ hε e))) (fun _ _ _ => rfl) l h0, map_zero]
  have hval := fun l => (hTr.hasArcValues hτ hinj (a l)).2
  rcases hdir with ⟨hd, hst⟩ | ⟨hd, hst⟩
  · obtain ⟨l, hl⟩ : ∃ l, σ l false < σ l true := by
      by_contra hne
      push Not at hne
      exact (hchain (fun i j => j ≤ i) (fun i j k h h' => h'.trans h) hne).not_gt hst
    refine hzero l (((hval l (p l) _ _ _).1 (isSimpleArc_riseWeb _ _ _ (hmem l).1 ?_)).trans
      (if_neg hl.not_ge))
    rw [← hd]
    exact (hmem l).2
  · obtain ⟨l, hl⟩ : ∃ l, σ l true < σ l false := by
      by_contra hne
      push Not at hne
      exact (hchain (fun i j => i ≤ j) (fun i j k h h' => h.trans h') hne).not_gt hst
    refine hzero l (((hval l (q l) _ _ _).2 (isSimpleArc_riseWeb _ _ _ ?_ (hmem l).2)).trans
      (if_neg hl.not_ge))
    rw [← hd]
    exact (hmem l).1

end Trace

end IsFaceChain

end FurtherTheorems.SLnInjective
