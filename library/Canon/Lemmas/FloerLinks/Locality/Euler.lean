/-
The Euler characteristics of matched surfaces differ by a constant of the contexts.
-/
import Canon.Lemmas.FloerLinks.Locality.Basic
import Canon.Lemmas.FloerLinks.OneLine.Contacts
import Canon.Lemmas.FloerLinks.OneLine.EulerValue

/-!
# Euler characteristics in two contexts

The triangles of one pigment condition in a foam that realises a piece are those of the piece and
those of the walls.  The walls cover the upright strips over the segments outside of the
condition, which are data of the context, and they meet the piece only over ends of inner
segments, which the two contexts share.  So between the two contexts the Euler characteristic
moves by the difference of the values of the strips.

## Main definitions

* `FloerLinks.Locality.wallSurface`: the strips over the segments of a condition.

## Main results

* `FloerLinks.Locality.isEnd_of_mem_piece`: where piece and walls meet.
* `FloerLinks.Locality.IsContext.eulerChar_add_eq`: the shift is that of the strips.
* `FloerLinks.Locality.IsContext.exists_eulerShift`: the shift.
-/

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat FloerLinks.OneLine Set

namespace FloerLinks.OneLine

variable {E : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

open Classical in
/-- Sets whose indicators have the same sums two by two have values with the same sums. -/
theorem HasEulerValue.add_eq_add (hE : HasUniqueWeights E) {A B C D : Set E} {a b c d : ℤ}
    (hA : HasEulerValue A a) (hB : HasEulerValue B b) (hC : HasEulerValue C c)
    (hD : HasEulerValue D d)
    (h : ∀ x, (if x ∈ A then (1 : ℤ) else 0) + (if x ∈ B then 1 else 0) =
      (if x ∈ C then 1 else 0) + (if x ∈ D then 1 else 0)) : a + b = c + d := by
  obtain ⟨ι₁, _, K₁, w₁, hK₁, hx₁, rfl⟩ := hA
  obtain ⟨ι₂, _, K₂, w₂, hK₂, hx₂, rfl⟩ := hB
  obtain ⟨ι₃, _, K₃, w₃, hK₃, hx₃, rfl⟩ := hC
  obtain ⟨ι₄, _, K₄, w₄, hK₄, hx₄, rfl⟩ := hD
  have := hE (Finset.univ : Finset ((ι₁ ⊕ ι₂) ⊕ (ι₃ ⊕ ι₄)))
    (Sum.elim (Sum.elim K₁ K₂) (Sum.elim K₃ K₄))
    (Sum.elim (Sum.elim w₁ w₂) (Sum.elim (fun i => -w₃ i) fun i => -w₄ i))
    (fun i _ => i.rec (fun i => i.rec hK₁ hK₂) fun i => i.rec hK₃ hK₄) fun x => by
      rw [show Finset.univ.filter (fun i => x ∈ Sum.elim (Sum.elim K₁ K₂) (Sum.elim K₃ K₄) i) =
          ((Finset.univ.filter fun i => x ∈ K₁ i).disjSum
            (Finset.univ.filter fun i => x ∈ K₂ i)).disjSum
          ((Finset.univ.filter fun i => x ∈ K₃ i).disjSum
            (Finset.univ.filter fun i => x ∈ K₄ i)) from
          Finset.ext fun i => by rcases i with (i | i) | (i | i) <;> simp]
      simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]
      rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, hx₁ x, hx₂ x, hx₃ x, hx₄ x]
      have := h x
      omega
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib] at this
  omega

end FloerLinks.OneLine

namespace FloerLinks.Locality

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' Δ Δ' : PlaneWeb} {U : Set (ℝ × ℝ)}

/-- The upright strips over the segments that leave the set and meet the condition. -/
def wallSurface (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) (γ : Fin Γ.numEdges → Finset (Fin N))
    (P : Finset (Fin N) → Prop) : Set ((ℝ × ℝ) × ℝ) :=
  {x | x.2 ∈ Icc (0 : ℝ) 1 ∧ ∃ e, (Γ.tail e ∉ U ∨ Γ.head e ∉ U) ∧ P (γ e) ∧
    x.1 ∈ segment ℝ (Γ.tail e) (Γ.head e)}

section Meet

variable {W : FoamBetween Γ Γ'}

/-- A point of the piece in a triangle of the walls is over an end of an inner segment. -/
theorem isEnd_of_mem_piece (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    (y : Colouring N W.toFoam) {t t' : Fin W.numTriangles} (ht : IsLocal U W t)
    (ht' : ¬ IsLocal U W t') {x : (ℝ × ℝ) × ℝ} (hx : x ∈ convexHull ℝ (range (W.vertex t)))
    (hx' : x ∈ convexHull ℝ (range (W.vertex t'))) :
    x.1 ∈ U ∧ IsEnd U Γ x.1 := by
  obtain ⟨s, z, hs, hz, he, hxs⟩ := exists_mixed_sides hW hU ht ht' hx hx'
  obtain ⟨p, hpU, ha, -, hend⟩ := isEnd_of_mixed hW hU hΓ y hs hz he
  rw [show x.1 = p from hxs.trans ha]
  exact ⟨hpU, hend⟩

/-- Over an end of an inner segment a point of the strips in one context is one of the strips in
any context with the same coloured segments inside. -/
theorem mem_wallSurface_of_isEnd (hΓ : IsArcEnd U Γ) (hΔ : IsArcEnd U Δ)
    {γ : Fin Γ.numEdges → Finset (Fin N)} {δ : Fin Δ.numEdges → Finset (Fin N)}
    (hγ : Γ.IsColouring γ) (hδ : Δ.IsColouring δ)
    (hinner : innerSegments U Γ = innerSegments U Δ) (hcol : SameInnerColours U γ δ)
    {P : Finset (Fin N) → Prop} {x : (ℝ × ℝ) × ℝ} (hx : x ∈ wallSurface U Γ γ P)
    (hxU : x.1 ∈ U) (hend : IsEnd U Γ x.1) : x ∈ wallSurface U Δ δ P := by
  classical
  obtain ⟨hz, e, he, hP, hxe⟩ := hx
  obtain ⟨f, hf⟩ := hend
  have hxi : x.1 ∉ interior U := hΓ.notMem_interior he hxe
  have hfm : f ∈ innerAt U Γ x.1 := by simp [hf]
  have hfseg : ∀ {A : PlaneWeb} {g : Fin A.numEdges}, g ∈ A.segmentsThrough x.1 →
      x.1 ∈ segment ℝ (A.tail g) (A.head g) := by
    intro A g hg
    rcases PlaneWeb.mem_segmentsThrough.1 hg with h | h <;> rw [← h]
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  obtain ⟨hfp, hft, hfh⟩ := Finset.mem_filter.1 hfm
  have hγf : γ e = γ f := colour_eq_through hΓ hγ hxU hxi hxe (hfseg hfp)
  have hmem : (Γ.tail f, Γ.head f, Γ.thickness f) ∈ innerSegments U Γ := ⟨f, hft, hfh, rfl⟩
  rw [hinner] at hmem
  obtain ⟨f', -, -, hf'⟩ := hmem
  simp only [Prod.mk.injEq] at hf'
  have hf'p : f' ∈ Δ.segmentsThrough x.1 := PlaneWeb.mem_segmentsThrough.2
    ((PlaneWeb.mem_segmentsThrough.1 hfp).imp (fun h => hf'.1.symm.trans h)
      fun h => hf'.2.1.symm.trans h)
  have hcard : (Δ.segmentsThrough x.1).card = 2 := by
    have h := Δ.degree x.1 ((PlaneWeb.mem_segmentsThrough.1 hf'p).imp (fun h => ⟨f', h⟩)
      fun h => ⟨f', h⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h.resolve_right (hΔ.not_isVertex _ hxU hxi)
  obtain ⟨e', he'p, hne⟩ := Finset.exists_mem_ne (by rw [hcard]; norm_num) f'
  have hout : Δ.tail e' ∉ U ∨ Δ.head e' ∉ U := by
    by_contra hin
    rw [not_or, not_not, not_not] at hin
    have hmem' : (Δ.tail e', Δ.head e', Δ.thickness e') ∈ innerSegments U Δ :=
      ⟨e', hin.1, hin.2, rfl⟩
    rw [← hinner] at hmem'
    obtain ⟨g, hgt, hgh, hg⟩ := hmem'
    simp only [Prod.mk.injEq] at hg
    have hgm : g ∈ innerAt U Γ x.1 := Finset.mem_filter.2 ⟨PlaneWeb.mem_segmentsThrough.2
      ((PlaneWeb.mem_segmentsThrough.1 he'p).imp (fun h => hg.1.symm.trans h)
        fun h => hg.2.1.symm.trans h), hgt, hgh⟩
    rw [hf, Finset.mem_singleton] at hgm
    subst hgm
    exact hne (PlaneWeb.eq_of_ends Δ (by rw [hg.1, hg.2.1, hf'.1, hf'.2.1]))
  refine ⟨hz, e', hout, ?_, hfseg he'p⟩
  rwa [colour_eq_through hΔ hδ hxU hxi (hfseg he'p) (hfseg hf'p),
    ← hcol f f' hft hfh hf'.1.symm hf'.2.1.symm, ← hγf]

end Meet

section Split

variable {W : FoamBetween Γ Γ'}

open Classical in
/-- The triangles of the walls with the condition fill its strips. -/
theorem iUnion_wall_eq (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    (y : Colouring N W.toFoam) (P : Finset (Fin N) → Prop) :
    (⋃ t ∈ Finset.univ.filter fun t => P (y.pigments t) ∧ ¬ IsLocal U W t,
      convexHull ℝ (range (W.vertex t))) = wallSurface U Γ (W.bottomPigments y) P := by
  ext x
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  constructor
  · rintro ⟨t, ⟨hP, ht⟩, hx⟩
    obtain ⟨e, ho, hxe⟩ := exists_isOver_segment hW hU (exists_of_not_isLocal ht) hx
    exact ⟨(hW.2.2.1 t (exists_of_not_isLocal ht) hx).2, e, ho.outer hW,
      pigments_of_isOver hW y ho ▸ hP, hxe⟩
  · rintro ⟨hz, e, he, hP, hxe⟩
    obtain ⟨t, ho, hx⟩ := exists_isOver_mem hW hU hΓ he hxe hz
    exact ⟨t, ⟨(pigments_of_isOver hW y ho).symm ▸ hP, ho.not_isLocal hW⟩, hx⟩

open Classical in
/-- The points of the surface are those of the piece and those of the strips. -/
theorem mem_surface_iff (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    (y : Colouring N W.toFoam) (P : Finset (Fin N) → Prop) (x : (ℝ × ℝ) × ℝ) :
    x ∈ (⋃ t ∈ Finset.univ.filter fun t => P (y.pigments t), convexHull ℝ (range (W.vertex t))) ↔
      (∃ t, IsLocal U W t ∧ P (y.pigments t) ∧ x ∈ convexHull ℝ (range (W.vertex t))) ∨
        x ∈ wallSurface U Γ (W.bottomPigments y) P := by
  rw [← iUnion_wall_eq hW hU hΓ y P]
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  constructor
  · rintro ⟨t, hP, hx⟩
    by_cases ht : IsLocal U W t
    exacts [Or.inl ⟨t, ht, hP, hx⟩, Or.inr ⟨t, ⟨hP, ht⟩, hx⟩]
  · rintro (⟨t, -, hP, hx⟩ | ⟨t, ⟨hP, -⟩, hx⟩) <;> exact ⟨t, hP, hx⟩

/-- The triangles of a foam have their Euler characteristic as value. -/
theorem hasEulerValue_foam (W : FoamBetween Γ Γ') (A : Finset (Fin W.numTriangles)) :
    HasEulerValue (⋃ t ∈ A, convexHull ℝ (range (W.vertex t))) (eulerChar W.vertex A) :=
  hasEulerValue_triangles W.vertex W.triangle_injective
    (fun t => by simpa using W.embedded.2.1 t)
    (fun t t' => by simpa using W.embedded.2.2.1 t t') A

end Split

variable {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
  {δ : Fin Δ.numEdges → Finset (Fin N)} {δ' : Fin Δ'.numEdges → Finset (Fin N)}

open Classical in
/-- With the values of the strips of the two contexts the Euler characteristics of twin surfaces
have equal sums. -/
theorem IsContext.eulerChar_add_eq (C : IsContext U γ γ' δ δ') (P : Finset (Fin N) → Prop)
    {T : LocalTerm N} {W : FoamBetween Γ Γ'} {V : FoamBetween Δ Δ'} (hW : T.IsRealizedBy U W)
    (hV : T.IsRealizedBy U V) {y : Colouring N W.toFoam} {y' : Colouring N V.toFoam}
    (hb : W.bottomPigments y = γ) (hb' : V.bottomPigments y' = δ) (htw : IsTwinColouring U y y')
    {m m' : ℤ} (hm : HasEulerValue (wallSurface U Γ γ P) m)
    (hm' : HasEulerValue (wallSurface U Δ δ P) m') :
    eulerChar V.vertex (Finset.univ.filter fun t => P (y'.pigments t)) + m =
      eulerChar W.vertex (Finset.univ.filter fun t => P (y.pigments t)) + m' := by
  subst hb hb'
  have L := C.looksAlike hW hV
  have vW := hasEulerValue_foam W (Finset.univ.filter fun t => P (y.pigments t) ∧ ¬ IsLocal U W t)
  have vV := hasEulerValue_foam V
    (Finset.univ.filter fun t => P (y'.pigments t) ∧ ¬ IsLocal U V t)
  rw [iUnion_wall_eq L.walls L.strict L.arcs y P] at vW
  rw [iUnion_wall_eq L.walls' L.strict L.arcs' y' P] at vV
  have hrot : ∀ {A A' B B' : PlaneWeb} {X : FoamBetween A A'} {Y : FoamBetween B B'}
      {s : X.toFoam.Side} {s' : Y.toFoam.Side}, IsTwin X Y s s' →
      range (Y.vertex s'.1) = range (X.vertex s.1) := by
    intro A A' B B' X Y s s' h
    rw [range_vertex s', range_vertex s, h.1, h.2.1, h.2.2]
  have hsame : ∀ {t : Fin W.numTriangles} {s : W.toFoam.Side} {s' : V.toFoam.Side},
      IsTwin W V s s' → s.1 = t → IsLocal U W t → y'.pigments s'.1 = y.pigments t := by
    rintro t ⟨t₀, k⟩ ⟨t', k'⟩ h rfl hl
    refine htw _ t' hl ⟨k' - k, fun m => ?_⟩
    obtain hm | hm | hm : m = k ∨ m = k + 1 ∨ m = k + 2 := by omega
    · rw [hm, show k + (k' - k) = k' by abel]; exact h.1
    · rw [hm, show k + 1 + (k' - k) = k' + 1 by abel]; exact h.2.1
    · rw [hm, show k + 2 + (k' - k) = k' + 2 by abel]; exact h.2.2
  have hloc : ∀ x : (ℝ × ℝ) × ℝ,
      (∃ t, IsLocal U W t ∧ P (y.pigments t) ∧ x ∈ convexHull ℝ (range (W.vertex t))) ↔
        ∃ t, IsLocal U V t ∧ P (y'.pigments t) ∧ x ∈ convexHull ℝ (range (V.vertex t)) := by
    refine fun x => ⟨fun ⟨t, ht, hP, hx⟩ => ?_, fun ⟨t, ht, hP, hx⟩ => ?_⟩
    · obtain ⟨s', hs, -⟩ := L.exists_twin (s := (t, 0)) ht
      exact ⟨s'.1, hs.isLocal_iff.2 ht, (hsame hs rfl ht).symm ▸ hP, (hrot hs).symm ▸ hx⟩
    · obtain ⟨s, hs, -⟩ := L.symm.exists_twin (s := (t, 0)) ht
      have hl : IsLocal U W s.1 := hs.isLocal_iff.2 ht
      exact ⟨s.1, hl, (hsame hs.symm rfl hl) ▸ hP, (hrot hs).symm ▸ hx⟩
  have hwallW : ∀ x : (ℝ × ℝ) × ℝ,
      (∃ t, IsLocal U W t ∧ P (y.pigments t) ∧ x ∈ convexHull ℝ (range (W.vertex t))) →
      x ∈ wallSurface U Γ (W.bottomPigments y) P → x ∈ wallSurface U Δ (V.bottomPigments y') P := by
    rintro x ⟨t, ht, -, hxt⟩ hx
    obtain ⟨hz, e, he, -, hxe⟩ := id hx
    obtain ⟨t', ho, hxt'⟩ := exists_isOver_mem L.walls L.strict L.arcs he hxe hz
    obtain ⟨hxU, hend⟩ :=
      isEnd_of_mem_piece L.walls L.strict L.arcs y ht (ho.not_isLocal L.walls) hxt hxt'
    exact mem_wallSurface_of_isEnd L.arcs L.arcs' (isColouring_bottomPigments W y)
      (isColouring_bottomPigments V y') L.inner C.colours hx hxU hend
  have hwallV : ∀ x : (ℝ × ℝ) × ℝ,
      (∃ t, IsLocal U V t ∧ P (y'.pigments t) ∧ x ∈ convexHull ℝ (range (V.vertex t))) →
      x ∈ wallSurface U Δ (V.bottomPigments y') P → x ∈ wallSurface U Γ (W.bottomPigments y) P := by
    rintro x ⟨t, ht, -, hxt⟩ hx
    obtain ⟨hz, e, he, -, hxe⟩ := id hx
    obtain ⟨t', ho, hxt'⟩ := exists_isOver_mem L.walls' L.strict L.arcs' he hxe hz
    obtain ⟨hxU, hend⟩ :=
      isEnd_of_mem_piece L.walls' L.strict L.arcs' y' ht (ho.not_isLocal L.walls') hxt hxt'
    exact mem_wallSurface_of_isEnd L.arcs' L.arcs (isColouring_bottomPigments V y')
      (isColouring_bottomPigments W y) L.inner.symm
      (fun f f' hft hfh et eh =>
        (C.colours f' f (et.symm ▸ hft) (eh.symm ▸ hfh) et.symm eh.symm).symm)
      hx hxU hend
  have key := HasEulerValue.add_eq_add hasUniqueWeights_space
    (hasEulerValue_foam V (Finset.univ.filter fun t => P (y'.pigments t))) vW
    (hasEulerValue_foam W (Finset.univ.filter fun t => P (y.pigments t))) vV fun x => by
      have hV' := mem_surface_iff L.walls' L.strict L.arcs' y' P x
      have hW' := mem_surface_iff L.walls L.strict L.arcs y P x
      have hbW := hwallW x
      have hbV := hwallV x
      rw [← hloc x] at hV' hbV
      by_cases hl : ∃ t, IsLocal U W t ∧ P (y.pigments t) ∧
          x ∈ convexHull ℝ (range (W.vertex t))
      · rw [if_pos (hV'.2 (Or.inl hl)), if_pos (hW'.2 (Or.inl hl))]
        by_cases hw : x ∈ wallSurface U Γ (W.bottomPigments y) P
        · rw [if_pos hw, if_pos (hbW hl hw)]
        · rw [if_neg hw, if_neg (mt (hbV hl) hw)]
      · by_cases hw : x ∈ wallSurface U Γ (W.bottomPigments y) P <;>
          by_cases hv : x ∈ wallSurface U Δ (V.bottomPigments y') P
        · rw [if_pos (hV'.2 (Or.inr hv)), if_pos (hW'.2 (Or.inr hw)), if_pos hw, if_pos hv]
        · rw [if_neg fun h => (hV'.1 h).elim hl hv, if_pos (hW'.2 (Or.inr hw)), if_pos hw,
            if_neg hv, zero_add, add_zero]
        · rw [if_pos (hV'.2 (Or.inr hv)), if_neg fun h => (hW'.1 h).elim hl hw, if_neg hw,
            if_pos hv, zero_add, add_zero]
        · rw [if_neg fun h => (hV'.1 h).elim hl hv, if_neg fun h => (hW'.1 h).elim hl hw,
            if_neg hw, if_neg hv]
  rw [hm.eq hasUniqueWeights_space vW, hm'.eq hasUniqueWeights_space vV]
  omega

open Classical in
/-- **The Euler shift.**  Between two contexts of a piece the Euler characteristics of twin
surfaces differ by one number of the contexts. -/
theorem IsContext.exists_eulerShift (C : IsContext U γ γ' δ δ') (P : Finset (Fin N) → Prop) :
    ∃ n : ℤ, ∀ (T : LocalTerm N) (W : FoamBetween Γ Γ') (V : FoamBetween Δ Δ'),
      T.IsRealizedBy U W → T.IsRealizedBy U V →
      ∀ (y : Colouring N W.toFoam) (y' : Colouring N V.toFoam),
        W.bottomPigments y = γ → W.topPigments y = γ' → V.bottomPigments y' = δ →
        V.topPigments y' = δ' → IsTwinColouring U y y' →
          eulerChar V.vertex (Finset.univ.filter fun t => P (y'.pigments t)) =
            eulerChar W.vertex (Finset.univ.filter fun t => P (y.pigments t)) + n := by
  refine ⟨Classical.epsilon (HasEulerValue (wallSurface U Δ δ P)) -
    Classical.epsilon (HasEulerValue (wallSurface U Γ γ P)),
    fun T W V hW hV y y' hb _ hb' _ htw => ?_⟩
  subst hb hb'
  have L := C.looksAlike hW hV
  have vW := hasEulerValue_foam W (Finset.univ.filter fun t => P (y.pigments t) ∧ ¬ IsLocal U W t)
  have vV := hasEulerValue_foam V
    (Finset.univ.filter fun t => P (y'.pigments t) ∧ ¬ IsLocal U V t)
  rw [iUnion_wall_eq L.walls L.strict L.arcs y P] at vW
  rw [iUnion_wall_eq L.walls' L.strict L.arcs' y' P] at vV
  have := C.eulerChar_add_eq P hW hV rfl rfl htw (Classical.epsilon_spec ⟨_, vW⟩)
    (Classical.epsilon_spec ⟨_, vV⟩)
  omega

end FloerLinks.Locality
