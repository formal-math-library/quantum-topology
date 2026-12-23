/-
Flat bands in a planar handlebody under the maps of diagrams at a banded point.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CollaredSides
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatFramings
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ForkPlaces
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ForkStates
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkMaps
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StripPlaces

/-!
# Diagrams drawn in the collar of a planar handlebody

The map of a diagram at a banded point takes a handlebody with flat bands to the same handlebody
with flat bands.  Their middle lines are the old ones with the diagram drawn in a thin collar.  A
diagram from one point to the two points on an arc is drawn over the whole arc.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatFraming.exists_fusedMap`: diagrams at one point.
* `FurtherTheorems.GraphLikeBasis.IsWideEquiv.exists_isFlatFraming`: diagrams to two points.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory Function Manifold FurtherNotions.PointAction Set Skein WRT
open Canon (PlanarMatching TLCat)
open Canon.Skein (IsPlanarTangle)
open Canon.TL (diagram)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

section

variable {F : Type*} {S E : ExtendedSurface} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ} {ι : Type*} {s : Finset ι} {Z : ι → Set F} {l : ι → ℝ}
  {C : Set F} {T K T' K' : Set H.toBordismB.carrier} {P Q : BandedPoints S}

/-- Flat bands with a new picture in a thin collar over the rim are flat. -/
theorem IsFlatFraming.exists_isDrawnOver (h : IsFlatFraming P H κ s Z l C T K) (hκ : Injective κ)
    (hl : ∀ q ∈ s, 0 < l q) {d₀ d : ℝ} (hd : d < d₀)
    (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord q.1 < d₀ →
      ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ))
    (hK : ∀ q, halfLineCoord q.1 ≤ d → H.toBordismB.outCollar q ∈ K → q.2 ∈ levelZero H κ)
    (hQ : IsCollaredFraming Q H.toBordismB.outCollar T' K')
    (hoff : ∀ x ∉ H.toBordismB.outCollar '' {q | halfLineCoord q.1 < d},
      (x ∈ T' ↔ x ∈ T) ∧ (x ∈ K' ↔ x ∈ K)) {ξ : ℝ → S.surface.carrier} {Y : Set (ℝ × ℝ)}
    (hin : ∀ q, halfLineCoord q.1 ≤ d → (H.toBordismB.outCollar q ∈ T' → q.2 ∈ levelZero H κ) ∧
      (H.toBordismB.outCollar q ∈ K' ↔ (∃ z ∈ Y, z.2 = halfLineCoord q.1 ∧ ξ z.1 = q.2) ∨
        H.toBordismB.outCollar (halfLineMk 0, q.2) ∈ K ∧ q.2 ∉ ξ '' Icc (-1) 1)) :
    ∃ C', IsDrawnOver H κ ξ d Y C C' ∧ IsFlatFraming Q H κ s Z l C' T' K' := by
  have hne : ∀ x : F, ∀ q ∈ s, (x, (0 : ℝ)) ∉ Z q ×ˢ {l q} := fun x q hq hx => (hl q hq).ne hx.2
  have hC : ∀ x, x ∈ C ↔ (x, (0 : ℝ)) ∈ κ '' K := fun x => by
    rw [h.curves]
    refine ⟨fun hx => .inl ⟨hx, rfl⟩, fun hx => hx.elim And.left fun hx => ?_⟩
    obtain ⟨q, hq, hx⟩ := mem_iUnion₂.1 hx
    exact (hne x q hq hx).elim
  have hlow : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord q.1 ≤ d →
      q.2 ∈ levelZero H κ →
        κ (H.toBordismB.outCollar q) = (shadow H κ (halfLineCoord q.1) q.2, 0) :=
    fun q hq hy => Prod.ext (by rw [shadow, halfLineMk_coord]) ((hlev q (hq.trans_lt hd)).2 hy)
  refine ⟨{x | (x, 0) ∈ κ '' K'}, ⟨fun x hx => ?_, fun y hy r hr => ?_⟩, hQ, ?_, ?_⟩
  · have hout : ∀ w, κ w = (x, 0) → w ∉ H.toBordismB.outCollar '' {q | halfLineCoord q.1 < d} := by
      rintro _ e ⟨q, hq, rfl⟩
      have hq : halfLineCoord q.1 < d := hq
      have hy := (hlev q (hq.trans hd)).1 (congrArg Prod.snd e)
      exact hx _ hy _ ⟨halfLineCoord_nonneg _, hq⟩
        (congrArg Prod.fst ((hlow q hq.le hy).symm.trans e))
    rw [hC]
    constructor
    · rintro ⟨w, hw, e⟩
      exact ⟨w, ((hoff w (hout w e)).2).1 hw, e⟩
    · rintro ⟨w, hw, e⟩
      exact ⟨w, ((hoff w (hout w e)).2).2 hw, e⟩
  · have hr' : halfLineCoord (halfLineMk r) = r := halfLineCoord_mk_of_nonneg hr.1
    have h0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
    have h1 := hlow (halfLineMk r, y) (hr'.trans_le hr.2) hy
    have h2 := hlow (halfLineMk 0, y) (h0.trans_le (hr.1.trans hr.2)) hy
    have h3 := (hin (halfLineMk r, y) (hr'.trans_le hr.2)).2
    rw [hr'] at h1 h3
    rw [h0] at h2
    rw [hC, ← h2, hκ.mem_set_image, ← h3]
    show (_, (0 : ℝ)) ∈ κ '' K' ↔ _
    rw [← h1, hκ.mem_set_image]
  · ext ⟨x, t⟩
    constructor
    · rintro ⟨w, hw, e⟩
      by_cases ht : t = 0
      · subst ht
        exact .inl ⟨⟨w, hw, e⟩, rfl⟩
      · refine .inr ?_
        have hout : w ∉ H.toBordismB.outCollar '' {q | halfLineCoord q.1 < d} := by
          rintro ⟨q, hq, rfl⟩
          have hq : halfLineCoord q.1 < d := hq
          have hy := (hin q hq.le).1 (hQ.subset hw)
          exact ht ((congrArg Prod.snd e).symm.trans (congrArg Prod.snd (hlow q hq.le hy)))
        have h1 : (x, t) ∈ κ '' K := ⟨w, ((hoff w hout).2).1 hw, e⟩
        rw [h.curves] at h1
        exact h1.resolve_left fun h => ht h.2
    · rintro (⟨hx, rfl⟩ | hx)
      · exact hx
      · obtain ⟨q, hq, hx⟩ := mem_iUnion₂.1 hx
        obtain ⟨w, hw, e⟩ : (x, t) ∈ κ '' K := by
          rw [h.curves]
          exact .inr (mem_iUnion₂.2 ⟨q, hq, hx⟩)
        refine ⟨w, ((hoff w ?_).2).2 hw, e⟩
        rintro ⟨q', hq', rfl⟩
        have hq' : halfLineCoord q'.1 < d := hq'
        have h1 := congrArg Prod.snd (e.symm.trans (hlow q' hq'.le (hK q' hq'.le hw)))
        exact (hl q hq).ne ((show t = 0 from h1).symm.trans hx.2)
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    by_cases hout : w ∈ H.toBordismB.outCollar '' {q | halfLineCoord q.1 < d}
    · obtain ⟨q, hq, rfl⟩ := hout
      have hq : halfLineCoord q.1 < d := hq
      exact .inl (congrArg Prod.snd (hlow q hq.le ((hin q hq.le).1 hw)))
    · exact (h.levels ⟨w, ((hoff w hout).1).1 hw, rfl⟩).2

end

/-- The banded points of a planar handlebody lie on the rim. -/
theorem IsFlatPresentation.interval_mem_levelZero {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {S E : ExtendedSurface}
    {P : BandedPoints S} {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ} {nV nE : ℕ}
    {G : StripGraph F nV nE} {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ}
    (hκ : IsFlatPresentation G o point P H κ) (i : Fin P.count) :
    ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t ∈ levelZero H κ := fun t ht => by
  obtain ⟨h, -, -, ε, -, hi⟩ := hκ.ends i
  exact congrArg Prod.snd (hi t ht)

/-- The centres of the strands keep a distance from the ends of the interval. -/
theorem abs_cableStrand_lt {m N : ℕ} (r : Fin m) (h : m < N) :
    |cableStrand m r 0| < 1 - 1 / (2 * N) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 r.pos
  have hN : (m : ℝ) < N := Nat.cast_lt.2 h
  refine (abs_le_of_mem_strands (k := r) (k' := r) ⟨?_, ?_⟩).trans_lt
    (sub_lt_sub_left (by gcongr) _) <;> simp only [cableStrand] <;> gcongr <;> norm_num

/-- A slide moves the parameters between their old and their new places. -/
theorem slide_mem_Icc {φ : ℝ → ℝ} (hφ : Monotone φ) {a b t : ℝ} (ht : t ∈ Icc a b) (r : ℝ) :
    SlideAlongArc.slide φ r t ∈ Icc (min a (φ a)) (max b (φ b)) := by
  have h0 := Real.smoothTransition.nonneg r
  have h1 := Real.smoothTransition.le_one r
  have e : SlideAlongArc.slide φ r t =
      (1 - Real.smoothTransition r) * t + Real.smoothTransition r * φ t := by
    rw [SlideAlongArc.slide]
    ring
  rw [e]
  constructor
  · nlinarith [min_le_left a (φ a), min_le_right a (φ a), ht.1, hφ ht.1]
  · nlinarith [le_max_left b (φ b), le_max_right b (φ b), ht.2, hφ ht.2]

variable {S : ExtendedSurface} {P : BandedPoints S} {n : ℕ} {e : Fin n ↪ Fin P.count} {j : Fin n}
  {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {δ : ℂ}
  (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ0 : δ ≠ 0)
include hδ hδ0

/-- **The places of the map of a diagram** at a banded point. -/
theorem exists_fusedMap_places {m k : ℕ} (M : PlanarMatching m k)
    {F : PointFilling (fusedPoints P e j m)} {K : Set F.2.1.toBordismB.carrier}
    (hK : IsCollaredFraming (fusedPoints P e j m) F.2.1.toBordismB.outCollar F.2.2.1 K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (d : ℝ) (Y : Set (ℝ × ℝ)) (L K' : Set F.2.1.toBordismB.carrier)
      (hL : (fusedPoints P e j k).IsTangle F.2.1.toBordismB.outCollar L),
      0 < d ∧ d < ε ∧ (∀ z ∈ Y, |z.1| ≤ 1 - 1 / (2 * (m + k + 1 : ℕ))) ∧
      IsPlanarTangle (cableCentre k) (cableCentre m) 0 d Y M.reflect 0 ∧
      fusedMap P e j hp hA m k (diagram δ M) (rawMk p A F) =
        rawMk p A (⟨F.1, F.2.1, L, hL⟩ : PointFilling _) ∧
      IsCollaredFraming (fusedPoints P e j k) F.2.1.toBordismB.outCollar L K' ∧
      (∀ x ∉ F.2.1.toBordismB.outCollar '' {q | halfLineCoord q.1 < d},
        (x ∈ L ↔ x ∈ F.2.2.1) ∧ (x ∈ K' ↔ x ∈ K)) ∧
      ∀ q, halfLineCoord q.1 ≤ d →
        (F.2.1.toBordismB.outCollar q ∈ K → ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, P.interval (e i) t = q.2) ∧
        (F.2.1.toBordismB.outCollar q ∈ L → ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, P.interval (e i) t = q.2) ∧
        (F.2.1.toBordismB.outCollar q ∈ K' ↔
          (∃ z ∈ Y, z.2 = halfLineCoord q.1 ∧ P.interval (e j) z.1 = q.2) ∨
            F.2.1.toBordismB.outCollar (halfLineMk 0, q.2) ∈ K ∧
              q.2 ∉ P.interval (e j) '' Icc (-1) 1) := by
  obtain ⟨ε₁, hε₁, hst⟩ := hK.exists_straight F.2.1.toBordismB.isCollarMap_outCollar
  have hN : (1 : ℝ) ≤ (m + k + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 (m + k)
  obtain ⟨d, Y, L, K', hL, hd, hdε, hY, hYt, hF, hK', hoff, hin⟩ := exists_stripMap_places
    (B := subPoints P e fun l => P.colour (e l)) hp hA hδ hδ0 j (fun l => P.colour (e l)) M hK
    (lt_min hε hε₁) (η := 1 - 1 / (2 * (m + k + 1 : ℕ))) (sub_pos.2 (by
      rw [div_lt_one (by linarith)]; linarith)) (sub_le_self _ (by positivity))
    (fun r => abs_cableStrand_lt r (by omega)) fun r => abs_cableStrand_lt r (by omega)
  have hcc : ∀ k : ℕ, (fun r : Fin k => cableStrand k r 0) = cableCentre k := fun k =>
    funext fun r => by simp [cableStrand]
  rw [hcc, hcc] at hYt
  have h0 : halfLineCoord (halfLineMk 0) < ε₁ := (halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε₁
  -- the middle lines next to the boundary
  have hmid : ∀ y, F.2.1.toBordismB.outCollar (halfLineMk 0, y) ∈ K ↔ ∃ (i : Fin n)
      (r : Fin ((fusedPoints P e j m).colour i)), P.interval (e i) (cableStrand _ r 0) = y :=
    fun y => by
      refine (hst (halfLineMk 0, y) h0).2.trans ⟨fun ⟨i, hi⟩ => ⟨_, _, hi⟩, fun ⟨i, r, hi⟩ => ?_⟩
      obtain ⟨i', hi'⟩ := exists_cable_eq (fusedPoints P e j m) i r
      exact ⟨i', (hi' 0).trans hi⟩
  have hmem : ∀ {N : ℕ} (r : Fin N), cableStrand N r 0 ∈ Icc (-1 : ℝ) 1 := fun r =>
    cableStrand_mem_Icc r (by norm_num)
  refine ⟨d, Y, L, K', hL, hd, hdε.trans_le (min_le_left _ _), fun z hz => (hY z hz).le, hYt, hF,
    hK', hoff, fun q hq => ⟨fun h => ?_, fun h => ?_, (hin q hq).2.trans (or_congr Iff.rfl ?_)⟩⟩
  · obtain ⟨i, hi⟩ := (hst q (hq.trans_lt (hdε.trans_le (min_le_right _ _)))).2.1 h
    exact ⟨_, _, hmem _, hi⟩
  · obtain ⟨i, t, ht, hi⟩ := mem_iUnion.1 ((hin q hq).1 h)
    exact ⟨i, t, ht, hi⟩
  · rw [hmid]
    constructor
    · rintro ⟨i, hij, r, hr⟩
      have hi : (fusedPoints P e j m).colour i = P.colour (e i) :=
        update_of_ne hij m fun l => P.colour (e l)
      refine ⟨⟨i, Fin.cast hi.symm r, ?_⟩, ?_⟩
      · rw [cableStrand_congr hi (k' := r) rfl]
        exact hr
      · rintro ⟨t, ht, ht'⟩
        have h1 := P.interval_injective _ _ t ht _ (hmem r) (ht'.trans hr.symm)
        exact hij (e.injective h1.1.symm)
    · rintro ⟨⟨i, r, hr⟩, hq⟩
      have hij : i ≠ j := by
        rintro rfl
        exact hq ⟨_, hmem r, hr⟩
      have hi : (fusedPoints P e j m).colour i = P.colour (e i) :=
        update_of_ne hij m fun l => P.colour (e l)
      refine ⟨i, hij, Fin.cast hi r, ?_⟩
      rw [cableStrand_congr hi (k' := Fin.cast hi r) rfl] at hr
      exact hr

variable {F : Type*} {E : ExtendedSurface} [IsEmpty E.surface.carrier] {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ} (hκ : Injective κ)
  (hP : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t ∈ levelZero H κ) {d₀ : ℝ} (hd₀ : 0 < d₀)
  (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord q.1 < d₀ →
    ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ))
  {ι : Type*} {s : Finset ι} {Z : ι → Set F} {l : ι → ℝ} (hl : ∀ q ∈ s, 0 < l q) {C : Set F}
  {T K : Set H.toBordismB.carrier}
include hκ hP hd₀ hlev hl

/-- **The map of a diagram** at a banded point draws the diagram in a thin collar. -/
theorem IsFlatFraming.exists_fusedMap {m k : ℕ} (M : PlanarMatching m k)
    (hT : (fusedPoints P e j m).IsTangle H.toBordismB.outCollar T)
    (h : IsFlatFraming (fusedPoints P e j m) H κ s Z l C T K) :
    ∃ η < 1, ∀ ε > 0, ∃ (d : ℝ) (Y : Set (ℝ × ℝ)) (C' : Set F) (T' K' : Set H.toBordismB.carrier)
      (hT' : (fusedPoints P e j k).IsTangle H.toBordismB.outCollar T'), 0 < d ∧ d < ε ∧
      (∀ z ∈ Y, |z.1| ≤ η) ∧ IsPlanarTangle (cableCentre k) (cableCentre m) 0 d Y M.reflect 0 ∧
      IsDrawnOver H κ (P.interval (e j)) d Y C C' ∧
      IsFlatFraming (fusedPoints P e j k) H κ s Z l C' T' K' ∧
      fusedMap P e j hp hA m k (diagram δ M)
          (rawMk p A (P := fusedPoints P e j m) ⟨⟨E, inferInstance⟩, H, T, hT⟩) =
        rawMk p A (P := fusedPoints P e j k) ⟨⟨E, inferInstance⟩, H, T', hT'⟩ := by
  refine ⟨_, sub_lt_self 1 (by positivity : (0 : ℝ) < 1 / (2 * (m + k + 1 : ℕ))), fun ε hε => ?_⟩
  obtain ⟨d, Y, L, K', hL, hd, hdε, hY, hYt, hF, hK', hoff, hin⟩ := exists_fusedMap_places hp hA hδ
    hδ0 M (F := ⟨⟨E, inferInstance⟩, H, T, hT⟩) h.framing (lt_min hε hd₀)
  have hmem : ∀ {y}, (∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, P.interval (e i) t = y) → y ∈ levelZero H κ := by
    rintro _ ⟨i, t, ht, rfl⟩
    exact hP _ _ ht
  obtain ⟨C', hC', hflat⟩ := h.exists_isDrawnOver hκ hl (hdε.trans_le (min_le_right _ _))
    hlev (fun q hq hqK => hmem ((hin q hq).1 hqK)) hK' hoff fun q hq =>
      ⟨fun hqL => hmem ((hin q hq).2.1 hqL), (hin q hq).2.2⟩
  exact ⟨d, Y, C', L, K', hL, hd, hdε.trans_le (min_le_left _ _), hY, hYt, hC', hflat, hF⟩

/-- **The vertex of a fork drawn in the collar**: a matching at the one point, read as one for the
two points, is drawn in a thin collar over the arc. -/
theorem IsWideEquiv.exists_isFlatFraming {i₁ i₂ : Fin P.count} {γ : ℝ → S.surface.carrier}
    (hγ : IsWideInterval P i₁ i₂ γ) (hγ0 : ∀ t ∈ Icc (-1 : ℝ) 1, γ t ∈ levelZero H κ)
    (hj : e j = i₁) (he : ∀ i, i ∈ range e ↔ i ≠ i₂) {φ : ℝ → ℝ}
    (hφ : IsCableSlide (P.colour i₁) (P.colour i₂) φ)
    {χ : RawSpace p A (fusedPoints P e j (P.colour i₁ + P.colour i₂)) ≃ₗ[ℂ] RawSpace p A P}
    (hχ : IsWideEquiv i₁ i₂ γ φ χ) {m : ℕ} (V : PlanarMatching m (P.colour i₁ + P.colour i₂))
    (hT : (fusedPoints P e j m).IsTangle H.toBordismB.outCollar T)
    (h : IsFlatFraming (fusedPoints P e j m) H κ s Z l C T K) :
    ∃ η < 3 / 4, ∀ ε > 0, ∃ (d : ℝ) (Y : Set (ℝ × ℝ)) (C' : Set F)
      (T' K' : Set H.toBordismB.carrier) (hT' : P.IsTangle H.toBordismB.outCollar T'),
      0 < d ∧ d < ε ∧ (∀ z ∈ Y, |z.1| ≤ η) ∧
      IsPlanarTangle (forkPlaces (P.colour i₁) (P.colour i₂)) (fun k => (cableCentre m k - 2) / 4) 0
        d Y V.reflect 0 ∧
      IsDrawnOver H κ γ d Y C C' ∧ IsFlatFraming P H κ s Z l C' T' K' ∧
      toState p A P (χ (fusedMap P e j hp hA m _ (diagram δ V)
        (rawMk p A (P := fusedPoints P e j m) ⟨⟨E, inferInstance⟩, H, T, hT⟩))) =
          PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T', hT'⟩ := by
  have hmono : StrictMono φ := strictMono_of_deriv_pos hφ.deriv_pos
  have hrep : SlideAlongArc.IsReparam φ := ⟨hφ.contDiff, fun t _ => hφ.deriv_pos t,
    hφ.eq_self _ (by norm_num), hφ.eq_one⟩
  set u : ℝ := 1 - 1 / (2 * (m + (P.colour i₁ + P.colour i₂) + 1 : ℕ)) with hu
  have hu1 : u < 1 := sub_lt_self 1 (by positivity)
  have h₁ := hmono (show -(3 / 4) < (-u - 2) / 4 by linarith)
  have h₂ := hmono (show (u - 2) / 4 < -(1 / 4) by linarith)
  rw [hφ.eq_self _ le_rfl] at h₁
  rw [hφ.eq_quarter] at h₂
  refine ⟨max (-min ((-u - 2) / 4) (φ ((-u - 2) / 4))) (max ((u - 2) / 4) (φ ((u - 2) / 4))),
    max_lt (neg_lt.1 (lt_min (by linarith) h₁)) (max_lt (by linarith) h₂), fun ε hε => ?_⟩
  obtain ⟨d, Y, L, K', hL, hd, hdε, hY, hYt, hF, hK', hoff, hin⟩ := exists_fusedMap_places hp hA hδ
    hδ0 V (F := ⟨⟨E, inferInstance⟩, H, T, hT⟩) h.framing (lt_min hε hd₀)
  obtain ⟨θ, Φ, hθ, hθ1, hθ0, hΦγ, hΦo, hΦoff, hΦK, hT', hmk⟩ :=
    hχ.exists_slide ⟨⟨E, inferInstance⟩, H, L, hL⟩ hd
  set c := H.toBordismB.outCollar with hc
  have hci : Injective c := H.toBordismB.injective_outCollar
  let f : ℝ × ℝ → ℝ × ℝ := fun z => (SlideAlongArc.slide φ (θ z.2) ((z.1 - 2) / 4), z.2)
  have hsub : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → (t - 2) / 4 ∈ Icc (-1 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hint : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → P.interval (e j) t = γ ((t - 2) / 4) := fun ht => by
    rw [hj, hγ.left _ ht]
  -- the banded points under the slide
  have hpt : ∀ {y}, (∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, P.interval (e i) t = y) →
      (∃ t ∈ Icc (-1 : ℝ) 1, P.interval (e j) t = y) ∨
        y ∉ γ '' Icc (-1) 1 ∧ y ∈ levelZero H κ ∧ ∀ q, Φ (c (q, y)) = c (q, y) := by
    rintro _ ⟨i, t, ht, rfl⟩
    by_cases hi : e i = i₁
    · exact .inl ⟨t, ht, by rw [hj, hi]⟩
    · have hi₂ := (he _).1 ⟨i, rfl⟩
      exact .inr ⟨hγ.off _ hi hi₂ t ht, hP _ _ ht,
        fun q => hΦo q _ hi hi₂ t ht⟩
  have hΦj : ∀ q, ∀ t ∈ Icc (-1 : ℝ) 1, Φ (c (q, P.interval (e j) t)) =
      c (q, γ (SlideAlongArc.slide φ (θ (halfLineCoord q)) ((t - 2) / 4))) := fun q t ht => by
    rw [hint ht]
    exact hΦγ q _ (hsub ht)
  have hback : ∀ {X : Set H.toBordismB.carrier}, (∀ q, halfLineCoord q.1 ≤ d → c q ∈ X →
      ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, P.interval (e i) t = q.2) → ∀ q, halfLineCoord q.1 ≤ d →
      c q ∈ Φ '' X → ∃ y, c (q.1, y) ∈ X ∧ Φ (c (q.1, y)) = c q := by
    rintro X hX q hq ⟨w, hw, hwq⟩
    by_cases hwd : w ∈ c '' {q | halfLineCoord q.1 < d}
    · obtain ⟨q', hq', rfl⟩ := hwd
      have h1 : q'.1 = q.1 := by
        rcases hpt (hX q' (le_of_lt hq') hw) with ⟨t, ht, h2⟩ | ⟨-, -, h2⟩
        · have h3 := hΦj q'.1 t ht
          rw [h2] at h3
          exact (Prod.ext_iff.1 (hci (h3.symm.trans hwq))).1
        · exact (Prod.ext_iff.1 (hci ((h2 q'.1).symm.trans hwq))).1
      exact ⟨q'.2, by rw [← h1]; exact hw, by rw [← h1]; exact hwq⟩
    · have h1 : w = c q := (hΦoff w hwd).symm.trans hwq
      subst h1
      exact ⟨q.2, hw, hwq⟩
  have hoff' : ∀ (X : Set H.toBordismB.carrier), ∀ x ∉ c '' {q | halfLineCoord q.1 < d},
      x ∈ Φ '' X ↔ x ∈ X := fun X x hx => by
    conv_lhs => rw [← hΦoff x hx]
    exact Φ.injective.mem_set_image
  have hK'L := hK'.subset
  have hin' : ∀ q, halfLineCoord q.1 ≤ d → (c q ∈ Φ '' L → q.2 ∈ levelZero H κ) ∧
      (c q ∈ Φ '' K' ↔ (∃ z ∈ f '' Y, z.2 = halfLineCoord q.1 ∧ γ z.1 = q.2) ∨
        c (halfLineMk 0, q.2) ∈ K ∧ q.2 ∉ γ '' Icc (-1) 1) := by
    refine fun q hq => ⟨fun hqL => ?_, ?_⟩
    · obtain ⟨y, hy, hyq⟩ := hback (fun q hq => (hin q hq).2.1) q hq hqL
      rcases hpt ((hin (q.1, y) hq).2.1 hy) with ⟨t, ht, h1⟩ | ⟨-, h1, h2⟩
      · subst h1
        rw [hΦj q.1 t ht] at hyq
        rw [← congrArg Prod.snd (hci hyq)]
        exact hγ0 _ (hrep.slide_mem _ (hsub ht))
      · rw [h2] at hyq
        rw [← congrArg Prod.snd (hci hyq)]
        exact h1
    · constructor
      · intro hqK
        obtain ⟨y, hy, hyq⟩ := hback (fun q hq h => (hin q hq).2.1 (hK'L h)) q hq hqK
        rcases (hin (q.1, y) hq).2.2.1 hy with ⟨z, hz, hz2, h1⟩ | ⟨h1, h2⟩
        · have hz1 : z.1 ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((hY z hz).trans hu1.le)
          have h1 : P.interval (e j) z.1 = y := h1
          subst h1
          rw [hΦj q.1 _ hz1] at hyq
          refine .inl ⟨f z, mem_image_of_mem f hz, hz2, ?_⟩
          rw [← congrArg Prod.snd (hci hyq)]
          show γ (SlideAlongArc.slide φ (θ z.2) _) = _
          rw [show z.2 = halfLineCoord q.1 from hz2]
        · have h0 : halfLineCoord (halfLineMk 0) ≤ d :=
            (halfLineCoord_mk_of_nonneg le_rfl).trans_le hd.le
          rcases hpt ((hin (halfLineMk 0, y) h0).1 h1) with ⟨t, ht, h3⟩ | ⟨h3, -, h4⟩
          · exact (h2 ⟨t, ht, h3⟩).elim
          · rw [h4] at hyq
            have h5 : y = q.2 := congrArg Prod.snd (hci hyq)
            subst h5
            exact .inr ⟨h1, h3⟩
      · rintro (⟨_, ⟨z, hz, rfl⟩, hz2, h1⟩ | ⟨h1, h2⟩)
        · have hz1 : z.1 ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((hY z hz).trans hu1.le)
          refine ⟨c (q.1, P.interval (e j) z.1), 
            (hin (q.1, P.interval (e j) z.1) hq).2.2.2 (.inl ⟨z, hz, hz2, rfl⟩), ?_⟩
          rw [hΦj q.1 _ hz1, ← show z.2 = halfLineCoord q.1 from hz2]
          exact congrArg (fun y => c (q.1, y)) h1
        · have h0 : halfLineCoord (halfLineMk 0) ≤ d :=
            (halfLineCoord_mk_of_nonneg le_rfl).trans_le hd.le
          have h3 : q.2 ∉ P.interval (e j) '' Icc (-1) 1 := by
            rintro ⟨t, ht, h4⟩
            exact h2 ⟨_, hsub ht, (hint ht).symm.trans h4⟩
          rcases hpt ((hin (halfLineMk 0, q.2) h0).1 h1) with ⟨t, ht, h4⟩ | ⟨-, -, h4⟩
          · exact (h3 ⟨t, ht, h4⟩).elim
          · exact ⟨c q, (hin q hq).2.2.2 (.inr ⟨h1, h3⟩), h4 q.1⟩
  obtain ⟨C', hC', hflat⟩ := h.exists_isDrawnOver hκ hl (hdε.trans_le (min_le_right _ _))
    hlev (fun q hq hqK => by
      obtain ⟨i, t, ht, h1⟩ := (hin q hq).1 hqK
      exact h1 ▸ hP _ _ ht) (hΦK K' hK')
    (fun x hx => ⟨(hoff' L x hx).trans (hoff x hx).1, (hoff' K' x hx).trans (hoff x hx).2⟩)
    hin'
  refine ⟨d, f '' Y, C', Φ '' L, Φ '' K', hT', hd, hdε.trans_le (min_le_left _ _), ?_,
    tangle_image hYt (f := f) ?_ (fun z w hzw => ?_) ?_ fun z hz => ⟨hz, id⟩, hC', hflat,
    (congrArg (fun x => toState p A P (χ x)) hF).trans hmk⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h3 := abs_le.1 (hY z hz)
    have h4 := slide_mem_Icc hmono.monotone (a := (-u - 2) / 4) (b := (u - 2) / 4)
      (t := (z.1 - 2) / 4) ⟨by linarith [h3.1], by linarith [h3.2]⟩ (θ z.2)
    exact abs_le.2 ⟨(neg_le.1 (le_max_left _ _)).trans h4.1, h4.2.trans (le_max_right _ _)⟩
  · exact ((SlideAlongArc.contDiff_slide hφ.contDiff).continuous.comp
      ((hθ.comp continuous_snd).prodMk ((continuous_fst.sub continuous_const).div_const 4))).prodMk
        continuous_snd
  · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hzw
    have h4 : z.2 = w.2 := h4
    have h3 : SlideAlongArc.slide φ (θ z.2) _ = SlideAlongArc.slide φ (θ w.2) _ := h3
    rw [h4] at h3
    have h5 := (strictMono_of_deriv_pos fun t => by
      rw [(SlideAlongArc.hasDerivAt_slide hφ.contDiff (θ w.2) t).deriv]
      exact SlideAlongArc.slide_deriv_pos (hφ.deriv_pos t) _).injective h3
    exact Prod.ext (by linarith) h4
  · have h0 : ∀ {k : ℕ} (r : Fin k), cableStrand k r 0 = cableCentre k r := fun r => by
      simp [cableStrand]
    rintro (r | r)
    · refine Prod.ext ?_ rfl
      show SlideAlongArc.slide φ (θ 0) ((cableCentre _ r - 2) / 4) = forkPlaces _ _ r
      rw [hθ1 0 (half_pos hd).le, SlideAlongArc.slide_one]
      refine Fin.addCases (fun r => ?_) (fun r => ?_) r
      · rw [forkPlaces_castAdd, ← h0, ← h0]
        exact hφ.left r 0 (by norm_num)
      · rw [forkPlaces_natAdd, ← h0, ← h0]
        exact hφ.right r 0 (by norm_num)
    · refine Prod.ext ?_ rfl
      show SlideAlongArc.slide φ (θ d) ((cableCentre m r - 2) / 4) = (cableCentre m r - 2) / 4
      rw [hθ0 d le_rfl, SlideAlongArc.slide_zero]

end FurtherTheorems.GraphLikeBasis
