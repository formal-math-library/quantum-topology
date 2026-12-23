/-
The 3-manifolds with tangles that the maps of drawings give.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.ThroughBands
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CollaredFraming
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CylinderDepth
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StripFunctor

/-!
# The places of drawn tangles

The linear map of a tangle drawn in the strips over banded points takes a 3-manifold with a tangle
to the same 3-manifold with another tangle.  When the bands of the first run along the collar, the
second can be found in a thin collar: there its middle lines are those of the drawing, and below
they are those of the first.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsDrawnTangle.isCollaredFraming`: bands continued by a drawing.
* `FurtherTheorems.GraphLikeBasis.exists_drawnMap_places`: the map of a drawn tangle.
* `FurtherTheorems.GraphLikeBasis.exists_stripMap_places`: the map of a diagram at a banded point.
-/

noncomputable section

open BordismB Function Set GilmerMasbaum FurtherNotions.PointAction Skein
open Canon (PlanarMatching)
open Canon.Skein (IsPlanarTangle)
open Canon.TL (diagram)
open WRT (BandedPoints PointFilling)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

variable {S : ExtendedSurface} {B : BandedPoints S} {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
  (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {c c' : Fin B.count → ℕ}
  {T : Fin B.count → Set (ℝ × ℝ)} {V : Set (BordismB.cylinder S.surface).carrier}

/-- **Bands continued by a drawing**: in a gluing with the cylinder over the surface the bands of a
tangle and those of a drawing make bands along the collar, with the union of the middle lines. -/
theorem IsDrawnTangle.isCollaredFraming (hV : IsDrawnTangle B c c' T V)
    {M : ClosedOrientedManifold 2} {W X : BordismB M S.surface} {T₀ K : Set W.carrier}
    (hK : IsCollaredFraming (B.recolour c') W.outCollar T₀ K) {j₁ : W.carrier → X.carrier}
    {j₂ : (BordismB.cylinder S.surface).carrier → X.carrier}
    (hg : BordismB.IsGluing W (BordismB.cylinder S.surface) X j₁ j₂) :
    IsCollaredFraming (B.recolour c) X.outCollar (j₁ '' T₀ ∪ j₂ '' V) (j₁ '' K ∪
      j₂ '' ⋃ l, pictureChart B stripLevel l '' stripLines (c l) (c' l) (T l)) := by
  obtain ⟨n₁, m₁, b₁, a₁, δ₁, hp₁, rfl, rfl, hδ₁, hend₁⟩ :=
    hK.exists_param W.injective_outCollar one_pos
  obtain ⟨N, M, b, a, hpic, rfl⟩ := hV
  have he : bandSet (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → (cylinder S.surface).carrier)) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => j.elim0
  obtain ⟨n₂, m₂, b₂, a₂, hp₂, hset₂, hcore₂, -, -, -, δ₂, hδ₂, hend₂⟩ :=
    exists_cylinderBands B (fun _ => stripLevel_spec.1) c c' hpic (b₀ := fun j : Fin 0 => j.elim0)
      ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
      (fun j => j.elim0) fun i => he ▸ empty_disjoint _
  rw [he, empty_union] at hset₂
  have hr : (range fun p : Fin 0 × ℝ =>
      (p.1.elim0 : ℝ × ℝ → (cylinder S.surface).carrier) (p.2, 0)) = ∅ := by
    rw [range_eq_empty_iff]
    infer_instance
  rw [hr, empty_union] at hcore₂
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨n, m, b', a', hp, hset, hmid, hends, -⟩ := hg.exists_runsAlong_union
    (η := (B.recolour c').cable) (B.recolour c').contMDiffOn_cable
    (fun i i' t ht t' ht' e => (B.recolour c').cable_eq_cable ht ht' e)
    (F₁ := fun i : Fin 0 => (i.elim0 : ℝ → W.carrier)) (fun i => i.elim0)
    (F₂ := fun j t => (cylinder S.surface).outCollar
      (Manifold.halfLineMk 0, (B.recolour c).cable j t))
    (fun i t _ h => disjoint_left.1 (cylinder S.surface).disjoint_range
      (image_subset_range _ _ h) (mem_range_self _))
    (hp₁.congr_framedPoints (fun i => ⟨Fin.natAdd 0 i, fun t _ => by rw [Fin.append_right]⟩)
      fun i' => Fin.addCases (fun i => i.elim0) (fun i => ⟨i, fun t _ => by
        rw [Fin.append_right]⟩) i')
    hp₂ (κ := 1) (δ := min δ₁ δ₂) one_pos (lt_min hδ₁ hδ₂)
    (fun j e i hi s hs t ht => hend₁ j e i hi s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ t ht)
    (fun j e i hi s hs t ht => (hend₂ j e s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).2 i hi t ht)
  obtain ⟨ρ, hρ, hout⟩ := hg.exists_outCollar
  have hout0 : ∀ y, j₂ ((cylinder S.surface).outCollar (Manifold.halfLineMk 0, y)) =
      X.outCollar (Manifold.halfLineMk 0, y) := fun y =>
    hout _ ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hρ)
  -- the ends run along the collar
  have key : ∀ j ζ, ∃ i, ∃ ν > 0, ∀ s ∈ Icc (0 : ℝ) (min δ₂ (min (ρ / 2) 1)),
      ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a' j) ζ (ν * s, t) =
        X.outCollar (Manifold.halfLineMk s, (B.recolour c).cable i t) := fun j ζ => by
    obtain ⟨ν, hν, ⟨-, -, i, -⟩ | ⟨j', e, i, hi, hs⟩⟩ := hends j ζ
    · exact i.elim0
    refine ⟨i, ν, hν, fun s hs' t ht => ?_⟩
    rw [hs s ⟨hs'.1, hs'.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩ t ht,
      (hend₂ j' e s ⟨hs'.1, hs'.2.trans (min_le_left _ _)⟩).1 i hi t ht, productEnd, one_mul]
    refine hout _ ((Manifold.halfLineCoord_mk_of_nonneg hs'.1).trans_lt ?_)
    linarith [hs'.2.trans ((min_le_right _ _).trans (min_le_left _ _))]
  choose ι ν hν key using key
  have hr : 0 < min δ₂ (min (ρ / 2) 1) := lt_min hδ₂ (lt_min (half_pos hρ) one_pos)
  obtain ⟨δ, hδ, hδν⟩ := Pi.exists_forall_pos_add_lt (x := 0)
    (y := fun x : Fin m × Bool => ν x.1 x.2 * min δ₂ (min (ρ / 2) 1)) fun x => mul_pos (hν _ _) hr
  refine ⟨n, m, b', a', δ, hp.congr_framedPoints (fun i => ?_) fun i => ⟨Fin.natAdd 0 i,
    fun t _ => ?_⟩, ?_, ?_, hδ, fun j ζ => ⟨ι j ζ, (ν j ζ)⁻¹, inv_pos.2 (hν j ζ),
      fun q hq hqδ => ?_⟩⟩
  · refine Fin.addCases (fun i => i.elim0) (fun i => ⟨i, fun t _ => ?_⟩) i
    rw [Fin.append_right, hout0]
  · rw [Fin.append_right, hout0]
  · rw [hset, hset₂]
  · rw [← hcore₂, ← hmid]
    ext x
    simp only [mem_union, mem_ofPred_eq, mem_Icc, and_assoc]
  · have h1 : q.1 / ν j ζ ≤ min δ₂ (min (ρ / 2) 1) := by
      rw [div_le_iff₀' (hν j ζ)]
      exact hqδ.trans (by simpa using (hδν (j, ζ)).le)
    have h2 := key j ζ _ ⟨div_nonneg hq.1.1 (hν j ζ).le, h1⟩ q.2 hq.2
    rw [mul_div_cancel₀ _ (hν j ζ).ne'] at h2
    rw [productEnd, ← div_eq_inv_mul]
    exact h2

/-- The lines of a drawing end at the upper edge in the strands there. -/
theorem stripLines_level {m n : ℕ} {U : Set (ℝ × ℝ)} (hU : ∀ z ∈ U, |z.2| ≤ 43 / 2) {z : ℝ × ℝ}
    (hz : z ∈ stripLines m n U) :
    z.2 ∈ Icc (-24 : ℝ) 24 ∧ (z.2 = 24 → ∃ r, z.1 = strandPlace n r 0) := by
  rcases hz with (hz | ⟨hl, -⟩) | ⟨hl, hr⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 (hU z hz)
    exact ⟨⟨by linarith, by linarith⟩, fun h => by linarith⟩
  · exact ⟨⟨hl.1, by linarith [hl.2]⟩, fun h => by linarith [hl.2]⟩
  · exact ⟨⟨by linarith [hl.1], hl.2⟩, fun _ => hr⟩

/-- A drawn tangle put into a thin collar of a 3-manifold, below a tangle whose bands run along the
collar. -/
theorem IsDrawnTangle.exists_isGluing (hV : IsDrawnTangle B c c' T V)
    (hT : ∀ l, ∀ z ∈ T l, |z.2| ≤ 43 / 2) {M : ClosedOrientedManifold 2} {U : BordismB M S.surface}
    {T₀ K : Set U.carrier} (hK : IsCollaredFraming (B.recolour c') U.outCollar T₀ K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (φ : ℝ → ℝ) (j₁ : U.carrier → U.carrier)
      (j₂ : (BordismB.cylinder S.surface).carrier → U.carrier) (K' : Set U.carrier),
      BordismB.IsGluing U (BordismB.cylinder S.surface) U j₁ j₂ ∧
      Continuous φ ∧ StrictMonoOn φ (Icc (-24) 24) ∧ φ (-24) = 0 ∧ φ 24 < ε ∧
      IsCollaredFraming (B.recolour c) U.outCollar (j₁ '' T₀ ∪ j₂ '' V) K' ∧
      (∀ x ∉ U.outCollar '' {q | Manifold.halfLineCoord q.1 < φ 24},
        (x ∈ j₁ '' T₀ ∪ j₂ '' V ↔ x ∈ T₀) ∧ (x ∈ K' ↔ x ∈ K)) ∧
      ∀ q, Manifold.halfLineCoord q.1 ≤ φ 24 →
        (U.outCollar q ∈ j₁ '' T₀ ∪ j₂ '' V → q.2 ∈ intervalSet B) ∧
        (U.outCollar q ∈ K' ↔ ∃ l, ∃ z ∈ stripLines (c l) (c' l) (T l),
          φ z.2 = Manifold.halfLineCoord q.1 ∧ B.interval l ((z.1 - 3) / (3 / 2)) = q.2) := by
  have hcoll := U.isCollarMap_outCollar
  obtain ⟨ε₀, hε₀, hst⟩ := hK.exists_straight hcoll
  obtain ⟨ψ, j₁, j₂, hg, hψ, hanti, hψ1, hψ0, hj₂, hj₁⟩ := exists_isGluing_depth U (lt_min hε hε₀)
  obtain ⟨hθ1, hθ0, hθanti, hθI⟩ := stripLevel_spec.1.bounds
  have hψnn : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ψ u ∧ ψ u ≤ ψ 0 := fun u hu =>
    ⟨hψ1 ▸ hanti.antitoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2,
      hanti.antitoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1⟩
  have hψε : ψ 0 < ε₀ := hψ0.trans_le (min_le_right _ _)
  have hT₁ := hj₁ T₀ _ fun q hq => (hst q (hq.trans_le (min_le_right _ _))).1
  have hK₁ := hj₁ K {y | ∃ i, (B.recolour c').cable i 0 = y} fun q hq =>
    (hst q (hq.trans_le (min_le_right _ _))).2
  have hfr := hV.isCollaredFraming hK hg
  have hcoord : ∀ (u : Icc (0 : ℝ) 1), Manifold.halfLineCoord (Manifold.halfLineMk (ψ u)) = ψ u :=
    fun u => Manifold.halfLineCoord_mk_of_nonneg (hψnn u u.2).1
  -- the cylinder meets the part below it at the incoming end
  have hlow : ∀ (u : Icc (0 : ℝ) 1) y, U.outCollar (Manifold.halfLineMk (ψ u), y) ∉
      U.outCollar '' {q | Manifold.halfLineCoord q.1 < ψ 0} → (u : ℝ) = 0 := fun u y h => by
    refine hanti.injOn u.2 ⟨le_rfl, zero_le_one⟩ ((hψnn u u.2).2.antisymm (not_lt.1 fun h' => ?_))
    exact h ⟨_, (hcoord u).trans_lt h', rfl⟩
  refine ⟨fun v => ψ (stripLevel v), j₁, j₂, _, hg, hψ.comp stripLevel_spec.1.smooth.continuous,
    fun u hu v hv huv => hanti (hθI v hv) (hθI u hu) (hθanti hu hv huv), by simp only [hθ1, hψ1],
    ?_, hfr, ?_, ?_⟩
  · simp only [hθ0]
    exact hψ0.trans_le (min_le_left _ _)
  · simp only [hθ0]
    refine fun x hx => ⟨⟨?_, fun h => Or.inl (hT₁.superset ⟨h, hx⟩)⟩, ?_,
      fun h => Or.inl (hK₁.superset ⟨h, hx⟩)⟩
    · rintro (h | ⟨w, hw, rfl⟩)
      · exact (hT₁.subset h).1
      · rw [hj₂] at hx ⊢
        obtain ⟨q, hq, rfl⟩ := (mem_inCollar_image_iff_of_cylinder (BordismB.cylinder S.surface)
          (cylinderDiffeomorph S.surface) (fun _ => rfl) w).2 (hlow _ _ hx)
        obtain ⟨δ, hδ, hin⟩ := hV.isThrough.exists_inCollar
        exact (hst _ ((hcoord _).trans_lt ((hψnn _ (Subtype.prop _)).2.trans_lt hψε))).1.2
          ((hin q ((show Manifold.halfLineCoord q.1 = 0 from hq).trans_lt hδ)).1 hw)
    · rintro (h | ⟨_, hw, rfl⟩)
      · exact (hK₁.subset h).1
      · obtain ⟨l, z, hz, rfl⟩ := mem_iUnion.1 hw
        obtain ⟨hz1, hz2⟩ := stripLines_level (hT l) hz
        obtain ⟨e1, e2⟩ := pictureChart_coords stripLevel_spec.1 l (P := B) hz1
        rw [hj₂] at hx ⊢
        have h0 := e1.symm.trans (hlow _ _ hx)
        obtain ⟨r, hr⟩ := hz2 (hθanti.injOn hz1 ⟨by norm_num, le_rfl⟩ (h0.trans hθ0.symm))
        refine (hst _ ((hcoord _).trans_lt ((hψnn _ (Subtype.prop _)).2.trans_lt hψε))).2.2
          ⟨finSigmaFinEquiv ⟨l, r⟩, ?_⟩
        rw [e2, hr, strandPlace_arg]
        exact congrArg (fun x : Σ i, Fin (c' i) => B.interval x.1 (cableStrand _ x.2 0))
          (finSigmaFinEquiv.symm_apply_apply ⟨l, r⟩)
  · simp only [hθ0]
    refine fun q hq => ⟨?_, ?_, ?_⟩
    · rintro (h | ⟨w, hw, he⟩)
      · exact cableSet_subset_intervalSet (P := B.recolour c')
          ((hst q (hq.trans_lt hψε)).1.1 (hT₁.subset h).1)
      · obtain ⟨N, M', b, a, hpic, rfl⟩ := hV
        obtain ⟨l, z, hz, rfl⟩ := mem_iUnion.1 hw
        rw [hj₂] at he
        have h1 := congrArg Prod.snd (U.injective_outCollar he)
        rw [pictureChart, Diffeomorph.apply_symm_apply] at h1
        obtain ⟨h2, h3⟩ := abs_lt.1 ((hpic l).over_interval z hz)
        exact mem_iUnion.2 ⟨l, _, window_arg_mem ⟨by linarith, by linarith⟩, h1⟩
    · rintro (h | ⟨_, hw, he⟩)
      · obtain ⟨h1, h2⟩ := hK₁.subset h
        obtain ⟨i, hi⟩ := (hst q (hq.trans_lt hψε)).2.1 h1
        refine ⟨(finSigmaFinEquiv.symm i).1, (strandPlace _ (finSigmaFinEquiv.symm i).2 0, 24),
          Or.inr ⟨⟨by norm_num, le_rfl⟩, _, rfl⟩, ?_, ?_⟩
        · simp only [hθ0]
          exact hq.antisymm' (not_lt.1 fun h' => h2 ⟨q, h', rfl⟩)
        · rw [strandPlace_arg]
          exact hi
      · obtain ⟨l, z, hz, rfl⟩ := mem_iUnion.1 hw
        obtain ⟨hz1, -⟩ := stripLines_level (hT l) hz
        obtain ⟨e1, e2⟩ := pictureChart_coords stripLevel_spec.1 l (P := B) hz1
        rw [hj₂] at he
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (U.injective_outCollar he)
        refine ⟨l, z, hz, ?_, e2.symm.trans h2⟩
        rw [← h1, hcoord, e1]
    · rintro ⟨l, z, hz, h1, h2⟩
      obtain ⟨hz1, -⟩ := stripLines_level (hT l) hz
      obtain ⟨e1, e2⟩ := pictureChart_coords stripLevel_spec.1 l (P := B) hz1
      refine Or.inr ⟨_, mem_iUnion.2 ⟨l, z, hz, rfl⟩, ?_⟩
      rw [hj₂, e1, e2, h1, h2, Manifold.halfLineMk_coord]

/-- **The places of a drawn tangle.**  The map of a drawn tangle takes a 3-manifold with a tangle
whose bands run along the collar to the same 3-manifold with another such tangle.  It differs only
in a thin collar, where the middle lines are those of the drawing. -/
theorem exists_drawnMap_places (hV : IsDrawnTangle B c c' T V)
    (hT : ∀ l, ∀ z ∈ T l, |z.2| ≤ 43 / 2) {F : PointFilling (B.recolour c')}
    {K : Set F.2.1.toBordismB.carrier}
    (hK : IsCollaredFraming (B.recolour c') F.2.1.toBordismB.outCollar F.2.2.1 K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (φ : ℝ → ℝ) (L K' : Set F.2.1.toBordismB.carrier)
      (hL : (B.recolour c).IsTangle F.2.1.toBordismB.outCollar L),
      Continuous φ ∧ StrictMonoOn φ (Icc (-24) 24) ∧ φ (-24) = 0 ∧ φ 24 < ε ∧
      drawnMap hp hA hV (rawMk p A F) = rawMk p A (⟨F.1, F.2.1, L, hL⟩ : PointFilling _) ∧
      IsCollaredFraming (B.recolour c) F.2.1.toBordismB.outCollar L K' ∧
      (∀ x ∉ F.2.1.toBordismB.outCollar '' {q | Manifold.halfLineCoord q.1 < φ 24},
        (x ∈ L ↔ x ∈ F.2.2.1) ∧ (x ∈ K' ↔ x ∈ K)) ∧
      ∀ q, Manifold.halfLineCoord q.1 ≤ φ 24 →
        (F.2.1.toBordismB.outCollar q ∈ L → q.2 ∈ intervalSet B) ∧
        (F.2.1.toBordismB.outCollar q ∈ K' ↔ ∃ l, ∃ z ∈ stripLines (c l) (c' l) (T l),
          φ z.2 = Manifold.halfLineCoord q.1 ∧ B.interval l ((z.1 - 3) / (3 / 2)) = q.2) := by
  obtain ⟨φ, j₁, j₂, K', hg, h1, h2, h3, h4, h5, h6, h7⟩ := hV.exists_isGluing hT hK hε
  exact ⟨φ, _, K', h5.isTangle, h1, h2, h3, h4,
    throughMap_rawMk hp hA _ _ (PointFilling.isGluing_extendedCylinder F.2.1 hg) rfl, h5, h6, h7⟩

/-! ### The maps of diagrams -/

variable {m n : ℕ}

/-- **Drawings in a window**: a matching has a drawing in every window over the interval which
contains its ends. -/
theorem exists_isDrawing_window (D : PlanarMatching m n) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 3 / 2)
    (hm : ∀ r, |strandPlace m r 0 - 3| < ρ) (hn : ∀ r, |strandPlace n r 0 - 3| < ρ) :
    ∃ T, IsDrawing D 0 T ∧ ∀ z ∈ T, |z.1 - 3| < ρ := by
  obtain ⟨γ, hγ⟩ := Canon.Skein.exists_isArcSystem (strandPlace_spec m).1 (strandPlace_spec n).1
    (lo := -2) (hi := 9) (by norm_num) hρ hm hn D
  have h : ∀ z ∈ ⋃ q, (fun t => γ q t) '' Icc (0 : ℝ) 1, |z.1 - 3| < ρ := fun z hz => by
    obtain ⟨q, t, -, rfl⟩ := mem_iUnion.1 hz
    exact hγ.abs_fst_lt q t
  exact ⟨_, ⟨hasWeb_arcs hγ (by norm_num) fun v =>
    abs_ne_of_mem_levels (by norm_num) (by norm_num), hγ.isPlanarTangle (by norm_num),
    fun z hz => (h z hz).trans_le hρ'⟩, h⟩

/-- A drawing with the lines to the edges is a tangle of the same matching. -/
theorem IsDrawing.isPlanarTangle_stripLines {D : PlanarMatching m n} {q : ℕ} {T : Set (ℝ × ℝ)}
    (h : IsDrawing D q T) :
    IsPlanarTangle (fun r => strandPlace m r 0) (fun r => strandPlace n r 0) (-24) 24
      (stripLines m n T) D q := by
  have h' := tangle_stack (by norm_num) (by norm_num) (strandPlace_spec n).1.injective
    (tangle_stack (by norm_num) (by norm_num) (strandPlace_spec m).1.injective
      (isPlanarTangle_strandLines m (lo := -24) (hi := -2) (by norm_num)) h.isPlanarTangle)
    (isPlanarTangle_strandLines n (lo := 9) (hi := 24) (by norm_num))
  rwa [matching_comp_id, matching_id_comp, loopCount_id_right, loopCount_id_left, zero_add,
    add_zero, add_zero, add_zero, union_comm (strandLines m _) T] at h'

variable {δ : ℂ} (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ0 : δ ≠ 0) (i : Fin B.count)
  (c : Fin B.count → ℕ)
include hδ hδ0

/-- **The map of a diagram** in the strip over the banded point `i` takes a 3-manifold with a tangle
whose bands run along the collar to the same 3-manifold with another such tangle.  It differs only
in a thin collar, where the middle lines are a planar tangle of the diagram over the interval `i`,
and straight over the others. -/
theorem exists_stripMap_places (D : PlanarMatching m n)
    {F : PointFilling (B.recolour (update c i m))} {K : Set F.2.1.toBordismB.carrier}
    (hK : IsCollaredFraming (B.recolour (update c i m)) F.2.1.toBordismB.outCollar F.2.2.1 K)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη' : η ≤ 1) (hm : ∀ r : Fin m, |cableStrand m r 0| < η)
    (hn : ∀ r : Fin n, |cableStrand n r 0| < η) :
    ∃ (d : ℝ) (Y : Set (ℝ × ℝ)) (L K' : Set F.2.1.toBordismB.carrier)
      (hL : (B.recolour (update c i n)).IsTangle F.2.1.toBordismB.outCollar L),
      0 < d ∧ d < ε ∧ (∀ z ∈ Y, |z.1| < η) ∧
      IsPlanarTangle (fun r => cableStrand n r 0) (fun r => cableStrand m r 0) 0 d Y D.reflect 0 ∧
      stripMap i c hp hA m n (diagram δ D) (rawMk p A F) =
        rawMk p A (⟨F.1, F.2.1, L, hL⟩ : PointFilling _) ∧
      IsCollaredFraming (B.recolour (update c i n)) F.2.1.toBordismB.outCollar L K' ∧
      (∀ x ∉ F.2.1.toBordismB.outCollar '' {q | Manifold.halfLineCoord q.1 < d},
        (x ∈ L ↔ x ∈ F.2.2.1) ∧ (x ∈ K' ↔ x ∈ K)) ∧
      ∀ q, Manifold.halfLineCoord q.1 ≤ d →
        (F.2.1.toBordismB.outCollar q ∈ L → q.2 ∈ intervalSet B) ∧
        (F.2.1.toBordismB.outCollar q ∈ K' ↔
          (∃ z ∈ Y, z.2 = Manifold.halfLineCoord q.1 ∧ B.interval i z.1 = q.2) ∨
            ∃ l ≠ i, ∃ r : Fin (c l), B.interval l (cableStrand (c l) r 0) = q.2) := by
  have hsp : ∀ {k : ℕ} (r : Fin k), |cableStrand k r 0| < η → |strandPlace k r 0 - 3| < 3 / 2 * η :=
    fun {k} r h => by
      rw [strandPlace, add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      linarith
  obtain ⟨T, hT, hTη⟩ := exists_isDrawing_window D.reflect (ρ := 3 / 2 * η) (by positivity)
    (by linarith) (fun r => hsp r (hn r)) fun r => hsp r (hm r)
  obtain ⟨V, hV⟩ := hT.exists_isDrawnTangle i c
  obtain ⟨φ, L, K', hL, hφ, hφm, hφ0, hφε, hF, hK', hoff, hin⟩ := exists_drawnMap_places hp hA hV
    (fun l z hz => abs_le.2 ⟨by linarith [(hT.level_mem i c l z hz).1], by
      linarith [(hT.level_mem i c l z hz).2]⟩) hK hε
  have he := drawnMap_eq i c hp hA hδ hδ0 hT hV
  rw [pow_zero, one_smul] at he
  have hd : 0 < φ 24 := hφ0 ▸ hφm ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  refine ⟨φ 24, (fun z : ℝ × ℝ => ((z.1 - 3) / (3 / 2), φ z.2)) '' stripLines n m T, L, K', hL, hd,
    hφε, ?_, ?_, by rw [← he, hF], hK', hoff, fun q hq => ⟨(hin q hq).1, (hin q hq).2.trans ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h : |z.1 - 3| < 3 / 2 * η := by
      rcases hz with (hz | ⟨-, r, hr⟩) | ⟨-, r, hr⟩
      exacts [hTη z hz, hr ▸ hsp r (hn r), hr ▸ hsp r (hm r)]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), div_lt_iff₀' (by norm_num)]
    exact h
  · have hlev : ∀ z ∈ stripLines n m T, z.2 ∈ Icc (-24 : ℝ) 24 := fun z hz =>
      tangle_level_mem hT.isPlanarTangle_stripLines hz
    refine tangle_imageOn hT.isPlanarTangle_stripLines (by fun_prop) (fun z hz w hw h => ?_)
      (Sum.rec (fun r => Prod.ext (strandPlace_arg n r 0) hφ0) fun r =>
        Prod.ext (strandPlace_arg m r 0) rfl)
      fun z hz => ⟨?_, Or.imp (fun h => ?_) fun h => hφm.injOn (hlev z hz) ⟨by norm_num, le_rfl⟩ h⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact Prod.ext (by linarith) (hφm.injOn (hlev z hz) (hlev w hw) h2)
    · exact ⟨hφ0 ▸ hφm.monotoneOn ⟨le_rfl, by norm_num⟩ (hlev z hz) (hlev z hz).1,
        hφm.monotoneOn (hlev z hz) ⟨by norm_num, le_rfl⟩ (hlev z hz).2⟩
    · exact hφm.injOn (hlev z hz) ⟨le_rfl, by norm_num⟩ (h.trans hφ0.symm)
  · constructor
    · rintro ⟨l, z, hz, h1, h2⟩
      rcases eq_or_ne l i with rfl | hl
      · simp only [stripDrawings, update_self] at hz
        exact Or.inl ⟨_, ⟨z, hz, rfl⟩, h1, h2⟩
      · simp only [stripDrawings, update_of_ne hl, stripLines_strandLines] at hz
        obtain ⟨-, r, hr⟩ := hz
        exact Or.inr ⟨l, hl, r, by rw [← h2, hr, strandPlace_arg]⟩
    · rintro (⟨_, ⟨z, hz, rfl⟩, h1, h2⟩ | ⟨l, hl, r, hr⟩)
      · refine ⟨i, z, ?_, h1, h2⟩
        simp only [stripDrawings, update_self]
        exact hz
      · obtain ⟨v, hv, h1⟩ := intermediate_value_Icc (by norm_num) hφ.continuousOn
          (show Manifold.halfLineCoord q.1 ∈ Icc (φ (-24)) (φ 24) from
            ⟨hφ0.symm ▸ Manifold.halfLineCoord_nonneg _, hq⟩)
        refine ⟨l, (strandPlace _ r 0, v), ?_, h1, by rw [strandPlace_arg, hr]⟩
        simp only [stripDrawings, update_of_ne hl, stripLines_strandLines]
        exact ⟨hv, r, rfl⟩

end FurtherTheorems.GraphLikeBasis
