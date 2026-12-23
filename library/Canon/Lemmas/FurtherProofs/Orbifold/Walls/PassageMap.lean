/-
The part between two walls as a bordism.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.EndsMap
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.TimeMap
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Times
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Passage

/-!
# The maps of passages

The part between walls has infinite ends.  If these are made finite again, then this is the part
which is cut out along the walls.  So the numbers of solutions on a passage are a map of homology of
the bordism between the two walls.

## Main results

* `FurtherProofs.Orbifold.IsPiece.exists_agreesAlong`: parts between walls.
* `FurtherProofs.Orbifold.WallPart.exists_isPart`: such a part as a bordism.
* `FurtherProofs.Orbifold.WallPart.exists_isIsomorphism`: uniqueness.
* `FurtherProofs.Orbifold.Passage.exists_isIsomorphism`: passages as bordisms.
* `FurtherProofs.Orbifold.Passage.isMap_number`: the numbers of solutions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Function TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace Bordism

/-- The place in a neck, when its infinite end becomes finite again. -/
private theorem exists_place {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ (∀ t ≤ 1 / 2, g t = t - (r + 3)) ∧
      (∀ t ≥ δ + 1, g t = -(δ * (1 + t)⁻¹)) ∧ ∀ t, g t < 0 := by
  obtain ⟨θ, hθ, hθ', h1, h2⟩ := exists_time_gt zero_lt_one 0
  replace h2 (t : ℝ) : 0 < 1 + θ t := by linarith [h2 t]
  have h3 (t : ℝ) :
      HasDerivAt (fun t => -(δ * (1 + θ t)⁻¹)) (δ * (deriv θ t / (1 + θ t) ^ 2)) t := by
    have h4 := (((((hθ.differentiable (by simp)) t).hasDerivAt.const_add 1).inv
      (h2 t).ne').const_mul δ).neg
    rwa [neg_div, mul_neg, neg_neg] at h4
  have h4 (t : ℝ) : 0 < δ * (deriv θ t / (1 + θ t) ^ 2) :=
    mul_pos hδ (div_pos (hθ' t) (pow_pos (h2 t) 2))
  have h5 {t : ℝ} (ht : δ + 1 ≤ t) : -(δ * (1 + θ t)⁻¹) = -(δ * (1 + t)⁻¹) := by
    rw [h1 t (by linarith), add_zero]
  have h7 : δ * (1 + (δ + 1))⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by linarith)]
    linarith
  obtain ⟨g, hg, hg', h6, h8⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (f := fun t => t - (r + 3)) (g := fun t => -(δ * (1 + θ t)⁻¹)) (by fun_prop)
    (contDiff_const.mul ((contDiff_const.add hθ).inv fun t => (h2 t).ne')).neg (fun t => by
      rw [deriv_sub_const, deriv_id'']
      exact one_pos) (fun t => (h3 t).deriv ▸ h4 t) (show (1 / 2 : ℝ) < δ + 1 by linarith) (by
      rw [h5 le_rfl]
      linarith)
  have h9 {t : ℝ} (ht : δ + 1 ≤ t) : g t < 0 := by
    rw [h8 t ht]
    exact neg_lt_zero.2 (mul_pos hδ (inv_pos.2 (h2 t)))
  exact ⟨g, hg, hg', h6, fun t ht => (h8 t ht).trans (h5 ht), fun t =>
    (le_total (δ + 1) t).elim h9 fun ht =>
      ((strictMono_of_deriv_pos hg').monotone ht).trans_lt (h9 le_rfl)⟩

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {r : ℝ}

/-- A bundle with a stretched metric agrees with the given one. -/
private theorem agreesAlong_stretch (F : QuaternionBundle T) (G : T.Stretch) :
    (F.stretch G).AgreesAlong F.toMetricBundle (.refl M) where
  isPositive x _ := ⟨_, isLift_refl x, contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn,
    fun y _ => ⟨G.toFun (proj y), G.det_pos _, fun i => by
      show mfderiv I I id y ((T.stretch G).cover.frame i y) = _
      rw [mfderiv_id]
      rfl⟩⟩
  isCovered x _ := ⟨_, fun _ => .refl ℝ ℍ[ℝ], isLift_refl x,
    fun _ _ _ _ hk hl => F.cover.contMDiffAt_change hk hl, fun _ _ => rfl⟩

variable {w : ∀ k, Wall F (N k) r} {O : Opens M} {T₁ : MetricFrame I O 4} {F₁ : QuaternionBundle T₁}
  {W : F₁.Ends N ε}

/-- **The part between walls** may be cut along them. -/
theorem IsPiece.exists_agreesAlong [Nonempty O] (h : IsPiece w W) (hr : 0 ≤ r) {δ : κ → ℝ}
    (hδ : ∀ k, 0 < δ k) :
    ∃ j : OpenPartialHomeomorph O M, j.source = univ ∧
      j.target = {x | ∀ k, ε k * (w k).place x < 0} ∧ F₁.AgreesAlong F.toMetricBundle j ∧
        ∀ k, ∀ t ≥ δ k + 1, ∀ y, j ((W.endAt k).map (ε k * t, y)) =
          (w k).map (ε k * -(δ k * (1 + t)⁻¹), y) := by
  classical
  choose g hg hg' h1 h2 h3 using fun k => exists_place hr (hδ k)
  have hm (k : κ) : StrictMono (g k) := strictMono_of_deriv_pos (hg' k)
  have hεε (k : κ) (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have hg0 {k : κ} {t : ℝ} (ht : 0 < t) : -(r + 3) < g k t := by
    have h4 := hm k ht
    rwa [h1 k 0 (by norm_num), zero_sub] at h4
  have hgs (k : κ) {s : ℝ} (hs : -(r + 3) < s) (hs' : s < 0) : ∃ t, 0 < t ∧ g k t = s := by
    obtain ⟨t, ht⟩ : s ∈ range (g k) := by
      refine mem_range_of_exists_le_of_exists_ge (hg k).continuous
        ⟨0, by rw [h1 k 0 (by norm_num), zero_sub]; exact hs.le⟩ ⟨max (δ k + 1) (δ k / -s), ?_⟩
      have h4 : 0 < max (δ k + 1) (δ k / -s) := lt_max_of_lt_left (by linarith [hδ k])
      have h5 := (div_le_iff₀ (neg_pos.2 hs')).1 (le_max_right (δ k + 1) (δ k / -s))
      rw [h2 k _ (le_max_left _ _), le_neg, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      linarith
    refine ⟨t, not_le.1 fun h4 => ?_, ht⟩
    rw [h1 k t (by linarith)] at ht
    linarith
  have hwS (k : κ) {s : ℝ} (hs : -(r + 3) < s) (hs' : s < 0) (y : (N k).Slice) :
      (ε k * s, y) ∈ (w k).map.source := by
    rw [(w k).source_eq]
    refine ⟨?_, mem_univ _⟩
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h6 | h6 <;> rw [h6] <;> constructor <;>
      linarith
  have hwp (k : κ) {s : ℝ} (hs : -(r + 3) < s) (hs' : s < 0) (y : (N k).Slice) :
      ε k * (w k).place ((w k).map (ε k * s, y)) = s := by
    rw [(w k).place_map (hwS k hs hs' y), hεε]
  have hms (k : κ) (t : ℝ) (y : (N k).Slice) : (ε k * t, y) ∈ (W.endAt k).map.source ↔ 0 < t := by
    rw [(W.endAt k).mem_source_map, hεε]
  -- each point lies in one end at most
  have huniq {k l : κ} {x : M} (hk : x ∈ (w k).core) (hl : -(r + 3) < ε l * (w l).place x) :
      k = l := by
    by_contra hkl
    linarith [h.place_le hkl hk]
  -- the map
  let f (x : O) : M := if hx : ∃ k, x ∈ (W.endAt k).map.target then
    (w hx.choose).map (ε hx.choose * g hx.choose (ε hx.choose *
      ((W.endAt hx.choose).map.symm x).1), ((W.endAt hx.choose).map.symm x).2) else x
  have hf (k : κ) {t : ℝ} (ht : 0 < t) (y : (N k).Slice) :
      f ((W.endAt k).map (ε k * t, y)) = (w k).map (ε k * g k t, y) := by
    have h4 := (W.endAt k).map.map_source ((hms k t y).2 ht)
    have h5 : ∃ k', (W.endAt k).map (ε k * t, y) ∈ (W.endAt k').map.target := ⟨k, h4⟩
    have h6 : h5.choose = k :=
      (huniq (h.mem_core k hr h4) ((h.mem_target_iff _ hr).1 h5.choose_spec)).symm
    have h7 (l : κ) (hl : l = k) : (w l).map (ε l * g l (ε l *
        ((W.endAt l).map.symm ((W.endAt k).map (ε k * t, y))).1),
          ((W.endAt l).map.symm ((W.endAt k).map (ε k * t, y))).2) =
            (w k).map (ε k * g k t, y) := by
      subst hl
      rw [(W.endAt l).map.left_inv ((hms l t y).2 ht), hεε]
    exact (dif_pos h5).trans (h7 _ h6)
  have hf' {x : O} (hx : ∀ k, ε k * (w k).place x < -(r + 3) + 1 / 2) : f x = x := by
    by_cases h4 : ∃ k, x ∈ (W.endAt k).map.target
    · obtain ⟨k, hk⟩ := h4
      obtain ⟨t, ht, y, rfl⟩ := h.exists_map_eq k hr ((h.mem_target_iff k hr).1 hk)
      have h5 := hx k
      rw [h.place_map k hr ht] at h5
      have h6 : t ≤ 1 / 2 := by
        by_contra! h6
        have h7 := strictMonoOn_endPlace hr (show (-1 : ℝ) < 1 / 2 by norm_num)
          (show -1 < t by linarith) h6
        rw [endPlace_of_le hr (by linarith)] at h7
        linarith
      rw [hf k ht, h.coe_map_sign_mul k ht, h1 k t h6, endPlace_of_le hr (by linarith)]
    · exact dif_neg h4
  -- near each point
  have hfA (x : O) : F₁.toMetricBundle.AgreesAt F.toMetricBundle f x := by
    by_cases hx : ∃ k, -(r + 3) < ε k * (w k).place x
    · obtain ⟨k, hk⟩ := hx
      obtain ⟨t, ht, y, rfl⟩ := h.exists_map_eq k hr hk
      have hu : ContDiff ℝ ∞ fun t => ε k * g k (ε k * t) :=
        contDiff_const.mul ((hg k).comp (contDiff_const.mul contDiff_id))
      obtain ⟨j, hj, hjv, hjA⟩ := (N k).bundle.toMetricBundle.exists_agreesAlong_time
        (u := fun p => ε k * g k (ε k * p.1)) (hu.contMDiff.comp contMDiff_fst) fun p => by
          rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, hεε]
          exact hg' k _
      have h4 : (N k).bundle.cylinder.AgreesAlong F₁.toMetricBundle (W.endAt k).map :=
        ⟨(W.endAt k).isIdentification.toIsIdentification.isPositive,
          (W.endAt k).isIdentification.isCovered⟩
      have h5 : (N k).bundle.cylinder.AgreesAlong (F.stretch (w k).metric).toMetricBundle
          (w k).map :=
        ⟨(w k).isIdentification.toIsIdentification.isPositive, (w k).isIdentification.isCovered⟩
      refine .of_comp_eq (h4.agreesAt ((hms k t y).2 ht)) (b := fun p => (w k).map (j p))
        ((hjA.trans (h5.trans (agreesAlong_stretch F (w k).metric))).agreesAt ?_) ?_
      · refine ⟨hj.ge trivial, ?_, mem_univ _⟩
        show j _ ∈ (w k).map.source
        rw [hjv, hεε]
        exact hwS k (hg0 ht) (h3 k t) y
      · filter_upwards [(W.endAt k).map.open_source.mem_nhds ((hms k t y).2 ht)] with p hp
        rw [hjv, ← hf k ((hms k _ p.2).1 (by rwa [hεε])), hεε]
    · push Not at hx
      obtain ⟨G, j, -, -, hjs, hj, hjI⟩ := h.exists_isIdentification
      have h4 : F₁.AgreesAlong (F.stretch G).toMetricBundle j :=
        ⟨hjI.toIsIdentification.isPositive, hjI.isCovered⟩
      have h5 : x ∈ j.source := hjs.ge fun k => (hx k).trans_lt (by linarith)
      refine ((h4.trans (agreesAlong_stretch F G)).agreesAt ⟨h5, mem_univ _⟩).congr ?_
      have h6 : ∀ᶠ z : O in 𝓝 x, ∀ k, ε k * (w k).place z < -(r + 3) + 1 / 2 :=
        eventually_all.2 fun k => (continuous_const.mul ((w k).continuous_place.comp
          continuous_subtype_val)).continuousAt.eventually_lt continuousAt_const
            ((hx k).trans_lt (by linarith))
      filter_upwards [h6, j.open_source.mem_nhds h5] with z hz hz'
      exact (hf' hz).trans (hj z hz').symm
  -- the places of the values
  have hout {x : O} (hx : ∀ k, ε k * (w k).place x ≤ -(r + 3)) : f x = x :=
    hf' fun k => (hx k).trans_lt (by linarith)
  have hplace {k : κ} {x : O} : -(r + 3) < ε k * (w k).place (f x) ↔
      -(r + 3) < ε k * (w k).place x := by
    by_cases h4 : ∃ l, -(r + 3) < ε l * (w l).place x
    · obtain ⟨l, hl⟩ := h4
      obtain ⟨t, ht, y, rfl⟩ := h.exists_map_eq l hr hl
      have h5 := (w l).target_subset ((w l).map.map_source (hwS l (hg0 ht) (h3 l t) y))
      have h6 := hwp l (hg0 ht) (h3 l t) y
      rw [← hf l ht y] at h5 h6
      refine ⟨fun h7 => huniq h5 h7 ▸ hl, fun h7 => ?_⟩
      obtain rfl := huniq (h.mem_core l hr ((h.mem_target_iff l hr).2 hl)) h7
      exact h6 ▸ hg0 ht
    · push Not at h4
      rw [hout h4]
  have hinj : Injective f := fun x x' hxx => by
    by_cases h4 : ∃ k, -(r + 3) < ε k * (w k).place x
    · obtain ⟨k, hk⟩ := h4
      have hk' := hplace.1 (hxx ▸ hplace.2 hk)
      obtain ⟨t, ht, y, rfl⟩ := h.exists_map_eq k hr hk
      obtain ⟨t', ht', y', rfl⟩ := h.exists_map_eq k hr hk'
      rw [hf k ht, hf k ht'] at hxx
      have h5 := (w k).map.injOn (hwS k (hg0 ht) (h3 k t) y) (hwS k (hg0 ht') (h3 k t') y') hxx
      rw [Prod.mk.injEq] at h5
      have h6 := congrArg (ε k * ·) h5.1
      simp only [hεε] at h6
      rw [(hm k).injective h6, h5.2]
    · push Not at h4
      exact Subtype.ext ((hout h4).symm.trans (hxx.trans (hout fun k =>
        not_lt.1 fun h5 => (h4 k).not_gt (hplace.1 (hxx ▸ hplace.2 h5)))))
  have hrange : range f = {x | ∀ k, ε k * (w k).place x < 0} := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨x, rfl⟩ k
      by_cases h4 : -(r + 3) < ε k * (w k).place x
      · obtain ⟨t, ht, y, rfl⟩ := h.exists_map_eq k hr h4
        rw [hf k ht, hwp k (hg0 ht) (h3 k t)]
        exact h3 k t
      · exact (not_lt.1 (hplace.not.2 h4)).trans_lt (by linarith)
    · have h4 : x ∈ O := h.mem_iff.2 fun k => (hx k).trans (by linarith)
      by_cases h5 : ∃ k, -(r + 3) < ε k * (w k).place x
      · obtain ⟨k, hk⟩ := h5
        obtain ⟨t, ht, h6⟩ := hgs k hk (hx k)
        obtain ⟨t', ht', y, h7⟩ := h.exists_map_eq k hr (x := ⟨x, h4⟩) hk
        have h8 := h.place_map k hr ht' y
        rw [h7] at h8
        refine ⟨_, (hf k ht y).trans ?_⟩
        rw [h6, h8, ← h.coe_map_sign_mul k ht', h7]
      · push Not at h5
        exact ⟨⟨x, h4⟩, hout h5⟩
  obtain ⟨j, hj, hjf, hjA⟩ := MetricBundle.exists_agreesAlong_of_agreesAt isOpen_univ hinj.injOn
    fun x _ => hfA x
  refine ⟨j, hj, ?_, hjA, fun k t ht y => ?_⟩
  · rw [← j.image_source_eq_target, hj, image_univ, ← hrange]
    exact congrArg range (funext hjf)
  · rw [hjf, hf k (by linarith [hδ k]), h2 k t ht]

end

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ}

section

variable {ι κ : Type} [Finite ι] [Finite κ] [Nonempty (ι ⊕ κ)] {N : ι → FloerSlice}
  {N' : κ → FloerSlice} {w : ∀ k, Wall F (slice N N' k) r}

/-- **The part between walls** is the bordism of a part of the four-orbifold.  Its ends are halves
of the walls from some time on. -/
theorem WallPart.exists_isPart (X : WallPart w (endSign ι κ)) (hr : 0 ≤ r)
    (hM : HasIndexStep (SliceType.indexStep FloerSlice) (𝓘(ℝ, ℝ).prod (𝓡 3)) X.part) {δ : ι → ℝ}
    {δ' : κ → ℝ} (hδ : ∀ i, 0 < δ i) (hδ' : ∀ k, 0 < δ' k) :
    ∃ (e : ∀ i, ℝ × (N i).Space → M) (e' : ∀ k, ℝ × (N' k).Space → M) (a : _),
      (X.ends.toBordism hM X.exists_time_pos).IsPart F {x | ∀ k, endSign ι κ k * (w k).place x < 0}
        e e' (fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ _ => .refl ℝ ℍ[ℝ]) a (fun _ => .refl ℝ ℍ[ℝ]) ∧
      (∀ i p, p.1 ≤ -(δ i + 1) → e i p = (w (.inl i)).map (δ i * (1 - p.1)⁻¹, p.2)) ∧
      ∀ k p, δ' k + 1 ≤ p.1 → e' k p = (w (.inr k)).map (-(δ' k * (1 + p.1)⁻¹), p.2) := by
  have : Nonempty X.part := by
    obtain ⟨i | k⟩ := ‹Nonempty (ι ⊕ κ)›
    exacts [⟨(X.ends.endAt (.inl i)).map (0, Classical.arbitrary (N i).Space)⟩,
      ⟨(X.ends.endAt (.inr k)).map (0, Classical.arbitrary (N' k).Space)⟩]
  obtain ⟨j, hj, hjt, hjA, hjv⟩ := X.isPiece.exists_agreesAlong hr (δ := Sum.elim δ δ')
    (Sum.rec hδ hδ')
  have h := (isEmbedded_refl (X.ends.toBordism hM X.exists_time_pos)).isPart_refl.trans
    hjA.isPositive (fun _ _ _ => rfl) hjA.isCovered hj.ge
  refine ⟨_, _, _, { h with target_eq := h.target_eq.trans ((congrArg (j '' ·) hj.symm).trans
    (j.image_source_eq_target.trans hjt)) }, fun i p hp => ?_, fun k p hp => ?_⟩
  · have h1 := hjv (.inl i) (-p.1) (by simp only [Sum.elim_inl]; linarith) p.2
    simp only [endSign, Sum.elim_inl, neg_mul_neg, one_mul, ← sub_eq_add_neg] at h1
    exact h1
  · have h1 := hjv (.inr k) p.1 hp p.2
    simp only [endSign, Sum.elim_inr, one_mul] at h1
    exact h1

/-- **The part between walls** is the part which is cut out along them, up to an isomorphism. -/
theorem WallPart.exists_isIsomorphism (X : WallPart w (endSign ι κ)) (hr : 0 ≤ r)
    (hM : HasIndexStep (SliceType.indexStep FloerSlice) (𝓘(ℝ, ℝ).prod (𝓡 3)) X.part)
    {δ : ι → ℝ} {δ' : κ → ℝ} (hδ : ∀ i, 0 < δ i) (hδ' : ∀ k, 0 < δ' k) {B : Bordism N N'} {a R}
    (hB : B.IsPart F {x | ∀ k, endSign ι κ k * (w k).place x < 0}
      (fun i q => (w (.inl i)).map (δ i * (1 - q.1)⁻¹, q.2))
      (fun k q => (w (.inr k)).map (-(δ' k * (1 + q.1)⁻¹), q.2)) (fun _ _ => .refl ℝ ℍ[ℝ])
      (fun _ _ => .refl ℝ ℍ[ℝ]) a R) :
    ∃ i V, (X.ends.toBordism hM X.exists_time_pos).IsIsomorphism B i V := by
  obtain ⟨f, f', b, h, hf, hf'⟩ := X.exists_isPart hr hM hδ hδ'
  obtain ⟨s, hs⟩ := (finite_range (Sum.elim δ δ')).bddAbove
  have h0 := abs_nonneg s
  have h1 (i : ι) : δ i ≤ |s| := (hs ⟨.inl i, rfl⟩).trans (le_abs_self s)
  have h2 (k : κ) : δ' k ≤ |s| := (hs ⟨.inr k, rfl⟩).trans (le_abs_self s)
  exact ⟨_, h.isIsomorphism_of_eqOn hB (r := |s| + 1) (by linarith)
    (fun i p (hp : p.1 < -(|s| + 1)) => hf i p (by linarith [h1 i]))
    (fun k p (hp : |s| + 1 < p.1) => hf' k p (by linarith [h2 k])) (fun _ _ _ _ => rfl)
    fun _ _ _ _ => rfl⟩

end

variable {N N' : FloerSlice} {w : Wall F N.datum r} {w' : Wall F N'.datum r}

/-- **The passage between two walls** is the part which is cut out along them, up to an
isomorphism. -/
theorem Passage.exists_isIsomorphism (p : Passage w w') (hr : 0 ≤ r)
    (hM : HasIndexStep (SliceType.indexStep FloerSlice) (𝓘(ℝ, ℝ).prod (𝓡 3)) p.part)
    {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') {B : Bordism (fun _ : Unit => N) fun _ : Unit => N'}
    {a R} (hB : B.IsPart F {x | 0 < w.place x ∧ w'.place x < 0}
      (fun _ q => w.map (δ * (1 - q.1)⁻¹, q.2)) (fun _ q => w'.map (-(δ' * (1 + q.1)⁻¹), q.2))
      (fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ _ => .refl ℝ ℍ[ℝ]) a R) :
    ∃ i V, (p.ends.toBordism hM p.exists_time_pos).IsIsomorphism B i V := by
  refine p.toWallPart.exists_isIsomorphism hr hM (fun _ => hδ) (fun _ => hδ')
    { hB with target_eq := hB.target_eq.trans ?_ }
  ext x
  refine (Sum.forall.trans (and_congr ?_ ?_)).symm
  · show (∀ _ : Unit, -1 * w.place x < 0) ↔ 0 < w.place x
    simp
  · show (∀ _ : Unit, 1 * w'.place x < 0) ↔ w'.place x < 0
    simp

/-- **The numbers of solutions on a passage** induce the map of the part between the walls. -/
theorem Passage.isMap_number (p : Passage w w') (hr : 0 ≤ r)
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') {B : Bordism (fun _ : Unit => N) fun _ : Unit => N'}
    {a R} (hB : B.IsPart F {x | 0 < w.place x ∧ w'.place x < 0}
      (fun _ q => w.map (δ * (1 - q.1)⁻¹, q.2)) (fun _ q => w'.map (-(δ' * (1 + q.1)⁻¹), q.2))
      (fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ _ => .refl ℝ ℍ[ℝ]) a R)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [Subsingleton Λ]
    {P : Family p.bundle Λ} {c : ℝ} (hP : p.IsComplete P c) :
    B.IsMap (FloerSlice.homologyMap (p.number hP)) := by
  have hM' : HasIndexStep (SliceType.indexStep FloerSlice) (𝓘(ℝ, ℝ).prod (𝓡 3)) p.part :=
    hM.hasIndexStep.openPart p.part
  obtain ⟨i, V, h⟩ := p.exists_isIsomorphism hr hM' hδ hδ' hB
  refine h.isMap_iff.1 (p.signs.isMap_number hM' p.exists_time_pos (R := 1) hP.isIn.toIsOver
    (fun l => QuaternionBundle.Ends.layeredData_subset one_pos
      (fun U hU => p.exists_time_pos U (isClopenOnStrata hU)) (hP.isIn.mem l).1)
    fun x z hz L hL hF hd => hP.isComplete.isRegularTo x z hz L hL hF (hd.trans zero_le_one))

end FurtherProofs.Orbifold
