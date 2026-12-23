/-
The cylinder of a wall inside of a part between walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Carried
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.SliceGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ClockCube
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CubeTerms

/-!
# Slices near a wall

The cylinder of a wall is identified with its neighbourhood in a part between walls, for the metric
of the wall.  So the slices of connections on the part are connections.

## Main results

* `FurtherProofs.Orbifold.WallPart.exists_isIdentification`: **the cylinder of a wall** in a part.
* `FurtherProofs.Orbifold.Passage.isConnection_wallSlice`: **slices of connections**.
-/

open scoped Quaternion
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ}

section Part

variable {κ : Type} {N : κ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r} {ε : κ → ℝ}
  {K : SliceDatum (𝓡 3)} {k : Wall F K r}

/-- **The metric of a wall** inside of a part. -/
theorem WallPart.exists_stretch (X : WallPart w ε)
    (hp : ∀ i, ∀ x ∈ k.core, ε i * (w i).place x < r + 1) :
    ∃ G : X.frame.Stretch, ∀ x : X.part, G.toFun x = k.metric.toFun x := by
  obtain ⟨G₁, i, -, -, h3, h4, h5⟩ := X.isPiece.exists_isIdentification
  have h6 {x : X.part} (hx : (x : M) ∈ k.core) : x ∈ i.source := h3.superset fun l => hp l x hx
  have h8 {y : M} (hy : y ∈ i.target) : (i.symm y : M) = y :=
    (h4 _ (i.map_target hy)).symm.trans (i.right_inv hy)
  obtain ⟨G, hG, hG'⟩ := h5.toIsIdentification.symm.exists_stretch
    ⟨k.metric.toFun, k.metric.det_pos, k.metric.contMDiffOn⟩ (C := {x : X.part | (x : M) ∈ k.core})
    (k.isCompact_core.isClosed.preimage continuous_subtype_val) (fun x hx => h6 hx)
    fun y hy hy' => k.metric_eq_one fun hw =>
      hy' (show (i.symm y : M) ∈ k.core from (h8 hy).symm ▸ hw)
  refine ⟨G, fun x => ?_⟩
  by_cases hx : (x : M) ∈ k.core
  · have h7 := hG _ (i.map_source (h6 hx))
    rw [i.left_inv (h6 hx), h4 _ (h6 hx)] at h7
    exact h7
  · rw [hG' x hx, k.metric_eq_one hx]

omit [T2Space M] in
/-- **The cylinder of a wall** is identified with its neighbourhood in a part. -/
theorem WallPart.exists_isIdentification (X : WallPart w ε) {G : X.frame.Stretch}
    (hG : ∀ x : X.part, (x : M) ∈ k.core → (∀ i, (x : M) ∉ (w i).core) ∧
      G.toFun x = k.metric.toFun x ∨ ∃ i, (x : M) ∈ (w i).core ∧
        (w i).metric.toFun x = k.metric.toFun x ∧ G.toFun x = 1) :
    ∃ j : OpenPartialHomeomorph (ℝ × K.Slice) X.part,
      K.bundle.cylinder.toMetricBundle.IsIdentification (X.bundle.stretch G).toMetricBundle j ∧
        j.source = {z ∈ k.map.source | ∀ i, ε i * (w i).place (k.map z) < r + 1} ∧
          ∀ z ∈ j.source, (j z : M) = k.map z := by
  obtain ⟨G₁, i, h1, h2, h3, h4, h5⟩ := X.isPiece.exists_isIdentification
  have h6 : (F.stretch k.metric).toMetricBundle.IsIdentification
      ((F.stretch G₁).stretch (G₁.relative k.metric)).toMetricBundle (.refl M) :=
    (F.toMetricBundle.isIdentification_relative G₁ k.metric).symm
  have h7 {y : M} (hy : y ∈ i.target) : (i.symm y : M) = y :=
    (h4 _ (i.map_target hy)).symm.trans (i.right_inv hy)
  have h8 : ((F.stretch G₁).stretch (G₁.relative k.metric)).toMetricBundle.IsIdentification
      (X.bundle.stretch G).toMetricBundle (i.symm.restrOpen _ k.map.open_target) :=
    (h5.symm.restrOpen k.map.open_target).stretch fun y hy => by
      have h9 : y ∈ k.map.target := hy.2
      show _ = k.metric.toFun y * (G₁.toFun y)⁻¹
      have h10 := h7 hy.1
      rcases hG (i.symm y) (h10.symm ▸ k.target_subset h9) with ⟨h11, h12⟩ | ⟨l, h11, h12, h13⟩
      · rw [h2 y fun l => h10 ▸ h11 l, inv_one, mul_one]
        exact h12.trans (congrArg _ h10)
      · rw [h10] at h11 h12
        rw [h1 l y h11, h12, Matrix.mul_nonsing_inv _ (k.metric.det_pos y).ne'.isUnit]
        exact h13
  refine ⟨_, k.isIdentification.trans (h6.trans h8), ?_, fun z hz => ?_⟩
  · ext z
    refine ⟨fun ⟨hz, _, hz', _⟩ => ⟨hz, fun l => ?_⟩, fun ⟨hz, hz'⟩ => ⟨hz, mem_univ _, ?_, ?_⟩⟩
    · have h9 := h3.subset (i.map_target hz') l
      exact (congrArg (fun y => ε l * (w l).place y) (h7 hz')).symm.trans_lt h9
    · have h9 : k.map z ∈ X.part := X.isPiece.mem_iff.2 fun l => (hz' l).trans (by linarith)
      have h10 : (⟨_, h9⟩ : X.part) ∈ i.source := h3.superset hz'
      have h11 := i.map_source h10
      rw [h4 _ h10] at h11
      exact h11
    · exact k.map.map_source hz
  · exact h7 hz.2.2.1

omit [T2Space M] in
/-- Slices of a connection on an end. -/
theorem WallPart.isConnection_of_eq (X : WallPart w ε) (hr : 0 < r) {A : X.part → FormSpace}
    (hA : X.bundle.IsConnection A) (i : κ) {a : ℝ} (ha : -(r + 3) < ε i * a) (ha' : ε i * a < r + 3)
    {f : (N i).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hf : ∀ y (h : (w i).map (a, y) ∈ X.part), f y = WithLp.toLp 2 fun l => A ⟨_, h⟩ l.succ) :
    (N i).bundle.IsConnection f := by
  obtain ⟨c, hc, h1⟩ := exists_endPlace_eq hr.le ha ha'
  have hε (b : ℝ) : ε i * (ε i * b) = b := by rw [← mul_assoc, X.ends.sign_mul_self, one_mul]
  have h2 (y) : ((X.ends.endAt i).map (ε i * c, y) : M) = (w i).map (a, y) := by
    rw [X.isPiece.coe_map_sign_mul i hc, h1, hε]
  refine (congrArg (N i).bundle.IsConnection (funext fun y => ?_)).mpr
    ((X.ends.toEnd i).isConnection_slice hA (t := ε i * c) ((hε c).symm ▸ hc))
  refine (hf y (h2 y ▸ Subtype.coe_prop _)).trans (PiLp.ext fun l => ?_)
  exact congrArg (fun x => A x l.succ) (Subtype.ext (h2 y).symm)

end Part

variable {n m : ℕ} {S : (Fin n → Fin (m + 2)) → FloerSlice} {B : Set (Fin n → Fin (m + 2))}
  {K : ∀ v : B, Wall F (S v).datum r} {v u s : B} {t : M → ℝ} {g : ℝ × ℝ → ℝ}
  {q : (Fin n → Fin (m + 2)) → M → ℝ}

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- A link before another one. -/
theorem IsClockCube.le_place (h : IsClockCube t g q K) (hs : s < v) {x : M} (hx : x ∈ (K s).core) :
    r + 4 ≤ (K v).place x := by
  simpa using (h.areApart hs).le_place_of_mem_core hx

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- A link after another one. -/
theorem IsClockCube.place_le (h : IsClockCube t g q K) (hs : u < s) {x : M} (hx : x ∈ (K s).core) :
    (K u).place x ≤ -(r + 4) := by
  simpa using (h.areApart hs).place_le_of_mem_core hx

namespace Passage

/-- **The part between two links** near the links in between. -/
theorem map_mem_part_iff (h : IsClockCube t g q K) (hr : 0 < r) (hu : u ≤ s) (hv : s ≤ v)
    (p : Passage (K v) (K u)) {a : ℝ} (ha : |a| < r + 4) {y} : (K s).map (a, y) ∈ p.part ↔
      (s = v → -(r + 3) < a) ∧ (s = u → a < r + 3) := by
  have h1 : (a, y) ∈ (K s).map.source := (K s).source_eq.superset ⟨abs_lt.1 ha, mem_univ _⟩
  have h2 := (K s).target_subset ((K s).map.map_source h1)
  have h3 := (K s).place_map h1
  rw [p.isPiece.mem_iff, Sum.forall]
  refine and_congr ⟨fun h5 h6 => ?_, fun h5 _ => ?_⟩ ⟨fun h5 h6 => ?_, fun h5 _ => ?_⟩
  · subst h6
    have h7 : -1 * (K s).place ((K s).map (a, y)) < r + 3 := h5 ()
    rw [h3] at h7
    linarith
  · show -1 * (K v).place _ < r + 3
    rcases hv.eq_or_lt with rfl | hv
    · linarith [h5 rfl]
    · linarith [h.le_place hv h2]
  · subst h6
    have h7 : 1 * (K s).place ((K s).map (a, y)) < r + 3 := h5 ()
    rwa [h3, one_mul] at h7
  · show 1 * (K u).place _ < r + 3
    rcases hu.eq_or_lt with rfl | hu
    · linarith [h5 rfl]
    · linarith [h.place_le hu h2]

variable (h : IsClockCube t g q K) (hr : 0 < r) (hu : u ≤ s) (hv : s ≤ v)
  (p : Passage (K v) (K u))
include h hr hu hv

open Classical in
/-- **The cylinder of a link** is identified with a part of the orbifold between two links. -/
theorem exists_isIdentification :
    ∃ (G : p.frame.Stretch) (j : OpenPartialHomeomorph (ℝ × (S s).Space) p.part),
      (S s).datum.bundle.cylinder.toMetricBundle.IsIdentification
        (p.bundle.stretch G).toMetricBundle j ∧
        j.source = {z | |z.1| < r + 4 ∧ (s = v → -(r + 1) < z.1) ∧ (s = u → z.1 < r + 1)} ∧
          (∀ z ∈ j.source, (j z : M) = (K s).map z) ∧
            ∀ x : p.part, G.toFun x = if s = v ∨ s = u then 1 else (K s).metric.toFun x := by
  obtain ⟨G, hG⟩ : ∃ G : p.frame.Stretch, ∀ x : p.part,
      G.toFun x = if s = v ∨ s = u then 1 else (K s).metric.toFun x := by
    by_cases hs : s = v ∨ s = u
    · exact ⟨1, fun x => (if_pos hs).symm⟩
    push Not at hs
    have hsv := hv.lt_of_ne hs.1
    have hsu := hu.lt_of_ne' hs.2
    obtain ⟨G, hG⟩ := p.exists_stretch (k := K s) <| by
      rintro (_ | _) x hx
      · show -1 * (K v).place x < _
        linarith [h.le_place hsv hx]
      · show 1 * (K u).place x < _
        linarith [h.place_le hsu hx]
    exact ⟨G, fun x => (hG x).trans (if_neg (by simp [hs])).symm⟩
  obtain ⟨j, hj, hjs, hj'⟩ := p.toWallPart.exists_isIdentification (k := K s) (G := G) <| by
    intro x hx
    by_cases hs : s = v ∨ s = u
    · refine .inr ?_
      rcases hs with rfl | rfl
      · exact ⟨.inl (), hx, rfl, (hG x).trans (if_pos (.inl rfl))⟩
      · exact ⟨.inr (), hx, rfl, (hG x).trans (if_pos (.inr rfl))⟩
    · push Not at hs
      refine .inl ⟨Sum.rec (fun _ h' => ?_) fun _ h' => ?_, (hG x).trans (if_neg (by simp [hs]))⟩
      · exact disjoint_left.1 (h.areApart (hv.lt_of_ne hs.1)).disjoint_core h' hx
      · exact disjoint_left.1 (h.areApart (hu.lt_of_ne' hs.2)).disjoint_core hx h'
  refine ⟨G, j, hj, hjs.trans ?_, hj', hG⟩
  ext z
  refine ⟨fun ⟨hz, hz'⟩ => ?_, fun ⟨hz, hz'⟩ => ⟨?_, ?_⟩⟩
  · have h1 := (K s).place_map hz
    refine ⟨abs_lt.2 ((K s).source_eq.subset hz).1, ?_, ?_⟩
    · rintro rfl
      have h2 : -1 * (K s).place ((K s).map z) < r + 1 := hz' (.inl ())
      linarith
    · rintro rfl
      have h2 : 1 * (K s).place ((K s).map z) < r + 1 := hz' (.inr ())
      linarith
  · exact (K s).source_eq.superset ⟨abs_lt.1 hz, mem_univ _⟩
  · have h1 : z ∈ (K s).map.source := (K s).source_eq.superset ⟨abs_lt.1 hz, mem_univ _⟩
    have h2 := (K s).target_subset ((K s).map.map_source h1)
    have h3 := (K s).place_map h1
    refine Sum.rec (fun _ => ?_) fun _ => ?_
    · show -1 * (K v).place ((K s).map z) < r + 1
      rcases hv.eq_or_lt with rfl | hv
      · linarith [hz'.1 rfl]
      · linarith [h.le_place hv h2]
    · show 1 * (K u).place ((K s).map z) < r + 1
      rcases hu.eq_or_lt with rfl | hu
      · linarith [hz'.2 rfl]
      · linarith [h.place_le hu h2]

/-- **The slices of connections** near a link are connections. -/
theorem isConnection_wallSlice {A : p.part → FormSpace} (hA : p.bundle.IsConnection A) {a : ℝ}
    {y : (S s).Space} (hay : (K s).map (a, y) ∈ p.part) (ha : |a| < r + 4) :
    (S s).datum.bundle.IsConnection (p.wallSlice s A a) := by
  have h0 := (map_mem_part_iff h hr hu hv p ha).1 hay
  have h1 (y) : (K s).map (a, y) ∈ p.part := (map_mem_part_iff h hr hu hv p ha).2 h0
  by_cases h2 : (s = v → -(r + 1) < a) ∧ (s = u → a < r + 1)
  · obtain ⟨G, j, hj, hjs, hj', hG⟩ := p.exists_isIdentification h hr hu hv
    have h3 (y) : (a, y) ∈ j.source := hjs.superset ⟨ha, h2⟩
    have h4 := QuaternionBundle.isConnection_slice hj h3
      ((p.bundle.isConnection_components (G := G)).2 hA)
    convert h4 using 1
    funext y
    have h5 : j (a, y) = ⟨_, h1 y⟩ := Subtype.ext (hj' _ (h3 y))
    refine (dif_pos (h1 y)).trans (PiLp.ext fun i => ?_)
    show _ = ∑ l, G.toFun (j (a, y)) i.succ l • A (j (a, y)) l
    rw [h5, hG]
  -- otherwise the slice is one of an end
  have h3 (y) (h4 : (K s).map (a, y) ∈ p.part) (hs : s = v ∨ s = u) :
      p.wallSlice s A a y = WithLp.toLp 2 fun l => A ⟨_, h4⟩ l.succ := by
    refine (dif_pos h4).trans (PiLp.ext fun l => ?_)
    simp [hs, Matrix.one_apply]
  rcases not_and_or.1 h2 with h2 | h2
  · obtain ⟨rfl, h2⟩ := Classical.not_imp.1 h2
    have h4 : -(r + 3) < -1 * a := by linarith
    have h5 : -1 * a < r + 3 := by linarith [h0.1 rfl]
    exact p.isConnection_of_eq hr hA (.inl ()) h4 h5 fun y h => h3 y h (.inl rfl)
  · obtain ⟨rfl, h2⟩ := Classical.not_imp.1 h2
    have h4 : -(r + 3) < 1 * a := by linarith
    have h5 : 1 * a < r + 3 := by linarith [h0.2 rfl]
    exact p.isConnection_of_eq hr hA (.inr ()) h4 h5 fun y h => h3 y h (.inr rfl)

end Passage

end FurtherProofs.Orbifold
