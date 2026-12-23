/-
The limit disc of a cluster, and what is left of the cluster at its punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Clusters
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.EndDiscs

/-!
# Limit discs of clusters

A cluster that converges to a building is near one cylinder, or converges to a disc off small half
discs about the punctures of the disc; in these it is a cluster again.  A puncture is free if only
one small end of the cluster is left there, with the same cylinder.

## Main definitions

* `KnotContact.Compactness.LimitDisc`: the limit disc of a cluster.
* `KnotContact.Compactness.LimitDisc.IsPart`: the building at a puncture.
* `KnotContact.Compactness.LimitDisc.IsFree`: free punctures.
* `KnotContact.Compactness.LimitDisc.HasTwoLevels`: buildings of at most two levels.

## Main results

* `KnotContact.Compactness.IsBuilding.hasOneEnd_or`: the two kinds of buildings.
* `KnotContact.Compactness.LimitDisc.tendstoLocallyUniformlyOn`: convergence to the limit disc.
-/

open Bornology Filter Metric Set Topology

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}

/-- The disc to which a cluster converges off small half discs, with the place of each small end. -/
structure LimitDisc (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι) {κ : Type}
    (T : ℕ → Target) (u : ℕ → ℂ → Phase) (x ρ : ℕ → ℝ) (c : ι) (p : ℕ → κ → ℝ) where
  /-- The points with the coordinate zero. -/
  shift : ℕ → ℝ
  /-- The units of length. -/
  unit : ℕ → ℝ
  /-- The factors of the covectors. -/
  factor : ℕ → ℝ
  /-- The radii of the small half discs. -/
  radius : ℕ → ℝ
  /-- The target of the disc. -/
  target : Target
  /-- It is in the family. -/
  mem_target : target ∈ 𝒯
  /-- The punctures of the disc. -/
  points : Finset ℝ
  /-- Its cylinders. -/
  chord : ℝ → ι
  /-- The disc. -/
  map : ℂ → Phase
  /-- The cluster converges to it. -/
  isDiscLimit : IsDiscLimit L R V T u x ρ c shift unit factor radius target points chord map
  /-- The punctures from which the small ends come. -/
  point : κ → ℝ
  /-- They are punctures. -/
  mem_points : ∀ i, point i ∈ points
  /-- The small ends converge to them. -/
  tendsto_point : ∀ i, Tendsto (fun n => (p n i - shift n) / unit n) atTop (𝓝 (point i))

variable {κ : Type} {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p r : ℕ → κ → ℝ}
  {e : κ → ι}

namespace LimitDisc

variable (D : LimitDisc 𝒯 L R V T u x ρ c p)

/-- In the half discs about the puncture `a` the cluster converges to a building. -/
def IsPart (r : ℕ → κ → ℝ) (e : κ → ι) (a : ℝ) : Prop :=
  IsBuilding 𝒯 L R V (κ := {i // D.point i = a}) (fun n => (T n).scale (D.factor n)⁻¹)
    (fun n z => scaleFibre (D.factor n) (u n (D.shift n + D.unit n * z))) (fun _ => a) D.radius
    (D.chord a) (fun n i => (p n i - D.shift n) / D.unit n) (fun n i => r n i / D.unit n)
    (fun i => e i)

/-- At the puncture `a` one small end is left, with the same cylinder. -/
def IsFree (e : κ → ι) (a : ℝ) : Prop :=
  ∃ i : {i // D.point i = a}, (∀ j, j = i) ∧ e i = D.chord a

/-- Limit discs of the cluster in the half discs about the puncture `a`. -/
abbrev Lower (a : ℝ) : Type _ :=
  LimitDisc 𝒯 L R V (fun n => (T n).scale (D.factor n)⁻¹)
    (fun n z => scaleFibre (D.factor n) (u n (D.shift n + D.unit n * z))) (fun _ => a) D.radius
    (D.chord a) (fun n (i : {i // D.point i = a}) => (p n i - D.shift n) / D.unit n)

/-- Each puncture is free, or the cluster converges there to a disc with free punctures. -/
def HasTwoLevels (e : κ → ι) : Prop :=
  ∀ a ∈ D.points, D.IsFree e a ∨
    ∃ D' : D.Lower a, ∀ z ∈ D'.points, D'.IsFree (fun i : {i // D.point i = a} => e i) z

end LimitDisc

theorem IsBuilding.isCluster (h : IsBuilding 𝒯 L R V T u x ρ c p r e) :
    IsCluster 𝒯 L R V T u x ρ c p r e := by
  cases h <;> assumption

/-- The small ends of a cluster in half discs that shrink to a point converge to the point. -/
theorem IsCluster.tendsto_point {a : ℝ} (h : IsCluster 𝒯 L R V T u (fun _ => a) ρ c p r e)
    (hρ : Tendsto ρ atTop (𝓝 0)) (i : κ) : Tendsto (fun n => p n i) atTop (𝓝 a) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hρ)
  filter_upwards [h.inside i 1] with n hn
  have := h.size_pos n i
  rw [Real.norm_eq_abs]
  linarith

/-- A cluster that converges to a building has one small end, with the cylinder of the large one, or
a limit disc. -/
theorem IsBuilding.hasOneEnd_or (h : IsBuilding 𝒯 L R V T u x ρ c p r e) :
    (∃ i, (∀ j, j = i) ∧ e i = c) ∨
      ∃ D : LimitDisc 𝒯 L R V T u x ρ c p, (∀ a ∈ D.points, D.IsPart r e a) ∧
        ∀ a ∈ D.points, 0 < V.action (D.chord a) ∨ ∃ i, D.point i = a ∧ V.action (e i) < 0 := by
  cases h with
  | cylinder h i eq end_eq near => exact .inl ⟨i, eq, end_eq⟩
  | @disc _ _ _ _ _ _ _ _ _ h y σ s t T' mem Z e' w hlim f hf hpos hends =>
    exact .inr ⟨⟨y, σ, s, t, T', mem, Z, e', w, hlim, f, hf, fun i =>
      (hends _ (hf i)).isCluster.tendsto_point hlim.tendsto_radius ⟨i, rfl⟩⟩, hends, hpos⟩

/-- A limit disc with one puncture is no cylinder. -/
theorem IsDiscLimit.sum_action_lt (h : IsSetting 𝒯 L R V) {y σ s t : ℕ → ℝ} {T' : Target}
    {Z : Finset ℝ} {e' : ℝ → ι} {w : ℂ → Phase} (hT : T' ∈ 𝒯)
    (hw : IsDiscLimit L R V T u x ρ c y σ s t T' Z e' w) (hZ : Z.card = 1) :
    ∑ a ∈ Z, V.action (e' a) < V.action c := by
  refine (hw.hasCylinderEnds.sum_action_le h hT).lt_of_ne fun heq => ?_
  obtain ⟨z, hz, hzZ, hne⟩ := hw.density_ne_zero hZ
  exact hne (hw.hasCylinderEnds.density_eq_zero h hT heq hz hzZ)

namespace LimitDisc

/-- The curves of the cluster converge to the limit disc on compact sets off the edge. -/
theorem tendstoLocallyUniformlyOn (D : LimitDisc 𝒯 L R V T u x ρ c p) :
    TendstoLocallyUniformlyOn
      (fun n z => scaleFibre (D.factor n) (u n (D.shift n + D.unit n * z))) D.map atTop
      {z | 0 < z.im} := by
  have hD := D.isDiscLimit
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_lt continuous_const
    Complex.continuous_im)]
  intro K hK hKc
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hsub : K ⊆ {z | ∀ a ∈ D.points, z ≠ (a : ℂ)} ∩ upperHalf := fun z hz => by
    have hz' : 0 < z.im := hK hz
    exact ⟨fun a _ h => hz'.ne' (by rw [h, Complex.ofReal_im]), hz'.le⟩
  have hw := hD.hasCylinderEnds.contDiffOn.continuousOn.mono hsub
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hw
  obtain ⟨N, hN⟩ := hKc.isBounded.exists_norm_le
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ z ∈ K, δ ≤ z.im := by
    obtain rfl | hne := K.eq_empty_or_nonempty
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨z, hz, h⟩ := hKc.exists_isMinOn hne Complex.continuous_im.continuousOn
      exact ⟨z.im, hK hz, h⟩
  have hη : 0 < ε / (2 * (1 + |M|)) := by positivity
  filter_upwards [hD.near _ hη, hD.inside (1 + |N|), hD.tendsto_radius.eventually_le_const hδ]
    with n h1 h2 h3 z hz
  have h4 : ‖D.shift n + D.unit n * z - x n‖ ≤ ρ n := by
    refine le_trans ?_ h2
    have h5 := norm_add_le ((D.shift n - x n : ℝ) : ℂ) (D.unit n * z)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (hD.scale_pos n).1.le] at h5
    have h6 := mul_le_mul_of_nonneg_left ((hN z hz).trans (le_abs_self N)) (hD.scale_pos n).1.le
    have h7 : D.shift n + D.unit n * z - x n = (D.shift n - x n : ℝ) + D.unit n * z := by
      push_cast
      ring
    rw [h7]
    nlinarith [abs_nonneg N, abs_nonneg (D.shift n - x n), (hD.scale_pos n).1]
  have h5 := h1 z (hsub hz).2 h4 fun a _ => h3.trans <| (hδK z hz).trans <| by
    simpa using (le_abs_self _).trans (Complex.abs_im_le_norm (z - a))
  have hw2 : (D.map z).2 ≠ 0 := hD.hasCylinderEnds.mapsTo (hsub hz)
  set X := scaleFibre (D.factor n) (u n (D.shift n + D.unit n * z))
  have h6 : ‖X.1 - (D.map z).1‖ ≤ relDist X (D.map z) := le_add_of_nonneg_right (by positivity)
  have h7 := norm_snd_sub_le hw2 X
  have h8 : ‖(D.map z).2‖ ≤ |M| := (_root_.norm_snd_le _).trans ((hM z hz).trans (le_abs_self M))
  have h9 : relDist X (D.map z) * (1 + |M|) ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq ?_
    field_simp
  have h10 := relDist_nonneg X (D.map z)
  rw [dist_comm, dist_eq_norm]
  refine (max_le (?_ : ‖X.1 - (D.map z).1‖ ≤ ε / 2) (?_ : ‖X.2 - (D.map z).2‖ ≤ ε / 2)).trans_lt
    (half_lt_self hε)
  · nlinarith [abs_nonneg M]
  · nlinarith [norm_nonneg (D.map z).2]

/-- If one small end remains at each puncture of the limit disc, its punctures are listed by the
small ends. -/
theorem isEndDisc {D : LimitDisc 𝒯 L R V T u x ρ c p} (h : ∀ a ∈ D.points, D.IsFree e a) :
    IsEndDisc D.target L R V D.point c e D.map := by
  have he : ∀ i, D.chord (D.point i) = e i := fun i => by
    obtain ⟨j, hj, hj'⟩ := h _ (D.mem_points i)
    rw [← hj', ← hj ⟨i, rfl⟩]
  refine ⟨fun i j hij => ?_, D.points, D.chord, Set.Subset.antisymm ?_ fun a ha => ?_, he,
    D.isDiscLimit.hasCylinderEnds⟩
  · obtain ⟨k, hk, -⟩ := h _ (D.mem_points i)
    exact congrArg Subtype.val ((hk ⟨i, rfl⟩).trans (hk ⟨j, hij.symm⟩).symm)
  · rintro _ ⟨i, rfl⟩
    exact D.mem_points i
  · obtain ⟨i, -⟩ := h a ha
    exact ⟨i, i.2⟩

/-- The coordinates of a limit disc in half discs that shrink to a point. -/
theorem tendsto_shift {a : ℝ} (D : LimitDisc 𝒯 L R V T u (fun _ => a) ρ c p)
    (hρ : Tendsto ρ atTop (𝓝 0)) :
    Tendsto D.shift atTop (𝓝 a) ∧ Tendsto D.unit atTop (𝓝 0) := by
  constructor
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      hρ)
    filter_upwards [D.isDiscLimit.inside 1] with n hn
    rw [Real.norm_eq_abs]
    linarith [(D.isDiscLimit.scale_pos n).1]
  · refine squeeze_zero' (.of_forall fun n => (D.isDiscLimit.scale_pos n).1.le) ?_ hρ
    filter_upwards [D.isDiscLimit.inside 1] with n hn
    linarith [abs_nonneg (D.shift n - a)]

/-- A limit disc with one small end is no cylinder. -/
theorem action_lt (h : IsSetting 𝒯 L R V) {D : LimitDisc 𝒯 L R V T u x ρ c p}
    (hD : ∀ a ∈ D.points, D.IsFree e a) {i : κ} (hi : ∀ j, j = i) :
    V.action (e i) < V.action c := by
  have h1 : D.points = {D.point i} := Finset.eq_singleton_iff_unique_mem.2
    ⟨D.mem_points i, fun a ha => by
      obtain ⟨j, -⟩ := hD a ha
      rw [← j.2, hi j]⟩
  have h2 := D.isDiscLimit.sum_action_lt h D.mem_target (by rw [h1, Finset.card_singleton])
  obtain ⟨j, -, hj⟩ := hD _ (D.mem_points i)
  rwa [h1, Finset.sum_singleton, ← hj, hi j] at h2

end LimitDisc

end KnotContact.Compactness
