/-
Maps to the complex of finitely many singular simplices pushed off a cell.
-/
import Canon.Lemmas.FurtherTheorems.StableTheory.Bordism.CellCoordinates
import Canon.Lemmas.FurtherTheorems.StableTheory.Bordism.CentredCube
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Order.Lattice

/-!
# Pushing maps off a cell

Let `σ` be a cell of a finite set `S` of cells which is not a face of another one.  A map to the
space of `S` which misses the barycentre of `σ` is homotopic to a map to the space of the other
cells: its values in `σ` move away from the barycentre until they are in the boundary.

## Main definitions and results

* `FurtherTheorems.StableTheory.IsTop`: a cell with its faces which is not a face of another one.
* `FurtherTheorems.StableTheory.exists_expansion`: the motion away from the barycentre.
* `FurtherTheorems.StableTheory.IsTop.exists_motion_erase`: the motion of the space off the cell.
* `FurtherTheorems.StableTheory.IsTop.exists_homotopic_erase`: the map pushed off the cell.
* `FurtherTheorems.StableTheory.IsTop.isOpen_coord`: the interior of the cell is open.
-/

open Set Function Topology

noncomputable section

namespace FurtherTheorems.StableTheory

/-- The motion of a simplex away from its barycentre: it fixes the boundary and ends in the boundary
outside a given neighbourhood of the barycentre. -/
theorem exists_expansion (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ γ : C(unitInterval × stdSimplex ℝ (Fin (k + 1)), stdSimplex ℝ (Fin (k + 1))),
      (∀ t, γ (0, t) = t) ∧ (∀ s t i, t i = 0 → γ (s, t) = t) ∧
      ∀ t i, (k + 1) * t i ≤ 1 - δ → ∃ l, γ (1, t) l = 0 := by
  have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := Finset.univ_nonempty
  let m : stdSimplex ℝ (Fin (k + 1)) → ℝ := fun t =>
    min (Finset.univ.inf' hne fun i => t i) ((1 - δ) / (k + 1))
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hm : Continuous m := by
    refine Continuous.min (Continuous.finset_inf'_apply hne fun i _ =>
      (continuous_apply i).comp continuous_subtype_val) continuous_const
  have hm0 : ∀ t, 0 ≤ m t := fun t =>
    le_min (Finset.le_inf' _ _ fun i _ => t.2.1 i) (div_nonneg (by linarith) hk.le)
  have hmt : ∀ t i, m t ≤ t i := fun t i =>
    (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hden : ∀ (s : unitInterval) t, δ ≤ 1 - (k + 1) * (s * m t) := fun s t => by
    have h1 : (k + 1) * m t ≤ 1 - δ := by
      have := (le_div_iff₀ hk).1
        (min_le_right (Finset.univ.inf' hne fun i => t i) ((1 - δ) / (k + 1)))
      rwa [mul_comm]
    have h2 : (s : ℝ) * m t ≤ m t := mul_le_of_le_one_left (hm0 t) s.2.2
    nlinarith
  let γ : unitInterval × stdSimplex ℝ (Fin (k + 1)) → stdSimplex ℝ (Fin (k + 1)) := fun p =>
    ⟨fun i => (p.2 i - p.1 * m p.2) / (1 - (k + 1) * (p.1 * m p.2)), fun i =>
      div_nonneg (sub_nonneg.2 ((mul_le_of_le_one_left (hm0 _) p.1.2.2).trans (hmt _ i)))
        (hδ.le.trans (hden _ _)), by
      have h := (hδ.trans_le (hden p.1 p.2)).ne'
      rw [← Finset.sum_div, Finset.sum_sub_distrib, stdSimplex.sum_eq_one]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      exact div_self h⟩
  have hγ : ∀ p i, γ p i = (p.2 i - p.1 * m p.2) / (1 - (k + 1) * (p.1 * m p.2)) := fun _ _ => rfl
  have hγc : Continuous γ := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h1 : Continuous fun p : unitInterval × stdSimplex ℝ (Fin (k + 1)) => (p.1 : ℝ) * m p.2 :=
      (continuous_subtype_val.comp continuous_fst).mul (hm.comp continuous_snd)
    exact ((((continuous_apply i).comp continuous_subtype_val).comp continuous_snd).sub h1).div
      (continuous_const.sub (continuous_const.mul h1)) fun p => (hδ.trans_le (hden p.1 p.2)).ne'
  refine ⟨⟨γ, hγc⟩, fun t => ?_, fun s t i hi => ?_, fun t i hi => ?_⟩
  · ext i
    exact (hγ _ _).trans (by simp)
  · have h0 : m t = 0 := le_antisymm (hi ▸ hmt t i) (hm0 t)
    ext l
    exact (hγ _ _).trans (by simp [h0])
  · obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_inf' hne fun i => t i
    refine ⟨l, (hγ _ _).trans ?_⟩
    have h1 : t l ≤ (1 - δ) / (k + 1) := by
      rw [le_div_iff₀ hk, ← hl]
      have := Finset.inf'_le (fun i => t i) (Finset.mem_univ i)
      nlinarith
    have h2 : m t = t l := by
      show min (Finset.univ.inf' hne fun i => t i) ((1 - δ) / (k + 1)) = t l
      rw [hl, min_eq_left h1]
    simp [h2]

variable {X : Type} [TopologicalSpace X]

/-- A cell of a finite set of cells which contains its faces and which is not a face of another
cell. -/
structure IsTop (S : Finset (Cell X)) (σ : Cell X) : Prop where
  mem : σ ∈ S
  face_mem : ∀ (j : ℕ) (φ : Fin (j + 1) → Fin (σ.1 + 1)), StrictMono φ → j < σ.1 →
    (⟨j, face σ.2 φ⟩ : Cell X) ∈ S
  face_ne : ∀ τ ∈ S, τ ≠ σ → ∀ φ : Fin (σ.1 + 1) → Fin (τ.1 + 1), StrictMono φ → face τ.2 φ ≠ σ.2

namespace IsTop

variable {S : Finset (Cell X)} {σ : Cell X}

/-- The points of the other cells have coordinate zero at the cell. -/
theorem coord_eq_zero (h : IsTop S σ) {τ : Cell X} (hτ : τ ∈ S) (hne : τ ≠ σ)
    (t : stdSimplex ℝ (Fin (τ.1 + 1))) : coord τ.2 t σ = 0 := by
  by_contra h0
  obtain ⟨φ, hφ, he⟩ := exists_face_of_coord_ne_zero h0
  exact h.face_ne τ hτ hne φ hφ he

open Classical in
/-- The boundary of the cell is in the space of the other cells. -/
theorem coord_mem_erase (h : IsTop S σ) {t : stdSimplex ℝ (Fin (σ.1 + 1))} (ht : ∃ i, t i = 0) :
    coord σ.2 t ∈ realize (S.erase σ) := by
  obtain ⟨j, φ, s, hφ, hs, rfl⟩ := exists_map_eq t
  obtain ⟨i, hi⟩ := ht
  have hj : j < σ.1 := by
    have h1 := Fintype.card_le_of_injective φ hφ.injective
    simp only [Fintype.card_fin] at h1
    refine lt_of_le_of_ne (by omega) fun hj => ?_
    obtain ⟨k, σ⟩ := σ
    obtain rfl : j = k := hj
    obtain rfl := eq_id_of_strictMono hφ
    exact hs i (by simpa using hi)
  rw [coord_map σ.2 hφ]
  exact coord_mem_realize (Finset.mem_erase.2 ⟨fun he => hj.ne (congrArg Sigma.fst he),
    h.face_mem j φ hφ hj⟩) s

/-- **A motion of a top cell which fixes the boundary extends to the whole space.** -/
theorem exists_motion (h : IsTop S σ)
    (γ : C(unitInterval × stdSimplex ℝ (Fin (σ.1 + 1)), stdSimplex ℝ (Fin (σ.1 + 1))))
    (hγ : ∀ s t i, t i = 0 → γ (s, t) = t) :
    ∃ H : C(unitInterval × realize S, realize S),
      (∀ (s : unitInterval) t (y : realize S), coord σ.2 t = y →
        (H (s, y) : CoordSpace X) = coord σ.2 (γ (s, t))) ∧
      ∀ (s : unitInterval) (y : realize S), (y : CoordSpace X) σ = 0 → H (s, y) = y := by
  classical
  let F : unitInterval × realize S → realize S := fun p =>
    if hy : ∃ t, coord σ.2 t = p.2 then
      ⟨coord σ.2 (γ (p.1, hy.choose)), coord_mem_realize h.mem _⟩ else p.2
  have hF : ∀ (s : unitInterval) t (y : realize S), coord σ.2 t = y →
      (F (s, y) : CoordSpace X) = coord σ.2 (γ (s, t)) := fun s t y hty => by
    have hy : ∃ t, coord σ.2 t = y := ⟨t, hty⟩
    have hc := hy.choose_spec
    rw [show F (s, y) = ⟨coord σ.2 (γ (s, hy.choose)), coord_mem_realize h.mem _⟩ from dif_pos hy]
    show coord σ.2 (γ (s, hy.choose)) = _
    by_cases ht : ∃ i, t i = 0
    · obtain ⟨i, hi⟩ := ht
      obtain ⟨i', hi'⟩ := exists_eq_zero_of_coord_self (σ := σ.2) (t := hy.choose) (by
        rw [hc, ← hty]
        exact coord_self_eq_zero hi)
      rw [hγ _ _ i' hi', hγ _ _ i hi, hc, hty]
    · push Not at ht
      rw [eq_of_coord_eq ht (hty.trans hc.symm)]
  have hF0 : ∀ (s : unitInterval) (y : realize S), (y : CoordSpace X) σ = 0 → F (s, y) = y :=
    fun s y hy0 => by
      by_cases hy : ∃ t, coord σ.2 t = y
      · obtain ⟨t, ht⟩ := hy
        obtain ⟨i, hi⟩ := exists_eq_zero_of_coord_self (σ := σ.2) (t := t) (by rw [ht]; exact hy0)
        exact Subtype.ext ((hF s t y ht).trans (by rw [hγ _ _ i hi, ht]))
      · exact dif_neg hy
  refine ⟨⟨F, continuous_of_cells fun τ hτ => ?_⟩, hF, hF0⟩
  by_cases hτσ : τ = σ
  · subst hτσ
    exact (((continuous_coord τ.2).comp γ.continuous).subtype_mk
      fun p => coord_mem_realize hτ _).congr fun p => Subtype.ext (hF p.1 p.2 _ rfl).symm
  · exact (((continuous_coord τ.2).comp continuous_snd).subtype_mk
      fun p => coord_mem_realize hτ _).congr fun p => (hF0 p.1 _ (h.coord_eq_zero hτ hτσ p.2)).symm

open Classical in
/-- **A motion off a top cell.**  A compact set which does not contain the barycentre of the cell
moves into the space of the other cells; the points which change end in the boundary of the cell. -/
theorem exists_motion_erase (h : IsTop S σ) {K : Set (realize S)} (hK : IsCompact K)
    (hb : ∀ y ∈ K, (y : CoordSpace X) ≠ coord σ.2 stdSimplex.barycenter) :
    ∃ H : C(unitInterval × realize S, realize S), (∀ y, H (0, y) = y) ∧
      (∀ y ∈ K, (H (1, y) : CoordSpace X) ∈ realize (S.erase σ)) ∧
      ∀ y ∈ K, H (1, y) = y ∨ ∃ t, (∃ i, t i = 0) ∧ (H (1, y) : CoordSpace X) = coord σ.2 t := by
  have hk : (0 : ℝ) < σ.1 + 1 := by positivity
  -- the points of the cell in the compact set stay away from the barycentre
  obtain ⟨δ, hδ, hδ1, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (t : stdSimplex ℝ (Fin (σ.1 + 1))),
      ∀ y ∈ K, coord σ.2 t = y → ∃ i, (σ.1 + 1) * t i ≤ 1 - δ := by
    let C : Set (stdSimplex ℝ (Fin (σ.1 + 1))) := coord σ.2 ⁻¹' (Subtype.val '' K)
    have hC : IsCompact C :=
      ((hK.image continuous_subtype_val).isClosed.preimage (continuous_coord σ.2)).isCompact
    rcases C.eq_empty_or_nonempty with hC0 | hC0
    · exact ⟨1, one_pos, le_rfl, fun t y hy ht => absurd (show t ∈ C from ⟨y, hy, ht.symm⟩)
        (hC0 ▸ notMem_empty t)⟩
    let μ : stdSimplex ℝ (Fin (σ.1 + 1)) → ℝ := fun t =>
      Finset.univ.inf' Finset.univ_nonempty fun i => t i
    have hμ : Continuous μ := Continuous.finset_inf'_apply _ fun i _ =>
      (continuous_apply i).comp continuous_subtype_val
    have hμt : ∀ t, ∃ i, μ t = t i := fun t => by
      obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => t i
      exact ⟨l, hl⟩
    obtain ⟨t₀, ⟨y₀, hy₀, hy₀t⟩, ht₀⟩ := hC.exists_isMaxOn hC0 hμ.continuousOn
    have h1 : (σ.1 + 1) * μ t₀ < 1 := by
      by_contra! h2
      refine hb y₀ hy₀ (hy₀t.trans (congrArg (coord σ.2) (stdSimplex.ext (funext fun i => ?_))))
      have h3 : ∀ i, (1 : ℝ) / (σ.1 + 1) ≤ t₀ i := fun i => by
        rw [div_le_iff₀ hk, mul_comm]
        exact h2.trans (mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) hk.le)
      have h4 : ∑ i : Fin (σ.1 + 1), (t₀ i - 1 / (σ.1 + 1)) = 0 := by
        rw [Finset.sum_sub_distrib, stdSimplex.sum_eq_one]
        simp [hk.ne']
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (h3 i)).1 h4 i
        (Finset.mem_univ i)
      have h6 : (stdSimplex.barycenter : stdSimplex ℝ (Fin (σ.1 + 1))) i = 1 / (σ.1 + 1) := by
        show ((Fintype.card (Fin (σ.1 + 1)) : ℝ))⁻¹ = _
        simp
      rw [h6]
      linarith
    have h0 : 0 ≤ μ t₀ := Finset.le_inf' _ _ fun i _ => t₀.2.1 i
    refine ⟨1 - (σ.1 + 1) * μ t₀, by linarith, by nlinarith, fun t y hy ht => ?_⟩
    obtain ⟨i, hi⟩ := hμt t
    refine ⟨i, ?_⟩
    have h2 : μ t ≤ μ t₀ := ht₀ (show t ∈ C from ⟨y, hy, ht.symm⟩)
    rw [← hi]
    nlinarith
  obtain ⟨γ, hγ0, hγ, hγ1⟩ := exists_expansion σ.1 hδ hδ1
  obtain ⟨H, hH, hH0⟩ := h.exists_motion γ hγ
  have key : ∀ y ∈ K, (H (1, y) = y ∧ (y : CoordSpace X) ∈ realize (S.erase σ)) ∨
      ∃ t, (∃ i, t i = 0) ∧ (H (1, y) : CoordSpace X) = coord σ.2 t := fun y hy => by
    obtain ⟨τ, hτ, t, ht⟩ := mem_realize.1 y.2
    by_cases hτσ : τ = σ
    · subst hτσ
      obtain ⟨i, hi⟩ := hδK t y hy ht
      exact Or.inr ⟨γ (1, t), hγ1 t i hi, hH 1 t y ht⟩
    · exact Or.inl ⟨hH0 1 _ (by rw [← ht]; exact h.coord_eq_zero hτ hτσ t),
        ht ▸ coord_mem_realize (Finset.mem_erase.2 ⟨hτσ, hτ⟩) t⟩
  refine ⟨H, fun y => ?_, fun y hy => ?_, fun y hy => (key y hy).imp And.left id⟩
  · obtain ⟨τ, hτ, t, ht⟩ := mem_realize.1 y.2
    by_cases hτσ : τ = σ
    · subst hτσ
      exact Subtype.ext ((hH 0 t y ht).trans (by rw [hγ0, ht]))
    · exact hH0 0 _ (by rw [← ht]; exact h.coord_eq_zero hτ hτσ t)
  · rcases key y hy with ⟨h1, h2⟩ | ⟨t, ht, h1⟩
    · exact (congrArg Subtype.val h1).symm ▸ h2
    · exact h1 ▸ h.coord_mem_erase ht

open Classical in
/-- **A map pushed off a top cell.**  A map which misses the barycentre of the cell is homotopic to
a map to the space of the other cells; the values which change are in the boundary of the cell. -/
theorem exists_homotopic_erase (h : IsTop S σ) {L : Type*} [TopologicalSpace L] [CompactSpace L]
    (g : C(L, realize S)) (hg : ∀ x, (g x : CoordSpace X) ≠ coord σ.2 stdSimplex.barycenter) :
    ∃ g' : C(L, realize S), g.Homotopic g' ∧
      (∀ x, (g' x : CoordSpace X) ∈ realize (S.erase σ)) ∧
      ∀ x, g' x = g x ∨ ∃ t, (∃ i, t i = 0) ∧ (g' x : CoordSpace X) = coord σ.2 t := by
  obtain ⟨H, h0, h1, h2⟩ := h.exists_motion_erase (isCompact_range g.continuous)
    (forall_mem_range.2 hg)
  exact ⟨⟨fun x => H (1, g x), H.continuous.comp (continuous_const.prodMk g.continuous)⟩,
    ⟨⟨⟨fun p => H (p.1, g p.2), H.continuous.comp (continuous_fst.prodMk
      (g.continuous.comp continuous_snd))⟩, fun x => h0 (g x), fun _ => rfl⟩⟩,
    fun x => h1 _ (mem_range_self x), fun x => h2 _ (mem_range_self x)⟩

/-- Open sets of interior points of a top cell are open in the space. -/
theorem isOpen_coord (h : IsTop S σ) {U : Set (stdSimplex ℝ (Fin (σ.1 + 1)))} (hU : IsOpen U)
    (hU0 : ∀ t ∈ U, ∀ i, t i ≠ 0) : IsOpen {y : realize S | ∃ t ∈ U, coord σ.2 t = y} := by
  classical
  let C : Set (CoordSpace X) := coord σ.2 '' Uᶜ ∪ realize (S.erase σ)
  have hC : IsClosed C := ((hU.isClosed_compl.isCompact.image (continuous_coord σ.2)).union
    (isCompact_realize _)).isClosed
  convert (hC.preimage continuous_subtype_val).isOpen_compl using 1
  ext y
  constructor
  · rintro ⟨t, ht, hty⟩ (⟨t', ht', hty'⟩ | hy)
    · exact ht' (eq_of_coord_eq (hU0 t ht) (hty.trans hty'.symm) ▸ ht)
    · obtain ⟨τ, hτ, t', ht'⟩ := mem_realize.1 hy
      refine coord_self_ne_zero σ.2 (hU0 t ht) ?_
      rw [hty, ← ht']
      exact h.coord_eq_zero (Finset.mem_of_mem_erase hτ) (Finset.ne_of_mem_erase hτ) t'
  · intro hy
    obtain ⟨τ, hτ, t, ht⟩ := mem_realize.1 y.2
    by_cases hτσ : τ = σ
    · subst hτσ
      exact ⟨t, by_contra fun hU => hy (Or.inl ⟨t, hU, ht⟩), ht⟩
    · exact absurd (Or.inr (ht ▸ coord_mem_realize (Finset.mem_erase.2 ⟨hτσ, hτ⟩) t)) hy

/-- **The cube about the barycentre of a top cell is open in the space.** -/
theorem exists_isOpenEmbedding (h : IsTop S σ) :
    ∃ Φ : (Fin σ.1 → ℝ) → realize S, IsOpenEmbedding Φ ∧
      (Φ 0 : CoordSpace X) = coord σ.2 stdSimplex.barycenter := by
  let u := OpenPartialHomeomorph.univBall (0 : Fin σ.1 → ℝ) (cubeRadius σ.1)
  have hu : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hub : ∀ v l, |u v l| < cubeRadius σ.1 := fun v l => by
    have h1 : u v ∈ Metric.ball (0 : Fin σ.1 → ℝ) (cubeRadius σ.1) := by
      rw [← OpenPartialHomeomorph.univBall_target _ (cubeRadius_pos σ.1)]
      exact u.map_source (hu ▸ mem_univ v)
    exact (norm_le_pi_norm (u v) l).trans_lt (mem_ball_zero_iff.1 h1)
  have huo : IsOpenEmbedding u := u.isOpenEmbedding hu
  let Φ : (Fin σ.1 → ℝ) → realize S := fun v =>
    ⟨coord σ.2 (centred σ.1 (u v)), coord_mem_realize h.mem _⟩
  have hΦ : Continuous Φ := ((continuous_coord σ.2).comp
    ((continuous_centred σ.1).comp huo.continuous)).subtype_mk _
  refine ⟨Φ, IsOpenEmbedding.of_continuous_injective_isOpenMap hΦ (fun v v' hv => huo.injective ?_)
    fun O hO => ?_, ?_⟩
  · have h1 := eq_of_coord_eq (centred_ne_zero _ _) (congrArg Subtype.val hv)
    rw [← offset_centred fun l => (hub v l).le, h1, offset_centred fun l => (hub v' l).le]
  · have h1 : ∀ t ∈ offset σ.1 ⁻¹' (u '' O), ∃ v ∈ O, centred σ.1 (u v) = t := fun t ⟨v, hv, ht⟩ =>
      ⟨v, hv, by rw [ht, centred_offset fun l => by rw [← ht]; exact (hub v l).le]⟩
    convert h.isOpen_coord ((huo.isOpenMap O hO).preimage (continuous_offset σ.1)) fun t ht i => ?_
      using 1
    · ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨_, ⟨v, hv, (offset_centred fun l => (hub v l).le).symm⟩, rfl⟩
      · rintro ⟨t, ht, hty⟩
        obtain ⟨v, hv, rfl⟩ := h1 t ht
        exact ⟨v, hv, Subtype.ext hty⟩
    · obtain ⟨v, -, rfl⟩ := h1 t ht
      exact centred_ne_zero _ _ i
  · show coord σ.2 (centred σ.1 (u 0)) = _
    rw [OpenPartialHomeomorph.univBall_apply_zero, centred_zero]

end IsTop

end FurtherTheorems.StableTheory
