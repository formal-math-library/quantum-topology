/-
Crossings of rectilinear spine data.
-/
import Canon.Lemmas.Knot.RectSurface.Rail

/-!
# Crossings of rectilinear spine data

The points at which rectilinear curves have the same projection to the plane are the points of
the spine they share and the crossings of a horizontal interval with a vertical one
(`Knot.SpineModel.IsRectilinear.planar_cases`).  A crossing is inside both intervals and is
determined by either parameter; up to periods there are finitely many, and curves that nearly
meet in the projection are near such points (`Knot.SpineModel.IsRectilinear.exists_near`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ}

namespace Rail

variable {r : Rail} {c : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The time lies in a vertical interval. -/
def InVert (r : Rail) (θ : ℝ) : Prop := ∃ q, θ ∈ r.vertI q

/-- The time lies inside a horizontal interval. -/
def InHor (r : Rail) (θ : ℝ) : Prop := ∃ q, θ ∈ Ioo (r.τ (2 * q + 1)) (r.τ (2 * q + 2))

theorem IsRailOf.inVert_or_inHor (h : r.IsRailOf c) (θ : ℝ) : r.InVert θ ∨ r.InHor θ := by
  obtain ⟨q, hq | hq⟩ := h.exists_mem θ
  · exact Or.inl ⟨q, hq⟩
  · rcases mem_vertI_or_mem_Ioo h.strictMono hq with ⟨q', hq'⟩ | hq'
    exacts [Or.inl ⟨q', hq'⟩, Or.inr ⟨q, hq'⟩]

theorem IsRailOf.not_inVert_of_inHor (h : r.IsRailOf c) {θ : ℝ} (hθ : r.InHor θ) :
    ¬r.InVert θ := by
  rintro ⟨q', hq'⟩
  obtain ⟨q, hq⟩ := hθ
  have h1 := h.strictMono.lt_iff_lt.1 (hq.1.trans_le hq'.2)
  have h2 := h.strictMono.lt_iff_lt.1 (hq'.1.trans_lt hq.2)
  omega

theorem IsRailOf.inVert_add (h : r.IsRailOf c) {θ : ℝ} (n : ℤ) (hθ : r.InVert θ) :
    r.InVert (θ + n * (2 * π)) :=
  hθ.elim fun q hq => ⟨q + n * r.m, h.vertI_shift hq n⟩

theorem IsRailOf.inHor_add (h : r.IsRailOf c) {θ : ℝ} (n : ℤ) (hθ : r.InHor θ) :
    r.InHor (θ + n * (2 * π)) := by
  obtain ⟨q, hq⟩ := hθ
  refine ⟨q + n * r.m, ?_, ?_⟩
  · rw [show 2 * (q + n * r.m) + 1 = 2 * q + 1 + n * (2 * r.m) by ring, h.period_int]
    linarith [hq.1]
  · rw [show 2 * (q + n * r.m) + 2 = 2 * q + 2 + n * (2 * r.m) by ring, h.period_int]
    linarith [hq.2]

/-- Nearby times of a horizontal and a vertical interval have different first coordinates. -/
theorem IsRailOf.fst_ne_of_near (h : r.IsRailOf c) (hc : Differentiable ℝ c) {γ : ℝ}
    (hγ : ∀ i, γ ≤ r.τ (i + 2) - r.τ i) {θ φ : ℝ} (hθ : r.InHor θ) (hφ : r.InVert φ)
    (hn : |θ - φ| < γ) : c θ 0 ≠ c φ 0 := by
  obtain ⟨q, hq⟩ := hθ
  obtain ⟨q', hq'⟩ := hφ
  intro he
  rw [h.vertical q' φ hq'] at he
  have hmono := h.strictMono.monotone
  rw [abs_lt] at hn
  rcases (by omega : q' + 1 ≤ q ∨ q' = q ∨ q' = q + 1 ∨ q + 2 ≤ q') with hlt | rfl | rfl | hlt
  · have h1 := hγ (2 * q - 1)
    rw [show 2 * q - 1 + 2 = 2 * q + 1 by ring] at h1
    linarith [hq'.2.trans (hmono (show 2 * q' + 1 ≤ 2 * q - 1 by omega)), hq.1]
  · have h1 := h.strictMonoOn_horI hc q' (left_mem_Icc.2 (hmono (by omega)))
      ⟨hq.1.le, hq.2.le⟩ hq.1
    simp [he, (h.end_vertI q').1] at h1
  · have h1 := h.strictMonoOn_horI hc q ⟨hq.1.le, hq.2.le⟩
      (right_mem_Icc.2 (hmono (by omega))) hq.2
    have h2 := (h.start_vertI (q + 1)).1
    rw [show 2 * (q + 1) = 2 * q + 2 by ring] at h2
    simp [he, h2] at h1
  · have h1 := hγ (2 * q + 2)
    linarith [(hmono (show 2 * q + 2 + 2 ≤ 2 * q' by omega)).trans hq'.1, hq.2]

end Rail

/-- The circle `k` at the time `θ`, inside a horizontal interval, crosses the circle `j` at the
time `φ` of a vertical one. -/
structure IsCrossing (g : ℕ) (a : ℕ → ℝ) (d : SpineData) (r : ℕ → Rail) (k : ℕ) (θ : ℝ) (j : ℕ)
    (φ : ℝ) : Prop where
  lt_fst : k < 2 * g
  lt_snd : j < 2 * g
  hor : (r k).InHor θ
  vert : (r j).InVert φ
  eq_fst : d.c k θ 0 = d.c j φ 0
  eq_snd : d.c k θ 1 = d.c j φ 1
  ne : loop g a k θ ≠ loop g a j φ

theorem loop_add_int (g : ℕ) (a : ℕ → ℝ) (k : ℕ) (θ : ℝ) (n : ℤ) :
    loop g a k ((θ + n * (2 * π) : ℝ) : ℂ) = loop g a k θ := by
  have hp : Periodic (fun x : ℝ => loop g a k x) (2 * π) := fun x => by
    push_cast
    exact loop_add_two_pi g a k x
  simpa using hp.int_mul n θ

theorem IsData.c_add_int {d : SpineData} (h : IsData g a δ d) (k : ℕ) (θ : ℝ) (n : ℤ) :
    d.c k (θ + n * (2 * π)) = d.c k θ := by
  simpa using (h.periodic_c k).int_mul n θ

namespace IsRectilinear

variable {d : SpineData} {r : ℕ → Rail} {k j : ℕ} {θ φ : ℝ}

theorem differentiable_c (h : IsRectilinear g a δ d r) (k : ℕ) : Differentiable ℝ (d.c k) :=
  (h.data.smooth_c k).differentiable (by simp)

theorem isOrdered_iff (g : ℕ) (a : ℕ → ℝ) (d : SpineData) (r : ℕ → Rail) :
    IsOrdered g a d r ↔ ∀ k θ j φ, IsCrossing g a d r k θ j φ → d.c k θ 2 < d.c j φ 2 := by
  constructor
  · rintro h k θ j φ ⟨hk, hj, ⟨q, hq⟩, ⟨q', hq'⟩, h0, h1, hne⟩
    exact (h k hk j hj q q' θ hq φ hq' h0 h1).resolve_left hne
  · intro h k hk j hj q q' θ hq φ hq' h0 h1
    by_cases hne : loop g a k θ = loop g a j φ
    exacts [Or.inl hne, Or.inr (h k θ j φ ⟨hk, hj, ⟨q, hq⟩, ⟨q', hq'⟩, h0, h1, hne⟩)]

theorem height_ne (h : IsRectilinear g a δ d r) (hc : IsCrossing g a d r k θ j φ) :
    d.c k θ 2 ≠ d.c j φ 2 :=
  hc.hor.elim fun q hq => hc.vert.elim fun q' hq' =>
    (h.crossing k hc.lt_fst j hc.lt_snd q q' θ hq φ hq' hc.eq_fst hc.eq_snd).resolve_left hc.ne

theorem shift (h : IsRectilinear g a δ d r) (hc : IsCrossing g a d r k θ j φ) (n n' : ℤ) :
    IsCrossing g a d r k (θ + n * (2 * π)) j (φ + n' * (2 * π)) where
  lt_fst := hc.lt_fst
  lt_snd := hc.lt_snd
  hor := (h.rail k hc.lt_fst).inHor_add n hc.hor
  vert := (h.rail j hc.lt_snd).inVert_add n' hc.vert
  eq_fst := by rw [h.data.c_add_int, h.data.c_add_int]; exact hc.eq_fst
  eq_snd := by rw [h.data.c_add_int, h.data.c_add_int]; exact hc.eq_snd
  ne := by rw [loop_add_int, loop_add_int]; exact hc.ne

theorem same_horI (h : IsRectilinear g a δ d r) (hk : k < 2 * g) (hj : j < 2 * g) {q q' : ℤ}
    (hθ : θ ∈ (r k).horI q) (hφ : φ ∈ (r j).horI q') (he : d.c k θ 1 = d.c j φ 1) :
    k = j ∧ (d.c k θ 0 = d.c j φ 0 → ∃ n : ℤ, θ = φ + n * (2 * π)) := by
  obtain ⟨rfl, n, hn⟩ := h.inj_Y k hk j hj q q'
    (by rw [← (h.rail k hk).horizontal q θ hθ, ← (h.rail j hj).horizontal q' φ hφ, he])
  refine ⟨rfl, fun h0 => ⟨n, ?_⟩⟩
  have hφ' := (h.rail k hk).horI_shift hφ n
  rw [show q' + n * ((r k).m : ℤ) = q by linarith] at hφ'
  exact ((h.rail k hk).strictMonoOn_horI (h.differentiable_c k) q).injOn hθ hφ'
    (by simp only [h0, h.data.c_add_int])

theorem same_vertI (h : IsRectilinear g a δ d r) (hk : k < 2 * g) (hj : j < 2 * g) {q q' : ℤ}
    (hθ : θ ∈ (r k).vertI q) (hφ : φ ∈ (r j).vertI q') (he : d.c k θ 0 = d.c j φ 0) :
    k = j ∧ (d.c k θ 1 = d.c j φ 1 → ∃ n : ℤ, θ = φ + n * (2 * π)) := by
  obtain ⟨rfl, n, hn⟩ := h.inj_X k hk j hj q q'
    (by rw [← (h.rail k hk).vertical q θ hθ, ← (h.rail j hj).vertical q' φ hφ, he])
  refine ⟨rfl, fun h0 => ⟨n, ?_⟩⟩
  have hφ' := (h.rail k hk).vertI_shift hφ n
  rw [show q' + n * ((r k).m : ℤ) = q by linarith] at hφ'
  exact ((h.rail k hk).strictMonoOn_vertI (h.differentiable_c k) q).injOn hθ hφ'
    (by simp only [h0, h.data.c_add_int])

/-- A crossing is inside its vertical interval. -/
theorem exists_vert_interior (h : IsRectilinear g a δ d r) (hc : IsCrossing g a d r k θ j φ) :
    ∃ q, φ ∈ Ioo ((r j).τ (2 * q)) ((r j).τ (2 * q + 1)) := by
  obtain ⟨q', hq'⟩ := hc.vert
  obtain ⟨q, hq⟩ := hc.hor
  have hrj := h.rail j hc.lt_snd
  have key : ∀ q'', φ ∈ (r j).horI q'' → False := fun q'' hφ => by
    obtain ⟨rfl, hn⟩ := h.same_horI hc.lt_fst hc.lt_snd ⟨hq.1.le, hq.2.le⟩ hφ hc.eq_snd
    obtain ⟨n, rfl⟩ := hn hc.eq_fst
    exact hc.ne (loop_add_int g a k φ n)
  refine ⟨q', hq'.1.lt_of_ne' fun e => ?_, hq'.2.lt_of_ne fun e => ?_⟩
  · exact key (q' - 1) (e ▸ ⟨hrj.strictMono.monotone (by omega), hrj.strictMono.monotone (by omega)⟩)
  · exact key q' (e ▸ left_mem_Icc.2 (hrj.strictMono.monotone (by omega)))

/-- The time of the horizontal interval determines the crossing. -/
theorem crossing_unique_snd (h : IsRectilinear g a δ d r) (hc : IsCrossing g a d r k θ j φ)
    {j' : ℕ} {φ' : ℝ} (hc' : IsCrossing g a d r k θ j' φ') :
    j = j' ∧ ∃ n : ℤ, φ = φ' + n * (2 * π) := by
  obtain ⟨q, hq⟩ := hc.vert
  obtain ⟨q', hq'⟩ := hc'.vert
  obtain ⟨rfl, hn⟩ := h.same_vertI hc.lt_snd hc'.lt_snd hq hq'
    (hc.eq_fst.symm.trans hc'.eq_fst)
  exact ⟨rfl, hn (hc.eq_snd.symm.trans hc'.eq_snd)⟩

/-- The time of the vertical interval determines the crossing. -/
theorem crossing_unique_fst (h : IsRectilinear g a δ d r) (hc : IsCrossing g a d r k θ j φ)
    {k' : ℕ} {θ' : ℝ} (hc' : IsCrossing g a d r k' θ' j φ) :
    k = k' ∧ ∃ n : ℤ, θ = θ' + n * (2 * π) := by
  obtain ⟨q, hq⟩ := hc.hor
  obtain ⟨q', hq'⟩ := hc'.hor
  obtain ⟨rfl, hn⟩ := h.same_horI hc.lt_fst hc'.lt_fst (Ioo_subset_Icc_self hq)
    (Ioo_subset_Icc_self hq') (hc.eq_snd.trans hc'.eq_snd.symm)
  exact ⟨rfl, hn (hc.eq_fst.trans hc'.eq_fst.symm)⟩

/-- Points with the same projection are shared points of the spine or crossings. -/
theorem planar_cases (h : IsRectilinear g a δ d r) (hk : k < 2 * g) (hj : j < 2 * g)
    (h0 : d.c k θ 0 = d.c j φ 0) (h1 : d.c k θ 1 = d.c j φ 1) :
    loop g a k θ = loop g a j φ ∨ IsCrossing g a d r k θ j φ ∨ IsCrossing g a d r j φ k θ := by
  by_cases hne : loop g a k θ = loop g a j φ
  · exact Or.inl hne
  refine Or.inr ?_
  rcases (h.rail k hk).inVert_or_inHor θ with hv | hh <;>
    rcases (h.rail j hj).inVert_or_inHor φ with hv' | hh'
  · obtain ⟨q, hq⟩ := hv
    obtain ⟨q', hq'⟩ := hv'
    obtain ⟨rfl, hn⟩ := h.same_vertI hk hj hq hq' h0
    obtain ⟨n, rfl⟩ := hn h1
    exact absurd (loop_add_int g a k φ n) hne
  · exact Or.inr ⟨hj, hk, hh', hv, h0.symm, h1.symm, Ne.symm hne⟩
  · exact Or.inl ⟨hk, hj, hh, hv', h0, h1, hne⟩
  · obtain ⟨q, hq⟩ := hh
    obtain ⟨q', hq'⟩ := hh'
    obtain ⟨rfl, hn⟩ := h.same_horI hk hj (Ioo_subset_Icc_self hq) (Ioo_subset_Icc_self hq') h1
    obtain ⟨n, rfl⟩ := hn h0
    exact absurd (loop_add_int g a k φ n) hne

/-- Up to periods there are finitely many crossings. -/
theorem finite_crossings (h : IsRectilinear g a δ d r) :
    {z : ℕ × ℝ | z.2 ∈ Ico 0 (2 * π) ∧ ∃ j φ, IsCrossing g a d r z.1 z.2 j φ}.Finite := by
  have hfin : ∀ k < 2 * g, {q : ℤ | ∃ θ ∈ Ico 0 (2 * π), θ ∈ (r k).horI q}.Finite := by
    intro k hk
    have hr := h.rail k hk
    have e := hr.period_int 0
    simp only [zero_add] at e
    obtain ⟨n, hn⟩ := exists_int_gt ((2 * π - (r k).τ 0) / (2 * π))
    obtain ⟨n', hn'⟩ := exists_int_lt ((0 - (r k).τ 0) / (2 * π))
    rw [div_lt_iff₀ Real.two_pi_pos] at hn
    rw [lt_div_iff₀ Real.two_pi_pos] at hn'
    refine (Set.finite_Icc (n' * (r k).m - 1 : ℤ) (n * (r k).m)).subset ?_
    rintro q ⟨θ, hθ, hq⟩
    have h1 := hr.strictMono.lt_iff_lt.1
      (show (r k).τ (n' * (2 * (r k).m)) < (r k).τ (2 * q + 2) by rw [e]; linarith [hθ.1, hq.2])
    have h2 := hr.strictMono.lt_iff_lt.1
      (show (r k).τ (2 * q + 1) < (r k).τ (n * (2 * (r k).m)) by rw [e]; linarith [hθ.2, hq.1])
    constructor <;> nlinarith
  have hT : {z : ℕ × ℤ × ℕ × ℕ | z.1 < 2 * g ∧
      (∃ θ ∈ Ico 0 (2 * π), θ ∈ (r z.1).horI z.2.1) ∧ z.2.2.1 < 2 * g ∧
        z.2.2.2 < (r z.2.2.1).m}.Finite := by
    refine (((Set.finite_Iio (2 * g)).biUnion fun k hk => ((Set.finite_singleton k).prod
      ((hfin k hk).prod ((Set.finite_Iio (2 * g)).biUnion fun j _ =>
        (Set.finite_singleton j).prod (Set.finite_Iio (r j).m)))))).subset ?_
    rintro ⟨k, q, j, q'⟩ ⟨hk, hq, hj, hq'⟩
    exact mem_biUnion (x := k) hk ⟨rfl, hq, mem_biUnion (x := j) hj ⟨rfl, hq'⟩⟩
  refine (hT.biUnion (t := fun z : ℕ × ℤ × ℕ × ℕ => {w : ℕ × ℝ | w.1 = z.1 ∧
      w.2 ∈ (r z.1).horI z.2.1 ∧ ∃ φ ∈ (r z.2.2.1).vertI z.2.2.2,
        d.c w.1 w.2 0 = d.c z.2.2.1 φ 0}) ?_).subset ?_
  · rintro ⟨k, q, j, q'⟩ ⟨hk, -, hj, -⟩
    refine (Set.Subsingleton.finite ?_)
    rintro ⟨k₁, θ₁⟩ ⟨rfl, h₁, φ₁, hφ₁, e₁⟩ ⟨k₂, θ₂⟩ ⟨hk₂, h₂, φ₂, hφ₂, e₂⟩
    simp only at hk₂ h₁ h₂ hφ₁ hφ₂ e₁ e₂
    subst hk₂
    rw [(h.rail j hj).vertical _ _ hφ₁] at e₁
    rw [(h.rail j hj).vertical _ _ hφ₂] at e₂
    exact Prod.ext rfl (((h.rail k₂ hk).strictMonoOn_horI (h.differentiable_c k₂) q).injOn h₁ h₂
      (by simp only [e₁, e₂]))
  · rintro ⟨k, θ⟩ ⟨hθ, j, φ, hc⟩
    obtain ⟨q, hq⟩ := hc.hor
    obtain ⟨q', hq'⟩ := hc.vert
    have hrj := h.rail j hc.lt_snd
    have hm : ((r j).m : ℤ) ≠ 0 := by exact_mod_cast hrj.pos.ne'
    have hq0 : ((q' % ((r j).m : ℤ)).toNat : ℤ) = q' % (r j).m :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hm)
    refine mem_biUnion (x := (k, q, j, (q' % ((r j).m : ℤ)).toNat))
      ⟨hc.lt_fst, ⟨θ, hθ, Ioo_subset_Icc_self hq⟩, hc.lt_snd, ?_⟩
      ⟨rfl, Ioo_subset_Icc_self hq,
        φ + (-(q' / ((r j).m : ℤ)) : ℤ) * (2 * π), ?_, by rw [h.data.c_add_int]; exact hc.eq_fst⟩
    · have := Int.emod_lt_of_pos q' (show (0 : ℤ) < (r j).m by exact_mod_cast hrj.pos)
      show (q' % ((r j).m : ℤ)).toNat < (r j).m
      omega
    · have h1 := hrj.vertI_shift hq' (-(q' / ((r j).m : ℤ)))
      rw [show q' + -(q' / ((r j).m : ℤ)) * (r j).m = q' % (r j).m by
        linarith [Int.emod_add_mul_ediv q' (r j).m]] at h1
      rwa [hq0]

/-- Curves that nearly meet in the projection are near points with the same projection. -/
theorem exists_near (h : IsRectilinear g a δ d r) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η > 0, ∀ k < 2 * g, ∀ j < 2 * g, ∀ θ φ : ℝ, |d.c k θ 0 - d.c j φ 0| < η →
      |d.c k θ 1 - d.c j φ 1| < η → ∃ θ' φ', |θ - θ'| < ρ ∧ |φ - φ'| < ρ ∧
        d.c k θ' 0 = d.c j φ' 0 ∧ d.c k θ' 1 = d.c j φ' 1 := by
  have hone : ∀ k j, ∃ η > 0, ∀ θ φ : ℝ, |d.c k θ 0 - d.c j φ 0| < η →
      |d.c k θ 1 - d.c j φ 1| < η → ∃ θ' φ', |θ - θ'| < ρ ∧ |φ - φ'| < ρ ∧
        d.c k θ' 0 = d.c j φ' 0 ∧ d.c k θ' 1 = d.c j φ' 1 := by
    intro k j
    have hcont : ∀ (l : ℕ) (i : Fin 3), Continuous fun x => d.c l x i := fun l i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (h.data.smooth_c l).continuous
    let F : ℝ × ℝ → ℝ := fun z =>
      max |d.c k z.1 0 - d.c j z.2 0| |d.c k z.1 1 - d.c j z.2 1|
    let S : Set (ℝ × ℝ) := (Icc 0 (2 * π) ×ˢ Icc 0 (2 * π)) ∩
      {z | ∀ θ' φ', d.c k θ' 0 = d.c j φ' 0 → d.c k θ' 1 = d.c j φ' 1 →
        ρ ≤ |z.1 - θ'| ∨ ρ ≤ |z.2 - φ'|}
    have hS : IsCompact S := by
      refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun θ' => isClosed_iInter fun φ' => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => ?_
      exact (isClosed_le (α := ℝ) continuous_const ((continuous_fst.sub continuous_const).abs)).union
        (isClosed_le continuous_const ((continuous_snd.sub continuous_const).abs))
    have hF : Continuous F := (((hcont k 0).comp continuous_fst).sub
      ((hcont j 0).comp continuous_snd)).abs.max
        (((hcont k 1).comp continuous_fst).sub ((hcont j 1).comp continuous_snd)).abs
    obtain ⟨η, hη, hb⟩ : ∃ η > 0, ∀ z ∈ S, η ≤ F z := by
      rcases S.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, by simp [he]⟩
      obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn hne hF.continuousOn
      refine ⟨F z, ?_, fun w hw => hmin hw⟩
      by_contra hle
      have h0 : d.c k z.1 0 = d.c j z.2 0 :=
        sub_eq_zero.1 (abs_nonpos_iff.1 ((le_max_left _ _).trans (not_lt.1 hle)))
      have h1 : d.c k z.1 1 = d.c j z.2 1 :=
        sub_eq_zero.1 (abs_nonpos_iff.1 ((le_max_right _ _).trans (not_lt.1 hle)))
      rcases hz.2 z.1 z.2 h0 h1 with h2 | h2 <;> rw [sub_self, abs_zero] at h2 <;> linarith
    refine ⟨η, hη, fun θ φ h0 h1 => ?_⟩
    set n := toIcoDiv Real.two_pi_pos 0 θ with hndef
    set n' := toIcoDiv Real.two_pi_pos 0 φ with hn'def
    have hθ := sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos 0 θ
    have hφ := sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos 0 φ
    simp only [← hndef, ← hn'def, zero_add, zsmul_eq_mul] at hθ hφ
    have hlt : F (θ + (-n : ℤ) * (2 * π), φ + (-n' : ℤ) * (2 * π)) < η := by
      simp only [F, h.data.c_add_int]
      exact max_lt h0 h1
    have hnot : ((θ + (-n : ℤ) * (2 * π), φ + (-n' : ℤ) * (2 * π)) : ℝ × ℝ) ∉ S :=
      fun hS' => not_le.2 hlt (hb _ hS')
    simp only [S, mem_inter_iff, mem_prod, mem_ofPred_eq, not_and, not_forall, not_or, not_le,
      Int.cast_neg, neg_mul, ← sub_eq_add_neg] at hnot
    obtain ⟨θ', φ', e0, e1, l0, l1⟩ := hnot ⟨Ico_subset_Icc_self hθ, Ico_subset_Icc_self hφ⟩
    refine ⟨θ' + n * (2 * π), φ' + n' * (2 * π), ?_, ?_, ?_, ?_⟩
    · rwa [← sub_sub, sub_right_comm]
    · rwa [← sub_sub, sub_right_comm]
    · rwa [h.data.c_add_int, h.data.c_add_int]
    · rwa [h.data.c_add_int, h.data.c_add_int]
  choose η hη hb using hone
  have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ z ∈ Finset.range (2 * g) ×ˢ Finset.range (2 * g),
      e ≤ η z.1 z.2 :=
    (Finset.eventually_all _).2 fun z _ =>
      nhdsWithin_le_nhds (Iic_mem_nhds (hη z.1 z.2))
  obtain ⟨e, he, hep⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨e, hep, fun k hk j hj θ φ h0 h1 => hb k j θ φ
    (h0.trans_le (he (k, j) (Finset.mem_product.2 ⟨Finset.mem_range.2 hk, Finset.mem_range.2 hj⟩)))
    (h1.trans_le (he (k, j) (Finset.mem_product.2 ⟨Finset.mem_range.2 hk,
      Finset.mem_range.2 hj⟩)))⟩

end IsRectilinear

end Knot.SpineModel

end
