/-
Places of a component where no other point of the picture lies over it.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.FingerDiagram

/-!
# Free angles

An angle of one component of a link is free if no other point of the component and no point of the
parallels at given places has the same projection.  Such angles are dense, and the points of a
narrow ribbon nearby are free too.

## Main definitions

* `FoamCat.KirbyColour.IsFreeAngle T i y θ`: the angle `θ` of the component `i` is free.
* `FoamCat.KirbyColour.IsClear T i y κ θ`: no other point is over the ribbon near the angle `θ`.

## Main results

* `FoamCat.KirbyColour.exists_isFreeAngle`: free angles are dense.
* `FoamCat.KirbyColour.IsFreeAngle.exists_isClear`: the ribbon near a free angle.
-/

open scoped Manifold Topology
open Diagram Set

noncomputable section

/-- The crossings of a plane diagram are countably many, also as pairs of angles. -/
theorem Diagram.PlaneDiagram.countable_isCrossingParam {n : ℕ} (D : PlaneDiagram n) (i j : Fin n) :
    {p : ℝ × ℝ | D.IsCrossingParam i j p.1 p.2}.Countable := by
  obtain ⟨S, hS, -, hred⟩ := D.exists_finite_isCrossingParam
  refine (countable_iUnion fun k : ℤ × ℤ => (hS.preimage (f := fun p : ℝ × ℝ =>
    ((i, p.1 - k.1 • (2 * Real.pi)), (j, p.2 - k.2 • (2 * Real.pi)))) ?_).countable).mono ?_
  · rintro p - q - h
    simpa [Prod.ext_iff] using h
  · intro p hp
    obtain ⟨k, k', h⟩ := hred i j p.1 p.2 hp
    exact mem_iUnion.2 ⟨(k, k'), h⟩

/-- The levels of the parallels in a ribbon. -/
theorem Knot.Tube.IsRibbon.abs_level_le {n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L} {ε ε₀ : ℝ}
    (hT : T.IsRibbon ε) (hε : 2 * ε ≤ ε₀) (x : ℝ) : |-(ε * Real.arctan x)| ≤ ε₀ := by
  rw [abs_neg, abs_mul, abs_of_pos hT.1, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hT.1.le) hε
  · linarith [Real.neg_pi_div_two_lt_arctan x, Real.pi_le_four]
  · linarith [Real.arctan_lt_pi_div_two x, Real.pi_le_four]

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m : Fin n → ℕ}

/-- The angle `θ` of the component `i` is **free** in the picture of the parallels at the places
`y`: no other point of the component and no point of the parallels has the same projection. -/
def IsFreeAngle (T : Knot.Tube L) (i : Fin n) (y : Parallel m → ℝ) (θ : ℝ) : Prop :=
  (∀ θ', vertProj (L i θ') = vertProj (L i θ) → L i θ' = L i θ) ∧
    ∀ (a : Parallel m) (θ' : ℝ), vertProj (T a.1 (θ', (y a : ℂ))) ≠ vertProj (L i θ)

/-- Over the ribbon of half width `κ` near the angle `θ₁` is no other point of it and no point of
the parallels. -/
def IsClear (T : Knot.Tube L) (i : Fin n) (y : Parallel m → ℝ) (κ θ₁ : ℝ) : Prop :=
  ∀ θ x : ℝ, |θ - θ₁| ≤ κ → |Real.arctan x| ≤ κ →
    (∀ (a : Parallel m) (θ' : ℝ),
      vertProj (T a.1 (θ', (y a : ℂ))) ≠ vertProj (T i (θ, (x : ℂ)))) ∧
    ∀ θ' x' : ℝ, |Real.arctan x'| ≤ κ →
      vertProj (T i (θ', (x' : ℂ))) = vertProj (T i (θ, (x : ℂ))) →
        T i (θ', (x' : ℂ)) = T i (θ, (x : ℂ))

theorem IsClear.mono {T : Knot.Tube L} {i : Fin n} {y : Parallel m → ℝ} {κ κ' θ₁ : ℝ}
    (h : IsClear T i y κ θ₁) (hκ : κ' ≤ κ) : IsClear T i y κ' θ₁ := fun θ x hθ hx =>
  (h θ x (hθ.trans hκ) (hx.trans hκ)).imp_right fun h θ' x' hx' => h θ' x' (hx'.trans hκ)

variable {D : PlaneDiagram n} (hD : D.IsProjectionOf L) {ε₀ δ ε : ℝ}
  (hg : IsFamilyGrid D (fun i t => L i t 2) ε₀ δ) {T : Knot.Tube L} (hT : T.IsRibbon ε)
  (hε : 2 * ε ≤ ε₀) {i : Fin n} {y : Parallel m → ℝ}
include hD hg hT hε

/-- **Free angles are dense.** -/
theorem exists_isFreeAngle (hy : ∀ l, y ⟨i, l⟩ ≠ 0) {a b : ℝ} (hab : a < b) :
    ∃ θ ∈ Ioo a b, IsFreeAngle T i y θ := by
  have hσ := hT.abs_level_le hε
  have h0 : |(0 : ℝ)| ≤ ε₀ := by simpa using hg.ε_pos.le
  choose q hq hq' using fun (a : Parallel m) (p : {p : ℝ × ℝ // D.IsCrossingParam a.1 i p.1 p.2}) =>
    hg.existsUnique _ _ _ _ p.2 _ _ (hσ (y a)) h0
  have hc : (Prod.fst '' {p : ℝ × ℝ | D.IsCrossingParam i i p.1 p.2} ∪
      ⋃ a : Parallel m, range fun p => (q a p).2).Countable := by
    refine ((D.countable_isCrossingParam i i).image _).union (countable_iUnion fun a => ?_)
    have : Countable {p : ℝ × ℝ // D.IsCrossingParam a.1 i p.1 p.2} :=
      (D.countable_isCrossingParam a.1 i).to_subtype
    exact countable_range _
  obtain ⟨θ, hθ, hθ'⟩ := (hc.dense_compl ℝ).exists_between hab
  rw [mem_compl_iff, mem_union, not_or] at hθ
  refine ⟨θ, hθ', fun θ' h => ?_, fun a θ' h => ?_⟩
  · by_contra hne
    refine hθ.1 ⟨(θ, θ'), ⟨?_, fun ⟨_, k, hk⟩ => hne ?_⟩, rfl⟩
    · rw [hD.1, hD.1, h]
    · rw [show θ = θ' + k • (2 * Real.pi) by rw [zsmul_eq_mul]; linarith,
        (L.periodic i).zsmul k θ']
  · rw [hT.vertProj_apply hD, ← hD.1, ← parallel_zero (D i)] at h
    rcases hg.complete _ _ _ _ _ _ (hσ _) h0 h with ⟨hl, ho, -⟩ | ⟨p, p', hp, h1, h2⟩
    · obtain ⟨j, l⟩ := a
      obtain rfl : j = i := ho
      exact hy l (by simpa [hT.1.ne'] using hl)
    · exact hθ.2 (mem_iUnion.2 ⟨a, ⟨(p, p'), hp⟩, congrArg Prod.snd
        (hq' a ⟨(p, p'), hp⟩ (θ', θ) ⟨h1, h2, h⟩).symm⟩)

/-- **The ribbon near a free angle** lies over no other point of the parallels and the ribbon. -/
theorem IsFreeAngle.exists_isClear {θ₁ : ℝ} (h : IsFreeAngle T i y θ₁) :
    ∃ κ > 0, IsClear T i y κ θ₁ := by
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  let F (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := parallel (D i) (-(ε * p.1)) p.2
  have hF : Continuous F := (contDiff_parallel (D.contDiff i)).continuous.comp
    (f := fun p : ℝ × ℝ => (-(ε * p.1), p.2)) (by fun_prop)
  have hTF (θ x : ℝ) : vertProj (T i (θ, (x : ℂ))) = F (Real.arctan x, θ) :=
    hT.vertProj_apply hD i θ x
  have hLF (θ : ℝ) : vertProj (L i θ) = F (0, θ) := by simp [F, parallel, hD.1]
  have hTp (j : Fin n) (z : ℂ) : Function.Periodic (fun u => T j (u, z)) (2 * Real.pi) :=
    fun u => T.periodic j u z
  have hmod (t : ℝ) : ∃ k : ℤ, t - k • (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) :=
    ⟨toIcoDiv hπ 0 t, by simpa using Ico_subset_Icc_self (toIcoMod_mem_Ico hπ 0 t)⟩
  -- the parallels keep away
  have h1 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, 0, θ₁), ∀ a : Parallel m, ∀ θ' ∈ Icc 0 (2 * Real.pi),
      vertProj (T a.1 (θ', (y a : ℂ))) ≠ F p.2 := by
    refine Filter.eventually_all.2 fun a => isCompact_Icc.eventually_forall_of_forall_eventually
      fun θ' _ => (ContinuousAt.ne_iff_eventually_ne ?_ ?_).1 ((h.2 a θ').trans_eq (hLF θ₁))
    · exact (contDiff_vertProj.continuous.comp ((hT.contDiff a.1).continuous.comp
        (by fun_prop : Continuous fun z : (ℝ × ℝ × ℝ) × ℝ => (z.2, (y a : ℂ))))).continuousAt
    · fun_prop
  -- the other points of the ribbon over it are near the angle
  have h2 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, 0, θ₁), ∀ θ' ∈ Icc 0 (2 * Real.pi),
      F (p.1, θ') = F p.2 → ∃ k : ℤ, |θ' - p.2.2 - k * (2 * Real.pi)| < δ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ' _ => ?_
    by_cases e : F (0, θ') = F (0, θ₁)
    · obtain ⟨-, k, hk⟩ := L.injective (h.1 θ' (by rw [hLF, hLF, e]))
      have hc : Continuous fun z : (ℝ × ℝ × ℝ) × ℝ => |z.2 - z.1.2.2 - k * (2 * Real.pi)| := by
        fun_prop
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (by simpa [hk] using hg.δ_pos))]
        with z hz _ using ⟨k, hz⟩
    · have := (ContinuousAt.ne_iff_eventually_ne (f := fun z : (ℝ × ℝ × ℝ) × ℝ => F (z.1.1, z.2))
        (g := fun z => F z.1.2) (x := ((0, 0, θ₁), θ')) (by fun_prop) (by fun_prop)).1 e
      filter_upwards [this] with z hz h' using absurd h' hz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  have hσ := hT.abs_level_le hε
  refine ⟨r / 2, half_pos hr, fun θ x hθ hx => ?_⟩
  have hmem {s : ℝ} (hs : |s| ≤ r / 2) : (s, Real.arctan x, θ) ∈ Metric.ball (0, 0, θ₁) r := by
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨fun a θ' e => ?_, fun θ' x' hx' e => ?_⟩
  · obtain ⟨k, hk⟩ := hmod θ'
    refine (hball _ (hmem hx)).1 a _ hk ?_
    rw [← hTF, ← e]
    exact congrArg vertProj ((hTp a.1 (y a)).sub_zsmul_eq k)
  · have e' : F (Real.arctan x', θ') = F (Real.arctan x, θ) := by rw [← hTF, ← hTF, e]
    obtain ⟨k, hk⟩ := hmod θ'
    obtain ⟨l, hl⟩ := (hball _ (hmem hx')).2 _ hk (by
      rw [← e', ← hTF, ← hTF]
      exact congrArg vertProj ((hTp i x').sub_zsmul_eq k))
    rcases hg.complete i i _ _ θ' θ (hσ x') (hσ x) e' with ⟨hs, -, j, hj⟩ | ⟨p, q, hpq, hp, hq⟩
    · have hxx : x' = x :=
        Real.arctan_injective (mul_left_cancel₀ hT.1.ne' (neg_injective hs))
      rw [hxx, show θ' = θ + j • (2 * Real.pi) by rw [zsmul_eq_mul]; linarith]
      exact (hTp i x).zsmul j θ
    · have hpq' : D.IsCrossingParam i i (p - (k + l) • (2 * Real.pi)) q := by
        refine ⟨((D.periodic i).sub_zsmul_eq (k + l)).trans hpq.1, fun ⟨h₁, j, hj⟩ => hpq.2
          ⟨h₁, j + (k + l), ?_⟩⟩
        push_cast [zsmul_eq_mul] at hj ⊢
        linarith
      have hsep := hg.separated _ _ _ _ _ _ _ hpq' hpq.symm fun h =>
        hpq'.2 ⟨rfl, 0, by rw [h, sub_self, Int.cast_zero, zero_mul]⟩
      refine absurd hsep (not_le.2 ?_)
      rw [zsmul_eq_mul] at hl ⊢
      push_cast
      rw [abs_lt] at hp hq hl ⊢
      constructor <;> linarith

end FoamCat.KirbyColour

end
