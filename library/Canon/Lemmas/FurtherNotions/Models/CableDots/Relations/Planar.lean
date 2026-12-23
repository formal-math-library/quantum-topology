/-
Plane pictures of levels and places, their maps and their regular homotopies.
-/
import Canon.Lemmas.FurtherNotions.Models.CableDots.Strip.Homotopy
import Canon.Lemmas.FurtherNotions.Models.Shapes.BornShift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Plane pictures

A plane picture of depth `d` is made of curves in `[0, d] × ℝ`, level and place, which join the
parallels of two cables.  The level `x` stands for the radius `2 ^ (x - d)`, so pictures put one
above the other are moved in the level only.  A picture has a map, which is unchanged by regular
homotopies that rest near the ends and by changes of the parameters.

## Main definitions and results

* `FoamCat.KirbyColour.IsPlanarPath`, `FoamCat.KirbyColour.IsPlanar`: paths and pictures.
* `FoamCat.KirbyColour.IsPlanar.map`: the map of a picture.
* `FoamCat.KirbyColour.PlanarHomotopic`: regular homotopy, `PlanarHomotopic.linear` the straight
  one.
* `FoamCat.KirbyColour.PlanarHomotopic.map_eq`: homotopic pictures have equal maps.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function Filter
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m m' : Fin n → ℕ}
  {κ : Type} {comp : κ → Fin n} {d : ℝ}

/-- The radius of the level `x` in a picture of depth `d`. -/
def levelRadius (d x : ℝ) : ℝ := Real.exp ((x - d) * Real.log 2)

theorem levelRadius_pos (d x : ℝ) : 0 < levelRadius d x := Real.exp_pos _

theorem levelRadius_self (d : ℝ) : levelRadius d d = 1 := by simp [levelRadius]

theorem levelRadius_strictMono (d : ℝ) : StrictMono (levelRadius d) := fun _ _ h =>
  Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right (by linarith) (Real.log_pos (by norm_num)))

theorem levelRadius_zero_mem (hd : 0 < d) : levelRadius d 0 ∈ Ioo (0 : ℝ) 1 :=
  ⟨levelRadius_pos d 0, levelRadius_self d ▸ levelRadius_strictMono d hd⟩

/-- The speed of the radius along the levels. -/
theorem hasDerivAt_levelRadius (d x : ℝ) :
    HasDerivAt (levelRadius d) (levelRadius d x * Real.log 2) x := by
  have h := (((hasDerivAt_id x).sub_const d).mul_const (Real.log 2)).exp
  rw [one_mul] at h
  exact h

/-- A curve of levels and places as a curve of radii and places. -/
def radialCurve (d : ℝ) (c : ℝ → ℝ × ℝ) (u : ℝ) : ℝ × ℝ := (levelRadius d (c u).1, (c u).2)

theorem contDiff_radialCurve {c : ℝ → ℝ × ℝ} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (radialCurve d c) :=
  (((hc.fst.sub contDiff_const).mul contDiff_const).exp).prodMk hc.snd

theorem deriv_radialCurve {c : ℝ → ℝ × ℝ} (hc : Differentiable ℝ c) (u : ℝ) :
    deriv (radialCurve d c) u =
      (levelRadius d (c u).1 * Real.log 2 * (deriv c u).1, (deriv c u).2) := by
  have h1 : HasDerivAt (fun v => (c v).1) (deriv c u).1 u :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := c u)).comp_hasDerivAt u (hc u).hasDerivAt
  have h2 : HasDerivAt (fun v => (c v).2) (deriv c u).2 u :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := c u)).comp_hasDerivAt u (hc u).hasDerivAt
  exact (((hasDerivAt_levelRadius d _).comp u h1).prodMk h2).deriv

/-- **A plane path** of depth `d` from the parallels `m` at the level `0` to the parallels `m'` at
the level `d`: immersed curves over the unit interval which join the places of the parallels,
each run with its direction. -/
structure IsPlanarPath (d : ℝ) (m m' : Fin n → ℕ) (comp : κ → Fin n) (c : κ → ℝ → ℝ × ℝ) :
    Prop where
  /-- The curves are smooth. -/
  contDiff : ∀ α, ContDiff ℝ ∞ (c α)
  /-- They stay between the levels. -/
  mem_Icc : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, (c α u).1 ∈ Icc 0 d
  /-- Their inner points are strictly between them. -/
  mem_Ioo : ∀ α, ∀ u ∈ Ioo (0 : ℝ) 1, (c α u).1 ∈ Ioo 0 d
  /-- They are immersed. -/
  deriv_ne_zero : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, deriv (c α) u ≠ 0
  /-- The ends are parallels, run with the growing level. -/
  exists_end : ∀ α, ∀ u : ℝ, u = 0 ∨ u = 1 →
    (∃ a : Parallel m, comp α = a.1 ∧ c α u = (0, copyRadius a.2) ∧
      0 < parallelSign a.2 * (deriv (c α) u).1) ∨
    ∃ a : Parallel m', comp α = a.1 ∧ c α u = (d, copyRadius a.2) ∧
      0 < parallelSign a.2 * (deriv (c α) u).1
  /-- Every parallel below is an end. -/
  exists_inner : ∀ a : Parallel m, ∃ α, ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ comp α = a.1 ∧
    c α u = (0, copyRadius a.2)
  /-- Every parallel above is an end. -/
  exists_outer : ∀ a : Parallel m', ∃ α, ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ comp α = a.1 ∧
    c α u = (d, copyRadius a.2)

/-- A plane path is **a plane picture** if it is embedded over each component. -/
structure IsPlanar (d : ℝ) (m m' : Fin n → ℕ) (comp : κ → Fin n) (c : κ → ℝ → ℝ × ℝ) : Prop
    extends IsPlanarPath d m m' comp c where
  /-- The curves of one component are embedded and disjoint. -/
  injective : ∀ α β, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, comp α = comp β →
    c α u = c β v → α = β ∧ u = v

variable {c c' c'' : κ → ℝ → ℝ × ℝ}

/-- A plane path is a strip path. -/
theorem IsPlanarPath.isStripPath (h : IsPlanarPath d m m' comp c) :
    IsStripPath (levelRadius d 0) m m' comp fun α => radialCurve d (c α) := by
  have hd : ∀ α, Differentiable ℝ (c α) := fun α => (h.contDiff α).differentiable (by simp)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : ∀ α u (j : ℕ), 0 < parallelSign j * (deriv (c α) u).1 →
      0 < parallelSign j * (deriv (radialCurve d (c α)) u).1 := fun α u j hj => by
    rw [deriv_radialCurve (hd α)]
    have := mul_pos (mul_pos (levelRadius_pos d (c α u).1) hl) hj
    linarith [show parallelSign j * (levelRadius d (c α u).1 * Real.log 2 * (deriv (c α) u).1) =
      levelRadius d (c α u).1 * Real.log 2 * (parallelSign j * (deriv (c α) u).1) by ring]
  refine ⟨fun α => contDiff_radialCurve (h.contDiff α), fun α u hu => ⟨?_, ?_⟩,
    fun α u hu => ⟨?_, ?_⟩, fun α u hu h0 => ?_, fun α u hu => ?_, fun a => ?_, fun a => ?_⟩
  · exact (levelRadius_strictMono d).monotone (h.mem_Icc α u hu).1
  · exact levelRadius_self d ▸ (levelRadius_strictMono d).monotone (h.mem_Icc α u hu).2
  · exact levelRadius_strictMono d (h.mem_Ioo α u hu).1
  · exact levelRadius_self d ▸ levelRadius_strictMono d (h.mem_Ioo α u hu).2
  · rw [deriv_radialCurve (hd α), Prod.mk_eq_zero, mul_eq_zero, mul_eq_zero] at h0
    exact h.deriv_ne_zero α u hu (Prod.ext ((h0.1.resolve_left
      (not_or.2 ⟨(levelRadius_pos d _).ne', hl.ne'⟩))) h0.2)
  · rcases h.exists_end α u hu with ⟨a, ha, he, hj⟩ | ⟨a, ha, he, hj⟩
    · exact .inl ⟨a, ha, by simp [radialCurve, he], hs α u _ hj⟩
    · exact .inr ⟨a, ha, by simp [radialCurve, he, levelRadius_self], hs α u _ hj⟩
  · obtain ⟨α, u, hu, ha, he⟩ := h.exists_inner a
    exact ⟨α, u, hu, ha, by simp [radialCurve, he]⟩
  · obtain ⟨α, u, hu, ha, he⟩ := h.exists_outer a
    exact ⟨α, u, hu, ha, by simp [radialCurve, he, levelRadius_self]⟩

/-- A plane picture is a strip picture. -/
theorem IsPlanar.isStrip (h : IsPlanar d m m' comp c) :
    IsStrip (levelRadius d 0) m m' comp fun α => radialCurve d (c α) :=
  ⟨h.toIsPlanarPath.isStripPath, fun α β u hu v hv hc e => h.injective α β u hu v hv hc
    (Prod.ext ((levelRadius_strictMono d).injective (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2)⟩

/-- The shape of curves of levels and places. -/
def planarShape (d : ℝ) (comp : κ → Fin n) (c : κ → ℝ → ℝ × ℝ) : Lasagna.Shape n :=
  stripShape comp fun α => radialCurve d (c α)

theorem IsPlanar.exists_diagram [Finite κ] (T : Knot.Tube L) (h : IsPlanar d m m' comp c)
    (hd : 0 < d) :
    ∃ D : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m'),
      (∀ q, (D.ball ()).toFun q = levelRadius d 0 • q) ∧
        D.surface.HasShape T.toSphere (planarShape d comp c) := by
  cases nonempty_fintype κ
  exact h.isStrip.exists_diagram T (levelRadius_zero_mem hd)

variable {R : Type} [CommRing R] {N : ℕ} (A : Lasagna.Theory.{0} R N) (T : Knot.Tube L)

/-- **The map of a plane picture.** -/
def IsPlanar.map [Finite κ] (h : IsPlanar d m m' comp c) (hd : 0 < d) :
    (⨁ p, A.space (framedCable T m) p) →ₗ[R] ⨁ p, A.space (framedCable T m') p :=
  A.totalMap (h.exists_diagram T hd).choose

/-- Every diagram of a picture has its map. -/
theorem IsPlanar.map_eq [Finite κ] (h : IsPlanar d m m' comp c) (hd : 0 < d)
    (D : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m'))
    (hb : ∀ q, (D.ball ()).toFun q = levelRadius d 0 • q)
    (hD : D.surface.HasShape T.toSphere (planarShape d comp c)) :
    A.totalMap D = h.map A T hd :=
  A.totalMap_eq_of_hasShape _ D (h.exists_diagram T hd).choose_spec.1 hb
    (h.exists_diagram T hd).choose_spec.2 hD

/-- Pictures of equal shapes have equal maps. -/
theorem IsPlanar.map_congr [Finite κ] {κ' : Type} [Finite κ'] {comp' : κ' → Fin n}
    {e : κ' → ℝ → ℝ × ℝ} (h : IsPlanar d m m' comp c) (h' : IsPlanar d m m' comp' e) (hd : 0 < d)
    (hs : planarShape d comp' e = planarShape d comp c) : h'.map A T hd = h.map A T hd := by
  obtain ⟨hb, hD⟩ := (h'.exists_diagram T hd).choose_spec
  exact h.map_eq A T hd _ hb (hs ▸ hD)

/-- Two plane paths are **homotopic**: they are joined by plane paths which rest near the
ends. -/
def PlanarHomotopic (d : ℝ) (m m' : Fin n → ℕ) (comp : κ → Fin n) (c c' : κ → ℝ → ℝ × ℝ) : Prop :=
  ∃ (η : ℝ) (p : κ → ℝ → ℝ → ℝ × ℝ), 0 < η ∧
    (∀ α, ContDiff ℝ ∞ fun q : ℝ × ℝ => p α q.1 q.2) ∧
    (∀ s, IsPlanarPath d m m' comp fun α => p α s) ∧
    (∀ α, ∀ u ∈ Icc (0 : ℝ) 1, u ∉ Icc η (1 - η) → ∀ s s', p α s u = p α s' u) ∧
    (∀ α, ∀ s ≤ (0 : ℝ), p α s = c α) ∧ ∀ α, ∀ s ≥ (1 : ℝ), p α s = c' α

/-- Homotopy is symmetric. -/
theorem PlanarHomotopic.symm (h : PlanarHomotopic d m m' comp c c') :
    PlanarHomotopic d m m' comp c' c := by
  obtain ⟨η, p, hη, hp, hs, hf, h0, h1⟩ := h
  exact ⟨η, fun α s => p α (1 - s), hη,
    fun α => (hp α).comp (f := fun q : ℝ × ℝ => (1 - q.1, q.2))
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd),
    fun s => hs _, fun α u hu hu' s s' => hf α u hu hu' _ _,
    fun α s h => h1 α _ (by linarith), fun α s h => h0 α _ (by linarith)⟩

/-- Homotopy is transitive. -/
theorem PlanarHomotopic.trans (h : PlanarHomotopic d m m' comp c c')
    (h' : PlanarHomotopic d m m' comp c' c'') : PlanarHomotopic d m m' comp c c'' := by
  obtain ⟨η, p, hη, hp, hs, hf, h0, h1⟩ := h
  obtain ⟨η', q, hη', hq, hs', hf', h0', h1'⟩ := h'
  let P : κ → ℝ → ℝ → ℝ × ℝ := fun α s u => p α (2 * s) u + q α (2 * s - 1) u - c' α u
  have hl : ∀ α, ∀ s ≤ (1 / 2 : ℝ), P α s = p α (2 * s) := fun α s h => by
    funext u; simp [P, h0' α (2 * s - 1) (by linarith)]
  have hr : ∀ α, ∀ s ≥ (1 / 2 : ℝ), P α s = q α (2 * s - 1) := fun α s h => by
    funext u; simp [P, h1 α (2 * s) (by linarith)]
  refine ⟨min η η', P, lt_min hη hη', fun α => ?_, fun s => ?_, fun α u hu hu' s s' => ?_,
    fun α s h => by rw [hl α s (by linarith), h0 α _ (by linarith)],
    fun α s h => by rw [hr α s (by linarith), h1' α _ (by linarith)]⟩
  · have hc : ContDiff ℝ ∞ (c' α) := by
      rw [← h1 α 1 le_rfl]; exact (hp α).comp (contDiff_const.prodMk contDiff_id)
    exact (((hp α).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).add
      ((hq α).comp (((contDiff_const.mul contDiff_fst).sub contDiff_const).prodMk
        contDiff_snd))).sub (hc.comp contDiff_snd)
  · rcases le_total s (1 / 2) with h | h
    · rw [show (fun α => P α s) = fun α => p α (2 * s) from funext fun α => hl α s h]
      exact hs _
    · rw [show (fun α => P α s) = fun α => q α (2 * s - 1) from funext fun α => hr α s h]
      exact hs' _
  · have hu1 : u ∉ Icc η (1 - η) := fun h => hu'
      ⟨(min_le_left _ _).trans h.1, by linarith [h.2, min_le_left η η']⟩
    have hu2 : u ∉ Icc η' (1 - η') := fun h => hu'
      ⟨(min_le_right _ _).trans h.1, by linarith [h.2, min_le_right η η']⟩
    simp only [P, hf α u hu hu1 (2 * s) (2 * s'), hf' α u hu hu2 (2 * s - 1) (2 * s' - 1)]

/-- **The straight homotopy**: paths with equal curves near the ends are homotopic if nowhere the
velocity of one is a negative multiple of that of the other, or zero. -/
theorem PlanarHomotopic.linear (h : IsPlanarPath d m m' comp c)
    (h' : IsPlanarPath d m m' comp c') {η : ℝ} (hη : 0 < η)
    (heq : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, u ∉ Icc η (1 - η) → c α u = c' α u)
    (hne : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • deriv (c α) u + s • deriv (c' α) u ≠ 0) :
    PlanarHomotopic d m m' comp c c' := by
  let S : ℝ → ℝ := Real.smoothTransition
  have hS : ∀ s, S s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let p : κ → ℝ → ℝ → ℝ × ℝ := fun α s u => (1 - S s) • c α u + S s • c' α u
  have hd : ∀ α s u, deriv (p α s) u = (1 - S s) • deriv (c α) u + S s • deriv (c' α) u :=
    fun α s u => ((((h.contDiff α).differentiable (by simp) u).hasDerivAt.const_smul (1 - S s)).add
      (((h'.contDiff α).differentiable (by simp) u).hasDerivAt.const_smul (S s))).deriv
  have he : ∀ α, ∀ u : ℝ, u = 0 ∨ u = 1 → c α u = c' α u := fun α u hu => by
    refine heq α u (by rcases hu with rfl | rfl <;> simp) fun hu' => ?_
    rcases hu with rfl | rfl <;> linarith [hu'.1, hu'.2]
  have hval : ∀ α s, ∀ u : ℝ, u = 0 ∨ u = 1 → p α s u = c α u := fun α s u hu => by
    simp only [p, ← he α u hu, ← add_smul, sub_add_cancel, one_smul]
  have hcomb : ∀ {a b : ℝ} (s : ℝ), 0 < a → 0 < b → 0 < (1 - S s) * a + S s * b :=
    fun {a b} s ha hb => by
      rcases (hS s).2.lt_or_eq with h1 | h1
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) ha) (mul_nonneg (hS s).1 hb.le)
      · simpa [h1] using hb
  refine ⟨η, p, hη, fun α => ?_, fun s => ?_, fun α u hu hu' s s' => ?_,
    fun α s hs => ?_, fun α s hs => ?_⟩
  · exact ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
      ((h.contDiff α).comp contDiff_snd)).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
        ((h'.contDiff α).comp contDiff_snd))
  · refine ⟨fun α => (((h.contDiff α).const_smul (1 - S s)).add ((h'.contDiff α).const_smul (S s))),
      fun α u hu => ?_, fun α u hu => ?_, fun α u hu => ?_, fun α u hu => ?_, fun a => ?_,
      fun a => ?_⟩
    · have h1 := h.mem_Icc α u hu
      have h2 := h'.mem_Icc α u hu
      simp only [p, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 (sub_nonneg.2 (hS s).2),
        mul_le_mul_of_nonneg_left h1.2 (sub_nonneg.2 (hS s).2),
        mul_le_mul_of_nonneg_left h2.1 (hS s).1, mul_le_mul_of_nonneg_left h2.2 (hS s).1]
    · have h1 := h.mem_Ioo α u hu
      have h2 := h'.mem_Ioo α u hu
      simp only [p, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      exact ⟨hcomb s h1.1 h2.1, by
        linarith [hcomb s (sub_pos.2 h1.2) (sub_pos.2 h2.2)]⟩
    · rw [hd]; exact hne α u hu _ (hS s)
    · rw [hd, hval α s u hu]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have hsep : ∀ {a b : Fin n → ℕ} (x : Parallel a) (y : Parallel b),
          comp α = x.1 → comp α = y.1 → copyRadius x.2 = copyRadius y.2 →
          parallelSign x.2 = parallelSign y.2 := fun x y _ _ e => by
        rw [Lasagna.Strand.copyRadius_injective e]
      rcases h.exists_end α u hu with ⟨a, ha, e1, s1⟩ | ⟨a, ha, e1, s1⟩ <;>
        rcases h'.exists_end α u hu with ⟨b, hb, e2, s2⟩ | ⟨b, hb, e2, s2⟩ <;>
        obtain ⟨hl, hp⟩ := Prod.mk.inj (e1.symm.trans ((he α u hu).trans e2))
      · refine .inl ⟨a, ha, e1, ?_⟩
        rw [← hsep a b ha hb hp] at s2
        nlinarith [hcomb s s1 s2]
      · refine .inl ⟨a, ha, e1, ?_⟩
        rw [← hsep a b ha hb hp] at s2
        nlinarith [hcomb s s1 s2]
      · refine .inr ⟨a, ha, e1, ?_⟩
        rw [← hsep a b ha hb hp] at s2
        nlinarith [hcomb s s1 s2]
      · refine .inr ⟨a, ha, e1, ?_⟩
        rw [← hsep a b ha hb hp] at s2
        nlinarith [hcomb s s1 s2]
    · obtain ⟨α, u, hu, ha, e⟩ := h.exists_inner a
      exact ⟨α, u, hu, ha, (hval α s u hu).trans e⟩
    · obtain ⟨α, u, hu, ha, e⟩ := h.exists_outer a
      exact ⟨α, u, hu, ha, (hval α s u hu).trans e⟩
  · simp only [p, heq α u hu hu', ← add_smul, sub_add_cancel]
  · funext u; simp [p, S, Real.smoothTransition.zero_of_nonpos hs]
  · funext u; simp [p, S, Real.smoothTransition.one_of_one_le hs]

/-- Moving points stay away from the ends that rest. -/
theorem exists_rest_separation [Finite κ] {p : κ → ℝ → ℝ → ℝ × ℝ} {η : ℝ}
    (hη : 0 < η) (hp : ∀ α, ContDiff ℝ ∞ fun q : ℝ × ℝ => p α q.1 q.2)
    (hpath : ∀ s, IsPlanarPath d m m' comp fun α => p α s)
    (hfix : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, u ∉ Icc η (1 - η) → ∀ s s', p α s u = p α s' u) :
    ∃ η' ∈ Ioc 0 η, ∀ α β, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc η (1 - η), ∀ v ∈ Icc (0 : ℝ) 1,
      v ∉ Icc η' (1 - η') → p α s u ≠ p β s v := by
  have hcont : ∀ α, Continuous fun q : ℝ × ℝ => (p α q.1 q.2).1 := fun α =>
    continuous_fst.comp (hp α).continuous
  have hK : IsCompact (⋃ α, (fun q : ℝ × ℝ => (p α q.1 q.2).1) '' (Icc 0 1 ×ˢ Icc η (1 - η))) :=
    isCompact_iUnion fun α => (isCompact_Icc.prod isCompact_Icc).image (hcont α)
  set K := ⋃ α, (fun q : ℝ × ℝ => (p α q.1 q.2).1) '' (Icc 0 1 ×ˢ Icc η (1 - η))
  have hnot : ∀ β, ∀ e : ℝ, e = 0 ∨ e = 1 → (p β 0 e).1 ∉ K := by
    intro β e he hm
    obtain ⟨α, ⟨s, u⟩, ⟨-, hu⟩, eq⟩ := mem_iUnion.1 hm
    have h := (hpath s).mem_Ioo α u ⟨hη.trans_le hu.1, by linarith [hu.2]⟩
    rcases (hpath 0).exists_end β e he with ⟨a, -, e', -⟩ | ⟨a, -, e', -⟩ <;>
      rw [e'] at eq <;> simp only at eq <;> linarith [h.1, h.2]
  have hev : ∀ β, ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ᶠ v in 𝓝 e, (p β 0 v).1 ∉ K := fun β e he =>
    ((hcont β).comp (Continuous.prodMk continuous_const continuous_id)).continuousAt.eventually
      (hK.isClosed.isOpen_compl.mem_nhds (hnot β e he))
  obtain ⟨δ, hδ, h0⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun β => hev β 0 (.inl rfl))
  obtain ⟨δ', hδ', h1⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_all.2 fun β => hev β 1 (.inr rfl))
  refine ⟨min η (min δ δ'), ⟨lt_min hη (lt_min hδ hδ'), min_le_left _ _⟩, ?_⟩
  intro α β s hs u hu v hv hv' e
  have hle : min η (min δ δ') ≤ η ∧ min η (min δ δ') ≤ δ ∧ min η (min δ δ') ≤ δ' :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hk : (p β 0 v).1 ∉ K := by
    rcases not_and_or.1 hv' with h | h <;> rw [not_le] at h
    · exact h0 (by rw [Real.dist_0_eq_abs, abs_of_nonneg hv.1]; linarith) β
    · exact h1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.2]) β
  refine hk ?_
  rw [hfix β v hv (fun h => hv' ⟨by linarith [h.1], by linarith [h.2]⟩) 0 s, ← e]
  exact mem_iUnion.2 ⟨α, (s, u), ⟨hs, hu⟩, rfl⟩

/-- **Homotopic pictures have equal maps.** -/
theorem PlanarHomotopic.map_eq [Finite κ] (hh : PlanarHomotopic d m m' comp c c')
    (h : IsPlanar d m m' comp c) (h' : IsPlanar d m m' comp c') (hd : 0 < d) :
    h'.map A T hd = h.map A T hd := by
  obtain ⟨η, p, hη, hp, hpath, hfix, h0, h1⟩ := hh
  obtain ⟨η', ⟨hη', hle⟩, hsep⟩ := exists_rest_separation hη hp hpath hfix
  have e0 : (fun α => p α 0) = c := funext fun α => h0 α 0 le_rfl
  have e1 : (fun α => p α 1) = c' := funext fun α => h1 α 1 le_rfl
  obtain ⟨hb, hD⟩ := (h.exists_diagram T hd).choose_spec
  obtain ⟨hb', hD'⟩ := (h'.exists_diagram T hd).choose_spec
  have hfix' : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, u ∉ Icc η' (1 - η') → ∀ s s', p α s u = p α s' u :=
    fun α u hu hu' => hfix α u hu fun h => hu' ⟨by linarith [h.1], by linarith [h.2]⟩
  refine totalMap_eq_of_homotopy A T (levelRadius_zero_mem hd) hη'
    (fun α s => radialCurve d (p α s)) (fun α => ?_) (fun s _ => (hpath s).isStripPath)
    (fun α u hu hu' s s' => by simp only [radialCurve, hfix' α u hu hu' s s'])
    (fun α β s hs u hu v hv hv' hc e => ?_)
    (e0.symm ▸ h).isStrip (e1.symm ▸ h').isStrip _ _ hb hb' ?_ ?_
  · exact (((hp α).fst.sub contDiff_const).mul contDiff_const).exp.prodMk (hp α).snd
  · have e' : p α s u = p β s v := Prod.ext
      ((levelRadius_strictMono d).injective (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2
    by_cases hu' : u ∈ Icc η (1 - η)
    · exact hsep α β s hs u hu' v hv hv' e'
    · have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hη'.le.trans hu.1, by linarith [hu.2]⟩
      rw [hfix α u hu01 hu' s 0, hfix' β v hv hv' s 0, h0 α 0 le_rfl, h0 β 0 le_rfl] at e'
      exact hv' ((h.injective α β u hu01 v hv hc e').2 ▸ hu)
  · simpa only [planarShape, h0 _ 0 le_rfl] using hD
  · simpa only [planarShape, h1 _ 1 le_rfl] using hD'

/-- A change of the parameter with the ends fixed. -/
structure IsParameterChange (φ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  deriv_pos : ∀ u, 0 < deriv φ u
  map_zero : φ 0 = 0
  map_one : φ 1 = 1

namespace IsParameterChange

variable {φ : ℝ → ℝ}

theorem strictMono (hφ : IsParameterChange φ) : StrictMono φ :=
  strictMono_of_deriv_pos hφ.deriv_pos

theorem mem_Icc (hφ : IsParameterChange φ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    φ u ∈ Icc (0 : ℝ) 1 :=
  ⟨hφ.map_zero ▸ hφ.strictMono.monotone hu.1, hφ.map_one ▸ hφ.strictMono.monotone hu.2⟩

theorem mem_Ioo (hφ : IsParameterChange φ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    φ u ∈ Ioo (0 : ℝ) 1 :=
  ⟨hφ.map_zero ▸ hφ.strictMono hu.1, hφ.map_one ▸ hφ.strictMono hu.2⟩

theorem exists_eq (hφ : IsParameterChange φ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ∃ u ∈ Icc (0 : ℝ) 1, φ u = v :=
  intermediate_value_Icc zero_le_one hφ.contDiff.continuous.continuousOn
    (by rwa [hφ.map_zero, hφ.map_one])

theorem eq_end (hφ : IsParameterChange φ) {u : ℝ} (hu : u = 0 ∨ u = 1) : φ u = u := by
  rcases hu with rfl | rfl
  exacts [hφ.map_zero, hφ.map_one]

end IsParameterChange

/-- The velocity of a changed curve. -/
theorem deriv_comp_parameter {φ : ℝ → ℝ} (hφ : IsParameterChange φ) {e : ℝ → ℝ × ℝ}
    (he : Differentiable ℝ e) (u : ℝ) :
    deriv (fun v => e (φ v)) u = deriv φ u • deriv e (φ u) :=
  ((he (φ u)).hasDerivAt.scomp u
    (hφ.contDiff.differentiable (by simp) u).hasDerivAt).deriv

/-- A picture with changed parameters is a picture. -/
theorem IsPlanar.comp_parameter (h : IsPlanar d m m' comp c) {φ : κ → ℝ → ℝ}
    (hφ : ∀ α, IsParameterChange (φ α)) :
    IsPlanar d m m' comp fun α u => c α (φ α u) := by
  have hd : ∀ α u, deriv (fun v => c α (φ α v)) u = deriv (φ α) u • deriv (c α) (φ α u) :=
    fun α u => deriv_comp_parameter (hφ α) ((h.contDiff α).differentiable (by simp)) u
  refine ⟨⟨fun α => (h.contDiff α).comp (hφ α).contDiff,
    fun α u hu => h.mem_Icc α _ ((hφ α).mem_Icc hu),
    fun α u hu => h.mem_Ioo α _ ((hφ α).mem_Ioo hu), fun α u hu => ?_, fun α u hu => ?_,
    fun a => ?_, fun a => ?_⟩, fun α β u hu v hv hc e => ?_⟩
  · rw [hd]
    exact smul_ne_zero ((hφ α).deriv_pos u).ne' (h.deriv_ne_zero α _ ((hφ α).mem_Icc hu))
  · have hs : ∀ j : ℕ, 0 < parallelSign j * (deriv (c α) u).1 →
        0 < parallelSign j * (deriv (fun v => c α (φ α v)) u).1 := fun j hj => by
      rw [hd, (hφ α).eq_end hu, Prod.smul_fst, smul_eq_mul, mul_left_comm]
      exact mul_pos ((hφ α).deriv_pos u) hj
    simp only [(hφ α).eq_end hu]
    rcases h.exists_end α u hu with ⟨a, ha, e, hj⟩ | ⟨a, ha, e, hj⟩
    exacts [.inl ⟨a, ha, e, hs _ hj⟩, .inr ⟨a, ha, e, hs _ hj⟩]
  · obtain ⟨α, u, hu, ha, e⟩ := h.exists_inner a
    exact ⟨α, u, hu, ha, by rw [(hφ α).eq_end hu, e]⟩
  · obtain ⟨α, u, hu, ha, e⟩ := h.exists_outer a
    exact ⟨α, u, hu, ha, by rw [(hφ α).eq_end hu, e]⟩
  · obtain ⟨rfl, e'⟩ := h.injective α β _ ((hφ α).mem_Icc hu) _ ((hφ β).mem_Icc hv) hc e
    exact ⟨rfl, (hφ α).strictMono.injective e'⟩

/-- Changed parameters give the same shape. -/
theorem planarShape_comp_parameter (hc : ∀ α, ContDiff ℝ ∞ (c α)) {φ : κ → ℝ → ℝ}
    (hφ : ∀ α, IsParameterChange (φ α)) :
    planarShape d comp (fun α u => c α (φ α u)) = planarShape d comp c := by
  have hd : ∀ α u, deriv (stripCurve (radialCurve d fun v => c α (φ α v)) 0) u =
      deriv (φ α) u • deriv (stripCurve (radialCurve d (c α)) 0) (φ α u) := fun α u =>
    (((contDiff_stripCurve (contDiff_radialCurve (hc α)) contDiff_const).differentiable
      (by simp) (φ α u)).hasDerivAt.scomp u
      ((hφ α).contDiff.differentiable (by simp) u).hasDerivAt).deriv
  ext q
  simp only [planarShape, stripShape, Lasagna.Shape.ofCurves, mem_ofPred_eq]
  constructor
  · rintro ⟨α, u, hu, a, ha, rfl⟩
    refine ⟨α, φ α u, (hφ α).mem_Icc hu, a * deriv (φ α) u, mul_pos ha ((hφ α).deriv_pos u), ?_⟩
    rw [hd, smul_smul]
    rfl
  · rintro ⟨α, v, hv, a, ha, rfl⟩
    obtain ⟨u, hu, rfl⟩ := (hφ α).exists_eq hv
    refine ⟨α, u, hu, a / deriv (φ α) u, div_pos ha ((hφ α).deriv_pos u), ?_⟩
    rw [hd, smul_smul, div_mul_cancel₀ a ((hφ α).deriv_pos u).ne']
    rfl

/-- **Changed parameters give the same map.** -/
theorem IsPlanar.map_comp_parameter [Finite κ] (h : IsPlanar d m m' comp c) {φ : κ → ℝ → ℝ}
    (hφ : ∀ α, IsParameterChange (φ α)) (hd : 0 < d) :
    (h.comp_parameter hφ).map A T hd = h.map A T hd :=
  h.map_congr A T _ hd (planarShape_comp_parameter h.contDiff hφ)

end FoamCat.KirbyColour

end
