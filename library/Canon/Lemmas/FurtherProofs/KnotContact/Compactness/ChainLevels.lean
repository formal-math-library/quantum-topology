/-
Chains of three limit discs are limits at all points.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ChainConvergence
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ChainDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ScaledTargets

/-!
# Chains of limit discs

If a cluster of discs converges to a chain of three limit discs, the discs converge to this chain at
all points.

## Main results

* `KnotContact.Compactness.LimitDisc.IsChain.exists_chainLimit`: the chain is a limit at all points.
-/

open Filter Set Topology

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}

section

variable {κ : Type} {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p : ℕ → κ → ℝ}
  {e : κ → ι}

/-- The order of small ends in the coordinates of a limit disc. -/
theorem LimitDisc.monotone_coordinate [Preorder κ] (D : LimitDisc 𝒯 L R V T u x ρ c p)
    (hp : ∀ n, Monotone (p n)) (n : ℕ) : Monotone fun i => (p n i - D.shift n) / D.unit n :=
  fun _ _ hij => div_le_div_of_nonneg_right (sub_le_sub_right (hp n hij) _)
    (D.isDiscLimit.scale_pos n).1.le

/-- The small ends of a cluster converge to points in the same order. -/
theorem LimitDisc.monotone_point [Preorder κ] (D : LimitDisc 𝒯 L R V T u x ρ c p)
    (hp : ∀ n, Monotone (p n)) : Monotone D.point := fun i j hij =>
  le_of_tendsto_of_tendsto' (D.tendsto_point i) (D.tendsto_point j) fun n =>
    D.monotone_coordinate hp n hij

/-- The punctures of a limit disc are listed by the small ends that are left there, and by those at
which more is left. -/
theorem LimitDisc.isEndDisc_elim (D : LimitDisc 𝒯 L R V T u x ρ c p) {α β : Type*} {f : α → κ}
    {b : α → ℝ} {e' : α → ι} {y : β → ℝ} {g : β → ι} (hf : Function.Injective f)
    (hy : Function.Injective y) (hb : ∀ j, D.point (f j) = b j) (he : ∀ j, e (f j) = e' j)
    (hg : ∀ i, y i ∈ D.points ∧ D.chord (y i) = g i)
    (hfy : ∀ i, (∃ j, f j = i) ↔ ∀ b, D.point i ≠ y b)
    (hD : ∀ a ∈ D.points, (∀ b, a ≠ y b) → D.IsFree e a) :
    IsEndDisc D.target L R V (Sum.elim b y) c (Sum.elim e' g) D.map := by
  have hfree (j : α) := hD _ (D.mem_points (f j)) ((hfy _).1 ⟨j, rfl⟩)
  obtain rfl : (fun j => D.point (f j)) = b := funext hb
  refine ⟨Function.Injective.sumElim (fun i j hij => hf ?_) hy fun j => (hfy _).1 ⟨j, rfl⟩,
    D.points, D.chord, Set.Subset.antisymm ?_ fun a ha => ?_, ?_, D.isDiscLimit.hasCylinderEnds⟩
  · obtain ⟨k, hk, -⟩ := hfree i
    exact congrArg Subtype.val ((hk ⟨f i, rfl⟩).trans (hk ⟨f j, hij.symm⟩).symm)
  · rintro _ ⟨j | i, rfl⟩
    exacts [D.mem_points _, (hg i).1]
  · by_cases h : ∀ b, a ≠ y b
    · obtain ⟨i, -⟩ := hD a ha h
      obtain ⟨j, hj⟩ := (hfy i).2 fun b => by rw [i.2]; exact h b
      exact ⟨.inl j, (congrArg D.point hj).trans i.2⟩
    · push Not at h
      exact h.imp' .inr fun _ => Eq.symm
  · rintro (j | i)
    · obtain ⟨k, hk, hk'⟩ := hfree j
      exact (hk'.symm.trans (congrArg (fun i : {i // D.point i = D.point (f j)} => e i)
        (hk ⟨f j, rfl⟩).symm)).trans (he j)
    · exact (hg i).2

end

variable {T : ℕ → Target} {u : ℕ → ℂ → Phase} {k : ℕ} {a : ℕ → Fin k → ℝ} {c : ι}
  {e : Fin k → ι} {A : Set ι} {x ρ : ℕ → ℝ}

/-- **Chains of three discs.**  Discs whose clusters converge to a chain of three limit discs
converge to this chain at all points. -/
theorem LimitDisc.IsChain.exists_chainLimit (h : IsSetting 𝒯 L R V) (ha : ∀ n, StrictMono (a n))
    (hu : ∀ n, T n ∈ 𝒯 ∧ IsEndDisc (T n) L R V (a n) c e (u n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {i₀ : Fin k} (hlast : ∀ i, i ≤ i₀)
    {D : LimitDisc 𝒯 L R V (fun n => T (φ n)) (fun n => u (φ n)) x ρ c fun n => a (φ n)}
    (hD : D.IsChain A i₀ e) :
    ∃ s : ChainLimit 𝒯 L R V 2 T a u c e,
      0 < V.action (s.chord 0) ∧ V.action (s.chord 1) < 0 ∧ ∀ i, s.chord i ∉ A := by
  classical
  obtain ⟨h0, h1, h2, D₁, h3, h4, h5, D₂, h6⟩ := hD
  let lev : Fin k → Fin 3 := fun j => if hj : D.point j = D.point i₀ then
    if D₁.point ⟨j, hj⟩ = D₁.point ⟨i₀, rfl⟩ then 2 else 1 else 0
  let b : Fin k → ℝ := fun j => if hj : D.point j = D.point i₀ then
    if hj' : D₁.point ⟨j, hj⟩ = D₁.point ⟨i₀, rfl⟩ then D₂.point ⟨⟨j, hj⟩, hj'⟩
      else D₁.point ⟨j, hj⟩ else D.point j
  let y : Fin 2 → ℝ := ![D.point i₀, D₁.point ⟨i₀, rfl⟩]
  let g : Fin 2 → ι := ![D.chord (D.point i₀), D₁.chord (D₁.point ⟨i₀, rfl⟩)]
  have hm0 : Monotone D.point := D.monotone_point fun n => (ha _).monotone
  have hm1 : Monotone D₁.point := D₁.monotone_point fun n i j hij =>
    D.monotone_coordinate (fun n => (ha (φ n)).monotone) n hij
  have hm2 : Monotone D₂.point := D₂.monotone_point fun n i j hij =>
    D₁.monotone_coordinate (fun n i j hij =>
      D.monotone_coordinate (fun n => (ha (φ n)).monotone) n hij) n hij
  have hl0 : ∀ j, lev j = 0 ↔ D.point j ≠ D.point i₀ := fun j => by
    simp only [lev]
    split_ifs <;> simp_all
  have hl1 : ∀ j, lev j = 1 ↔
      ∃ hj : D.point j = D.point i₀, D₁.point ⟨j, hj⟩ ≠ D₁.point ⟨i₀, rfl⟩ := fun j => by
    simp only [lev]
    split_ifs <;> simp_all
  have hl2 : ∀ j, lev j = 2 ↔
      ∃ hj : D.point j = D.point i₀, D₁.point ⟨j, hj⟩ = D₁.point ⟨i₀, rfl⟩ := fun j => by
    simp only [lev]
    split_ifs <;> simp_all
  have hb0 : ∀ j, D.point j ≠ D.point i₀ → D.point j = b j := fun j hj => by simp [b, hj]
  have hb1 : ∀ j (hj : D.point j = D.point i₀), D₁.point ⟨j, hj⟩ ≠ D₁.point ⟨i₀, rfl⟩ →
      D₁.point ⟨j, hj⟩ = b j := fun j hj hj' => by simp [b, hj, hj']
  have hb2 : ∀ j (hj : D.point j = D.point i₀) (hj' : D₁.point ⟨j, hj⟩ = D₁.point ⟨i₀, rfl⟩),
      D₂.point ⟨⟨j, hj⟩, hj'⟩ = b j := fun j hj hj' => by simp [b, hj, hj']
  have key : ∀ i j, i ≤ j → lev i ≤ lev j ∧ (lev i = lev j → b i ≤ b j) := by
    intro i j hij
    by_cases hi : D.point i = D.point i₀
    · have hj : D.point j = D.point i₀ := (hm0 (hlast j)).antisymm (hi.ge.trans (hm0 hij))
      have h7 : D₁.point ⟨i, hi⟩ ≤ D₁.point ⟨j, hj⟩ := hm1 hij
      by_cases hi' : D₁.point ⟨i, hi⟩ = D₁.point ⟨i₀, rfl⟩
      · have hj' : D₁.point ⟨j, hj⟩ = D₁.point ⟨i₀, rfl⟩ :=
          (hm1 (hlast j)).antisymm (hi'.ge.trans h7)
        rw [(hl2 i).2 ⟨hi, hi'⟩, (hl2 j).2 ⟨hj, hj'⟩, ← hb2 i hi hi', ← hb2 j hj hj']
        exact ⟨le_rfl, fun _ => hm2 hij⟩
      · have hli := (hl1 i).2 ⟨hi, hi'⟩
        by_cases hj' : D₁.point ⟨j, hj⟩ = D₁.point ⟨i₀, rfl⟩
        · rw [hli, (hl2 j).2 ⟨hj, hj'⟩]
          exact ⟨by decide, fun h => absurd h (by decide)⟩
        · rw [hli, (hl1 j).2 ⟨hj, hj'⟩, ← hb1 i hi hi', ← hb1 j hj hj']
          exact ⟨le_rfl, fun _ => h7⟩
    · have hli := (hl0 i).2 hi
      rw [hli, ← hb0 i hi]
      refine ⟨Fin.zero_le _, fun h => ?_⟩
      rw [← hb0 j ((hl0 j).1 h.symm)]
      exact hm0 hij
  have hw : ∀ l, (![D.target, D₁.target, D₂.target] : Fin 3 → Target) l ∈ 𝒯 ∧
      IsEndDisc ((![D.target, D₁.target, D₂.target] : Fin 3 → Target) l) L R V
      (Sum.elim (fun j : {j // lev j = l} => b j) fun i : {i : Fin 2 // i.castSucc = l} => y i)
      ((Fin.cons c g : Fin 3 → ι) l)
      (Sum.elim (fun j : {j // lev j = l} => e j) fun i : {i : Fin 2 // i.castSucc = l} => g i)
      ((![D.map, D₁.map, D₂.map] : Fin 3 → ℂ → Phase) l) := by
    intro l
    have hy : Function.Injective fun i : {i : Fin 2 // i.castSucc = l} => y i := fun i j _ =>
      Subtype.ext (Fin.castSucc_injective _ (i.2.trans j.2.symm))
    match l with
    | 0 =>
      refine ⟨D.mem_target, D.isEndDisc_elim (e := e) (f := Subtype.val) Subtype.val_injective hy
        (fun j => hb0 _ ((hl0 j).1 j.2)) (fun _ => rfl) ?_ (fun i => ?_) ?_⟩
      · simp [g, y, D.mem_points]
      · simp [y, hl0]
      · simpa [y] using h0
    | 1 =>
      refine ⟨D₁.mem_target, D₁.isEndDisc_elim (e := fun i : {i // D.point i = D.point i₀} => e i)
        (f := fun j : {j // lev j = 1} => ⟨j, ((hl1 j).1 j.2).fst⟩)
        (fun i j hij => Subtype.ext (congrArg (fun i => i.1) hij))
        hy (fun j => hb1 _ _ ((hl1 j).1 j.2).snd) (fun _ => rfl) ?_ (fun i => ?_) ?_⟩
      · simp [g, y, D₁.mem_points]
      · obtain ⟨i, hi⟩ := i
        simp [y, hl1, hi]
      · simpa [y] using h3
    | 2 =>
      refine ⟨D₂.mem_target, D₂.isEndDisc_elim (e := fun i :
          {i : {i // D.point i = D.point i₀} // D₁.point i = D₁.point ⟨i₀, rfl⟩} => e i)
        (f := fun j : {j // lev j = 2} => ⟨⟨j.1, ((hl2 j).1 j.2).fst⟩, ((hl2 j).1 j.2).snd⟩)
        (fun i j hij => Subtype.ext (congrArg (fun i => i.1.1) hij))
        hy (fun j => hb2 _ _ ((hl2 j).1 j.2).snd) (fun _ => rfl) ?_ (fun i => ?_) ?_⟩
      · simp [g, y]
      · obtain ⟨⟨i, hi⟩, hi'⟩ := i
        simp [y, hl2, hi, hi']
      · simpa [y] using h6
  let q : ℕ → Fin 3 → ℝ := fun n => ![D.shift n, D.shift n + D.unit n * D₁.shift n,
    D.shift n + D.unit n * (D₁.shift n + D₁.unit n * D₂.shift n)]
  let t : ℕ → Fin 3 → ℝ := fun n => ![D.unit n, D.unit n * D₁.unit n,
    D.unit n * (D₁.unit n * D₂.unit n)]
  let s : ℕ → Fin 3 → ℝ := fun n => ![D.factor n, D₁.factor n * D.factor n,
    D₂.factor n * (D₁.factor n * D.factor n)]
  have hT : ∀ l, TendstoTarget (fun n => (T (φ n)).scale (s n l)⁻¹)
      ((![D.target, D₁.target, D₂.target] : Fin 3 → Target) l) := by
    intro l
    match l with
    | 0 => exact D.isDiscLimit.tendsto_target
    | 1 =>
      simpa [s, Target.scale_scale, mul_comm] using D₁.isDiscLimit.tendsto_target
    | 2 =>
      simpa [s, Target.scale_scale, mul_comm, mul_left_comm] using D₂.isDiscLimit.tendsto_target
  have hconv : ∀ l, TendstoLocallyUniformlyOn
      (fun n z => scaleFibre (s n l) (u (φ n) (q n l + t n l * z)))
      ((![D.map, D₁.map, D₂.map] : Fin 3 → ℂ → Phase) l) atTop {z | 0 < z.im} := by
    intro l
    match l with
    | 0 => exact D.tendstoLocallyUniformlyOn
    | 1 => simpa [s, q, t, scaleFibre_scaleFibre, mul_add, mul_assoc, add_assoc] using
        D₁.tendstoLocallyUniformlyOn
    | 2 => simpa [s, q, t, scaleFibre_scaleFibre, mul_add, mul_assoc, add_assoc] using
        D₂.tendstoLocallyUniformlyOn
  have hpos : ∀ n l, 0 < t n l ∧ 0 < s n l := fun n l => by
    have h7 := D.isDiscLimit.scale_pos n
    have h8 := D₁.isDiscLimit.scale_pos n
    have h9 := D₂.isDiscLimit.scale_pos n
    match l with
    | 0 => exact h7
    | 1 => exact ⟨mul_pos h7.1 h8.1, mul_pos h8.2 h7.2⟩
    | 2 => exact ⟨mul_pos h7.1 (mul_pos h8.1 h9.1), mul_pos h9.2 (mul_pos h8.2 h7.2)⟩
  have hq1 := D₁.tendsto_shift D.isDiscLimit.tendsto_radius
  have hq2 := D₂.tendsto_shift D₁.isDiscLimit.tendsto_radius
  have hD0 : ∀ n, D.unit n ≠ 0 := fun n => (D.isDiscLimit.scale_pos n).1.ne'
  have hD1 : ∀ n, D₁.unit n ≠ 0 := fun n => (D₁.isDiscLimit.scale_pos n).1.ne'
  have hq : ∀ l : Fin 2, Tendsto (fun n => (q n l.succ - q n l.castSucc) / t n l.castSucc) atTop
      (𝓝 (y l)) := by
    refine Fin.forall_fin_two.2 ⟨hq1.1.congr fun n => ?_, hq2.1.congr fun n => ?_⟩
    · show _ = (D.shift n + D.unit n * D₁.shift n - D.shift n) / D.unit n
      field_simp [hD0 n]
      ring
    · show _ = (D.shift n + D.unit n * (D₁.shift n + D₁.unit n * D₂.shift n) -
        (D.shift n + D.unit n * D₁.shift n)) / (D.unit n * D₁.unit n)
      field_simp [hD0 n, hD1 n]
      ring
  have ht : ∀ l : Fin 2, Tendsto (fun n => t n l.succ / t n l.castSucc) atTop (𝓝 0) := by
    refine Fin.forall_fin_two.2 ⟨hq1.2.congr fun n => ?_, hq2.2.congr fun n => ?_⟩
    · exact (mul_div_cancel_left₀ _ (hD0 n)).symm
    · show _ = D.unit n * (D₁.unit n * D₂.unit n) / (D.unit n * D₁.unit n)
      field_simp [hD0 n, hD1 n]
  have hlt : ∀ i j, lev j = i.castSucc → b j < y i := by
    refine Fin.forall_fin_two.2 ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hj := (hl0 j).1 hj
      rw [← hb0 j hj]
      exact (hm0 (hlast j)).lt_of_ne hj
    · obtain ⟨hj, hj'⟩ := (hl1 j).1 hj
      rw [← hb1 j hj hj']
      exact (hm1 (hlast j)).lt_of_ne hj'
  obtain ⟨r, hr⟩ := h.exists_tendstoChain (fun n => hu (φ n)) hw hT hlt
    (fun n i j hij => (ha (φ n)).lt_iff_lt.2 <| lt_of_not_ge fun hji => hij.elim
      (key j i hji).1.not_gt fun h => ((key j i hji).2 h.1.symm).not_gt h.2) hpos hq ht hconv
  exact ⟨⟨φ, hφ, lev, fun i j hij => (key i j hij).1, b, y, hlt, g,
    ![D.target, D₁.target, D₂.target], fun l => (hw l).1, ![D.map, D₁.map, D₂.map],
    fun l => (hw l).2, q, t, s, r, hT, hr⟩, h1, h4, Fin.forall_fin_two.2 ⟨h2, h5⟩⟩

end KnotContact.Compactness
