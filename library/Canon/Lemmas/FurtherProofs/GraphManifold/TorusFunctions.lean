/-
Functions on the torus with values in a line with an action of the lattice.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LocalHeights
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc

/-!
# Functions on the torus are joined

Functions on the plane that commute with an action of the lattice on the line, and increase in some
direction of the lattice, define foliations of the torus.  Two of them with a common value are
joined by functions of the same kind: an average of the first one along the direction of the second
one increases in both directions, and functions that increase in the same direction are joined by
moving the points in this direction.

## Main results

* `IsTorusFunction.exists_path`: functions that increase in the same direction are joined.
* `IsTorusFunction.exists_average`: a function that increases in both directions.
* `IsTorusFunction.exists_collar`: the foliation of the collar of the torus.
-/

open Topology Set MeasureTheory

noncomputable section

namespace FurtherProofs.GraphManifold

/-- A zero of strictly increasing functions depends continuously on the parameter. -/
theorem continuous_of_strictMono {X : Type*} [TopologicalSpace X] {Φ : X → ℝ → ℝ} {k : X → ℝ}
    (hΦ : ∀ t, Continuous fun x => Φ x t) (hm : ∀ x, StrictMono (Φ x)) (hk : ∀ x, Φ x (k x) = 0) :
    Continuous k := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [(hΦ a).continuousAt.eventually_lt continuousAt_const
      (((hm x) ha).trans_eq (hk x))] with y hy
    exact (hm y).lt_iff_lt.1 (hy.trans_eq (hk y).symm)
  · filter_upwards [continuousAt_const.eventually_lt (hΦ a).continuousAt
      ((hk x).symm.trans_lt ((hm x) ha))] with y hy
    exact (hm y).lt_iff_lt.1 ((hk y).trans_lt hy)

variable {ρ : Lattice →* (ℝ ≃o ℝ)} {v w : Fin 2 → ℤ} {f g : (Fin 2 → ℝ) → ℝ}

theorem IsTorusFunction.lt_apply (hf : IsTorusFunction ρ v f) (z : Fin 2 → ℝ) :
    f z < ρ (.ofAdd v) (f z) := by
  simpa [hf.map_add] using hf.strictMono z zero_lt_one

/-- A connected set that is carried to itself contains all values or none. -/
theorem IsTorusFunction.range_subset (hf : IsTorusFunction ρ v f) {S : Set ℝ} (hS : S.OrdConnected)
    (hρ : ρ (.ofAdd v) '' S = S) (h : (range f ∩ S).Nonempty) : range f ⊆ S := by
  have hr : (range f).OrdConnected := (isPreconnected_range hf.continuous).ordConnected
  obtain ⟨y, hy, hyS⟩ := h
  intro x hx
  by_contra hxS
  rcases le_total y x with hyx | hyx
  · have hb : ∀ s ∈ S, s ≤ x := fun s hs => le_of_not_ge fun h => hxS (hS.out hyS hs ⟨hyx, h⟩)
    obtain ⟨z, hz⟩ := hr.out hy hx ⟨le_csSup ⟨x, hb⟩ hyS, csSup_le ⟨y, hyS⟩ hb⟩
    refine (hf.lt_apply z).ne' ?_
    rw [hz, OrderIso.map_csSup' _ ⟨y, hyS⟩ ⟨x, hb⟩, hρ]
  · have hb : ∀ s ∈ S, x ≤ s := fun s hs => le_of_not_ge fun h => hxS (hS.out hs hyS ⟨h, hyx⟩)
    obtain ⟨z, hz⟩ := hr.out hx hy ⟨le_csInf ⟨y, hyS⟩ hb, csInf_le ⟨x, hb⟩ hyS⟩
    refine (hf.lt_apply z).ne' ?_
    rw [hz, OrderIso.map_csInf' _ ⟨y, hyS⟩ ⟨x, hb⟩, hρ]

theorem IsTorusFunction.image_range (hf : IsTorusFunction ρ v f) (n : Fin 2 → ℤ) :
    ρ (.ofAdd n) '' range f = range f := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨_, hf.map_add z n⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, ⟨z - fun i => (n i : ℝ), rfl⟩, by rw [← hf.map_add, sub_add_cancel]⟩

/-- From each point all values of another function are reached in the direction `v`. -/
theorem IsTorusFunction.exists_shift (hf : IsTorusFunction ρ v f) (hg : IsTorusFunction ρ w g)
    (h : (range f ∩ range g).Nonempty) (a c : Fin 2 → ℝ) :
    ∃ t : ℝ, f (a + t • fun i => (v i : ℝ)) = g c := by
  have hc : Continuous fun t : ℝ => f (a + t • fun i => (v i : ℝ)) :=
    hf.continuous.comp (by fun_prop)
  have hr : range g ⊆ range f := hg.range_subset (isPreconnected_range hf.continuous).ordConnected
    (hf.image_range w) (by rwa [inter_comm])
  refine hf.range_subset (S := range fun t : ℝ => f (a + t • fun i => (v i : ℝ)))
    (isPreconnected_range hc).ordConnected ?_ ⟨f a, ⟨a, rfl⟩, 0, by simp⟩ (hr ⟨c, rfl⟩)
  have hstep : ∀ t : ℝ, ρ (.ofAdd v) (f (a + t • fun i => (v i : ℝ))) =
      f (a + (t + 1) • fun i => (v i : ℝ)) := fun t => by
    rw [← hf.map_add, add_smul, one_smul, add_assoc]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t + 1, (hstep t).symm⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨t - 1, rfl⟩, by simp only [hstep, sub_add_cancel]⟩

/-- Functions that increase in the same direction are joined. -/
theorem IsTorusFunction.exists_path (hf : IsTorusFunction ρ v f) (hg : IsTorusFunction ρ v g)
    (h : (range f ∩ range g).Nonempty) :
    ∃ F : (Fin 2 → ℝ) × ℝ → ℝ, Continuous F ∧ (∀ z, F (z, 0) = f z) ∧ (∀ z, F (z, 1) = g z) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, IsTorusFunction ρ v fun z => F (z, r) := by
  choose k hk using fun z => hf.exists_shift hg h z z
  set V : Fin 2 → ℝ := fun i => (v i : ℝ)
  have hkc : Continuous k := by
    refine continuous_of_strictMono (Φ := fun z t => f (z + t • V) - g z)
      (fun t => (hf.continuous.comp (by fun_prop)).sub hg.continuous)
      (fun z => (hf.strictMono z).add_const _) fun z => sub_eq_zero.2 (hk z)
  have hkn : ∀ z (n : Fin 2 → ℤ), k (z + fun i => (n i : ℝ)) = k z := fun z n =>
    (hf.strictMono (z + fun i => (n i : ℝ))).injective <| by
      rw [hk, hg.map_add, ← hk, add_right_comm, hf.map_add]
  have hkv : ∀ z, StrictMono fun t : ℝ => t + k (z + t • V) := fun z s t hst => by
    refine (hf.strictMono z).lt_iff_lt.1 ?_
    beta_reduce
    rw [add_smul, add_smul, ← add_assoc, ← add_assoc, hk, hk]
    exact hg.strictMono z hst
  refine ⟨fun p => f (p.1 + (p.2 * k p.1) • V), hf.continuous.comp (by fun_prop),
    fun z => by simp, fun z => by simp [hk], fun r hr => ⟨hf.continuous.comp (by fun_prop),
      fun z n => ?_, fun z s t hst => ?_⟩⟩
  · beta_reduce
    rw [hkn, add_right_comm, hf.map_add]
  · beta_reduce
    rw [add_assoc, ← add_smul, add_assoc, ← add_smul]
    refine hf.strictMono z ?_
    have h1 := hkv z hst
    beta_reduce at h1
    rcases hr.1.eq_or_lt with h0 | h0
    · simpa [← h0] using hst
    · nlinarith [hr.2]

/-- **An average.**  If the values are moved up by a second element of the lattice, some function
with such values increases in both directions. -/
theorem IsTorusFunction.exists_average (hf : IsTorusFunction ρ v f)
    (hw : ∀ z, f z < ρ (.ofAdd w) (f z)) :
    ∃ m, IsTorusFunction ρ v m ∧ IsTorusFunction ρ w m ∧ range m ⊆ range f := by
  choose T hT using hf.exists_shift hf ⟨f 0, ⟨0, rfl⟩, 0, rfl⟩
  set V : Fin 2 → ℝ := fun i => (v i : ℝ)
  set W : Fin 2 → ℝ := fun i => (w i : ℝ)
  have hlt : ∀ a c t, T a c < t ↔ f c < f (a + t • V) := fun a c t => by
    rw [← hT a c]
    exact (hf.strictMono a).lt_iff_lt.symm
  have heq : ∀ a c t, f (a + t • V) = f c → T a c = t := fun a c t h =>
    (hf.strictMono a).injective ((hT a c).trans h.symm)
  have hTc : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => T p.1 p.2 :=
    continuous_of_strictMono (Φ := fun p t => f (p.1 + t • V) - f p.2)
      (fun t => by have := hf.continuous; fun_prop)
      (fun p => (hf.strictMono p.1).add_const _) fun p => sub_eq_zero.2 (hT _ _)
  have hTs : ∀ a c, Continuous fun s : ℝ => T (a + s • W) c := fun a c =>
    hTc.comp (f := fun s : ℝ => (a + s • W, c)) (by fun_prop)
  -- the mean value along the second direction
  set I : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun a c => ∫ s in (0 : ℝ)..1, T (a + s • W) c with hI
  have hIc : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => I p.1 p.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (s : ℝ) => T (p.1 + s • W) p.2)
      (hTc.comp (f := fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ => (q.1.1 + q.2 • W, q.1.2))
        (by fun_prop)) 0 1
  have hint : ∀ {u u' : ℝ → ℝ} {e : ℝ}, Continuous u → Continuous u' → (∀ s, u s < u' s) → 0 < e →
      ∫ s in (0 : ℝ)..e, u s < ∫ s in (0 : ℝ)..e, u' s := fun hu hu' h he =>
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt he hu.continuousOn
      hu'.continuousOn (fun s _ => (h s).le) ⟨0, ⟨le_rfl, he.le⟩, h 0⟩
  have hIv : ∀ a c (e : ℝ), I (a + e • V) c = I a c - e := fun a c e => by
    have : ∀ s : ℝ, T (a + e • V + s • W) c = T (a + s • W) c - e := fun s => heq _ _ _ <| by
      rw [← hT (a + s • W) c]
      congr 1
      module
    simp only [hI, this]
    rw [intervalIntegral.integral_sub ((hTs a c).intervalIntegrable _ _) (by simp)]
    simp
  have hIw : ∀ a c (e : ℝ), 0 < e → I (a + e • W) c < I a c := fun a c e he => by
    have h1 : ∀ a, T (a + W) c < T a c := fun a => (hlt _ _ _).2 <| by
      rw [add_right_comm, hf.map_add, hT]
      exact hw c
    have h2 : I (a + e • W) c = ∫ s in e..(1 + e), T (a + s • W) c := by
      have h := intervalIntegral.integral_comp_add_right (a := 0) (b := 1)
        (fun s => T (a + s • W) c) e
      rw [zero_add] at h
      rw [← h]
      simp only [hI, add_smul, add_assoc, add_comm]
    have h3 := hint (((hTs a c).comp (continuous_add_const 1))) (hTs a c) (fun s => by
      simpa only [Function.comp_apply, add_smul, one_smul, add_assoc] using h1 (a + s • W)) he
    simp only [Function.comp_apply] at h3
    rw [intervalIntegral.integral_comp_add_right (fun s => T (a + s • W) c), zero_add,
      add_comm e] at h3
    rw [h2, ← sub_pos, intervalIntegral.integral_interval_sub_interval_comm
      ((hTs a c).intervalIntegrable _ _) ((hTs a c).intervalIntegrable _ _)
      ((hTs a c).intervalIntegrable _ _)]
    exact sub_pos.2 h3
  have hIn : ∀ a c (n : Fin 2 → ℤ), I (a + fun i => (n i : ℝ)) (c + fun i => (n i : ℝ)) = I a c :=
    fun a c n => by
      simp only [hI]
      congr 1 with s
      refine heq _ _ _ ?_
      rw [add_right_comm a, add_right_comm, hf.map_add, hf.map_add, hT]
  have hIm : ∀ a c c', I a c < I a c' → f c < f c' := fun a c c' h => by
    rcases lt_trichotomy (f c) (f c') with h1 | h1 | h1
    · exact h1
    · refine absurd ?_ h.ne
      simp only [hI]
      congr 1 with s
      exact heq _ _ _ ((hT _ _).trans h1.symm)
    · exact absurd (hint (hTs a c') (hTs a c) (fun s => (hlt _ _ _).2 (h1.trans_eq (hT _ _).symm))
        one_pos) h.asymm
  have hIi : ∀ a c (n : ℤ), I a (c + (n : ℝ) • V) = I a c + n := fun a c n => by
    have h1 : (n : ℝ) • V = fun i => (((n • v) i : ℤ) : ℝ) := by
      ext i
      simp [V]
    have : ∀ s : ℝ, T (a + s • W) (c + (n : ℝ) • V) = T (a + s • W) c + n := fun s =>
      heq _ _ _ <| by
        rw [add_smul, ← add_assoc, h1, hf.map_add, hf.map_add, hT]
    simp only [hI, this]
    rw [intervalIntegral.integral_add ((hTs a c).intervalIntegrable _ _) (by simp)]
    simp
  have hImono : ∀ z, StrictMono fun t : ℝ => I z (z + t • V) := fun z s t hst =>
    hint (hTs _ _) (hTs _ _) (fun r => (hlt _ _ _).2 ((hf.strictMono z hst).trans_eq (hT _ _).symm))
      one_pos
  have hk : ∀ z, ∃ t : ℝ, I z (z + t • V) = 0 := fun z => by
    refine mem_range_of_exists_le_of_exists_ge
      (hIc.comp (f := fun t : ℝ => (z, z + t • V)) (by fun_prop)) ?_ ?_
    · obtain ⟨n, hn⟩ := exists_int_lt (-I z z)
      exact ⟨n, by simp only [hIi]; linarith⟩
    · obtain ⟨n, hn⟩ := exists_int_gt (-I z z)
      exact ⟨n, by simp only [hIi]; linarith⟩
  choose k hk using hk
  have hkc : Continuous k := continuous_of_strictMono
    (fun t => hIc.comp (f := fun z => (z, z + t • V)) (by fun_prop)) hImono hk
  have hc : Continuous fun z => f (z + k z • V) := hf.continuous.comp (by fun_prop)
  have hn : ∀ z (n : Fin 2 → ℤ), f ((z + fun i => (n i : ℝ)) + k (z + fun i => (n i : ℝ)) • V) =
      ρ (.ofAdd n) (f (z + k z • V)) := fun z n => by
    have : k (z + fun i => (n i : ℝ)) = k z := (hImono _).injective <| by
      rw [hk, add_right_comm, hIn, hk]
    rw [this, add_right_comm, hf.map_add]
  have hlt' : ∀ z z', (∀ c, I z' c < I z c) → f (z + k z • V) < f (z' + k z' • V) :=
    fun z z' h => hIm z' _ _ ((h _).trans_eq ((hk z).trans (hk z').symm))
  refine ⟨fun z => f (z + k z • V), ⟨hc, hn, fun z s t hst => hlt' _ _ fun c => ?_⟩,
    ⟨hc, hn, fun z s t hst => hlt' _ _ fun c => ?_⟩, ?_⟩
  · rw [hIv, hIv]
    linarith
  · have := hIw (z + s • W) c (t - s) (sub_pos.2 hst)
    rwa [add_assoc, ← add_smul, add_sub_cancel] at this
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, rfl⟩

/-- **Two functions on the plane** that commute with one action of the lattice, each increasing in
some direction of the lattice, are joined by a taut foliation of the collar of the torus. -/
theorem IsTorusFunction.exists_collar (hf : IsTorusFunction ρ v f) (hg : IsTorusFunction ρ w g)
    (hfg : (range f ∩ range g).Nonempty) :
    ∃ F : (Fin 2 → ℝ) × ℝ → ℝ, Continuous F ∧ (∀ z, ∀ r ≤ 1 / 3, F (z, r) = f z) ∧
      (∀ z, ∀ r ≥ 2 / 3, F (z, r) = g z) ∧
        ∀ r, ∃ u, ∀ᶠ s in 𝓝 r, IsTorusFunction ρ u fun z => F (z, s) := by
  obtain ⟨m, hmv, hmw, hmf⟩ := hf.exists_average (w := w) fun z => by
    obtain ⟨t, ht⟩ := hg.exists_shift hf (by rwa [inter_comm]) 0 z
    rw [← ht]
    exact hg.lt_apply _
  obtain ⟨F, hF, hF0, hF1, hFr⟩ := hf.exists_path hmv ⟨m 0, hmf ⟨0, rfl⟩, 0, rfl⟩
  obtain ⟨c, hc⟩ := hmf ⟨0, rfl⟩
  obtain ⟨t, ht⟩ := hg.exists_shift hf (by rwa [inter_comm]) 0 c
  obtain ⟨G, hG, hG0, hG1, hGr⟩ := hg.exists_path hmw ⟨m 0, ⟨_, ht.trans hc⟩, 0, rfl⟩
  -- the two paths, one after the other
  let α : ℝ → ℝ := fun r => projIcc (0 : ℝ) 1 zero_le_one (12 * r - 4)
  let β : ℝ → ℝ := fun r => projIcc (0 : ℝ) 1 zero_le_one (8 - 12 * r)
  have hα : Continuous α := continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
  have hβ : Continuous β := continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
  have hα1 : ∀ r ≥ 5 / 12, α r = 1 := fun r hr =>
    congrArg Subtype.val (projIcc_of_right_le zero_le_one (by linarith))
  have hβ1 : ∀ r ≤ 7 / 12, β r = 1 := fun r hr =>
    congrArg Subtype.val (projIcc_of_right_le zero_le_one (by linarith))
  have hleft : ∀ z, ∀ r ≤ 7 / 12, F (z, α r) + G (z, β r) - m z = F (z, α r) := fun z r hr => by
    rw [hβ1 r hr, hG1, add_sub_cancel_right]
  have hright : ∀ z, ∀ r ≥ 5 / 12, F (z, α r) + G (z, β r) - m z = G (z, β r) := fun z r hr => by
    rw [hα1 r hr, hF1, add_sub_cancel_left]
  refine ⟨fun p => F (p.1, α p.2) + G (p.1, β p.2) - m p.1, ?_, fun z r hr => ?_, fun z r hr => ?_,
    fun r => ?_⟩
  · have := hmv.continuous
    fun_prop
  · beta_reduce
    rw [hleft z r (by linarith), ← hF0]
    exact congrArg (fun s => F (z, s))
      (congrArg Subtype.val (projIcc_of_le_left zero_le_one (by linarith)))
  · beta_reduce
    rw [hright z r (by linarith), ← hG0]
    exact congrArg (fun s => G (z, s))
      (congrArg Subtype.val (projIcc_of_le_left zero_le_one (by linarith)))
  · rcases lt_or_ge r (7 / 12) with hr | hr
    · refine ⟨v, (eventually_lt_nhds hr).mono fun s hs => ?_⟩
      simp only [hleft _ s hs.le]
      exact hFr _ (projIcc (0 : ℝ) 1 zero_le_one _).2
    · refine ⟨w, (eventually_gt_nhds (show (5 / 12 : ℝ) < r by linarith)).mono fun s hs => ?_⟩
      simp only [hright _ s hs.le]
      exact hGr _ (projIcc (0 : ℝ) 1 zero_le_one _).2

end FurtherProofs.GraphManifold
