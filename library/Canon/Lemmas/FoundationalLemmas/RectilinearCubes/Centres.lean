import Canon.AlgebraicTopology.Operad.RectilinearCubes
import Canon.Lemmas.FoundationalLemmas.RectilinearCubes.MapsTo
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Centres of the cubes of an operation of the little cubes operad

An operation of `Operad.rectilinearLittleCubes k` sends the centre of its `s`-th cube to `b s`.
We show that the centres form an injective family in the open cube, that every injective finite
family occurs, that two intervals cannot be interchanged continuously while two squares can,
and that the space of one cube is not open in the space of coefficients.
-/

namespace FoundationalLemmas.RectilinearCubes

open Operad Filter Topology

variable {k n : ℕ}

/-- The centre `b` of the image of a cube lies in the open cube. -/
theorem centre_mem_openCube (c : (rectilinearLittleCubes k).ops n) (s : Fin n) :
    (c.1 s).2 ∈ openCube k := by
  have h := c.2.2.1 s (Set.mem_univ_pi.2 fun _ => by norm_num :
    (0 : Fin k → ℝ) ∈ openCube k)
  have e : rectilinearMap (c.1 s) 0 = (c.1 s).2 := funext fun i => by simp [rectilinearMap]
  rwa [e] at h

/-- Distinct cubes of an operation have distinct centres. -/
theorem centre_injective (c : (rectilinearLittleCubes k).ops n) :
    Function.Injective fun s => (c.1 s).2 := by
  intro s t h
  by_contra hne
  have h0 : (0 : Fin k → ℝ) ∈ openCube k := Set.mem_univ_pi.2 fun _ => by norm_num
  have hz : ∀ r, rectilinearMap (c.1 r) 0 = (c.1 r).2 := fun r => funext fun i => by
    simp [rectilinearMap]
  exact Set.disjoint_left.1 (c.2.2.2 hne) ⟨0, h0, hz s⟩ ⟨0, h0, (hz t).trans h.symm⟩

/-- The centres depend continuously on the operation. -/
theorem continuous_centre (s : Fin n) :
    Continuous fun c : (rectilinearLittleCubes k).ops n => (c.1 s).2 :=
  continuous_snd.comp ((continuous_apply s).comp continuous_subtype_val)

/-- Cubes of one common side `2 a` form a rectilinear embedding when their centres keep distance
`a` from the faces and any two of them are `2 a` apart in some coordinate. -/
theorem isRectEmbedding_of_separated {S : Type*} {a : ℝ} (ha : 0 < a) {b : S → Fin k → ℝ}
    (hin : ∀ s i, |b s i| + a ≤ 1) (hsep : ∀ s t, s ≠ t → ∃ i, 2 * a ≤ |b s i - b t i|) :
    IsRectEmbedding fun s => ((fun _ => a : Fin k → ℝ), b s) := by
  refine ⟨fun _ _ => ha, fun s x hx => Set.mem_univ_pi.2 fun i => ?_, fun s t hst => ?_⟩
  · exact (mapsTo_Ioo_iff ha).2
      ⟨by linarith [neg_abs_le (b s i), hin s i], by linarith [le_abs_self (b s i), hin s i]⟩ _
      (Set.mem_univ_pi.1 hx i)
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    obtain ⟨i, hi⟩ := hsep s t hst
    have h1 := Set.mem_univ_pi.1 hx i
    have h2 := Set.mem_univ_pi.1 hy i
    have e : a * y i + b t i = a * x i + b s i := congrFun hyx i
    have hlt : |b s i - b t i| < 2 * a := by
      rw [abs_lt]
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
    linarith

/-- Every injective family of `n` points of the open cube is the family of centres of an
operation: small enough cubes around the points are disjoint and lie in the cube. -/
theorem exists_ops_centre (p : Fin n → Fin k → ℝ) (hp : ∀ s, p s ∈ openCube k)
    (hinj : Function.Injective p) :
    ∃ c : (rectilinearLittleCubes k).ops n, ∀ s, (c.1 s).2 = p s := by
  have hsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ a in 𝓝[>] (0 : ℝ), a ≤ δ := fun δ hδ =>
    nhdsWithin_le_nhds (Iic_mem_nhds hδ)
  have h1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ s i, |p s i| + a ≤ 1 :=
    eventually_all.2 fun s => eventually_all.2 fun i => by
      have h := Set.mem_univ_pi.1 (hp s) i
      have hlt : |p s i| < 1 := abs_lt.2 h
      filter_upwards [hsmall _ (sub_pos.2 hlt)] with a ha
      linarith
  have h2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ s t, s ≠ t → ∃ i, 2 * a ≤ |p s i - p t i| :=
    eventually_all.2 fun s => eventually_all.2 fun t => by
      rcases eq_or_ne s t with hst | hst
      · exact Eventually.of_forall fun _ h => (h hst).elim
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 (hinj.ne hst)
        have hpos : 0 < |p s i - p t i| / 2 := by
          have := abs_pos.2 (sub_ne_zero.2 hi)
          linarith
        filter_upwards [hsmall _ hpos] with a ha _
        exact ⟨i, by linarith⟩
  obtain ⟨a, ha, h1', h2'⟩ := (eventually_mem_nhdsWithin.and (h1.and h2)).exists
  exact ⟨⟨_, isRectEmbedding_of_separated ha h1' h2'⟩, fun _ => rfl⟩

/-- Two intervals cannot be interchanged continuously: the space of the operations with two
inputs of the little `1`-cubes operad is not connected. -/
theorem not_preconnectedSpace_ops_one_two :
    ¬ PreconnectedSpace ((rectilinearLittleCubes 1).ops 2) := by
  intro h
  have hne : (fun _ => -1 / 2 : Fin 1 → ℝ) ≠ fun _ => 1 / 2 := fun e => by
    have := congrFun e 0
    norm_num at this
  have hmem : ∀ x : ℝ, |x| < 1 → (fun _ => x : Fin 1 → ℝ) ∈ openCube 1 := fun x hx =>
    Set.mem_univ_pi.2 fun _ => abs_lt.1 hx
  obtain ⟨c, hc⟩ := exists_ops_centre ![(fun _ => -1 / 2 : Fin 1 → ℝ), fun _ => 1 / 2]
    (Fin.forall_fin_two.2 ⟨hmem (-1 / 2) (abs_lt.2 ⟨by norm_num, by norm_num⟩),
      hmem (1 / 2) (abs_lt.2 ⟨by norm_num, by norm_num⟩)⟩)
    (fun s t e => by fin_cases s <;> fin_cases t <;> simp_all)
  let f : (rectilinearLittleCubes 1).ops 2 → ℝ := fun d => (d.1 1).2 0 - (d.1 0).2 0
  have hf : Continuous f :=
    ((continuous_apply 0).comp (continuous_centre 1)).sub
      ((continuous_apply 0).comp (continuous_centre 0))
  have h1 : f c = 1 := by simp only [f, hc]; norm_num
  have h2 : f ((rectilinearLittleCubes 1).relabel (Equiv.swap 0 1) c) = -1 := by
    have e0 : ((rectilinearLittleCubes 1).relabel (Equiv.swap 0 1) c).1 0 = c.1 1 := rfl
    have e1 : ((rectilinearLittleCubes 1).relabel (Equiv.swap 0 1) c).1 1 = c.1 0 := rfl
    simp only [f, e0, e1, hc]
    norm_num
  obtain ⟨d, hd⟩ : (0 : ℝ) ∈ Set.range f :=
    intermediate_value_univ ((rectilinearLittleCubes 1).relabel (Equiv.swap 0 1) c) c hf
      (by rw [h1, h2]; norm_num)
  refine absurd (centre_injective d (funext fun i => ?_) : (1 : Fin 2) = 0) (by decide)
  have hd0 : (d.1 1).2 0 - (d.1 0).2 0 = 0 := hd
  fin_cases i
  simpa using sub_eq_zero.1 hd0

/-- In dimension at least two, two little cubes can be interchanged continuously, by turning
them around the centre: this is the homotopy commutativity of an algebra over the operad. -/
theorem exists_joined_swap (k : ℕ) :
    ∃ c : (rectilinearLittleCubes (k + 2)).ops 2,
      Joined c ((rectilinearLittleCubes (k + 2)).relabel (Equiv.swap 0 1) c) := by
  let v : ℝ → Fin (k + 2) → ℝ := fun θ i =>
    if i = 0 then Real.cos θ / 2 else if i = 1 then Real.sin θ / 2 else 0
  let b : ℝ → Fin 2 → Fin (k + 2) → ℝ := fun θ => ![v θ, -v θ]
  have hin : ∀ θ s i, |b θ s i| + 1 / 4 ≤ 1 := by
    intro θ s i
    have hv : |v θ i| ≤ 1 / 2 := by
      simp only [v]
      split_ifs
      · rw [abs_div, abs_two]; linarith [Real.abs_cos_le_one θ]
      · rw [abs_div, abs_two]; linarith [Real.abs_sin_le_one θ]
      · simp
    fin_cases s <;> simp [b, abs_neg] <;> linarith
  have hsep : ∀ θ s t, s ≠ t → ∃ i, 2 * (1 / 4 : ℝ) ≤ |b θ s i - b θ t i| := by
    intro θ s t hst
    have key : ∃ i, (1 / 2 : ℝ) ≤ |2 * v θ i| := by
      rcases le_or_gt (1 / 2 : ℝ) |Real.cos θ| with hc | hc
      · exact ⟨0, by simpa [v, mul_div_cancel₀] using hc⟩
      · refine ⟨1, ?_⟩
        have hs : (1 / 2 : ℝ) ≤ |Real.sin θ| := by
          nlinarith [Real.sin_sq_add_cos_sq θ, sq_abs (Real.sin θ), sq_abs (Real.cos θ),
            abs_nonneg (Real.sin θ), abs_nonneg (Real.cos θ)]
        simpa [v, mul_div_cancel₀] using hs
    obtain ⟨i, hi⟩ := key
    refine ⟨i, ?_⟩
    have e0 : b θ 0 i - b θ 1 i = 2 * v θ i := by simp [b]; ring
    have e1 : b θ 1 i - b θ 0 i = -(2 * v θ i) := by simp [b]; ring
    fin_cases s <;> fin_cases t
    · exact (hst rfl).elim
    · change _ ≤ |b θ 0 i - b θ 1 i|
      rw [e0]
      linarith
    · change _ ≤ |b θ 1 i - b θ 0 i|
      rw [e1, abs_neg]
      linarith
    · exact (hst rfl).elim
  let γ : ℝ → (rectilinearLittleCubes (k + 2)).ops 2 := fun θ =>
    ⟨_, isRectEmbedding_of_separated (by norm_num) (hin θ) (hsep θ)⟩
  have hb : Continuous b := continuous_pi fun s => continuous_pi fun i => by
    fin_cases s <;> simp [b, v] <;> split_ifs <;> fun_prop
  have hγ : Continuous γ :=
    Continuous.subtype_mk (continuous_pi fun s =>
      continuous_const.prodMk ((continuous_apply s).comp hb)) _
  have hπ : γ Real.pi = (rectilinearLittleCubes (k + 2)).relabel (Equiv.swap 0 1) (γ 0) := by
    refine Subtype.ext (funext fun s => Prod.ext rfl ?_)
    change b Real.pi s = b 0 ((Equiv.swap 0 1).symm s)
    funext i
    fin_cases s <;> simp [b, v] <;> split_ifs <;> simp [neg_div]
  exact ⟨γ 0, hπ ▸ ⟨⟨⟨fun t => γ (t * Real.pi), hγ.comp (by fun_prop)⟩, by simp, by simp⟩⟩⟩

/-- For `k ≥ 1` the coefficients of the rectilinear embeddings of one cube do not form an open
subset of the space of all coefficients: arbitrarily small dilations of the identity leave the
cube. -/
theorem not_isOpen_isRectEmbedding (k : ℕ) :
    ¬ IsOpen {c : Fin 1 → (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) | IsRectEmbedding c} := by
  intro h
  let g : ℝ → Fin 1 → (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) := fun t _ => (fun _ => 1 + t, 0)
  have hg : Continuous g := by fun_prop
  have h0 : g 0 ∈ {c : Fin 1 → (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) | IsRectEmbedding c} := by
    have : g 0 = fun _ => ((1 : Fin (k + 1) → ℝ), (0 : Fin (k + 1) → ℝ)) := by
      funext s
      exact Prod.ext (funext fun _ => add_zero 1) rfl
    rw [Set.mem_ofPred_eq, this]
    exact IsRectEmbedding.one
  obtain ⟨t, ht, ht'⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (nhdsWithin_le_nhds (hg.continuousAt.preimage_mem_nhds (h.mem_nhds h0)))).exists
  rw [Set.mem_Ioi] at ht
  have hx : (fun _ => 1 / (1 + t) : Fin (k + 1) → ℝ) ∈ openCube (k + 1) :=
    Set.mem_univ_pi.2 fun _ => by
      have : 0 < 1 / (1 + t) := by positivity
      exact ⟨by linarith, by rw [div_lt_one (by linarith)]; linarith⟩
  have := (Set.mem_univ_pi.1 (ht'.2.1 0 hx) 0).2
  simp only [g, rectilinearMap, Pi.zero_apply, add_zero] at this
  rw [mul_div_cancel₀ _ (by linarith)] at this
  exact lt_irrefl _ this

end FoundationalLemmas.RectilinearCubes
