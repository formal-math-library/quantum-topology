/-
Closed sets of slopes and the slopes that fit together with them.
-/
import Canon.Lemmas.Hyperbolic.SphereAction
import Canon.Lemmas.FurtherProofs.GraphManifold.CoherentSlopes
import Mathlib.Data.Pi.Interval
import Mathlib.NumberTheory.Real.Irrational

/-!
# Closed sets of slopes

Over a graph manifold with one boundary torus the slopes whose filling is no L-space have a closed
hull in the projective line, each irrational point of which is an interior point.  This property is
inherited by the slopes on one boundary torus of a pair of pants times a circle that fit together
with slopes from two such sets on the other two, and by the image under a change of basis.

## Main definitions

* `IsSlopeSet D`: the set `D` is closed and its irrational points are interior points.
* `fittingSlopes F D₁ D₂`: the slopes that fit together with some slopes in `D₁` and `D₂`.

## Main results

* `IsSlopeSet.fittingSlopes`: the slopes that fit together with two such sets are one.
* `mem_closure_of_mem_fittingSlopes`: they lie, but for the fibre, in the closure of the rational
  slopes that fit when the first torus is filled along them.
* `IsSlopeSet.preimage_smul`: an integral change of basis carries such sets to such sets.
-/

open Filter Topology Set
open scoped OnePoint

namespace FurtherProofs.GraphManifold

variable {F : Set (Fin 3)} {t : Fin 3 → ℝ}

/-- The inclusion of the real projective line into the Riemann sphere. -/
theorem isEmbedding_map_ofReal : IsEmbedding (OnePoint.map ((↑) : ℝ → ℂ)) := by
  have h := Complex.isometry_ofReal.isClosedEmbedding
  have hc : Continuous (OnePoint.map ((↑) : ℝ → ℂ)) := OnePoint.continuous_map h.continuous (by
    rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
    exact h.tendsto_cocompact)
  exact (hc.isClosedEmbedding (Option.map_injective Complex.ofReal_injective)).isEmbedding

/-- A change of basis acts continuously on the slopes. -/
theorem continuous_smul_slope (g : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
    Continuous fun s : OnePoint ℝ => g • s := by
  rw [isEmbedding_map_ofReal.continuous_iff]
  have h : OnePoint.map ((↑) : ℝ → ℂ) ∘ (fun s : OnePoint ℝ => g • s) =
      (fun s => g.map Complex.ofRealHom • s) ∘ OnePoint.map ((↑) : ℝ → ℂ) :=
    funext fun s => OnePoint.map_smul Complex.ofRealHom g s
  rw [h]
  exact (OnePoint.continuous_gl_smul _).comp isEmbedding_map_ofReal.continuous

/-- Numbers with a bound have sum at most one. -/
theorem HasUnitBound.sum_le_one (h : HasUnitBound F t) : ∑ j, t j ≤ 1 := by
  obtain ⟨m, hm, a, ha, hle⟩ := h
  by_contra! hlt
  have h1 : (m : ℝ) * ∑ j, t j ≤ 1 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun j _ => (hle j).1).trans_eq (by exact_mod_cast ha)
  have h2 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  nlinarith

/-- The bound passes to a limit with positive sum if the numbers in the strict places do not
change. -/
theorem hasUnitBound_of_tendsto {α : Type*} {u : Ultrafilter α} {T : α → Fin 3 → ℝ}
    (hT : Tendsto T u (𝓝 t)) (hpos : 0 < ∑ j, t j) (hF : ∀ j ∈ F, ∀ᶠ x in u, T x j = t j)
    (h : ∀ᶠ x in u, HasUnitBound F (T x)) : HasUnitBound F t := by
  have hTj : ∀ j, Tendsto (fun x => T x j) u (𝓝 (t j)) := tendsto_pi_nhds.1 hT
  have hsum : ∀ᶠ x in u, (∑ j, t j) / 2 < ∑ j, T x j :=
    (tendsto_finsetSum _ fun j _ => hTj j).eventually_const_lt (half_lt_self hpos)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ∑ j, t j)
  obtain ⟨R, hR⟩ := exists_nat_gt (∑ j, (|t j| + 1))
  have hbd : ∀ᶠ x in u, ∀ j, |T x j| ≤ |t j| + 1 := eventually_all.2 fun j =>
    ((hTj j).abs.eventually_lt_const (lt_add_one _)).mono fun x hx => hx.le
  have hfin : (Set.Icc (1 : ℕ) N ×ˢ Set.Icc (fun _ : Fin 3 => -((N * R : ℕ) : ℤ))
      fun _ => 1 + 2 * ((N * R : ℕ) : ℤ)).Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have key : ∀ᶠ x in u, ∃ p ∈ Set.Icc (1 : ℕ) N ×ˢ Set.Icc (fun _ : Fin 3 => -((N * R : ℕ) : ℤ))
      (fun _ => 1 + 2 * ((N * R : ℕ) : ℤ)), ∑ j, p.2 j = 1 ∧
        ∀ j, p.1 * T x j ≤ p.2 j ∧ (j ∈ F → p.1 * T x j < p.2 j) := by
    filter_upwards [h, hsum, hbd] with x hx hs hb
    obtain ⟨m, hm, a, ha, hle⟩ := hx
    have hmN : m ≤ N := by
      have h1 : (m : ℝ) * ∑ j, T x j ≤ 1 := by
        rw [Finset.mul_sum]
        exact (Finset.sum_le_sum fun j _ => (hle j).1).trans_eq (by exact_mod_cast ha)
      have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
      rw [← @Nat.cast_le ℝ]
      rw [div_lt_iff₀ hpos] at hN
      by_contra! hlt
      nlinarith
    have hRj : ∀ j, |t j| + 1 ≤ R := fun j =>
      (Finset.single_le_sum (f := fun j => |t j| + 1) (fun i _ => by positivity)
        (Finset.mem_univ j)).trans hR.le
    have hlow : ∀ j, -((N * R : ℕ) : ℤ) ≤ a j := fun j => by
      rw [← @Int.cast_le ℝ]
      push_cast
      refine le_trans ?_ (hle j).1
      have h1 : -(R : ℝ) ≤ T x j := (neg_le_neg ((hb j).trans (hRj j))).trans (neg_abs_le _)
      have h2 : (m : ℝ) ≤ N := Nat.cast_le.2 hmN
      have h3 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      have h4 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    refine ⟨(m, a), ⟨⟨hm, hmN⟩, fun j => hlow j, fun j => ?_⟩, ha, hle⟩
    rw [Fin.sum_univ_three] at ha
    have h0 := hlow 0
    have h1 := hlow 1
    have h2 := hlow 2
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  obtain ⟨⟨m, a⟩, hma, hall⟩ := (Ultrafilter.eventually_exists_mem_iff hfin).1 key
  refine ⟨m, hma.1.1, a, hall.exists.choose_spec.1, fun j => ⟨?_, fun hj => ?_⟩⟩
  · exact le_of_tendsto ((hTj j).const_mul _) (hall.mono fun x hx => (hx.2 j).1)
  · obtain ⟨x, hx, hxj⟩ := (hall.and (hF j hj)).exists
    exact hxj ▸ (hx.2 j).2 hj

/-- The coherent triples with given slopes on the filled tori form a closed set. -/
theorem isClosed_setOf_isCoherent (F : Set (Fin 3)) (r : Fin 3 → OnePoint ℝ) :
    IsClosed {s | IsCoherent F s ∧ ∀ j ∈ F, s j = r j} := by
  refine isClosed_iff_ultrafilter.2 fun s u hus hu => ?_
  replace hu : ∀ᶠ x in (u : Filter _), IsCoherent F x ∧ ∀ j ∈ F, x j = r j := hu
  have hj : ∀ j, Tendsto (fun x : Fin 3 → OnePoint ℝ => x j) u (𝓝 (s j)) := fun j =>
    ((continuous_apply j).tendsto s).mono_left hus
  have hsr : ∀ j ∈ F, s j = r j := fun j hjF =>
    tendsto_nhds_unique (hj j) (tendsto_const_nhds.congr' <|
      hu.mono fun x hx => (hx.2 j hjF).symm)
  refine ⟨?_, hsr⟩
  by_cases hv : ∃ i j, i ≠ j ∧ s i = ∞ ∧ s j = ∞
  · exact Or.inl hv
  have hv' : ∀ᶠ x : Fin 3 → OnePoint ℝ in u, ¬∃ i j, i ≠ j ∧ x i = ∞ ∧ x j = ∞ := by
    push Not at hv
    have h1 : ∀ i j, i ≠ j → ∀ᶠ x : Fin 3 → OnePoint ℝ in u, x i = ∞ → x j ≠ ∞ := fun i j hij => by
      by_cases hi : s i = ∞
      · exact ((hj j).eventually_ne (hv i j hij hi)).mono fun x hx _ => hx
      · exact ((hj i).eventually_ne hi).mono fun x hx hx' => (hx hx').elim
    have h2 : ∀ᶠ x : Fin 3 → OnePoint ℝ in u, ∀ i j, i ≠ j → x i = ∞ → x j ≠ ∞ :=
      eventually_all.2 fun i => eventually_all.2 fun j => by
        by_cases hij : i = j
        · exact Eventually.of_forall fun x h => (h hij).elim
        · exact (h1 i j hij).mono fun x hx _ => hx
    filter_upwards [h2] with x hx ⟨i, j, hij, hi, hj⟩ using hx i j hij hi hj
  set T : (Fin 3 → OnePoint ℝ) → Fin 3 → ℝ := fun x j => (x j).elim 0 id with hTdef
  have hB : ∀ᶠ x : Fin 3 → OnePoint ℝ in u, (∀ j, x j = T x j) ∧
      (0 < ∑ j, T x j → HasUnitBound F (T x)) ∧ (∑ j, T x j < 0 → HasUnitBound F (-T x)) := by
    filter_upwards [hu, hv'] with x hx hx'
    obtain ⟨t, hxt, h⟩ := hx.1.resolve_left hx'
    have hT : T x = t := funext fun j => by simp [hTdef, hxt j]
    exact ⟨fun j => by rw [hT, hxt j], by rwa [hT]⟩
  have habs : ∀ᶠ x : Fin 3 → OnePoint ℝ in u, |∑ j, T x j| ≤ 1 := by
    filter_upwards [hB] with x hx
    rcases lt_trichotomy (∑ j, T x j) 0 with h | h | h
    · have := (hx.2.2 h).sum_le_one
      simp only [Pi.neg_apply, Finset.sum_neg_distrib] at this
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [h, abs_zero]
      exact zero_le_one
    · exact abs_le.2 ⟨by linarith, (hx.2.1 h).sum_le_one⟩
  have hcoe : ∀ j (a : ℝ), s j = a → Tendsto (fun x => T x j) u (𝓝 a) := fun j a ha => by
    have h := hj j
    rw [ha] at h
    have h' := (OnePoint.continuousAt_coe.2 (continuousAt_id (x := a)) :
      ContinuousAt (fun y : OnePoint ℝ => y.elim (0 : ℝ) id) a)
    exact h'.tendsto.comp h
  have hfin : ∀ j, s j ≠ ∞ := by
    intro i hi
    have hne : ∀ j, j ≠ i → ∃ a : ℝ, s j = a := fun j hji => by
      obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 fun h => hv ⟨j, i, hji, h, hi⟩
      exact ⟨a, ha.symm⟩
    choose! a ha using hne
    have hrest : Tendsto (fun x => ∑ j ∈ Finset.univ.erase i, T x j) u
        (𝓝 (∑ j ∈ Finset.univ.erase i, a j)) :=
      tendsto_finsetSum _ fun j hj' => hcoe j _ (ha j (Finset.ne_of_mem_erase hj'))
    have hbd : ∀ᶠ x : Fin 3 → OnePoint ℝ in u, x i ∈ ((↑) : ℝ → OnePoint ℝ) ''
        Set.Icc (-(2 + |∑ j ∈ Finset.univ.erase i, a j|))
          (2 + |∑ j ∈ Finset.univ.erase i, a j|) := by
      filter_upwards [hB, habs, hrest.abs.eventually_lt_const (lt_add_one _)] with x hx h1 h2
      refine ⟨T x i, abs_le.1 ?_, (hx.1 i).symm⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
      have h3 := abs_sub (T x i + ∑ j ∈ Finset.univ.erase i, T x j)
        (∑ j ∈ Finset.univ.erase i, T x j)
      rw [add_sub_cancel_right] at h3
      linarith
    have hcl : IsClosed (((↑) : ℝ → OnePoint ℝ) ''
        Set.Icc (-(2 + |∑ j ∈ Finset.univ.erase i, a j|))
          (2 + |∑ j ∈ Finset.univ.erase i, a j|)) :=
      (isCompact_Icc.image OnePoint.continuous_coe).isClosed
    have := hcl.mem_of_tendsto (hj i) hbd
    rw [hi] at this
    exact OnePoint.infty_notMem_image_coe this
  have hreal : ∀ j, ∃ a : ℝ, s j = a := fun j =>
    (OnePoint.ne_infty_iff_exists.1 (hfin j)).imp fun a ha => ha.symm
  choose t ht using hreal
  have hT : Tendsto T u (𝓝 t) := tendsto_pi_nhds.2 fun j => hcoe j _ (ht j)
  have hFT : ∀ j ∈ F, ∀ᶠ x : Fin 3 → OnePoint ℝ in u, T x j = t j := fun j hjF => by
    filter_upwards [hu, hB] with x hx hx'
    exact OnePoint.coe_injective ((hx'.1 j).symm.trans
      ((hx.2 j hjF).trans ((hsr j hjF).symm.trans (ht j))))
  have hsum : Tendsto (fun x => ∑ j, T x j) u (𝓝 (∑ j, t j)) :=
    tendsto_finsetSum _ fun j _ => hcoe j _ (ht j)
  refine Or.inr ⟨t, ht, fun h => ?_, fun h => ?_⟩
  · refine hasUnitBound_of_tendsto hT h hFT ?_
    filter_upwards [hB, hsum.eventually_const_lt h] with x hx hx' using hx.2.1 hx'
  · refine hasUnitBound_of_tendsto (T := fun x => -T x) hT.neg ?_ (fun j hjF => ?_) ?_
    · simpa using h
    · exact (hFT j hjF).mono fun x hx => by rw [Pi.neg_apply, Pi.neg_apply, hx]
    · filter_upwards [hB, hsum.eventually_lt_const h] with x hx hx' using hx.2.2 hx'

/-- A set of slopes that is closed and each irrational point of which is an interior point. -/
structure IsSlopeSet (D : Set (OnePoint ℝ)) : Prop where
  isClosed : IsClosed D
  mem_nhds : ∀ t : ℝ, Irrational t → (t : OnePoint ℝ) ∈ D → D ∈ 𝓝 (t : OnePoint ℝ)

/-- The slopes on the first torus that fit together with slopes from `D₁` and `D₂` on the others,
where the tori of `F` are filled. -/
def fittingSlopes (F : Set (Fin 3)) (D₁ D₂ : Set (OnePoint ℝ)) : Set (OnePoint ℝ) :=
  {r | ∃ x ∈ D₁, ∃ y ∈ D₂, IsCoherent F ![r, x, y]}

/-- A rational slope alone. -/
theorem isSlopeSet_singleton (q : ℚ) : IsSlopeSet {((q : ℝ) : OnePoint ℝ)} where
  isClosed := isClosed_singleton
  mem_nhds t ht h := by
    rw [mem_singleton_iff, OnePoint.coe_eq_coe] at h
    exact (ht ⟨q, h.symm⟩).elim

variable {D₁ D₂ : Set (OnePoint ℝ)}

/-- The slopes that fit together with slopes from two closed sets are closed, if the sets at the
filled tori have only one point. -/
theorem isClosed_fittingSlopes (h₁ : IsClosed D₁) (h₂ : IsClosed D₂) (h0 : 0 ∉ F)
    (hF₁ : 1 ∈ F → D₁.Subsingleton) (hF₂ : 2 ∈ F → D₂.Subsingleton) :
    IsClosed (fittingSlopes F D₁ D₂) := by
  rcases D₁.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · convert isClosed_empty (X := OnePoint ℝ)
    exact eq_empty_of_forall_notMem fun r ⟨x, hx, _⟩ => hx
  rcases D₂.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · convert isClosed_empty (X := OnePoint ℝ)
    exact eq_empty_of_forall_notMem fun r ⟨_, _, y, hy, _⟩ => hy
  have hK : IsCompact ({s : Fin 3 → OnePoint ℝ | IsCoherent F s ∧ ∀ j ∈ F, s j = ![∞, a, b] j} ∩
      {s | s 1 ∈ D₁ ∧ s 2 ∈ D₂}) :=
    ((isClosed_setOf_isCoherent F _).inter ((h₁.preimage (continuous_apply 1)).inter
      (h₂.preimage (continuous_apply 2)))).isCompact
  convert (hK.image (continuous_apply 0)).isClosed
  ext r
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    refine ⟨![r, x, y], ⟨⟨h, fun j hj => ?_⟩, hx, hy⟩, rfl⟩
    fin_cases j
    · exact (h0 hj).elim
    · exact hF₁ hj hx ha
    · exact hF₂ hj hy hb
  · rintro ⟨s, ⟨⟨h, -⟩, h1, h2⟩, rfl⟩
    refine ⟨s 1, h1, s 2, h2, ?_⟩
    convert h
    ext j
    fin_cases j <;> rfl

/-- The real slopes that fit together with real slopes from `D₁` and `D₂`. -/
theorem coe_mem_fittingSlopes {r x y : ℝ} (hx : (x : OnePoint ℝ) ∈ D₁) (hy : (y : OnePoint ℝ) ∈ D₂)
    (hp : 0 < r + x + y → HasUnitBound F ![r, x, y])
    (hn : r + x + y < 0 → HasUnitBound F (-![r, x, y])) :
    (r : OnePoint ℝ) ∈ fittingSlopes F D₁ D₂ :=
  ⟨_, hx, _, hy, Or.inr ⟨![r, x, y], fun j => by fin_cases j <;> rfl, by
    simpa [Fin.sum_univ_three] using hp, by simpa [Fin.sum_univ_three] using hn⟩⟩

/-- The strict bound for the slope on the first torus persists nearby. -/
theorem eventually_hasUnitBound_insert {t : Fin 3 → ℝ} (h : HasUnitBound F t)
    (ht : Irrational (t 0)) : ∀ᶠ z : ℝ in 𝓝 (t 0), HasUnitBound (insert 0 F) ![z, t 1, t 2] := by
  obtain ⟨m, hm, a, ha, hle⟩ := h
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hlt : m * t 0 < a 0 := (hle 0).1.lt_of_ne fun h => ht ⟨a 0 / m, by
    push_cast
    rw [← h, mul_div_cancel_left₀ _ hm0]⟩
  filter_upwards [(by fun_prop : ContinuousAt (fun z : ℝ => m * z) (t 0)).eventually_lt_const hlt]
    with z hz
  refine ⟨m, hm, a, ha, fun j => ?_⟩
  fin_cases j
  · exact ⟨hz.le, fun _ => hz⟩
  · exact ⟨(hle 1).1, fun hj => (hle 1).2 (hj.resolve_left (by decide))⟩
  · exact ⟨(hle 2).1, fun hj => (hle 2).2 (hj.resolve_left (by decide))⟩

/-- Near an irrational slope that fits, all slopes fit, also when the first torus is filled. -/
theorem eventually_mem_fittingSlopes (h₁ : IsSlopeSet D₁) (h₂ : IsSlopeSet D₂) {r : ℝ}
    (hr : Irrational r) (h : (r : OnePoint ℝ) ∈ fittingSlopes F D₁ D₂) :
    ∀ᶠ x : ℝ in 𝓝 r, (x : OnePoint ℝ) ∈ fittingSlopes (insert 0 F) D₁ D₂ := by
  obtain ⟨x, hx, y, hy, ⟨i, j, hij, hi, hj⟩ | ⟨t, ht, hp, hn⟩⟩ := h
  · have hxy : x = ∞ ∧ y = ∞ := by
      fin_cases i <;> fin_cases j <;> simp_all
    exact Eventually.of_forall fun z => ⟨x, hx, y, hy, Or.inl ⟨1, 2, by decide, hxy⟩⟩
  obtain rfl : r = t 0 := OnePoint.coe_injective (ht 0)
  obtain rfl : x = t 1 := ht 1
  obtain rfl : y = t 2 := ht 2
  rw [Fin.sum_univ_three] at hp hn
  have hsum : ContinuousAt (fun z : ℝ => z + t 1 + t 2) (t 0) := by fun_prop
  rcases lt_trichotomy (t 0 + t 1 + t 2) 0 with hs | hs | hs
  · have h1 := eventually_hasUnitBound_insert (hn hs) hr.neg
    filter_upwards [hsum.eventually_lt_const hs, (continuous_neg.tendsto (t 0)).eventually h1]
      with z hz hz'
    refine coe_mem_fittingSlopes hx hy (fun h => (hz.not_gt h).elim) fun _ => ?_
    convert hz' using 1
    ext j
    fin_cases j <;> rfl
  · have hirr : Irrational (t 1) ∨ Irrational (t 2) := by
      by_contra! h
      obtain ⟨a, ha⟩ := not_not.1 h.1
      obtain ⟨b, hb⟩ := not_not.1 h.2
      exact hr ⟨-a - b, by push_cast; rw [ha, hb]; linarith⟩
    have hcoe : ∀ u v : ℝ, t 0 + u + v = 0 →
        Tendsto (fun z : ℝ => ((-z - u : ℝ) : OnePoint ℝ)) (𝓝 (t 0)) (𝓝 v) := fun u v huv => by
      rw [show v = -t 0 - u by linarith]
      exact (OnePoint.continuous_coe.tendsto _).comp
        (by fun_prop : ContinuousAt (fun z : ℝ => -z - u) (t 0))
    rcases hirr with h | h
    · filter_upwards [hcoe (t 2) (t 1) (by linarith) (h₁.mem_nhds _ h hx)] with z hz
      exact coe_mem_fittingSlopes hz hy (fun h => by linarith) fun h => by linarith
    · filter_upwards [hcoe (t 1) (t 2) hs (h₂.mem_nhds _ h hy)] with z hz
      exact coe_mem_fittingSlopes hx hz (fun h => by linarith) fun h => by linarith
  · filter_upwards [hsum.eventually_const_lt hs, eventually_hasUnitBound_insert (hp hs) hr]
      with z hz hz'
    exact coe_mem_fittingSlopes hx hy (fun _ => hz') fun h => (hz.not_gt h).elim

/-- The slopes that fit together with slopes from two closed sets with interior irrational points
are such a set, if the sets at the filled tori have only one point. -/
theorem IsSlopeSet.fittingSlopes (h₁ : IsSlopeSet D₁) (h₂ : IsSlopeSet D₂) (h0 : 0 ∉ F)
    (hF₁ : 1 ∈ F → D₁.Subsingleton) (hF₂ : 2 ∈ F → D₂.Subsingleton) :
    IsSlopeSet (fittingSlopes F D₁ D₂) where
  isClosed := isClosed_fittingSlopes h₁.isClosed h₂.isClosed h0 hF₁ hF₂
  mem_nhds r hr h := by
    rw [OnePoint.nhds_coe_eq, Filter.mem_map]
    filter_upwards [eventually_mem_fittingSlopes h₁ h₂ hr h] with z ⟨x, hx, y, hy, hz⟩
    exact ⟨x, hx, y, hy, hz.mono (subset_insert _ _)⟩

/-- **Filling the first torus.**  The slopes on the first torus that fit, other than the fibre, lie
in the closure of the rational slopes that fit when the torus is filled along them. -/
theorem mem_closure_of_mem_fittingSlopes (h₁ : IsSlopeSet D₁) (h₂ : IsSlopeSet D₂) {r : ℝ}
    (h : (r : OnePoint ℝ) ∈ fittingSlopes F D₁ D₂) :
    r ∈ closure {x : ℝ | (∃ q : ℚ, (q : ℝ) = x) ∧
      (x : OnePoint ℝ) ∈ fittingSlopes (insert 0 F) D₁ D₂} := by
  have hdense : Dense {x : ℝ | ∃ q : ℚ, (q : ℝ) = x} := Rat.denseRange_cast
  by_cases hr : Irrational r
  · have h1 : r ∈ interior {x : ℝ | (x : OnePoint ℝ) ∈
        fittingSlopes (insert 0 F) D₁ D₂} :=
      mem_interior_iff_mem_nhds.2 (eventually_mem_fittingSlopes h₁ h₂ hr h)
    refine closure_mono ?_ (hdense.open_subset_closure_inter isOpen_interior h1)
    rintro x ⟨hx, hq⟩
    exact ⟨hq, (interior_subset hx :)⟩
  have hrat : ∃ q : ℚ, (q : ℝ) = r := not_not.1 hr
  obtain ⟨x, hx, y, hy, ⟨i, j, hij, hi, hj⟩ | ⟨t, ht, hp, hn⟩⟩ := h
  · have hxy : x = ∞ ∧ y = ∞ := by
      fin_cases i <;> fin_cases j <;> simp_all
    exact subset_closure ⟨hrat, x, hx, y, hy, Or.inl ⟨1, 2, by decide, hxy⟩⟩
  obtain rfl : r = t 0 := OnePoint.coe_injective (ht 0)
  obtain rfl : x = t 1 := ht 1
  obtain rfl : y = t 2 := ht 2
  rw [Fin.sum_univ_three] at hp hn
  rcases lt_trichotomy (t 0 + t 1 + t 2) 0 with hs | hs | hs
  · have h1 : t 0 ∈ closure (Ioo (t 0) (-t 1 - t 2)) := by
      rw [closure_Ioo (by linarith)]
      exact left_mem_Icc.2 (by linarith)
    refine closure_minimal ?_ isClosed_closure h1
    refine (hdense.open_subset_closure_inter isOpen_Ioo).trans (closure_mono fun z hz => ⟨hz.2, ?_⟩)
    refine coe_mem_fittingSlopes hx hy (fun h => by linarith [hz.1.2]) fun _ => ?_
    obtain ⟨m, hm, a, ha, hle⟩ := hn hs
    have hlt : m * -z < a 0 := lt_of_lt_of_le
      (mul_lt_mul_of_pos_left (neg_lt_neg hz.1.1) (Nat.cast_pos.2 hm)) (hle 0).1
    refine ⟨m, hm, a, ha, fun j => ?_⟩
    fin_cases j
    · exact ⟨hlt.le, fun _ => hlt⟩
    · exact ⟨(hle 1).1, fun hj => (hle 1).2 (hj.resolve_left (by decide))⟩
    · exact ⟨(hle 2).1, fun hj => (hle 2).2 (hj.resolve_left (by decide))⟩
  · exact subset_closure ⟨hrat, coe_mem_fittingSlopes hx hy (fun h => by linarith) fun h => by
      linarith⟩
  · have h1 : t 0 ∈ closure (Ioo (-t 1 - t 2) (t 0)) := by
      rw [closure_Ioo (by linarith)]
      exact right_mem_Icc.2 (by linarith)
    refine closure_minimal ?_ isClosed_closure h1
    refine (hdense.open_subset_closure_inter isOpen_Ioo).trans (closure_mono fun z hz => ⟨hz.2, ?_⟩)
    refine coe_mem_fittingSlopes hx hy (fun _ => ?_) fun h => by linarith [hz.1.1]
    obtain ⟨m, hm, a, ha, hle⟩ := hp hs
    have hlt : m * z < a 0 := lt_of_lt_of_le
      (mul_lt_mul_of_pos_left hz.1.2 (Nat.cast_pos.2 hm)) (hle 0).1
    refine ⟨m, hm, a, ha, fun j => ?_⟩
    fin_cases j
    · exact ⟨hlt.le, fun _ => hlt⟩
    · exact ⟨(hle 1).1, fun hj => (hle 1).2 (hj.resolve_left (by decide))⟩
    · exact ⟨(hle 2).1, fun hj => (hle 2).2 (hj.resolve_left (by decide))⟩

/-- The slopes whose image under an integral change of basis lies in such a set are such a set. -/
theorem IsSlopeSet.preimage_smul {D : Set (OnePoint ℝ)} (h : IsSlopeSet D)
    (g : Matrix.GeneralLinearGroup (Fin 2) ℝ) (hg : ∀ i j, ∃ n : ℤ, g i j = n) :
    IsSlopeSet {x | g • x ∈ D} where
  isClosed := h.isClosed.preimage (continuous_smul_slope g)
  mem_nhds t ht hD := by
    choose n hn using hg
    have hdet := g.det_ne_zero
    rw [Matrix.det_fin_two] at hdet
    simp only [hn] at hdet
    have hlin : ∀ a b : ℚ, (a : ℝ) * t + b = 0 → a = 0 ∧ b = 0 := fun a b hab => by
      have ha : a = 0 := by
        by_contra ha
        refine ht ⟨-b / a, ?_⟩
        have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
        push_cast
        rw [div_eq_iff ha']
        linarith
      refine ⟨ha, ?_⟩
      rw [ha, Rat.cast_zero, zero_mul, zero_add] at hab
      exact_mod_cast hab
    have hden : g 1 0 * t + g 1 1 ≠ 0 := fun h0 => by
      rw [hn, hn] at h0
      obtain ⟨h1, h2⟩ := hlin (n 1 0) (n 1 1) (by exact_mod_cast h0)
      rw [Int.cast_eq_zero] at h1 h2
      rw [h1, h2] at hdet
      simp at hdet
    have hval : g • (t : OnePoint ℝ) =
        (((g 0 0 * t + g 0 1) / (g 1 0 * t + g 1 1) : ℝ) : OnePoint ℝ) := by
      rw [OnePoint.smul_some_eq_ite, if_neg hden]
    have hirr : Irrational ((g 0 0 * t + g 0 1) / (g 1 0 * t + g 1 1)) := by
      rintro ⟨q, hq⟩
      rw [eq_div_iff hden, hn, hn, hn, hn] at hq
      obtain ⟨h1, h2⟩ := hlin (q * n 1 0 - n 0 0) (q * n 1 1 - n 0 1) (by
        push_cast
        linarith)
      refine hdet ?_
      have h1' : (n 0 0 : ℝ) = q * n 1 0 := by exact_mod_cast (sub_eq_zero.1 h1).symm
      have h2' : (n 0 1 : ℝ) = q * n 1 1 := by exact_mod_cast (sub_eq_zero.1 h2).symm
      rw [h1', h2']
      ring
    refine (continuous_smul_slope g).continuousAt.preimage_mem_nhds ?_
    rw [hval]
    refine h.mem_nhds _ hirr ?_
    rwa [← hval]

end FurtherProofs.GraphManifold
