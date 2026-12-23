/-
Cusps on the frontier of the set of an edge go on to a neighbouring edge.
-/
import Canon.Lemmas.Kleinian.GeometricallyFinite.CuspRank
import Canon.Lemmas.Kleinian.Gluing.DomainPeriod
import Mathlib.Analysis.Complex.Convex

/-!
# Cusps go on to a neighbouring edge

In coordinates with a parabolic fixed point at `∞` a set on which the stabiliser of the point acts
cocompactly lies in a strip along the translation, unless the cusp has full rank.  If this is the
set left over at a vertex of a combination along a tree, the half-planes beside the strip lie in
sets of edges at the vertex, and these cannot both be the one set from which the cusp came: its
opposite would be a connected periodic set in the strip, which separates them.  So the cusp is on
the frontier of another, invariant, edge at the vertex.

## Main results

* `Kleinian.IsBoundedParabolicPoint.univ_or_strip`: full rank or a strip.
* `Kleinian.exists_adj_halfPlane_of_strip`: the half-planes beside the strip.
* `Kleinian.exists_adj_of_isBoundedParabolicPoint`: the cusp goes on.
-/

open Filter Topology Matrix Complex KleinMaskitCombination
open scoped MatrixGroups

noncomputable section

namespace Kleinian

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- **Full rank or a strip**: if the stabiliser of a parabolic fixed point acts cocompactly on
the rest of a set, then the cusp has full rank or in coordinates with the point at `∞` the set
lies in a strip along the translation of the parabolic element. -/
theorem IsBoundedParabolicPoint.univ_or_strip {Γ : Subgroup SL(2, ℂ)} [DiscreteTopology Γ]
    {Λ : Set (OnePoint ℂ)} {g τ : SL(2, ℂ)} (hτ : τ ∈ Γ)
    (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix : moebiusAtInfinity τ (moebiusAtInfinity g OnePoint.infty) =
      moebiusAtInfinity g OnePoint.infty)
    (hx : IsBoundedParabolicPoint Γ Λ (moebiusAtInfinity g OnePoint.infty)) :
    IsBoundedParabolicPoint Γ Set.univ (moebiusAtInfinity g OnePoint.infty) ∨
      ∃ M : ℝ, ∀ z : ℂ, moebiusAtInfinity g (z : OnePoint ℂ) ∈ Λ →
        |(z / ((g⁻¹ * τ * g) 0 0 * (g⁻¹ * τ * g) 0 1)).im| ≤ M := by
  refine or_iff_not_imp_left.2 fun huniv => ?_
  obtain ⟨-, K, hK, hxK, hcov⟩ := hx
  set v := (g⁻¹ * τ * g) 0 0 * (g⁻¹ * τ * g) 0 1 with hvdef
  have hv : v ≠ 0 := (parabolic_coordinates hpar hfix).2.2
  obtain ⟨M, hM⟩ := ((OnePoint.isClosed_iff_of_notMem (s := moebiusAtInfinity g ⁻¹' K) hxK).1
    (hK.isClosed.preimage (OnePoint.continuous_gl_smul _))).2.isBounded.exists_norm_le
  set x := moebiusAtInfinity g OnePoint.infty
  have hupper : ∀ δ, moebiusAtInfinity δ x = x → (g⁻¹ * δ * g) 1 0 = 0 := fun δ h => by
    rw [← moebiusAtInfinity_infty_iff, moebiusAtInfinity_mul, moebiusAtInfinity_mul, h,
      moebiusAtInfinity_inv_apply]
  -- the stabiliser consists of translations along the line and half turns with centres on one line
  have htrans : ∀ δ ∈ Γ, moebiusAtInfinity δ x = x → (g⁻¹ * δ * g) 0 0 ^ 2 = 1 →
      ((g⁻¹ * δ * g) 0 0 * (g⁻¹ * δ * g) 0 1 / v).im = 0 := fun δ hδ h h1 =>
    by_contra fun him => huniv
      (isBoundedParabolicPoint_univ_of_im_div_ne_zero hτ hδ hpar hfix (hupper δ h) h1 him)
  have hsign : ∀ δ ∈ Γ, moebiusAtInfinity δ x = x →
      (g⁻¹ * δ * g) 0 0 ^ 2 = 1 ∨ (g⁻¹ * δ * g) 0 0 ^ 2 = -1 := fun δ hδ h => by
    have him : ((g⁻¹ * δ * g) 0 0 ^ 2).im = 0 :=
      by_contra fun him => huniv (isBoundedParabolicPoint_univ_of_im_ne_zero hτ hδ hpar hfix h him)
    have hn : ‖(g⁻¹ * δ * g) 0 0 ^ 2‖ = 1 := by
      rw [norm_pow, norm_apply_zero_zero_eq_one hτ hδ hpar hfix h, one_pow]
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply, him, mul_zero, add_zero] at hn
    rcases mul_self_eq_one_iff.1 hn with e | e
    · exact Or.inl (Complex.ext (by simpa using e) (by simpa using him))
    · exact Or.inr (Complex.ext (by simpa using e) (by simpa using him))
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ δ ∈ Γ, moebiusAtInfinity δ x = x →
      (g⁻¹ * δ * g) 0 0 ^ 2 = -1 →
        ((g⁻¹ * δ * g) 0 0 * (g⁻¹ * δ * g) 0 1 / v).im = c := by
    by_cases h : ∃ δ ∈ Γ, moebiusAtInfinity δ x = x ∧ (g⁻¹ * δ * g) 0 0 ^ 2 = -1
    swap
    · exact ⟨0, fun δ hδ h₁ h₂ => absurd ⟨δ, hδ, h₁, h₂⟩ h⟩
    obtain ⟨δ₀, hδ₀, h₀, hs₀⟩ := h
    refine ⟨((g⁻¹ * δ₀ * g) 0 0 * (g⁻¹ * δ₀ * g) 0 1 / v).im, fun δ hδ h₁ h₂ => ?_⟩
    set d := g⁻¹ * δ * g with hd
    set d₀ := g⁻¹ * δ₀ * g with hd₀
    have hfix' : moebiusAtInfinity (δ * δ₀) x = x := by rw [moebiusAtInfinity_mul, h₀, h₁]
    have he : g⁻¹ * (δ * δ₀) * g = d * d₀ := by simp [d, d₀, mul_assoc]
    have hP0 : (d * d₀) 1 0 = 0 := he ▸ hupper _ hfix'
    have hP1 : (d * d₀) 0 0 ^ 2 = 1 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hupper δ₀ h₀,
        mul_zero, add_zero, mul_pow, h₂, hs₀]
      norm_num
    have hval : (d * d₀) 0 0 * (d * d₀) 0 1 = -(d₀ 0 0 * d₀ 0 1) + d 0 0 * d 0 1 := by
      have h := moebiusAtInfinity_coe_of_upper hP0 0
      rw [moebiusAtInfinity_mul, moebiusAtInfinity_coe_of_upper (hupper δ₀ h₀),
        moebiusAtInfinity_coe_of_upper (hupper δ h₁), OnePoint.coe_eq_coe, h₂, hs₀] at h
      linear_combination -h
    have := htrans (δ * δ₀) (mul_mem hδ hδ₀) hfix' (he ▸ hP1)
    rw [he, hval, add_div, Complex.add_im, neg_div, Complex.neg_im] at this
    linarith
  refine ⟨M / ‖v‖ + |c|, fun z hz => ?_⟩
  obtain ⟨δ, hδ, hδx, hmem⟩ := hcov _ hz fun e =>
    OnePoint.coe_ne_infty z (MulAction.injective (SpecialLinearGroup.toGL g) e)
  set d := g⁻¹ * δ * g with hd
  have hbound : ‖d 0 0 ^ 2 * z + d 0 0 * d 0 1‖ ≤ M := by
    refine hM _ ?_
    show moebiusAtInfinity g (_ : OnePoint ℂ) ∈ K
    rw [← moebiusAtInfinity_coe_of_upper (hupper δ hδx), ← moebiusAtInfinity_mul,
      show g * (g⁻¹ * δ * g) = δ * g by group, moebiusAtInfinity_mul]
    exact hmem
  have hle : |((d 0 0 ^ 2 * z + d 0 0 * d 0 1) / v).im| ≤ M / ‖v‖ := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_div]
    exact div_le_div_of_nonneg_right hbound (norm_nonneg _)
  rw [add_div, Complex.add_im] at hle
  rcases hsign δ hδ hδx with h | h
  · rw [h, one_mul, htrans δ hδ hδx h, add_zero] at hle
    linarith [abs_nonneg c]
  · rw [h, neg_one_mul, neg_div, Complex.neg_im, hc δ hδ hδx h] at hle
    have := abs_sub_le (z / v).im c 0
    rw [abs_sub_comm (z / v).im c, sub_zero, sub_zero] at this
    rw [show -(z / v).im + c = c - (z / v).im by ring] at hle
    linarith

/-- Two disjoint connected open sets of the plane cannot be a nonempty periodic set and a set
holding half-planes on both sides along the period. -/
theorem not_disjoint_of_periodic_of_halfPlanes {U V : Set ℂ} (hUo : IsOpen U) (hUc : IsConnected U)
    (hVo : IsOpen V) (hVc : IsConnected V) {v : ℂ} (hv : v ≠ 0)
    (hper : ∀ z, z + v ∈ V ↔ z ∈ V) {M : ℝ} (hU : ∀ z : ℂ, M < |(z / v).im| → z ∈ U) :
    ¬ Disjoint U V := by
  intro hd
  have hperZ : ∀ (n : ℤ) (z : ℂ), z + n * v ∈ V ↔ z ∈ V := fun n => by
    induction n with
    | zero => simp
    | succ i ih =>
      intro z
      rw [← ih z, ← hper (z + (i : ℤ) * v)]
      push_cast
      ring_nf
    | pred i ih =>
      intro z
      rw [← ih z, ← hper (z + ((-(i : ℤ) - 1 : ℤ) : ℂ) * v)]
      push_cast
      ring_nf
  have hstrip : ∀ z ∈ V, |(z / v).im| ≤ M := fun z hz =>
    not_lt.1 fun h => hd.notMem_of_mem_left (hU z h) hz
  obtain ⟨z, hz⟩ := hVc.nonempty
  obtain ⟨p, hp⟩ := (hVo.isConnected_iff_isPathConnected.1 hVc).joinedIn z hz _ ((hper z).2 hz)
  obtain ⟨γ, hγ, hγper, hval⟩ := Gluing.exists_periodic_extension p.continuous_extend (v := v)
    (by simp [p.extend_zero, p.extend_one])
  have hγV : ∀ t, γ t ∈ V := fun t => by
    obtain ⟨n, s, hs, e⟩ := hval t
    rw [e, hperZ, p.extend_apply hs]
    exact hp _
  have hM : 0 ≤ M := (abs_nonneg _).trans (hstrip z hz)
  have hi : ∀ a : ℝ, ((a : ℂ) * Complex.I * v / v).im = a := fun a => by
    rw [mul_div_cancel_right₀ _ hv]
    simp
  obtain ⟨q, hq⟩ := (hUo.isConnected_iff_isPathConnected.1 hUc).joinedIn
    (((-(M + 1) : ℝ) : ℂ) * Complex.I * v)
    (hU _ (by rw [hi, abs_neg, abs_of_pos] <;> linarith))
    (((M + 1 : ℝ) : ℂ) * Complex.I * v) (hU _ (by rw [hi, abs_of_pos] <;> linarith))
  obtain ⟨t, s, n, hts⟩ := Gluing.exists_eq_add_zsmul_of_periodic hv hγ q.continuous_extend hγper
    (fun t => by rw [q.extend_zero, hi]; linarith [abs_le.1 (hstrip _ (hγV t))])
    (fun t => by rw [q.extend_one, hi]; linarith [abs_le.1 (hstrip _ (hγV t))])
  have hsU : q.extend s ∈ U := by
    obtain ⟨s', hs'⟩ := (q.extend_range ▸ Set.mem_range_self s : q.extend s ∈ Set.range q)
    exact hs' ▸ hq s'
  exact hd.notMem_of_mem_left hsU ((hperZ n _).1 (hts ▸ hγV t))

/-- **A half-plane beside the strip lies in one invariant set.**  In coordinates with a parabolic
fixed point at `∞` let the set left over at a vertex lie in a strip along the translation.  Then the half-plane on the side of `ε` lies in the set of one edge at
the vertex, which has the point on its frontier and is invariant. -/
theorem exists_adj_halfPlane_of_strip {V W G : Type*} [Group W] [MulAction W V]
    [Group G] [MulAction G (OnePoint ℂ)] {T : SimpleGraph V} {ρ : W →* G}
    {D : V → V → Set (OnePoint ℂ)} (hP : IsTreePairing T ρ D) {v : V} {g τ : SL(2, ℂ)}
    (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix : moebiusAtInfinity τ (moebiusAtInfinity g OnePoint.infty) =
      moebiusAtInfinity g OnePoint.infty)
    (hnot : ∀ w, T.Adj v w → moebiusAtInfinity g OnePoint.infty ∉ D v w)
    (hperm : ∀ w, T.Adj v w → ∃ w', T.Adj v w' ∧ moebiusAtInfinity τ '' D v w = D v w')
    {M : ℝ} (hM : ∀ z : ℂ,
      moebiusAtInfinity g (z : OnePoint ℂ) ∈ {a | ∀ y, T.Adj v y → a ∉ D v y} →
        |(z / ((g⁻¹ * τ * g) 0 0 * (g⁻¹ * τ * g) 0 1)).im| ≤ M)
    {ε : ℂ} (hε : ε.im ≠ 0) :
    ∃ w, T.Adj v w ∧
      (∀ a : ℝ, M < a * |ε.im| → ∀ b : ℝ, moebiusAtInfinity g
        (((b + a * ε) * ((g⁻¹ * τ * g) 0 0 * (g⁻¹ * τ * g) 0 1) : ℂ) : OnePoint ℂ) ∈ D v w) ∧
      moebiusAtInfinity g OnePoint.infty ∈ frontier (D v w) ∧
      moebiusAtInfinity τ '' D v w = D v w := by
  set t := (g⁻¹ * τ * g) 0 0 * (g⁻¹ * τ * g) 0 1
  have ht : t ≠ 0 := (parabolic_coordinates hpar hfix).2.2
  have hτz : ∀ z : ℂ, moebiusAtInfinity τ (moebiusAtInfinity g (z : OnePoint ℂ)) =
      moebiusAtInfinity g ((z + t : ℂ) : OnePoint ℂ) := moebiusAtInfinity_parabolic hpar hfix
  let ψ : ℂ → OnePoint ℂ := fun z => moebiusAtInfinity g (z : OnePoint ℂ)
  have hψ : Continuous ψ := (OnePoint.continuous_gl_smul _).comp OnePoint.continuous_coe
  set S : Set ℂ := (fun p : ℝ × ℝ => (p.1 + p.2 * ε) * t) ''
    (Set.univ ×ˢ Set.Ioi (M / |ε.im|))
  have hε' : 0 < |ε.im| := abs_pos.2 hε
  have hS : IsPreconnected (ψ '' S) := ((isPreconnected_univ.prod isPreconnected_Ioi).image _
    (by fun_prop : Continuous fun p : ℝ × ℝ => ((p.1 : ℂ) + p.2 * ε) * t).continuousOn).image _
    hψ.continuousOn
  have hcover : ψ '' S ⊆ ⋃ w ∈ {w | T.Adj v w}, D v w := by
    rintro _ ⟨_, ⟨⟨b, a⟩, ⟨-, ha⟩, rfl⟩, rfl⟩
    have ha' : M < a * |ε.im| := (div_lt_iff₀ hε').1 ha
    by_contra hcon
    simp only [Set.mem_iUnion, exists_prop] at hcon
    have := hM _ fun y hy hmem => hcon ⟨y, hy, hmem⟩
    rw [mul_div_cancel_right₀ _ ht] at this
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
      add_zero, zero_add, abs_mul] at this
    have := le_abs_self a
    nlinarith
  obtain ⟨q₀, hq₀⟩ : (ψ '' S).Nonempty :=
    ⟨_, _, ⟨(0, M / |ε.im| + 1), ⟨trivial, Set.mem_Ioi.2 (by linarith)⟩, rfl⟩, rfl⟩
  obtain ⟨w, hw, hq₀w⟩ := Set.mem_iUnion₂.1 (hcover hq₀)
  have hsub : ψ '' S ⊆ D v w := by
    refine hS.subset_left_of_subset_union (hP.isOpen hw)
      (isOpen_biUnion fun w' (hw' : w' ∈ {w' | T.Adj v w' ∧ w' ≠ w}) => hP.isOpen hw'.1) ?_ ?_
      ⟨q₀, hq₀, hq₀w⟩
    · exact Set.disjoint_iUnion₂_right.2 fun w' hw' => hP.disjoint_of_ne hw hw'.1 hw'.2.symm
    · intro q hq
      obtain ⟨w', hw', hqw'⟩ := Set.mem_iUnion₂.1 (hcover hq)
      rcases eq_or_ne w' w with rfl | hne
      · exact Or.inl hqw'
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨w', ⟨hw', hne⟩, hqw'⟩)
  have hin : ∀ a : ℝ, M < a * |ε.im| → ∀ b : ℝ, ψ ((b + a * ε) * t) ∈ D v w := fun a ha b =>
    hsub ⟨_, ⟨(b, a), ⟨trivial, (div_lt_iff₀ hε').2 ha⟩, rfl⟩, rfl⟩
  refine ⟨w, hw, hin, ⟨?_, fun h => hnot w hw (interior_subset h)⟩, ?_⟩
  · have hlim : Tendsto (fun n : ℕ => ψ (((0 : ℝ) + ((n : ℝ) + M / |ε.im| + 1 : ℝ) * ε) * t))
        atTop (𝓝 (moebiusAtInfinity g OnePoint.infty)) := by
      refine ((OnePoint.continuous_gl_smul _).tendsto _).comp ?_
      refine OnePoint.tendsto_coe_infty.comp ?_
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded]
      have hε0 : ε ≠ 0 := fun e => hε (by simp [e])
      have hr : Tendsto (fun n : ℕ => |(n : ℝ) + M / |ε.im| + 1|) atTop atTop :=
        tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ _
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
      simpa only [Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_assoc] using hr.atTop_mul_const (show 0 < ‖ε‖ * ‖t‖ by positivity)
    refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n => hin _ ?_ 0)
    have := (n : ℕ).cast_nonneg (α := ℝ)
    rw [← div_lt_iff₀ hε']
    linarith
  · obtain ⟨w', hw', he⟩ := hperm w hw
    rcases eq_or_ne w' w with rfl | hne
    · exact he
    · obtain ⟨_, ⟨_, ⟨⟨b, a⟩, ⟨-, ha⟩, rfl⟩, rfl⟩⟩ := (⟨q₀, hq₀⟩ : (ψ '' S).Nonempty)
      have ha' := (div_lt_iff₀ hε').1 ha
      have h2 : moebiusAtInfinity τ (ψ ((b + a * ε) * t)) ∈ D v w := by
        have := hin a ha' (b + 1)
        show moebiusAtInfinity τ (moebiusAtInfinity g _) ∈ _
        rw [hτz]
        convert this using 4
        push_cast
        ring
      exact absurd (he ▸ ⟨_, hin a ha' b, rfl⟩ : moebiusAtInfinity τ (ψ ((b + a * ε) * t)) ∈
        D v w') ((hP.disjoint_of_ne hw hw' hne.symm).notMem_of_mem_left h2)

/-- **A cusp goes on.**  In a combination along a tree with connected sets, let a parabolic element
fix a point `x` on the frontier of the set of the edge `(v, u)`, carry that of `(u, v)` to itself
and permute the sets at `v`, and let `x` be bounded parabolic on the set left over at `v`.  Then
`x` is bounded parabolic on the whole sphere or is on the frontier of the set of another edge at
`v` that the element carries to itself. -/
theorem exists_adj_of_isBoundedParabolicPoint {V W G : Type*} [Group W] [MulAction W V]
    [Group G] [MulAction G (OnePoint ℂ)] {T : SimpleGraph V} {ρ : W →* G}
    {D : V → V → Set (OnePoint ℂ)} (hP : IsTreePairing T ρ D)
    (hconn : ∀ {a b}, T.Adj a b → IsConnected (D a b)) {Γ : Subgroup SL(2, ℂ)}
    [DiscreteTopology Γ] {u v : V} (huv : T.Adj u v) {x : OnePoint ℂ}
    (hxf : x ∈ frontier (D v u)) {τ : SL(2, ℂ)} (hτ : τ ∈ Γ)
    (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) (hfix : moebiusAtInfinity τ x = x)
    (hτD : moebiusAtInfinity τ '' D u v = D u v)
    (hperm : ∀ w, T.Adj v w → ∃ w', T.Adj v w' ∧ moebiusAtInfinity τ '' D v w = D v w')
    (hx : IsBoundedParabolicPoint Γ {a | ∀ y, T.Adj v y → a ∉ D v y} x) :
    IsBoundedParabolicPoint Γ Set.univ x ∨ ∃ w, T.Adj v w ∧ u ≠ w ∧ x ∈ frontier (D v w) ∧
      moebiusAtInfinity τ '' D v w = D v w := by
  obtain ⟨g, hg⟩ := exists_moebiusAtInfinity_infty_eq x
  change moebiusAtInfinity g OnePoint.infty = x at hg
  subst hg
  refine (hx.univ_or_strip hτ hpar hfix).imp_right fun ⟨M, hM⟩ => ?_
  set t := (g⁻¹ * τ * g) 0 0 * (g⁻¹ * τ * g) 0 1
  have ht : t ≠ 0 := (parabolic_coordinates hpar hfix).2.2
  have hτz : ∀ z : ℂ, moebiusAtInfinity τ (moebiusAtInfinity g (z : OnePoint ℂ)) =
      moebiusAtInfinity g ((z + t : ℂ) : OnePoint ℂ) := moebiusAtInfinity_parabolic hpar hfix
  let ψ : ℂ → OnePoint ℂ := fun z => moebiusAtInfinity g (z : OnePoint ℂ)
  have hψ : Continuous ψ := (OnePoint.continuous_gl_smul _).comp OnePoint.continuous_coe
  have hnot : ∀ w, T.Adj v w → moebiusAtInfinity g OnePoint.infty ∉ D v w := by
    intro w hw hmem
    obtain ⟨a, ha, hau⟩ := mem_closure_iff.1 hxf.1 _ (hP.isOpen hw) hmem
    rcases eq_or_ne w u with rfl | hne
    · exact hxf.2 ((hP.isOpen hw).interior_eq.symm ▸ hmem)
    · exact (hP.disjoint_of_ne hw huv.symm hne).notMem_of_mem_left ha hau
  obtain ⟨w, hw, hwin, hwf, hwτ⟩ := exists_adj_halfPlane_of_strip hP hpar hfix hnot hperm hM (ε := Complex.I) (by simp)
  obtain ⟨w', hw', hwin', hwf', hwτ'⟩ := exists_adj_halfPlane_of_strip hP hpar hfix hnot hperm hM (ε := -Complex.I) (by simp)
  by_cases h : w = u
  swap
  · exact ⟨w, hw, Ne.symm h, hwf, hwτ⟩
  by_cases h' : w' = u
  swap
  · exact ⟨w', hw', Ne.symm h', hwf', hwτ'⟩
  -- otherwise the opposite set would separate them
  exfalso
  subst h h'
  have hopen : ∀ {a b}, T.Adj a b → IsOpen (ψ ⁻¹' D a b) := fun hab => (hP.isOpen hab).preimage hψ
  have hψe : IsOpenEmbedding ψ :=
    (Deformation.moebiusHomeomorph g).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have hc : ∀ {a b}, T.Adj a b → moebiusAtInfinity g OnePoint.infty ∉ D a b →
      IsConnected (ψ ⁻¹' D a b) := by
    intro a b hab hni
    have himage : ψ '' (ψ ⁻¹' D a b) = D a b := Set.image_preimage_eq_of_subset fun p hp => by
      obtain ⟨q, rfl⟩ : ∃ q, moebiusAtInfinity g q = p := ⟨_, moebiusAtInfinity_apply_inv g p⟩
      induction q using OnePoint.rec with
      | infty => exact absurd hp hni
      | coe z => exact ⟨z, rfl⟩
    obtain ⟨p, hp⟩ := (hconn hab).nonempty
    rw [← himage] at hp
    obtain ⟨z, hz, -⟩ := hp
    exact ⟨⟨z, hz⟩, hψe.isInducing.isPreconnected_image.1
      (himage.symm ▸ (hconn hab).isPreconnected)⟩
  have hxuv : moebiusAtInfinity g OnePoint.infty ∉ D w' v := fun hmem => by
    obtain ⟨a, ha, hau⟩ := mem_closure_iff.1 hxf.1 _ (hP.isOpen huv) hmem
    exact (hP.disjoint huv).notMem_of_mem_left ha hau
  refine not_disjoint_of_periodic_of_halfPlanes (hopen huv.symm) (hc huv.symm (hnot _ huv.symm))
    (hopen huv) (hc huv hxuv) ht (M := M) (fun z => ?_) (fun z hz => ?_)
    ((hP.disjoint huv.symm).preimage ψ)
  · simp only [ψ, Set.mem_preimage]
    rw [← hτz]
    constructor
    · intro h
      rw [← hτD] at h
      obtain ⟨a, ha, e⟩ := h
      rwa [← MulAction.injective (SpecialLinearGroup.toGL τ) e]
    · exact fun h => hτD ▸ ⟨_, h, rfl⟩
  · rcases lt_or_ge 0 (z / t).im with hpos | hneg
    · have := hwin (z / t).im (by rwa [Complex.I_im, abs_one, mul_one, ← abs_of_pos hpos])
        (z / t).re
      rwa [Complex.re_add_im, div_mul_cancel₀ z ht] at this
    · have := hwin' (-(z / t).im) (by
        rw [Complex.neg_im, Complex.I_im, abs_neg, abs_one, mul_one, ← abs_of_nonpos hneg]
        exact hz) (z / t).re
      rwa [Complex.ofReal_neg, neg_mul_neg, Complex.re_add_im, div_mul_cancel₀ z ht] at this

end Kleinian
