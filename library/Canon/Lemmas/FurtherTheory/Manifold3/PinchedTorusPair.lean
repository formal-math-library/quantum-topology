/-
The thickened one-holed torus pinched along two curves which meet once.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.HoledTorusPair
import Canon.Lemmas.TopManifold.OpenEmbedding
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# A pinched pair

In the one-holed torus times an interval, take an annulus around one curve out of the top and an
annulus around a curve which meets the first one once out of the bottom.  What is left of the two
ends is an incompressible subsurface made of two pairs of pants, and the rest of the boundary is
made of three annuli.

## Main results

* `FurtherTheory.isTopologicalManifold_pinchedSides`.
* `FurtherTheory.isPi1Injective_pinchedSides`.
* `FurtherTheory.false_of_involution_pinchedSides`.
-/

open Set Metric Topology TopManifold Manifold3

namespace FurtherTheory

/-- The one-holed torus times an interval. -/
abbrev TorusBlock : Type := HoledTorus.Surface × unitInterval

/-- The top without an annulus around the curve `v = 1`, and the bottom without an annulus around
the curve `u = 1`. -/
def pinchedSides : Set TorusBlock :=
  {p | (p.2 = 1 ∧ (p.1.1.2 : ℂ).re ≤ 1 / 2) ∨ (p.2 = 0 ∧ (p.1.1.1 : ℂ).re ≤ 1 / 2)}

theorem isClosed_pinchedSides : IsClosed pinchedSides := by
  have h1 : Continuous fun p : TorusBlock => (p.1.1.2 : ℂ).re := by fun_prop
  have h2 : Continuous fun p : TorusBlock => (p.1.1.1 : ℂ).re := by fun_prop
  exact ((isClosed_eq continuous_snd continuous_const).inter
    (isClosed_le h1 continuous_const)).union
    ((isClosed_eq continuous_snd continuous_const).inter (isClosed_le h2 continuous_const))

theorem pinchedSides_subset_boundary : pinchedSides ⊆ boundary 3 TorusBlock := by
  have h := HoledTorus.isTopologicalManifold_surface.boundary_prod_unitInterval
  change boundary 3 TorusBlock = _ at h
  rw [h]
  rintro p (⟨hp, -⟩ | ⟨hp, -⟩)
  exacts [Or.inr (Or.inr hp), Or.inr (Or.inl hp)]

/-! ### The pair of pants -/

/-- The one-holed torus without an annulus around the curve `v = 1`. -/
abbrev PinchedTorus : Type := {q : HoledTorus.Surface // (q.1.2 : ℂ).re ≤ 1 / 2}

/-- The arc of the circle on the left of the line `Re = 1 / 2`. -/
noncomputable def leftArc (s : unitInterval) : Circle :=
  Circle.exp (Real.pi / 3 + 4 * Real.pi / 3 * s)

theorem continuous_leftArc : Continuous leftArc := by
  unfold leftArc
  fun_prop

theorem injective_leftArc : Function.Injective leftArc := fun s t h => by
  have hπ := Real.pi_pos
  have hs := s.2.1
  have hs' := s.2.2
  have ht := t.2.1
  have ht' := t.2.2
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 : (4 / 3 * ((s : ℝ) - t)) * Real.pi = (2 * m) * Real.pi := by linarith
  have h2 := mul_right_cancel₀ hπ.ne' h1
  have h3 : (m : ℝ) < 1 := by linarith
  have h4 : (-1 : ℝ) < m := by linarith
  obtain rfl : m = 0 := by
    have h5 : m < 1 := by exact_mod_cast h3
    have h6 : -1 < m := by exact_mod_cast h4
    omega
  exact Subtype.ext (by push_cast at h2; linarith)

/-- An angle between `0` and `2π` whose cosine is at most `1 / 2`. -/
theorem mem_Icc_of_cos_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * Real.pi) (h : Real.cos θ ≤ 1 / 2) :
    θ ∈ Icc (Real.pi / 3) (5 * Real.pi / 3) := by
  have hπ := Real.pi_pos
  rw [← Real.cos_pi_div_three] at h
  constructor
  · by_contra hlt
    exact absurd h (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith) (not_le.1 hlt)))
  · by_contra hlt
    rw [← Real.cos_two_pi_sub θ] at h
    exact absurd h (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith)
      (by linarith [not_le.1 hlt])))

theorem cos_le_of_mem_Icc {θ : ℝ} (h : θ ∈ Icc (Real.pi / 3) (5 * Real.pi / 3)) :
    Real.cos θ ≤ 1 / 2 := by
  have hπ := Real.pi_pos
  rw [← Real.cos_pi_div_three]
  rcases le_total θ Real.pi with h1 | h1
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h1 h.1
  · rw [← Real.cos_two_pi_sub θ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith [h.2])

theorem range_leftArc : range leftArc = {v : Circle | (v : ℂ).re ≤ 1 / 2} := by
  have hπ := Real.pi_pos
  ext v
  constructor
  · rintro ⟨s, rfl⟩
    show (Circle.exp (Real.pi / 3 + 4 * Real.pi / 3 * s) : ℂ).re ≤ 1 / 2
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have h0 := mul_nonneg hπ.le s.2.1
    have h1 := mul_le_mul_of_nonneg_left s.2.2 hπ.le
    exact cos_le_of_mem_Icc ⟨by linarith, by linarith⟩
  · intro hv
    obtain ⟨θ, h0, h1, rfl⟩ : ∃ θ, 0 ≤ θ ∧ θ ≤ 2 * Real.pi ∧ Circle.exp θ = v := by
      have h1 := Complex.arg_le_pi (v : ℂ)
      have h2 := Complex.neg_pi_lt_arg (v : ℂ)
      rcases le_total 0 (Complex.arg v) with h | h
      · exact ⟨Complex.arg v, h, by linarith, Circle.exp_arg v⟩
      · exact ⟨Complex.arg v + 2 * Real.pi, by linarith, by linarith, by
          rw [Circle.periodic_exp, Circle.exp_arg]⟩
    have hcos : Real.cos θ ≤ 1 / 2 := by
      have h : (Circle.exp θ : ℂ).re ≤ 1 / 2 := hv
      rwa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h
    obtain ⟨h2, h3⟩ := mem_Icc_of_cos_le h0 h1 hcos
    refine ⟨⟨(θ - Real.pi / 3) / (4 * Real.pi / 3), div_nonneg (by linarith) (by positivity), ?_⟩,
      ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · show Circle.exp _ = _
      congr 1
      show Real.pi / 3 + 4 * Real.pi / 3 * ((θ - Real.pi / 3) / (4 * Real.pi / 3)) = θ
      rw [mul_div_cancel₀ _ (by positivity)]
      ring

/-- The one-holed torus without the annulus is a surface, a pair of pants. -/
theorem isTopologicalManifold_pinchedTorus : IsTopologicalManifold 2 PinchedTorus := by
  have := HoledTorus.compactSpace_surface
  have hre : Continuous fun q : HoledTorus.Surface => (q.1.2 : ℂ).re := by fun_prop
  have : CompactSpace PinchedTorus :=
    isCompact_iff_compactSpace.1 (isClosed_le hre continuous_const).isCompact
  refine isTopologicalManifold_of_compactSpace fun x => ?_
  by_cases hx : (x.1.1.2 : ℂ).re < 1 / 2
  · have hU : IsOpen {q : HoledTorus.Surface | (q.1.2 : ℂ).re < 1 / 2} :=
      isOpen_lt hre continuous_const
    let f : {q : HoledTorus.Surface | (q.1.2 : ℂ).re < 1 / 2} → PinchedTorus :=
      fun q => ⟨q.1, le_of_lt q.2⟩
    have hf : IsOpenEmbedding f := by
      refine ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val .subtypeVal, ?_⟩
      rw [show range f = Subtype.val ⁻¹' {q : HoledTorus.Surface | (q.1.2 : ℂ).re < 1 / 2} from
        ext fun q => ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun hq => ⟨⟨q.1, hq⟩, rfl⟩⟩]
      exact hU.preimage continuous_subtype_val
    exact (HoledTorus.isTopologicalManifold_surface.of_isOpen hU).exists_halfSpace_chart_apply hf
      ⟨x.1, hx⟩
  · have hx' : 0 < (x.1.1.2 : ℂ).re := lt_of_lt_of_le (by norm_num) (not_lt.1 hx)
    have harc := continuous_leftArc
    let U : Set (Circle × unitInterval) := {y | 0 < (leftArc y.2 : ℂ).re}
    have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
    have hmem : ∀ t, (leftArc t : ℂ).re ≤ 1 / 2 := fun t => range_leftArc.subset ⟨t, rfl⟩
    let f : U → PinchedTorus := fun y => ⟨⟨(y.1.1, leftArc y.1.2), Or.inr (le_of_lt y.2)⟩, hmem _⟩
    have hf : IsOpenEmbedding f := by
      refine ⟨IsEmbedding.of_comp (by fun_prop) (g := fun q : PinchedTorus => q.1.1) (by fun_prop)
        ((IsEmbedding.id.prodMap (continuous_leftArc.isClosedEmbedding
          injective_leftArc).isEmbedding).comp .subtypeVal), ?_⟩
      have e : range f = {q : PinchedTorus | 0 < (q.1.1.2 : ℂ).re} := by
        ext q
        constructor
        · rintro ⟨y, rfl⟩
          exact y.2
        · intro hq
          obtain ⟨t, ht⟩ := range_leftArc.superset q.2
          exact ⟨⟨(q.1.1.1, t), show 0 < (leftArc t : ℂ).re from ht ▸ hq⟩,
            Subtype.ext (Subtype.ext (Prod.ext rfl ht))⟩
      exact e ▸ isOpen_lt continuous_const (by fun_prop)
    obtain ⟨t, ht⟩ := range_leftArc.superset x.2
    have h := ((CharacteristicPairExamples.isTopologicalManifold_circle_prod_unitInterval).of_isOpen
      hU).exists_halfSpace_chart_apply hf ⟨(x.1.1.1, t), show 0 < (leftArc t : ℂ).re from ht ▸ hx'⟩
    rwa [show f ⟨(x.1.1.1, t), _⟩ = x from Subtype.ext (Subtype.ext (Prod.ext rfl ht))] at h

/-- The subsurface is a surface. -/
theorem isTopologicalManifold_pinchedSides : IsTopologicalManifold 2 ↥pinchedSides := by
  have := HoledTorus.compactSpace_surface
  have : CompactSpace ↥pinchedSides := isCompact_iff_compactSpace.1 isClosed_pinchedSides.isCompact
  refine isTopologicalManifold_of_compactSpace fun x => ?_
  rcases x.2 with ⟨h, hx⟩ | ⟨h, hx⟩
  · let f : PinchedTorus → ↥pinchedSides := fun q => ⟨(q.1, 1), Or.inl ⟨rfl, q.2⟩⟩
    have hf : IsOpenEmbedding f := by
      refine ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
        ((isEmbedding_prodMkLeft 1).comp .subtypeVal), ?_⟩
      have e : range f = {x : ↥pinchedSides | x.1.2 ≠ 0} := by
        ext y
        constructor
        · rintro ⟨q, rfl⟩
          exact one_ne_zero
        · intro hy
          obtain ⟨h1, h2⟩ := y.2.resolve_right fun h => hy h.1
          exact ⟨⟨y.1.1, h2⟩, Subtype.ext (Prod.ext rfl h1.symm)⟩
      exact e ▸ isOpen_ne_fun (by fun_prop) continuous_const
    have h1 := isTopologicalManifold_pinchedTorus.exists_halfSpace_chart_apply hf ⟨x.1.1, hx⟩
    rwa [show f ⟨x.1.1, hx⟩ = x from Subtype.ext (Prod.ext rfl h.symm)] at h1
  · let f : PinchedTorus → ↥pinchedSides := fun q => ⟨(HoledTorus.swap q.1, 0), Or.inr ⟨rfl, q.2⟩⟩
    have hf : IsOpenEmbedding f := by
      refine ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
        ((isEmbedding_prodMkLeft 0).comp (HoledTorus.swap.isEmbedding.comp .subtypeVal)), ?_⟩
      have e : range f = {x : ↥pinchedSides | x.1.2 ≠ 1} := by
        ext y
        constructor
        · rintro ⟨q, rfl⟩
          exact zero_ne_one
        · intro hy
          obtain ⟨h1, h2⟩ := y.2.resolve_left fun h => hy h.1
          exact ⟨⟨HoledTorus.swap y.1.1, h2⟩, Subtype.ext (Prod.ext rfl h1.symm)⟩
      exact e ▸ isOpen_ne_fun (by fun_prop) continuous_const
    have h1 := isTopologicalManifold_pinchedTorus.exists_halfSpace_chart_apply hf
      ⟨HoledTorus.swap x.1.1, hx⟩
    rwa [show f ⟨HoledTorus.swap x.1.1, hx⟩ = x from Subtype.ext (Prod.ext rfl h.symm)] at h1

/-! ### Fundamental groups -/

/-- A disc in the one-holed torus with its boundary in the pair of pants can be moved into it, by
cutting off the angle of its second coordinate. -/
theorem exists_disc_pinchedTorus {d : closedBall (0 : ℂ) 1 → HoledTorus.Surface} (hd : Continuous d)
    (hb : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ((d z).1.2 : ℂ).re ≤ 1 / 2) :
    ∃ g : closedBall (0 : ℂ) 1 → HoledTorus.Surface, Continuous g ∧
      (∀ z, ((g z).1.2 : ℂ).re ≤ 1 / 2) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g z = d z := by
  have hπ := Real.pi_pos
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨F, hF⟩ := Bruschlinsky.isNull_of_contractibleSpace
    (⟨fun z => (d z).1.2, by fun_prop⟩ : C(closedBall (0 : ℂ) 1, Circle))
  have hF' : ∀ z (k : ℤ), (d z).1.2 = Circle.exp (F z + k * (2 * Real.pi)) := fun z k => by
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    exact hF z
  have hcos : ∀ z (k : ℤ), Real.cos (F z + k * (2 * Real.pi)) = ((d z).1.2 : ℂ).re := fun z k => by
    rw [hF' z k, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  -- the angle on the boundary stays between two multiples of `2π`
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ u : Circle,
      F (Circle.toClosedBall u) + k * (2 * Real.pi) ∈ Icc (Real.pi / 3) (5 * Real.pi / 3) := by
    let k : ℤ := -⌊F (Circle.toClosedBall 1) / (2 * Real.pi)⌋
    let c : Circle → ℝ := fun u => F (Circle.toClosedBall u) + k * (2 * Real.pi)
    have hc : Continuous c := by fun_prop
    have hle : ∀ u, Real.cos (c u) ≤ 1 / 2 := fun u =>
      (hcos _ k).trans_le (hb _ (Circle.norm_coe u))
    have h2π : 0 < 2 * Real.pi := by positivity
    have h0 : 0 ≤ c 1 := by
      have h := Int.floor_le (F (Circle.toClosedBall 1) / (2 * Real.pi))
      rw [le_div_iff₀ h2π] at h
      simp only [c, k]
      push_cast
      linarith
    have h1 : c 1 ≤ 2 * Real.pi := by
      have h := (Int.lt_floor_add_one (F (Circle.toClosedBall 1) / (2 * Real.pi))).le
      rw [div_le_iff₀ h2π] at h
      simp only [c, k]
      push_cast
      linarith
    refine ⟨k, fun u => mem_Icc_of_cos_le ?_ ?_ (hle u)⟩
    · by_contra h
      obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨u, (not_le.1 h).le⟩ ⟨1, h0⟩
      have := hle w
      rw [hw, Real.cos_zero] at this
      norm_num at this
    · by_contra h
      obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨1, h1⟩ ⟨u, (not_le.1 h).le⟩
      have := hle w
      rw [hw, Real.cos_two_pi] at this
      norm_num at this
  let θ : closedBall (0 : ℂ) 1 → ℝ := fun z =>
    max (Real.pi / 3) (min (5 * Real.pi / 3) (F z + k * (2 * Real.pi)))
  have hθ : Continuous θ := by fun_prop
  have hθI : ∀ z, θ z ∈ Icc (Real.pi / 3) (5 * Real.pi / 3) := fun z =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hre : ∀ z, (Circle.exp (θ z) : ℂ).re = Real.cos (θ z) := fun z => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hfix : ∀ z, F z + k * (2 * Real.pi) ∈ Icc (Real.pi / 3) (5 * Real.pi / 3) →
      Circle.exp (θ z) = (d z).1.2 := fun z hz => by
    rw [hF' z k]
    simp only [θ, min_eq_right hz.2, max_eq_right hz.1]
  have hmem : ∀ z, 0 ≤ ((d z).1.1 : ℂ).re ∨ 0 ≤ (Circle.exp (θ z) : ℂ).re := fun z => by
    by_cases hz : F z + k * (2 * Real.pi) ∈ Icc (Real.pi / 3) (5 * Real.pi / 3)
    · rw [hfix z hz]
      exact (d z).2
    · refine Or.inr ((hre z).symm ▸ ?_)
      have h : θ z = Real.pi / 3 ∨ θ z = 5 * Real.pi / 3 := by
        rcases not_and_or.1 hz with h | h
        · exact Or.inl (max_eq_left ((min_le_right _ _).trans (not_le.1 h).le))
        · refine Or.inr ?_
          simp only [θ, min_eq_left (not_le.1 h).le]
          exact max_eq_right (by linarith)
      rcases h with h | h
      · rw [h, Real.cos_pi_div_three]
        norm_num
      · rw [h, ← Real.cos_two_pi_sub, show 2 * Real.pi - 5 * Real.pi / 3 = Real.pi / 3 by ring,
          Real.cos_pi_div_three]
        norm_num
  refine ⟨fun z => ⟨((d z).1.1, Circle.exp (θ z)), hmem z⟩,
    Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (Circle.exp.continuous.comp hθ)) hmem,
    fun z => ?_, fun z hz => ?_⟩
  · exact (hre z).trans_le (cos_le_of_mem_Icc (hθI z))
  · have h := hk (Circle.ofNormOne z hz)
    rw [Circle.toClosedBall_ofNormOne z hz] at h
    exact Subtype.ext (Prod.ext rfl (hfix z h))

/-- The subsurface is incompressible: a disc with its boundary in one of the two pairs of pants can
be moved into that pair of pants. -/
theorem isPi1Injective_pinchedSides : IsPi1Injective pinchedSides := by
  refine isPi1Injective_of_forall_exists_extension fun d hd hb => ?_
  have hd1 : Continuous fun z => (d z).1 := by fun_prop
  have hmem : ∀ u : Circle, d (Circle.toClosedBall u) ∈ pinchedSides := fun u =>
    hb _ (Circle.norm_coe u)
  obtain ⟨e, he, hde⟩ := CharacteristicPairExamples.exists_end_eq
    (f := fun u : Circle => d (Circle.toClosedBall u)) (hd.comp Circle.toClosedBall.continuous)
    fun u => (hmem u).elim (fun h => Or.inr h.1) fun h => Or.inl h.1
  have hde' : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (d z).2 = e := fun z hz => by
    have h := hde (Circle.ofNormOne z hz)
    rwa [Circle.toClosedBall_ofNormOne z hz] at h
  rcases he with rfl | rfl
  · obtain ⟨g, hg, hre, hgd⟩ := exists_disc_pinchedTorus (HoledTorus.swap.continuous.comp hd1)
      fun z hz => ((hb z hz).resolve_left fun h => zero_ne_one ((hde' z hz).symm.trans h.1)).2
    refine ⟨fun z => (HoledTorus.swap (g z), 0), by fun_prop, ?_, fun z hz => ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact Or.inr ⟨rfl, hre z⟩
    · refine Prod.ext ?_ (hde' z hz).symm
      show HoledTorus.swap (g z) = _
      rw [hgd z hz]
      rfl
  · obtain ⟨g, hg, hre, hgd⟩ := exists_disc_pinchedTorus hd1
      fun z hz => ((hb z hz).resolve_right fun h => one_ne_zero ((hde' z hz).symm.trans h.1)).2
    refine ⟨fun z => (g z, 1), by fun_prop, ?_, fun z hz => Prod.ext (hgd z hz) (hde' z hz).symm⟩
    rintro _ ⟨z, rfl⟩
    exact Or.inl ⟨rfl, hre z⟩

/-! ### The thickened torus is no interval bundle over the subsurface -/

/-- A map to the circle which stays on the left of the line `Re = 1 / 2` has a logarithm. -/
theorem isNull_of_re_le {X : Type*} [TopologicalSpace X] {f : C(X, Circle)}
    (hf : ∀ x, (f x : ℂ).re ≤ 1 / 2) : Bruschlinsky.IsNull f := by
  have he := (continuous_leftArc.isClosedEmbedding injective_leftArc).isEmbedding
  choose g hg using fun x => range_leftArc.superset (hf x)
  have hgc : Continuous g := he.continuous_iff.2 (by
    rw [show leftArc ∘ g = f from funext hg]
    exact f.continuous)
  exact ⟨⟨fun x => Real.pi / 3 + 4 * Real.pi / 3 * g x, by fun_prop⟩, fun x => (hg x).symm⟩

/-- **No interval bundle.**  Its segments would have to join the two pairs of pants, in which
different loops of the torus survive. -/
theorem false_of_involution_pinchedSides {E : Set TorusBlock} (hE : E = pinchedSides) {τ : ↥E → ↥E}
    {h : ↥E × unitInterval → TorusBlock} (hτ : Continuous τ) (hne : ∀ x, τ x ≠ x)
    (hh : Continuous h) (hcl : IsClosedMap h) (h1 : ∀ x, h (x, 1) = x)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hr : range h = univ) : False := by
  subst hE
  have := connectedSpace_holedTorus
  have hinv : ∀ x, τ (τ x) = x := fun x => by
    have h1 : h (τ x, 0) = h (x, 0) := ((hinj x (τ x) 0 0).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩).symm
    exact (((hinj _ _ _ _).1 h1).2.resolve_left (hne x)).2.symm
  -- the points of the top which are joined to the top
  let B : Set ↥pinchedSides := {x | x.1.2 = 1 ∧ (τ x).1.2 = 1}
  have hB : IsClosed B := (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const)
  have hend : ∀ x : ↥pinchedSides, x.1.2 = 1 ∨ x.1.2 = 0 := fun x => x.2.imp And.left And.left
  have hBc : IsClosed Bᶜ := by
    have e : Bᶜ = {x | x.1.2 = 0} ∪ {x | (τ x).1.2 = 0} := by
      ext x
      have h0 : ∀ y : ↥pinchedSides, ¬ y.1.2 = 1 ↔ y.1.2 = 0 := fun y =>
        ⟨(hend y).resolve_left, fun h h' => zero_ne_one (h.symm.trans h')⟩
      show ¬ (_ ∧ _) ↔ _ ∨ _
      rw [not_and_or, h0, h0]
      exact Iff.rfl
    exact e ▸ (isClosed_eq (by fun_prop) continuous_const).union
      (isClosed_eq (by fun_prop) continuous_const)
  -- their segments are a part of the whole which is open and closed, and not all
  let U : Set TorusBlock := h '' (Prod.fst ⁻¹' B)
  have hU : IsClopen U := by
    refine ⟨hcl _ (hB.preimage continuous_fst), ?_⟩
    rw [show U = (h '' (Prod.fst ⁻¹' Bᶜ))ᶜ from ?_]
    · exact (hcl _ (hBc.preimage continuous_fst)).isOpen_compl
    ext p
    constructor
    · rintro ⟨⟨x, s⟩, hx, rfl⟩ ⟨⟨y, t⟩, hy, e⟩
      rcases ((hinj _ _ _ _).1 e).2 with rfl | ⟨-, rfl⟩
      · exact hy hx
      · have h2 : (τ (τ y)).1.2 = 1 := hx.2
        exact hy ⟨hinv y ▸ h2, hx.1⟩
    · intro hp
      obtain ⟨⟨x, s⟩, rfl⟩ := hr.superset (mem_univ p)
      by_contra hx
      exact hp ⟨(x, s), fun hxB => hx ⟨(x, s), hxB, rfl⟩, rfl⟩
  have hUe : U = ∅ := (isClopen_iff.1 hU).resolve_right fun e => by
    let y : ↥pinchedSides := ⟨(⟨(-1, 1), Or.inr (by simp)⟩, 0), Or.inr ⟨rfl, by norm_num⟩⟩
    obtain ⟨⟨x, s⟩, hx, hxy⟩ := e.superset (mem_univ (h (y, 1)))
    obtain ⟨rfl, rfl | ⟨h0, -⟩⟩ := (hinj _ _ _ _).1 hxy
    exacts [zero_ne_one hx.1, one_ne_zero h0]
  have hτ0 : ∀ x : ↥pinchedSides, x.1.2 = 1 → ((τ x).1.1.1.1 : ℂ).re ≤ 1 / 2 := fun x hx => by
    rcases (τ x).2 with h2 | h2
    · exact absurd ⟨(x, 1), ⟨hx, h2.1⟩, rfl⟩ (eq_empty_iff_forall_notMem.1 hUe (h (x, 1)))
    · exact h2.2
  -- the loop `v = i` of the top is homotopic in the thickened torus to a loop of the bottom
  let γ : C(Circle, ↥pinchedSides) := ⟨fun z => ⟨(⟨(z, Circle.exp (Real.pi / 2)), Or.inr (by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two])⟩, 1), Or.inl ⟨rfl, by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two]
      norm_num⟩⟩, by fun_prop⟩
  let τγ : C(Circle, ↥pinchedSides) := ⟨fun z => τ (γ z), by fun_prop⟩
  have hmid : ∀ δ : C(Circle, ↥pinchedSides),
      ContinuousMap.Homotopic ⟨fun z => (h (δ z, 0)).1.1.1, by fun_prop⟩
        ⟨fun z => (δ z).1.1.1.1, by fun_prop⟩ := fun δ =>
    ⟨{ toFun := fun p => (h (δ p.2, p.1)).1.1.1
       continuous_toFun := by fun_prop
       map_zero_left := fun _ => rfl
       map_one_left := fun z => congrArg (fun x : TorusBlock => x.1.1.1) (h1 (δ z)) }⟩
  have h2 : Bruschlinsky.IsNull (⟨fun z => (τγ z).1.1.1.1, by fun_prop⟩ : C(Circle, Circle)) :=
    isNull_of_re_le fun z => hτ0 (γ z) rfl
  have h3 := (Bruschlinsky.isNull_iff_of_homotopic (hmid τγ)).2 h2
  have h4 : Bruschlinsky.IsNull (ContinuousMap.id Circle) := by
    refine (Bruschlinsky.isNull_iff_of_homotopic (hmid γ)).1 ?_
    convert h3 using 1
    ext z
    exact congrArg (fun x : TorusBlock => (x.1.1.1 : ℂ))
      ((hinj (γ z) (τ (γ z)) 0 0).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
  rw [Bruschlinsky.isNull_iff_degree_eq_zero, Circle.degree_id] at h4
  exact one_ne_zero h4

end FurtherTheory
