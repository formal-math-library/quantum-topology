/-
The sheets of the curves of plane pictures and the map of a dot on a parallel.
-/
import Canon.Lemmas.FurtherNotions.Models.CableDots.Relations.Straight
import Canon.Models.StatementNotions.Shapes.StrandDot

/-!
# Sheets and dots

Each curve of a picture sweeps an open annulus in the surface of a diagram of the picture, its
sheet.  The sheets are connected sets of interior points, each open in the surface and connected
without any of its points, and those of different curves are apart.  A dot on the straight
picture has a map that depends on its sheet only, the map of a dot on a parallel.

## Main definitions and results

* `FoamCat.KirbyColour.curveSheet`: the sheets, with their properties.
* `FoamCat.KirbyColour.parallelDot`: the map of a dot on a parallel.
* `FoamCat.KirbyColour.dotMap_eq_parallelDot`: every dot on its sheet gives it.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

attribute [local instance] Lasagna.optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L)
  {m m' : Fin n → ℕ} {κ : Type} {comp : κ → Fin n} {d : ℝ} {c : κ → ℝ → ℝ × ℝ}

/-- The point swept at the time `t` by the point `u` of a curve. -/
def sweptPoint (d : ℝ) (i : Fin n) (e : ℝ → ℝ × ℝ) (q : ℝ × ℝ) : E4 :=
  Lasagna.shellMap T.toSphere i (levelRadius d (e q.1).1, q.2, ((e q.1).2 : ℂ))

/-- **The sheet** of the curve `e` along the `i`-th component. -/
def curveSheet (d : ℝ) (i : Fin n) (e : ℝ → ℝ × ℝ) : Set E4 :=
  sweptPoint T d i e '' Ioo 0 1 ×ˢ univ

variable {T}

theorem norm_sweptPoint (d : ℝ) (i : Fin n) (e : ℝ → ℝ × ℝ) (q : ℝ × ℝ) :
    ‖sweptPoint T d i e q‖ = levelRadius d (e q.1).1 := by
  rw [sweptPoint, Lasagna.Shape.norm_shellMap, abs_of_pos (levelRadius_pos _ _)]

theorem continuous_sweptPoint (i : Fin n) {e : ℝ → ℝ × ℝ} (he : Continuous e) :
    Continuous (sweptPoint T d i e) :=
  (Lasagna.contDiff_shellMap T.toSphere i).continuous.comp
    (((continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_levelRadius d x).continuousAt).comp (he.comp continuous_fst).fst).prodMk
      (continuous_snd.prodMk (Complex.continuous_ofReal.comp (he.comp continuous_fst).snd)))

/-- Swept points are equal only for one curve, one parameter and equal angles. -/
theorem IsPlanar.sweptPoint_inj (h : IsPlanar d m m' comp c) {α β : κ} {q q' : ℝ × ℝ}
    (hq : q.1 ∈ Icc (0 : ℝ) 1) (hq' : q'.1 ∈ Icc (0 : ℝ) 1)
    (e : sweptPoint T d (comp α) (c α) q = sweptPoint T d (comp β) (c β) q') :
    α = β ∧ q.1 = q'.1 ∧ ∃ k : ℤ, q.2 = q'.2 + k * (2 * Real.pi) := by
  obtain ⟨hi, hρ, hz, hk⟩ :=
    Lasagna.eq_of_shellMap_eq T.toSphere (levelRadius_pos _ _) (levelRadius_pos _ _) e
  obtain ⟨hab, huv⟩ := h.injective α β _ hq _ hq' hi
    (Prod.ext ((levelRadius_strictMono d).injective hρ) (Complex.ofReal_injective hz))
  exact ⟨hab, huv, hk⟩

/-- The points of the surface of a picture. -/
theorem mem_carrier_planarShape {x : E4} :
    x ∈ Lasagna.Shape.carrier T.toSphere (planarShape d comp c) ↔
      ∃ α, ∃ u ∈ Icc (0 : ℝ) 1, ∃ t, x = sweptPoint T d (comp α) (c α) (u, t) := by
  constructor
  · rintro ⟨_, _, _, ⟨α, u, hu, c', -, e⟩, t, rfl⟩
    cases e
    exact ⟨α, u, hu, t, by simp [sweptPoint, stripCurve, radialCurve]⟩
  · rintro ⟨α, u, hu, t, rfl⟩
    exact ⟨comp α, _, _, ⟨α, u, hu, 1, one_pos, rfl⟩, t,
      by simp [sweptPoint, stripCurve, radialCurve]⟩

/-- Sheets are preconnected. -/
theorem IsPlanar.isPreconnected_sheet (h : IsPlanar d m m' comp c) (α : κ) :
    IsPreconnected (curveSheet T d (comp α) (c α)) :=
  (isPreconnected_Ioo.prod isPreconnected_univ).image _
    (continuous_sweptPoint _ (h.contDiff α).continuous).continuousOn

variable {D : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m')}

/-- Sheets consist of interior points of the surface. -/
theorem IsPlanar.sheet_subset (h : IsPlanar d m m' comp c)
    (hb : ∀ q, (D.ball ()).toFun q = levelRadius d 0 • q)
    (hD : D.surface.HasShape T.toSphere (planarShape d comp c)) (α : κ) :
    curveSheet T d (comp α) (c α) ⊆ D.surface.carrier \ D.surface.boundary := by
  rintro _ ⟨⟨u, t⟩, ⟨hu, -⟩, rfl⟩
  refine ⟨hD.carrier_eq.superset
    (mem_carrier_planarShape.2 ⟨α, u, Ioo_subset_Icc_self hu, t, rfl⟩), fun hbd => ?_⟩
  obtain ⟨h0, h1⟩ := h.mem_Ioo α u hu
  rw [D.boundary_eq'] at hbd
  rcases hbd with ⟨q, -, e⟩ | hbd
  · have := congrArg norm e
    rw [show ‖Lasagna.Ball.standard.sphereMap q‖ = 1 from norm_eq_of_mem_sphere q,
      norm_sweptPoint, ← levelRadius_self d] at this
    exact h1.ne' ((levelRadius_strictMono d).injective this)
  · obtain ⟨⟨⟩, q, -, e⟩ := mem_iUnion.1 hbd
    have := congrArg norm e
    rw [norm_sweptPoint, show (D.ball ()).sphereMap q = levelRadius d 0 • (q : E4) from hb q,
      norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_of_pos (levelRadius_pos _ _)] at this
    exact h0.ne ((levelRadius_strictMono d).injective this)

/-- The closed annulus of a curve is closed. -/
theorem isClosed_sweptAnnulus (i : Fin n) {e : ℝ → ℝ × ℝ} (he : Continuous e) :
    IsClosed (sweptPoint T d i e '' Icc 0 1 ×ˢ univ) := by
  have e : sweptPoint T d i e '' Icc 0 1 ×ˢ univ =
      sweptPoint T d i e '' Icc 0 1 ×ˢ Icc 0 (2 * Real.pi) := by
    refine Subset.antisymm ?_ (image_mono fun q hq => ⟨hq.1, trivial⟩)
    rintro _ ⟨⟨u, t⟩, ⟨hu, -⟩, rfl⟩
    have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
    refine ⟨(u, toIcoMod h2π 0 t), ⟨hu, ?_⟩, ?_⟩
    · have h := toIcoMod_mem_Ico h2π 0 t
      rw [zero_add] at h
      exact Ico_subset_Icc_self h
    · simp only [sweptPoint]
      rw [← Lasagna.shellMap_periodic T.toSphere i _ (toIcoMod h2π 0 t) _ (toIcoDiv h2π 0 t),
        ← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
  rw [e]
  exact ((isCompact_Icc.prod isCompact_Icc).image (continuous_sweptPoint i he)).isClosed

/-- The sheets of different curves are apart. -/
theorem IsPlanar.disjoint_closure_sheet (h : IsPlanar d m m' comp c) {α β : κ} (hαβ : α ≠ β) :
    Disjoint (closure (curveSheet T d (comp α) (c α))) (curveSheet T d (comp β) (c β)) := by
  refine disjoint_left.2 fun x hx hxb => ?_
  have hsub : curveSheet T d (comp α) (c α) ⊆
      sweptPoint T d (comp α) (c α) '' Icc 0 1 ×ˢ univ :=
    image_mono fun q hq => ⟨Ioo_subset_Icc_self hq.1, trivial⟩
  obtain ⟨⟨u, t⟩, ⟨hu, -⟩, rfl⟩ := closure_minimal hsub
    (isClosed_sweptAnnulus (T := T) (d := d) (comp α) (h.contDiff α).continuous) hx
  obtain ⟨⟨v, s⟩, ⟨hv, -⟩, e⟩ := hxb
  exact hαβ (h.sweptPoint_inj hu (Ioo_subset_Icc_self hv) e.symm).1

/-- Sheets are open in the surface. -/
theorem IsPlanar.exists_isOpen_sheet [Finite κ] (h : IsPlanar d m m' comp c)
    (hD : D.surface.HasShape T.toSphere (planarShape d comp c)) (α : κ) :
    ∃ O : Set E4, IsOpen O ∧ curveSheet T d (comp α) (c α) = O ∩ D.surface.carrier := by
  have h₁ : IsClosed (⋃ β : {β : κ // β ≠ α}, sweptPoint T d (comp β.1) (c β.1) ''
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
    refine isClosed_iUnion_of_finite fun β => ?_
    exact isClosed_sweptAnnulus (comp β.1) (h.contDiff β.1).continuous
  have h₀ : IsClosed {x : E4 | ‖x‖ = 1 ∨ ‖x‖ = levelRadius d 0} := by
    refine IsClosed.union ?_ ?_ <;> exact isClosed_eq continuous_norm continuous_const
  have h₂ := h₁.union h₀
  refine ⟨_, h₂.isOpen_compl, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨u, t⟩, ⟨hu, -⟩, rfl⟩
    refine ⟨fun hx => ?_, hD.carrier_eq.superset
      (mem_carrier_planarShape.2 ⟨α, u, Ioo_subset_Icc_self hu, t, rfl⟩)⟩
    rcases hx with hx | hx
    · obtain ⟨⟨β, hβ⟩, ⟨v, s⟩, ⟨hv, -⟩, e⟩ := mem_iUnion.1 hx
      exact hβ (h.sweptPoint_inj hv (Ioo_subset_Icc_self hu) e).1
    · simp only [mem_ofPred_eq, norm_sweptPoint] at hx
      rcases hx with hx | hx
      · rw [← levelRadius_self d] at hx
        exact (h.mem_Ioo α u hu).2.ne ((levelRadius_strictMono d).injective hx)
      · exact (h.mem_Ioo α u hu).1.ne' ((levelRadius_strictMono d).injective hx)
  · rintro ⟨hx, hxc⟩
    obtain ⟨β, u, hu, t, rfl⟩ := mem_carrier_planarShape.1 (hD.carrier_eq.subset hxc)
    have hβ : β = α := by
      by_contra hne
      exact hx (.inl (mem_iUnion.2 ⟨⟨β, hne⟩, (u, t), ⟨hu, mem_univ _⟩, rfl⟩))
    subst hβ
    refine ⟨(u, t), ⟨?_, mem_univ _⟩, rfl⟩
    by_contra hu'
    have hend : u = 0 ∨ u = 1 := by
      by_contra! hne
      exact hu' ⟨hu.1.lt_of_ne hne.1.symm, hu.2.lt_of_ne hne.2⟩
    refine hx (.inr ?_)
    simp only [mem_ofPred_eq, norm_sweptPoint]
    rcases h.exists_end β u hend with ⟨a, -, ea, -⟩ | ⟨a, -, ea, -⟩
    · exact .inr (by rw [ea])
    · exact .inl (by rw [ea, levelRadius_self])

/-- A sheet stays path connected when a point is taken out. -/
theorem IsPlanar.isPathConnected_sheet_sdiff (h : IsPlanar d m m' comp c) (α : κ) (z : E4) :
    IsPathConnected (curveSheet T d (comp α) (c α) \ {z}) := by
  let ρ : ℝ → ℝ := fun s => 1 / 2 + 1 / Real.pi * Real.arctan s
  have hρ : ∀ s, ρ s ∈ Ioo (0 : ℝ) 1 := fun s => by
    have h1 := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two s) (one_div_pos.2 Real.pi_pos)
    have h2 := mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan s)
      (one_div_pos.2 Real.pi_pos)
    have e : 1 / Real.pi * (Real.pi / 2) = 1 / 2 := by field_simp
    constructor <;> simp only [ρ] <;> linarith
  have hinj : Injective ρ := fun s s' e => Real.arctan_injective
    (mul_left_cancel₀ (one_div_pos.2 Real.pi_pos).ne' (add_left_cancel e))
  let g : ℝ × ℝ → E4 := fun q => sweptPoint T d (comp α) (c α) (ρ q.1, q.2)
  have hg : Continuous g := (continuous_sweptPoint _ (h.contDiff α).continuous).comp
    (by fun_prop)
  have hrange : range g = curveSheet T d (comp α) (c α) := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, ⟨hρ _, mem_univ _⟩, rfl⟩
    · rintro ⟨⟨u, t⟩, ⟨hu, -⟩, rfl⟩
      refine ⟨(Real.tan (Real.pi * (u - 1 / 2)), t), ?_⟩
      simp only [g, ρ]
      rw [Real.arctan_tan (by nlinarith [Real.pi_pos, hu.1]) (by nlinarith [Real.pi_pos, hu.2])]
      congr 2
      field_simp
      ring
  have hfib : (g ⁻¹' {z}).Countable := by
    rcases (g ⁻¹' {z}).eq_empty_or_nonempty with h0 | ⟨q₀, hq₀⟩
    · rw [h0]
      exact countable_empty
    refine (countable_range fun k : ℤ => (q₀.1, q₀.2 + k * (2 * Real.pi))).mono fun q hq => ?_
    obtain ⟨-, h1, k, hk⟩ := h.sweptPoint_inj (Ioo_subset_Icc_self (hρ q.1))
      (Ioo_subset_Icc_self (hρ q₀.1)) ((hq : g q = z).trans (hq₀ : g q₀ = z).symm)
    exact ⟨k, Prod.ext (hinj h1).symm hk.symm⟩
  have hrank : 1 < Module.rank ℝ (ℝ × ℝ) := by
    rw [rank_prod', Module.rank_self, one_add_one_eq_two]
    exact Cardinal.one_lt_two
  have h' := (hfib.isPathConnected_compl_of_one_lt_rank hrank).image hg
  rwa [← preimage_compl, image_preimage_eq_inter_range, hrange, inter_comm, ← sdiff_eq] at h'

variable (T) in
/-- A straight picture of depth `1` has a dotting on the sheet of each parallel. -/
theorem exists_parallelDotting (a : Parallel m) :
    ∃ F : Lasagna.Diagram (fun b : Option Unit => b.elim Lasagna.roundUnknot fun _ =>
        framedCable T m) (framedCable T m),
      ∃ I : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m),
        (∀ q, (I.ball ()).toFun q = levelRadius 1 0 • q) ∧
        I.surface.HasShape T.toSphere (planarShape 1 Sigma.fst (straightCurve (m := m) 1)) ∧
        I.IsDottedOn F ∧ (F.ball none).toFun 0 ∈ curveSheet T 1 a.1 (straightCurve 1 a) := by
  have h := isPlanar_straight (m := m) (one_pos (α := ℝ))
  obtain ⟨I, hb, hD⟩ := h.exists_diagram T one_pos
  obtain ⟨hp, hpb⟩ := h.sheet_subset hb hD a
    (mem_image_of_mem (sweptPoint T 1 a.1 (straightCurve 1 a))
      (mk_mem_prod (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) (mem_univ (0 : ℝ))))
  obtain ⟨F, hF, -, hc, -⟩ := I.exists_isDottedOn hp hpb isOpen_univ (mem_univ _)
  exact ⟨F, I, hb, hD, hF, hc ▸ mem_image_of_mem (sweptPoint T 1 a.1 (straightCurve 1 a))
    (mk_mem_prod (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) (mem_univ (0 : ℝ)))⟩

variable {R : Type} [CommRing R] {N : ℕ} {p : ℤ × ℤ}

variable (T) in
/-- **The map of a dot on a parallel.** -/
def parallelDot (A : Lasagna.Theory.{0} R N) (a : Parallel m)
    (x : A.space Lasagna.roundUnknot p) :
    (⨁ q, A.space (framedCable T m) q) →ₗ[R] ⨁ q, A.space (framedCable T m) q :=
  A.dotMap (exists_parallelDotting T a).choose x

/-- **Every dot on the sheet of a parallel in the straight picture** gives its map. -/
theorem dotMap_eq_parallelDot (A : Lasagna.Theory.{0} R N)
    {I : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m)}
    (hb : ∀ q, (I.ball ()).toFun q = levelRadius 1 0 • q)
    (hD : I.surface.HasShape T.toSphere (planarShape 1 Sigma.fst (straightCurve (m := m) 1)))
    {F : Lasagna.Diagram (fun b : Option Unit => b.elim Lasagna.roundUnknot fun _ =>
      framedCable T m) (framedCable T m)}
    (hF : I.IsDottedOn F) {a : Parallel m}
    (ha : (F.ball none).toFun 0 ∈ curveSheet T 1 a.1 (straightCurve 1 a))
    (x : A.space Lasagna.roundUnknot p) : A.dotMap F x = parallelDot T A a x := by
  obtain ⟨I', hb', hD', hF', ha'⟩ := (exists_parallelDotting T a).choose_spec
  have h := isPlanar_straight (m := m) (one_pos (α := ℝ))
  exact A.dotMap_eq_of_slide (hF'.congr (fun _ q _ => (hb' q).trans (hb q).symm)
    (hD.carrier_eq.trans hD'.carrier_eq.symm) (hD.frames_eq.trans hD'.frames_eq.symm)
    (hD.normal_eq.trans hD'.normal_eq.symm)) hF (h.isPreconnected_sheet a)
    (h.sheet_subset hb hD a) ha' ha x

end FoamCat.KirbyColour

end
