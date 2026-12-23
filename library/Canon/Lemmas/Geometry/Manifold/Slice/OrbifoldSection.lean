/-
Sections of orbit spaces with finite groups of linear symmetries, and their transition maps.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.Basic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Orbifold sections

A section of the orbits of a subgroup `K` on a subset `S` of a manifold has a finite group of
elements of `K` acting on its parameters by linear maps; two of its points are in one orbit only
through this group, and a nearby point of `S` is carried into it by an element of `K` that depends
smoothly on the point and is `1` on the section. The transition map of two sections through one
orbit is then a local diffeomorphism that intertwines the isotropy groups.

## Main definitions and statements

* `Manifold.OrbifoldSection`: the data.
* `Manifold.OrbifoldSection.exists_restrict`: shrinking around a point to its isotropy group.
* `Manifold.OrbifoldSection.eventually_transition_rep`: transition maps are equivariant.
* `Manifold.OrbifoldSection.eventually_transition_transition`: and mutually inverse.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [MulAction G M] (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A section of the orbits of `K` on `S`, with its finite group of linear symmetries. -/
structure OrbifoldSection (K : Subgroup G) (S : Set M) where
  /-- The symmetries of the section. -/
  group : Subgroup G
  /-- They belong to the acting group. -/
  group_le : group ≤ K
  /-- There are finitely many. -/
  finite_group : Finite group
  /-- Their action on the parameters. -/
  rep : group →* (B ≃L[ℝ] B)
  /-- The neighbourhood of the section. -/
  U : Set M
  /-- The parameter domain. -/
  V : Set B
  /-- The parameter of the point of the section in the orbit. -/
  proj : M → B
  /-- The section. -/
  param : B → M
  /-- The element carrying the section to the point. -/
  shift : M → G
  /-- The neighbourhood is open. -/
  isOpen_U : IsOpen U
  /-- The parameter domain is open. -/
  isOpen_V : IsOpen V
  /-- The parameter is smooth. -/
  contMDiffOn_proj : ContMDiffOn J 𝓘(ℝ, B) ∞ proj U
  /-- The section is smooth. -/
  contMDiffOn_param : ContMDiffOn 𝓘(ℝ, B) J ∞ param V
  /-- The carrying element is smooth. -/
  contMDiffOn_shift : ContMDiffOn J I ∞ shift U
  /-- The section lies in `S`, with its parameters, and needs no shift. -/
  proj_param : ∀ v ∈ V, param v ∈ S ∩ U ∧ proj (param v) = v ∧ shift (param v) = 1
  /-- The nearby points of `S` are shifts of the section. -/
  shift_smul_param : ∀ z ∈ S ∩ U, proj z ∈ V ∧ shift z ∈ K ∧ shift z • param (proj z) = z
  /-- The symmetries act through their linear maps. -/
  rep_mem : ∀ g : group, ∀ v ∈ V, rep g v ∈ V ∧ (g : G) • param v = param (rep g v)
  /-- Points of the section in one orbit differ by a symmetry. -/
  eq_of_smul : ∀ v ∈ V, ∀ v' ∈ V, ∀ k ∈ K, k • param v = param v' →
    ∃ g : group, (g : G) = k ∧ rep g v = v'

variable {I J B} {K : Subgroup G} {S : Set M}

namespace OrbifoldSection

/-- A section shrinks, around any of its parameters, to any neighbourhood; the symmetries left
are those fixing the parameter. -/
theorem exists_restrict (c : OrbifoldSection I J B K S) {v : B} (hv : v ∈ c.V) {N : Set B}
    (hN : N ∈ 𝓝 v) :
    ∃ e : OrbifoldSection I J B K S, e.param = c.param ∧ v ∈ e.V ∧ e.V ⊆ c.V ∩ N ∧
      ∃ le : e.group ≤ c.group,
        ∀ g : e.group, e.rep g = c.rep (Subgroup.inclusion le g) ∧ e.rep g v = v := by
  have := c.finite_group
  have hpair : ∀ᶠ p : B × B in 𝓝 (v, v), ∀ g : c.group, c.rep g p.1 = p.2 → c.rep g v = v := by
    refine eventually_all.2 fun g => ?_
    by_cases h : c.rep g v = v
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [((isOpen_ne_fun ((c.rep g).continuous.comp continuous_fst)
        continuous_snd).mem_nhds (show c.rep g (v, v).1 ≠ (v, v).2 from h))] with p hp hp'
      exact absurd hp' hp
  obtain ⟨u, hu, u', hu', huu⟩ := mem_nhds_prod_iff.1 hpair
  set W₀ : Set B := interior (N ∩ (u ∩ u')) ∩ c.V with hW₀
  have hvW₀ : v ∈ W₀ := ⟨mem_interior_iff_mem_nhds.2 (inter_mem hN (inter_mem hu hu')), hv⟩
  let Γv : Subgroup c.group :=
    { carrier := {g | c.rep g v = v}
      one_mem' := by
        show c.rep 1 v = v
        rw [map_one]
        rfl
      mul_mem' := fun {a b} ha hb => by
        show c.rep (a * b) v = v
        rw [map_mul]
        show c.rep a (c.rep b v) = v
        rw [show c.rep b v = v from hb, show c.rep a v = v from ha]
      inv_mem' := fun {a} ha => by
        show c.rep a⁻¹ v = v
        conv_lhs => rw [← show c.rep a v = v from ha]
        show (c.rep a⁻¹ * c.rep a) v = v
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl }
  set W : Set B := ⋂ g : Γv, c.rep (g : c.group) ⁻¹' W₀ with hW
  have hWo : IsOpen W := isOpen_iInter_of_finite fun g =>
    (isOpen_interior.inter c.isOpen_V).preimage (c.rep (g : c.group)).continuous
  have hWW₀ : W ⊆ W₀ := fun w hw => by
    have := mem_iInter.1 hw 1
    rw [mem_preimage, OneMemClass.coe_one, map_one] at this
    exact this
  have hvW : v ∈ W := mem_iInter.2 fun g => by
    rw [mem_preimage, show c.rep (g : c.group) v = v from g.2]
    exact hvW₀
  have hle : Γv.map c.group.subtype ≤ c.group := Subgroup.map_subtype_le Γv
  have hfix : ∀ g : ↥(Γv.map c.group.subtype), Subgroup.inclusion hle g ∈ Γv := by
    rintro ⟨_, g, hg, rfl⟩
    exact hg
  refine ⟨{
    group := Γv.map c.group.subtype
    group_le := hle.trans c.group_le
    finite_group := Finite.of_injective _ (Subgroup.inclusion_injective hle)
    rep := c.rep.comp (Subgroup.inclusion hle)
    U := c.U ∩ c.proj ⁻¹' W
    V := W
    proj := c.proj
    param := c.param
    shift := c.shift
    isOpen_U := c.contMDiffOn_proj.continuousOn.isOpen_inter_preimage c.isOpen_U hWo
    isOpen_V := hWo
    contMDiffOn_proj := c.contMDiffOn_proj.mono inter_subset_left
    contMDiffOn_param := c.contMDiffOn_param.mono fun w hw => (hWW₀ hw).2
    contMDiffOn_shift := c.contMDiffOn_shift.mono inter_subset_left
    proj_param := fun w hw => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := c.proj_param w (hWW₀ hw).2
      exact ⟨⟨h1, h2, by rwa [mem_preimage, h3]⟩, h3, h4⟩
    shift_smul_param := fun z hz => ⟨hz.2.2, (c.shift_smul_param z ⟨hz.1, hz.2.1⟩).2⟩
    rep_mem := fun g w hw => ⟨mem_iInter.2 fun h => by
      have := mem_iInter.1 hw (h * ⟨_, hfix g⟩)
      rwa [mem_preimage, Subgroup.coe_mul, map_mul] at this,
      (c.rep_mem (Subgroup.inclusion hle g) w (hWW₀ hw).2).2⟩
    eq_of_smul := fun w hw w' hw' k hk h => by
      obtain ⟨g, hgk, hgw⟩ := c.eq_of_smul w (hWW₀ hw).2 w' (hWW₀ hw').2 k hk h
      have hg : g ∈ Γv := huu (mk_mem_prod (interior_subset (hWW₀ hw).1).2.1
        (interior_subset (hWW₀ hw').1).2.2) g hgw
      exact ⟨⟨(g : G), g, hg, rfl⟩, hgk, hgw⟩ },
    rfl, hvW, fun w hw => ⟨(hWW₀ hw).2, (interior_subset (hWW₀ hw).1).1⟩, hle,
    fun g => ⟨rfl, hfix g⟩⟩

variable (c d : OrbifoldSection I J B K S) (k : G)

/-- The parameter in `d` of the point of `c` moved by `k`. -/
def transition (w : B) : B :=
  d.proj (k • c.param w)

/-- The shift in `d` of the point of `c` moved by `k`. -/
def transitionShift (w : B) : G :=
  d.shift (k • c.param w)

variable {c d k}

/-- Near a parameter carried to the section `d`, the transition map is smooth, lands in the
domain of `d` and shifts back to the point. -/
theorem eventually_transition (hk : k ∈ K) (hS : ∀ k ∈ K, ∀ z ∈ S, k • z ∈ S)
    (hsm : ContMDiff J J ∞ fun z : M => k • z) {v v' : B} (hv : v ∈ c.V) (hv' : v' ∈ d.V)
    (h : k • c.param v = d.param v') :
    c.transition d k v = v' ∧ c.transitionShift d k v = 1 ∧
      ∀ᶠ w in 𝓝 v, w ∈ c.V ∧ c.transition d k w ∈ d.V ∧ c.transitionShift d k w ∈ K ∧
        c.transitionShift d k w • d.param (c.transition d k w) = k • c.param w ∧
        ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, B) ∞ (c.transition d k) w ∧
        ContMDiffAt 𝓘(ℝ, B) I ∞ (c.transitionShift d k) w := by
  obtain ⟨⟨-, hU⟩, hp, hs⟩ := d.proj_param v' hv'
  refine ⟨by rw [transition, h, hp], by rw [transitionShift, h, hs], ?_⟩
  have ho : IsOpen (c.V ∩ (fun w => k • c.param w) ⁻¹' d.U) :=
    (hsm.comp_contMDiffOn c.contMDiffOn_param).continuousOn.isOpen_inter_preimage c.isOpen_V
      d.isOpen_U
  filter_upwards [ho.mem_nhds ⟨hv, by rw [mem_preimage, h]; exact hU⟩] with w ⟨hw, hwU⟩
  obtain ⟨h1, h2, h3⟩ :=
    d.shift_smul_param (k • c.param w) ⟨hS k hk _ (c.proj_param w hw).1.1, hwU⟩
  have hcs : ContMDiffAt 𝓘(ℝ, B) J ∞ (fun w => k • c.param w) w :=
    hsm.contMDiffAt.comp w (c.contMDiffOn_param.contMDiffAt (c.isOpen_V.mem_nhds hw))
  exact ⟨hw, h1, h2, h3, (d.contMDiffOn_proj.contMDiffAt (d.isOpen_U.mem_nhds hwU)).comp w hcs,
    (d.contMDiffOn_shift.contMDiffAt (d.isOpen_U.mem_nhds hwU)).comp w hcs⟩

omit [NormedSpace ℝ B] in
/-- A continuous family in a finite subgroup that passes through `1` is constant nearby. -/
theorem eventually_eq_one [T1Space G] {Γ : Subgroup G} [Finite Γ] {m : B → G} {v : B}
    (hm : ContinuousAt m v) (hm₁ : m v = 1) : ∀ᶠ w in 𝓝 v, m w ∈ Γ → m w = 1 := by
  have hc : IsClosed ((Γ : Set G) \ {1}) := ((Set.toFinite (Γ : Set G)).sdiff).isClosed
  filter_upwards [hm.preimage_mem_nhds (hc.isOpen_compl.mem_nhds (by simp [hm₁]))] with w hw hwΓ
  by_contra hne
  exact hw ⟨hwΓ, hne⟩

variable [IsTopologicalGroup G] [T1Space G] (hS : ∀ k ∈ K, ∀ z ∈ S, k • z ∈ S)
  (hsm : ∀ k ∈ K, ContMDiff J J ∞ fun z : M => k • z) {v v' : B} (hk : k ∈ K) (hv : v ∈ c.V)
  (hv' : v' ∈ d.V) (h : k • c.param v = d.param v')

include hS hsm hk hv hv' h in
/-- The transition maps in the two directions are inverse to each other. -/
theorem eventually_transition_transition :
    ∀ᶠ w in 𝓝 v, d.transition c k⁻¹ (c.transition d k w) = w := by
  have := c.finite_group
  obtain ⟨hf, hl, hev⟩ := eventually_transition hk hS (hsm k hk) hv hv' h
  obtain ⟨hf', hl', hev'⟩ := eventually_transition (inv_mem hk) hS (hsm k⁻¹ (inv_mem hk)) hv' hv
    (show k⁻¹ • d.param v' = c.param v by rw [← h, inv_smul_smul])
  obtain ⟨-, -, -, -, hfc, hlc⟩ := hev.self_of_nhds
  obtain ⟨-, -, -, -, -, hlc'⟩ := hev'.self_of_nhds
  set m : B → G := fun w => (d.transitionShift c k⁻¹ (c.transition d k w))⁻¹ *
    (k⁻¹ * (c.transitionShift d k w)⁻¹ * k) with hm
  have hmc : ContinuousAt m v :=
    ((ContinuousAt.comp (g := d.transitionShift c k⁻¹) (by rw [hf]; exact hlc'.continuousAt)
      hfc.continuousAt).inv).mul
      ((continuousAt_const.mul hlc.continuousAt.inv).mul continuousAt_const)
  filter_upwards [hev, (hfc.continuousAt).eventually (hf.symm ▸ hev'),
    eventually_eq_one (Γ := c.group) hmc (by simp [hm, hf, hl, hl'])] with w hw hw' hm₁
  obtain ⟨hwV, -, hlK, hlw, -, -⟩ := hw
  obtain ⟨-, hfV, hlK', hlw', -, -⟩ := hw'
  have hmK : m w ∈ K := mul_mem (inv_mem hlK') (mul_mem (mul_mem (inv_mem hk) (inv_mem hlK)) hk)
  have hms : m w • c.param w = c.param (d.transition c k⁻¹ (c.transition d k w)) := by
    rw [hm, mul_smul, mul_smul, mul_smul, ← hlw, inv_smul_smul, inv_smul_eq_iff, hlw']
  obtain ⟨g, hgm, hgw⟩ := c.eq_of_smul w hwV _ hfV _ hmK hms
  have hg1 : g = 1 := Subtype.ext (hgm.trans (hm₁ (hgm ▸ g.2)))
  rw [← hgw, hg1, map_one]
  rfl

include hS hsm hk hv hv' h in
/-- The transition map carries the isotropy of a parameter to that of its image by conjugation,
and intertwines the linear actions. -/
theorem eventually_transition_rep (g : c.group) (hg : c.rep g v = v) :
    ∃ g' : d.group, (g' : G) = k * g * k⁻¹ ∧
      ∀ᶠ w in 𝓝 v, c.transition d k (c.rep g w) = d.rep g' (c.transition d k w) := by
  have := d.finite_group
  obtain ⟨hf, hl, hev⟩ := eventually_transition hk hS (hsm k hk) hv hv' h
  obtain ⟨g', hg', hg'v⟩ := d.eq_of_smul v' hv' v' hv' (k * g * k⁻¹)
    (mul_mem (mul_mem hk (c.group_le g.2)) (inv_mem hk)) (by
      rw [← h, mul_smul, mul_smul, inv_smul_smul, (c.rep_mem g v hv).2, hg])
  refine ⟨g', hg', ?_⟩
  obtain ⟨-, -, -, -, hfc, hlc⟩ := hev.self_of_nhds
  set m : B → G := fun w => (c.transitionShift d k (c.rep g w))⁻¹ *
    ((g' : G) * c.transitionShift d k w * (g' : G)⁻¹) with hm
  have hmc : ContinuousAt m v :=
    (ContinuousAt.comp (g := c.transitionShift d k) (by rw [hg]; exact hlc.continuousAt)
      (c.rep g).continuous.continuousAt).inv.mul
      ((continuousAt_const.mul hlc.continuousAt).mul continuousAt_const)
  filter_upwards [hev, (c.rep g).continuous.continuousAt.eventually (hg.symm ▸ hev),
    eventually_eq_one (Γ := d.group) hmc (by simp [hm, hg, hl])] with w hw hgw hm₁
  obtain ⟨hwV, hfV, hlK, hlw, -, -⟩ := hw
  obtain ⟨-, hgfV, hlK', hlw', -, -⟩ := hgw
  have hmK : m w ∈ K := mul_mem (inv_mem hlK')
    (mul_mem (mul_mem (d.group_le g'.2) hlK) (inv_mem (d.group_le g'.2)))
  obtain ⟨hrV, hr⟩ := d.rep_mem g' _ hfV
  have hms : m w • d.param (d.rep g' (c.transition d k w)) =
      d.param (c.transition d k (c.rep g w)) := by
    rw [hm, ← hr, mul_smul, mul_smul, mul_smul, inv_smul_smul, hlw, inv_smul_eq_iff, hlw',
      ← (c.rep_mem g w hwV).2, hg', mul_smul, mul_smul, inv_smul_smul]
  obtain ⟨g'', hgm, hgw''⟩ := d.eq_of_smul _ hrV _ hgfV _ hmK hms
  have hg1 : g'' = 1 := Subtype.ext (hgm.trans (hm₁ (hgm ▸ g''.2)))
  rw [← hgw'', hg1, map_one]
  rfl

end OrbifoldSection

end Manifold
