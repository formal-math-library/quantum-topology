/-
The orbifold charts of sections and the transitions to them from small restrictions.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.OrbifoldSection
import Canon.Lemmas.Geometry.Manifold.Slice.OrbitQuotient
import Canon.Lemmas.Geometry.Orbifold.TopologicalAtlas
import Canon.Lemmas.Manifold.Orientation.Opens
import Mathlib.Algebra.Group.Shrink
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Orbifold charts of sections

A section gives a chart of the orbit space with its group of symmetries, possibly not effective.
Around every parameter that an element carries to another section, a small restriction has a
smooth transition to that section with bijective differentials.

## Main definitions and statements

* `Manifold.OrbifoldSection.chart`: the chart.
* `Manifold.OrbifoldSection.contMDiff_chart_smul`: its group acts smoothly.
* `Manifold.OrbifoldSection.exists_transition`: the transitions.
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- The differential of a map on an open set of `ℝⁿ` is that of an extension of it. -/
theorem mfderiv_comp_opens_val {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] {U : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → M} {v : U}
    (hp : MDifferentiableAt (𝓡 n) J p (v : EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) :
    (mfderiv (𝓡 n) J (fun w : U => p w) v u : E') =
      mfderiv (𝓡 n) J p (v : EuclideanSpace ℝ (Fin n)) u := by
  have h := mfderiv_comp_apply (g := p) (f := (Subtype.val : U → _)) v hp
    ((contMDiff_subtype_val (n := ∞) v).mdifferentiableAt (by simp)) u
  refine h.trans ?_
  rw [mfderiv_opens_subtype_val]
  rfl

namespace OrbifoldSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [MulAction G M] {n : ℕ} {K : Subgroup G} {S : Set M} {Q : Type*} [TopologicalSpace Q]
  {q : S → Q} (hq : IsOrbitMap J K S q)
  (c : OrbifoldSection I J (EuclideanSpace ℝ (Fin n)) K S)

/-- The parameters, as an open subset of `ℝⁿ`. -/
def cover : Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨c.V, c.isOpen_V⟩

/-- The orbit of a parameter. -/
def orbit (v : c.cover) : Q :=
  q ⟨c.param v, (c.proj_param v v.2).1.1⟩

include hq in
/-- The orbit of a parameter depends continuously on it. -/
theorem continuous_orbit : Continuous (c.orbit (q := q)) :=
  hq.isQuotientMap.continuous.comp (c.contMDiffOn_param.continuousOn.domRestrict.subtype_mk _)

include hq in
/-- The orbit of a parameter is an open map. -/
theorem isOpenMap_orbit : IsOpenMap (c.orbit (q := q)) := by
  intro O hO
  have hO' : IsOpen (Subtype.val '' O) := c.isOpen_V.isOpenMap_subtype_val _ hO
  have he : c.orbit (q := q) '' O =
      q '' (Subtype.val ⁻¹' (c.U ∩ c.proj ⁻¹' (Subtype.val '' O))) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨⟨-, hU⟩, hp, -⟩ := c.proj_param w w.2
      exact ⟨⟨c.param w, (c.proj_param w w.2).1.1⟩, ⟨hU, w, hw, hp.symm⟩, rfl⟩
    · rintro ⟨z, ⟨hzU, w, hw, hwz⟩, rfl⟩
      obtain ⟨-, hk, hkz⟩ := c.shift_smul_param z ⟨z.2, hzU⟩
      exact ⟨w, hw, (hq.apply_eq_iff _ _).2
        ⟨_, hk, (congrArg (c.shift z • c.param ·) hwz).trans hkz⟩⟩
  rw [he]
  exact hq.isOpenQuotientMap.isOpenMap _
    ((c.contMDiffOn_proj.continuousOn.isOpen_inter_preimage c.isOpen_U hO').preimage
      continuous_subtype_val)

instance small_group : Small.{0} c.group :=
  have := c.finite_group
  Countable.toSmall _

/-- The symmetries, as a type in the lowest universe. -/
def groupEquiv : Shrink.{0} c.group ≃* c.group :=
  Shrink.mulEquiv

/-- The orbifold chart of a section. -/
def chart : TopologicalOrbifold.Chart n Q :=
  haveI := c.finite_group
  letI Γ := Shrink.{0} c.group
  haveI : Finite Γ := Finite.of_equiv _ c.groupEquiv.toEquiv.symm
  letI : MulAction Γ c.cover :=
    { smul := fun γ v => ⟨c.rep (c.groupEquiv γ) v, (c.rep_mem _ v v.2).1⟩
      one_smul := fun v => Subtype.ext (by
        show c.rep (c.groupEquiv (1 : Γ)) v = v
        rw [map_one, map_one]
        rfl)
      mul_smul := fun γ γ' v => Subtype.ext (by
        show c.rep (c.groupEquiv (γ * γ')) v = c.rep (c.groupEquiv γ) (c.rep (c.groupEquiv γ') v)
        rw [map_mul, map_mul]
        rfl) }
  haveI : ContinuousConstSMul Γ c.cover :=
    ⟨fun γ => ((c.rep (c.groupEquiv γ)).continuous.comp continuous_subtype_val).subtype_mk _⟩
  TopologicalOrbifold.Chart.ofProj ⟨Set.range (c.orbit (q := q)),
      (c.isOpenMap_orbit hq).isOpen_range⟩
    Γ c.cover c.orbit (c.continuous_orbit hq) (c.isOpenMap_orbit hq) rfl
    fun v w => by
      refine (hq.apply_eq_iff _ _).trans ⟨fun ⟨k, hk, h⟩ => ?_, fun ⟨γ, h⟩ => ?_⟩
      · obtain ⟨g, -, hg⟩ := c.eq_of_smul v v.2 w w.2 k hk h
        refine ⟨c.groupEquiv.symm g, Subtype.ext ?_⟩
        show c.rep (c.groupEquiv (c.groupEquiv.symm g)) v = w
        rwa [MulEquiv.apply_symm_apply]
      · exact ⟨_, c.group_le (c.groupEquiv γ).2,
          (c.rep_mem _ v v.2).2.trans (congrArg c.param (congrArg Subtype.val h))⟩

/-- The group of the chart acts smoothly. -/
theorem contMDiff_chart_smul (γ : (c.chart hq).Γ) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ fun v : (c.chart hq).cover => γ • v :=
  (ContMDiff.subtypeVal_comp_iff _ _).1
    ((c.rep (c.groupEquiv γ)).contDiff.contMDiff.comp contMDiff_subtype_val)

variable {c}

/-- Around a parameter carried by `k` into the section `d`, small restrictions have smooth
transitions to `d` with bijective differentials. -/
theorem exists_transition [IsTopologicalGroup G] [T1Space G]
    (d : OrbifoldSection I J (EuclideanSpace ℝ (Fin n)) K S) {k : G} (hk : k ∈ K)
    {v v' : EuclideanSpace ℝ (Fin n)} (hv : v ∈ c.V) (hv' : v' ∈ d.V)
    (h : k • c.param v = d.param v') :
    ∃ N ∈ 𝓝 v, ∀ e : OrbifoldSection I J (EuclideanSpace ℝ (Fin n)) K S, e.param = c.param →
      v ∈ e.V → e.V ⊆ c.V ∩ N → ∀ le : e.group ≤ c.group,
        (∀ g : e.group, e.rep g = c.rep (Subgroup.inclusion le g) ∧ e.rep g v = v) →
        ∃ t : (e.chart hq).Transition (d.chart hq),
          ContMDiff (𝓡 n) (𝓡 n) ∞ t.lift ∧
            ∀ w, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) t.lift w) := by
  have := c.finite_group
  have hS := hq.smul_mem
  have hsm := hq.contMDiff_smul
  have hk' := inv_mem hk
  have h' : k⁻¹ • d.param v' = c.param v := by rw [← h, inv_smul_smul]
  obtain ⟨hf, -, hev⟩ := eventually_transition hk hS (hsm k hk) hv hv' h
  obtain ⟨-, -, hev'⟩ := eventually_transition hk' hS (hsm k⁻¹ hk') hv' hv h'
  -- the transition maps form a smooth local homeomorphism
  obtain ⟨O, hO, hOo, hvO⟩ := eventually_nhds_iff.1
    (hev.and (eventually_transition_transition hS hsm hk hv hv' h))
  obtain ⟨O', hO', hO'o, hvO'⟩ := eventually_nhds_iff.1
    (hev'.and (eventually_transition_transition hS hsm hk' hv' hv h'))
  rw [inv_inv] at hO'
  have hfO : ContinuousOn (c.transition d k) O :=
    fun w hw => (hO w hw).1.2.2.2.2.1.continuousAt.continuousWithinAt
  have hgO : ContinuousOn (d.transition c k⁻¹) O' :=
    fun w hw => (hO' w hw).1.2.2.2.2.1.continuousAt.continuousWithinAt
  let T : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    { toFun := c.transition d k
      invFun := d.transition c k⁻¹
      source := O ∩ c.transition d k ⁻¹' O'
      target := O' ∩ d.transition c k⁻¹ ⁻¹' O
      map_source' := fun w hw => ⟨hw.2, by rw [mem_preimage, (hO w hw.1).2]; exact hw.1⟩
      map_target' := fun w hw => ⟨hw.2, by rw [mem_preimage, (hO' w hw.1).2]; exact hw.1⟩
      left_inv' := fun w hw => (hO w hw.1).2
      right_inv' := fun w hw => (hO' w hw.1).2
      open_source := hfO.isOpen_inter_preimage hOo hO'o
      open_target := hgO.isOpen_inter_preimage hO'o hOo
      continuousOn_toFun := hfO.mono inter_subset_left
      continuousOn_invFun := hgO.mono inter_subset_left }
  have hvT : v ∈ T.source := ⟨hvO, by rw [mem_preimage, hf]; exact hvO'⟩
  have heq : ∀ᶠ w in 𝓝 v, ∀ g : c.group, c.rep g v = v → ∃ g' : d.group,
      (g' : G) = k * g * k⁻¹ ∧
        c.transition d k (c.rep g w) = d.rep g' (c.transition d k w) := by
    refine eventually_all.2 fun g => ?_
    by_cases hg : c.rep g v = v
    · obtain ⟨g', hg', hw⟩ := eventually_transition_rep hS hsm hk hv hv' h g hg
      filter_upwards [hw] with w hw _
      exact ⟨g', hg', hw⟩
    · exact Eventually.of_forall fun _ hc => absurd hc hg
  refine ⟨T.source ∩ {w | ∀ g : c.group, c.rep g v = v → ∃ g' : d.group,
      (g' : G) = k * g * k⁻¹ ∧ c.transition d k (c.rep g w) = d.rep g' (c.transition d k w)},
    inter_mem (T.open_source.mem_nhds hvT) heq, fun e he hve heV le hle => ?_⟩
  have hmaps : ∀ w : e.cover, c.transition d k w ∈ d.V := fun w => (hO w (heV w.2).2.1.1).1.2.1
  -- conjugation by `k`
  have hconj : ∀ g : e.group, k * g * k⁻¹ ∈ d.group := fun g => by
    obtain ⟨g', hg', -⟩ := (heV hve).2.2 (Subgroup.inclusion le g)
      ((hle g).1 ▸ (hle g).2)
    rw [show (g : G) = (Subgroup.inclusion le g : G) from rfl, ← hg']
    exact g'.2
  let ψ : e.group →* d.group :=
    ((MulAut.conj k).toMonoidHom.comp e.group.subtype).codRestrict d.group hconj
  have hψi : Function.Injective ψ := fun g g' hgg =>
    Subtype.ext ((MulAut.conj k).injective (congrArg Subtype.val hgg))
  have hψ : ∀ (g : e.group) (w : e.cover),
      c.transition d k (e.rep g w) = d.rep (ψ g) (c.transition d k w) := fun g w => by
    obtain ⟨g', hg', hw⟩ := (heV w.2).2.2 (Subgroup.inclusion le g) ((hle g).1 ▸ (hle g).2)
    rw [show ψ g = g' from Subtype.ext hg'.symm, (hle g).1]
    exact hw
  have hTd : ∀ w ∈ T.source, ContMDiffAt (𝓡 n) (𝓡 n) ∞ (c.transition d k) w :=
    fun w hw => (hO w hw.1).1.2.2.2.2.1
  refine ⟨{
    f := (d.groupEquiv.symm.toMonoidHom.comp ψ).comp e.groupEquiv.toMonoidHom
    injective_f := fun _ _ hg =>
      e.groupEquiv.injective (hψi (d.groupEquiv.symm.injective hg))
    lift := fun w => ⟨c.transition d k w.1, hmaps w⟩
    isEmbedding_lift := ?_
    map_smul := fun γ w => Subtype.ext ?_
    proj_lift := ?_ }, ?_, fun w => ?_⟩
  · have hval : Topology.IsEmbedding fun w : e.cover => c.transition d k w.1 :=
      T.isOpenEmbedding_restrict.isEmbedding.comp
        (Topology.IsEmbedding.inclusion fun _ hw => (heV hw).2.1)
    exact Topology.IsEmbedding.of_comp (Continuous.subtype_mk hval.continuous _)
      continuous_subtype_val hval
  · show c.transition d k (e.rep (e.groupEquiv γ) w.1) =
      d.rep (d.groupEquiv (d.groupEquiv.symm (ψ (e.groupEquiv γ)))) (c.transition d k w.1)
    rw [MulEquiv.apply_symm_apply]
    exact hψ _ w
  · intro w
    obtain ⟨-, hfV, hlK, hlw, -⟩ := (hO w.1 (heV w.2).2.1.1).1
    refine (hq.apply_eq_iff _ _).2 ⟨k⁻¹ * c.transitionShift d k w.1, mul_mem hk' hlK, ?_⟩
    show (k⁻¹ * c.transitionShift d k w.1) • d.param (c.transition d k w.1) = e.param w.1
    rw [mul_smul, hlw, inv_smul_smul, he]
  · exact (ContMDiff.subtypeVal_comp_iff _ _).1 fun w =>
      (hTd w.1 (heV w.2).2.1).comp w (contMDiff_subtype_val w)
  · have hwT : w.1 ∈ T.source := (heV w.2).2.1
    have hTd' : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (d.transition c k⁻¹) (c.transition d k w.1) :=
      (hO' _ hwT.2).1.2.2.2.2.1
    have hid : d.transition c k⁻¹ ∘ c.transition d k =ᶠ[𝓝 w.1] id :=
      eventually_of_mem (T.open_source.mem_nhds hwT) fun z hz => (hO z hz.1).2
    have hinj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) (c.transition d k) w.1) :=
      fun u u' huu => by
      have h1 := mfderiv_comp w.1 (hTd'.mdifferentiableAt (by simp))
        ((hTd _ hwT).mdifferentiableAt (by simp))
      rw [hid.mfderiv_eq, mfderiv_id] at h1
      exact (DFunLike.congr_fun h1 u).trans
        ((congrArg (mfderiv (𝓡 n) (𝓡 n) (d.transition c k⁻¹) _) huu).trans
          (DFunLike.congr_fun h1 u').symm)
    let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (mfderiv (𝓡 n) (𝓡 n) (c.transition d k) w.1 :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap
    have hsurj : Function.Surjective L :=
      LinearMap.injective_iff_surjective.1 (show Function.Injective L from hinj)
    let w' : e.cover := ⟨w.1, w.2⟩
    have hlift : ContMDiff (𝓡 n) (𝓡 n) ∞
        fun w : e.cover => (⟨c.transition d k w.1, hmaps w⟩ : d.cover) :=
      (ContMDiff.subtypeVal_comp_iff _ _).1 fun z =>
        (hTd z.1 (heV z.2).2.1).comp z (contMDiff_subtype_val z)
    have heq' : ∀ u : EuclideanSpace ℝ (Fin n),
        (mfderiv (𝓡 n) (𝓡 n) (fun w : e.cover => (⟨c.transition d k w.1, hmaps w⟩ : d.cover)) w' u :
          EuclideanSpace ℝ (Fin n)) = mfderiv (𝓡 n) (𝓡 n) (c.transition d k) w.1 u := fun u => by
      have h1 := mfderiv_comp_apply (g := (Subtype.val : d.cover → _)) w'
        ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp))
        (hlift.mdifferentiableAt (by simp)) u
      rw [mfderiv_opens_subtype_val] at h1
      exact h1.symm.trans (mfderiv_comp_opens_val ((hTd _ hwT).mdifferentiableAt (by simp)) u)
    exact ⟨fun u u' huu => hinj ((heq' u).symm.trans (huu.trans (heq' u'))),
      fun u => (hsurj u).imp fun z hz => (heq' z).trans hz⟩

end OrbifoldSection

end Manifold
