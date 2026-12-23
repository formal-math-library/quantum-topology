/-
The holomorphic sphere of the fibres of a function.
-/
import Canon.Lemmas.FurtherTheory.SymmetricProduct.HyperellipticSphere
import Canon.Lemmas.FurtherNotions.FibreSphere.Sections

/-!
# The sphere of the fibres of a function

The fibres of a function with simple poles are unordered tuples of points.  Off the critical values
their points move holomorphically, and near a critical value they stay near the fibre; so the tuples
depend holomorphically on the point of the sphere.  The fibre over infinity is the tuple of poles.

## Main definitions

* `FurtherNotions.IsFibreTuple f P a w p`: the points over `w`, and further fixed points.

## Main results

* `FurtherNotions.exists_sphere`: the sphere in the symmetric product.
-/

open Set Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {f : X → ℂ}
  {P : Finset X} [CompactSpace X] [PreconnectedSpace X] {d : ℕ} {a : Fin d → X}

/-- The tuple `p` consists of the points over `w` of the function `f` with the poles `P`, and of
those points of the tuple `a` that are not poles. -/
def IsFibreTuple (f : X → ℂ) (P : Finset X) (a : Fin d → X) (w : ℂ) (p : Fin d → X) : Prop :=
  (∀ j, a j ∉ P → p j = a j) ∧ BijOn p {j | a j ∈ P} {x | x ∉ P ∧ f x = w}

omit [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [PreconnectedSpace X] in
/-- All such tuples over one point are one unordered tuple. -/
theorem IsFibreTuple.mk_eq {w : ℂ} {p q : Fin d → X} (hp : IsFibreTuple f P a w p)
    (hq : IsFibreTuple f P a w q) :
    (SymmetricProductSpace.mk p : SymmetricProductSpace X d) = SymmetricProductSpace.mk q := by
  classical
  have hex : ∀ j, ∃ i, p i = q j ∧ (a i ∈ P ↔ a j ∈ P) ∧ (a j ∉ P → i = j) := fun j => by
    by_cases hj : a j ∈ P
    · obtain ⟨i, hi, he⟩ := hp.2.surjOn (hq.2.mapsTo hj)
      exact ⟨i, he, iff_of_true hi hj, fun h => absurd hj h⟩
    · exact ⟨j, by rw [hp.1 j hj, hq.1 j hj], Iff.rfl, fun _ => rfl⟩
  choose σ h1 h2 h3 using hex
  have hinj : Injective σ := fun i j hij => by
    by_cases hj : a j ∈ P
    · have hi : a i ∈ P := (h2 i).1 (hij ▸ (h2 j).2 hj)
      exact hq.2.injOn hi hj (by rw [← h1, ← h1, hij])
    · have hi : a i ∉ P := fun hi => hj ((h2 j).1 (hij ▸ (h2 i).2 hi))
      rw [← h3 i hi, ← h3 j hj, hij]
  refine (SymmetricProductSpace.mk_eq_mk_iff p q).2
    ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj), funext fun j => (h1 j).symm⟩

variable (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
  (hpole : ∀ p ∈ P, RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ)) (hP : P.Nonempty)
  (ha : Injective a) (hPa : (P : Set X) ⊆ range a)
include hhol hpole hP ha hPa

/-- Over a regular value distinct points of the fibre, as many as the poles, are all of it. -/
theorem isFibreTuple_of_injOn {w : ℂ}
    (hw : ∀ x ∉ P, f x = w → RiemannSurface.order (fun y => f y - f x) x = 1) {p : Fin d → X}
    (h1 : ∀ j, a j ∉ P → p j = a j) (h2 : ∀ j, a j ∈ P → p j ∉ P ∧ f (p j) = w)
    (h3 : InjOn p {j | a j ∈ P}) : IsFibreTuple f P a w p := by
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_fibre hhol hpole hP w
  refine ⟨h1, h2, h3, ?_⟩
  have hI : {j | a j ∈ P}.ncard = P.card := by
    rw [← ncard_image_of_injective _ ha, ← ncard_coe_finset]
    congr 1
    ext x
    exact ⟨fun ⟨j, hj, he⟩ => he ▸ hj, fun hx => (hPa hx).imp fun j hj => ⟨by
      rw [mem_ofPred_eq, hj]; exact hx, hj⟩⟩
  refine (eq_of_subset_of_ncard_le (t := {x | x ∉ P ∧ f x = w}) ?_ ?_ hfin).ge
  · rintro _ ⟨j, hj, rfl⟩
    exact h2 j hj
  · rw [hcard hw, h3.ncard_image, hI]

/-- The points over a regular value move holomorphically. -/
theorem exists_isFibreTuple {w₀ : ℂ}
    (hreg : ∀ᶠ w in 𝓝 w₀, ∀ x ∉ P, f x = w → RiemannSurface.order (fun y => f y - f x) x = 1) :
    ∃ p : ℂ → Fin d → X, ∀ᶠ w in 𝓝 w₀, IsFibreTuple f P a w (p w) ∧
      ∀ j, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w => p w j) w := by
  classical
  have hneg : ∀ p ∈ P, RiemannSurface.order f p < 0 := fun p hp => by
    rw [hpole p hp]
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_fibre hhol hpole hP w₀
  have hI : {j | a j ∈ P}.ncard = P.card := by
    rw [← ncard_image_of_injective _ ha, ← ncard_coe_finset]
    congr 1
    ext x
    exact ⟨fun ⟨j, hj, he⟩ => he ▸ hj, fun hx => (hPa hx).imp fun j hj => ⟨by
      rw [mem_ofPred_eq, hj]; exact hx, hj⟩⟩
  have : Nonempty X := ⟨hP.choose⟩
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Fin d → X, BijOn p₀ {j | a j ∈ P} {x | x ∉ P ∧ f x = w₀} := by
    refine (toFinite _).exists_bijOn_of_encard_eq ?_
    rw [← (toFinite {j | a j ∈ P}).cast_ncard_eq, ← hfin.cast_ncard_eq, hI,
      hcard hreg.self_of_nhds]
  have hs : ∀ j, ∃ s : ℂ → X, (a j ∈ P → s w₀ = p₀ j) ∧ (a j ∉ P → ∀ w, s w = a j) ∧
      ∀ᶠ w in 𝓝 w₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s w ∧ (a j ∈ P → s w ∉ P ∧ f (s w) = w) := by
    intro j
    by_cases hj : a j ∈ P
    · obtain ⟨hjP, hjw⟩ := hp₀.mapsTo hj
      obtain ⟨s, hs0, hs⟩ := exists_section hhol hneg hjP (hreg.self_of_nhds _ hjP hjw)
      rw [hjw] at hs0 hs
      refine ⟨s, fun _ => hs0, fun h => absurd hj h, ?_⟩
      filter_upwards [hs, hs.self_of_nhds.1.continuousAt.eventually
        (P.finite_toSet.isClosed.isOpen_compl.mem_nhds (by rw [hs0]; exact hjP))] with w hw hwP
      exact ⟨hw.1, fun _ => ⟨hwP, hw.2⟩⟩
    · exact ⟨fun _ => a j, fun h => absurd h hj, fun _ _ => rfl, .of_forall fun w =>
        ⟨mdifferentiableAt_const, fun h => absurd h hj⟩⟩
  choose s hs1 hs2 hs3 using hs
  refine ⟨fun w j => s j w, ?_⟩
  have hinj : ∀ᶠ w in 𝓝 w₀, ∀ i j, i ≠ j → a i ∈ P → a j ∈ P → s i w ≠ s j w := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h : i ≠ j ∧ a i ∈ P ∧ a j ∈ P
    · have hne : s i w₀ ≠ s j w₀ := by
        rw [hs1 i h.2.1, hs1 j h.2.2]
        exact fun he => h.1 (hp₀.injOn h.2.1 h.2.2 he)
      filter_upwards [((hs3 i).self_of_nhds.1.continuousAt.ne_iff_eventually_ne
        (hs3 j).self_of_nhds.1.continuousAt).1 hne] with w hw _ _ _ using hw
    · exact .of_forall fun w h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  filter_upwards [eventually_all.2 hs3, hinj, hreg] with w hw hwi hwr
  refine ⟨isFibreTuple_of_injOn hhol hpole hP ha hPa hwr (fun j hj => hs2 j hj w)
    (fun j hj => (hw j).2 hj) fun i hi j hj he => ?_, fun j => (hw j).1⟩
  by_contra hne
  exact hwi i j hne hi hj he

/-- Near the poles the points over large values move holomorphically, to the tuple itself. -/
theorem exists_isFibreTuple_inv (hreg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ x ∉ P, f x = z⁻¹ →
      RiemannSurface.order (fun y => f y - f x) x = 1) :
    ∃ q : ℂ → Fin d → X, q 0 = a ∧ (∀ j, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => q z j) 0) ∧
      ∀ᶠ z in 𝓝[≠] 0, IsFibreTuple f P a z⁻¹ (q z) := by
  classical
  have hs : ∀ j, ∃ s : ℂ → X, s 0 = a j ∧ (a j ∉ P → ∀ z, s z = a j) ∧
      ∀ᶠ z in 𝓝 0, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s z ∧
        (a j ∈ P → z ≠ 0 → s z ∉ P ∧ f (s z) = z⁻¹) := by
    intro j
    by_cases hj : a j ∈ P
    · obtain ⟨s, hs0, hs⟩ := exists_section_of_pole (hpole _ hj)
      refine ⟨s, hs0, fun h => absurd hj h, ?_⟩
      have hP' : ((P : Set X) \ {a j})ᶜ ∈ 𝓝 (a j) :=
        (P.finite_toSet.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
      rw [← hs0] at hP'
      filter_upwards [hs, hs.self_of_nhds.1.continuousAt.eventually hP'] with z hz hzP
      exact ⟨hz.1, fun _ hne => ⟨fun h => hzP ⟨h, fun he => (hz.2 hne).1 (he.trans hs0)⟩,
        (hz.2 hne).2⟩⟩
    · exact ⟨fun _ => a j, rfl, fun _ _ => rfl, .of_forall fun z =>
        ⟨mdifferentiableAt_const, fun h => absurd h hj⟩⟩
  choose s hs1 hs2 hs3 using hs
  refine ⟨fun z j => s j z, funext hs1, fun j => (hs3 j).self_of_nhds.1, ?_⟩
  have hinj : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i j, i ≠ j → s i z ≠ s j z := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h : i = j
    · exact .of_forall fun z hne => absurd h hne
    · filter_upwards [((hs3 i).self_of_nhds.1.continuousAt.ne_iff_eventually_ne
        (hs3 j).self_of_nhds.1.continuousAt).1 (by
          rw [hs1, hs1]; exact fun he => h (ha he))] with z hz _ using hz
  filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_all.2 hs3),
    mem_nhdsWithin_of_mem_nhds hinj, hreg, self_mem_nhdsWithin] with z hz hzi hzr hne
  refine isFibreTuple_of_injOn hhol hpole hP ha hPa hzr (fun j hj => hs2 j hj z)
    (fun j hj => (hz j).2 hj hne) fun i hi j hj he => ?_
  by_contra hne
  exact hzi i j hne he

/-- **The fibres of a function are a sphere.**  Let a function on a compact surface be holomorphic
but for simple poles, which are some of the points of a tuple.  Then the unordered tuples of the
points over the points of the sphere, and of the other points of the tuple, form a holomorphic
sphere in the symmetric product.  It is not constant and passes through the tuple. -/
theorem exists_sphere [Nonempty X] :
    ∃ u v : ℂ → SymmetricProductSpace X d, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v ∧ (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) ∧
      u 0 = SymmetricProductSpace.mk a ∧ ∃ z, u z ≠ u 0 := by
  classical
  have hneg : ∀ p ∈ P, RiemannSurface.order f p < 0 := fun p hp => by
    rw [hpole p hp]
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  have hne : ∀ x, RiemannSurface.order (fun y => f y - f x) x ≠ ⊤ := fun x =>
    order_sub_ne_top hhol hneg hP (f x) x
  -- the critical values
  set C : Set ℂ := f '' {x | RiemannSurface.order (fun y => f y - f x) x ≠ 1} with hCdef
  have hC : C.Finite := (finite_setOf_order_sub_ne_one hhol hneg hne).image f
  have hreg : ∀ w ∉ C, ∀ x ∉ P, f x = w → RiemannSurface.order (fun y => f y - f x) x = 1 :=
    fun w hw x _ hx => by_contra fun h => hw ⟨x, h, hx⟩
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] 0) (Bornology.cobounded ℂ) :=
    tendsto_inv₀_nhdsNE_zero
  set V : ℂ → SymmetricProductSpace X d := fun w =>
    if h : ∃ p, IsFibreTuple f P a w p then SymmetricProductSpace.mk h.choose
      else SymmetricProductSpace.mk a with hV
  have hVeq : ∀ w p, IsFibreTuple f P a w p → V w = SymmetricProductSpace.mk p := fun w p hp => by
    have h : ∃ p, IsFibreTuple f P a w p := ⟨p, hp⟩
    rw [hV]
    simp only [dif_pos h]
    exact h.choose_spec.mk_eq hp
  have hVd : ∀ w ∉ C, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) V w := fun w hw => by
    obtain ⟨p, hp⟩ := exists_isFibreTuple hhol hpole hP ha hPa (w₀ := w)
      (eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds hw) hreg)
    exact (SymmetricProductSpace.mdifferentiableAt_mk_comp hp.self_of_nhds.2).congr_of_eventuallyEq
      (hp.mono fun w' hw' => hVeq w' _ hw'.1)
  have hoff : ∀ w, ∀ᶠ w' in 𝓝[≠] w, w' ∉ C := fun w => by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hC.sdiff (t := {w})).isClosed.isOpen_compl.mem_nhds
      (by simp)), self_mem_nhdsWithin] with w' h hne hC using h ⟨hC, hne⟩
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  obtain ⟨v, hv, hvV⟩ := exists_mdifferentiable_of_finite hC hVd fun w₀ hw₀ => by
    -- one chart around the points over `w₀` and the tuple
    obtain ⟨hfin, -⟩ := finite_and_ncard_fibre hhol hpole hP w₀
    have hF := hfin.union (finite_range a)
    obtain ⟨φ, hφ, hFφ⟩ := IsManifold.exists_mem_maximalAtlas_subset_source (𝕜 := ℂ) (E := ℂ)
      (n := ω) hF
    obtain ⟨K, hK, hFK, hKφ⟩ := exists_compact_between hF.isCompact φ.open_source hFφ
    refine ⟨SymmetricProductSpace.chart φ, IsManifold.subset_maximalAtlas ⟨φ, hφ, rfl⟩,
      SymmetricProductSpace.mk '' univ.pi fun _ => K, ?_,
      (isCompact_univ_pi fun _ => hK).image SymmetricProductSpace.mk.continuous, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩ x hx
      obtain ⟨j, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hx
      exact hKφ (hp j trivial)
    · have hcl : IsClosed (f '' (interior K)ᶜ) :=
        (isOpen_interior.isClosed_compl.isCompact.image_of_continuousOn fun x hx =>
          (hhol x fun hxP => hx (hFK (Or.inr (hPa hxP)))).continuousAt.continuousWithinAt).isClosed
      have hw₀ : w₀ ∉ f '' (interior K)ᶜ := fun ⟨x, hx, hxw⟩ =>
        hx (hFK (Or.inl ⟨fun hxP => hx (hFK (Or.inr (hPa hxP))), hxw⟩))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hcl.isOpen_compl.mem_nhds hw₀), hoff w₀]
        with w hw hwC
      obtain ⟨p, hp⟩ := exists_isFibreTuple hhol hpole hP ha hPa (w₀ := w)
        (eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds hwC) hreg)
      refine ⟨p w, fun j _ => ?_, (hVeq w _ hp.self_of_nhds.1).symm⟩
      by_cases hj : a j ∈ P
      · by_contra hpK
        exact hw ⟨p w j, fun h => hpK (interior_subset h), (hp.self_of_nhds.1.2.mapsTo hj).2⟩
      · rw [hp.self_of_nhds.1.1 j hj]
        exact interior_subset (hFK (Or.inr (mem_range_self j)))
  have hlarge : ∀ {B : Set ℂ}, B.Finite → ∀ᶠ z in 𝓝[≠] (0 : ℂ), z⁻¹ ∉ B := fun hB =>
    hinv (Bornology.isBounded_def.1 hB.isBounded)
  obtain ⟨q, hq0, hqd, hq⟩ := exists_isFibreTuple_inv hhol hpole hP ha hPa
    ((hlarge hC).mono fun z hz => hreg _ hz)
  refine ⟨fun z => if z = 0 then SymmetricProductSpace.mk a else v z⁻¹, v, fun z => ?_, hv,
    fun z hz => if_neg hz, if_pos rfl, ?_⟩
  · by_cases hz : z = 0
    · subst hz
      refine (SymmetricProductSpace.mdifferentiableAt_mk_comp hqd).congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsWithin_iff.1 hq, eventually_nhdsWithin_iff.1 (hlarge hC)]
        with z hz hzC
      by_cases h0 : z = 0
      · subst h0
        rw [if_pos rfl, hq0]
      · rw [if_neg h0, hvV _ (hzC h0), hVeq _ _ (hz h0)]
    · have h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ => z⁻¹) z :=
        mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_inv hz)
      exact ((hv z⁻¹).comp z h).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_ne.mem_nhds hz) fun z hz => if_neg hz)
  · obtain ⟨z, ⟨⟨hz, hzC⟩, hza⟩, h0⟩ := (((hq.and (hlarge hC)).and
      (hlarge (finite_range (f ∘ a)))).and self_mem_nhdsWithin).exists
    refine ⟨z, fun h => ?_⟩
    have h' : (SymmetricProductSpace.mk (q z) : SymmetricProductSpace X d) =
        SymmetricProductSpace.mk a := by
      rw [← hVeq _ _ hz, ← hvV _ hzC]
      exact (if_neg h0).symm.trans (h.trans (if_pos rfl))
    obtain ⟨p, hp⟩ := hP
    obtain ⟨j, rfl⟩ := hPa hp
    obtain ⟨i, hi⟩ := SymmetricProductSpace.mem_points_mk.1
      (h' ▸ SymmetricProductSpace.mem_points_mk.2 ⟨j, rfl⟩)
    exact hza ⟨i, (congrArg f hi).trans (hz.2.mapsTo hp).2⟩

end FurtherNotions
