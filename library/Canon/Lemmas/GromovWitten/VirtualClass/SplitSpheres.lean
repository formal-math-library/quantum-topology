/-
Spheres that split off from converging polar maps.
-/
import Canon.Lemmas.GromovWitten.Hodge.GlueLimit
import Canon.Lemmas.GromovWitten.VirtualClass.SphereDisc
import Canon.Lemmas.GromovWitten.VirtualClass.SphereJoin
import Canon.Lemmas.RiemannSurface.InjectiveMaps
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Assemble

/-!
# Spheres that split off

Let a polar map be a function on a stable curve `C₀` joined with spheres at the marks where the
numbers of its polar parts are zero.  When a curve `C` is near `C₀` and the numbers `τ k` are small,
the curve of a polar map made from `C` is near that of the first one: it is `C` at the marks with
`τ k ≠ 0`, and there the sphere is mapped to a small disc by `w ↦ τ k / w`.

## Main definitions

* `StableMappingClass.Moduli.IsSplitBy`: a sphere that splits off in a disc of a nodal curve.

## Main results

* `StableMappingClass.Moduli.IsSphereJoin.isNearlyWithinBy`: curves joined with spheres.
* `GromovWitten.IsPolarJoin.exists_isNearlyWithinBy`: curves of polar maps.
-/

open Function Set Metric Topology OnePoint RiemannSurface
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff Pointwise

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace StableMappingClass.Moduli

open GromovWitten

/-- The first end of a neck belongs to it. -/
theorem NodalCurve.IsNeck.left_subset {n : ℕ} {D : NodalCurve n} {A B N : Set D.carrier}
    (hN : D.IsNeck A B N) : A ⊆ N := by
  obtain ⟨a, -, rfl, rfl, -⟩ | ⟨p, q, P, Q, -, -, rfl, ⟨a, -, rfl, rfl, -⟩, -⟩ := hN
  exacts [image_subset_range _ _, (image_subset_range _ _).trans subset_union_left]

/-- The image of a closed disc is a marked disc when only the centre is special. -/
theorem NodalCurve.isMarkedDisc_image {n : ℕ} {D : NodalCurve n} {φ : ℂ → D.carrier} {r : ℝ}
    (hr : 0 < r) (hc : ContinuousOn φ (closedBall 0 r)) (hi : InjOn φ (closedBall 0 r))
    (hs : φ '' closedBall 0 r ∩ D.specialSet = {φ 0}) :
    D.IsMarkedDisc (φ '' sphere 0 r) (φ 0) (φ '' closedBall 0 r) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hn : ∀ w : ℂ, ‖r * w‖ = r * ‖w‖ := fun w => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hmem : ∀ w : closedBall (0 : ℂ) 1, r * (w : ℂ) ∈ closedBall (0 : ℂ) r := fun w => by
    rw [mem_closedBall_zero_iff, hn]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 w.2)
  have hlift : ∀ v : ℂ, ‖v‖ ≤ r → ∃ w : closedBall (0 : ℂ) 1, r * (w : ℂ) = v := fun v hv =>
    ⟨⟨v / r, by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
        div_le_one hr]
      exact hv⟩, mul_div_cancel₀ v hr0⟩
  refine ⟨⟨fun w => φ (r * w), hc.comp_continuous (by fun_prop) hmem⟩, fun v w h =>
    Subtype.ext (mul_left_cancel₀ hr0 (hi (hmem v) (hmem w) h)), ?_, ?_, ?_, hs⟩
  · refine Subset.antisymm (range_subset_iff.2 fun w => mem_image_of_mem φ (hmem w)) ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, rfl⟩ := hlift v (mem_closedBall_zero_iff.1 hv)
    exact ⟨w, rfl⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, mem_sphere_zero_iff_norm.2 ((hn w).trans (by rw [show ‖(w : ℂ)‖ = 1 from hw,
        mul_one])), rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      obtain ⟨w, rfl⟩ := hlift v hv.le
      exact ⟨w, mul_left_cancel₀ hr.ne' ((hn w).symm.trans (hv.trans (mul_one r).symm)), rfl⟩
  · exact congrArg φ (mul_zero _)

/-- The map `S` of the sphere to the nodal curve `D` **splits off** in the disc `φ`, with the set
`T` as rest.  On the neighbourhood `V` of the points with `r ≤ |w|` it is an embedding with values
in `T` and in the disc of radius `ρ < r`.  Its values at these points and the set `N` fill the disc
of radius `r` and `T`, and `N` is a neck between the circles of radius `r` of the disc and of the
sphere. -/
structure IsSplitBy (D : NodalCurve 0) (r : ℝ) (φ : ℂ → D.carrier) (T : Set D.carrier)
    (S : OnePoint ℂ → D.carrier) (V : Set (OnePoint ℂ)) (N : Set D.carrier) (ρ : ℝ) : Prop where
  isOpen : IsOpen V
  subset : (sphereDisc r)ᶜ ⊆ V
  mdifferentiableOn : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) S V
  injOn : InjOn S V
  lt : ρ < r
  image_subset : S '' V ⊆ φ '' ball 0 ρ ∪ T
  isNeck : D.IsNeck (φ '' sphere 0 r) (S '' ((↑) '' sphere (0 : ℂ) r)) N
  inter_eq : N ∩ S '' (sphereDisc r)ᶜ = S '' ((↑) '' sphere (0 : ℂ) r)
  union_eq : N ∪ S '' (sphereDisc r)ᶜ = φ '' closedBall 0 r ∪ T
  disjoint : Disjoint (S '' (sphereDisc r)ᶜ) D.branchSet

/-- The circle of radius `r` bounds the disc. -/
theorem coe_image_sphere_subset (r : ℝ) : (↑) '' sphere (0 : ℂ) r ⊆ (sphereDisc r)ᶜ := by
  rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, he⟩
  obtain rfl := OnePoint.coe_injective he
  exact (mem_ball_zero_iff.1 hv).ne (mem_sphere_zero_iff_norm.1 hw)

/-- The points over `r ≤ |w|` in the coordinate `1 / w`. -/
theorem compl_sphereDisc {r : ℝ} (hr : 0 < r) :
    (sphereDisc r)ᶜ = chartInfty.symm '' closedBall 0 r⁻¹ := by
  ext y
  induction y using OnePoint.rec with
  | infty =>
    exact iff_of_true infty_notMem_sphereDisc ⟨0, mem_closedBall_self (inv_pos.2 hr).le,
      sphereInv_zero⟩
  | coe z =>
    rw [mem_compl_iff, coe_mem_sphereDisc, not_lt]
    constructor
    · intro hz
      have hz0 : 0 < ‖z‖ := hr.trans_le hz
      refine ⟨z⁻¹, mem_closedBall_zero_iff.2 (norm_inv z ▸ inv_anti₀ hr hz), ?_⟩
      rw [chartInfty_symm_apply, sphereInv_coe_of_ne (inv_ne_zero (norm_pos_iff.1 hz0)), inv_inv]
    · rintro ⟨v, hv, he⟩
      have hv0 : v ≠ 0 := by
        rintro rfl
        exact infty_ne_coe z (sphereInv_zero.symm.trans he)
      rw [chartInfty_symm_apply, sphereInv_coe_of_ne hv0, OnePoint.coe_eq_coe] at he
      rw [← he, norm_inv]
      exact (le_inv_comm₀ hr (norm_pos_iff.2 hv0)).2 (mem_closedBall_zero_iff.1 hv)

/-- The circle of radius `r` in the coordinate `1 / w`. -/
theorem coe_image_sphere {r : ℝ} (hr : 0 < r) :
    (↑) '' sphere (0 : ℂ) r = chartInfty.symm '' sphere 0 r⁻¹ := by
  have h : ∀ {c : ℝ}, 0 < c → ∀ z ∈ sphere (0 : ℂ) c, z ≠ 0 ∧ z⁻¹ ∈ sphere (0 : ℂ) c⁻¹ :=
    fun {c} hc z hz => by
      rw [mem_sphere_zero_iff_norm] at hz ⊢
      exact ⟨norm_pos_iff.1 (hz ▸ hc), by rw [norm_inv, hz]⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h0, h1⟩ := h hr z hz
    exact ⟨z⁻¹, h1, by rw [chartInfty_symm_apply, sphereInv_coe_of_ne (inv_ne_zero h0), inv_inv]⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨h0, h1⟩ := h (inv_pos.2 hr) v hv
    exact ⟨v⁻¹, inv_inv r ▸ h1, by rw [chartInfty_symm_apply, sphereInv_coe_of_ne h0]⟩

/-- A sphere joined at the centre of a disc splits off. -/
theorem exists_isSplitBy_of_sphere {D : NodalCurve 0} {φ : ℂ → D.carrier}
    (hd : ContinuousOn φ (ball 0 1)) (hi : InjOn φ (ball 0 1))
    (hs : φ '' ball 0 1 ∩ D.branchSet ⊆ {φ 0}) {S : OnePoint ℂ → D.carrier}
    (hS : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) S) (hSi : Injective S)
    (hne : Disjoint (φ '' ball 0 1) (range S))
    (hSs : range S ∩ D.branchSet ⊆ {S ((0 : ℂ) : OnePoint ℂ)})
    (hp : s(φ 0, S ((0 : ℂ) : OnePoint ℂ)) ∈ D.nodePairs) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ V N ρ, IsSplitBy D r φ (range S) S V N ρ := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr.2
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr.1.le
  have hspec : D.specialSet = D.branchSet := by
    rw [NodalCurve.specialSet, range_eq_empty, union_empty]
  obtain ⟨hb1, hb2⟩ : φ 0 ∈ D.branchSet ∧ S ((0 : ℂ) : OnePoint ℂ) ∈ D.branchSet := by
    obtain ⟨k, hk⟩ := hp
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 hk
    exacts [⟨⟨(k, false), h1⟩, ⟨(k, true), h2⟩⟩, ⟨⟨(k, true), h2⟩, ⟨(k, false), h1⟩⟩]
  have hSc : ∀ B : Set ℂ, S '' ((↑) '' B) = (fun w : ℂ => S (w : OnePoint ℂ)) '' B := fun B =>
    image_image S (↑) B
  refine ⟨univ, φ '' closedBall 0 r ∪ S '' ((↑) '' closedBall (0 : ℂ) r), 0, isOpen_univ,
    subset_univ _, hS.mdifferentiableOn, hSi.injOn, hr.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_univ]
    exact subset_union_right
  · refine .inr ⟨φ 0, S ((0 : ℂ) : OnePoint ℂ), _, _, hp, ?_, rfl,
      NodalCurve.isMarkedDisc_image hr.1 (hd.mono hsub) (hi.mono hsub) ?_, ?_⟩
    · exact hne.mono (image_mono hsub) (image_subset_range _ _)
    · rw [hspec]
      exact Subset.antisymm ((inter_subset_inter_left _ (image_mono hsub)).trans hs)
        (singleton_subset_iff.2 ⟨mem_image_of_mem φ h0, hb1⟩)
    · rw [hSc, hSc]
      refine NodalCurve.isMarkedDisc_image hr.1 (hS.continuous.comp continuous_coe).continuousOn
        (hSi.comp OnePoint.coe_injective).injOn ?_
      rw [hspec]
      refine Subset.antisymm (Subset.trans (inter_subset_inter_left _ ?_) hSs)
        (singleton_subset_iff.2 ⟨⟨0, h0, rfl⟩, hb2⟩)
      rintro _ ⟨w, -, rfl⟩
      exact mem_range_self _
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨u, hu, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, rfl⟩, y, hy, he⟩
      · exact (disjoint_left.1 hne (mem_image_of_mem φ (hsub hu)) ⟨y, he⟩).elim
      · obtain rfl := hSi he
        rw [mem_compl_iff, coe_mem_sphereDisc, not_lt] at hy
        exact ⟨_, ⟨w, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hw) hy),
          rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨.inr ⟨_, ⟨w, sphere_subset_closedBall hw, rfl⟩, rfl⟩, _,
        coe_image_sphere_subset r ⟨w, hw, rfl⟩, rfl⟩
  · rw [union_assoc, ← image_union, ← image_univ]
    refine congrArg (φ '' closedBall 0 r ∪ S '' ·) (eq_univ_of_forall fun y => ?_)
    by_cases hy : y ∈ sphereDisc r
    exacts [.inl (image_mono ball_subset_closedBall hy), .inr hy]
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ hb
    obtain rfl := hSi (hSs ⟨mem_range_self y, hb⟩)
    exact hy (coe_mem_sphereDisc.2 (by simpa using hr.1))

/-- A small part of a disc is the outer part of a sphere. -/
theorem exists_isSplitBy_of_ne_zero {D : NodalCurve 0} {φ : ℂ → D.carrier}
    (hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (ball 0 1)) (hi : InjOn φ (ball 0 1))
    (hs : Disjoint (φ '' ball 0 1) D.branchSet) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {τ : ℂ}
    (hτ : τ ≠ 0) (hτr : ‖τ‖ < r ^ 2) :
    ∃ V N ρ, IsSplitBy D r φ ∅ (fun y => φ (τ * chartInfty y)) V N ρ := by
  have hτn : 0 < ‖τ‖ := norm_pos_iff.2 hτ
  obtain ⟨ρ, h1, h2⟩ := exists_between ((Real.sqrt_lt' hr.1).2 hτr)
  have hρ : 0 < ρ := (Real.sqrt_nonneg _).trans_lt h1
  have hτρ : ‖τ‖ < ρ ^ 2 := (Real.sqrt_lt' hρ).1 h1
  set a := ‖τ‖ * r⁻¹
  have ha : 0 < a := mul_pos hτn (inv_pos.2 hr.1)
  have har : a < r := by
    rw [show a = ‖τ‖ / r from rfl, div_lt_iff₀ hr.1, ← sq]
    exact hτr
  set S : OnePoint ℂ → D.carrier := fun y => φ (τ * chartInfty y)
  have hinv : ∀ v, chartInfty (chartInfty.symm v) = v := fun v =>
    chartInfty.right_inv (chartInfty_target ▸ mem_univ v)
  have himg : ∀ B : Set ℂ, S '' (chartInfty.symm '' B) = φ '' (τ • B) := fun B => by
    simp only [image_image, ← image_smul, S, hinv, smul_eq_mul]
  have hout : S '' (sphereDisc r)ᶜ = φ '' closedBall 0 a := by
    rw [compl_sphereDisc hr.1, himg, smul_closedBall _ _ (inv_pos.2 hr.1).le, smul_zero]
  have hcirc : S '' ((↑) '' sphere (0 : ℂ) r) = φ '' sphere 0 a := by
    rw [coe_image_sphere hr.1, himg, smul_sphere' hτ, smul_zero]
  have hV : S '' (chartInfty.symm '' ball 0 ρ⁻¹) = φ '' ball 0 (‖τ‖ * ρ⁻¹) := by
    rw [himg, _root_.smul_ball hτ, smul_zero]
  have hτρ' : ‖τ‖ * ρ⁻¹ < ρ := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hρ, ← sq]
    exact hτρ
  have hb : ∀ v ∈ ball (0 : ℂ) ρ⁻¹, τ * v ∈ ball (0 : ℂ) 1 := fun v hv => by
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_mul]
    exact (mul_lt_mul_of_pos_left hv hτn).trans (hτρ'.trans (h2.trans hr.2))
  obtain ⟨c, hc, hcr, hc0, hc1⟩ := exists_cylinder_image (f := φ) ha har
    (hd.continuousOn.mono fun u hu => mem_ball_zero_iff.2 (hu.2.trans_lt hr.2))
    (hi.mono fun u hu => mem_ball_zero_iff.2 (hu.2.trans_lt hr.2))
  refine ⟨chartInfty.symm '' ball 0 ρ⁻¹, φ '' {u | a ≤ ‖u‖ ∧ ‖u‖ ≤ r}, ρ, ?_, ?_, ?_, ?_, h2, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact chartInfty.isOpen_image_symm_of_subset_target isOpen_ball
      (chartInfty_target ▸ subset_univ _)
  · rw [compl_sphereDisc hr.1]
    exact image_mono (closedBall_subset_ball (inv_strictAnti₀ hρ h2))
  · have h3 : chartInfty ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ) :=
      IsManifold.subset_maximalAtlas chartInfty_mem_atlas
    have h4 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun v : ℂ => τ * v :=
      mdifferentiable_iff_differentiable.2 (differentiable_id.const_mul τ)
    refine hd.comp (h4.comp_mdifferentiableOn
      (((contMDiffOn_of_mem_maximalAtlas h3).mdifferentiableOn (by simp)).mono ?_)) ?_
    · rintro _ ⟨v, -, rfl⟩
      exact chartInfty.map_target (chartInfty_target ▸ mem_univ v)
    · rintro _ ⟨v, hv, rfl⟩
      rw [mem_preimage, hinv]
      exact hb v hv
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ he
    simp only [S, hinv] at he
    rw [mul_left_cancel₀ hτ (hi (hb v hv) (hb v' hv') he)]
  · rw [hV, union_empty]
    exact image_mono (ball_subset_ball hτρ'.le)
  · rw [hcirc]
    refine .inl ⟨c, hc, hcr, hc0, hc1, ?_⟩
    rw [NodalCurve.specialSet, range_eq_empty, union_empty]
    exact hs.mono_left (image_mono fun u hu => mem_ball_zero_iff.2 (hu.2.trans_lt hr.2))
  · rw [hout, hcirc, ← hi.image_inter (fun u hu => mem_ball_zero_iff.2 (hu.2.trans_lt hr.2))
      (closedBall_subset_ball (har.trans hr.2))]
    refine congrArg (φ '' ·) (Set.ext fun u => ?_)
    rw [mem_sphere_zero_iff_norm]
    exact ⟨fun h => le_antisymm (mem_closedBall_zero_iff.1 h.2) h.1.1, fun h =>
      ⟨⟨h.ge, h.le.trans har.le⟩, mem_closedBall_zero_iff.2 h.le⟩⟩
  · rw [hout, union_empty, ← image_union]
    refine congrArg (φ '' ·) (Set.ext fun u => ?_)
    rw [mem_union, mem_closedBall_zero_iff, mem_closedBall_zero_iff]
    refine ⟨fun h => h.elim And.right fun h => h.trans har.le, fun h => ?_⟩
    exact (le_total a ‖u‖).imp (fun h' => ⟨h', h⟩) id
  · rw [hout]
    exact hs.mono_left (image_mono (closedBall_subset_ball (har.trans hr.2)))

namespace IsSphereJoin

variable {K ι : Type*} [Finite K] {C₀ C D₀ D : NodalCurve 0} {q₀ : K → C₀.carrier}
  {q : K → C.carrier} {J : Set K} {i₀ : C₀.carrier → D₀.carrier}
  {j₀ : K → OnePoint ℂ → D₀.carrier} {i : C.carrier → D.carrier} {j : K → OnePoint ℂ → D.carrier}

/-- **Spheres that split off.** -/
theorem isNearlyWithinBy (h₀ : IsSphereJoin C₀ q₀ univ D₀ i₀ j₀) (h₁ : IsSphereJoin C q J D i j)
    {w : ι × Bool → OpenPartialHomeomorph C₀.carrier ℂ} {m : K → OpenPartialHomeomorph C₀.carrier ℂ}
    {p : ι × Bool → C₀.carrier} (hz : IsCoordinateSystem (Sum.elim p q₀) (Sum.elim w m))
    {Z : (ι ⊕ K) × Bool → OpenPartialHomeomorph D₀.carrier ℂ}
    (hZ₁ : ∀ l b v, (Z (.inl l, b)).symm v = i₀ ((w (l, b)).symm v))
    (hZ₂ : ∀ k v, (Z (.inr k, false)).symm v = i₀ ((m k).symm v))
    (hZ₃ : ∀ k (v : ℂ), (Z (.inr k, true)).symm v = j₀ k v) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {ε : ℝ}
    {h : C₀.carrier → C.carrier} (hN : C.IsNearlyWithinBy (Sum.elim w Fin.elim0) r ε h)
    (hq : ∀ k, h (q₀ k) = q k)
    (hd : ∀ k, ∀ u ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h ((m k).symm u)) {τ : K → ℂ}
    (hτ : ∀ k, τ k = 0 ↔ k ∈ J) (hτr : ∀ k, ‖τ k‖ < r ^ 2) {H : D₀.carrier → D.carrier}
    (hH : ∀ x, H (i₀ x) = i (h x)) (hS : ∀ k y, H (j₀ k y) =
      if τ k = 0 then j k y else i (h ((m k).symm (τ k * chartInfty y)))) :
    D.IsNearlyWithinBy (Sum.elim Z Fin.elim0) r ε H := by
  rw [NodalCurve.isNearlyWithinBy_elim0_iff] at hN ⊢
  obtain ⟨U, neck, hU, hKU, hh, hinj, hdil, hfree, hneck, hdisj, hcov⟩ := hN
  have hi := h₁.curve.2.injective
  have hw : IsCoordinateSystem p w :=
    ⟨fun s => hz.1 (.inl s), hz.2.comp_of_injective Sum.inl_injective⟩
  -- the discs at the marks
  have hdisc : ∀ k, ∀ u ∈ closedBall (0 : ℂ) 1, (m k).symm u ∈ core w r := fun k u hu s hs => by
    obtain ⟨v, hv, he⟩ := hs
    have := (hz.eq_of_symm_eq (s := .inl s) (t := .inr k)
      ((mem_ball_zero_iff.1 hv).le.trans hr.2.le) (mem_closedBall_zero_iff.1 hu) he).1
    cases this
  have heq : ∀ {x k u}, x ∈ U → u ∈ closedBall (0 : ℂ) 1 → h x = h ((m k).symm u) →
      x = (m k).symm u := fun hx hu he => hinj hx (hKU (hdisc _ _ hu)) he
  have hm0 : ∀ k, (m k).symm 0 = q₀ k := fun k => by
    have h1 := hz.1 (.inr k)
    exact (congrArg (m k).symm h1.2.2.1.symm).trans ((m k).left_inv h1.2.1)
  let φ : K → ℂ → D.carrier := fun k u => i (h ((m k).symm u))
  have hφi : ∀ {k l u v}, u ∈ closedBall (0 : ℂ) 1 → v ∈ closedBall (0 : ℂ) 1 → φ k u = φ l v →
      k = l ∧ u = v := fun {k l u v} hu hv he => by
    obtain ⟨h1, h2⟩ := hz.eq_of_symm_eq (s := .inr k) (t := .inr l) (mem_closedBall_zero_iff.1 hu)
      (mem_closedBall_zero_iff.1 hv) (heq (hKU (hdisc k u hu)) hv (hi he))
    exact ⟨Sum.inr_injective h1, h2⟩
  have hφb : ∀ {k u}, u ∈ closedBall (0 : ℂ) 1 → φ k u ∈ D.branchSet → k ∈ J ∧ u = 0 :=
    fun {k u} hu hb => by
      obtain h1 | ⟨l, hl, h1⟩ := h₁.apply_mem_branchSet hb
      · exact (disjoint_left.1 hfree (mem_image_of_mem h (hdisc k u hu)) h1).elim
      · obtain ⟨rfl, rfl⟩ := hφi (l := l) hu (mem_closedBall_self zero_le_one)
          (congrArg i (h1.trans ((hq l).symm.trans (congrArg h (hm0 l).symm))))
        exact ⟨hl, rfl⟩
  have hb : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hrb : closedBall (0 : ℂ) r ⊆ closedBall 0 1 := closedBall_subset_closedBall hr.2.le
  -- the spheres
  let S : K → OnePoint ℂ → D.carrier := fun k y => H (j₀ k y)
  let T : K → Set D.carrier := fun k => {x | k ∈ J ∧ x ∈ range (j k)}
  have hsplit : ∀ k, ∃ V N ρ, IsSplitBy D r (φ k) (T k) (S k) V N ρ := fun k => by
    have hφd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (φ k) (ball 0 1) := fun u hu => by
      have h1 := hz.1 (.inr k)
      have h2 := ((contMDiffOn_symm_of_mem_maximalAtlas h1.1).mdifferentiableOn (by simp)
        ).mdifferentiableAt ((m k).open_target.mem_nhds (h1.2.2.2 (hb hu)))
      exact ((h₁.curve.1 _).comp u ((hd k u hu).comp u h2)).mdifferentiableWithinAt
    have hinj' : InjOn (φ k) (ball 0 1) := fun u hu v hv he => (hφi (hb hu) (hb hv) he).2
    by_cases hk : τ k = 0
    · have hkJ := (hτ k).1 hk
      have hT : T k = range (j k) := Set.ext fun x => and_iff_right hkJ
      have hSk : S k = j k := funext fun y => (hS k y).trans (if_pos hk)
      rw [hT, hSk]
      refine exists_isSplitBy_of_sphere hφd.continuousOn hinj' ?_ (h₁.sphere k hkJ).1
        (h₁.sphere k hkJ).2.injective (disjoint_left.2 ?_) ?_ ?_ hr
      · rintro _ ⟨⟨u, hu, rfl⟩, hub⟩
        exact congrArg (φ k) (hφb (hb hu) hub).2
      · rintro _ ⟨u, hu, rfl⟩ ⟨y, hy⟩
        exact h₁.ne k hkJ _ _ hy.symm
      · rintro _ ⟨⟨y, rfl⟩, hy⟩
        exact congrArg (j k) (h₁.eq_zero_of_mem_branchSet hkJ hy)
      · exact (h₁.mem_nodePairs _).2 (.inr ⟨k, hkJ, by simp only [φ, hm0, hq]⟩)
    · have hkJ := (hτ k).not.1 hk
      have hT : T k = ∅ := eq_empty_of_forall_notMem fun x hx => hkJ hx.1
      have hSk : S k = fun y => φ k (τ k * chartInfty y) :=
        funext fun y => (hS k y).trans (if_neg hk)
      rw [hT, hSk]
      refine exists_isSplitBy_of_ne_zero hφd hinj' (disjoint_left.2 ?_) hr hk (hτr k)
      rintro _ ⟨u, hu, rfl⟩ hub
      exact hkJ (hφb (hb hu) hub).1
  choose V N ρ hsp using hsplit
  -- the regions of the spheres
  let R : K → Set D.carrier := fun k => φ k '' closedBall 0 1 ∪ T k
  have hR : ∀ {k l x}, x ∈ R k → x ∈ R l → k = l := by
    rintro k l _ (⟨u, hu, rfl⟩ | ⟨hk, y, rfl⟩) (⟨v, hv, he⟩ | ⟨hl, y', he⟩)
    · exact (hφi hu hv he.symm).1
    · exact (h₁.ne l hl _ _ he.symm).elim
    · exact (h₁.ne k hk _ _ he).elim
    · exact h₁.eq_of_eq k hk l hl _ _ he.symm
  have hRn : ∀ k l, Disjoint (R k) (i '' neck l) := fun k l => by
    refine disjoint_left.2 ?_
    rintro _ (⟨u, hu, rfl⟩ | ⟨hk, y, rfl⟩) ⟨x, hx, he⟩
    · obtain rfl := hi he
      have hrim : ∀ b, h ((m k).symm u) ∉ h '' rim (w (l, b)) r := fun b => by
        rintro ⟨_, ⟨v, hv, rfl⟩, he'⟩
        have h1 := heq (hKU (hw.rim_subset_core hr.2.le (l, b) ⟨v, hv, rfl⟩)) hu he'
        have h2 := (hz.eq_of_symm_eq (s := .inl (l, b)) (t := .inr k)
          ((mem_sphere_zero_iff_norm.1 hv).le.trans hr.2.le) (mem_closedBall_zero_iff.1 hu) h1).1
        cases h2
      exact ((hneck l).2.subset ⟨hx, mem_image_of_mem h (hdisc k u hu)⟩).elim (hrim _) (hrim _)
    · exact h₁.ne k hk _ _ he
  have hNR : ∀ k, N k ∪ S k '' (sphereDisc r)ᶜ ⊆ R k := fun k =>
    (hsp k).union_eq.subset.trans (union_subset_union_left _ (image_mono hrb))
  have hVR : ∀ k, S k '' V k ⊆ R k := fun k => (hsp k).image_subset.trans (union_subset_union_left _
    (image_mono ((ball_subset_ball ((hsp k).lt.le.trans hr.2.le)).trans hb)))
  -- the core
  set E := core (Sum.elim w m) r
  have hE : E ⊆ core w r := fun x hx s => hx (.inl s)
  have hcE : ∀ x, i₀ x ∈ core Z r ↔ x ∈ E := fun x => by
    refine ⟨?_, ?_⟩
    · rintro hx (⟨l, b⟩ | k) ⟨v, hv, rfl⟩
      exacts [hx (.inl l, b) ⟨v, hv, hZ₁ l b v⟩, hx (.inr k, false) ⟨v, hv, hZ₂ k v⟩]
    · rintro hx ⟨l | k, b⟩ ⟨v, hv, he⟩
      · exact hx (.inl (l, b)) ⟨v, hv, h₀.curve.2.injective ((hZ₁ l b v).symm.trans he)⟩
      · cases b
        · exact hx (.inr k) ⟨v, hv, h₀.curve.2.injective ((hZ₂ k v).symm.trans he)⟩
        · exact h₀.ne k (mem_univ k) _ _ (he.symm.trans (hZ₃ k v))
  have hcS : ∀ k y, j₀ k y ∈ core Z r ↔ y ∈ (sphereDisc r)ᶜ := fun k y => by
    refine ⟨?_, ?_⟩
    · rintro hy ⟨v, hv, rfl⟩
      exact hy (.inr k, true) ⟨v, hv, hZ₃ k v⟩
    · rintro hy ⟨l | l, b⟩ ⟨v, hv, he⟩
      · exact h₀.ne k (mem_univ k) _ _ ((hZ₁ l b v).symm.trans he)
      · cases b
        · exact h₀.ne k (mem_univ k) _ _ ((hZ₂ l v).symm.trans he)
        · rw [hZ₃] at he
          obtain rfl := h₀.eq_of_eq l (mem_univ l) k (mem_univ k) _ _ he
          exact hy ⟨v, hv, (h₀.sphere l (mem_univ l)).2.injective he⟩
  have hcore : H '' core Z r = i '' (h '' E) ∪ ⋃ k, S k '' (sphereDisc r)ᶜ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨x, rfl⟩ | ⟨k, -, y, rfl⟩ := h₀.mem_range x
      · exact .inl ⟨_, ⟨x, (hcE x).1 hx, rfl⟩, (hH x).symm⟩
      · exact .inr (mem_iUnion.2 ⟨k, y, (hcS k y).1 hx, rfl⟩)
    · rintro _ (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | hx)
      · exact ⟨i₀ x, (hcE x).2 hx, hH x⟩
      · obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hx
        exact ⟨j₀ k y, (hcS k y).2 hy, rfl⟩
  have hε : ∀ k : K, 0 ≤ ε := fun k => hdil.nonneg ⟨_, hdisc k 0 (mem_closedBall_self zero_le_one)⟩
  have hsm : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (S k) (V k) ∧ HasDilatationLE (S k) (V k) 0 :=
    fun k => contMDiffOn_and_hasDilatationLE_zero (hsp k).isOpen fun y hy =>
      isLocalDiffeomorphAt_of_injOn (hsp k).isOpen (hsp k).mdifferentiableOn (hsp k).injOn hy
  have hrw : ∀ l b, H '' rim (Z (.inl l, b)) r = i '' (h '' rim (w (l, b)) r) := fun l b => by
    simp only [rim, image_image, hZ₁, hH]
  have hrm : ∀ k, H '' rim (Z (.inr k, false)) r = φ k '' Metric.sphere 0 r := fun k => by
    simp only [rim, image_image, hZ₂, hH, φ]
  have hrs : ∀ k, H '' rim (Z (.inr k, true)) r = S k '' ((↑) '' Metric.sphere (0 : ℂ) r) :=
    fun k => by simp only [rim, image_image, hZ₃, S]
  refine ⟨i₀ '' (U ∩ {x | ∀ k, x ∉ (m k).symm '' closedBall 0 (ρ k)}) ∪ ⋃ k, j₀ k '' V k,
    Sum.elim (fun l => i '' neck l) N, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (h₀.curve.2.isOpenMap _ (hU.inter ?_)).union (isOpen_iUnion fun k =>
      (h₀.sphere k (mem_univ k)).2.isOpenMap _ (hsp k).isOpen)
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun k => (hz.isCompact_closedDisc
      ((hsp k).lt.le.trans hr.2.le) (.inr k)).isClosed.isOpen_compl
  · intro x hx
    obtain ⟨x, rfl⟩ | ⟨k, -, y, rfl⟩ := h₀.mem_range x
    · have hxE := (hcE x).1 hx
      exact .inl ⟨x, ⟨hKU (hE hxE), fun k hk => hxE (.inr k)
        (image_mono (closedBall_subset_ball (hsp k).lt) hk)⟩, rfl⟩
    · exact .inr (mem_iUnion.2 ⟨k, y, (hsp k).subset ((hcS k y).1 hx), rfl⟩)
  · rintro _ (⟨x, ⟨hx, -⟩, rfl⟩ | hx)
    · exact (contMDiffAt_of_comp_eq h₀.curve.1 h₀.curve.2 h₁.curve.1 hH
        (hh.contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt
    · obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hx
      have hj := h₀.sphere k (mem_univ k)
      exact (contMDiffAt_of_comp_eq (k := id) (h := S k) hj.1 hj.2 mdifferentiable_id (fun _ => rfl)
        ((hsm k).1.contMDiffAt ((hsp k).isOpen.mem_nhds hy))).contMDiffWithinAt
  · have hmix : ∀ {x k y}, x ∈ U → x ∉ (m k).symm '' closedBall 0 (ρ k) → y ∈ V k →
        i (h x) ≠ S k y := fun {x k y} hx hx' hy he => by
      obtain ⟨u, hu, he'⟩ | hT := (hsp k).image_subset ⟨y, hy, he.symm⟩
      · have hu1 : u ∈ closedBall (0 : ℂ) 1 :=
          hb (ball_subset_ball ((hsp k).lt.le.trans hr.2.le) hu)
        exact hx' ⟨u, ball_subset_closedBall hu, (heq hx hu1 (hi he'.symm)).symm⟩
      · obtain ⟨hk, y', he'⟩ := hT
        exact h₁.ne k hk _ _ he'.symm
    rintro _ (⟨x, ⟨hx, hx'⟩, rfl⟩ | hx) _ (⟨y, ⟨hy, hy'⟩, rfl⟩ | hy) he
    · rw [hH, hH] at he
      rw [hinj hx hy (hi he)]
    · obtain ⟨k, y, hyV, rfl⟩ := mem_iUnion.1 hy
      exact (hmix hx (hx' k) hyV ((hH x).symm.trans he)).elim
    · obtain ⟨k, x, hxV, rfl⟩ := mem_iUnion.1 hx
      exact (hmix hy (hy' k) hxV ((hH y).symm.trans he.symm)).elim
    · obtain ⟨k, x, hxV, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨l, y, hyV, rfl⟩ := mem_iUnion.1 hy
      obtain rfl : k = l := hR (hVR k ⟨x, hxV, rfl⟩) (hVR l ⟨y, hyV, he.symm⟩)
      rw [(hsp k).injOn hxV hyV he]
  · intro x hx
    obtain ⟨x, rfl⟩ | ⟨k, -, y, rfl⟩ := h₀.mem_range x
    · have hxE := hE ((hcE x).1 hx)
      exact HasDilatationLE.of_comp_eq h₀.curve.1 h₀.curve.2 h₁.curve.1 h₁.curve.2 hH
        (hh.contMDiffAt (hU.mem_nhds (hKU hxE)))
        (hdil.mono (singleton_subset_iff.2 hxE) le_rfl) _ rfl
    · have hj := h₀.sphere k (mem_univ k)
      have hy := (hsp k).subset ((hcS k y).1 hx)
      exact HasDilatationLE.of_comp_eq (k := id) (h := S k) hj.1 hj.2 mdifferentiable_id
        IsOpenEmbedding.id (fun _ => rfl) ((hsm k).1.contMDiffAt ((hsp k).isOpen.mem_nhds hy))
        ((hsm k).2.mono (singleton_subset_iff.2 hy) (hε k)) _ rfl
  · rw [hcore, disjoint_union_left, disjoint_iUnion_left]
    refine ⟨disjoint_left.2 ?_, fun k => (hsp k).disjoint⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ hxb
    obtain h1 | ⟨k, hk, h1⟩ := h₁.apply_mem_branchSet hxb
    · exact disjoint_left.1 hfree (mem_image_of_mem h (hE hx)) h1
    · refine hx (.inr k) ⟨0, mem_ball_self hr.1, (heq (hKU (hE hx))
        (mem_closedBall_self zero_le_one) ?_).symm⟩
      rw [h1, hm0, hq]
  · rintro (l | k)
    · rw [hrw, hrw]
      refine ⟨h₁.isNeck (hneck l).1 fun k hk hx => disjoint_left.1 (hRn k l)
        (.inl ⟨0, mem_closedBall_self zero_le_one, by simp only [φ, hm0, hq]⟩)
        (mem_image_of_mem i hx), ?_⟩
      rw [← image_union, ← (hneck l).2]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨y, hy, rfl⟩, hx⟩
        rw [hcore] at hx
        obtain ⟨y', hy', he⟩ | hx := hx
        · obtain rfl := hi he
          exact ⟨_, ⟨hy, image_mono hE hy'⟩, rfl⟩
        · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
          exact (disjoint_left.1 (hRn k l) (hNR k (.inr hk)) ⟨y, hy, rfl⟩).elim
      · rintro _ ⟨y, hy, rfl⟩
        exact ⟨mem_image_of_mem i hy.1, hcore ▸ .inl (mem_image_of_mem i
          (((hneck l).2.subset hy).elim
            (fun h' => image_mono (hz.rim_subset_core hr.2.le (.inl (l, false))) h')
            fun h' => image_mono (hz.rim_subset_core hr.2.le (.inl (l, true))) h'))⟩
    · rw [hrm, hrs]
      refine ⟨(hsp k).isNeck, Subset.antisymm ?_ (union_subset ?_ ?_)⟩
      · rintro x ⟨hxN, hx⟩
        rw [hcore] at hx
        obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ | hx := hx
        · obtain ⟨u, hu, he⟩ | ⟨hk, y', he⟩ := (hsp k).union_eq.subset (.inl hxN)
          · obtain rfl := heq (hKU (hE hy)) (hrb hu) (hi he.symm)
            exact .inl ⟨u, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hu)
              ((hz.symm_mem_core_iff hr.2.le (s := .inr k) (mem_closedBall_zero_iff.1 (hrb hu))).1
                hy)), rfl⟩
          · exact (h₁.ne k hk _ _ he.symm).elim
        · obtain ⟨l, hl⟩ := mem_iUnion.1 hx
          obtain rfl := hR (hNR l (.inr hl)) (hNR k (.inl hxN))
          exact .inr ((hsp l).inter_eq.subset ⟨hxN, hl⟩)
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨(hsp k).isNeck.left_subset ⟨u, hu, rfl⟩, hcore ▸ .inl ⟨_, ⟨_,
          hz.rim_subset_core hr.2.le (.inr k) ⟨u, hu, rfl⟩, rfl⟩, rfl⟩⟩
      · rw [← (hsp k).inter_eq]
        exact inter_subset_inter_right _ fun x hx => hcore ▸ .inr (mem_iUnion.2 ⟨k, hx⟩)
  · rintro (l | k) (l' | k') hne
    · exact (disjoint_image_iff hi).2 (hdisj fun h => hne (congrArg _ h))
    · exact ((hRn k' l).mono_left (subset_union_left.trans (hNR k'))).symm
    · exact (hRn k l').mono_left (subset_union_left.trans (hNR k))
    · exact disjoint_left.2 fun x hx hx' => hne (congrArg _
        (hR (hNR k (.inl hx)) (hNR k' (.inl hx'))))
  · have hT : ∀ k, φ k '' closedBall 0 r ∪ T k ⊆
        H '' core Z r ∪ ⋃ s, Sum.elim (fun l => i '' neck l) N s := fun k x hx => by
        obtain h1 | h1 := (hsp k).union_eq.superset hx
        exacts [.inr (mem_iUnion.2 ⟨.inr k, h1⟩), .inl (hcore ▸ .inr (mem_iUnion.2 ⟨k, h1⟩))]
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨y, rfl⟩ | ⟨k, hk, hx⟩ := h₁.mem_range x
    · obtain ⟨x, hx, rfl⟩ | hy := hcov.superset (mem_univ y)
      · by_cases hxE : x ∈ E
        · exact .inl (hcore ▸ .inl ⟨_, ⟨x, hxE, rfl⟩, rfl⟩)
        · obtain ⟨k, u, hu, rfl⟩ : ∃ k, x ∈ (m k).symm '' ball 0 r := by
            by_contra hne
            exact hxE (Sum.rec hx fun k hk => hne ⟨k, hk⟩)
          exact hT k (.inl ⟨u, ball_subset_closedBall hu, rfl⟩)
      · obtain ⟨l, hl⟩ := mem_iUnion.1 hy
        exact .inr (mem_iUnion.2 ⟨.inl l, mem_image_of_mem i hl⟩)
    · exact hT k (.inr ⟨hk, hx⟩)

end IsSphereJoin

end StableMappingClass.Moduli

open StableMappingClass.Moduli

namespace GromovWitten

variable {g n : ℕ} {μ : Fin n → ℕ}

/-- **Spheres that split off.**  The curve of a polar map `P₀` that is a function on a curve `C₀`
joined with spheres has coordinates at its branches with the following property.  Let `C` be near
`C₀` by `h`, for the nodes, and let `h` be holomorphic on the discs of the marks with a sphere.  Let
`P` be a polar map that is a function on `C` joined with some of these spheres.  Then its curve is
near that of `P₀`, by a map which is `w ↦ τ k / w` on the spheres that are not those of `P`, if the
numbers `τ k` are small. -/
theorem IsPolarJoin.exists_isNearlyWithinBy {C₀ : StableNodalCurve g n}
    {x₀ : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {f₀ : C₀.carrier → ℂ} {P₀ : PolarMap μ} {t₀ : Fin n → ℂ}
    {i₀ : C₀.carrier → P₀.curve.carrier} {j₀ : Fin n → OnePoint ℂ → P₀.curve.carrier}
    (h₀ : IsPolarJoin C₀ x₀ f₀ P₀ t₀ i₀ j₀)
    {w : Fin C₀.nodes × Bool → OpenPartialHomeomorph C₀.carrier ℂ}
    {m : {k // (x₀ k).1 = 0} → OpenPartialHomeomorph C₀.carrier ℂ}
    (hz : IsCoordinateSystem (Sum.elim (toNodalCurve C₀).branch
      fun k : {k // (x₀ k).1 = 0} => C₀.mark k) (Sum.elim w m)) :
    ∃ z, IsCoordinateSystem P₀.curve.branch z ∧
      ∀ (C : StableNodalCurve g n) (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (f : C.carrier → ℂ)
        (P : PolarMap μ) (t : Fin n → ℂ) (i : C.carrier → P.curve.carrier)
        (j : Fin n → OnePoint ℂ → P.curve.carrier), IsPolarJoin C x f P t i j →
      (∀ k, (x k).1 = 0 → (x₀ k).1 = 0) →
      ∀ r ∈ Ioo (0 : ℝ) 1, ∀ (ε : ℝ) (h : C₀.carrier → C.carrier),
      (toNodalCurve C).unmarked.IsNearlyWithinBy (Sum.elim w Fin.elim0) r ε h →
      (∀ k : {k // (x₀ k).1 = 0}, h (C₀.mark k) = C.mark k ∧
        ∀ u ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h ((m k).symm u)) →
      ∀ τ : {k // (x₀ k).1 = 0} → ℂ, (∀ k, (τ k = 0 ↔ (x k).1 = 0) ∧ ‖τ k‖ < r ^ 2) →
      ∃ H : P₀.curve.carrier → P.curve.carrier,
        P.curve.unmarked.IsNearlyWithinBy (Sum.elim z Fin.elim0) r ε H ∧
        (∀ y, H (i₀ y) = i (h y)) ∧ ∀ k : {k // (x₀ k).1 = 0}, ∀ y : OnePoint ℂ,
          H (j₀ k y) = if τ k = 0 then j k y else i (h ((m k).symm (τ k * chartInfty y))) := by
  have := nonempty_carrier C₀
  have h₀' : IsSphereJoin (toNodalCurve C₀).unmarked (fun k : {k // (x₀ k).1 = 0} => C₀.mark k) univ
      P₀.curve.unmarked i₀ fun k => j₀ k := h₀.isSphereJoin Subtype.val_injective (by simp)
  obtain ⟨Z, e, hZ₁, hZ₂, hZ₃, he, hZ⟩ := h₀'.exists_isCoordinateSystem hz
  refine ⟨_, hZ, fun C x f P t i j h₁ hx r hr ε h hN hm τ hτ => ?_⟩
  have h₁' : IsSphereJoin (toNodalCurve C).unmarked (fun k : {k // (x₀ k).1 = 0} => C.mark k)
      {k | (x k).1 = 0} P.curve.unmarked i fun k => j k :=
    h₁.isSphereJoin Subtype.val_injective fun k =>
      ⟨fun hk => ⟨⟨k, hx k hk⟩, hk, rfl⟩, by rintro ⟨k, hk, rfl⟩; exact hk⟩
  let E := Equiv.ofBijective _ h₀.bijective
  let H : P₀.curve.carrier → P.curve.carrier := fun y => Sum.elim (fun y => i (h y))
    (fun s : {k // (x₀ k).1 = 0} × OnePoint ℂ => if τ s.1 = 0 then j s.1 s.2 else
      i (h ((m s.1).symm (τ s.1 * chartInfty s.2)))) (E.symm y)
  have hH : ∀ y, H (i₀ y) = i (h y) := fun y =>
    congrArg (Sum.elim _ _) (E.symm_apply_apply (.inl y))
  have hS : ∀ (k : {k // (x₀ k).1 = 0}) (y : OnePoint ℂ), H (j₀ k y) =
      if τ k = 0 then j k y else i (h ((m k).symm (τ k * chartInfty y))) := fun k y =>
    congrArg (Sum.elim _ _) (E.symm_apply_apply (.inr (k, y)))
  exact ⟨H, (h₀'.isNearlyWithinBy h₁' hz hZ₁ hZ₂ hZ₃ hr hN (fun k => (hm k).1) (fun k => (hm k).2)
    (fun k => (hτ k).1) (fun k => (hτ k).2) hH hS).comp_equiv he, hH, hS⟩

end GromovWitten
