/-
Circles that die off a lens.
-/
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Bounds
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.SideExtension
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.DoubleMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensExists
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.Rolling

/-!
# Circles on the faces of a lens

The complement of a lens over a surface is the union of the two sides of the surface near its faces.
So the copy on the lower face of a circle that dies in the side dies off the lens, and so does the
copy on the upper face of a circle that dies beyond the surface: both sides are pushed off the lens
along the flow.

## Main results

* `FurtherProofs.FloerNaturality.bounds_dyingLoops_of_homotopy`,
  `FurtherProofs.FloerNaturality.dyingLoops_le_comap`: circles and loops that die in a set, and
  maps of the set;
* `FurtherProofs.FloerNaturality.SideReading.Lens.bounds_upperCopy`,
  `FurtherProofs.FloerNaturality.SideReading.Lens.bounds_lowerCopy`: copies on the two faces.
-/

noncomputable section

open CategoryTheory Set Canon FloerAnalysis FurtherTheory.FloerNaturality FundamentalGroup
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- **Circles that die in a set** die in another one to which the set is moved. -/
theorem bounds_dyingLoops_of_homotopy {F F' : BasedSurface} {M : Type*} [TopologicalSpace M]
    {i : C(F, M)} {j : C(F', M)} {A B : Set M} {hA : ∀ x, i x ∈ A} (hB : ∀ x, j x ∈ B)
    {γ : SimpleClosedCurve (𝓡 2) F} {γ' : SimpleClosedCurve (𝓡 2) F'} {P : M → M}
    (hP : ContinuousOn P A) (hPB : MapsTo P A B) {H : ℝ × ℝ → M} (hH : Continuous H)
    (hHB : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, H (s, t) ∈ B) (hper : ∀ s t, H (s, t + 1) = H (s, t))
    (h0 : ∀ t, H (0, t) = P (i (γ t))) (h1 : ∀ t, H (1, t) = j (γ' t))
    (h : (dyingLoops i hA).Bounds γ) : (dyingLoops j hB).Bounds γ' := by
  obtain ⟨g, hg, hgγ⟩ := Body.bounds_iff.1 h
  obtain ⟨g', hg'⟩ := Body.exists_loopRepresents γ'
  refine Body.bounds_iff.2 ⟨g', ?_, hg'⟩
  let i' : C(F, A) := ⟨fun x => ⟨i x, hA x⟩, by fun_prop⟩
  let j' : C(F', B) := ⟨fun x => ⟨j x, hB x⟩, by fun_prop⟩
  let P' : C(A, B) := ⟨hPB.restrict P A B, hP.mapsToRestrict hPB⟩
  let K : C(ℝ × ℝ, B) := ⟨fun z => ⟨H (projIcc 0 1 zero_le_one z.1, z.2),
    hHB _ (projIcc 0 1 zero_le_one z.1).2 _⟩, by fun_prop⟩
  have h2 : LoopRepresents (fun t => K (0, t)) (1 : FundamentalGroup B (P' (i' F.point))) := by
    have h3 := (hgγ.mapOfEq i' rfl).mapOfEq P' rfl
    rw [(mapOfEq_rfl_apply i' g).trans hg, map_one] at h3
    convert h3 using 1
    funext t
    refine Subtype.ext (Eq.trans ?_ (h0 t))
    simp [K]
  have h4 := LoopRepresents.of_homotopy (H := K) (fun s t => Subtype.ext (hper _ _)) h2
  have h5 : LoopRepresents (fun t => K (1, t)) (mapOfEq j' rfl g') := by
    convert hg'.mapOfEq j' rfl using 1
    funext t
    refine Subtype.ext (Eq.trans ?_ (h1 t))
    simp [K]
  have h6 := h4
  have h7 := h5
  obtain ⟨-, p, -, -⟩ := h4
  obtain ⟨-, q, -, -⟩ := h5
  have h8 := (h6.mulEquivOfPath (p.trans q.symm)).isConj h7
  rw [map_one, isConj_one_right] at h8
  exact (mapOfEq_rfl_apply j' g').symm.trans h8

/-- Loops that die in a set die in another one to which the set is mapped. -/
theorem dyingLoops_le_comap {F F' : BasedSurface} {M M' : Type*} [TopologicalSpace M]
    [TopologicalSpace M'] {i : C(F, M)} {j : C(F', M')} {A : Set M} {B : Set M'}
    (hA : ∀ x, i x ∈ A) (hB : ∀ x, j x ∈ B) {g : Diffeo F F'} {P : M → M'} (hP : ContinuousOn P A)
    (hPB : MapsTo P A B) (hPi : ∀ x, P (i x) = j (g x)) :
    dyingLoops i hA ≤ (dyingLoops j hB).comap g.loops := fun l hl => by
  let i' : C(F, A) := ⟨fun x => ⟨i x, hA x⟩, by fun_prop⟩
  let j' : C(F', B) := ⟨fun x => ⟨j x, hB x⟩, by fun_prop⟩
  let P' : C(A, B) := ⟨hPB.restrict P A B, hP.mapsToRestrict hPB⟩
  let g' : C(F, F') := ⟨g, g.toDiffeomorph.continuous⟩
  have h0 : P'.comp i' = j'.comp g' := ContinuousMap.ext fun x => Subtype.ext (hPi x)
  have h1 : (j'.comp g') F.point = j' F'.point := congrArg j' g.map_point
  have h2 := DFunLike.congr_fun (mapOfEq_comp g' j' g.map_point rfl h1) l
  have h3 := DFunLike.congr_fun (mapOfEq_comp i' P' rfl (h0 ▸ h1) (h0 ▸ h1)) l
  have h4 : mapOfEq i' rfl l = 1 := (mapOfEq_rfl_apply i' l).trans hl
  rw [MonoidHom.comp_apply, h4, map_one] at h3
  refine (mapOfEq_rfl_apply j' (g.loops l)).symm.trans (h2.trans (Eq.trans ?_ h3.symm))
  simp only [h0]

/-- The points beyond a surface are pushed away from it along the flow. -/
theorem IsCollared.exists_push {X : BasedThreeManifold} {f : X.carrier → ℝ}
    {Z : X.carrier → EuclideanSpace ℝ (Fin 3)}
    {Φ : ℝ → X.carrier → X.carrier} (h : IsCollared f Z Φ) {r : ℝ} (hr : r ≤ 16) :
    ∃ P : X.carrier → X.carrier, Continuous P ∧ (∀ y, 0 ≤ f y → r ≤ f (P y)) ∧
      ∀ y, f y = 0 → P y = Φ (max 0 r) y := by
  have hf := h.isOrdered.morse.1.continuous
  refine ⟨fun y => Φ (max 0 (r - f y)) y, h.isFlowOf.continuous.comp
    ((continuous_const.max (continuous_const.sub hf)).prodMk continuous_id), fun y hy => ?_,
    fun y hy => by simp only [hy, sub_zero]⟩
  rcases le_total r (f y) with h1 | h1
  · simp only
    rwa [max_eq_left (by linarith), h.isFlowOf.map_zero]
  · have h2 := h.apply_flow _ (h.apply_foot y ⟨by linarith, by linarith⟩) r ⟨by linarith, hr⟩
    rw [← h.isFlowOf.map_add, ← sub_eq_add_neg] at h2
    simp only
    rw [max_eq_right (by linarith), h2]

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {V : BasedSide X} {R : SideReading S T}

namespace SideReading.Lens

variable (L : R.Lens V)

/-- Points far from the surface are off the lens. -/
theorem mem_closure_side {y : X.carrier} (h : L.time y < -3 / 2 ∨ 5 / 2 < L.time y) :
    y ∈ closure L.side.carrier := by
  refine subset_closure (by_contra fun hn => ?_)
  obtain ⟨x, t, ht, h0, rfl⟩ := L.compl_side.le hn
  have hx := L.isLensHeight.mem_Icc x
  have h1 := L.isFold.mem_Icc_of_le_apply (c := -1 / 4) (s := t - L.height x) (by norm_num)
    (by linarith [hx.2])
  rw [L.time_flow (Icc_subset_Icc (by norm_num) (by norm_num) ht)] at h
  rcases h with h | h
  · linarith [h1.1, hx.1]
  · linarith [h1.2, hx.2]

/-- Points of high orbits below and above the lens. -/
theorem flow_mem_closure_side {x : R.surface V} (hx : 0 < L.height x) {t : ℝ}
    (ht : t ∈ Icc (-16 : ℝ) 16) (h : t < 0 ∨ 2 + 2 * L.height x < t) :
    L.flow t (R.incl V x) ∈ closure L.side.carrier := by
  refine subset_closure (by_contra fun hn => ?_)
  have h1 := L.isFold.mem_Icc_of_le_apply (c := -L.height x) (s := t - L.height x) (by linarith)
    (by linarith [(L.flow_mem_iff x ht).1 hn])
  rcases h with h | h
  · linarith [h1.1]
  · linarith [h1.2]

/-- A circle that dies on one side of the surface dies off the lens. -/
private theorem bounds_of_push {A : Set X.carrier} {hA : ∀ x, R.incl V x ∈ A}
    {P : X.carrier → X.carrier} {r : ℝ} (hr : r ∈ Icc (-16 : ℝ) 16)
    (hP : Continuous P) (hPA : MapsTo P A (closure L.side.carrier))
    (hP0 : ∀ x, P (R.incl V x) = L.flow r (R.incl V x))
    {γ : SimpleClosedCurve (𝓡 2) (R.surface V)} {γ' : SimpleClosedCurve (𝓡 2) (R.surface L.side)}
    (hγ : ∀ t, 0 < L.height (γ t)) {a : R.surface V → ℝ} (ha : Continuous a)
    (hγ' : ∀ t, R.incl L.side (γ' t) = L.flow (a (γ t)) (R.incl V (γ t)))
    (har : ∀ t, r < a (γ t) ∧ a (γ t) = 0 ∨ a (γ t) < r ∧ a (γ t) = 2 + 2 * L.height (γ t))
    (h : (dyingLoops (R.incl V) hA).Bounds γ) : (T.lower (R.pair L.side)).Bounds γ' := by
  rw [R.lower_pair L.side fun x => R.incl_mem_closure x]
  have hγc : Continuous γ := γ.contMDiff_toFun.continuous
  have hH : Continuous fun z : ℝ × ℝ => L.flow (r + z.1 * (a (γ z.2) - r)) (R.incl V (γ z.2)) :=
    L.isCollared.isFlowOf.continuous.comp (g := fun p => L.flow p.1 p.2)
      (f := fun z : ℝ × ℝ => (r + z.1 * (a (γ z.2) - r), R.incl V (γ z.2))) (by fun_prop)
  refine bounds_dyingLoops_of_homotopy _ hP.continuousOn hPA hH (fun s hs t => ?_) (fun s t => ?_)
    (fun t => ?_) (fun t => ?_) h
  · rcases hs.2.eq_or_lt with rfl | hs1
    · simp only [one_mul, add_sub_cancel]
      rw [← hγ']
      exact R.incl_mem_closure _
    · have h1 := (L.isLensHeight.mem_Icc (γ t)).2
      refine L.flow_mem_closure_side (hγ t) ?_ ?_
      · rcases har t with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · constructor <;> nlinarith [hs.1, hr.1, hr.2]
        · constructor <;> nlinarith [hs.1, hr.1, hr.2, hγ t]
      · rcases har t with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · left
          nlinarith
        · right
          nlinarith
  · show L.flow (r + s * (a (γ (t + 1)) - r)) (R.incl V (γ (t + 1))) = _
    rw [γ.periodic]
  · simp only [zero_mul, add_zero]
    exact (hP0 _).symm
  · simp only [one_mul, add_sub_cancel]
    exact (hγ' t).symm

/-- **Copies on the upper face** of circles that die beyond the surface die off the lens. -/
theorem bounds_upperCopy {γ : SimpleClosedCurve (𝓡 2) (R.surface V)}
    {γ' : SimpleClosedCurve (𝓡 2) (R.surface L.side)} (h : L.IsUpperCopy γ γ')
    (hB : (T.upper (R.pair V)).Bounds γ) : (T.lower (R.pair L.side)).Bounds γ' := by
  have hV : ∀ x, R.incl V x ∈ V.carrierᶜ := fun x hx =>
    (L.time_incl x).not_lt (L.carrier_eq.le hx)
  rw [R.upper_pair V hV] at hB
  obtain ⟨P, hP, hP1, hP0⟩ := L.isCollared.exists_push (r := 3) (by norm_num)
  refine L.bounds_of_push (r := 3) (by norm_num) hP (fun y hy => L.mem_closure_side (.inr ?_))
    (fun x => (hP0 _ (L.time_incl x)).trans (by norm_num)) h.1
    (a := fun x => 2 + 2 * L.height x) ?_ h.2 (fun t => .inr ⟨?_, rfl⟩) hB
  · have := hP1 y (not_lt.1 fun h => hy (L.carrier_eq.ge h))
    linarith
  · exact continuous_const.add (continuous_const.mul L.isLensHeight.isMorseFunction.1.continuous)
  · linarith [(L.isLensHeight.mem_Icc (γ t)).2]

/-- **Copies on the lower face** of circles that die in the side die off the lens. -/
theorem bounds_lowerCopy {γ : SimpleClosedCurve (𝓡 2) (R.surface V)}
    {γ' : SimpleClosedCurve (𝓡 2) (R.surface L.side)} (hγ : ∀ t, 0 < L.height (γ t))
    (h : ∀ t, R.incl L.side (γ' t) = R.incl V (γ t)) (hB : (T.lower (R.pair V)).Bounds γ) :
    (T.lower (R.pair L.side)).Bounds γ' := by
  rw [R.lower_pair V fun x => R.incl_mem_closure x] at hB
  obtain ⟨P, hP, hP1, hP0⟩ := L.isCollared.neg.exists_push (r := 2) (by norm_num)
  refine L.bounds_of_push (r := -2) (by norm_num) hP (fun y hy => L.mem_closure_side (.inl ?_))
    (fun x => (hP0 _ (by rw [L.time_incl, neg_zero])).trans (by norm_num)) hγ (a := fun _ => 0)
    continuous_const (fun t => by rw [h, L.isCollared.isFlowOf.map_zero])
    (fun t => .inl ⟨by norm_num, rfl⟩) hB
  have h1 : L.time y ≤ 0 := closure_lt_subset_le L.contMDiff_time.continuous continuous_const
    (L.carrier_eq ▸ hy)
  have := hP1 y (neg_nonneg.2 h1)
  linarith

end SideReading.Lens

end FurtherProofs.FloerNaturality

end
