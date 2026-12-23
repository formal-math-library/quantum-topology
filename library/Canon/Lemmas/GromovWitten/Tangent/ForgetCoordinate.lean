/-
The last mark in the coordinates at another mark.
-/
import Canon.Lemmas.GromovWitten.Tangent.ChernClass
import Canon.Lemmas.GromovWitten.Tangent.MarkCoordinate
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.SelfIntersection.SameComponent

/-!
# The last mark in the coordinates at another mark

Coordinates at the mark `i` of the stable curves, evaluated at the last mark of the curves with one
mark more, give a coordinate of this mark near the section at the mark `i`.

## Main definitions

* `GromovWitten.forgetCoordinate`: the value at the last mark.

## Main results

* `GromovWitten.IsCoordinateField.exists_isTangentCoordinate`.
-/

open Set Filter Topology Function StableMappingClass StableMappingClass.Moduli
open StableMappingClass.Recon RiemannSurface
open FurtherTheory.DeligneMumford (pointSection)
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)

section Value

variable {g n : ℕ} (hg : 2 < 2 * g + n) (i : Fin n) (ζ : ∀ C : StableNodalCurve g n, C.carrier → ℂ)

/-- **The value at the last mark** of functions on the stabilised curves, in the tangent lines at
the mark `i`: it is zero where the component of the last mark is contracted. -/
def forgetCoordinate (x : Moduli g (n + 1)) : (tangentBundle (g := g) i).Total :=
  CurveBundle.Total.mk (V := tangentBundle i)
    (C := (exists_isStabilisation hg (exists_mk_eq x).choose).choose)
    (extend (exists_isStabilisation hg (exists_mk_eq x).choose).choose_spec.choose (ζ _) 0
      ((exists_mk_eq x).choose.mark (Fin.last n)) : ℂ)

variable {i ζ} {S : ∀ C : StableNodalCurve g n, Set C.carrier} (hζ : IsCoordinateField i ζ S)
  {C' : StableNodalCurve g (n + 1)} {C : StableNodalCurve g n} {i₀ : C.carrier → C'.carrier}

include hζ

/-- Isomorphic curves have the same value. -/
theorem mk_extend_eq {D' : StableNodalCurve g (n + 1)} {D : StableNodalCurve g n}
    {k₀ : D.carrier → D'.carrier} (hi : IsStabilisationMap C' C i₀)
    (hk : IsStabilisationMap D' D k₀) {f : Biholomorph C'.carrier D'.carrier}
    (hf : IsNodalIso C' D' f) : CurveBundle.Total.mk (V := tangentBundle i) (C := C)
      (extend i₀ (ζ C) 0 (C'.mark (Fin.last n)) : ℂ) = CurveBundle.Total.mk
        (V := tangentBundle i) (C := D) (extend k₀ (ζ D) 0 (D'.mark (Fin.last n)) : ℂ) := by
  obtain ⟨e, he, hef⟩ := hi.exists_isNodalIso hk hf
  refine CurveBundle.Total.mk_eq_mk_iff.2 ⟨e, he, ?_⟩
  change markDeriv i e (extend i₀ (ζ C) 0 _) = extend k₀ (ζ D) 0 _
  rw [hf.2]
  by_cases h : ∃ y, i₀ y = C'.mark (Fin.last n)
  · obtain ⟨y, hy⟩ := h
    rw [← hy, hi.2.1.injective.extend_apply, ← hef, hk.2.1.injective.extend_apply,
      hζ.markDeriv_apply he]
  · rw [extend_apply' _ _ _ h, extend_apply']
    · exact map_zero _
    · rintro ⟨y, hy⟩
      refine h ⟨e.toEquiv.symm y, f.toEquiv.injective ?_⟩
      rw [← hef, e.toEquiv.apply_symm_apply, hy]

/-- The value may be read on any stabilisation. -/
theorem forgetCoordinate_mk (hi : IsStabilisationMap C' C i₀) :
    forgetCoordinate hg i ζ (.mk C') = CurveBundle.Total.mk (V := tangentBundle i) (C := C)
      (extend i₀ (ζ C) 0 (C'.mark (Fin.last n)) : ℂ) :=
  mk_extend_eq hζ (exists_isStabilisation hg _).choose_spec.choose_spec hi
    (mk_eq_mk_iff.1 (exists_mk_eq (.mk C')).choose_spec).choose_spec

/-- The value when the last mark is not on a contracted component. -/
theorem forgetCoordinate_of_apply (hi : IsStabilisationMap C' C i₀) {y : C.carrier}
    (hy : i₀ y = C'.mark (Fin.last n)) : forgetCoordinate hg i ζ (.mk C') =
      CurveBundle.Total.mk (V := tangentBundle i) (C := C) (ζ C y) := by
  rw [forgetCoordinate_mk hg hζ hi, ← hy, hi.2.1.injective.extend_apply]

/-- The value when the last mark is on a contracted component. -/
theorem forgetCoordinate_of_notMem (hi : IsStabilisationMap C' C i₀)
    (hy : C'.mark (Fin.last n) ∉ range i₀) :
    forgetCoordinate hg i ζ (.mk C') = (tangentBundle i).zeroSection (forgetClass hg (.mk C')) := by
  rw [forgetCoordinate_mk hg hζ hi, extend_apply' _ _ _ hy, forgetClass_eq hg ⟨i₀, hi⟩]
  rfl

end Value

section Limit

variable {g n : ℕ} {i : Fin n} {C' : StableNodalCurve g (n + 1)} {C : StableNodalCurve g n}
  {i₀ : C.carrier → C'.carrier}

/-- The last mark is not special on the stabilised curve. -/
theorem notMem_special_of_apply_eq_last (hi : IsStabilisationMap C' C i₀) {x : C.carrier}
    (hx : i₀ x = C'.mark (Fin.last n)) : x ∉ C.branchSet ∪ range C.mark := by
  obtain ⟨-, -, ⟨-, hn, hm⟩ | ⟨P, rfl, -, -, hr, -⟩⟩ := hi
  · rintro (h | ⟨j, rfl⟩)
    · exact mark_notMem_branchSet C' (Fin.last n)
        (hx ▸ branchSet_eq_image hn ▸ mem_image_of_mem i₀ h)
    · exact (Fin.castSucc_lt_last j).ne (C'.injective_mark ((hm j).trans hx))
  · exact absurd mem_connectedComponent (hr.subset ⟨x, hx⟩)

/-- If `d` is a stabilisation map from `C` to `C'` given by a biholomorphism, then `d` maps the
node pairs of `C` onto those of `C'`, and it sends each mark `C.mark j` to `C'.mark (Fin.castSucc j)`.
-/
theorem image_nodePairs_and_mark_eq {d : Biholomorph C.carrier C'.carrier}
    (hd : IsStabilisationMap C' C d.toEquiv) : Sym2.map d.toEquiv '' C.nodePairs = C'.nodePairs ∧
      ∀ j, C'.mark (Fin.castSucc j) = d.toEquiv (C.mark j) := by
  obtain ⟨-, -, ⟨-, hn, hm⟩ | ⟨P, rfl, -, -, hr, -⟩⟩ := hd
  · exact ⟨hn.symm, hm⟩
  · exact absurd mem_connectedComponent (hr.subset (d.toEquiv.surjective _))

/-- **Last marks of converging curves** which stay stable without them, when in the limit the last
mark lies on one component with the mark `i`. -/
theorem exists_tendsToPoint_last (hg : 2 < 2 * g + n) (hi : IsStabilisationMap C' C i₀)
    (hs : C'.mark i.castSucc ∈ connectedComponent (C'.mark (Fin.last n)))
    {D' : ℕ → StableNodalCurve g (n + 1)} {D : ℕ → StableNodalCurve g n}
    {d : ∀ k, Biholomorph (D k).carrier (D' k).carrier}
    (hd : ∀ k, IsStabilisationMap (D' k) (D k) (d k).toEquiv)
    (hD : Tendsto (fun k => Moduli.mk (D' k)) atTop (𝓝 (.mk C'))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ∀ k, C.carrier → (D (φ k)).carrier,
      IsNearLimit C (fun k => D (φ k)) h ∧
        ((∃ x, i₀ x = C'.mark (Fin.last n) ∧ x ∉ C.branchSet ∪ range C.mark ∧
            ∀ k, (d (φ k)).toEquiv.symm ((D' (φ k)).mark (Fin.last n)) = h k x) ∨
          C'.mark (Fin.last n) ∉ range i₀ ∧
            TendsToMark i h fun k => (d (φ k)).toEquiv.symm ((D' (φ k)).mark (Fin.last n))) := by
  have hd' := fun k => image_nodePairs_and_mark_eq (hd k)
  obtain ⟨φ, hφ, h, h₁, h₂, h₃⟩ := exists_isNearLimit_forget hg hi d (fun k => (hd' k).1)
    (fun k => (hd' k).2) hD
  refine ⟨φ, hφ, _, h₂, ?_⟩
  by_cases hl : C'.mark (Fin.last n) ∈ range i₀
  · obtain ⟨x, hx⟩ := hl
    exact .inl ⟨x, hx, notMem_special_of_apply_eq_last hi hx, fun k => by
      rw [comp_apply, comp_apply, hx, h₃]⟩
  · exact .inr ⟨hl, tendsToMark_forget hg hi hs hl (fun k => d (φ k)) (fun k => (hd' _).2) h₁⟩

end Limit

variable {g m : ℕ} (hg : 2 < 2 * g + (m + 1)) {i : Fin (m + 1)}

/-- Being in the image of the section does not depend on how the section is built. -/
theorem mem_range_pointSection_iff {x : Moduli g (m + 2)} (pt : Moduli 0 3) :
    x ∈ range (pointSection i) ↔ x ∈ range (moduliSection g i pt) := by
  simp only [mem_range, pointSection_eq_moduliSection i pt]

include hg in
/-- **The image of the section** among the curves on which the marks lie on one component. -/
theorem mk_mem_range_pointSection_iff {C' : StableNodalCurve g (m + 2)}
    {C : StableNodalCurve g (m + 1)} {i₀ : C.carrier → C'.carrier}
    (hi : IsStabilisationMap C' C i₀) : .mk C' ∈ range (pointSection i) ↔
      C'.mark i.castSucc ∈ connectedComponent (C'.mark (Fin.last (m + 1))) ∧
        C'.mark (Fin.last (m + 1)) ∉ range i₀ := by
  obtain ⟨P, -⟩ := exists_threePointedSphere
  rw [mem_range_pointSection_iff (.mk P), mk_mem_range_moduliSection_iff hg, HasSphereTail,
    specialPoints, show {x | ∃ z ∈ C'.nodePairs, x ∈ z} = C'.branchSet from
      Set.ext fun y => mem_branchSet_iff.symm]
  refine and_congr_right fun _ => ?_
  obtain ⟨-, hi₀, ⟨hs, hn, hm⟩ | ⟨P, rfl, hgen, hc, hr, -⟩⟩ := hi
  · exact iff_of_false (fun h => not_contracted_of_surjective hi₀ hs hn hm h.1 h.2)
      (not_not.2 (hs _))
  · exact iff_of_true ⟨hgen, hc⟩ fun h => hr.subset h mem_connectedComponent

include hg in
/-- The curves off the section on which the marks lie on one component stay stable without the last
mark. -/
theorem exists_biholomorph_of_notMem_range {x : Moduli g (m + 2)}
    (hx : x ∈ sameComponentSet g (Fin.last (m + 1)) i.castSucc)
    (hx' : x ∉ range (pointSection i)) :
    ∃ (D' : StableNodalCurve g (m + 2)) (D : StableNodalCurve g (m + 1))
      (d : Biholomorph D.carrier D'.carrier), .mk D' = x ∧ IsStabilisationMap D' D d.toEquiv := by
  obtain ⟨D', rfl⟩ := exists_mk_eq x
  obtain ⟨D, j, hj⟩ := exists_isStabilisation hg D'
  rw [mk_mem_range_pointSection_iff hg hj, not_and, not_not] at hx'
  have hl := hx' ((mk_mem_sameComponentSet_iff (isPresented_self D')).1 hx)
  obtain ⟨d, hd⟩ := exists_biholomorph_of_bijective hj.1 hj.2.1 ⟨hj.2.1.injective, by
    obtain ⟨-, -, ⟨hs, -⟩ | ⟨P, rfl, -, -, hr, -⟩⟩ := hj
    exacts [hs, absurd mem_connectedComponent (hr.subset hl)]⟩
  exact ⟨D', D, d, rfl, hd ▸ hj⟩

variable {ζ : ∀ C : StableNodalCurve g (m + 1), C.carrier → ℂ}
  {S : ∀ C : StableNodalCurve g (m + 1), Set C.carrier} (hζ : IsCoordinateField i ζ S)

include hζ

/-- The value on the section is zero. -/
theorem forgetCoordinate_of_mem_range {x : Moduli g (m + 2)} (hx : x ∈ range (pointSection i)) :
    forgetCoordinate hg i ζ x = (tangentBundle i).zeroSection (forgetClass hg x) := by
  obtain ⟨D', rfl⟩ := exists_mk_eq x
  obtain ⟨D, j, hj⟩ := exists_isStabilisation hg D'
  exact forgetCoordinate_of_notMem hg hζ hj ((mk_mem_range_pointSection_iff hg hj).1 hx).2

/-- **The value at the last mark is continuous** where the coordinate is continuous. -/
theorem continuousAt_forgetCoordinate {C' : StableNodalCurve g (m + 2)}
    {C : StableNodalCurve g (m + 1)} {i₀ : C.carrier → C'.carrier} (hi : IsStabilisationMap C' C i₀)
    (hs : C'.mark i.castSucc ∈ connectedComponent (C'.mark (Fin.last (m + 1))))
    (hS : ∀ x, i₀ x = C'.mark (Fin.last (m + 1)) → x ∈ S C) :
    ContinuousAt (forgetCoordinate hg i ζ) (.mk C') := by
  have hg' : 2 < 2 * g + (m + 2) := by omega
  have := compactSpace_moduli g (m + 1)
  have := t2Space g (m + 2)
  have := OrbifoldChart.firstCountableTopology fun x =>
    ⟨curveAtlas hg' x, (isOrbifoldAtlas_curveAtlas hg').apply_zero x⟩
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  by_cases hfreq : ∃ᶠ k in atTop, u k ∈ range (pointSection i)
  · obtain ⟨φ, hφ, hφu⟩ := extraction_of_frequently_atTop hfreq
    refine ⟨φ, ?_⟩
    have hlim := hu.comp hφ.tendsto_atTop
    rw [forgetCoordinate_of_mem_range hg hζ ((isCompact_range
      (pointSection i).continuous).isClosed.mem_of_tendsto hlim (.of_forall hφu))]
    refine ((((tangentBundle i).continuous_zeroSection
      (isOrbifoldAtlas_curveAtlas hg).apply_zero (curveChart hg)).comp
      (continuous_forgetClass_moduli hg)).tendsto _ |>.comp hlim).congr fun k => ?_
    exact (forgetCoordinate_of_mem_range hg hζ (hφu k)).symm
  · have hsame := (isOpen_sameComponentSet (g := g) (Fin.last (m + 1)) i.castSucc).mem_nhds
      ((mk_mem_sameComponentSet_iff (isPresented_self C')).2 hs)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((not_frequently.1 hfreq).and (hu.eventually hsame))
    choose D' D d hD' hd using fun k => exists_biholomorph_of_notMem_range hg
      (hN (k + N) (Nat.le_add_left _ _)).2 (hN (k + N) (Nat.le_add_left _ _)).1
    obtain ⟨φ, hφ, h, hD, hlim⟩ := exists_tendsToPoint_last hg hi hs hd
      ((hu.comp (tendsto_add_atTop_nat N)).congr fun k => (hD' k).symm)
    refine ⟨fun k => φ k + N, ?_⟩
    simp only [← hD', forgetCoordinate_of_apply hg hζ (hd _) (Equiv.apply_symm_apply _ _)]
    obtain ⟨x, hx, hxs, hy⟩ | ⟨hl, hy⟩ := hlim
    · rw [forgetCoordinate_of_apply hg hζ hi hx]
      exact hζ.tendsto hD (.inl ⟨hxs, fun U hU => .of_forall fun k =>
        ⟨x, mem_of_mem_nhds hU, (hy k).symm⟩⟩) (hS x hx)
    · rw [forgetCoordinate_of_notMem hg hζ hi hl, forgetClass_eq hg ⟨i₀, hi⟩]
      have := hζ.tendsto hD (.inr ⟨rfl, hy⟩) (hζ.mark_mem C)
      rwa [hζ.apply_mark] at this

/-- Near the section the value at the last mark is continuous, and zero on the section alone. -/
theorem eventually_forgetCoordinate (x : Moduli g (m + 1)) :
    ∀ᶠ y in 𝓝 (pointSection i x), ContinuousAt (forgetCoordinate hg i ζ) y ∧
      (forgetCoordinate hg i ζ y ∈ range (tangentBundle i).zeroSection →
        y ∈ range (pointSection i)) := by
  have hg' : 2 < 2 * g + (m + 2) := by omega
  have := OrbifoldChart.firstCountableTopology fun x =>
    ⟨curveAtlas hg' x, (isOrbifoldAtlas_curveAtlas hg').apply_zero x⟩
  by_contra hcon
  obtain ⟨u, hu, hcon⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  obtain ⟨C', hC'⟩ := exists_mk_eq (pointSection i x)
  obtain ⟨C, i₀, hi⟩ := exists_isStabilisation hg C'
  obtain ⟨hs, hl⟩ := (mk_mem_range_pointSection_iff hg hi).1 ⟨x, hC'.symm⟩
  rw [← hC'] at hu
  have hout : ∀ k, u k ∉ range (pointSection i) := fun k hk => hcon k ⟨by
    obtain ⟨D', hD'⟩ := exists_mk_eq (u k)
    obtain ⟨D, j, hj⟩ := exists_isStabilisation hg D'
    rw [← hD'] at hk ⊢
    obtain ⟨hs, hl⟩ := (mk_mem_range_pointSection_iff hg hj).1 hk
    exact continuousAt_forgetCoordinate hg hζ hj hs fun y hy => absurd ⟨y, hy⟩ hl, fun _ => hk⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually ((isOpen_sameComponentSet (g := g)
    (Fin.last (m + 1)) i.castSucc).mem_nhds
      ((mk_mem_sameComponentSet_iff (isPresented_self C')).2 hs)))
  choose D' D d hD' hd using fun k => exists_biholomorph_of_notMem_range hg
    (hN (k + N) (Nat.le_add_left _ _)) (hout _)
  obtain ⟨φ, hφ, h, hD, ⟨y, hy, -⟩ | ⟨-, hy⟩⟩ := exists_tendsToPoint_last hg hi hs hd
    ((hu.comp (tendsto_add_atTop_nat N)).congr fun k => (hD' k).symm)
  · exact hl ⟨y, hy⟩
  obtain ⟨k, hk, hk'⟩ := (hζ.eventually_mem hD hy).exists
  refine hcon (φ k + N) ?_
  rw [← hD']
  refine ⟨continuousAt_forgetCoordinate hg hζ (hd _) ?_ fun y hy => ?_, fun hr => ?_⟩
  · exact (mk_mem_sameComponentSet_iff (isPresented_self (D' (φ k)))).1
      (hD' (φ k) ▸ hN (φ k + N) (Nat.le_add_left _ _))
  · rwa [← hy, Equiv.symm_apply_apply] at hk
  · rw [forgetCoordinate_of_apply hg hζ (hd _) (Equiv.apply_symm_apply _ _)] at hr
    have := hk' (CurveBundle.Total.mk_mem_range_zeroSection.1 hr)
    rw [Equiv.symm_apply_eq, ← (image_nodePairs_and_mark_eq (hd _)).2] at this
    exact absurd ((D' _).injective_mark this) (Fin.castSucc_lt_last i).ne'

include hg in
/-- **Coordinates at a mark give a coordinate of the last mark** near the section at this mark. -/
theorem IsCoordinateField.exists_isTangentCoordinate :
    ∃ N Ψ, IsTangentCoordinate (g := g) i N Ψ := by
  set P := fun y : Moduli g (m + 2) => ContinuousAt (forgetCoordinate hg i ζ) y ∧
    (forgetCoordinate hg i ζ y ∈ range (tangentBundle i).zeroSection → y ∈ range (pointSection i))
  obtain ⟨pt, -⟩ := exists_threePointedSphere
  have hsec : ∀ x, forgetCoordinate hg i ζ (pointSection i x) = (tangentBundle i).zeroSection x :=
    fun x => by
      rw [forgetCoordinate_of_mem_range hg hζ ⟨x, rfl⟩, pointSection_eq_moduliSection i (.mk pt),
        forgetClass_moduliSection]
  refine ⟨interior {y | P y}, forgetCoordinate hg i ζ, isOpen_interior,
    fun y hy => (interior_subset hy).1.continuousWithinAt,
    fun x => mem_interior_iff_mem_nhds.2 (eventually_forgetCoordinate hg hζ x), fun x => ?_,
    fun y hy => (interior_subset hy).2, fun C hC => ?_⟩
  · exact hsec x
  · obtain ⟨ξ, hξ, hm, h0, hl⟩ := hζ.hasDegreeOneAt C hC
    refine ⟨ξ, hξ, hm, h0, _, hl, ?_⟩
    have hc : ContinuousAt ξ.symm 0 := h0 ▸ ξ.symm.continuousAt (ξ.map_source hm)
    have h1 : ξ.symm 0 = C.mark i := h0 ▸ ξ.left_inv hm
    filter_upwards [hc.eventually (((finite_range C.mark).subset
      (sdiff_subset (t := {C.mark i}))).isClosed.isOpen_compl.mem_nhds
        (by simp [h1]))] with z hz
    by_cases hzi : ξ.symm z = C.mark i
    · rw [hzi, extraMarkClass_mark C i (.mk pt), ← pointSection_eq_moduliSection, hsec,
        hζ.apply_mark]
      rfl
    · obtain ⟨D, -, ⟨e, he, hme⟩, hD⟩ := exists_presented_extraMark hC (fun h => hz ⟨h, hzi⟩) hg
      rw [hD]
      refine forgetCoordinate_of_apply hg hζ (i₀ := e.toEquiv) ⟨e.mdifferentiable_toFun,
        (biholHomeomorph e).isOpenEmbedding, .inl ⟨e.toEquiv.surjective, ?_, fun j => ?_⟩⟩ ?_
      · rw [← he, nodePairs_eq_empty hC]
      · rw [hme, Fin.snoc_castSucc]
      · rw [hme, Fin.snoc_last]

end GromovWitten
