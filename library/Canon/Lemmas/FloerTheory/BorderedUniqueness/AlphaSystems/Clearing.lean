/-
An isotopy which keeps finitely many points is replaced by one of compact support off them.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.StableMappingClass.EarleEells.IsotopyExtension

/-!
# Isotopies off finitely many points

An isotopy of a surface through diffeomorphisms that keep each point of a finite set moves a
compact set off these points as an isotopy does whose support is compact and misses them; this
one also keeps the set on which the first is still.

## Main results

* `FloerTheory.BorderedUniqueness.exists_isotopy_off_finite`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function FloerAnalysis StableMappingClass.EarleEells

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  [T2Space S] [SecondCountableTopology S]

/-- **Off finitely many points.**  A family of diffeomorphisms from the identity which keeps each
point of a finite set `Q` and is still on a set `O` moves a compact set off `Q` as an
isotopy does that is still on `O` and outside a compact set off `Q`. -/
theorem exists_isotopy_off_finite {G : ℝ → S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × S => G p.1 p.2)
    (hG0 : ∀ x, G 0 x = x) {Q : Set S} (hQ : Q.Finite) (hGQ : ∀ t, ∀ q ∈ Q, G t q = q)
    {K : Set S} (hK : IsCompact K) (hKQ : Disjoint K Q) {O : Set S}
    (hGO : ∀ t, ∀ y ∈ O, G t y = y) :
    ∃ L, IsCompact L ∧ Disjoint L Q ∧ ∃ B : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (O ∪ Lᶜ),
      ∀ x ∈ K, B.map 1 x = G 1 x := by
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  have hG' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × S => (G p.1).symm p.2 :=
    fun p => Manifold.contMDiffAt_symm_family hG BoundarylessManifold.isInteriorPoint
  -- the track and a neighbourhood of the points off it
  set T : Set S := (fun p : ℝ × S => G p.1 p.2) '' (Icc 0 1 ×ˢ K)
  have hT : IsCompact T := (isCompact_Icc.prod hK).image hG.continuous
  have hQT : Q ⊆ Tᶜ := by
    rintro q hq ⟨⟨s, x⟩, hx, hxq : G s x = q⟩
    exact disjoint_left.1 hKQ hx.2 ((G s).injective (hxq.trans (hGQ s q hq).symm) ▸ hq)
  obtain ⟨D, hD, hQD, hDT⟩ := exists_compact_between hQ.isCompact hT.isClosed.isOpen_compl hQT
  -- the isotopy as a family over the line of dummy parameters
  set e : (ℝ × ℝ) × S → S := fun w => G w.1.1 w.2
  have ht : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ fun w : (ℝ × ℝ) × S => w.1.1 :=
    contDiff_fst.contMDiff.comp contMDiff_fst
  have he : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ e :=
    hG.comp (f := fun w : (ℝ × ℝ) × S => (w.1.1, w.2)) (ht.prodMk contMDiff_snd)
  let g : ((ℝ × ℝ) × S) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℂ)⟯
      ((ℝ × ℝ) × S) :=
    { toFun := fun w => (w.1, e w)
      invFun := fun w => (w.1, (G w.1.1).symm w.2)
      left_inv := fun w => Prod.ext rfl ((G w.1.1).symm_apply_apply w.2)
      right_inv := fun w => Prod.ext rfl ((G w.1.1).apply_symm_apply w.2)
      contMDiff_toFun := contMDiff_fst.prodMk he
      contMDiff_invFun := contMDiff_fst.prodMk
        (hG'.comp (f := fun w : (ℝ × ℝ) × S => (w.1.1, w.2)) (ht.prodMk contMDiff_snd)) }
  obtain ⟨Ξ, hΞ0, hΞC, hΞrest⟩ := exists_move_extending (Q := ℝ) (e := e)
    (C := (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) ×ˢ K) (hD.isClosed.isOpen_compl.preimage he.continuous)
    he.contMDiffOn g.injective.injOn (fun w _ => g.isLocalDiffeomorph w)
    ((isCompact_Icc.prod isCompact_singleton).prod hK)
    fun w hw hwD => hDT hwD ⟨(w.1.1, w.2), ⟨hw.1.1, hw.2⟩, rfl⟩
  obtain ⟨K', hK', hK'fix⟩ := Ξ.exists_support
  refine ⟨K' \ interior D, hK'.diff isOpen_interior,
    disjoint_left.2 fun x hx hxQ => hx.2 (hQD hxQ), ⟨fun t =>
      { toFun := fun x => Ξ.toFun ((t, 0), x)
        invFun := fun x => Ξ.invFun ((t, 0), x)
        left_inv := Ξ.left_inv (t, 0)
        right_inv := Ξ.right_inv (t, 0)
        contMDiff_toFun := Ξ.contMDiff_toFun.comp (contMDiff_const.prodMk contMDiff_id)
        contMDiff_invFun := Ξ.contMDiff_invFun.comp (contMDiff_const.prodMk contMDiff_id) },
      Ξ.contMDiff_toFun.comp (f := fun p : ℝ × S => ((p.1, (0 : ℝ)), p.2))
        (((contDiff_id.prodMk contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
      Ξ.contMDiff_invFun.comp (f := fun p : ℝ × S => ((p.1, (0 : ℝ)), p.2))
        (((contDiff_id.prodMk contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
      hΞ0 0, fun t y hy => ?_⟩, fun x hx => ?_⟩
  · show Ξ.toFun ((t, 0), y) = y
    rcases hy with hy | hy
    · refine hΞrest 0 y (fun s z _ hzy => ?_) t
      obtain rfl : z = y := (G s).injective (hzy.trans (hGO s y hy).symm)
      exact Eventually.of_forall fun s' => (hGO s' _ hy).trans (hGO s _ hy).symm
    · by_cases hyD : y ∈ interior D
      · exact hΞrest 0 y (fun s z hz hzy => absurd (hzy ▸ interior_subset hyD) hz) t
      · exact hK'fix (t, 0) y fun h => hy ⟨h, hyD⟩
  · show Ξ.toFun ((1, 0), x) = G 1 x
    have h := hΞC 0 x (fun s hs => ⟨⟨hs, rfl⟩, hx⟩) 1
    simp only [e, hG0, Real.smoothTransition.one] at h
    exact h

end FloerTheory.BorderedUniqueness

end
