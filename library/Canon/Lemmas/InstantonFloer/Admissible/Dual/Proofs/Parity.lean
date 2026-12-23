/-
Equal crossing parities with closed surfaces and the dual classes modulo two.
-/
import Canon.Lemmas.InstantonFloer.Admissible.Dual.Class
import Canon.Lemmas.InstantonFloer.Admissible.Dual.LinkCocycle
import Canon.Lemmas.InstantonFloer.Admissible.Dual.Proofs.SurfaceOfCycle
import Canon.Lemmas.InstantonFloer.Admissible.Dual.Transversality
import Canon.Lemmas.InstantonFloer.Admissible.Dual.Uniqueness
import Canon.Lemmas.Manifold.InteriorManifold
import Canon.Lemmas.SingularCohomology.ChangeCoefficients

/-!
# Crossing parities and dual classes

The interior of a 3-manifold is mapped with surjective differentials to two closed oriented
3-manifolds with a link in each.  The links cross the closed surfaces of the interior with the same
parity exactly when their Poincaré duals modulo two pull back to the same class of the interior.

## Main results

* `InstantonFloer.Admissible.linearCombination_push_eq_ncard`: the dual class of a link
  counts its crossings with a surface modulo two.
* `InstantonFloer.Admissible.meetSurfacesWithSameParity_iff_map_eq`: the comparison.
-/

open AlgebraicTopology Function Set
open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer.Admissible

/-- **The dual class counts crossings.**  The value modulo two of the Poincaré dual of a link on a
closed surface that is transverse to the link is the number of crossing points. -/
theorem linearCombination_push_eq_ncard {Y : BordismB.ClosedOrientedManifold 3} {n : ℕ}
    {L : Knot.Link (𝓡 3) Y.carrier n} {α : singularCocyclesB ℤ Y.carrier ℤ 2}
    (h : @BordismB.ClosedOrientedManifold.IsPoincareDual 1 2 Y
      (Submodule.Quotient.mk α) (∑ k, FurtherTheorems.loopHomologyClass (.mk (componentLoop L k))))
    {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [T2Space F] {b : singularChain F 2}
    (hb : IsModTwoFundamentalChain b) {f : C(F, Y.carrier)} (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f)
    (hfL : ∀ k, Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) f (L k)) :
    Finsupp.linearCombination ℤ (fun σ => ((α : singularCochain Y.carrier ℤ 2) σ : ZMod 2))
      (singularChainPush 2 f b) = ((f ⁻¹' L.carrier).ncard : ZMod 2) := by
  obtain ⟨μ⟩ := BordismB.FundamentalCycle.nonempty Y
  obtain ⟨τ, hτ, hτL, hτF⟩ := exists_dualCocycle Y.orientation L
  have hμ := isModTwoFundamentalChain_of_isFundamentalCycle μ.isFundamentalCycle
  have hα : (fun σ => ((α : singularCochain Y.carrier ℤ 2) σ : ZMod 2)) ∈
      singularCocyclesB (ZMod 2) Y.carrier (ZMod 2) 2 :=
    (cocycleMapCoefficients (Algebra.linearMap ℤ (ZMod 2)) 2 α).2
  have h1 := linearCombination_eq_zero_of_mem_singularCoboundariesB
    (mem_singularCoboundariesB_of_forall_cup_eq_zero Y.orientation hμ (sub_mem hα hτ)
      fun φ hφ => by
        rw [map_sub, linearCombination_sub_cochain,
          linearCombination_cochainCup_eq_sum h μ.isFundamentalCycle hφ,
          hτL _ hμ (componentLoop L) (fun _ _ => rfl) φ hφ, sub_self])
    (isModTwoCycle_singularChainPush hb.1 f)
  rwa [linearCombination_sub_cochain, sub_eq_zero, hτF F b f hb hf hfL] at h1

variable {HM : Type*} [TopologicalSpace HM] {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace HM M] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) HM} [IsManifold J ∞ M]
  {Y Y' : BordismB.ClosedOrientedManifold 3} {j : M → Y.carrier} {j' : M → Y'.carrier} {n n' : ℕ}
  {L : Knot.Link (𝓡 3) Y.carrier n} {L' : Knot.Link (𝓡 3) Y'.carrier n'}

open BordismB.ClosedOrientedManifold in
/-- **Crossing parities and dual classes.**  Let the interior of the 3-manifold `M` be mapped
smoothly and with surjective differentials to two closed oriented 3-manifolds, for instance embedded
in them.  Two links there meet the surfaces of `M` with the same parity exactly when their Poincaré
duals modulo two pull back to the same class of `H²(int M; ℤ/2)`.  The differentials matter: for
constant maps the parities say nothing, see `meetSurfacesWithSameParity_const`. -/
theorem meetSurfacesWithSameParity_iff_map_eq
    (hj : ContMDiffOn J (𝓡 3) ∞ j (J.interior M)) (hj' : ContMDiffOn J (𝓡 3) ∞ j' (J.interior M))
    (hjs : ∀ x ∈ J.interior M, Surjective (mfderiv J (𝓡 3) j x))
    (hjs' : ∀ x ∈ J.interior M, Surjective (mfderiv J (𝓡 3) j' x))
    {u : C(J.interior M, Y.carrier)} (hu : ∀ x, u x = j x)
    {u' : C(J.interior M, Y'.carrier)} (hu' : ∀ x, u' x = j' x)
    {γ : singularCohomologyB ℤ Y.carrier ℤ 2} {γ' : singularCohomologyB ℤ Y'.carrier ℤ 2}
    (hγ : @IsPoincareDual 1 2 Y γ
      (∑ k, FurtherTheorems.loopHomologyClass (.mk (componentLoop L k))))
    (hγ' : @IsPoincareDual 1 2 Y' γ'
      (∑ k, FurtherTheorems.loopHomologyClass (.mk (componentLoop L' k)))) :
    MeetSurfacesWithSameParity J (𝓡 3) (𝓡 3) j L.carrier j' L'.carrier ↔
      singularCohomologyB.map ℤ (ZMod 2) 2 u
          (singularCohomologyB.mapCoefficients (Algebra.linearMap ℤ (ZMod 2)) 2 γ) =
        singularCohomologyB.map ℤ (ZMod 2) 2 u'
          (singularCohomologyB.mapCoefficients (Algebra.linearMap ℤ (ZMod 2)) 2 γ') := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  obtain ⟨α', rfl⟩ := Submodule.Quotient.mk_surjective _ γ'
  refine Iff.trans ?_ (map_mk_eq_map_mk_iff
    (α := cocycleMapCoefficients (Algebra.linearMap ℤ (ZMod 2)) 2 α)
    (β := cocycleMapCoefficients (Algebra.linearMap ℤ (ZMod 2)) 2 α')).symm
  constructor
  · rintro ⟨-, -, m, m', K, K', hK, hK', h⟩ c hc
    -- the interior as a manifold without boundary
    obtain ⟨X, _, _, _, _, ι, hι, hιe, hιr⟩ := Manifold.exists_interiorManifold J M
    have hιJ (x : X) : ι x ∈ J.interior M := hιr ▸ mem_range_self x
    let κ : X ≃ₜ J.interior M := hιe.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hιr)
    have hs {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] {i : M → Z}
        (hi : ContMDiffOn J (𝓡 3) ∞ i (J.interior M)) : ContMDiff (𝓡 3) (𝓡 3) ∞ (i ∘ ι) :=
      contMDiffOn_univ.1 (hi.comp hι.contMDiff.contMDiffOn fun x _ => hιJ x)
    have hd {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] {i : M → Z}
        (hi : ContMDiffOn J (𝓡 3) ∞ i (J.interior M))
        (his : ∀ x ∈ J.interior M, Surjective (mfderiv J (𝓡 3) i x)) (x : X) :
        Surjective (mfderiv (𝓡 3) (𝓡 3) (i ∘ ι) x) := by
      have h1 : MDifferentiableAt J (𝓡 3) i (ι x) := (hi.contMDiffAt
        ((J.isOpen_interior (n := ∞) (by simp)).mem_nhds (hιJ x))).mdifferentiableAt (by simp)
      rw [mfderiv_comp x h1 (hι.mdifferentiable (by simp) x)]
      exact (his _ (hιJ x)).comp (hι.mfderivToContinuousLinearEquiv (by simp) x).surjective
    -- the cycle is the image of a closed surface, in general position
    obtain ⟨F, _, _, _, _, _, g, b, hb, w, d, hbc⟩ := exists_surface_of_isModTwoCycle
      (isModTwoCycle_singularChainPush hc (κ.symm : C(J.interior M, X)))
    obtain ⟨f, hgf, hfL, hfL'⟩ := exists_homotopic_transverse g (hs hj) (hd hj hjs) (hs hj')
      (hd hj' hjs') (c := Sum.elim L K) (c' := Sum.elim L' K')
      (fun k => by cases k <;> exact Knot.Link.contMDiff _ _)
      (fun k => by cases k <;> exact Knot.Link.contMDiff _ _)
    let q : C(X, J.interior M) := κ
    let f' : C(F, X) := ⟨f, f.contMDiff.continuous⟩
    have hv {Z : Type} [TopologicalSpace Z] {v : C(J.interior M, Z)}
        (β : singularCocyclesB ℤ Z (ZMod 2) 2) :
        Finsupp.linearCombination ℤ (β : singularCochain Z (ZMod 2) 2) (singularChainPush 2 v c) =
          Finsupp.linearCombination ℤ (β : singularCochain Z (ZMod 2) 2)
            (singularChainPush 2 ((v.comp q).comp f') b) := by
      have h1 : singularChainPush 2 v c = singularChainPush 2 (v.comp q)
          (singularChainPush 2 (κ.symm : C(J.interior M, X)) c) := by
        rw [← singularChainPush_comp]
        congr 2
        ext x
        simp [q]
      have h2 : singularChainBoundary Z 3 (singularChainPush 3 (v.comp q) w) =
          singularChainPush 2 (v.comp q) (singularChainPush 2 g b) -
            singularChainPush 2 (v.comp q) (singularChainPush 2 (κ.symm : C(J.interior M, X)) c) -
              (2 : ℤ) • singularChainPush 2 (v.comp q) d := by
        rw [singularChainBoundary_singularChainPush, ← map_sub, hbc, ← map_smul, ← map_sub,
          add_sub_cancel_right]
      rw [h1, ← linearCombination_eq_of_singularChainBoundary_eq β.2 h2, ← singularChainPush_comp]
      exact linearCombination_singularChainPush_eq_of_homotopic β.2
        ((ContinuousMap.Homotopic.refl _).comp hgf) hb.1
    have h2 : ⇑((u.comp q).comp f') = (j ∘ ι) ∘ f := funext fun x => hu _
    have h3 : ⇑((u'.comp q).comp f') = (j' ∘ ι) ∘ f := funext fun x => hu' _
    rw [hv, hv]
    refine (linearCombination_push_eq_ncard hγ hb (h2 ▸ (hs hj).comp f.contMDiff)
      fun k => h2 ▸ hfL (Sum.inl k)).trans (Eq.trans ?_ (linearCombination_push_eq_ncard hγ' hb
        (h3 ▸ (hs hj').comp f.contMDiff) fun k => h3 ▸ hfL' (Sum.inl k)).symm)
    rw [← CharTwo.add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff_even, h2, h3]
    exact h F ⟨fun x => ι (f x), hι.contMDiff.comp f.contMDiff⟩
      (range_subset_iff.2 fun x => hιJ _) (fun k => hfL (Sum.inr k)) fun k => hfL' (Sum.inr k)
  · intro h
    refine ⟨hj, hj', n, n', L, L', rfl, rfl, ?_⟩
    intro F _ _ _ _ _ f hf hfL hfL'
    obtain ⟨b, hb⟩ := exists_isModTwoFundamentalChain (F := F) (n := 1)
    let g : C(F, J.interior M) := ⟨fun x => ⟨f x, hf (mem_range_self x)⟩,
      f.contMDiff.continuous.subtype_mk _⟩
    have hs {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] {i : M → Z}
        (hi : ContMDiffOn J (𝓡 3) ∞ i (J.interior M)) : ContMDiff (𝓡 2) (𝓡 3) ∞ (i ∘ f) :=
      contMDiffOn_univ.1 (hi.comp f.contMDiff.contMDiffOn fun x _ => hf (mem_range_self x))
    have hg : ⇑(u.comp g) = j ∘ f := funext fun x => hu _
    have hg' : ⇑(u'.comp g) = j' ∘ f := funext fun x => hu' _
    have h1 := h _ (isModTwoCycle_singularChainPush hb.1 g)
    rw [← singularChainPush_comp, ← singularChainPush_comp] at h1
    have h2 := (linearCombination_push_eq_ncard hγ hb (hg ▸ hs hj) (hg ▸ hfL)).symm.trans
      (h1.trans (linearCombination_push_eq_ncard hγ' hb (hg' ▸ hs hj') (hg' ▸ hfL')))
    rwa [hg, hg', ← CharTwo.add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff_even] at h2

end InstantonFloer.Admissible
