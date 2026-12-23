/-
Lemmas only: the signed count of the generators of a diagram with tubes.
-/
import Canon.Lemmas.FloerAnalysis.Unblocked.Proofs.SmoothMatch
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.BigradedPushforward
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.CarriedClass
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.TubePeriodic
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.EquivDegrees
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.AgreeingTop
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.Pushed
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.PushedDiagram

/-!
# The Euler sum of a diagram with tubes

Tubes join the basepoints of a diagram of a link, until one is left.  The generators stay, with
their gradings.  The greatest degree of the hat homology moves by an even number: push the lower
circles over the feet of the tubes.  Then all tubes lie in regions of basepoints, so the
differential is that of the old diagram; and the push keeps the parity of the greatest degree.

## Main results

* `FurtherNotions.KnotFloer.hasEulerSum_of_isTubedChain`: tubes keep the signed count of the generators,
  with gradings counted from the greatest degree.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels SymmetricProductSpace
  FurtherNotions.LinkKnotFloer Manifold3
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

variable {l : ℕ} {P : Link.LinkPointed l} {ε : ℝ} {G : Fin l → ℝ × ℝ → P.D.Surface}
  {E : PointedDiagram} {y : Set E.Surface} {χ : LaurentPolynomial ℤ}

/-- **Tubes keep the Euler sum** of a diagram with torus pieces at all pairs of basepoints. -/
theorem hasEulerSum_of_isTubedChain (hl : 2 ≤ l) (hε : 0 < ε) (hε' : ε < 1)
    (hG : ∀ c, IsTorusPiece P.D (P.w c) (P.z c) ε (G c))
    (hd : Pairwise fun c c' => Disjoint (G c '' cross ε) (G c' '' cross ε))
    (hwz : Disjoint (range P.D.w) (range P.z)) (hA : P.D.IsAdmissible)
    (hv : VanishAt P.D (range P.z))
    (hχ : ∀ (T : Type) [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T]
      (h : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T) (hh : IsOrientationPreservingOn h univ)
      (𝒜 : AnalyticData (P.D.pushforward h hh)), 𝒜.HoldsForGenericPath fun J =>
        ∃ M A, IsBigraded (P.D.pushforward h hh) (h '' range P.z) M A ∧
          IsGreatest (classDegrees ((P.D.pushforward h hh).hatDifferential J) M) 0 ∧
          ∃ k, χ = LaurentPolynomial.T k * IsKnotFilteredComplex.eulerSum M A)
    (hk : E.k = 1) (hE : IsTubedChain ⟨P.D, range P.z⟩ ⟨E, y⟩) : HasEulerSum E y χ := by
  obtain ⟨-, hEA, -, -⟩ := hE.isAdmissible (finite_range P.z) hwz hA hv
  obtain ⟨f, R, hf, hR, hs, hlo, hup, hw, hy, hgr⟩ := hE.exists_isPlumbing hwz
  rw [← P.range_w] at hR hw
  have hRne : R.Nonempty := by
    refine nonempty_iff_ne_empty.2 ?_
    rintro rfl
    have h1 : f.source = univ := by rw [hf.source_eq]; simp
    have h2 : (range E.w).ncard = l := by
      rw [hw, image_empty, sdiff_empty, (f.injOn.mono (h1 ▸ subset_univ _)).ncard_image,
        ← Nat.card_coe_set_eq, Nat.card_range_of_injective P.w_injective, Nat.card_fin]
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective E.w_injective, Nat.card_fin, hk] at h2
    omega
  -- push the lower circles over the feet
  obtain ⟨φ, hφo, hφ, hφz, hj, hu⟩ := exists_pushed hε hε' hG hd hf hR hs hk hlo hw
  obtain ⟨h₁, h₂, h₃⟩ := regions_pushed hε hε' hG hd hf hR hRne hs hk hlo hup hw hφ hφz
  have hfeet : ∀ x ∉ f.source, φ x ∉ circleSet P.D.lower ∪ circleSet P.D.upper := fun x hx hc => by
    obtain ⟨c, hc'⟩ := h₁ x hx
    exact connectedComponentIn_subset _ _ hc' hc
  have hnear := agreeNear_pushed hε hε' hG hs hlo hup hφ hfeet
  have hb := isDiagramFamily_of_systemsJoined hk hj
  have hcar : IsCarried (D := P.D) (E := withLower hb hnear) (pushMap f φ) :=
    ⟨contMDiffOn_pushMap hf, contMDiffOn_symm_pushMap hf, isOrientationPreservingOn_pushMap hf hφo,
      isCarriedFamily_pushed hs hlo hfeet, isCarriedFamily_upper hε hG hup hφ hfeet⟩
  have hmatch := matchesUnblocked_pushed hf hRne hcar.lower hcar.upper h₁ h₂ h₃
  obtain ⟨hEA', T, i₁, i₂, i₃, i₄, h, hh, g, 𝒜, 𝒜', hg, hgd, hQ⟩ :=
    exists_pushforward_hatDifferential_eq (D' := withLower hb hnear) hmatch hcar.contMDiffOn
      hcar.contMDiffOn_symm hcar.isOrientationPreservingOn hA
  obtain ⟨J, J', ⟨M, A, hMA, htop, k, hk'⟩, hJ', hcoef⟩ :=
    hQ _ _ (hχ T h hh 𝒜) (holdsForGenericPath_isPlusRegular 𝒜')
  -- the gradings of the diagram with tubes
  have hcf : IsCarried f :=
    ⟨hf.contMDiffOn, hf.contMDiffOn_symm, hf.isOrientationPreservingOn,
      ⟨fun i u => hs (Or.inl (mem_iUnion.2 ⟨i, u, rfl⟩)), hlo⟩,
      ⟨fun i u => hs (Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩)), hup⟩⟩
  obtain ⟨e, he⟩ := hcf.exists_equiv
  have hME := hgr (finite_range P.z) e he _ _ (IsBigraded.of_pushforward h hh hMA)
  -- the generators of all diagrams correspond
  have himage : ∀ x, IsImage (D := P.D) (E := withLower hb hnear) (pushMap f φ) x
      (g (P.D.pushGenerator h hh x)) := fun x => by
    refine (hg _).trans ?_
    rw [show points (P.D.pushGenerator h hh x).1 = (points x.1).map h from points_map h x.1,
      Multiset.map_map]
    exact Multiset.map_congr rfl fun q _ => congrArg (pushMap f φ) (h.symm_apply_apply q)
  have hkey : ∀ x, lowerEquiv hb hnear (e x) = g (P.D.pushGenerator h hh x) := fun x => by
    refine Subtype.ext (SymmetricProductSpace.ext ((he x).trans (Eq.trans ?_ (himage x).symm)))
    refine Multiset.map_congr rfl fun q hq => congrArg f ?_
    have hq' := ((BP.isCrossing_iff P.D).1 (P.D.isCrossing_of_mem_points x hq)).2
    exact (φ.symm_apply_apply q).symm.trans (congrArg φ.symm (apply_eq_of_mem_upper hε hG hφ hq'))
  have hsurj : ∀ x', ∃ x, g (P.D.pushGenerator h hh x) = x' :=
    ((P.D.pushGenerator h hh).trans g).surjective
  have hMg : ((M ∘ P.D.pushGenerator h hh) ∘ e.symm) ∘ (lowerEquiv hb hnear).symm = M ∘ g.symm := by
    funext x'
    obtain ⟨x, rfl⟩ := hsurj x'
    simp only [comp_apply]
    rw [g.symm_apply_apply, ← hkey, Equiv.symm_apply_apply, e.symm_apply_apply]
  have hreg : ∀ p ∉ (pushMap f φ).source, ∃ i,
      p ∈ connectedComponentIn (circleSet P.D.lower ∪ circleSet P.D.upper)ᶜ (P.D.w i) := by
    have := hmatch.region
    rwa [iUnion_union_distrib] at this
  have hjoin : ∀ x x', ∃ m, (withLower hb hnear).HasDegreeDifference x x' m := fun x x' => by
    obtain ⟨x, rfl⟩ := hsurj x
    obtain ⟨x', rfl⟩ := hsurj x'
    obtain ⟨ψ⟩ := hcar.nonempty_whitneyClass hreg (himage x) (himage x')
      ((IsBigraded.of_pushforward h hh hMA).joined x x').some
    obtain ⟨Q, hQ⟩ := exists_isDomain ψ
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
      (withLower hb hnear).isCurveFamily_lower E.isCurveFamily_upper (withLower hb hnear).crosses ψ
    exact ⟨_, ψ, μ, fun i => Q (E.w i), hμ,
      fun i => (hQ _ ((withLower hb hnear).w_notMem i) _).2 rfl, rfl⟩
  have hM' : ∀ x x' m, (withLower hb hnear).HasDegreeDifference x x' m →
      ((M ∘ P.D.pushGenerator h hh) ∘ e.symm) ((lowerEquiv hb hnear).symm x) -
        ((M ∘ P.D.pushGenerator h hh) ∘ e.symm) ((lowerEquiv hb hnear).symm x') = m :=
    fun x x' m hm => by
    refine (congrArg₂ (· - ·) (congrFun hMg x) (congrFun hMg x')).trans ?_
    refine sub_eq_of_isBigraded hMA (hgd hk _ _ m ?_)
    rwa [g.apply_symm_apply, g.apply_symm_apply]
  have htop' : IsGreatest (classDegrees ((withLower hb hnear).hatDifferential J')
      (((M ∘ P.D.pushGenerator h hh) ∘ e.symm) ∘ (lowerEquiv hb hnear).symm)) 0 := by
    rwa [hMg, classDegrees_comp_symm g hcoef]
  -- the greatest degree
  obtain ⟨𝒟⟩ := Diag.nonempty_analyticData E
  obtain ⟨U, hU, hUd, hUP⟩ := holdsForGenericPath_isPlusRegular 𝒟
  refine ⟨𝒟, U, hU, hUd, fun J₀ hJ₀ => ?_⟩
  obtain ⟨c, hc, hc0⟩ := exists_isGreatest_of_agreeNear hk hEA hb hnear hj
    (fun i => (hu i).imp_right fun ⟨u, hu₁, hu₂⟩ =>
      ⟨u, fun j => congrArg Circle.degree (ContinuousMap.ext (hu₁ j)), hu₂⟩)
    hEA' hME hM' hjoin (hUP J₀ hJ₀) hJ' htop'
  refine ⟨_, _, hME.sub_left c, isGreatest_classDegrees_sub hc, k, ?_⟩
  rw [eulerSum_sub_left, hc0, Int.negOnePow_zero, Units.val_one, one_smul, hk', eulerSum_comp_symm]
  exact congrArg _ (eulerSum_comp_symm (P.D.pushGenerator h hh).symm M A).symm

end FurtherNotions.KnotFloer
