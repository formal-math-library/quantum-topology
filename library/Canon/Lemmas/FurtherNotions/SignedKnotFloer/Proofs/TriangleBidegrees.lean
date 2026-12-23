/-
Lemmas only: marked diagrams with one signed triangle map have the same groups of the bidegrees.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.TriangleMove
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.RelativeGradings
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.DiffeomorphismBidegrees
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.FreeJumpSpan

/-!
# One triangle map and the groups of the bidegrees

On a diagram whose circles span the windings of all loops any two generators have one difference of
degrees, so bigradings exist and are determined up to a constant.  Let a signed triangle map go
through a generator with free jumps.  Then discs pass along its entries with their index and their
values at the marked points, so a bigrading of either diagram gives one of the other that the map
keeps.  If the map is bijective in homology, the groups of all pairs agree.

## Main results

* `FurtherNotions.SignedKnotFloer.exists_isBigrading`: bigradings exist.
* `FurtherNotions.SignedKnotFloer.IsBigrading.sub_eq_of_isTriangleStep`: they differ alike along
  triangles.
* `FurtherNotions.SignedKnotFloer.hasSameBidegreeGroups_of_triangles`: one triangle map.
-/

open Set Finsupp Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Isotopy
open PointedDiagram FarFloer FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SignedKnotFloer

section Bigradings

variable {D : PointedDiagram} {z : Finset D.Surface}

/-- Any two generators of a diagram whose circles span have one difference of degrees. -/
theorem existsUnique_hasDegreeDifference (hs : D.IsSpanned) (x y : D.Generator) :
    ∃! m, D.HasDegreeDifference x y m := by
  obtain ⟨φ⟩ := nonempty_whitneyClass_of_isSpanned hs x y
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  obtain ⟨f, hf⟩ := exists_isDomain φ
  refine ⟨_, ⟨φ, μ, fun i => f (D.w i), hμ, fun i => (hf _ (D.w_notMem i) _).2 rfl, rfl⟩, ?_⟩
  rintro _ ⟨φ', μ', n', hμ', hn', rfl⟩
  obtain ⟨f', hf'⟩ := exists_isDomain φ'
  obtain rfl : n' = fun i => f' (D.w i) := funext fun i => ((hf' _ (D.w_notMem i) _).1 (hn' i))
  exact Link.maslov_rigid_of_index (fun _ => Link.index_periodicDomain_of_isSpanned hs) hf' hf hμ'
    hμ

/-- **Bigradings exist** when the circles span. -/
theorem exists_isBigrading (hs : D.IsSpanned) (hz : D.VanishesOnPeriodic z) :
    ∃ N, IsBigrading D z N := by
  obtain ⟨L, hL⟩ := exists_isLevel hz (Γ := ℤ)
  rcases isEmpty_or_nonempty D.Generator with _ | ⟨⟨x₀⟩⟩
  · exact ⟨fun x => (0, L x), fun x => isEmptyElim x, hL⟩
  · choose M hM using fun x => (existsUnique_hasDegreeDifference hs x x₀).exists
    refine ⟨fun x => (M x, L x), fun x y m h => ?_, hL⟩
    rw [(existsUnique_hasDegreeDifference hs x x₀).unique (hM x) (h.trans (hM y)),
      add_sub_cancel_right]

/-- **A bigrading with given values.**  Let the differences of the values `V` along the pairs of `R`
be those of a bigrading.  Then some bigrading has these values. -/
theorem IsBigrading.exists_of_values {N : D.Generator → ℤ × ℤ} (hN : IsBigrading D z N)
    {ι : Type*} {V : ι → ℤ × ℤ} {R : ι → D.Generator → Prop}
    (h : ∀ i j x y, R i x → R j y → V i - V j = N x - N y) :
    ∃ N', IsBigrading D z N' ∧ ∀ i x, R i x → N' x = V i := by
  by_cases hR : ∃ i x, R i x
  · obtain ⟨i, x, hx⟩ := hR
    refine ⟨fun y => N y + (V i - N x), ⟨fun u v m hm => ?_, fun u v φ n k hn hk => ?_⟩,
      fun j y hy => ?_⟩
    · simpa using hN.degree u v m hm
    · simpa using hN.level u v φ n k hn hk
    · show N y + (V i - N x) = V j
      rw [add_sub_left_comm, ← h j i y x hy hx, add_sub_cancel]
  · exact ⟨N, hN, fun i x hx => absurd ⟨i, x, hx⟩ hR⟩

end Bigradings

/-- A chain map with entries between equal pairs that is bijective in homology gives isomorphic
groups of all pairs. -/
theorem nonempty_bidegreeGroup_addEquiv_of_map {P Q : MarkedDiagram}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin P.1.d → ℂ) (SymmetricProductSpace P.1.Surface P.1.d))}
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin Q.1.d → ℂ) (SymmetricProductSpace Q.1.Surface Q.1.d))}
    {o : CoherentOrientation 𝒥 (torus (range ∘ P.1.lower)) (torus (range ∘ P.1.upper))}
    {o' : CoherentOrientation 𝒥' (torus (range ∘ Q.1.lower)) (torus (range ∘ Q.1.upper))}
    {J : EndomorphismPath 𝓘(ℝ, Fin P.1.d → ℂ) (SymmetricProductSpace P.1.Surface P.1.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin Q.1.d → ℂ) (SymmetricProductSpace Q.1.Surface Q.1.d)}
    {N : P.1.Generator → ℤ × ℤ} (hN : IsBigrading P.1 P.2 N) {N' : Q.1.Generator → ℤ × ℤ}
    (hN' : IsBigrading Q.1 Q.2 N') {F : (Q.1.Generator →₀ ℤ) →ₗ[ℤ] (P.1.Generator →₀ ℤ)}
    (hF : ∀ x x', F (single x 1) x' ≠ 0 → N x' = N' x)
    (hcomm : F ∘ₗ blockedDifferential Q.2 o' J' = blockedDifferential P.2 o J ∘ₗ F)
    (hinj : ∀ a, blockedDifferential Q.2 o' J' a = 0 →
      F a ∈ LinearMap.range (blockedDifferential P.2 o J) →
        a ∈ LinearMap.range (blockedDifferential Q.2 o' J'))
    (hsurj : ∀ v, blockedDifferential P.2 o J v = 0 → ∃ a, blockedDifferential Q.2 o' J' a = 0 ∧
      v - F a ∈ LinearMap.range (blockedDifferential P.2 o J)) (b : ℤ × ℤ) :
    Nonempty (bidegreeGroup P.1 P.2 o J N b ≃+ bidegreeGroup Q.1 Q.2 o' J' N' b) := by
  have h := nonempty_supportedHomology_linearEquiv_of_homogeneous (N := N') (N' := N) (c := 0)
    (hN'.blockedDifferential_single_mem o' J') (hN.blockedDifferential_single_mem o J)
    (fun x y hy => by
      rw [Finset.mem_coe, mem_support_iff] at hy
      exact (hF x y hy).trans (add_zero _).symm) hcomm hinj hsurj b
  rw [add_zero] at h
  exact ⟨h.some.toAddEquiv.symm⟩

/-- **Both directions from one map.**  Let bigradings of two rigid diagrams exist and differ alike
along the pairs of `R`.  If every two generic sets of paths have a pair over which, for one pair of
systems, a chain map with entries in `R` is bijective in homology, each diagram has the groups of
all pairs of the other. -/
theorem carriesBidegrees_both_of_map {P Q : MarkedDiagram} (hP : IsRigid P.1 P.2)
    (hQ : IsRigid Q.1 Q.2) {B : P.1.Generator → ℤ × ℤ} (hB : IsBigrading P.1 P.2 B)
    {B' : Q.1.Generator → ℤ × ℤ} (hB' : IsBigrading Q.1 Q.2 B')
    {R : Q.1.Generator → P.1.Generator → Prop}
    (htransfer : ∀ {N N' x y x' y'}, IsBigrading P.1 P.2 N → IsBigrading Q.1 Q.2 N' → R x x' →
      R y y' → N' x - N' y = N x' - N y')
    (A : AnalyticData P.1) (A' : AnalyticData Q.1)
    (hmap : ∀ Good Good', A.HoldsForGenericPath Good → A'.HoldsForGenericPath Good' →
      ∃ J J', Good J ∧ Good' J' ∧
        ∃ (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ P.1.lower))
            (torus (range ∘ P.1.upper)))
          (o' : CoherentOrientation {K | A'.IsPath K} (torus (range ∘ Q.1.lower))
            (torus (range ∘ Q.1.upper)))
          (F : (Q.1.Generator →₀ ℤ) →ₗ[ℤ] (P.1.Generator →₀ ℤ)),
          (∀ x x', F (single x 1) x' ≠ 0 → R x x') ∧
          F ∘ₗ blockedDifferential Q.2 o' J' = blockedDifferential P.2 o J ∘ₗ F ∧
          (∀ a, blockedDifferential Q.2 o' J' a = 0 →
            F a ∈ LinearMap.range (blockedDifferential P.2 o J) →
              a ∈ LinearMap.range (blockedDifferential Q.2 o' J')) ∧
          ∀ v, blockedDifferential P.2 o J v = 0 →
            ∃ a, blockedDifferential Q.2 o' J' a = 0 ∧
              v - F a ∈ LinearMap.range (blockedDifferential P.2 o J)) :
    CarriesBidegrees P Q ∧ CarriesBidegrees Q P := by
  have hPP := carriesBidegrees_self P hP
  have hQQ := carriesBidegrees_self Q hQ
  refine ⟨carriesBidegrees_of_generic_pair hPP hQQ A A' fun Good Good' hG hG' => ?_,
    carriesBidegrees_of_generic_pair hQQ hPP A' A fun Good' Good hG' hG => ?_⟩
  · obtain ⟨J, J', hJ, hJ', o, o', F, hFR, hcomm, hinj, hsurj⟩ := hmap Good Good' hG hG'
    refine ⟨J, J', hJ, hJ', fun o₁ N' hN' => ?_⟩
    obtain ⟨N, hN, hval⟩ := hB.exists_of_values (V := N') (R := R) fun _ _ _ _ => htransfer hB hN'
    exact ⟨o, N, hN, fun b => ⟨(nonempty_bidegreeGroup_addEquiv_of_map hN hN'
      (fun x x' h => hval x x' (hFR x x' h)) hcomm hinj hsurj b).some.trans
        (nonempty_bidegreeGroup_addEquiv_system hQ o' o₁ J' hN' b).some⟩⟩
  · obtain ⟨J, J', hJ, hJ', o, o', F, hFR, hcomm, hinj, hsurj⟩ := hmap Good Good' hG hG'
    refine ⟨J', J, hJ', hJ, fun o₁ N hN => ?_⟩
    obtain ⟨N', hN', hval⟩ := hB'.exists_of_values (V := N) (R := fun x' x => R x x')
      fun _ _ _ _ hx hy => (htransfer hN hB' hx hy).symm
    exact ⟨o', N', hN', fun b => ⟨(nonempty_bidegreeGroup_addEquiv_of_map hN hN'
      (fun x x' h => (hval x' x (hFR x x' h)).symm) hcomm hinj hsurj b).some.symm.trans
        (nonempty_bidegreeGroup_addEquiv_system hP o o₁ J hN b).some⟩⟩

section Triangles

variable {D : PointedDiagram} {z : Finset D.Surface} {a b c : Fin D.d → Circle → D.Surface}
  {ha : IsDiagramFamily D a} {hb : IsDiagramFamily D b} {hc : IsDiagramFamily D c}
  {hab : CurveFamily.Crosses a b} {hac : CurveFamily.Crosses a c}
  {θ : SymmetricProductSpace D.Surface D.d}

/-- **Bigradings differ alike along triangles** when the circles of `(a, c)` span. -/
theorem IsBigrading.sub_eq_of_isTriangleStep (hbc : CurveFamily.Crosses b c)
    (hz : ∀ p ∈ range D.w ∪ (z : Set D.Surface),
      p ∉ circleSet a ∧ p ∉ circleSet b ∧ p ∉ circleSet c)
    (hθb : θ ∈ torus (range ∘ b)) (hθc : θ ∈ torus (range ∘ c)) (hθ : HasFreeJumps D z b c θ)
    (hs : (withCircles ha hc hac).IsSpanned) {N : (withCircles ha hc hac).Generator → ℤ × ℤ}
    (hN : IsBigrading (withCircles ha hc hac) z N)
    {N' : (withCircles ha hb hab).Generator → ℤ × ℤ}
    (hN' : IsBigrading (withCircles ha hb hab) z N') {x y : (withCircles ha hb hab).Generator}
    {x' y' : (withCircles ha hc hac).Generator} (hx : IsTriangleStep D z a b c θ x.1 x'.1)
    (hy : IsTriangleStep D z a b c θ y.1 y'.1) : N' x - N' y = N x' - N y' := by
  obtain ⟨φ, f, n, hf, hn⟩ := exists_isDomain_of_span hs.exists_degree_eq_sum x' y'
  have hw := fun i => (hf _ ((withCircles ha hc hac).w_notMem i) _).2 (hn i).symm
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    (withCircles ha hc hac).isCurveFamily_lower (withCircles ha hc hac).isCurveFamily_upper hac φ
  obtain ⟨φ', hμ', hφ'⟩ := exists_class_of_isTriangleStep ha hb hc hab hbc hac hz hθb hθc hθ hx hy
    φ hμ
  refine Prod.ext ?_ (level_sub_level_eq_of_isTriangleStep ha hb hc hab hbc hac hz hθb hθc hθ hx hy
    hN'.level hN.level (Or.inl ⟨φ, n, hw⟩))
  exact (hN'.degree x y _ ⟨φ', μ, fun _ => n, hμ', fun i => hφ' _ (Or.inl ⟨i, rfl⟩) _ (hw i),
    rfl⟩).trans (hN.degree x' y' _ ⟨φ, μ, fun _ => n, hμ, hw, rfl⟩).symm

end Triangles

/-- **One triangle map.**  If every two generic sets hold a pair of paths over which some chain map
with entries on triangles through a generator with free jumps is bijective in homology, the two
diagrams have the same groups of all pairs, in both directions. -/
theorem hasSameBidegreeGroups_of_triangles {D : PointedDiagram} {z : Finset D.Surface}
    {a b c : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a) (hb : IsDiagramFamily D b)
    (hc : IsDiagramFamily D c) (hab : CurveFamily.Crosses a b) (hbc : CurveFamily.Crosses b c)
    (hac : CurveFamily.Crosses a c) (hQ : IsRigid (withCircles ha hb hab) z)
    (hP : IsRigid (withCircles ha hc hac) z) {θ : SymmetricProductSpace D.Surface D.d}
    (hθb : θ ∈ torus (range ∘ b)) (hθc : θ ∈ torus (range ∘ c)) (hθ : HasFreeJumps D z b c θ)
    (A : AnalyticData (withCircles ha hc hac)) (A' : AnalyticData (withCircles ha hb hab))
    (hmap : ∀ Good Good', A.HoldsForGenericPath Good → A'.HoldsForGenericPath Good' →
      ∃ J J', Good J ∧ Good' J' ∧
        ∃ (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ a)) (torus (range ∘ c)))
          (o' : CoherentOrientation {K | A'.IsPath K} (torus (range ∘ a)) (torus (range ∘ b)))
          (F : ((withCircles ha hb hab).Generator →₀ ℤ) →ₗ[ℤ]
            ((withCircles ha hc hac).Generator →₀ ℤ)),
          (∀ x x', F (single x 1) x' ≠ 0 → IsTriangleStep D z a b c θ x.1 x'.1) ∧
          F ∘ₗ blockedDifferential (D := withCircles ha hb hab) z o' J' =
            blockedDifferential (D := withCircles ha hc hac) z o J ∘ₗ F ∧
          (∀ v, blockedDifferential (D := withCircles ha hb hab) z o' J' v = 0 →
            F v ∈ LinearMap.range (blockedDifferential (D := withCircles ha hc hac) z o J) →
              v ∈ LinearMap.range (blockedDifferential (D := withCircles ha hb hab) z o' J')) ∧
          ∀ v, blockedDifferential (D := withCircles ha hc hac) z o J v = 0 →
            ∃ u, blockedDifferential (D := withCircles ha hb hab) z o' J' u = 0 ∧
              v - F u ∈ LinearMap.range (blockedDifferential (D := withCircles ha hc hac) z o J)) :
    HasSameBidegreeGroups ⟨withCircles ha hc hac, z⟩ ⟨withCircles ha hb hab, z⟩ ∧
      HasSameBidegreeGroups ⟨withCircles ha hb hab, z⟩ ⟨withCircles ha hc hac, z⟩ := by
  have hspan := isSpanned_iff_of_hasFreeJumps ha hb hc hab hbc hac hθ
  suffices key : (withCircles ha hc hac).IsSpanned →
      CarriesBidegrees ⟨withCircles ha hc hac, z⟩ ⟨withCircles ha hb hab, z⟩ ∧
        CarriesBidegrees ⟨withCircles ha hb hab, z⟩ ⟨withCircles ha hc hac, z⟩ from
    ⟨fun hs => ⟨hspan.1 hs, (key hs).1⟩, fun hs => ⟨hspan.2 hs, (key (hspan.2 hs)).2⟩⟩
  intro hs
  obtain ⟨B, hB⟩ := exists_isBigrading hs hP.vanishes
  obtain ⟨B', hB'⟩ := exists_isBigrading (hspan.1 hs) hQ.vanishes
  exact carriesBidegrees_both_of_map (P := ⟨withCircles ha hc hac, z⟩)
    (Q := ⟨withCircles ha hb hab, z⟩) hP hQ hB hB'
    (R := fun x x' => IsTriangleStep D z a b c θ x.1 x'.1)
    (fun hN hN' => hN.sub_eq_of_isTriangleStep (hb := hb) hbc (notMem_circleSet_of_isRigid hQ hP)
      hθb hθc hθ hs hN') A A' hmap

end FurtherNotions.SignedKnotFloer

end
