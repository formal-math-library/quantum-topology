/-
Lemmas only: the natural map from `HF^∞` to `HF⁺` in its exact triangle.
-/
import Canon.Lemmas.FloerTheory.CorrectionTerm.Proofs.SignedLevels

/-!
# The natural map from `HF^∞` to `HF⁺`

The quotient of `CF^∞` by the pairs `[x, i]` with `i < 0` is `CF⁺`, so the two homologies lie in an
exact triangle with `HF⁻`.  On a rational homology sphere, at a generic path, this is proved for the
relation `FloerAnalysis.MapsToPlus`: it is the graph of the map `HF^∞ → HF⁺` of that triangle, which
keeps the degree (Ozsváth and Szabó, *Absolutely graded Floer homologies*, Section 2).

## Main results

* `FloerAnalysis.GradedTower.exists_exact_mapsToPlus`: the triangle of a graded complex with levels.
* `FloerTheory.CorrectionTerm.holdsForGenericPath_mapsToPlus`: the triangle of a diagram.
-/

open scoped Manifold ContDiff Polynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis

noncomputable section

namespace FloerAnalysis.GradedTower

open FlavourLevels

open Classical in
/-- The map between the chains on two sets of levels which keeps the generators on the common
levels and discards the others. -/
private theorem exists_restriction (R : Type*) [CommRing R] (G : Type*) (L L' : Set ℤ) :
    ∃ T : (G × L →₀ R) →ₗ[R] (G × L' →₀ R),
      (∀ (v : G × L →₀ R) (x : G) (j : L'),
        T v (x, j) = if h : (j : ℤ) ∈ L then v (x, ⟨j, h⟩) else 0) ∧
      ∀ (x : G) (i : L) (r : R) (h : (i : ℤ) ∈ L'),
        T (Finsupp.single (x, i) r) = Finsupp.single (x, (⟨i, h⟩ : L')) r := by
  have hf (K : Set ℤ) : Function.Injective fun p : G × K => (p.1, (p.2 : ℤ)) :=
    fun _ _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  refine ⟨Finsupp.lcomapDomain _ (hf L') ∘ₗ
    Finsupp.lmapDomain R R (fun p : G × L => (p.1, (p.2 : ℤ))), fun v x j => ?_,
    fun x i r h => Finsupp.ext fun ⟨y, k⟩ => ?_⟩
  · change Finsupp.mapDomain (fun p : G × L => (p.1, (p.2 : ℤ))) v (x, (j : ℤ)) = _
    split_ifs with h
    · exact Finsupp.mapDomain_apply (hf L) v (x, ⟨j, h⟩)
    · by_contra hne
      obtain ⟨p, -, hp⟩ := Finset.mem_image.1
        (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hne))
      have q : (p.2 : ℤ) = j := congrArg Prod.snd hp
      exact h (by rw [← q]; exact p.2.2)
  · change Finsupp.mapDomain (fun p : G × L => (p.1, (p.2 : ℤ))) (Finsupp.single (x, i) r)
      (y, (k : ℤ)) = Finsupp.single (x, (⟨i, h⟩ : L')) r (y, k)
    rw [Finsupp.mapDomain_single, Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr
      ⟨fun q => Prod.ext (congrArg Prod.fst q :) (Subtype.ext (congrArg Prod.snd q :)),
        fun q => Prod.ext (congrArg Prod.fst q :)
          (congrArg (fun p : G × L' => (p.2 : ℤ)) q :)⟩ rfl rfl

open Classical in
/-- A coordinate of the action of `U`. -/
private theorem lowerLevel_coord {R : Type*} [CommRing R] {G : Type*} (L : Set ℤ)
    (v : G × L →₀ R) (x : G) (j : L) :
    lowerLevel R G L v (x, j) = if h : (j : ℤ) + 1 ∈ L then v (x, ⟨j + 1, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, Finsupp.add_apply, ha, hb]
    split_ifs
    · rfl
    · exact add_zero 0
  | single p r =>
    obtain ⟨y, i⟩ := p
    have key : lowerLevel R G L (Finsupp.single (y, i) r) =
        if h : (i : ℤ) - 1 ∈ L then Finsupp.single (y, (⟨i - 1, h⟩ : L)) r else 0 := by
      by_cases h : (i : ℤ) - 1 ∈ L
      all_goals first
        | (simp [lowerLevel, h]; done)
        | (refine (Finsupp.linearCombination_single ..).trans ?_; simp [h]; done)
    rw [key]
    by_cases e : y = x ∧ (i : ℤ) = j + 1
    · obtain ⟨rfl, e⟩ := e
      have hi : (i : ℤ) - 1 ∈ L := by
        rw [e, add_sub_cancel_right]
        exact j.2
      have hj : (j : ℤ) + 1 ∈ L := by
        rw [← e]
        exact i.2
      have e1 : (⟨(i : ℤ) - 1, hi⟩ : L) = j := Subtype.ext (by change (i : ℤ) - 1 = j; omega)
      have e2 : (⟨(j : ℤ) + 1, hj⟩ : L) = i := Subtype.ext e.symm
      rw [dif_pos hi, dif_pos hj, e1, e2, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · refine Eq.trans (b := (0 : R)) ?_ ?_
      · split_ifs with h
        · rw [Finsupp.single_apply, if_neg]
          intro q
          have q1 : y = x := congrArg Prod.fst q
          have q2 : (i : ℤ) - 1 = j := congrArg (fun p : G × L => (p.2 : ℤ)) q
          exact e ⟨q1, by omega⟩
        · rfl
      · split_ifs with h
        · symm
          rw [Finsupp.single_apply, if_neg]
          intro q
          have q1 : y = x := congrArg Prod.fst q
          have q2 : (i : ℤ) = j + 1 := congrArg (fun p : G × L => (p.2 : ℤ)) q
          exact e ⟨q1, q2⟩
        · rfl

/-- A coordinate of the differential of a generator. -/
private theorem differential_single_coord {R : Type*} [CommRing R] {G : Type*} [Finite G]
    {c : G → G → ℤ → R} (hc : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G)
    (i j : L) (r : R) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, j) = r * c x y ((i : ℤ) - j) := by
  classical
  have e : levelDifferential c L (Finsupp.single (x, i) r) =
      r • ∑ᶠ p : G × L, Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) := by
    first
      | exact Finsupp.linearCombination_single ..
      | (simp only [levelDifferential, Finsupp.linearCombination_single]; done)
      | (simp [levelDifferential]; done)
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    have hS : (⋃ z : G, (fun n : ℤ => (z, n)) '' {n | c x z n ≠ 0}).Finite :=
      Set.finite_iUnion fun z => (hc x z).image _
    have hg : Function.Injective fun p : G × L => (p.1, (i : ℤ) - p.2) := fun p q e => by
      have e1 : p.1 = q.1 := (congrArg Prod.fst e :)
      have e2 : (i : ℤ) - p.2 = i - q.2 := congrArg Prod.snd e
      exact Prod.ext e1 (Subtype.ext (by omega))
    refine (hS.preimage hg.injOn).subset fun p hp => ?_
    rw [Set.mem_preimage, Set.mem_iUnion]
    exact ⟨p.1, (i : ℤ) - p.2, fun h =>
      hp ((congrArg (Finsupp.single p) h).trans (Finsupp.single_zero p)), rfl⟩
  have h1 : (∑ᶠ p : G × L, Finsupp.single p (c x p.1 ((i : ℤ) - p.2))) (y, j) =
      ∑ᶠ p : G × L, Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) (y, j) :=
    (Finsupp.applyAddHom (y, j)).map_finsum hs
  have h0 : ∀ p : G × L, p ≠ (y, j) →
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) (y, j) = 0 := fun p hp => by
    rw [Finsupp.single_apply, if_neg hp]
  have h2 : ∑ᶠ p : G × L, Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) (y, j) =
      c x y ((i : ℤ) - j) := by
    rw [finsum_eq_single _ (y, j) h0]
    exact Finsupp.single_eq_same
  rw [e, Finsupp.smul_apply, h1, h2, smul_eq_mul]

/-- **`π` in the exact triangle** of a graded complex with levels whose differential squares to
zero: the relation is the graph of a linear map of degree zero. -/
theorem exists_exact_mapsToPlus {R : Type*} [CommRing R] {G : Type*} [Finite G]
    {c : G → G → ℤ → R} {M : G → ℤ} (H : IsGradedBy c M)
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0) :
    ∃ (i : levelHomology c Flavour.minus.levels →ₗ[R[X]] levelHomology c Flavour.infinity.levels)
      (p : levelHomology c Flavour.infinity.levels →ₗ[R[X]] levelHomology c Flavour.plus.levels)
      (k : levelHomology c Flavour.plus.levels →ₗ[R[X]] levelHomology c Flavour.minus.levels),
      (∀ h g, LevelMapsToPlus c h g ↔ p h = g) ∧
        Function.Exact i p ∧ Function.Exact p k ∧ Function.Exact k i ∧
        ∀ n, ∀ h ∈ levelInfinityPiece c M n, p h ∈ levelPlusPiece c M n := by
  have mM (i : ℤ) : i ∈ Flavour.minus.levels ↔ i < 0 := Iff.rfl
  have mP (i : ℤ) : i ∈ Flavour.plus.levels ↔ 0 ≤ i := Iff.rfl
  have mI (i : ℤ) : i ∈ Flavour.infinity.levels ↔ True := Iff.rfl
  obtain ⟨iM, hiM, hiM'⟩ := exists_restriction R G Flavour.minus.levels Flavour.infinity.levels
  obtain ⟨sP, hsP, -⟩ := exists_restriction R G Flavour.plus.levels Flavour.infinity.levels
  obtain ⟨rM, hrM, -⟩ := exists_restriction R G Flavour.infinity.levels Flavour.minus.levels
  obtain ⟨rP, hrP, -⟩ := exists_restriction R G Flavour.infinity.levels Flavour.plus.levels
  have hπ : plusProjection R G = rP :=
    LinearMap.ext fun v => Finsupp.ext fun ⟨x, j⟩ => by
      rw [projection_apply]
      have e := (hrP v x j).trans (dif_pos ((mI (j : ℤ)).2 trivial))
      exact e.symm
  have hd : ∀ v, iM (levelDifferential c Flavour.minus.levels v) =
      levelDifferential c Flavour.infinity.levels (iM v) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | single p r =>
      obtain ⟨x, i⟩ := p
      refine Finsupp.ext fun ⟨y, k⟩ => ?_
      rw [hiM' x i r ((mI _).2 trivial), hiM]
      by_cases hk : (k : ℤ) < 0
      · rw [dif_pos ((mM _).2 hk)]
        exact (differential_single_coord H.finite _ x y i _ r).trans
          (differential_single_coord H.finite Flavour.infinity.levels x y
            ⟨i, (mI _).2 trivial⟩ k r).symm
      · rw [dif_neg fun h => hk ((mM _).1 h)]
        have hi : (i : ℤ) < 0 := (mM _).1 i.2
        have hn : (i : ℤ) - k < 0 := by omega
        have z : r * c x y ((i : ℤ) - k) = 0 := by
          rw [H.eq_zero_of_neg x y _ hn, mul_zero]
        exact ((differential_single_coord H.finite _ x y _ k r).trans z).symm
  refine Exists.elim (PolynomialHomology.exists_exact (H.commute .minus) (H.commute .infinity)
    (H.commute .plus) iM (plusProjection R G) sP rM hsq hd
    (projection_differential H) ?_ ?_ ?_ ?_ ?_ ?_) ?main
  case main =>
    rintro i ⟨p, k, h₁, h₂, h₃, -, hp⟩
    refine ⟨i, p, k, fun h g => ?_, h₁, h₂, h₃, fun n h hh => ?_⟩
    · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (H.commute .infinity) h
      exact (mapsToPlus_iff H v hv g).trans
        ⟨fun e => (hp v hv).trans e.symm, fun e => e.symm.trans (hp v hv)⟩
    · obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute .infinity) hh
      refine (hp v hv).symm ▸ cycleClass_mem_piece (H.commute .plus)
        ((Finsupp.mem_supported' R _).2 fun ⟨x, j⟩ hj => ?_)
      rw [projection_apply]
      exact (Finsupp.mem_supported' R _).1 hs _ fun e => hj (by simpa [levelDegree] using e)
  all_goals
    intro v
    refine Finsupp.ext fun ⟨x, j⟩ => ?_
    have hj := j.2
    simp only [mM, mP, mI] at hj
    by_cases h1 : (j : ℤ) < 0 <;> by_cases h2 : (j : ℤ) + 1 < 0 <;>
      by_cases h3 : 0 ≤ (j : ℤ) <;> by_cases h4 : 0 ≤ (j : ℤ) + 1 <;>
      first
        | (exfalso; omega)
        | (simp only [hπ, lowerLevel_coord, hiM, hsP, hrM, hrP, Finsupp.add_apply,
            Finsupp.coe_zero, Pi.zero_apply, mM, mP, mI, h1, h2, h3, h4, ↓reduceDIte,
            Subtype.coe_eta, add_zero, zero_add]; done)
        | (simp [hπ, lowerLevel_coord, hiM, hsP, hrM, hrP, mM, mP, mI, h1, h2, h3, h4]; done)

end FloerAnalysis.GradedTower

namespace FloerTheory.CorrectionTerm

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}

/-- **The natural map `π : HF^∞ → HF⁺` of a rational homology sphere.**  At a generic path of a
diagram `FloerAnalysis.MapsToPlus` is the graph of a map `p` over `ℤ[U]` in an exact triangle
`HF⁻ → HF^∞ → HF⁺ → HF⁻`, with range `FloerAnalysis.infinityImage`, and `p` keeps the degree. -/
theorem holdsForGenericPath_mapsToPlus (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hg : 0 < D.genus) (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    D.HoldsForGenericPath fun J => ∀ or : D.Orientations,
      ∃ (i : D.integralHomology or J .minus (D.spinGenerators t) →ₗ[ℤ[X]]
          infinityHomology or J (D.spinGenerators t))
        (p : infinityHomology or J (D.spinGenerators t) →ₗ[ℤ[X]]
          plusHomology or J (D.spinGenerators t))
        (k : plusHomology or J (D.spinGenerators t) →ₗ[ℤ[X]]
          D.integralHomology or J .minus (D.spinGenerators t)),
        (∀ h g, MapsToPlus or J (D.spinGenerators t) h g ↔ p h = g) ∧
          Function.Exact i p ∧ Function.Exact p k ∧ Function.Exact k i ∧
          LinearMap.range p = infinityImage or J (D.spinGenerators t) ∧
          ∀ M n, ∀ h ∈ infinityPiece or J (D.spinGenerators t) M n,
            p h ∈ plusPiece or J (D.spinGenerators t) M n := by
  refine AnalyticDiagram.holdsForGenericPath_mono (holdsForGenericPath_signedLevels hY hg t)
    fun J hJ or => ?_
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have H (M) (hM : D.IsRelativeGrading (D.spinGenerators t) M) :=
    GradedTower.exists_exact_mapsToPlus (GradedTower.isGradedBy_integralCoefficients or J hM
      (RationalGrading.gradingIndeterminacy_eq_zero hY D hg _)) (hJ or).1
  obtain ⟨M₀, hM₀⟩ := RationalGrading.exists_isRelativeGrading hY D hg
  obtain ⟨i, p, k, hp, h₁, h₂, h₃, -⟩ := H M₀ (hM₀ _)
  refine ⟨i, p, k, hp, h₁, h₂, h₃, le_antisymm ?_ (Submodule.span_le.2 ?_), fun M n h hh => ?_⟩
  · rintro _ ⟨h, rfl⟩
    exact Submodule.subset_span ⟨h, (hp h _).2 rfl⟩
  · rintro g ⟨h, hh⟩
    exact ⟨h, (hp h g).1 hh⟩
  · obtain ⟨-, p', -, hp', -, -, -, hd⟩ := H M.1 M.2.1
    have e : p' h = p h := ((hp h (p' h)).1 ((hp' h _).2 rfl)).symm
    exact e.subst (motive := fun g => g ∈ plusPiece or J (D.spinGenerators t) M n) (hd n h hh)

end FloerTheory.CorrectionTerm

end
