/-
The start of the induction on the wound circles: one line without any.
-/
import Canon.Lemmas.FloerTheory.InfinityIntegral.FoldedInvariant
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.BaseLines
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.IntegralTowers
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.Windings

/-!
# One line when no circle is wound

The windings of no circle present a rational homology sphere.  The homology of the signed counts
of all multiplicities on a part is `ℤ[U, U⁻¹]`, so with `U = 1` it is `ℤ`.

## Main results

* `FloerTheory.TwistedInfinity.nonempty_foldedHomology_equiv_of_laurent`: one tower folds to one line.
* `FloerTheory.TwistedInfinity.isGradedBy_tamedCount`: signed counts are graded.
* `FloerTheory.TwistedInfinity.hasIntegralLines_zero`: the start of the induction.
-/

open scoped LaurentPolynomial Manifold Matrix
open Polynomial Set HeegaardFloer FloerAnalysis FloerAnalysis.GradedTower
open FloerAnalysis.Degeneration FloerTheory.TorsionNonvanishing

noncomputable section

namespace FloerTheory.TwistedInfinity

/-- **One tower folds to one line**, over any ring. -/
theorem nonempty_foldedHomology_equiv_of_laurent {R G : Type*} [CommRing R] [Finite G]
    {c : G → G → ℤ → R} {M : G → ℤ} (H : IsGradedBy c M)
    (e : levelHomology c Flavour.infinity.levels ≃ₗ[R[X]] R[T;T⁻¹]) :
    Nonempty (foldedHomology c ≃ₗ[R] R) := by
  classical
  let c' : Unit → Unit → ℤ → R := fun _ _ _ => 0
  have H' : IsGradedBy c' fun _ => 0 := ⟨fun _ _ _ _ => rfl, fun _ _ _ h => absurd rfl h⟩
  have h0 : foldedDifferential c' = 0 := Finsupp.lhom_ext fun x r => Finsupp.ext fun y => by
    rw [foldedDifferential_single_apply, finsum_zero, mul_zero]
    rfl
  obtain ⟨e'⟩ := nonempty_infinity_equiv_laurent (p := 0) (v := Finsupp.single () (1 : R)) H'
    ((Finsupp.mem_supported' R _).2 fun x hx => absurd (by simp) hx)
    (by rw [h0]; rfl)
    (fun r hr => by
      obtain ⟨w, hw⟩ := hr
      rw [h0] at hw
      simpa using (DFunLike.congr_fun hw ()).symm)
    fun w _ => ⟨w (), 0, by
      rw [map_zero]
      ext
      simp⟩
  obtain ⟨f⟩ := nonempty_foldedHomology_equiv H H' (e.trans e'.symm)
  refine ⟨f.trans ((Submodule.quotEquivOfEqBot _ ?_).trans ((LinearEquiv.ofEq _ ⊤ ?_).trans
    (Submodule.topEquiv.trans (Finsupp.uniqueLinearEquiv R R ()))))⟩
  · rw [h0, LinearMap.range_zero]
    exact Submodule.ker_subtype _
  · rw [h0, LinearMap.ker_zero]

/-- **One line at `U = 1` from one tower.** -/
theorem exists_hasOneLine_zero {G : Type*} [Fintype G] {c : G → G → ℤ → ℤ} {M : G → ℤ}
    (H : IsGradedBy c M) (e : levelHomology c Flavour.infinity.levels ≃ₗ[ℤ[X]] ℤ[T;T⁻¹])
    {D : Matrix G G (Laurent 0)} (hD : ∀ y x, D y x = ((∑ᶠ n, c x y n : ℤ) : Laurent 0)) :
    ∃ χ : Laurent 0 →+* ℤ, HasOneLine χ D := by
  obtain ⟨f⟩ := nonempty_foldedHomology_equiv_of_laurent H e
  let χ : Laurent 0 ≃+* ℤ := AddMonoidAlgebra.uniqueRingEquiv (Fin 0 → ℤ)
  let φ : (G → Laurent 0) → (G →₀ ℤ) := fun v => Finsupp.equivFunOnFinite.symm fun x => χ (v x)
  have hφ (v : G → Laurent 0) : foldedDifferential c (φ v) = φ (D *ᵥ v) := by
    ext y
    rw [← Finsupp.univ_sum_single (φ v), map_sum, Finsupp.finsetSum_apply]
    simp only [foldedDifferential_single_apply]
    refine Eq.trans ?_ (map_sum χ _ _).symm
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = χ (D y x * v x)
    rw [hD, map_mul, map_intCast, mul_comm]
    rfl
  have hsurj (w : G →₀ ℤ) : φ (fun x => χ.symm (w x)) = w := Finsupp.ext fun x =>
    χ.apply_symm_apply (w x)
  have hinj {v w : G → Laurent 0} (h : φ v = φ w) : v = w := funext fun x =>
    χ.injective (DFunLike.congr_fun h x)
  have h0 : φ 0 = 0 := Finsupp.ext fun x => map_zero χ
  have hker (v : ↥(LinearMap.ker D.mulVecLin)) : φ v ∈ LinearMap.ker (foldedDifferential c) := by
    rw [LinearMap.mem_ker, hφ, show D *ᵥ v.1 = 0 from v.2, h0]
  refine ⟨χ, { toFun := fun v => f (Submodule.Quotient.mk ⟨φ v, hker v⟩)
               map_add' := fun v w => ?_
               map_smul' := fun r v => ?_ }, fun n => ?_, fun v => ?_⟩
  · rw [← map_add, ← Submodule.Quotient.mk_add]
    exact congrArg f (congrArg _ (Subtype.ext (Finsupp.ext fun x => map_add χ _ _)))
  · rw [← map_smul, ← Submodule.Quotient.mk_smul]
    exact congrArg f (congrArg _ (Subtype.ext (Finsupp.ext fun x => map_mul χ _ _)))
  · obtain ⟨q, rfl⟩ := f.surjective n
    obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨⟨fun x => χ.symm (w x), hinj ?_⟩, congrArg f (congrArg _ (Subtype.ext (hsurj w)))⟩
    refine (hφ _).symm.trans ?_
    rw [hsurj, h0]
    exact hw
  · refine (f.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero _)).trans ?_
    refine ⟨fun ⟨w, hw⟩ => ⟨fun x => χ.symm (w x), hinj ?_⟩, fun ⟨w, hw⟩ => ⟨φ w, ?_⟩⟩
    · rw [← hφ, hsurj]
      exact hw
    · rw [hφ, hw]
      rfl

/-- **Signed counts are graded** by a degree that every disc lowers by one; without `U` they are the
signed numbers of all discs. -/
theorem isGradedBy_tamedCount {P : PointedDiagram} {Δ : AnalyticData P}
    {J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)}
    (os : TamedOrientations P) {S : Set P.Generator} {M : S → ℤ} (i : Fin P.k) (hJ : Δ.IsPath J)
    (hM : ∀ (a b : S) (t : Disc P.lower P.upper J a.1 b.1) (n : ℤ),
      IsClassMultiplicity (range ∘ P.lower) (range ∘ P.upper) (P.w i) t.1.1 n →
        M a - M b + 2 * n = 1) :
    IsGradedBy (tamedCount os i J S) M ∧ ∀ a b : S, ∑ᶠ n, tamedCount os i J S a b n =
      ∑ᶠ t : Disc P.lower P.upper J a.1 b.1, os.diskSign (x := a.1) (y := b.1) J t.1.1 t.2.1 := by
  have hz := P.w_notMem i
  have hdeg (a b : S) (t : Disc P.lower P.upper J a.1 b.1) :
      IsClassMultiplicity (range ∘ P.lower) (range ∘ P.upper) (P.w i) t.1.1
        ((1 - M a + M b) / 2) := by
    obtain ⟨n, hn, -⟩ := existsUnique_mult t.1.1 hz
    have := hM a b t n hn
    rwa [show (1 - M a + M b) / 2 = n by omega]
  have hne (a b : S) (n : ℤ) (h : tamedCount os i J S a b n ≠ 0) :
      0 ≤ n ∧ M a - M b + 2 * n = 1 := by
    obtain ⟨t, ht⟩ : Nonempty (DiscLevels.Counted (fun _ _ t : _ => t.1.1)
        (A := Disc P.lower P.upper J) (P.w i) a.1 b.1 n) := by
      by_contra hno
      have := not_nonempty_iff.1 hno
      exact h (finsum_of_isEmpty _)
    obtain ⟨u, hu, -⟩ := t.2.2
    exact ⟨GLUA.isClassMultiplicity_nonneg Δ.toNearlySymmetricData hJ hu hz ht, hM a b t n ht⟩
  refine ⟨⟨fun a b n hn => ?_, fun a b n h => (hne a b n h).2⟩, fun a b => ?_⟩
  · by_contra h
    exact absurd (hne a b n h).1 (by omega)
  · rw [finsum_eq_single _ ((1 - M a + M b) / 2) fun n hn => ?_]
    · exact finsum_eq_of_bijective Subtype.val
        ⟨Subtype.val_injective, fun t => ⟨⟨t, hdeg a b t⟩, rfl⟩⟩ fun t => rfl
    · by_contra h
      have := (hne a b n h).2
      omega

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {d k : ℕ} (F : WindFrame X d k) (hd : 0 < d)

/-- **One line when no circle is wound.** -/
theorem hasIntegralLines_zero (e : Fin 0 ↪ Fin k) : HasIntegralLines F hd e := by
  refine ⟨0, fun N _ => ⟨1, one_pos, fun h _ hw Δ => ?_⟩⟩
  have hh := hw.isSmallTranslate
  let P := windDiagram hd (Finset.univ.map e) hw
  have hk : P.k = 1 := rfl
  have hdet : (intersectionMatrix F.lower (F.family (Finset.univ.map e) (-(N : ℤ)) h)).det ≠ 0 := by
    rw [Finset.univ_eq_empty, Finset.map_empty]
    exact hw.det_intersectionMatrix_ne_zero
  obtain ⟨Y, _, _, _, _, _, _, o, E, hE, hq⟩ := GradingAgreement.exists_realisation F.isOfType
    (F.isAttachingFamily_lower F.z_notMem_lower)
    (F.isAttachingFamily_family (Finset.univ.map e) _ hh.contDiff hh.periodic hh.abs_lt
      fun hc => hw.z_notMem _ (.inr hc))
    (isTransversePair_of_crosses (hh.crosses_lower_family (Finset.univ.map e))) (ε := 1) (.inl rfl)
  have hY := hq.2 hdet
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have hP : P.IsDiagramOf o := hh.isDiagramOf_diagram hd _ _ hE
  have : Subsingleton (Fin P.k) := by rw [hk]; infer_instance
  let i : Fin P.k := ⟨0, Nat.one_pos⟩
  obtain ⟨M, hM⟩ := P.exists_grading_of_periodic_null i fun f hf =>
    hP.eq_zero_of_forall_isNull hk (Diag.isNull_of_isRationalHomologySphere hY) hf
  have : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  obtain ⟨U, hU, hUd, hUP⟩ := holdsForGenericPath_both (holdsForGenericPath_tower hY hk hP Δ)
    (Δ.holdsForGenericPath_isMinusRegular (p := 3) (by norm_num) ENNReal.ofNat_ne_top)
  refine ⟨U, hU, hUd, fun J hJ os x hx inst => ?_⟩
  obtain ⟨htower, hpath, -⟩ := hUP J hJ
  obtain ⟨f⟩ := htower x os i
  obtain ⟨H, hc⟩ := isGradedBy_tamedCount (S := part P x) (M := fun a => M a.1) os i hpath
    fun a b t n hn => by
      have := hM a.1 b.1 t.1.1 1 n t.1.2 hn
      omega
  refine exists_hasOneLine_zero H f fun b a => ?_
  let χ : ℤ ≃+* Laurent 0 := (AddMonoidAlgebra.uniqueRingEquiv (Fin 0 → ℤ)).symm
  have hχ (n : ℤ) : (n : Laurent 0) = χ n := (map_intCast χ n).symm
  rw [hc, hχ]
  refine Eq.trans (finsum_congr fun t => ?_) (χ.toAddEquiv.map_finsum _).symm
  exact (congrArg _ (Fintype.prod_eq_one _ fun j => j.elim0)).trans ((mul_one _).trans (hχ _))

end FloerTheory.TwistedInfinity

end
