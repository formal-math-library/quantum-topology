/-
The top of a small translate represents the top generator.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.Proofs.TopExists
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.TranslateTop

/-!
# The top generator of a small translate

For a family of circles and a small translate of it all generators are torsion generators, and the
relative degree is highest at the top of the translate alone.  As the hat differential vanishes, the
top represents the top generator at every regular path.

## Main results

* `FurtherProofs.FloerNaturality.isTopGenerator_single_of_isWaveTranslate`.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerTheory.AbsoluteGrading FloerAnalysis.FlavourLevels
open FloerAnalysis.Isotopy (IsBandFamily bandCurve topPoint)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open scoped Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply {G : Type*} {L L' : Set ℤ} (e : ℤ) (v : G × L →₀ ZMod 2) (x : G)
    (k : L') :
    FurtherTheory.FloerNaturality.levelShift (ZMod 2) G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [FurtherTheory.FloerNaturality.levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := by rw [he]; exact k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      by_cases hx : u = x <;> simp [Finsupp.single_apply, hx]
    · have h₁ : ∀ (h : (i : ℤ) + e ∈ L') (c : ZMod 2),
          Finsupp.single (u, (⟨(i : ℤ) + e, h⟩ : L')) c (x, k) = 0 := fun h c =>
        Finsupp.single_eq_of_ne (by rintro ⟨⟩; exact he rfl)
      have h₂ : ∀ (h : (k : ℤ) - e ∈ L) (c : ZMod 2),
          Finsupp.single (u, i) c (x, (⟨(k : ℤ) - e, h⟩ : L)) = 0 := fun h c =>
        Finsupp.single_eq_of_ne (by rintro ⟨⟩; exact he (sub_add_cancel _ _))
      split_ifs <;> simp [h₁, h₂]

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {i j l : Fin N} (hjl : j ≠ l) {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ}

/-- **The top of a small translate represents the top generator** at every regular path. -/
theorem isTopGenerator_single_of_isWaveTranslate (H : IsWaveTranslate D G v v' i j l)
    (hk : D.k = 1) {Q : D.PathOn} (hQ : Δ.IsRegularPath 3 j l hjl Q) {θ : D.Generator j l}
    (hθ : θ.1 = SymmetricProductSpace.mk (topPoint G v v')) (m : Fin D.k) :
    IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) Q
      (Finsupp.single (θ, ⟨0, mem_Iic.2 le_rfl⟩) 1) := by
  obtain ⟨B, -, hwB, hG, -⟩ := H.marks
  obtain ⟨gr, θ', hθ', hgr, hmax⟩ := exists_top_of_lower_upper (E := D.pair j l hjl) hk
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp hp' => hG.notMem i p hp (hwB hp')⟩
    H.lt_one H.lt_one' H.ne H.curve_eq H.curve_eq'
  obtain rfl : θ' = θ := Subtype.ext (hθ'.trans hθ.symm)
  have htor : ∀ y, IsTorsionGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) y :=
    fun y => (isTorsionAt_iff_isTorsionGenerator (E := D.pair j l hjl) hk m y).1 fun k hk => by
      have := (hgr y y k).1 hk
      omega
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have := (D.pair j l hjl).finite_generator
  set S : Set (D.Generator j l) :=
    {y | IsTorsionGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) y} with hS
  have hdeg : ∀ (x y : S) d, (D.pair j l hjl).HasDegreeDifference x.1 y.1 d →
      gr x.1 - gr y.1 = d := fun x y d hd => ((hgr _ _ _).1 hd).symm
  have hclosed := FurtherTheory.TriangleEdges.isClassClosed_torsion (D.pair j l hjl) m
  have hgraded := isGradedBy_setCount (D := D.pair j l hjl) hk m (J := Q) hdeg
  have hhat : levelDifferential (setCount (D.pair j l hjl) m Q S) Flavour.hat.levels = 0 := by
    rw [levelDifferential_hat_eq_zero_iff]
    refine fun x y => (MinusTriangle.levelCount_zero D.w m Q x.1 y.1).symm.trans ?_
    exact DFunLike.congr_fun (LinearMap.congr_fun
      (hatDifferential_eq_zero_of_isWaveTranslate Δ hjl H hk hQ) (Finsupp.single x.1 1)) y.1
  obtain ⟨u, hu, htop⟩ := exists_isTopCycle_nonPositive hgraded
    (levelDifferential_setCount_sq (D := D.pair j l hjl) hk (isAdmissible_of_isWaveTranslate hjl H)
      hclosed
      (A := Δ.pairData j l hjl) ⟨hQ.path, hQ.isMinusRegular⟩ m hgraded)
    (isTopCycle_single (M := fun x : S => gr x.1) hhat (x := ⟨θ', htor θ'⟩)
      fun y hy => hmax y.1 fun h => hy (Subtype.ext h))
  refine (isTopGenerator_iff fun x y _ hne => hclosed x y (nonempty_cls_of_count_ne_zero hne)).2
    ⟨fun y y' _ _ => ?_, gr, gr θ', u, fun y y' _ _ φ μ n hμ hn => ?_, htop, ?_⟩
  · obtain ⟨φ, μ, n, hμ, hn, -⟩ := (hgr y y' _).2 rfl
    exact ⟨φ, μ, n m, hμ, hn m⟩
  · exact ((hgr _ _ _).1 (hasDegreeDifference_of_class (D := D.pair j l hjl) hk m φ hμ hn)).symm
  · have hu' : u = Finsupp.single (⟨θ', htor θ'⟩, ⟨0, mem_Iic.2 le_rfl⟩) 1 := by
      refine Finsupp.ext fun ⟨y, i, hi⟩ => ?_
      by_cases hy : levelDegree (fun x : S => gr x.1) (y, (⟨i, hi⟩ : Iic (0 : ℤ))) = gr θ'
      · have h0 : y.1 = θ' := by
          by_contra hne
          have := hmax y.1 hne
          simp only [levelDegree, mem_Iic] at hy hi
          omega
        obtain rfl : y = ⟨θ', htor θ'⟩ := Subtype.ext h0
        obtain rfl : i = 0 := by
          simp only [levelDegree] at hy
          omega
        have := DFunLike.congr_fun hu (⟨θ', htor θ'⟩, ⟨0, rfl⟩)
        simpa [levelShift_apply] using this
      · rw [(Finsupp.mem_supported' _ _).1 htop.mem_degreeChains _ hy, Finsupp.single_eq_of_ne]
        rintro ⟨⟩
        exact hy (by simp [levelDegree])
    rw [hu']
    exact Finsupp.mapDomain_single

end FurtherProofs.FloerNaturality
