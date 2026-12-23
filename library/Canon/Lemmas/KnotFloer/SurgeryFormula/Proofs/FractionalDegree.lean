/-
The degree of the selected triangles of a triple beside the translates.
-/
import Canon.Lemmas.HeegaardFloer.GradedTower
import Canon.Lemmas.KnotFloer.SurgeryFormula.SeamMaps
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.TranslateCounts

/-!
# The degree of the selected triangles beside the translates

In a triple beside the translates a class of discs of the knot's diagram carries a selected class
of triangles at one third corner to one at any other, and rigidity gives both the same value of
the grading at the corner plus the index less twice the multiplicity at `w`.  A class of discs of
the first pair carries the selected classes from one of its ends to those from the other.  So
these values grade the first pair relatively at `w`, and every map with the counts of selected
triangles as coefficients has the degree they prescribe.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsTranslateTriple.selected_degree_eq`: one degree.
* `FloerAnalysis.Surgery.WindingFrame.IsTranslateTriple.exists_selectedDegree`: the grading.
* `FloerAnalysis.Surgery.WindingFrame.IsTranslateTriple.exists_levelDegree`: the counts of a level.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3 KnotFloer.SurgeryFormula Finsupp

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
private abbrev FU : Type := MvPolynomial (Fin 1) (ZMod 2)

variable {T : MultiDiagram 3} {F : WindingFrame T.Surface T.d} {ν : ℝ × ℝ}
  (hT : IsTranslateTriple T F ν) (hTw : ∀ m, T.w m = F.wPoint) [Nonempty T.Surface]
  (hnullY : ∀ f : T.Surface → ℤ, IsPeriodicDomain univ (circleSet F.lower)
    (circleSet (T.curve 1)) (range fun _ : Fin 1 => F.zPoint) f →
      ∀ u ∉ circleSet F.lower ∪ circleSet (T.curve 1), f u = 0)
  {Hb H : Fin T.d → ℝ → ℝ}
  (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
    (fun _ => id) F.map Hb H)
  {M : T.Generator 0 2 → ℤ}
  (hM : ∀ (v v' : T.Generator 0 2)
    (φ : WhitneyClass (torus (range ∘ T.curve 0)) (torus (range ∘ T.curve 2)) v.1 v'.1) (μ n : ℤ),
    IsMaslovIndex (range ∘ T.curve 0) (range ∘ T.curve 2) φ μ →
      IsClassMultiplicity (range ∘ T.curve 0) (range ∘ T.curve 2) F.wPoint φ n →
        μ - 2 * n = M v - M v')
  (hjoin : ∀ v v' : T.Generator 0 2,
    Nonempty (WhitneyClass (torus (range ∘ T.curve 0)) (torus (range ∘ T.curve 2)) v.1 v'.1))
  {θ : T.Generator 1 2} {t : ℤ}

include hT

omit [Nonempty T.Surface] in
/-- The points of the segment other than its middle are off the circles of the triple. -/
theorem IsTranslateTriple.band_notMem_ranges {r : ℝ} (hr : |r| ≤ 1 / 4) (hr0 : r ≠ 0) :
    (∀ k, F.band F.μ (F.s₀, r) ∉ (range ∘ T.curve 0) k) ∧
      (∀ k, F.band F.μ (F.s₀, r) ∉ (range ∘ T.curve 1) k) ∧
      ∀ k, F.band F.μ (F.s₀, r) ∉ (range ∘ T.curve 2) k := by
  rw [hT.lower, hT.core]
  exact ⟨fun k h => F.notMem_lower (hr.trans_lt (by norm_num)) (mem_iUnion.2 ⟨k, h⟩),
    fun k h => hT.segment r hr (mem_iUnion.2 ⟨k, h⟩),
    fun k h => F.notMem_core (hr.trans_lt (by norm_num)) hr0 (mem_iUnion.2 ⟨k, h⟩)⟩

include hTw hnullY hW hM hjoin

/-- **One degree.**  Two selected classes from one generator have one value of the grading at the
third corner plus the index less twice the multiplicity at `w`. -/
theorem IsTranslateTriple.selected_degree_eq {x : T.Generator 0 1} {v v' : T.Generator 0 2}
    {ψ : TriangleClass (torus (range ∘ T.curve 0)) (torus (range ∘ T.curve 1))
      (torus (range ∘ T.curve 2)) x.1 θ.1 v.1}
    {ψ' : TriangleClass (torus (range ∘ T.curve 0)) (torus (range ∘ T.curve 1))
      (torus (range ∘ T.curve 2)) x.1 θ.1 v'.1}
    (hs : LevelTriangles.selection (range ∘ T.curve 0) (range ∘ T.curve 1) (range ∘ T.curve 2)
      F.wPoint F.zPoint (F.coreGrading Hb) t x.1 θ.1 v.1 ψ)
    (hs' : LevelTriangles.selection (range ∘ T.curve 0) (range ∘ T.curve 1) (range ∘ T.curve 2)
      F.wPoint F.zPoint (F.coreGrading Hb) t x.1 θ.1 v'.1 ψ') {μ μ' : ℤ}
    (hμ : IsTriangleIndex (range ∘ T.curve 0) (range ∘ T.curve 1) (range ∘ T.curve 2) ψ μ)
    (hμ' : IsTriangleIndex (range ∘ T.curve 0) (range ∘ T.curve 1) (range ∘ T.curve 2) ψ' μ')
    {m m' : ℤ} (hm : IsTriangleMultiplicity F.wPoint ψ m)
    (hm' : IsTriangleMultiplicity F.wPoint ψ' m') :
    M v + μ - 2 * m = M v' + μ' - 2 * m' := by
  have hw := hT.band_notMem_ranges (r := -(1 / 4)) (by norm_num) (by norm_num)
  have hz := hT.band_notMem_ranges (r := 1 / 4) (by norm_num) (by norm_num)
  have hfam := T.isCurveFamily_curve
  have hc : ∀ i j : Fin 3, i ≠ j → CurveFamily.Crosses (T.curve i) (T.curve j) :=
    fun i j hij k l s u e => T.transverse i j hij k l s u e
  obtain ⟨φ⟩ := hjoin v' v
  obtain ⟨a, ha, -⟩ := TR.existsUnique_isMaslovIndex (D := T.pair 0 2 (by decide)) (x := v')
    (y := v) φ
  obtain ⟨b, hb, -⟩ := CLS.existsUnique_hasClassMultiplicity hw.1 hw.2.2 φ
  have hs'' : LevelTriangles.selection (range ∘ T.curve 0) (range ∘ T.curve 1) (range ∘ T.curve 2)
      F.wPoint F.zPoint (F.coreGrading Hb) t x.1 θ.1 v.1 (spliceThird ψ' φ) :=
    (LevelTriangles.selection_spliceThird hw hz
      (fun b c hb hc => sub_eq_of_core_class hW hT.lower hT.core v' v φ hb hc) ψ').2 hs'
  obtain ⟨n, hn, -⟩ := existsUnique_isTriangleMultiplicity hz.1 hz.2.1 hz.2.2 ψ
  obtain ⟨n', hn', -⟩ :=
    existsUnique_isTriangleMultiplicity hz.1 hz.2.1 hz.2.2 (spliceThird ψ' φ)
  have hm'' := isTriangleMultiplicity_spliceThird hw.1 hw.2.1 hw.2.2 hm' hb
  have h₁ := (LevelTriangles.selection_iff hw hz hm hn).1 hs
  have h₂ := (LevelTriangles.selection_iff hw hz hm'' hn').1 hs''
  have key := hT.degree_eq_of_sub_eq hnullY hTw
    (fun ψ μ n h₁ h₂ => (hM v v ψ μ n h₁ h₂).trans (sub_self _))
    hμ (Polygon.isTriangleIndex_spliceThird (hfam 0) (hfam 1) (hfam 2) (hc 0 1 (by decide))
      (hc 1 2 (by decide)) (hc 0 2 (by decide)) hμ' ha) hm hm'' hn hn' (h₁.trans h₂.symm)
  have := hM v' v φ a b ha hb
  omega

variable [Subsingleton (Fin T.k)] (i₀ : Fin T.k) (t)

include i₀

/-- **The grading of a level.**  Some relative grading of the first pair at `w` is, from every
generator with a selected class, the value of these classes. -/
theorem IsTranslateTriple.exists_selectedDegree :
    ∃ Mx : T.Generator 0 1 → ℤ,
      (∀ x (v : T.Generator 0 2) ψ μ m,
        LevelTriangles.selection (range ∘ T.curve 0) (range ∘ T.curve 1) (range ∘ T.curve 2)
          F.wPoint F.zPoint (F.coreGrading Hb) t x.1 θ.1 v.1 ψ →
        IsTriangleIndex (range ∘ T.curve 0) (range ∘ T.curve 1) (range ∘ T.curve 2) ψ μ →
        IsTriangleMultiplicity F.wPoint ψ m → M v + μ - 2 * m = Mx x) ∧
      ∀ (x y : T.Generator 0 1)
        (φ : WhitneyClass (torus (range ∘ T.curve 0)) (torus (range ∘ T.curve 1)) x.1 y.1)
        (μ n : ℤ), IsMaslovIndex (range ∘ T.curve 0) (range ∘ T.curve 1) φ μ →
          IsClassMultiplicity (range ∘ T.curve 0) (range ∘ T.curve 1) F.wPoint φ n →
            μ - 2 * n = Mx x - Mx y := by
  classical
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have : Subsingleton (Fin (T.pair 0 1 h01).k) := ‹Subsingleton (Fin T.k)›
  obtain ⟨M₁, hM₁⟩ := (T.pair 0 1 h01).exists_grading_of_periodic_null i₀
    (hT.periodic_null_first hTw i₀ hnullY)
  have hfam := T.isCurveFamily_curve
  have hc : ∀ i j : Fin 3, i ≠ j → CurveFamily.Crosses (T.curve i) (T.curve j) :=
    fun i j hij k l s u e => T.transverse i j hij k l s u e
  have hw := hT.band_notMem_ranges (r := -(1 / 4)) (by norm_num) (by norm_num)
  have hz := hT.band_notMem_ranges (r := 1 / 4) (by norm_num) (by norm_num)
  let Sel : T.Generator 0 1 → Prop := fun x => ∃ (v : T.Generator 0 2) (ψ : _),
    LevelTriangles.selection (range ∘ T.curve 0) (range ∘ T.curve 1) (range ∘ T.curve 2)
      F.wPoint F.zPoint (F.coreGrading Hb) t x.1 θ.1 v.1 ψ
  choose v₀ ψ₀ hs₀ using fun x (h : Sel x) => h
  choose μ₀ hμ₀ _ using fun x (h : Sel x) => Polygon.existsUnique_isTriangleIndex (hfam 0)
    (hfam 1) (hfam 2) (hc 0 1 h01) (hc 1 2 (by decide)) (hc 0 2 (by decide)) (ψ₀ x h)
  choose m₀ hm₀ _ using fun x (h : Sel x) =>
    existsUnique_isTriangleMultiplicity hw.1 hw.2.1 hw.2.2 (ψ₀ x h)
  have hdeg : ∀ x (h : Sel x) v ψ μ m,
      LevelTriangles.selection (range ∘ T.curve 0) (range ∘ T.curve 1) (range ∘ T.curve 2)
        F.wPoint F.zPoint (F.coreGrading Hb) t x.1 θ.1 v ψ →
      IsTriangleIndex (range ∘ T.curve 0) (range ∘ T.curve 1) (range ∘ T.curve 2) ψ μ →
      IsTriangleMultiplicity F.wPoint ψ m → ∀ hv, M ⟨v, hv⟩ + μ - 2 * m =
        M (v₀ x h) + μ₀ x h - 2 * m₀ x h := fun x h v ψ μ m hs hμ hm hv =>
    hT.selected_degree_eq hTw hnullY hW hM hjoin (v := ⟨v, hv⟩) hs (hs₀ x h) hμ (hμ₀ x h) hm
      (hm₀ x h)
  refine ⟨fun x => if h : Sel x then M (v₀ x h) + μ₀ x h - 2 * m₀ x h else M₁ x,
    fun x v ψ μ m hs hμ hm => ?_, fun x y φ μ n hμ hn => ?_⟩
  · simp only [dif_pos (show Sel x from ⟨v, ψ, hs⟩)]
    exact hdeg x ⟨v, ψ, hs⟩ v.1 ψ μ m hs hμ hm v.2
  -- the discs carry the selected classes from one end to the other
  have hspl : ∀ {x y : T.Generator 0 1}
      (φ : WhitneyClass (torus (range ∘ T.curve 0)) (torus (range ∘ T.curve 1)) x.1 y.1)
      (v : T.Generator 0 2) ψ,
      LevelTriangles.selection (range ∘ T.curve 0) (range ∘ T.curve 1) (range ∘ T.curve 2)
        F.wPoint F.zPoint (F.coreGrading Hb) t y.1 θ.1 v.1 ψ →
      LevelTriangles.selection (range ∘ T.curve 0) (range ∘ T.curve 1) (range ∘ T.curve 2)
        F.wPoint F.zPoint (F.coreGrading Hb) t x.1 θ.1 v.1 (spliceFirst φ ψ) :=
    fun φ v ψ h => (LevelTriangles.selection_spliceFirst hw hz
      (fun _ _ hm hk => hT.eq_of_hasClassMultiplicity φ hm hk) ψ).2 h
  have hxy : Sel x ↔ Sel y := by
    obtain ⟨φ', -⟩ := exists_inverse_class (hfam 0) (hfam 1) (hc 0 1 h01) x.2 y.2 φ
    exact ⟨fun ⟨v, ψ, h⟩ => ⟨v, _, hspl φ' v ψ h⟩, fun ⟨v, ψ, h⟩ => ⟨v, _, hspl φ v ψ h⟩⟩
  by_cases hy : Sel y
  · have := hdeg x (hxy.2 hy) _ _ _ _ (hspl φ _ _ (hs₀ y hy))
      (Polygon.isTriangleIndex_spliceFirst (hfam 0) (hfam 1) (hfam 2) (hc 0 1 h01)
        (hc 1 2 (by decide)) (hc 0 2 (by decide)) hμ (hμ₀ y hy))
      (isTriangleMultiplicity_spliceFirst hw.1 hw.2.1 hw.2.2 hn (hm₀ y hy)) (v₀ y hy).2
    simp only [Subtype.coe_eta] at this
    simp only [dif_pos hy, dif_pos (hxy.2 hy)]
    omega
  · simp only [dif_neg hy, dif_neg (mt hxy.1 hy)]
    exact hM₁ x y φ μ n hμ (show IsClassMultiplicity (range ∘ T.curve 0) (range ∘ T.curve 1)
      (T.w i₀) φ n by rwa [hTw i₀])

/-- **The degree of the maps of a level.**  One grading of the first pair grades the counts of
its discs at `w` and gives the degree of every map whose coefficients count the selected
triangles. -/
theorem IsTranslateTriple.exists_levelDegree :
    ∃ Mx : T.Generator 0 1 → ℤ,
      (∀ J, GradedTower.IsGradedBy
        (fun x y => DiscLevels.count (T.curve 0) (T.curve 1) F.wPoint J x y) Mx) ∧
      ∀ K {X : Type} (ι : X → T.Generator 0 1)
        (f : (X →₀ FU) →ₗ[FU] (T.Generator 0 2 →₀ FU)),
        (∀ x v (j : ℕ), (f (single x 1) v).coeff (single 0 j) =
          (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ T.curve 0) (range ∘ T.curve 1)
              (range ∘ T.curve 2) K (LevelTriangles.selection (range ∘ T.curve 0)
                (range ∘ T.curve 1) (range ∘ T.curve 2) F.wPoint F.zPoint (F.coreGrading Hb) t)
              (ι x).1 θ.1 v.1 //
            IsTriangleMultiplicity F.wPoint u.1.1.1 (j : ℤ)} : ZMod 2)) →
        ∀ x v, ∀ μ ∈ (f (single x 1) v).support, M v - 2 * (μ 0 : ℤ) = Mx (ι x) := by
  obtain ⟨Mx, hdeg, hrel⟩ := hT.exists_selectedDegree hTw hnullY hW hM hjoin (θ := θ) t i₀
  refine ⟨Mx, fun J => ⟨fun x y n hn => DiscLevels.count_of_neg x y hn, fun x y n hne => ?_⟩,
    fun K X ι f hf x v μ hμ => ?_⟩
  · simp only [DiscLevels.count, levelCount] at hne
    split_ifs at hne with hn
    · exact absurd rfl hne
    obtain ⟨φ, hμ, ⟨-, hk⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hne
    have := hrel x y φ 1 n hμ ((hk n).2 rfl)
    omega
  · have hμ0 : μ = single 0 (μ 0) := Finsupp.ext fun i => by
      obtain rfl := Fin.fin_one_eq_zero i
      simp
    rw [MvPolynomial.mem_support_iff, hμ0, hf] at hμ
    obtain ⟨u⟩ : Nonempty {u : MinusTriangle.SelectedTriangles (range ∘ T.curve 0)
        (range ∘ T.curve 1) (range ∘ T.curve 2) K (LevelTriangles.selection (range ∘ T.curve 0)
          (range ∘ T.curve 1) (range ∘ T.curve 2) F.wPoint F.zPoint (F.coreGrading Hb) t)
        (ι x).1 θ.1 v.1 // IsTriangleMultiplicity F.wPoint u.1.1.1 ((μ 0 : ℕ) : ℤ)} := by
      by_contra he
      rw [not_nonempty_iff] at he
      exact hμ (by rw [Nat.card_of_isEmpty, Nat.cast_zero])
    have := hdeg (ι x) v u.1.1.1.1 0 _ u.1.2 u.1.1.1.2 u.2
    omega

end FloerAnalysis.Surgery.WindingFrame
