/-
Complete families over orbifolds with given data far out.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.GluedFaces
import Canon.Lemmas.FurtherProofs.Orbifold.Faces.Complete

/-!
# Complete families with given ends

The parameters of a family tend to infinity along finitely many functions.  For each function a
family is given which looks complete there.  If these families have the same data where two of the
functions are large, they are the ends of one complete family.

## Main result

* `FurtherProofs.Orbifold.Family.exists_isComplete_of_coincidesAt`: the complete family.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

namespace Family

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

section Comparison

variable {P P' : Family F Λ} {ℱ : Filter Λ}

/-- Regular solutions for one parameter only depend on the data near it, at connections. -/
theorem isRegularTo_of_eventually_coincidesAt {l : Λ} (h : ∀ᶠ m in 𝓝 l, P'.CoincidesAt m P m)
    {S : Set (M → FormSpace)} {k : ℤ}
    (hP : (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ S ∧ z.1 = l} k) :
    (P'.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ S ∧ z.1 = l} k := by
  classical
  let R : Problem F.theory Λ Unit :=
    { P'.problem fun _ _ => () with
      term := fun m A => if F.IsConnection A then P'.term m A else P.term m A }
  have h1 : R.Coincides (P'.problem fun _ _ => ()) := ⟨rfl, rfl, fun m hA hw =>
    (if_pos (hA.1.add (QuaternionBundle.isConnection_toForm hw))).symm⟩
  have h2 : R.AgreesNear (P.problem fun _ _ => ()) l := h.mono fun m hm =>
    ⟨hm.1, funext fun A => ite_eq_right_iff.2 (hm.2 A), rfl⟩
  refine h1.isRegularTo_iff.2 ?_
  rintro ⟨m, A⟩ ⟨hz, hA, rfl⟩ L hL
  exact hP (m, A) ⟨h2.isSolution hz, hA, rfl⟩ L (h2.isLinearization hL)

/-- **Dimensions** only depend on the data at connections. -/
theorem HasDimensionsAlong.congr_of_coincidesAt {n : ℤ} (h : P.HasDimensionsAlong W ℱ n)
    (hP : P'.fixedTerm = P.fixedTerm) (hPP : ∀ᶠ l in ℱ, P'.CoincidesAt l P l) :
    P'.HasDimensionsAlong W ℱ n := by
  intro ι l z hz
  have h1 := h l hz
  have h2 : ∀ᶠ i in (l : Filter ι), ∀ A, F.IsConnection A →
      ((P'.single (z i)).problem fun _ _ => ()).equation ((), A) =
        ((P.single (z i)).problem fun _ _ => ()).equation ((), A) :=
    (hz.eventually hPP).mono fun i hi A hA => funext fun x =>
      congrArg₂ (fun G τ => F.theory.equation G A x + τ x) hi.1 (hi.2 A hA)
  obtain ⟨C, hC, h3⟩ := h1.exists_energy_le
  refine ⟨⟨C, hC, ?_⟩, h1.eventually_innerPart_le, fun hA hq c hc δ hδ => h1.le
    ⟨hA.tendsto, hA.isConnection, fun r => ?_, hA.isCalmAt⟩ hq (fun i => hP ▸ hc i) δ hδ⟩
  · filter_upwards [h2, h3] with i h2 h3 A hA t ht h0 using h3 A hA t ht fun x hx =>
      (congrFun (h2 A hA) x).symm.trans (h0 x hx)
  · filter_upwards [h2, hA.equation_eq_zero r] with i h2 h3 x hx using
      (congrFun (h2 _ (hA.isConnection i)) x).symm.trans (h3 x hx)

/-- Whether a family looks complete only depends on the data at connections. -/
theorem IsCompleteAlong.congr (h : P.IsCompleteAlong W ℱ) (hP : P'.fixedTerm = P.fixedTerm)
    (hPP : ∀ᶠ l in ℱ, ∀ᶠ m in 𝓝 l, P'.CoincidesAt m P m) : P'.IsCompleteAlong W ℱ where
  eventually_isRegularTo := by
    filter_upwards [hPP, h.eventually_isRegularTo] with l h1 h2 x using
      isRegularTo_of_eventually_coincidesAt h1 (h2 x)
  hasDimensionsAlong :=
    h.hasDimensionsAlong.congr_of_coincidesAt hP (hPP.mono fun _ h => h.self_of_nhds)

end Comparison

variable [SigmaCompactSpace M] [T2Space M] {Q : Perturbation F} {c R : ℝ} [FiniteDimensional ℝ Λ]
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}
  {β : Type} [Finite β] {P₀ : Family F Λ} {P : β → Family F Λ} {f : β → Λ → ℝ}

/-- **Complete families with given ends.**  The parameters tend to infinity only along finitely many
functions.  For each of them a family is given which looks complete there, and any two of them have
the same data where both functions are large.  Then one complete family has the data of each of them
where its function is large. -/
theorem exists_isComplete_of_coincidesAt (h₀ : P₀.IsIn W Q 𝒟)
    (hc₀ : P₀.IsCylindricalAfter W c) (h𝒟 : Q.IsPathClosed 𝒟)
    (h𝒟' : ∀ {G τ τ'}, (G, τ) ∈ 𝒟 → (∀ A, F.IsConnection A → τ' A = τ A) → (G, τ') ∈ 𝒟)
    (hW𝒟 : W.IsContinuationClass 𝒟 R) (h0 : 0 ≤ c) (hRc : R ≤ c)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass]
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (hP : ∀ b, (P b).IsIn W Q 𝒟) (hPc : ∀ b, (P b).IsCylindricalAfter W c)
    (hf : ∀ b, Continuous (f b)) (hΛ : cocompact Λ ≤ ⨆ b, comap (f b) atTop)
    (hP₁ : ∀ b, (P b).IsCompleteAlong W (comap (f b) atTop)) {a : ℝ}
    (h : ∀ b b' l, a ≤ f b l → a ≤ f b' l → (P b).CoincidesAt l (P b') l) :
    ∃ P' : Family F Λ, P'.IsIn W Q 𝒟 ∧ P'.IsCylindricalAfter W (c + 2) ∧ P'.IsComplete W ∧
      ∃ a, ∀ b l, a ≤ f b l → P'.CoincidesAt l (P b) l := by
  obtain ⟨P₁, h₁, hc₁, hj₁⟩ := exists_isIn_of_coincidesAt h₀ h𝒟 h𝒟' hP
    (U := fun b => {l | a < f b l}) (C := fun b => {l | a + 1 ≤ f b l})
    (fun b => isOpen_lt continuous_const (hf b)) (fun b => isClosed_le continuous_const (hf b))
    (fun b l hl => (lt_add_one a).trans_le hl) fun b b' l hl hl' => h b b' l hl.le hl'.le
  have hA (b) : P₁.IsCompleteAlong W (comap (f b) atTop) := by
    refine (hP₁ b).congr (h₁.fixedTerm_eq.trans (hP b).fixedTerm_eq.symm) ?_
    filter_upwards [tendsto_comap.eventually_gt_atTop (a + 1)] with l hl
    filter_upwards [(hf b).continuousAt.eventually_const_lt hl] with m hm using hj₁ b m hm.le
  obtain ⟨P₂, h1, h2, h3, h4⟩ := h₁.exists_isComplete (hc₁ _ hc₀ hPc) h0 hRc hW𝒟 hM hN h𝓣
    ⟨(eventually_iSup.2 fun b => (hA b).eventually_isRegularTo).filter_mono hΛ,
      (HasDimensionsAlong.iSup fun b => (hA b).hasDimensionsAlong).mono hΛ le_rfl⟩
  obtain ⟨a', ha'⟩ := (eventually_all.2 fun b => eventually_comap.1 (h4.filter_mono
    ((comap_mono atTop_le_cocompact).trans (comap_cocompact_le (hf b))))).exists_forall_of_atTop
  exact ⟨P₂, h1, h2, h3, max a' (a + 1), fun b l hl => (ha' _ (le_of_max_le_left hl) b l
    rfl).coincidesAt.trans (hj₁ b l (le_of_max_le_right hl))⟩

end Family

end FurtherProofs.Orbifold
