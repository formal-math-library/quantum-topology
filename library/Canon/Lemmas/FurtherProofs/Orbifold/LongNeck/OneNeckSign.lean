/-
The signs of long necks are the same for all metrics and perturbations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Paths
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.UniversalSign

/-!
# One sign for all families

On longer and longer necks the signs of the linearised equations are the products of the signs on
the halves, up to one more sign for each length.  Two data on a half are joined by a path, so this
sign is the same for all metrics and perturbations.

## Main results

* `FurtherProofs.Orbifold.LongNeck.IsNeckSignFor.of_coincidesAt`: the signs of long necks for
  families which agree with others.
* `FurtherProofs.Orbifold.LongNeck.IsNeckSignFor.isNeckSign`: **one sign for all families**.
-/

open scoped ContDiff
open Set Filter
open FurtherProofs.InstantonKnot (Slab)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {X : LongNeck T' s T'' s' T r} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {Q : Perturbation F} {Q' : Perturbation F'}
  {Q'' : Perturbation F''} {q : κ ⊕ κ' → ℕ} {q' : η ⊕ κ → ℕ} {q'' : η ⊕ κ' → ℕ}
  {d : ∀ k, (Sum.elim N N' k).CriticalClass → ZMod 2}
  {d' : ∀ k, (Sum.elim K N k).CriticalClass → ZMod 2}
  {d'' : ∀ k, (Sum.elim K N' k).CriticalClass → ZMod 2} {o : ∀ k, (Sum.elim N N' k).Signs}
  {o' : ∀ k, (Sum.elim K N k).Signs} {o'' : ∀ k, (Sum.elim K N' k).Signs}
  {hX : X.JoinsEnds F W' W''} {hW : X.HasOuterEnds W' W'' W} {S : Slab r} {ι : Type*} {l : Filter ι}
  {a : ι → ℝ} {ha : ∀ i, 0 ≤ a i} {σ : W.SignSystem Q q d o} {σ' : W'.SignSystem Q' q' d' o'}
  {σ'' : W''.SignSystem Q'' q'' d'' o''} {χ : ι → ℤ} {Λ' Λ'' Λ₁ Λ₂ : Type} [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']
  [FiniteDimensional ℝ Λ''] [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁] [FiniteDimensional ℝ Λ₁]
  [NormedAddCommGroup Λ₂] [NormedSpace ℝ Λ₂] [FiniteDimensional ℝ Λ₂]

/-- Families which agree at connections have the same signs. -/
private theorem exists_sameAt {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
    {W : F.Ends N ε} {Q : Perturbation F} {q : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2}
    {o : ∀ k, (N k).Signs} (σ : W.SignSystem Q q d o) {P : Family F Λ'} {P₁ : Family F Λ₁}
    (hP : P.IsOver W Q) (hP₁ : P₁.IsOver W Q) {f : Λ' → Λ₁} (h : ∀ m, P.CoincidesAt m P₁ (f m))
    {U : Set Λ₁} {B : ∀ k, {B // (N k).term.IsCritical B}}
    (z' : T.FieldSpace {z : Λ' × (M → FormSpace) | z.1 ∈ f ⁻¹' U ∧ z.2 ∈ W.near B}) :
    ∃ z, (W.nearSigns (σ.signs hP) (f ⁻¹' U) B).SameAt z' (W.nearSigns (σ.signs hP₁) U B) z := by
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  exact ⟨⟨(f z'.1.1, z'.1.2), z'.2⟩, (h _).operator_eq (F.imaginaryForms.isEmbedded hC) _,
    fun _ _ _ hS hi => σ.sign_eq_of_coincidesAt hP hP₁ (h _) (W.near_subset B z'.2.2) hS hi⟩

/-- **The signs of long necks for families which agree with others** at connections. -/
theorem IsNeckSignFor.of_coincidesAt [Finite η] [Finite κ] [Finite κ']
    [∀ k, ConnectedSpace (K k).Slice] (hl : Tendsto a l atTop) {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀)
    (hQ : ∀ x ∈ Q.support, ρ₀ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun ρ₁) {P₁ : Family F' Λ₁} {P₂ : Family F'' Λ₂}
    {hP₁ : P₁.IsOver W' Q'} {hP₂ : P₂.IsOver W'' Q''}
    (h : IsNeckSignFor hX hW S l ha σ σ' σ'' hP₁ hP₂ χ)
    (h1' : ∀ m x, 0 < W'.time x → (P₁.metric m).toFun x = 1)
    (h1'' : ∀ m x, 0 < W''.time x → (P₂.metric m).toFun x = 1) {P' : Family F' Λ'}
    {P'' : Family F'' Λ''} (hP' : P'.IsOver W' Q') (hP'' : P''.IsOver W'' Q'') {f : Λ' → Λ₁}
    (hf : Continuous f) (h' : ∀ m, P'.CoincidesAt m P₁ (f m)) {g : Λ'' → Λ₂} (hg : Continuous g)
    (h'' : ∀ m, P''.CoincidesAt m P₂ (g m)) :
    IsNeckSignFor hX hW S l ha σ σ' σ'' hP' hP'' χ := by
  classical
  intro P hP hj l' l'' B B' hB
  rcases l.eq_or_neBot with rfl | hl0
  · exact ⟨univ, univ_mem, univ, univ_mem, fun _ _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨1, one_pos, eventually_bot⟩⟩
  obtain ⟨b, -, -, -, -, R, -, -, -, hR, hj', -⟩ := hX.exists_isStretching hW S ha hl hρ₀ hQ hQl hQ₁
    hP₁.toIsCylindrical hP₂.toIsCylindrical h1' h1''
  obtain ⟨i₀, hi₀⟩ := (hl.eventually_ge_atTop b).exists
  let e (i : ι) : {i // b ≤ a i} := if hi : b ≤ a i then ⟨i, hi⟩ else ⟨i₀, hi₀⟩
  have he (i : {i // b ≤ a i}) : e i = i := dif_pos i.2
  have hj₁ : ∀ᶠ i in l, ∀ m₁ m₂, (hX.lengthened S (ha i)).IsJoinedAt
      (hX.longerFrames hW S (ha i) (R (e i))) (m₁, m₂) P₁ m₁ P₂ m₂ :=
    (hl.eventually_ge_atTop b).mono fun i hi m₁ m₂ => by
      rw [congrArg R (he ⟨i, hi⟩)]
      exact hj' ⟨i, hi⟩ m₁ m₂
  obtain ⟨U', hU', U'', hU'', h1⟩ := h (fun i => hR (e i)) hj₁ (f l') (g l'') B B' hB
  refine ⟨f ⁻¹' U', hf.continuousAt.preimage_mem_nhds hU', g ⁻¹' U'',
    hg.continuousAt.preimage_mem_nhds hU'', h1.of_sameAt (hX.isExhausting_longerPieces S ha hl).swap
      (exists_sameAt σ'' hP'' hP₂ h'') (exists_sameAt σ' hP' hP₁ h') ?_⟩
  filter_upwards [hj, hj₁] with i h2 h3 z'
  obtain ⟨C, hC⟩ := (hX.longerEnds hW S (ha i)).isEndSystem.exists_isSobolevPiece_univ
  have h4 := ((h2 z'.1.1.1 z'.1.1.2).congr_left (h' _)).swap.congr_left (h'' _) |>.swap
  rw [swap_swap] at h4
  have h5 := h4.coincidesAt (hX.joinsEnds_lengthened S (ha i)).isIdentification_left
    (hX.joinsEnds_lengthened S (ha i)).isIdentification_right (h3 _ _)
  exact ⟨⟨((f z'.1.1.1, g z'.1.1.2), z'.1.2), z'.2⟩, h5.operator_eq
    ((F.stretch _).imaginaryForms.isEmbedded hC) _, fun _ _ _ hS hi =>
      σ.sign_stretch_eq (hP i) _ _ _ (hR (e i)) h5.of_stretch
        ((hX.longerEnds hW S (ha i)).near_subset _ z'.2.2) hS hi⟩

/-- Only the signs of late necks matter. -/
theorem IsNeckSignFor.congr {P' : Family F' Λ'} {P'' : Family F'' Λ''}
    {hP' : P'.IsOver W' Q'} {hP'' : P''.IsOver W'' Q''} {χ₁ : ι → ℤ}
    (h : IsNeckSignFor hX hW S l ha σ σ' σ'' hP' hP'' χ) (hχ : χ =ᶠ[l] χ₁) :
    IsNeckSignFor hX hW S l ha σ σ' σ'' hP' hP'' χ₁ := fun hP hj l' l'' B B' hB => by
  obtain ⟨U', hU', U'', hU'', h1⟩ := h hP hj l' l'' B B' hB
  refine ⟨U', hU', U'', hU'', fun z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂ =>
    (h1 z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂).imp fun _ h2 => ⟨h2.1, ?_⟩⟩
  filter_upwards [h2.2, hχ] with i h3 h4
  exact h4 ▸ h3

omit [T2Space M] [I.Boundaryless] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ₁] in
/-- Metrics which do not change on the ends are joined by paths. -/
private theorem exists_path {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
    {Q : Perturbation F} {P : Family F Λ'} {P₁ : Family F Λ₁} (hP : P.IsOver W Q)
    (h1 : ∀ m x, 0 < W.time x → (P.metric m).toFun x = 1) (hP₁ : P₁.IsOver W Q)
    (h1' : ∀ m x, 0 < W.time x → (P₁.metric m).toFun x = 1) (m : Λ') (m₁ : Λ₁) :
    ∃ R : Family F ℝ, R.IsOver W Q ∧ (∀ t x, 0 < W.time x → (R.metric t).toFun x = 1) ∧
      R.CoincidesAt 0 P m ∧ R.CoincidesAt 1 P₁ m₁ := by
  let 𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace)) :=
    {z | ∀ x, 0 < W.time x → z.1.toFun x = 1}
  have h𝒟 : Q.IsPathClosed 𝒟 := ⟨fun h _ _ => h, fun h _ hG x hx => by
    rw [hG, h x hx, ← add_smul, sub_add_cancel, one_smul]⟩
  have h2 : P.IsIn W Q 𝒟 := ⟨hP, h1⟩
  have h3 : P₁.IsIn W Q 𝒟 := ⟨hP₁, h1'⟩
  obtain ⟨R, hR, -, hR'⟩ := Family.exists_homotopy h𝒟
    (h2.comp (f := fun _ : Unit => m) contDiff_const)
    (h3.comp (f := fun _ => m₁) contDiff_const) le_rfl fun u hu => by simp at hu
  have hf : ContDiff ℝ ∞ fun s : ℝ => ((), s - 1 / 2) := by fun_prop
  exact ⟨R.comp hf, (hR.comp hf).toIsOver, (hR.comp hf).mem,
    ((R.agreesAt_comp hf 0).trans (((hR' () (0 - 1 / 2)).1 (.inl (by norm_num))).trans
      ⟨rfl, rfl⟩)).coincidesAt,
    ((R.agreesAt_comp hf 1).trans (((hR' () (1 - 1 / 2)).2 (.inl (by norm_num))).trans
      ⟨rfl, rfl⟩)).coincidesAt⟩

/-- **The signs of long necks are the same for all families**, if each pair of families has signs
and those of single data are unique. -/
theorem IsNeckSignFor.isNeckSign [Finite η] [Finite κ] [Finite κ']
    [∀ k, ConnectedSpace (K k).Slice] (hl : Tendsto a l atTop) {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀)
    (hQ : ∀ x ∈ Q.support, ρ₀ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun ρ₁) {P₁ : Family F' Λ₁} {P₂ : Family F'' Λ₂}
    {hP₁ : P₁.IsOver W' Q'} {hP₂ : P₂.IsOver W'' Q''}
    (h : IsNeckSignFor hX hW S l ha σ σ' σ'' hP₁ hP₂ χ)
    (h1' : ∀ m x, 0 < W'.time x → (P₁.metric m).toFun x = 1)
    (h1'' : ∀ m x, 0 < W''.time x → (P₂.metric m).toFun x = 1)
    (exist : ∀ {Λ' Λ'' : Type} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
      [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ''] {P' : Family F' Λ'}
      {P'' : Family F'' Λ''} (hP' : P'.IsOver W' Q') (hP'' : P''.IsOver W'' Q''),
      (∀ l x, 0 < W'.time x → (P'.metric l).toFun x = 1) →
      (∀ l x, 0 < W''.time x → (P''.metric l).toFun x = 1) →
        ∃ χ, IsNeckSignFor hX hW S l ha σ σ' σ'' hP' hP'' χ)
    (unique : ∀ {p' : Family F' Unit} {p'' : Family F'' Unit} (hp' : p'.IsOver W' Q')
      (hp'' : p''.IsOver W'' Q''), (∀ l x, 0 < W'.time x → (p'.metric l).toFun x = 1) →
      (∀ l x, 0 < W''.time x → (p''.metric l).toFun x = 1) → ∀ {χ₁ χ₂},
        IsNeckSignFor hX hW S l ha σ σ' σ'' hp' hp'' χ₁ →
        IsNeckSignFor hX hW S l ha σ σ' σ'' hp' hp'' χ₂ → χ₁ =ᶠ[l] χ₂) :
    IsNeckSign hX hW S l ha σ σ' σ'' χ := by
  intro Λ' Λ'' _ _ _ _ _ _ P' P'' hP' hP'' h2' h2''
  obtain ⟨χ', h3⟩ := exist hP' hP'' h2' h2''
  obtain ⟨R', hR', h4', h5', h6'⟩ := exists_path hP₁ h1' hP' h2' 0 0
  obtain ⟨R'', hR'', h4'', h5'', h6''⟩ := exists_path hP₂ h1'' hP'' h2'' 0 0
  obtain ⟨χ₀, h7⟩ := exist hR' hR'' h4' h4''
  have h8 {Λ₁ Λ₂ : Type} [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁] [FiniteDimensional ℝ Λ₁]
      [NormedAddCommGroup Λ₂] [NormedSpace ℝ Λ₂] [FiniteDimensional ℝ Λ₂] {P₁ : Family F' Λ₁}
      {P₂ : Family F'' Λ₂} {hP₁ : P₁.IsOver W' Q'} {hP₂ : P₂.IsOver W'' Q''} {χ} {t}
      (h : IsNeckSignFor hX hW S l ha σ σ' σ'' hP₁ hP₂ χ)
      (h1' : ∀ m x, 0 < W'.time x → (P₁.metric m).toFun x = 1)
      (h1'' : ∀ m x, 0 < W''.time x → (P₂.metric m).toFun x = 1) (h9' : R'.CoincidesAt t P₁ 0)
      (h9'' : R''.CoincidesAt t P₂ 0) : χ₀ =ᶠ[l] χ := by
    refine unique (hP₁.comp (f := fun _ : Unit => (0 : Λ₁)) contDiff_const)
      (hP₂.comp (f := fun _ : Unit => (0 : Λ₂)) contDiff_const) (fun _ => h1' 0) (fun _ => h1'' 0)
      (h7.of_coincidesAt hl hρ₀ hQ hQl hQ₁ h4' h4'' _ _ (continuous_const (y := t))
        (fun _ => h9'.symm) (continuous_const (y := t)) fun _ => h9''.symm)
      (h.of_coincidesAt hl hρ₀ hQ hQl hQ₁ h1' h1'' _ _ (continuous_const (y := 0))
        (fun u => (P₁.agreesAt_comp contDiff_const u).coincidesAt) (continuous_const (y := 0))
        fun u => (P₂.agreesAt_comp contDiff_const u).coincidesAt)
  exact fun {_} => h3.congr ((h8 h3 h2' h2'' h6' h6'').symm.trans (h8 h h1' h1'' h5' h5''))

end FurtherProofs.Orbifold.LongNeck
