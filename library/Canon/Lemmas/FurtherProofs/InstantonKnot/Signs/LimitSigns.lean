/-
Signs of the linearised equations with given limits at the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NearLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Coherent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FieldCorners
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FieldSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LimitClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionOrder

/-!
# Signs of the linearised equations with given limits

On a four-manifold with ends the linearised equations at the connections with given limits lie in
one class of operators.  An orientation of these equations gives signs of the whole class.  If the
orientations for all limits are coherent, so are the signs.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.AreSigns W o l B σ`: the signs `σ` are the
  orientations `o` at the connections which tend to `B`.
* `FurtherProofs.InstantonKnot.changeDegree`: the degree of the sign of a change of a limit, if
  the cylinder always stands in the second place.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_areSigns`: orientations give signs.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_orientsMoving`: the signs for all
  parameters.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsCoherent.hasCoherentSigns`: **coherent
  orientations give coherent signs**.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Glued

variable {ι : Type*} {l : Filter ι} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace E] [CompleteSpace F]
  [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]
  {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {Z Z₁ Z₂ : Type*}
  [TopologicalSpace Z] [TopologicalSpace Z₁] [TopologicalSpace Z₂] {D : Z → E →L[ℝ] F}
  {D₁ : Z₁ → E₁ →L[ℝ] F₁} {D₂ : Z₂ → E₂ →L[ℝ] F₂} {o : Orientation D} {o₁ : Orientation D₁}
  {o₂ : Orientation D₂} {χ : ℤ} {𝒟 : Set (E →L[ℝ] F)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)}
  {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ : BorderFunction E F} {σ₁ : BorderFunction E₁ F₁}
  {σ₂ : BorderFunction E₂ F₂}

/-- **Orientations which are glued** give signs of classes of operators which multiply. -/
theorem IsGlueing.multiplies_of_isGlued (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂)
    (ho : Orientation.IsGlued l P (fun _ _ _ => χ) (fun _ => o) o₁ o₂) (hσ : Orients 𝒟 σ)
    (hσ₁ : Orients 𝒟₁ σ₁) (hσ₂ : Orients 𝒟₂ σ₂) {z : ι → Z} {z₁ : Z₁} {z₂ : Z₂}
    (hz : ∀ i, D (z i) ∈ 𝒟) (hz₁ : D₁ z₁ ∈ 𝒟₁) (hz₂ : D₂ z₂ ∈ 𝒟₂)
    (hs : IsSplitting l P (fun i => D (z i)) ((D₁ z₁).prodMap (D₂ z₂)))
    (e : ∀ i {p q : ℕ} (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)), corner S = D (z i) →
      S.IsInvertible → σ S = o.sign (z i) S)
    (e₁ : ∀ {p q : ℕ} (S : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)), corner S = D₁ z₁ →
      S.IsInvertible → σ₁ S = o₁.sign z₁ S)
    (e₂ : ∀ {p q : ℕ} (S : E₂ × (Fin p → ℝ) →L[ℝ] F₂ × (Fin q → ℝ)), corner S = D₂ z₂ →
      S.IsInvertible → σ₂ S = o₂.sign z₂ S) : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂ := by
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := h.first.exists_corner_eq hz₁
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := h.second.exists_corner_eq hz₂
  refine h.multiplies_of_pair hσ hσ₁ hσ₂ (hS₁ ▸ hz₁) (hS₂ ▸ hz₂) i₁ i₂ ?_
  have iS := isInvertible_together i₁ i₂
  obtain ⟨ε₀, hε₀, k₀⟩ := ho z₁ z₂ _ _ _ _ S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨ε₁, hε₁, k₁⟩ := h.isExhausting.exists_sign_glued_eq iS iS (by
    rw [sub_self]
    exact zero_mem _)
  obtain ⟨ε₂, hε₂, k₂⟩ := h.isExhausting.exists_isInvertible_glued iS
  rw [corner_together] at k₁ k₂
  rw [hS₁, hS₂] at k₁ k₂
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  filter_upwards [k₀, k₁, k₂, hs _ (lt_min hε₀ (lt_min hε₁ hε₂))] with i k₀ k₁ k₂ s₀ T hT s
  rw [hS₁, hS₂] at s
  have j₁ := s₀.mono ((min_le_right _ _).trans (min_le_left _ _))
  have j₀ := k₂ _ (s₀.mono ((min_le_right _ _).trans (min_le_right _ _)))
  rw [hσ.eq_mul_sign (S := (P i).glued (D (z i)) (together S₁ S₂)) (by
      rw [Pieces.corner_glued]
      exact hz i) (by rwa [Pieces.corner_glued]) j₀ (k₂ _ (s.mono (min_le_right _ _))),
    k₁ _ _ j₁ (s.mono (min_le_left _ _)) (h.whole.sub_mem (hz i) hT), sign_self, mul_one,
    e i _ Pieces.corner_glued j₀, k₀ _ (s₀.mono (min_le_left _ _)), e₁ S₁ hS₁ i₁, e₂ S₂ hS₂ i₂,
    mul_assoc]

end Glued

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The degree of the sign of a change of the limit `x k` to `s`, if the cylinder always stands in
the second place.  The operators over the manifold have the parities `a`. -/
def changeDegree (ε : κ → ℝ) (r : κ → ℕ) (d : ∀ k, (N k).CriticalClass → ZMod 2)
    (a : (∀ k, (N k).CriticalClass) → ZMod 2) (x : ∀ k, (N k).CriticalClass) (k : κ)
    (s : (N k).CriticalClass) : ZMod 2 :=
  (d k (x k) + d k s) * (laterSum ε r (fun j => d j (x j)) k + if ε k = 1 then a x else 0)

namespace QuaternionBundle.Ends

section Near

variable {W : F.Ends N ε} {A A' : M → FormSpace} {B : ∀ k, {B // (N k).term.IsCritical B}}

omit [J.Boundaryless] [SigmaCompactSpace M] in
/-- Connections with the same limits are near. -/
theorem isNear_of_mem_near (hA : A ∈ W.near B) (hA' : A' ∈ W.near B) : T.IsNear A A' := by
  obtain ⟨A₀, R, hA₀, hn, h⟩ := hA
  obtain ⟨A₀', R', hA₀', hn', h'⟩ := hA'
  refine hn.trans (.trans ?_ hn'.symm)
  have key (x : M) (hx : max (max R R') 1 < W.time x) : A₀ x - A₀' x = 0 := by
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq
      (one_pos.trans ((le_max_right _ _).trans_lt hx))
    rw [W.isEndSystem.apply_map k p hp, max_lt_iff, max_lt_iff] at hx
    exact sub_eq_zero.2 ((h k p.1 p.2 hx.1.1).trans (h' k p.1 p.2 hx.1.2).symm)
  refine W.isNear_of_far hA₀ hA₀' (C := 0) (fun x hx => (norm_eq_zero.2 (key x hx)).le) ?_
  refine (memLp_congr_ae ?_).2 MemLp.zero
  exact (ae_restrict_mem (isOpen_lt continuous_const
      W.isEndSystem.contMDiff.continuous).measurableSet).mono key

omit [J.Boundaryless] [SigmaCompactSpace M] in
/-- The line through two connections with the same limits. -/
theorem line_mem_near (hA : A ∈ W.near B) (hA' : A' ∈ W.near B) (t : ℝ) :
    A + t • (A' - A) ∈ W.near B := by
  have h1 := isNear_of_mem_near hA' hA
  obtain ⟨A₀, R, hA₀, hn, h⟩ := hA
  obtain ⟨C, hC⟩ := h1.exists_norm_le
  refine ⟨A₀, R, hA₀, .trans ⟨?_, |t| * C, fun x => ?_⟩ hn, h⟩
  · simpa [Pi.smul_def] using h1.memLp_two.const_smul t
  · simpa [norm_smul] using mul_le_mul_of_nonneg_left (hC x) (abs_nonneg t)

end Near

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

/-- The signs `σ` are the orientations `o` of the linearised equations at the connections which tend
to `B`. -/
def AreSigns (W : F.Ends N ε) (o : ∀ x, P.Signs (W.withLimits x)) (l : Λ)
    (B : ∀ k, {B // (N k).term.IsCritical B})
    (σ : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)) : Prop :=
  ∀ ⦃A : M → FormSpace⦄ (_ : F.theory.IsField A) (hB : A ∈ W.near B) ⦃p q : ℕ⦄
    (R : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)),
    corner R = P.operator l A → R.IsInvertible → σ R = (o fun k => ⟦B k⟧).sign
      (⟨(l, A), W.near_subset B hB⟩ : T.FieldSpace {z | z.2 ∈ W.withLimits fun k => ⟦B k⟧}) R

variable [FiniteDimensional ℝ Λ] {W : F.Ends N ε} {l : Λ}

/-- **An orientation** gives signs of each class of operators which contains the linearised equation
at a connection with the given limits. -/
theorem exists_areSigns [Finite κ] (o : ∀ x, P.Signs (W.withLimits x)) (l : Λ)
    {B : ∀ k, {B // (N k).term.IsCritical B}}
    {𝒟 : Set (F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume)}
    (h𝒟 : IsOperatorClass 𝒟) {A₀ : M → FormSpace} (hA₀ : F.theory.IsField A₀) (hB : A₀ ∈ W.near B)
    (h : P.operator l A₀ ∈ 𝒟) : ∃ σ, Orients 𝒟 σ ∧ W.AreSigns o l B σ := by
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  obtain ⟨σ, hσ, h1⟩ := (o fun k => ⟦B k⟧).exists_orients l (W.near_subset B) hC
    (fun A hA A' hA' => ⟨isNear_of_mem_near hA' hA, line_mem_near hA hA'⟩) h𝒟 hA₀ hB h
  exact ⟨σ, hσ, fun A hA hB p q R => h1 hA hB R⟩

/-- The orientations for all parameters. -/
theorem orientsMoving_of_areSigns [Finite κ] {o : ∀ x, P.Signs (W.withLimits x)}
    {B : ∀ k, {B // (N k).term.IsCritical B}} {A₀ : M → FormSpace} (hA₀ : F.theory.IsField A₀)
    (hB : A₀ ∈ W.near B) (hF : ∀ l, IsFredholm (P.operator l A₀))
    {σ : Λ → BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (hσ : ∀ l, Orients (comparable (P.operator l A₀)) (σ l)) (hσ' : ∀ l, W.AreSigns o l B (σ l)) :
    OrientsMoving (fun l => P.operator l A₀) (fun l => comparable (P.operator l A₀)) σ := by
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  let f (l : Λ) : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ W.withLimits fun k => ⟦B k⟧} :=
    ⟨(l, A₀), W.near_subset B hB⟩
  have hf : LipschitzWith 1 f := fun l l' => by
    change max (edist l l') (T.sectionDist A₀ A₀) ≤ _
    simp [T.sectionDist_self]
  exact (isMoving_comparable (P.continuous_operator hA₀ hC) hF).orientsMoving
    (fun l => self_mem_comparable _) ((o fun k => ⟦B k⟧).comap (f := f) hf.continuous) hσ
    fun l _ _ R hR hi => hσ' l hA₀ hB R hR hi

end QuaternionBundle.Ends

namespace SliceDatum

variable {N : SliceDatum J}

/-- The limits `B` and `C` on the cylinder over `N`. -/
def limitPair (B C : {B // N.term.IsCritical B}) (k : Fin 1 ⊕ Fin 1) :
    {B // (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsCritical B} :=
  match k with
  | .inl _ => B
  | .inr _ => C

omit [J.Boundaryless] in
/-- Connections with the limits `B` and `C`. -/
theorem mem_near_of_forall {A : ℝ × N.Slice → FormSpace} {B C : {B // N.term.IsCritical B}}
    (hA : N.bundle.cylinder.IsConnection A) {R : ℝ}
    (h₁ : ∀ t y, t < -R → A (t, y) = liftForm (B.1 y))
    (h₂ : ∀ t y, R < t → A (t, y) = liftForm (C.1 y)) : A ∈ N.cylinder.near (limitPair B C) := by
  refine ⟨A, R + 1, hA, .refl _ _, fun k => ?_⟩
  rcases k with k | k
  · exact fun t y ht => h₁ (t + -1) y (by linarith [show R + 1 < -1 * t from ht])
  · exact fun t y ht => h₂ (t + 1) y (by linarith [show R + 1 < 1 * t from ht])

/-- **The signs over the cylinder.** -/
theorem exists_areSigns (hN : N.term.IsRegular) (o : N.Signs) (B C : {B // N.term.IsCritical B}) :
    ∃ τ, Orients (N.limitLines 1 B C) τ ∧ N.cylinder.AreSigns o () (limitPair B C) τ := by
  obtain ⟨A, hA, h₁, h₂, h⟩ := N.cylinder.exists_operator_mem_limitLines (Λ := Unit) (.inr 0) B C
  obtain ⟨_, h3⟩ := ((N.cylinder.hasCylinder (.inr 0) hN).isGlueing B B C).exists
  exact QuaternionBundle.Ends.exists_areSigns o () h3.second hA (mem_near_of_forall hA.1 (R := 1)
    (fun t y ht => h₁ t y (show (1 : ℝ) * t < -1 by linarith))
      fun t y ht => h₂ t y (show 1 < (1 : ℝ) * t by linarith)) (h ())

/-- The operators over the cylinder, reversed. -/
theorem limitLines_neg_one (B C : {B // N.term.IsCritical B}) :
    N.limitLines (-1) B C = N.limitLines 1 C B := by
  ext K
  refine exists_congr fun b => ?_
  simp only [one_mul, neg_one_mul]
  refine ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨?_, ?_, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨?_, ?_, h₃⟩⟩
  · simpa [comp_def] using h₂.comp tendsto_neg_atBot_atTop
  · simpa [comp_def] using h₁.comp tendsto_neg_atTop_atBot
  · exact h₂.comp tendsto_neg_atBot_atTop
  · exact h₁.comp tendsto_neg_atTop_atBot

/-- The signs over the cylinder over an end of the sign `s`. -/
private theorem orients_limitLines {s : ℝ} (hs : s * s = 1)
    {τ : ∀ _ _ : {B // N.term.IsCritical B}, BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    (hτ : ∀ B C, Orients (N.limitLines 1 B C) (τ B C)) (B C : {B // N.term.IsCritical B}) :
    Orients (N.limitLines s B C) (if s = 1 then τ B C else τ C B) := by
  rcases mul_self_eq_one_iff.1 hs with rfl | rfl
  · rw [if_pos rfl]
    exact hτ B C
  · rw [if_neg (by norm_num), limitLines_neg_one]
    exact hτ C B

variable {o : N.Signs} {s : ℝ}
  {τ : ∀ _ _ : {B // N.term.IsCritical B}, BorderFunction N.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
  (hτ : ∀ B C, N.cylinder.AreSigns o () (limitPair B C) (τ B C)) (B C : {B // N.term.IsCritical B})
include hτ

private theorem areSigns_outgoing (hs : s = 1) :
    N.cylinder.AreSigns o () (limitPair B C) (if s = 1 then τ B C else τ C B) := by
  rw [if_pos hs]
  exact hτ B C

private theorem areSigns_incoming (hs : s = -1) :
    N.cylinder.AreSigns o () (limitPair C B) (if s = 1 then τ B C else τ C B) := by
  rw [if_neg (by rw [hs]; norm_num)]
  exact hτ C B

end SliceDatum

namespace QuaternionBundle.Ends

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ} {W : F.Ends N ε} {l : Λ} [Fintype κ] [DecidableEq κ] {k : κ}
  {B : ∀ k, {B // (N k).term.IsCritical B}} {C : {B // (N k).term.IsCritical B}}
  {L : ∀ i, {B // (Sum.elim (fun _ : Fin 1 => N k) (fun _ : Fin 1 => N k) i).term.IsCritical B}}

/-- The signs multiply if the orientations are glued. -/
private theorem multiplies_of_isGlued (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular)
    (hl : ∀ x, ((P.metric l).toFun x).PosDef)
    (hL : ∀ A : ℝ × (N k).Slice → FormSpace, (N k).bundle.cylinder.IsConnection A →
      (∀ t y, ε k * t < -1 → A (t, y) = liftForm ((B k).1 y)) →
      (∀ t y, 1 < ε k * t → A (t, y) = liftForm (C.1 y)) → A ∈ (N k).cylinder.near L)
    {o : ∀ x, P.Signs (W.withLimits x)} {o₀ : (N k).Signs} {χ : ℤ} {U : Set Λ} (hU : U ∈ 𝓝 l)
    (h : Orientation.IsGlued atTop (W.pieces k) (fun _ _ _ => χ)
      (fun _ => W.nearSigns o U (update B k C)) (W.nearSigns o U B)
      ((N k).cylinder.nearSigns o₀ univ L))
    {σ σ' : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (hσ : Orients (W.limitClass P l (update B k C)) σ) (hσ' : W.AreSigns o l (update B k C) σ)
    (hτ : Orients (W.limitClass P l B) σ') (hτ' : W.AreSigns o l B σ')
    {ρ : BorderFunction (N k).bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}
    (hρ : Orients ((N k).limitLines (ε k) (B k) C) ρ) (hρ' : (N k).cylinder.AreSigns o₀ () L ρ) :
    Multiplies atTop (W.pieces k) χ (W.limitClass P l (update B k C)) σ (W.limitClass P l B) σ'
      ((N k).limitLines (ε k) (B k) C) ρ := by
  obtain ⟨A, hA⟩ := W.exists_mem_constant B
  obtain ⟨A₂, hA₂, h₁, h₂, h₃⟩ := W.exists_operator_mem_limitLines (Λ := Unit) k (B k) C
  obtain ⟨A', hA', hs⟩ := exists_isSplitting_joined hP hA l hA₂ h₁ h₂
  have hL₂ := hL A₂ hA₂.1 h₁ h₂
  exact ((hasEnds hN hP hl).isGlueing B k C).multiplies_of_isGlued h hσ hτ hρ
    (z₁ := ⟨(l, A), mem_of_mem_nhds hU, constant_subset_near hA⟩)
    (z₂ := ⟨((), A₂), trivial, hL₂⟩)
    (z := fun r => ⟨(l, A' r), mem_of_mem_nhds hU, constant_subset_near (hA' r)⟩)
    (fun r => operator_mem_limitClass hP (isField_of_mem_constant (hA' r))
      (constant_subset_near (hA' r)))
    (operator_mem_limitClass hP (isField_of_mem_constant hA) (constant_subset_near hA)) (h₃ ()) hs
    (fun r _ _ R => hσ' (isField_of_mem_constant (hA' r)) (constant_subset_near (hA' r)) R)
    (fun R => hτ' (isField_of_mem_constant hA) (constant_subset_near hA) R)
    (fun R => hρ' hA₂ hL₂ R)

omit [DecidableEq κ] in
/-- **The signs for all parameters.** -/
theorem exists_orientsMoving (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular)
    (hm : ∀ l x, ((P.metric l).toFun x).PosDef) (o : ∀ x, P.Signs (W.withLimits x))
    {A : M → FormSpace} (hA : F.theory.IsField A) (hB : A ∈ W.near B) :
    ∃ σ, OrientsMoving (fun l => P.operator l A) (fun l => comparable (P.operator l A)) σ ∧
      ∀ l, W.AreSigns o l B (σ l) := by
  have hF l := isFredholm_operator hP hN (hm l) hA hB
  choose σ hσ hσ' using fun l => exists_areSigns o l (isOperatorClass_of_isFredholm
    sub_mem_of_mem_comparable (self_mem_comparable _) (hF l)) hA hB (self_mem_comparable _)
  exact ⟨σ, orientsMoving_of_areSigns hA hB hF hσ hσ', hσ'⟩

omit [DecidableEq κ] in
/-- **The signs at all connections** with the given limits are their orientations. -/
theorem AreSigns.eq_sign_nearSigns {o : ∀ x, P.Signs (W.withLimits x)} {A : M → FormSpace}
    (hA : F.theory.IsField A) (hB : A ∈ W.near B)
    {σ : Λ → BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (hσ : ∀ l, W.AreSigns o l B (σ l)) {U : Set Λ}
    (z : T.FieldSpace {z : Λ × (M → FormSpace) | z.1 ∈ U ∧ z.2 ∈ W.near B}) {p q : ℕ}
    (S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ))
    (hS : corner S = (P.problem fun _ _ => ()).fieldOperator z.1) (hi : S.IsInvertible) :
    corner S ∈ comparable (P.operator z.1.1 A) ∧ σ z.1.1 S = (W.nearSigns o U B).sign z S := by
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  have hz := P.isField_of_isInvertible hS hi
  exact ⟨mem_of_eq_of_mem hS (mem_comparable.2 (P.operator_sub_mem _ hA hz
    (isNear_of_mem_near z.2.2 hB).memLp_four hC)), hσ _ hz z.2.2 S hS hi⟩

/-- **The signs for given limits.** -/
theorem exists_areSigns_limitClass (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular)
    (hl : ∀ x, ((P.metric l).toFun x).PosDef) (o : ∀ x, P.Signs (W.withLimits x))
    (B : ∀ k, {B // (N k).term.IsCritical B}) :
    ∃ σ, Orients (W.limitClass P l B) σ ∧ W.AreSigns o l B σ := by
  obtain ⟨A, hA⟩ := W.exists_mem_constant B
  exact exists_areSigns o l ((hasEnds hN hP hl).isOperatorClass B) (isField_of_mem_constant hA)
    (constant_subset_near hA)
    (operator_mem_limitClass hP (isField_of_mem_constant hA) (constant_subset_near hA))

section Coherent

variable {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
  {o : ∀ x, P.Signs (W.withLimits x)} (ho : W.IsCoherent r d o₀ P o)
  (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular)
  (hl : ∀ x, ((P.metric l).toFun x).PosDef)
  {σ : (∀ k, {B // (N k).term.IsCritical B}) →
    BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
  (hσ : ∀ B, Orients (W.limitClass P l B) (σ B)) (hσ' : ∀ B, W.AreSigns o l B (σ B))
include ho hP hN hl hσ hσ'

/-- The signs at an incoming end. -/
private theorem IsCoherent.multiplies_incoming (a : (∀ k, (N k).CriticalClass) → ZMod 2)
    (B : ∀ k, {B // (N k).term.IsCritical B}) {k : κ} (hk : ε k = -1)
    (C : {B // (N k).term.IsCritical B})
    {τ : BorderFunction (N k).bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}
    (hτ : Orients ((N k).limitLines (ε k) (B k) C) τ)
    (hτ' : (N k).cylinder.AreSigns (o₀ k) () (SliceDatum.limitPair C (B k)) τ) :
    Multiplies atTop (W.pieces k) ((-1) ^ (changeDegree ε r d a (fun j => ⟦B j⟧) k ⟦C⟧).val)
      (W.limitClass P l (update B k C)) (σ (update B k C)) (W.limitClass P l B) (σ B)
      ((N k).limitLines (ε k) (B k) C) τ := by
  obtain rfl : ‹DecidableEq κ› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  obtain ⟨U, hU, h⟩ := ho.incoming l B C hk
  have h1 : W.changeSign r d (fun j => ⟦B j⟧) k ⟦C⟧ =
      (-1) ^ (changeDegree ε r d a (fun j => ⟦B j⟧) k ⟦C⟧).val := by
    rw [changeDegree, if_neg (by rw [hk]; norm_num), add_zero]
    rfl
  rw [h1] at h
  refine multiplies_of_isGlued hP hN hl (fun A hA h₁ h₂ => ?_) hU h (hσ _) (hσ' _) (hσ B) (hσ' B)
    hτ hτ'
  exact SliceDatum.mem_near_of_forall hA (R := 1) (fun t y ht => h₂ t y (by rw [hk]; linarith))
    fun t y ht => h₁ t y (by rw [hk]; linarith)

variable {a : (∀ k, (N k).CriticalClass) → ZMod 2} (ha : W.HasParity P a)
include ha

/-- The signs at an outgoing end. -/
private theorem IsCoherent.multiplies_outgoing {k : κ}
    (hd : (N k).cylinder.HasParity ((N k).family Unit) fun x =>
      d k (x (.inl 0)) + d k (x (.inr 0))) (B : ∀ k, {B // (N k).term.IsCritical B})
    (hk : ε k = 1) (C : {B // (N k).term.IsCritical B})
    {τ : BorderFunction (N k).bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}
    (hτ : Orients ((N k).limitLines (ε k) (B k) C) τ)
    (hτ' : (N k).cylinder.AreSigns (o₀ k) () (SliceDatum.limitPair (B k) C) τ) :
    Multiplies atTop (W.pieces k) ((-1) ^ (changeDegree ε r d a (fun j => ⟦B j⟧) k ⟦C⟧).val)
      (W.limitClass P l (update B k C)) (σ (update B k C)) (W.limitClass P l B) (σ B)
      ((N k).limitLines (ε k) (B k) C) τ := by
  obtain rfl : ‹DecidableEq κ› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  obtain ⟨U, hU, h⟩ := ho.outgoing l B C hk
  have h0 : (-1) ^ ((d k ⟦B k⟧ + d k ⟦C⟧) * a fun j => ⟦B j⟧).val *
      W.changeSign r d (fun j => ⟦B j⟧) k ⟦C⟧ =
        (-1) ^ (changeDegree ε r d a (fun j => ⟦B j⟧) k ⟦C⟧).val := by
    rw [changeDegree, if_pos hk, mul_add, ← neg_one_pow_val_mul]
    exact mul_comm _ _
  have h1 := (h.swap (W.isEndSystem.isExhausting_piecesSwap k _ _ _)
    (fun z _ _ S hS hi => hd ((N k).cylinder.near_subset _ z.2.2) hS hi)
    (fun z _ _ S hS hi => ha (W.near_subset _ z.2.2) hS hi)).of_eq (funext fun r =>
      (congrArg Pieces.swap (W.isEndSystem.piecesSwap_eq (ImaginaryForm 4) _ _ r)).trans
        (Pieces.swap_swap _)) (funext fun _ => funext fun _ => funext fun _ => h0)
  refine multiplies_of_isGlued hP hN hl (fun A hA h₁ h₂ => ?_) hU h1 (hσ _) (hσ' _) (hσ B) (hσ' B)
    hτ hτ'
  exact SliceDatum.mem_near_of_forall hA (R := 1) (fun t y ht => h₁ t y (by rw [hk]; linarith))
    fun t y ht => h₂ t y (by rw [hk]; linarith)

variable
  (hd : ∀ k, (N k).cylinder.HasParity ((N k).family Unit) fun x =>
    d k (x (.inl 0)) + d k (x (.inr 0)))
  {τ : ∀ k (_ _ : {B // (N k).term.IsCritical B}), BorderFunction
    (N k).bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}
  (hτ : ∀ k B C, Orients ((N k).limitLines 1 B C) (τ k B C))
  (hτ' : ∀ k B C, (N k).cylinder.AreSigns (o₀ k) () (SliceDatum.limitPair B C) (τ k B C))
include hd hτ hτ'

/-- The signs at an end. -/
private theorem IsCoherent.multiplies (B : ∀ k, {B // (N k).term.IsCritical B}) (k : κ)
    (C : {B // (N k).term.IsCritical B}) :
    Multiplies atTop (W.pieces k) ((-1) ^ (changeDegree ε r d a (fun j => ⟦B j⟧) k ⟦C⟧).val)
      (W.limitClass P l (update B k C)) (σ (update B k C)) (W.limitClass P l B) (σ B)
      ((N k).limitLines (ε k) (B k) C) (if ε k = 1 then τ k (B k) C else τ k C (B k)) := by
  have h1 := SliceDatum.orients_limitLines (W.sign_mul_self k) (hτ k) (B k) C
  rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hk | hk
  · exact ho.multiplies_outgoing hP hN hl hσ hσ' ha (hd k) B hk C h1
      (SliceDatum.areSigns_outgoing (hτ' k) (B k) C hk)
  · exact ho.multiplies_incoming hP hN hl hσ hσ' a B hk C h1
      (SliceDatum.areSigns_incoming (hτ' k) (B k) C hk)

/-- **Coherent orientations** give coherent signs of the classes of operators with given limits. -/
theorem IsCoherent.hasCoherentSigns :
    HasCoherentSigns atTop W.pieces (W.limitClass P l) σ (fun k => (N k).limitLines (ε k))
      (fun k B C => if ε k = 1 then τ k B C else τ k C B)
      fun B k C => (-1) ^ (changeDegree ε r d a (fun j => ⟦B j⟧) k ⟦C⟧).val := by
  refine AreEndCuts.hasCoherentSigns (D := P.operator l 0) (K := fun k => (N k).limitLine)
    (𝒟₀ := fun k => (N k).limitLines (ε k)) W.areEndCuts (fun k => W.hasCylinder k (hN k))
    (hasEnds hN hP hl) hσ
    (fun k B C => SliceDatum.orients_limitLines (W.sign_mul_self k) (hτ k) B C)
    (ho.multiplies hP hN hl hσ hσ' ha hd hτ hτ') fun B k => ?_
  rw [changeDegree, CharTwo.add_self_eq_zero, zero_mul, ZMod.val_zero, pow_zero]

end Coherent

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
