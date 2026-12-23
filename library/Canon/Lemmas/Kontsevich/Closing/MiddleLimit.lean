/-
The middle of a closed string picture when the scale goes to zero.
-/
import Canon.Lemmas.Kontsevich.Closing.InsertSlab
import Canon.Lemmas.Kontsevich.Closing.InsertWindow
import Canon.Lemmas.Kontsevich.Plat.Dilate
import Canon.Lemmas.Kontsevich.Plat.Smallness
import Canon.Lemmas.Kontsevich.Plat.SlabAsymptotic

/-!
# The middle of a closed string picture

Between the caps and the cups the series of a closed string picture is, up to a negligible
family, the holonomy of the data above the window, cabled to the first edges and the returning
edges, times the guarded words of the strings, times the inverse holonomy cabled to the last
edges and the returning edges.  So the term of the closed picture is, up to a negligible family,
the closing of this product.

* `Kontsevich.Closing.guardedSeries`: the series of the guarded words of a string picture.
* `Kontsevich.Closing.wordSeries_windowLimit`: the limit of the window is that series, cabled.
* `Kontsevich.Closing.asympEq_middle`: the middle.
* `Kontsevich.Closing.wMem_negligible_term_sub_model`: the term.
-/

open MeasureTheory Set Filter Topology KZAssociator StrandChord
open StrandChord.CompletedChordAlgebra

noncomputable section

namespace Kontsevich

namespace Closing

open ChordDiagram Invariance LinkInvariance Milnor Plat StrandChord.Plat StrandChord.ClosedPlat

section Reindex

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {Q Q' : Type*} [Fintype Q] [Fintype Q']

/-- A series of words whose coefficients live on the words in the letters of a smaller
alphabet. -/
theorem wordSeries_comp_injective (τ : Q' → 𝒜 1) (c : List Q' → ℂ) {f : Q → Q'}
    (hf : Function.Injective f) (h : ∀ l, (∃ q ∈ l, q ∉ range f) → c l = 0) :
    wordSeries τ c = wordSeries (fun q => τ (f q)) fun l => c (l.map f) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_wordSeries, component_wordSeries]
  refine (Fintype.sum_of_injective (fun w : Fin d → Q => f ∘ w) hf.comp_left _ _
    (fun w hw => ?_) fun w => ?_).symm
  · obtain ⟨j, hj⟩ : ∃ j, w j ∉ range f := by
      by_contra hall
      push Not at hall
      choose v hv using hall
      exact hw ⟨v, funext hv⟩
    rw [h _ ⟨w j, List.mem_ofFn.2 ⟨j, rfl⟩, hj⟩, zero_smul]
  · rw [List.map_ofFn, show List.ofFn (f ∘ w) = (List.ofFn w).map f from List.map_ofFn.symm,
      wordProd, wordProd, List.map_map]
    rfl

/-- The component of degree `0` of a series of words whose empty word has coefficient `1`. -/
theorem component_zero_wordSeries_of_nil (τ : Q → 𝒜 1) {c : List Q → ℂ} (h : c [] = 1) :
    GradedCompletion.component 𝒜 0 (wordSeries τ c) = 1 := by
  rw [component_wordSeries]
  simp [wordProd, h]

end Reindex

variable {m : ℕ} {M : StringPicture m} {h : ℝ} {π : Equiv.Perm (Fin m)} {p : Fin m → ℂ} {B : ℝ}
  {F : DatumFamily m} {δ : ℝ → ℝ} {Λ : Set ℝ}

open Classical in
/-- The series of the guarded words of a string picture, for the chords scaled by
`1 / (2 π i)`. -/
def guardedSeries (M : StringPicture m) :
    GradedCompletion (ChordAlgebra.degreePart ℂ (Fin M.c)) :=
  wordSeries (fun q => kzScalar • chordLetter M.c q)
    fun v => if M.IsGuarded v.get then M.listIntegral v else 0

/-- A pair of edges of the strings among the edges of the closed picture. -/
def castPair (M : StringPicture m) (q : Fin M.c × Fin M.c) :
    Fin (M.c + m) × Fin (M.c + m) :=
  (Fin.castAdd m q.1, Fin.castAdd m q.2)

/-- The pairs of edges of the strings are different. -/
theorem castPair_injective (M : StringPicture m) : Function.Injective (castPair M) := fun _ _ e =>
  Prod.ext (Fin.castAdd_injective _ _ (Prod.mk.inj e).1)
    (Fin.castAdd_injective _ _ (Prod.mk.inj e).2)

/-- A word of the strings has the same guards with vertical strands beside it. -/
theorem isGuarded_augment_castPair {q : Fin m → ℂ} {d : ℕ} (w : Fin d → Fin M.c × Fin M.c) :
    (augment M h q).IsGuarded (fun j => castPair M (w j)) ↔ M.IsGuarded w := by
  constructor
  · intro hg e j he hj
    obtain ⟨i, h1, h2, h3⟩ := hg (Fin.castAdd m e) j ((isTip_augment_castAdd e).2 he)
      (by rw [next_augment_castAdd he]; show castPair M (w j) = _; rw [hj]; rfl)
    rw [next_augment_castAdd he] at h2 h3
    refine ⟨i, by simpa using h1, ?_, fun hc => h3 (by show castPair M (w i) = _; rw [hc]; rfl)⟩
    simpa [castPair, (Fin.castAdd_injective M.c m).eq_iff] using h2
  · intro hg
    refine isGuarded_augment fun e j he hj => ?_
    obtain ⟨i, h1, h2, h3⟩ := hg e j he (castPair_injective M hj)
    refine ⟨i, h1, ?_, fun hc => h3 (castPair_injective M hc)⟩
    simpa [castPair, (Fin.castAdd_injective M.c m).eq_iff] using h2

open Classical in
/-- The limit of a word of the strings in the window. -/
theorem windowLimit_map (v : List (Fin M.c × Fin M.c)) :
    windowLimit M h (v.map (castPair M)) =
      if M.IsGuarded v.get then M.listIntegral v else 0 := by
  have hs : IsStringWord M (v.map (castPair M)) := by
    intro w hw
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨x.1.isLt, x.2.isLt⟩
  have key : ∀ {n : ℕ} (hn : n = v.length) (u : Fin n → Fin (M.c + m) × Fin (M.c + m)),
      (∀ i, u i = castPair M (v.get (Fin.cast hn i))) →
        ((augment M h fun _ => 0).IsGuarded u ↔ M.IsGuarded v.get) ∧
          (augment M h fun _ => 0).wordIntegral u = M.wordIntegral v.get := by
    rintro n rfl u hu
    rw [funext hu]
    exact ⟨isGuarded_augment_castPair _, wordIntegral_augment_castAdd _⟩
  obtain ⟨h1, h2⟩ := key (List.length_map _) (v.map (castPair M)).get fun i => by simp
  unfold windowLimit
  by_cases hg : M.IsGuarded v.get
  · rw [if_pos ⟨h1.2 hg, hs⟩, if_pos hg, h2]
    rfl
  · rw [if_neg fun hc => hg (h1.1 hc.1), if_neg hg]

/-- A chord of the strings among the edges of the closed picture. -/
theorem pullLetter_addCases (q : Fin M.c × Fin M.c) :
    pullLetter (Fin.addCases some fun _ => none : Fin (M.c + m) → Option (Fin M.c))
        (fun q => kzScalar • chordLetter M.c q) q =
      kzScalar • chordLetter (M.c + m) (castPair M q) := by
  refine Subtype.ext ?_
  show ChordAlgebra.pull ℂ _ (kzScalar • (chordLetter M.c q : ChordAlgebra ℂ (Fin M.c))) =
    kzScalar • (chordLetter (M.c + m) (castPair M q) : ChordAlgebra ℂ (Fin (M.c + m)))
  rw [map_smul]
  congr 1
  unfold chordLetter
  by_cases hq : q.1 < q.2
  · have hq' : (castPair M q).1 < (castPair M q).2 := hq
    have hfil : ∀ a : Fin M.c, Finset.univ.filter (fun x =>
        (Fin.addCases some fun _ => none : Fin (M.c + m) → Option (Fin M.c)) x = some a) =
          {Fin.castAdd m a} := fun a => by
      ext x
      induction x using Fin.addCases with
      | left x => simp
      | right i => simp [Fin.ext_iff]; omega
    rw [if_pos hq, if_pos hq', ChordAlgebra.coe_chordPart, ChordAlgebra.coe_chordPart, one_smul,
      one_smul, ChordAlgebra.pull_of_chord ℂ _ hq.ne, hfil, hfil, Finset.sum_singleton,
      Finset.sum_singleton]
    rfl
  · have hq' : ¬ (castPair M q).1 < (castPair M q).2 := hq
    rw [if_neg hq, if_neg hq', Submodule.coe_zero, Submodule.coe_zero, map_zero]

/-- **The limit of the window** is the series of the guarded words of the strings. -/
theorem wordSeries_windowLimit :
    wordSeries (fun q => kzScalar • chordLetter (M.c + m) q) (windowLimit M h) =
      CompletedChordAlgebra.pull ℂ (Fin.addCases some fun _ => none) (guardedSeries M) := by
  classical
  rw [wordSeries_comp_injective _ _ (castPair_injective M) fun l hl => ?_, guardedSeries,
    pull_wordSeries]
  · exact congrArg₂ wordSeries (funext fun q => (pullLetter_addCases q).symm)
      (funext windowLimit_map)
  · obtain ⟨q, hq, hqr⟩ := hl
    refine if_neg fun hc => hqr ?_
    exact ⟨(⟨_, (hc.2 q hq).1⟩, ⟨_, (hc.2 q hq).2⟩), rfl⟩

variable (hM : M.IsMorseLike h p) (hh : 0 < h) (hF : IsCarrier F π p B δ Λ)
  (hB : ∀ e t, M.Alive e t → ‖M.pos e t‖ ≤ B) (hp : Function.Injective p)
  (hΛ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Λ) {q : ℝ → Fin m → ℂ}
  (hq : ∀ ε ∈ Λ, ∀ i, ∀ s ∈ Ioo (-1 / 6 : ℝ) (1 / 6), (F.datum ε).pos (odd (π i)) s = q ε i)
  {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
  (hfar : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, δ ε ≤ C * ε ^ α * ‖q ε i‖)
  {first last : Fin m → Fin M.c} (hfirst : ∀ x, M.IsFirst x ↔ first (M.strand x) = x)
  (hfs : ∀ i, M.strand (first i) = i) (hlast : ∀ x, ¬ M.IsTip x ↔ last (M.strand x) = x)
  (hls : ∀ i, M.strand (last i) = i)
  {V : ℝ → CompletedChordAlgebra ℂ (Fin (2 * m))}
  (hV : IsTempered (ChordAlgebra.degreePart ℂ (Fin (2 * m))) V)
  (hV0 : ∀ ε, GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (2 * m))) 0 (V ε) = 1)
  (hup : AsympEq (ChordAlgebra.degreePart ℂ (Fin (2 * m))) (fun ε => dataHol F ε 1 (1 / 6)) V)
  (hdown : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    dataHol F ε (-1 / 6) (-1) = Ring.inverse (dataHol F ε 1 (1 / 6)))

include hM hh hF hB hp hΛ hq hC hα hfar in
/-- The window tends to the guarded words of the strings. -/
theorem asympEq_window :
    AsympEq (ChordAlgebra.degreePart ℂ (Fin (M.c + m)))
      (fun ε => wordSeries (fun q => kzScalar • chordLetter (M.c + m) q)
        (windowCoeff M h π F δ ε))
      fun _ =>
        CompletedChordAlgebra.pull ℂ (Fin.addCases some fun _ => none) (guardedSeries M) := by
  classical
  rw [← wordSeries_windowLimit (h := h)]
  have hdiff := dMem_wordSeries (fun q => kzScalar • chordLetter (M.c + m) q) (C := negligible)
    (c := fun ε v => if ∀ x ∈ v, x.1 < x.2 then windowCoeff M h π F δ ε v - windowLimit M h v
      else 0) fun v => by
    by_cases hv : ∀ x ∈ v, x.1 < x.2
    · simp only [if_pos hv]
      exact mem_negligible_windowCoeff_sub hM hh hF hB hp hΛ hq hC hα hfar hv
    · simp only [if_neg hv]
      exact negligible.zero_mem
  refine IsNegligible.congr' hdiff (Eventually.of_forall fun ε => ?_)
  refine GradedCompletion.ext fun d => ?_
  rw [map_sub, component_wordSeries, component_wordSeries, component_wordSeries,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : ∀ x ∈ List.ofFn w, x.1 < x.2
  · rw [if_pos hw, sub_smul]
  · obtain ⟨x, hx, hxlt⟩ : ∃ x ∈ List.ofFn w, ¬ x.1 < x.2 := by
      by_contra hc
      exact hw fun x hx => by_contra fun hn => hc ⟨x, hx, hn⟩
    have h0 : wordProd (fun q => kzScalar • chordLetter (M.c + m) q) (List.ofFn w) = 0 :=
      List.prod_eq_zero (List.mem_map.2 ⟨x, hx, by
        show ((kzScalar • chordLetter (M.c + m) x : ChordAlgebra.degreePart ℂ _ 1) :
          ChordAlgebra ℂ (Fin (M.c + m))) = 0
        rw [chordLetter, if_neg hxlt, smul_zero]
        rfl⟩)
    rw [h0, smul_zero, smul_zero, smul_zero, sub_zero]

/-- The middle of the closed picture for the chords scaled by `1 / (2 π i)`. -/
def middleModel (M : StringPicture m) (π : Equiv.Perm (Fin m)) (first last : Fin m → Fin M.c)
    (V : CompletedChordAlgebra ℂ (Fin (2 * m))) : CompletedChordAlgebra ℂ (Fin (M.c + m)) :=
  CompletedChordAlgebra.pull ℂ (edgePlace M.strand first π) V *
    CompletedChordAlgebra.pull ℂ (Fin.addCases some fun _ => none) (guardedSeries M) *
      CompletedChordAlgebra.pull ℂ (edgePlace M.strand last π) (Ring.inverse V)

include hV hV0 in
/-- The model of the middle is tempered. -/
theorem isTempered_middleModel :
    IsTempered (ChordAlgebra.degreePart ℂ (Fin (M.c + m)))
      fun ε => middleModel M π first last (V ε) :=
  ((isTempered_pull _ hV).mul (isTempered_const _)).mul (isTempered_pull _ (hV.inverse hV0))

include hM hh hF hB hp hΛ hq hC hα hfar hfirst hfs hlast hls hV hV0 hup hdown in
/-- **The middle of a closed string picture.** -/
theorem asympEq_middle :
    AsympEq (ChordAlgebra.degreePart ℂ (Fin (M.c + m)))
      (fun ε => wordSeries (fun q => kzScalar • chordLetter (M.c + m) q)
        (convCoeff (slabCoeff M h π F δ ε 1 (1 / 6))
          (convCoeff (windowCoeff M h π F δ ε) (slabCoeff M h π F δ ε (-1 / 6) (-1)))))
      fun ε => middleModel M π first last (V ε) := by
  have hU0 : ∀ ε, GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (2 * m))) 0
      (dataHol F ε 1 (1 / 6)) = 1 := fun ε => component_zero_wordSeries_of_nil _ rfl
  have hinv := hup.inverse hV hU0 hV0
  have h1 := hup.map (ChordAlgebra.pull ℂ (edgePlace M.strand first π))
    (ChordAlgebra.pull_mem_degreePart ℂ _)
  have h2 := asympEq_window hM hh hF hB hp hΛ hq hC hα hfar
  have h3 := hinv.map (ChordAlgebra.pull ℂ (edgePlace M.strand last π))
    (ChordAlgebra.pull_mem_degreePart ℂ _)
  refine (AsympEq.of_eventuallyEq ?_).trans ((h1.mul h2 (isTempered_pull _ hV)
    (isTempered_const _)).mul h3 ((isTempered_pull _ hV).mul (isTempered_const _))
      (isTempered_pull _ (hV.inverse hV0)))
  filter_upwards [hΛ, hdown] with ε hε hd
  rw [← wordSeries_mul_wordSeries, ← wordSeries_mul_wordSeries,
    wordSeries_slabCoeff hF hfs hε (by norm_num) (by norm_num) le_rfl
      (fun t ht hw => by linarith [ht.1, hw.2]) (fun t ht => alive_above_iff hM hF hfirst hε ht),
    wordSeries_slabCoeff hF hls hε (by norm_num) le_rfl (by norm_num)
      (fun t ht hw => by linarith [ht.2, hw.1]) (fun t ht => alive_below_iff hM hF hlast hε ht),
    hd, ← mul_assoc]
  rfl

include hM hh hF hB hp hΛ hq hC hα hfar hfirst hfs hlast hls hV hV0 hup hdown in
/-- **The term of a closed string picture** is up to a negligible family the closing of the model
of its middle. -/
theorem wMem_negligible_term_sub_model (H₀ : Fin m → ℝ)
    (hFH : ∀ u ∈ Λ, ∀ s, F.H s u = H₀ s)
    (hH : ∀ s s', s ≠ s' → H₀ s + 1 ≤ H₀ s' ∨ H₀ s' + 1 ≤ H₀ s) {C' α' : ℝ} (hC' : 0 ≤ C')
    (hα' : 0 < α')
    (hw : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a b, H₀ (slot a) + 1 ≤ H₀ (slot b) → ∀ s,
      ‖F.x a ε - F.x (partner a) ε‖ / 2 ≤
        C' * ε ^ α' * ‖legPos (fun j => F.x j ε) a s - F.x b ε‖) (d : ℕ) :
    WMem negligible fun ε => ((insertFamily M h π F δ).pic ε).term d -
      LinkInvariance.kappa ℂ ((insertFamily M h π F δ).pic ε)
        (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (M.c + m))) d
          (middleModel M π first last (V ε))) := by
  have hasy := asympEq_middle hM hh hF hB hp hΛ hq hC hα hfar hfirst hfs hlast hls hV hV0 hup
    hdown
  have hscale : ∀ (c : List (Fin (M.c + m) × Fin (M.c + m)) → ℂ) (e : ℕ),
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (M.c + m))) e
          (wordSeries (fun q => kzScalar • chordLetter (M.c + m) q) c) =
        kzScalar ^ e • GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (M.c + m))) e
          (wordSeries (chordLetter (M.c + m)) c) := fun c e => by
    rw [← dilate_wordSeries, component_dilate]
  have hkz : kzScalar ≠ 0 := by
    simp [kzScalar, Real.pi_ne_zero, Complex.I_ne_zero]
  have hscaled := hasy.isTempered (isTempered_middleModel hV hV0)
  have hmid : IsTempered (ChordAlgebra.degreePart ℂ (Fin (M.c + m))) fun ε =>
      wordSeries (chordLetter (M.c + m)) (convCoeff (slabCoeff M h π F δ ε 1 (1 / 6))
        (convCoeff (windowCoeff M h π F δ ε) (slabCoeff M h π F δ ε (-1 / 6) (-1)))) := by
    intro e
    have h1 := (hscaled e).const_smul ((kzScalar ^ e)⁻¹)
    simp only [hscale, inv_smul_smul₀ (pow_ne_zero e hkz)] at h1
    exact h1
  have h1 := wMem_negligible_term_sub_middle hM hh hF hB hΛ H₀ hFH hH hC' hα' hw hmid d
  set K : ChordAlgebra ℂ (Fin (M.c + m)) →ₗ[ℂ] ReducedSpace ℂ m :=
    LinkInvariance.kappa ℂ ((insertFamily M h π F δ).pic 0)
  intro ℓ
  refine mem_negligible_congr (negligible.add_mem (h1 ℓ) ((hasy d).linear K ℓ)) ?_
  refine Eventually.of_forall fun ε => ?_
  rw [Pi.add_apply, ← map_add]
  refine congrArg ℓ ?_
  show ((insertFamily M h π F δ).pic ε).term d - K _ =
    ((insertFamily M h π F δ).pic ε).term d - kzScalar ^ d • K _ + K _
  rw [map_sub, map_sub, hscale, map_smul]
  exact (sub_add_sub_cancel _ _ _).symm

end Closing

end Kontsevich

end
