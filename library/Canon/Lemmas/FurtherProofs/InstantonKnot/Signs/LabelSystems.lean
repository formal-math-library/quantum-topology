/-
Systems of signs from signs of the operators with given limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SignSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComparableClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EitherSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndDegrees
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GluedFields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LabelSigns

/-!
# Systems of signs

The signs of the operators with given limits at the ends of a four-manifold exist for all metrics
and multiply when operators over the cylinders are glued to the ends.  Gauge transformations keep
them.  So they orient the linearised equations at all connections and in all families.

## Main definitions

* `FurtherProofs.InstantonKnot.SliceDatum.AreNormalSigns`: signs over a cylinder in normal form.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.labelSign`: the factors.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_areLabelSigns`: signs of the operators
  with given limits.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isCoherent_signs`: **the orientations of the
  linearised equations are coherent.**
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.nonempty_signSystem`: **systems of signs
  exist.**
-/

open scoped Manifold ContDiff
open Set Function Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

section Hull

variable {ι E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace E] [CompleteSpace F] [CompleteSpace E₁]
  [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂] {l : Filter ι}
  {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {𝒟 : Set (E →L[ℝ] F)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)}
  {𝒟₂ 𝒟₂' : Set (E₂ →L[ℝ] F₂)} {σ : BorderFunction E F} {σ₁ : BorderFunction E₁ F₁}
  {σ₂ σ₂' : BorderFunction E₂ F₂} {χ : ℤ} (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂)
  (hχ : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (hσ : Orients 𝒟 σ) (hσ₁ : Orients 𝒟₁ σ₁)
  (h𝒟 : hull 𝒟 = 𝒟) (h𝒟₁ : hull 𝒟₁ = 𝒟₁) (h𝒟₂ : 𝒟₂ = 𝒟₂') (h₂ : σ₂ = σ₂')
  (hσ₂ : Orients (hull 𝒟₂') σ₂')

include h hχ hσ hσ₁ h𝒟 h𝒟₁ h𝒟₂ h₂ hσ₂

/-- Signs which multiply do so with all operators over the second piece. -/
private theorem multiplies_hull :
    IsGlueing l P 𝒟 𝒟₁ (hull 𝒟₂') ∧ Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ (hull 𝒟₂') σ₂' := by
  subst h𝒟₂ h₂
  have h1 := h.hull
  have h2 := h.multiplies_hull hχ (by rwa [h𝒟]) (by rwa [h𝒟₁]) hσ₂ (.refl _ _) (.refl _ _)
    (.refl _ _)
  rw [h𝒟, h𝒟₁] at h1 h2
  exact ⟨h1, h2⟩

/-- The same for the other order of the pieces. -/
private theorem multiplies_hull_swap {Q : ι → Pieces E F (E₂ × E₁) (F₂ × F₁)}
    (hQ : Q = fun i => (P i).swap) {a e : ZMod 2} (ha : HasParity 𝒟₁ a) (he : HasParity 𝒟₂' e) :
    IsGlueing l Q 𝒟 (hull 𝒟₂') 𝒟₁ ∧
      Multiplies l Q ((-1) ^ (a * e).val * χ) 𝒟 σ (hull 𝒟₂') σ₂' 𝒟₁ σ₁ := by
  subst hQ
  obtain ⟨h1, h2⟩ := multiplies_hull h hχ hσ hσ₁ h𝒟 h𝒟₁ h𝒟₂ h₂ hσ₂
  obtain ⟨e', he'⟩ := h1.second.exists_hasParity
  have h3 : e = e' := he.unique (fun _ _ _ hS i => he' (subset_hull 𝒟₂' hS) i) (h𝒟₂ ▸ h.second)
  exact ⟨h1.swap, h1.multiplies_swap hσ ha (h3 ▸ he') h2⟩

end Hull

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

open SliceDatum (Label ComplexTerm)

/-- The signs `σ` of the operators over the cylinder are in normal form, with the late limit in the
first place.  The limits have the degrees `d`. -/
structure SliceDatum.AreNormalSigns {N : SliceDatum J} {v : N.UnitForm} (d : Label v → ZMod 2)
    (σ : Label v → Label v → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)) : Prop where
  isNormalLine (h : (-1 : ℝ) * -1 = 1) : IsNormalLine atTop
    (fun a : Ioi (0 : ℝ) => N.cuts (-1) h a) (fun s t : Label v => N.lines (-1) s.term t.term)
    N.conjugateJets N.conjugateLp (range .inr)
    (fun _ _ => complexSigns v.jetStructure v.lpStructure) σ
  orients (s t : Label v) : Orients (hull (N.lines 1 s.term t.term)) (σ t s)
  hasParity (s t : Label v) : HasParity (N.lines 1 s.term t.term) (d s + d t)
  degree_eq (C C' : ComplexTerm v) : d (.inr C) = d (.inr C')

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- **The sign depends only on the metric** and the connection. -/
private theorem Family.sign_signs_eq (W : F.Ends N ε) {Z : Type*} [TopologicalSpace Z]
    {𝒟 : (∀ k, {B // (N k).term.IsCritical B}) → Z →
      Set (F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume)}
    {D : Z → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    {σ : (∀ k, {B // (N k).term.IsCritical B}) → Z →
      BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (h : AreGaugeSigns F.jetAction F.lpAction (fun B => {A : F.Field | A.1 ∈ W.near B}) D 𝒟 σ)
    {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] {P : Family F Λ}
    {P' : Family F Λ'} {f : Λ → Z} {f' : Λ' → Z} (hf : Continuous f) (hf' : Continuous f')
    (h𝒟 : ∀ l B (A : F.Field), A.1 ∈ W.near B → P.operator l A.1 ∈ 𝒟 B (f l))
    (h𝒟' : ∀ l B (A : F.Field), A.1 ∈ W.near B → P'.operator l A.1 ∈ 𝒟 B (f' l)) {l : Λ} {l' : Λ'}
    (hl : f l = f' l') (x : ∀ k, (N k).CriticalClass) {A : M → PropertyP.FormSpace}
    (hA : A ∈ W.withLimits x) {p q : ℕ} (S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)) :
    (P.signs W h hf h𝒟 x).sign ⟨(l, A), hA⟩ S = (P'.signs W h hf' h𝒟' x).sign ⟨(l', A), hA⟩ S := by
  by_cases hF : F.theory.IsField A
  · rw [P.sign_signs W h hf h𝒟 (z := ⟨(l, A), hA⟩) hF,
      P'.sign_signs W h hf' h𝒟' (z := ⟨(l', A), hA⟩) hF]
    exact congrArg (fun z => gaugeSign F.jetAction F.lpAction
      (fun B => {A : F.Field | A.1 ∈ W.near B}) σ ⟨A, hF⟩ z S) hl
  · have h1 : (P.signs W h hf h𝒟 x).sign ⟨(l, A), hA⟩ S = 0 := dif_neg hF
    have h2 : (P'.signs W h hf' h𝒟' x).sign ⟨(l', A), hA⟩ S = 0 := dif_neg hF
    rw [h1, h2]

section EndSign

variable {R : Type*} [LinearOrder R] {𝓛 : κ → Type*} (r : κ → R) {d : ∀ k, 𝓛 k → ZMod 2}
  {x y : ∀ k, 𝓛 k} {k : κ} {s t : 𝓛 k}

omit [Fintype κ] in
private theorem endSign_mul_self (a : (∀ k, 𝓛 k) → ZMod 2) :
    endSign ε r d a x k t * endSign ε r d a x k t = 1 := by
  rw [endSign, mul_mul_mul_comm, neg_one_pow_mul_self, mul_one]
  split_ifs
  · exact neg_one_pow_mul_self _
  · exact one_mul 1

private theorem endSign_congr {c : ZMod 2} (hx : ∀ k, d k (x k) = d k (y k)) (hs : d k s = d k t) :
    endSign ε r d (fun x => c + ∑ k, d k (x k)) x k s =
      endSign ε r d (fun x => c + ∑ k, d k (x k)) y k t := by
  simp only [endSign, hx, hs]

omit [Fintype κ] in
private theorem endSign_eq_one (a : (∀ k, 𝓛 k) → ZMod 2) (h : d k (x k) = d k t) :
    endSign ε r d a x k t = 1 := by
  simp [endSign, h, CharTwo.add_self_eq_zero]

end EndSign

namespace QuaternionBundle.Ends

variable [DecidableEq κ] (W : F.Ends N ε) {v : ∀ k, (N k).UnitForm} {d : ∀ k, Label (v k) → ZMod 2}
  {σ₀ : ∀ k, Label (v k) → Label (v k) → BorderFunction (N k).bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)} {r : κ → ℕ} {c : ZMod 2}
  {σ : (∀ k, Label (v k)) → T.Metric →
    BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
  (hN : ∀ k, (N k).term.IsRegular)

/-- The factors of the signs of operators with given limits: the ends have the order `r`, the limits
have the degrees `d`. -/
abbrev labelSign (ε : κ → ℝ) (r : κ → ℕ) (d : ∀ k, Label (v k) → ZMod 2) (c : ZMod 2) :
    (∀ k, Label (v k)) → ∀ k, Label (v k) → ℤ :=
  endSign ε (fun k => OrderDual.toDual (r k)) d fun x => c + ∑ k, d k (x k)

section Factor

variable {d' : ∀ k, (N k).CriticalClass → ZMod 2} (hd : ∀ k B, d k (.inl B) = d' k ⟦B⟧) {k : κ}
  (B : ∀ k, {B // (N k).term.IsCritical B}) (C : {B // (N k).term.IsCritical B})

include hd

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [DecidableEq κ] in
private theorem labelSign_incoming (hk : ε k = -1) :
    labelSign ε r d c (fun k => .inl (B k)) k (.inl C) =
      W.changeSign r d' (fun j => ⟦B j⟧) k ⟦C⟧ := by
  rw [labelSign, endSign, if_neg (by rw [hk]; norm_num), one_mul, changeSign]
  simp only [hd]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [DecidableEq κ] in
private theorem labelSign_outgoing (hk : ε k = 1) :
    (-1) ^ ((c + ∑ j, d j (.inl (B j))) * (d k (.inl (B k)) + d k (.inl C))).val *
      labelSign ε r d c (fun k => .inl (B k)) k (.inl C) =
        W.changeSign r d' (fun j => ⟦B j⟧) k ⟦C⟧ := by
  rw [labelSign, endSign, if_pos hk, mul_comm (c + _), ← mul_assoc, neg_one_pow_mul_self, one_mul,
    changeSign]
  simp only [hd]
  rfl

end Factor

omit [Fintype κ] [DecidableEq κ] in
private theorem piecesSwap_eq (k : κ) : W.piecesSwap k = fun r => (W.pieces k r).swap :=
  funext fun r => W.isEndSystem.piecesSwap_eq _ _ _ r

omit [Fintype κ] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
private theorem inl_update (B : ∀ k, {B // (N k).term.IsCritical B}) (k : κ)
    (C : {B // (N k).term.IsCritical B}) :
    (fun j => (.inl (update B k C j) : Label (v j))) = update (fun j => .inl (B j)) k (.inl C) :=
  funext fun j => apply_update (fun j B => (.inl B : Label (v j))) B k C j

variable (hσ₀ : ∀ k, (N k).AreNormalSigns (d k) (σ₀ k))

include hN

private theorem isGlueing_pieces (x : ∀ k, Label (v k)) (k : κ) (t : Label (v k)) (G : T.Metric) :
    IsGlueing atTop (W.pieces k) (W.labelClass (update x k t) G) (W.labelClass x G)
      ((N k).lines (ε k) (x k).term t.term) :=
  ((W.hasEnds_isMoving hN).1 G).isGlueing x k t

include hσ₀

/-- **Signs which multiply exist.** -/
theorem exists_areLabelSigns (hr : ∀ j k, ε j = ε k → r j = r k → j = k) :
    ∃ c σ, (∀ x G, InstantonKnot.HasParity (W.labelClass x G) (c + ∑ k, d k (x k))) ∧
      W.AreLabelSigns (fun k => endSigns (ε k) (σ₀ k)) (labelSign ε r d c) σ := by
  have hε := W.sign_mul_self
  have h (k : κ) := (hσ₀ k).isNormalLine (by norm_num)
  have hd (k : κ) := SliceDatum.degree_smul (hN k) (hσ₀ k).hasParity (hσ₀ k).degree_eq
  obtain ⟨h1, h2⟩ := W.hasEnds_isMoving (v := v) hN
  refine (HasEnds.exists_orientsMoving_endSign (r := fun k => OrderDual.toDual (r k)) h1 h2
    (σ₀ := fun k => endSigns (ε k) (σ₀ k)) (fun k => SliceDatum.orients_endSigns (hε k) (h k))
    (fun k r s t => (Eventually.of_forall fun a : Ioi (0 : ℝ) => SliceDatum.multiplies_endSigns
      (hN k) (hε k) (hσ₀ k).hasParity (h k) a r s t).frequently)
    (fun k => SliceDatum.hasParity_lines (hε k) (hσ₀ k).hasParity) hε hr).imp fun c hc =>
      hc.2.imp fun σ hσ => ⟨hc.1, ?_⟩
  exact {
    orients := fun k => SliceDatum.orients_endSigns (hε k) (h k)
    isMultiple_smul := fun k => SliceDatum.isMultiple_endSigns (hε k) (h k)
    isMultiple_complexSigns := fun k => SliceDatum.endSigns_eq_complexSigns (hε k) (h k)
    mul_self := fun _ _ _ => endSign_mul_self ..
    smul := fun g x k t => endSign_congr _ (fun k => hd k _ _) (hd k _ _)
    eq_one := fun C k t => endSign_eq_one _ _ ((hσ₀ k).degree_eq _ _)
    orientsMoving := hσ.1
    multiplies := hσ.2 }

variable {W} (h : W.AreLabelSigns (fun k => endSigns (ε k) (σ₀ k)) (labelSign ε r d c) σ)

section Multiplies

variable {x y : ∀ k, Label (v k)} {k : κ} {t : Label (v k)} (hy : y = update x k t) (G : T.Metric)

include h hy

private theorem multiplies_incoming (hk : ε k = -1) {χ : ℤ} (hχ : labelSign ε r d c x k t = χ) :
    IsGlueing atTop (W.pieces k) (W.labelClass y G) (W.labelClass x G)
        (hull ((N k).lines 1 t.term (x k).term)) ∧
      Multiplies atTop (W.pieces k) χ (W.labelClass y G) (σ y G) (W.labelClass x G) (σ x G)
        (hull ((N k).lines 1 t.term (x k).term)) (σ₀ k (x k) t) := by
  subst hy hχ
  exact multiplies_hull (W.isGlueing_pieces hN x k t G) (h.multiplies x k t G)
    ((h.orientsMoving _).orients G) ((h.orientsMoving _).orients G) W.hull_labelClass
    W.hull_labelClass ((congrArg (fun e => (N k).lines e _ _) hk).trans SliceDatum.lines_neg)
    ((congrArg (fun e => endSigns e (σ₀ k) _ _) hk).trans (endSigns_neg_one _ _))
    ((hσ₀ k).orients t (x k))

private theorem multiplies_outgoing (hk : ε k = 1) {a : ZMod 2}
    (ha : InstantonKnot.HasParity (W.labelClass x G) a) {χ : ℤ}
    (hχ : (-1) ^ (a * (d k (x k) + d k t)).val * labelSign ε r d c x k t = χ) :
    IsGlueing atTop (W.piecesSwap k) (W.labelClass y G) (hull ((N k).lines 1 (x k).term t.term))
        (W.labelClass x G) ∧
      Multiplies atTop (W.piecesSwap k) χ (W.labelClass y G) (σ y G)
        (hull ((N k).lines 1 (x k).term t.term)) (σ₀ k t (x k)) (W.labelClass x G) (σ x G) := by
  subst hy hχ
  exact multiplies_hull_swap (W.isGlueing_pieces hN x k t G) (h.multiplies x k t G)
    ((h.orientsMoving _).orients G) ((h.orientsMoving _).orients G) W.hull_labelClass
    W.hull_labelClass (congrArg (fun e => (N k).lines e _ _) hk)
    ((congrArg (fun e => endSigns e (σ₀ k) _ _) hk).trans (endSigns_one _ _))
    ((hσ₀ k).orients (x k) t) (W.piecesSwap_eq k) ha ((hσ₀ k).hasParity (x k) t)

end Multiplies

variable {d' : ∀ k, (N k).CriticalClass → ZMod 2} (hd : ∀ k B, d k (.inl B) = d' k ⟦B⟧)
  {o₀ : ∀ k, (N k).Signs} (ho₀ : ∀ k (x : ∀ j, {B // (Sum.elim (fun _ : Fin 1 => N k)
    (fun _ : Fin 1 => N k) j).term.IsCritical B}),
  (((N k).cylinder.nearSigns (o₀ k) univ x).comap (continuous_subtype_val
    (p := fun y => (N k).bundle.cylinder.theory.IsField y.1.2))).IsGivenBy
      (fun _ => hull ((N k).lines 1 ((N k).term.limitTerm (x (.inl 0)).2.1)
        ((N k).term.limitTerm (x (.inr 0)).2.1)))
      fun _ => σ₀ k (.inl (x (.inr 0))) (.inl (x (.inl 0))))

include hd ho₀

/-- **Coherent orientations** from signs of the operators with given limits. -/
theorem isCoherent_signs
    (hc : ∀ x G, InstantonKnot.HasParity (W.labelClass x G) (c + ∑ k, d k (x k))) {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ}
    (hP : P.IsCylindrical W) :
    W.IsCoherent r d' o₀ P (P.signs W (h.areGaugeSigns hN) hP.continuous_metricAt fun _ _ A hA =>
      hP.operator_mem_labelClass A.2 hA) := by
  obtain rfl : ‹DecidableEq κ› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  exact P.isCoherent_signs W (h.areGaugeSigns hN) hP.continuous_metricAt
    (fun _ _ A hA => hP.operator_mem_labelClass A.2 hA)
    (𝒟₀ := fun k B C => hull ((N k).lines 1 ((N k).term.limitTerm B.2.1)
      ((N k).term.limitTerm C.2.1))) (σ₀ := fun k B C => σ₀ k (.inl C) (.inl B)) ho₀
    (fun hk B C G => multiplies_incoming hN hσ₀ h (inl_update B _ C) G hk
      (W.labelSign_incoming hd B C hk))
    fun hk B C G => multiplies_outgoing hN hσ₀ h (inl_update B _ C) G hk (hc _ G)
      (W.labelSign_outgoing hd B C hk)

/-- **Systems of signs exist.** -/
theorem nonempty_signSystem (hr : ∀ j k, ε j = ε k → r j = r k → j = k) (Q : Perturbation F) :
    Nonempty (W.SignSystem Q r d' o₀) := by
  obtain ⟨c, σ, hc, h⟩ := W.exists_areLabelSigns hN hσ₀ hr
  exact ⟨{
    signs := fun {Λ _ _ _ P} hP => P.signs W (h.areGaugeSigns hN) hP.continuous_metricAt
      fun _ _ A hA => hP.operator_mem_labelClass A.2 hA
    isCoherent := fun {Λ _ _ _ P} hP => isCoherent_signs hN hσ₀ h hd ho₀ hc hP.toIsCylindrical
    sign_eq := fun hP hP' => fun h' x => fun hA => fun S =>
      Family.sign_signs_eq W (h.areGaugeSigns hN) _ _ _ _
        ((MetricFrame.Metric.mk.injEq ..).mpr h'.1) x hA S }⟩

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
