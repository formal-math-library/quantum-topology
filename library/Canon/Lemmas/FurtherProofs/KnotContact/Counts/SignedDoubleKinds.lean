/-
The rigid discs of links and of cobordisms with two positive punctures as signed marked discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DoubleSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.RealisedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RigidDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.UpperDiscs

/-!
# Signed marked discs with two positive punctures

The rigid discs with two positive punctures of a link, those of a cobordism and those of its upper
data are marked discs of each setting in which they are realised.  Their signs are those of the
marked discs.

## Main definition

* `KnotContact.DiscKind.IsSignedDouble`: kinds whose rigid discs are signed marked discs.

## Main results

* `KnotContact.CountData.IsGenericProduct.isSignedDouble`,
  `KnotContact.Cobordism.IsGenericProduct.isSignedDouble`,
  `KnotContact.Cobordism.IsGenericProduct.isSignedDouble_upper`
-/

open Set

noncomputable section

namespace KnotContact

open Compactness Gluing

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {X Y ι : Type}
  {M : CountData K p (LinkChord K p)} {cocap : LinkChord K p → EndOperator}
  {S : LinkCoordinates K p} {𝒯 : Set Target} {T : Target} {R : ℝ} {V : Cylinders ι}
  {F : ι → S.FramedChord} {flip : ι → ι} {N : Phase → Phase} {x : LinkChord K p → ι}

/-- The rigid discs of a kind with two positive punctures, carried over by `back`, are marked discs
of a setting.  Their signs are those of the marked discs for the operators `cap` at infinity, `cap'`
at the negative punctures and `cocap` at the second positive one. -/
def DiscKind.IsSignedDouble (𝒟 : DiscKind (X × X) Y) (second : 𝒟.Disc → ℝ)
    (back : HalfMap → HalfMap) (K : SpaceKnot) (p : Space) (𝒯 : Set Target) (T : Target)
    (L : Set Phase) (R : ℝ) (V : Cylinders ι) (flip : ι → ι) (N : Phase → Phase) (x : X → ι)
    (y : Y → ι) (F : FramedTarget) (n : ℕ) (r : X → Vec) (cap cocap : X → EndOperator)
    (cap' : Y → EndOperator) : Prop :=
  ∀ d σ, 𝒟.IsRigid d → 𝒟.HasSign d σ → ∃ D : MarkedDisc (𝒟.arity d + 1) n,
    IsMarkedDouble second back K p 𝒯 T L R V flip N x y d D ∧
      D.IsSigned F (r (𝒟.top d).1) (cap (𝒟.top d).1) (Fin.snoc (α := fun _ => EndOperator)
        (fun i => cap' (𝒟.chord d i)) (cocap (𝒟.top d).2)) σ

/-- The punctures of a rigid disc with two positive punctures and its operators, with those of the
second positive puncture last. -/
private theorem CountData.IsGenericProduct.snoc_of (h : M.IsGenericProduct cocap J)
    {d : (M.productKind cocap J).Disc} (hd : (M.productKind cocap J).IsRigid d)
    {P : ∀ k, (Fin k → ℝ) → (Fin k → EndOperator) → Prop}
    (hP : d.1.dimension = 1 → IsCapping J d.1.top (M.cap d.1.top) →
      (∀ i, bif d.1.isPositive i then IsCocapping J (d.1.chord i) (d.1.insertedAt M.cap cocap i)
        else IsCapping J (d.1.chord i) (d.1.insertedAt M.cap cocap i)) →
      P d.1.arity d.1.puncture (d.1.insertedAt M.cap cocap)) :
    P _ (Fin.snoc ((M.productKind cocap J).puncture d) (secondPuncture d))
      (Fin.snoc (α := fun _ => EndOperator) (fun i => M.cap ((M.productKind cocap J).chord d i))
        (cocap ((M.productKind cocap J).top d).2)) := by
  obtain ⟨D, n, ⟨a, c⟩, hn, ⟨_, ha, _⟩, hl, hc⟩ := d
  obtain ⟨k, b, hb, s, u, top, e, h0, h1, h2, h3, h4, h5, h6, h7⟩ := D
  dsimp only at hn hl hc ha
  subst hn
  simp only [Fin.cast_eq_self] at hl hc
  have hcap : ∀ c, IsCapping J c (M.cap c) := by simpa only [h.chord_eq] using h.isCapping
  have hdeg : (top.degree + a.degree : ℤ) = ∑ i, ((c i).degree : ℤ) + 1 := by exact_mod_cast hd
  have hE : (Fin.snoc (α := fun _ => EndOperator) (fun i => M.cap (c i)) (cocap a) :
      Fin (n + 1) → EndOperator) = fun i => bif s i then cocap (e i) else M.cap (e i) := by
    refine funext (Fin.lastCases ?_ fun i => ?_)
    · simp [hl]
    · simp [hc]
  have hb' : (Fin.snoc (fun i => b i.castSucc) (b (Fin.last n)) : Fin (n + 1) → ℝ) = b :=
    Fin.snoc_init_self b
  change P (n + 1) (Fin.snoc (fun i => b i.castSucc) (b (Fin.last n))) (Fin.snoc
    (α := fun _ => EndOperator) (fun i => M.cap (c i)) (cocap a))
  rw [hb', hE]
  refine hP ?_ (hcap _) ?_
  · simp only [LinkDisc.dimension, Fin.sum_univ_castSucc, hl, hc, Bool.false_eq_true, if_false,
      if_true, Finset.sum_neg_distrib]
    linarith
  · refine Fin.lastCases ?_ fun i => ?_
    · simpa [LinkDisc.insertedAt, hl] using (h.isCocapping a ha).1
    · simpa [LinkDisc.insertedAt, hc] using hcap (c i)

/-- **Rigid discs of a link with two positive punctures are signed marked discs** of any setting in
which they are realised. -/
theorem CountData.IsGenericProduct.isSignedDouble (h : M.IsGenericProduct cocap J)
    (hr : (M.productKind cocap J).IsRealisedDouble secondPuncture id T
      (conormalCone K ∪ fibreCone p) R V F flip x x)
    (hN : IsRetraction (conormalCone K ∪ fibreCone p) N) (hT : T ∈ 𝒯)
    (hTJ : EqOn T.acs J punctured) :
    (M.productKind cocap J).IsSignedDouble secondPuncture id K p 𝒯 T
      (conormalCone K ∪ fibreCone p) R V flip N x x (linkTarget K p J) 3
      (fun c => (M.chord c).radial J) M.cap cocap M.cap := by
  intro d σ hd hσ
  obtain ⟨D, hDT, hDp, hDm, hDc, hDr, hDs⟩ := h.snoc_of hd (P := fun k b E =>
    ∃ D : MarkedDisc k 3, D.target = T ∧ D.point = b ∧ D.map = d.1.toFun ∧
      ContinuousOn D.map (puncturedHalf D.point) ∧
      D.IsRegular 𝒯 (conormalCone K ∪ fibreCone p) N ∧
        D.IsSigned (linkTarget K p J) (d.1.top.radial J) (M.cap d.1.top) E σ)
    fun hdim htop hE => by
      obtain ⟨D, h1, h2, h3, h4, h5⟩ := d.1.exists_isSigned h.isAdmissible
        h.hasMorseLinkChords (h.isRegular_product d) hdim htop hE hσ hN hT hTJ
      exact ⟨D, h1, h2, h3, h3 ▸ h2 ▸ d.1.contDiffOn.continuousOn, h4, h5⟩
  refine ⟨D, hr.isMarked hDT hDp (fun z => (congrFun hDm z).symm) hDc hDr (.inr ⟨rfl, rfl⟩), ?_⟩
  beta_reduce
  rwa [h.chord_eq]

namespace Cobordism.IsGenericProduct

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {M₁ : CountData K₁ p₁ (LinkChord K₁ p₁)}
  {M₀ : CountData K₀ p₀ (LinkChord K₀ p₀)}
  {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord}
  {cocap₁ : LinkChord K₁ p₁ → EndOperator} {cocap₀ : LinkChord K₀ p₀ → EndOperator}
  {S : LinkCoordinates K₀ p₀} {F : ι → S.FramedChord} {x : LinkChord K₁ p₁ → ι}
  {y : LinkChord K₀ p₀ → ι}

/-- **Rigid discs of the upper link with two positive punctures**, carried back to a cobordism, are
signed marked discs. -/
theorem isSignedDouble_upper (h : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀)
    (hr : (M₁.productKind cocap₁ J₁).IsRealisedDouble KnotContact.secondPuncture C.back T
      (conormalCone K₀ ∪ fibreCone p₀) R V F flip x x)
    (hN : IsRetraction (conormalCone K₀ ∪ fibreCone p₀) N) (hT : T ∈ 𝒯)
    (hTJ : EqOn T.acs (pullBack (cotangentLift C.map) J₁) punctured) :
    (M₁.productKind cocap₁ J₁).IsSignedDouble KnotContact.secondPuncture C.back K₀ p₀ 𝒯 T
      (conormalCone K₀ ∪ fibreCone p₀) R V flip N x x
      ((linkTarget K₁ p₁ J₁).pullBack (cotangentLift C.map)) 3 (fun c => (M₁.chord c).radial J₁)
      M₁.cap cocap₁ M₁.cap := by
  intro d σ hd hσ
  obtain ⟨D, hDT, hDp, hDm, hDc, hDr, hDs⟩ := h.upper_product.snoc_of hd (P := fun k b E =>
    ∃ D : MarkedDisc k 3, D.target = T ∧ D.point = b ∧
      (∀ z, D.map z = cotangentLift C.map.symm (d.1.toFun z)) ∧
      ContinuousOn D.map (puncturedHalf D.point) ∧
      D.IsRegular 𝒯 (conormalCone K₀ ∪ fibreCone p₀) N ∧
        D.IsSigned ((linkTarget K₁ p₁ J₁).pullBack (cotangentLift C.map)) (d.1.top.radial J₁)
          (M₁.cap d.1.top) E σ)
    fun hdim htop hE => by
      obtain ⟨D, h1, h2, h3, h4, h5⟩ := C.exists_isSigned_upper d.1
        h.upper.hasMorseLinkChords (h.upper_product.isRegular_product d) hdim htop hE hσ hN
          hT hTJ
      refine ⟨D, h1, h2, h3, ?_, h4, h5⟩
      rw [h2]
      exact ((contDiff_cotangentLift C.map.symm).continuous.comp_continuousOn
        d.1.contDiffOn.continuousOn).congr fun z _ => h3 z
  refine ⟨D, hr.isMarked hDT hDp (fun z => (hDm z).symm) hDc hDr (.inr ⟨rfl, rfl⟩), ?_⟩
  beta_reduce
  rwa [h.upper_product.chord_eq]

/-- **Rigid discs of a cobordism with two positive punctures are signed marked discs** of any
setting in which they are realised. -/
theorem isSignedDouble (h : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀)
    (hr : (C.countProductKind M₁ M₀ τ cocap₁).IsRealisedDouble secondPuncture id T
      (conormalCone K₀ ∪ fibreCone p₀) R V F flip x y)
    (hN : IsRetraction (conormalCone K₀ ∪ fibreCone p₀) N) (hT : T ∈ 𝒯)
    (hTC : EqOn T.acs C.acs punctured) :
    (C.countProductKind M₁ M₀ τ cocap₁).IsSignedDouble secondPuncture id K₀ p₀ 𝒯 T
      (conormalCone K₀ ∪ fibreCone p₀) R V flip N x y C.target 2 (fun c => (M₁.chord c).radial J₁)
      M₁.cap cocap₁ M₀.cap := by
  intro d σ hd hσ
  have hreg := h.isRegular_product d
  have key {D : MarkedDisc _ 2} := hr.isMarked (𝒯 := 𝒯) (N := N) (d := d) (D := D)
  obtain ⟨⟨k, b, u, top, e, hu⟩, n, ⟨a, c⟩, hn, ⟨_, ha, _⟩, hl, hc⟩ := d
  dsimp only at hn hl hc ha
  subst hn
  simp only [Fin.cast_eq_self] at hl hc
  have hcap₁ : ∀ c, IsCapping J₁ c (M₁.cap c) := by
    simpa only [h.upper_product.chord_eq] using h.upper.isCapping
  have hcap₀ : ∀ c, IsCapping J₀ c (M₀.cap c) := by
    simpa only [h.lower_product.chord_eq] using h.lower.isCapping
  have hdeg : (top.degree + a.degree : ℤ) = ∑ i, ((c i).degree : ℤ) := by exact_mod_cast hd
  set D₀ : C.Disc := ⟨n + 1, b, u, top, e, hu⟩
  have hE : (fun i => (D₀.chord i).elim M₀.cap cocap₁) = (Fin.snoc (α := fun _ => EndOperator)
      (fun i => M₀.cap (c i)) (cocap₁ a) : Fin (n + 1) → EndOperator) := by
    refine funext (Fin.lastCases ?_ fun i => ?_)
    · simp [D₀, hl]
    · simp [D₀, hc]
  obtain ⟨D, hDT, hDp, hDm, hDr, hDs⟩ := D₀.exists_isSigned h.isShort h.lower.isAdmissible
    h.upper.isAdmissible h.lower.hasMorseLinkChords h.upper.hasMorseLinkChords hreg
    (by
      simp only [D₀, Fin.sum_univ_castSucc, hl, hc, Sum.elim_inl, Sum.elim_inr,
        Finset.sum_neg_distrib]
      linarith) (hcap₁ top) (fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [D₀, hl] using (h.upper_product.isCocapping a ha).1
      · simpa [D₀, hc] using hcap₀ (c i)) hσ hN hT hTC
  rw [hE] at hDs
  refine ⟨D, key hDT (hDp.trans (Fin.snoc_init_self b).symm) (fun z => (congrFun hDm z).symm) ?_ hDr
    (.inl ⟨rfl, rfl⟩), ?_⟩
  · rw [hDm, hDp]
    exact hu.contDiffOn.continuousOn
  · beta_reduce
    rwa [h.upper_product.chord_eq]

end Cobordism.IsGenericProduct

end KnotContact

end
