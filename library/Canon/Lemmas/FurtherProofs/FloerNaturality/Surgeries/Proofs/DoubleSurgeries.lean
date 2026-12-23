/-
Two surgeries of pairs of handlebodies in a row.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ComposedRights
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.TorsionComposites

/-!
# Two surgeries in a row

Let two surgeries change the second handlebody of a pair, with torsion Chern classes, such that each
circle of the second system belongs to the first or to the third one.  When the product of the top
generators is a top generator, the composite of the two morphisms is the morphism of one surgery.

## Main results

* `FurtherProofs.FloerNaturality.haveComposites_of_isSurgery`: the triangle maps;
* `FurtherProofs.FloerNaturality.upperSurgeryHom_comp_upperSurgeryHom`: the morphisms.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Bruschlinsky FloerTheory.AbsoluteGrading FurtherProofs.InvolutiveCobordism
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface}

section Multi

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  (hk : D.k = 1) (hd : F.IsReadOn (D.w m) d) {V X Y Z : Body F} {g : ℕ}
  {x y z : Fin g → SimpleClosedCurve (𝓡 2) F} (h : IsDoubleExchangeSystem Z X Y Z x y z)
  {i j l o : Fin N} (hX : X.IsReadBy d (D.curve j)) (hY : Y.IsReadBy d (D.curve l))
  (hZ : Z.IsReadBy d (D.curve o))
include hd h hX hY hZ

/-- **The rational windings of three exchanged handlebodies**: those of the second one come from the
two others, and what these have in common belongs to all three. -/
theorem IsDoubleExchangeSystem.familySpan_le :
    (InvolutiveCobordism.familySpan hk m l ≤
      InvolutiveCobordism.familySpan hk m j ⊓ InvolutiveCobordism.familySpan hk m l ⊔
        InvolutiveCobordism.familySpan hk m l ⊓ InvolutiveCobordism.familySpan hk m o) ∧
    InvolutiveCobordism.familySpan hk m j ⊓ InvolutiveCobordism.familySpan hk m o ≤
      InvolutiveCobordism.familySpan hk m l := by
  have := D.isOfType.compactSpace
  obtain rfl : g = D.d := by
    have := h.fst.left.isOfType.genus_unique (D.isOfType.of_homeomorph d.toHomeomorph)
    have := D.d_add_one
    omega
  have hspan := h.hasDoubleExchangeSpan hd hZ hX hY hZ (D.curve_isSmoothEmbedding o)
    (D.curve_isSmoothEmbedding j) (D.curve_isSmoothEmbedding l) (D.curve_isSmoothEmbedding o)
  have hS : _root_.Surface.IsOfType D.Surface D.d 0 0 :=
    (by have := D.d_add_one; omega : D.genus = D.d) ▸ D.isOfType
  refine ⟨systemSpan_le _ fun L hL => ?_, systemSpan_inf_le _ hS _ fun L hL =>
    rationalClass_mem_systemSpan _ (hspan.ends hL)⟩
  obtain ⟨L₁, h₁, L₂, h₂, rfl⟩ := Submodule.mem_sup.1 (hspan.middle hL)
  rw [map_add]
  exact Submodule.add_mem_sup ⟨rationalClass_mem_systemSpan _ h₁.2,
    rationalClass_mem_systemSpan _ h₁.1⟩ ⟨rationalClass_mem_systemSpan _ h₂.1,
      rationalClass_mem_systemSpan _ h₂.2⟩

variable {hjl : j ≠ l} {hlo : l ≠ o} {hjo : j ≠ o} (hadm : D.IsAdmissible)
include hk hadm

/-- The product of torsion generators of three exchanged handlebodies. -/
theorem IsDoubleExchangeSystem.isProductSetting (hjl : j ≠ l) (hlo : l ≠ o) (hjo : j ≠ o) :
    IsProductSetting D m .minus .minus .minus (torsionGenerators D m j l)
      (torsionGenerators D m l o) (torsionGenerators D m j o) :=
  isProductSetting_of_pairRelations hk m hjl hlo hjo
    (.of_middle (h.familySpan_le hk hd hX hY hZ).1) hadm (isClassClosed_torsionGenerators m _)
    (isClassClosed_torsionGenerators m _) (isClassClosed_torsionGenerators m _) subset_rfl
    subset_rfl subset_rfl .minus .minus .minus

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Products of top generators** of three exchanged handlebodies that are top generators. -/
theorem IsDoubleExchangeSystem.hasTopImage {Δ : MultiAnalyticData D}
    (ht : HasTopProduct Δ m hjl hlo hjo) : HasTopImage Δ m hjl hlo hjo :=
  ht.hasTopImage (h.isProductSetting hk hd hX hY hZ hadm hjl hlo hjo) fun _ hy _ hz _ ⟨ψ⟩ =>
    mem_torsionGenerators_last hk hjl hlo hjo hy hz ψ (h.familySpan_le hk hd hX hY hZ).2

variable {hij : i ≠ j} {hil : i ≠ l} {hio : i ≠ o}

/-- **Triangle maps of two surgeries in a row** compose when the product of the top generators is a
top generator. -/
theorem haveComposites_of_isSurgery (hV : V.IsReadBy d (D.curve i)) (h₁ : IsSurgery V X Y)
    (h₂ : IsSurgery V Y Z) (h₃ : IsSurgery V X Z) {f : Flavour} {S : MarkedSurface D.Surface}
    {Δ : MultiAnalyticData D} (hunit : HasTopImage (markedMultiData S Δ) m hjl hlo hjo) :
    HaveComposites hij hil hio hjl hlo hjo m f (torsionGenerators D m i j)
      (torsionGenerators D m i l) (torsionGenerators D m i o) S Δ := by
  have hs := h.familySpan_le (D := markedMulti D S) hk (hd.marked S) (hX.marked S) (hY.marked S)
    (hZ.marked S)
  intro P R W
  rw [image_markedPoint_torsionGenerators m hij S, image_markedPoint_torsionGenerators m hil S,
    image_markedPoint_torsionGenerators m hio S]
  intro φ φ' φ'' hP hR hW hφ hφ' hφ''
  exact comp_upper_of_torsion (D := markedMulti D S) hk
    (h₃.hasPairRelations _ (hV.marked S) (hX.marked S) (hZ.marked S)) hs.1 hs.2
    (isAdmissible_marked hadm S)
    (h₁.hasPairRelations _ (hV.marked S) (hX.marked S) (hY.marked S))
    (h₂.hasPairRelations _ (hV.marked S) (hY.marked S) (hZ.marked S)) hunit hP hR hW hφ hφ' hφ''

end Multi

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {m : Fin E.k} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
include hk hd

/-- **Admissible families with a product of top generators** for three upper handlebodies. -/
theorem HasTopTriple.exists_isAdmissibleFamily {X Y Z : Body F} (ht : HasTopTriple E m d X Y Z)
    {g : ℕ} {x y z : Fin g → SimpleClosedCurve (𝓡 2) F}
    (h : IsDoubleExchangeSystem Z X Y Z x y z) {β : Fin 4 → CircleFamily E}
    (hβ : ∀ i, MOV.IsSystem {E.w m} (β i)) (hX : X.IsReadBy d (β 1)) (hY : Y.IsReadBy d (β 2))
    (hZ : Z.IsReadBy d (β 3)) :
    ∃ (a b b' b'' : CircleFamily E) (h : IsAdmissibleFamily m β ![a, b, b', b''] id)
      (S : MarkedSurface E.Surface), ∀ Δ : MultiAnalyticData h.choose.multi,
        HasTopImage (markedMultiData S Δ) m (show (1 : Fin 4) ≠ 2 by decide)
          (show (2 : Fin 4) ≠ 3 by decide) (show (1 : Fin 4) ≠ 3 by decide) := by
  obtain ⟨c, hc, i, j, l, hij, hjl, hil, hadm, hX', hY', hZ', S, _, _, _, Δ', hprod⟩ := ht
  obtain ⟨Δ, rfl⟩ := exists_markedMultiData_eq (M := hc.multi) S Δ'
  let σ : Fin 3 → Fin 4 := fun a => if a = i then 1 else if a = j then 2 else 3
  have hσi : σ i = 1 := if_pos rfl
  have hσj : σ j = 2 := (if_neg hij.symm).trans (if_pos rfl)
  have hσl : σ l = 3 := (if_neg hil.symm).trans (if_neg hjl.symm)
  have hcov : ∀ a, a = i ∨ a = j ∨ a = l := fun a => by omega
  have hsm := fun a => (hc.isDiagramFamily a).isSmoothEmbedding
  have hg : IsAdmissibleFamily m β c σ := ⟨hc, hadm, fun a => by
    obtain rfl | rfl | rfl := hcov a
    exacts [hσi ▸ hX.areEquivalentFamilies hX' hd (hβ _).isSmoothEmbedding (hsm _),
      hσj ▸ hY.areEquivalentFamilies hY' hd (hβ _).isSmoothEmbedding (hsm _),
      hσl ▸ hZ.areEquivalentFamilies hZ' hd (hβ _).isSmoothEmbedding (hsm _)]⟩
  obtain ⟨b, hb, -⟩ := hg.exists_common hg hk (hβ 0)
  have hs := Fin.castSucc_injective 3
  have h' : IsAdmissibleFamily m β ![b, c i, c j, c l] ![0, 1, 2, 3] := by
    have h := hb.comp hk (e := ![Fin.last 3, i.castSucc, j.castSucc, l.castSucc])
      (injective_vec₄ i.castSucc_ne_last.symm (hs.ne hij) j.castSucc_ne_last.symm
        l.castSucc_ne_last.symm (hs.ne hil) (hs.ne hjl)) (by norm_num)
    convert h using 1 <;> funext a <;> fin_cases a <;> simp [Fin.snoc, hσi, hσj, hσl]
  obtain ⟨hq, hq', hq''⟩ := h'
  have hadm' := isAdmissible_marked hadm S
  refine ⟨b, c i, c j, c l, ⟨hq, hq', fun a => ?_⟩, S, hasTopImage_cons hc
    (h.hasTopImage (D := markedMulti hc.multi S) hk (hd.marked (D := hc.multi) S)
      (hX'.marked (D := hc.multi) S) (hY'.marked (D := hc.multi) S) (hZ'.marked (D := hc.multi) S)
        hadm' hprod)
    (h.isProductSetting (D := markedMulti hc.multi S) hk (hd.marked (D := hc.multi) S)
      (hX'.marked (D := hc.multi) S) (hY'.marked (D := hc.multi) S) (hZ'.marked (D := hc.multi) S)
        hadm' hij hjl hil) hq⟩
  have := hq'' a
  fin_cases a <;> exact this

/-- **Two surgeries of pairs in a row** are one surgery, when the product of the top generators is a
top generator. -/
theorem upperSurgeryHom_comp_upperSurgeryHom {P Q R : BodyPair F} (hPQ : P.IsUpperSurgery Q)
    (hQR : Q.IsUpperSurgery R) (hPR : P.IsUpperSurgery R) {g : ℕ}
    {x y z : Fin g → SimpleClosedCurve (𝓡 2) F}
    (h : IsDoubleExchangeSystem R.upper P.upper Q.upper R.upper x y z)
    (ht : HasTopTriple E m d P.upper Q.upper R.upper) {f : Flavour} (v : PairVertex d m f P)
    (w : PairVertex d m f Q) (u : PairVertex d m f R) :
    upperSurgeryHom hk hd hPQ v w ≫ upperSurgeryHom hk hd hQR w u =
      upperSurgeryHom hk hd hPR v u := by
  have hβ : ∀ i, MOV.IsSystem {E.w m} (doubleSides d m P Q R i) := fun i => by
    fin_cases i
    exacts [(bodyCircles_spec hk hd P.exists_lower).1, (bodyCircles_spec hk hd P.exists_upper).1,
      (bodyCircles_spec hk hd Q.exists_upper).1, (bodyCircles_spec hk hd R.exists_upper).1]
  obtain ⟨a, b, b', b'', hg, S, hS⟩ := ht.exists_isAdmissibleFamily hk hd h hβ
    (bodyCircles_spec hk hd P.exists_upper).2 (bodyCircles_spec hk hd Q.exists_upper).2
    (bodyCircles_spec hk hd R.exists_upper).2
  obtain ⟨hc, hadm, hj⟩ := id hg
  obtain ⟨Δ⟩ := hc.multi.nonempty_multiAnalyticData
  have key : ∀ {a₀} (e : bodyCircles d m Q.lower = a₀),
      ∃ hX : IsExchangeClass m f (pairTuples d m Q) (pairTuples d m R) (IsPairSetting d m Q)
        (IsPairSetting d m R) a₀ (bodyCircles d m Q.upper) (bodyCircles d m R.upper)
        (IsSurgeryFamily d m Q R),
        exchangeHom hX (w.rename e) (u.rename ((congrArg (bodyCircles d m) hQR.lower_eq).trans e)) =
          upperSurgeryHom hk hd hQR w u := by
    rintro _ rfl
    exact ⟨_, rfl⟩
  obtain ⟨hX, e⟩ := key (congrArg (bodyCircles d m) hPQ.lower_eq)
  rw [← e]
  have hV := hPQ.lower_eq
  have hV' := hQR.lower_eq.trans hV
  have hr := Body.isReadBy_of_bodyCircles hk hd P.exists_lower (hc.isDiagramFamily 0) (hj 0)
  have hr₁ := Body.isReadBy_of_bodyCircles hk hd P.exists_upper (hc.isDiagramFamily 1) (hj 1)
  have hr₂ := Body.isReadBy_of_bodyCircles hk hd Q.exists_upper (hc.isDiagramFamily 2) (hj 2)
  have hr₃ := Body.isReadBy_of_bodyCircles hk hd R.exists_upper (hc.isDiagramFamily 3) (hj 3)
  have H := haveComposites_of_isSurgery (D := hc.multi) (i := 0) (j := 1) (l := 2) (o := 3)
    (hij := by decide) (hil := by decide) (hio := by decide) hk hd h hr₁ hr₂ hr₃ hadm hr
    hPQ.isSurgery (hV ▸ hQR.isSurgery) hPR.isSurgery (f := f) (hS Δ)
  rw [← hPQ.left.gens_eq hk hd hc (by decide) (hj 0) (hj 1),
    ← hPQ.right.gens_eq hk hd hc (by decide) (hV ▸ hj 0) (hj 2),
    ← hQR.right.gens_eq hk hd hc (by decide) (hV' ▸ hj 0) (hj 3)] at H
  exact exchangeHom_comp (isExchangeClass_isSurgeryFamily hk hd hPQ) hX
    (isExchangeClass_isSurgeryFamily hk hd hPR) hc
    (hg.triple hk (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide))
    (by
      rw [IsSurgeryFamily, exchangeSides, hV]
      exact hg.triple hk (i := 0) (j := 2) (l := 3) (by decide) (by decide) (by decide))
    (hg.triple hk (i := 0) (j := 1) (l := 3) (by decide) (by decide) (by decide)) H (hS Δ) v _ _

end FurtherProofs.FloerNaturality
