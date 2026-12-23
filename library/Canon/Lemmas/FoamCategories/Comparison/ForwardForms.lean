/-
The complex of a crossing of forward strands in the form of its ladders.
-/
import Canon.Lemmas.FoamCategories.Comparison.LayerStates
import Canon.Lemmas.FoamCategories.Comparison.OtherModels

/-!
# The forms of the steps of a crossing

The complex of a crossing of two forward strands has a form in which the term of the state `t` is
the product `E^(a + t - b) F^(t)`, `a` the colour of the second and `b` that of the first strand,
and the differential of a step a non-zero multiple of the cup or the cap between two such
products.

* `FoamCat.crossingBlocks`, `FoamCat.crossingStepDiagram`: the products and the diagrams.
* `FoamCat.exists_forwardModel`: **the form of the complex of a crossing**.
* `FoamCat.nodeWord_crossingLetters`: the products as a word of rungs.
* `FoamCat.exists_layerForm`: the same without unbounded weights, at the states of a layer.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits KacMoody Diagram.Layered
  PresentedBicategory
open scoped ZeroObject

noncomputable section

namespace FoamCat

open ColouredKR (signOf)

section Entry

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] {C : QuantumGroup.CartanDatum I}
  {hα : ∀ i j, h i (α j) = C.cartan i j} {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))}
  {i : I} {S : BlockShape k α h Q c i} {x y : X}
  {K : CochainComplex (UdotHom k α h Q c C hα hQ0 hQ x y) ℤ}

/-- The term of a complex of blocks in the name of an equal sequence and shift. -/
def BlockModel.isoAt (M : BlockModel S x y K) {p : ℤ} (hp : S.live p)
    {W : List (ℤˣ × I × ℕ)} {t : ℤ} (eW : S.word p = W) (et : S.qShift p = t)
    (hw : x + QuantumGroup.Udot.wtDiv α W = y) :
    K.X p ≅ U.divPowObj k α h Q c C hα hQ0 hQ W x y hw t :=
  M.iso p hp ≪≫ eqToIso (by subst eW et; rfl)

/-- The entry of a differential in the names of equal sequences, shifts and spans. -/
theorem BlockModel.entry_isoAt (M : BlockModel S x y K) {p q : ℤ} (hpq : p + 1 = q)
    (hp : S.live p) (hq : S.live q) {W W' : List (ℤˣ × I × ℕ)} {t t' : ℤ}
    (eW : S.word p = W) (et : S.qShift p = t) (eW' : S.word q = W') (et' : S.qShift q = t')
    (hw : x + QuantumGroup.Udot.wtDiv α W = y) (hw' : x + QuantumGroup.Udot.wtDiv α W' = y)
    {γ : PreCell k (Letter I) (Gen I X (LeftGen I X))} (eγ : S.span p x = γ)
    (hγ : γ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) x
      (plainWord W) (plainWord W')) :
    divEntry ((M.isoAt hp eW et hw).inv ≫ K.d p q ≫ (M.isoAt hq eW' et' hw').hom) =
      cell (seqHom (relU α h Q c) W x y hw) (seqHom (relU α h Q c) W' x y hw') γ hγ := by
  subst eW et eW' et' eγ
  simp only [BlockModel.isoAt, eqToIso_refl, Iso.trans_refl]
  exact M.entry p q hpq hp hq

end Entry

/-- A differential read through an isomorphism of complexes followed by ones of terms. -/
theorem iso_conj_d {V : Type u} [Category.{v} V] [HasZeroMorphisms V] {A B : CochainComplex V ℤ}
    (Θ : A ≅ B) (i j : ℤ) {P Q : V} (e : B.X i ≅ P) (e' : B.X j ≅ Q) :
    (HomologicalComplex.Hom.isoApp Θ i ≪≫ e).inv ≫ A.d i j ≫
        (HomologicalComplex.Hom.isoApp Θ j ≪≫ e').hom =
      e.inv ≫ B.d i j ≫ e'.hom := by
  simp

variable {n : ℕ}

/-- The ladder of a crossing with colours `a`, `b` at the state `t`: `E` acts last. -/
abbrev crossingBlocks {m : ℕ} (i : Fin (m - 1)) (a b t : ℕ) : List (ℤˣ × Fin (m - 1) × ℕ) :=
  twoBlock 1 i (a + t - b) t

variable (k : Type u) [CommRing k] in
/-- The diagram of a step from the state `t` to `t'`: a cap if the first strand is in front, a cup
otherwise. -/
def crossingStepDiagram {m : ℕ} (over : Bool) (i : Fin (m - 1)) (a b t t' : ℕ)
    (mu : Fin m → ℤ) :=
  bif over then capDiagram k (glRoot m) mu 1 i (a + t' - b) t'
  else cupDiagram k (glRoot m) mu 1 i (a + t - b) t

variable {k : Type u} [Field k] {s : ℕ}

/-- The span of a step up to a sign, as the sandwich of a non-zero multiple of its diagram. -/
theorem exists_step_span {m : ℕ} {i : Fin (m - 1)} {lam : Fin m → ℤ}
    {ε : ℤˣ} {A B A' B' t₁ t₂ : ℕ} {r : k} (z : ℤˣ) (hr : r ≠ 0)
    (D : (Fin m → ℤ) → ℤˣ → ℕ → ℕ →
      PreCell k (Letter (Fin (m - 1))) (Gen (Fin (m - 1)) (Fin m → ℤ)
        (LeftGen (Fin (m - 1)) (Fin m → ℤ))))
    (hε : ε = 1) {C₁ C₂ C₃ C₄ : ℕ} (h₁ : C₁ = A) (h₂ : C₂ = B) (h₃ : C₃ = A') (h₄ : C₄ = B')
    {E₁ E₂ : ℕ} (e₁ : E₁ = t₁) (e₂ : E₂ = t₂) :
    ∃ r' : k, r' ≠ 0 ∧
      ((z : ℤ) : k) • sandwichFamily (α := glRoot m) (twoBlock ε i C₁ C₂) (twoBlock ε i C₃ C₄)
          (fun mu => r • D mu ε E₁ E₂) lam =
        sandwichFamily (α := glRoot m) (twoBlock 1 i A B) (twoBlock 1 i A' B')
          (fun mu => r' • D mu 1 t₁ t₂) lam := by
  subst hε h₁ h₂ h₃ h₄ e₁ e₂
  refine ⟨((z : ℤ) : k) * r, mul_ne_zero ?_ hr, ?_⟩
  · rcases Int.units_eq_one_or z with rfl | rfl <;> simp
  · simp [sandwichFamily, smul_smul]

/-- **The form of the complex of a crossing of two forward strands.** -/
theorem exists_forwardModel {p q : List (Strand n)} {x y : Strand n} {over : Bool}
    (hp : p.length < 2 * s - 1) (hx : x.forward = true) (hy : y.forward = true)
    {mu : Fin (2 * s) → ℤ}
    (h : glReflect ⟨p.length, hp⟩ (stageWeight s (p ++ [x, y] ++ q)) = mu) :
    let l : LinkLayer n := (p, .inr (.inr (.inr (x, y, over))), q)
    let lam := stageWeight s (p ++ [x, y] ++ q)
    let W := fun t : LayerState l =>
      crossingBlocks (m := 2 * s) ⟨p.length, hp⟩ y.colour x.colour (t.1 : ℕ)
    ∃ (K : CochainComplex (GlCompletedHom (k := k) lam mu) ℤ)
      (S : GlBlockShape k (⟨p.length, hp⟩ : Fin (2 * s - 1)))
      (_ : GlBlockModel S lam mu K),
      Nonempty (glCrossingComplex (k := k) x y over ⟨p.length, hp⟩ lam mu ≅ K) ∧
      ∀ t : LayerState l, S.live (layerDegree l t) ∧
        S.qShift (layerDegree l t) = -layerDegree l t ∧ S.word (layerDegree l t) = W t ∧
        ∀ t' : LayerState l, layerDegree l t' = layerDegree l t + 1 → ∃ r : k, r ≠ 0 ∧
          S.span (layerDegree l t) lam = sandwichFamily (α := glRoot (2 * s)) (W t) (W t')
            (fun mu => r • crossingStepDiagram k over ⟨p.length, hp⟩ y.colour x.colour
              (t.1 : ℕ) (t'.1 : ℕ) mu) lam := by
  subst h
  intro l lam W
  have hco : (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot ⟨p.length, hp⟩ lam =
      (x.colour : ℤ) - y.colour := coroot_stageWeight_forward hp hx hy
  have hK := crossingShift_forward hx hy over
  have hd : (QuantumGroup.glCartan (2 * s)).d (⟨p.length, hp⟩ : Fin (2 * s - 1)) = 1 := by
    simp [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
      QuantumGroup.CartanDatum.ofSymm]
  have hbd : ∀ t : LayerState l, (t.1 : ℕ) ≤ x.colour ∧ x.colour ≤ y.colour + t.1 :=
    fun t => ⟨Nat.lt_succ_iff.mp t.1.isLt, t.2⟩
  rw [glCrossingComplex, dif_pos rfl]
  let F := glShift (k := k) lam (glReflect ⟨p.length, hp⟩ lam) (crossingShift x y over)
  let Sh := shiftFunctor (CochainComplex (GlCompletedHom (k := k) lam
    (glReflect ⟨p.length, hp⟩ lam)) ℤ) (crossingShift x y over)
  have hα := fun a b => (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot_root a b
  cases over
  · simp only [layerDegree, signOf, Bool.not_false, if_true, one_mul, l] at hK ⊢
    by_cases hlt : x.colour < y.colour
    · have hε : rickardSign ((x.colour : ℤ) - y.colour) = 1 := if_neg (by omega)
      refine ⟨_, _, (glRickardModel ⟨p.length, hp⟩ lam false).shift (crossingShift x y false)
        (crossingShift x y false), ⟨Iso.refl _⟩, fun t => ?_⟩
      have ht := hbd t
      simp only [BlockShape.shift, glRickardShape, rickardShape, hco, hK, hd, W]
      refine ⟨by omega, by omega, ?_, fun t' htt => ?_⟩
      · rw [hε]
        exact congrArg₂ (twoBlock 1 _) (by omega) (by omega)
      · have ht' := hbd t'
        exact exists_step_span _ (Units.ne_zero _)
          (fun mu ε => cupDiagram k (glRoot (2 * s)) mu ε _) hε (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have hε : -rickardSign ((x.colour : ℤ) - y.colour) = 1 := by
        simp [rickardSign, show y.colour ≤ x.colour by omega]
      refine ⟨_, _, (rickardOtherModel (k := k) (QuantumGroup.glCartan (2 * s)) hα
        (glQ_self k) (glQ_isWeightedHomogeneous k) (c := glBubble k (2 * s))
        ⟨p.length, hp⟩ lam).shift (crossingShift x y false) (crossingShift x y false),
        ⟨Sh.mapIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
          (nonempty_iso_rickardComplexOtherForm (k := k) (c := glBubble k (2 * s))
            (QuantumGroup.glCartan (2 * s)) hα (glQ_self k) (glQ_isWeightedHomogeneous k)
            ⟨p.length, hp⟩ lam).some.symm)⟩, fun t => ?_⟩
      have ht := hbd t
      simp only [BlockShape.shift, rickardOtherShape, hco, hK, hd, W]
      refine ⟨by omega, by omega, ?_, fun t' htt => ?_⟩
      · rw [hε]
        exact congrArg₂ (twoBlock 1 _) (by omega) (by omega)
      · have ht' := hbd t'
        exact exists_step_span _ (Units.ne_zero _)
          (fun mu ε => cupDiagram k (glRoot (2 * s)) mu ε _) hε (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · simp only [layerDegree, signOf, Bool.not_true, Bool.false_eq_true, if_false, neg_one_mul, l]
      at hK ⊢
    by_cases hlt : y.colour < x.colour
    · have hε : rickardInvSign ((x.colour : ℤ) - y.colour) = 1 := if_pos (by omega)
      refine ⟨_, _, (glRickardModel ⟨p.length, hp⟩ lam true).shift (crossingShift x y true)
        (crossingShift x y true), ⟨Iso.refl _⟩, fun t => ?_⟩
      have ht := hbd t
      simp only [BlockShape.shift, glRickardShape, rickardInvShape, hco, hK, hd, W]
      refine ⟨by omega, by omega, ?_, fun t' htt => ?_⟩
      · rw [hε]
        exact congrArg₂ (twoBlock 1 _) (by omega) (by omega)
      · have ht' := hbd t'
        exact exists_step_span _ (Units.ne_zero _)
          (fun mu ε => capDiagram k (glRoot (2 * s)) mu ε _) hε (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have hε : -rickardInvSign ((x.colour : ℤ) - y.colour) = 1 := by
        simp [rickardInvSign, hlt]
      refine ⟨_, _, (rickardInvOtherModel (k := k) (QuantumGroup.glCartan (2 * s)) hα
        (glQ_self k) (glQ_isWeightedHomogeneous k) (c := glBubble k (2 * s))
        ⟨p.length, hp⟩ lam).shift (crossingShift x y true) (crossingShift x y true),
        ⟨Sh.mapIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
          (nonempty_iso_rickardComplexInvOtherForm (k := k) (c := glBubble k (2 * s))
            (QuantumGroup.glCartan (2 * s)) hα (glQ_self k) (glQ_isWeightedHomogeneous k)
            ⟨p.length, hp⟩ lam).some)⟩, fun t => ?_⟩
      have ht := hbd t
      simp only [BlockShape.shift, rickardInvOtherShape, hco, hK, hd, W]
      refine ⟨by omega, by omega, ?_, fun t' htt => ?_⟩
      · rw [hε]
        exact congrArg₂ (twoBlock 1 _) (by omega) (by omega)
      · have ht' := hbd t'
        exact exists_step_span _ (Units.ne_zero _)
          (fun mu ε => capDiagram k (glRoot (2 * s)) mu ε _) hε (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The word of the letters of a crossing is that of its two products. -/
theorem nodeWord_crossingLetters {m P a b t : ℕ} (hP : P < m - 1) :
    nodeWord m [(1, P, a + t - b), (-1, P, t)] = crossingBlocks ⟨P, hP⟩ a b t := by
  simp [nodeWord, twoBlock, hP]

/-- **The form of a layer with a crossing of forward strands**: isomorphisms of its terms with
the shifted products of the ladders, under which each step is the class of a non-zero multiple of
the cup or cap between them. -/
theorem exists_layerForm {p q : List (Strand n)} {x y : Strand n} {over : Bool}
    (hp : p.length < 2 * s - 1) (hx : x.forward = true) (hy : y.forward = true) :
    let l : LinkLayer n := (p, .inr (.inr (.inr (x, y, over))), q)
    let lam := stageWeight s (p ++ [x, y] ++ q)
    let mu := stageWeight s (p ++ [y, x] ++ q)
    let W := fun t : LayerState l =>
      crossingBlocks (m := 2 * s) ⟨p.length, hp⟩ y.colour x.colour (t.1 : ℕ)
    ∃ (hw : ∀ t, lam + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) (W t) = mu)
      (φ : ∀ t, layerTerm k s l t ≅ (toKilled (k := k) n lam mu).obj
        (glDivPowObj (W t) lam mu (hw t) (-layerDegree l t))),
      ∀ t t', layerDegree l t' = layerDegree l t + 1 →
        ∃ (f : glDivPowObj (k := k) (W t) lam mu (hw t) (-layerDegree l t) ⟶
          glDivPowObj (k := k) (W t') lam mu (hw t') (-layerDegree l t')) (r : k) (hγ : _),
        r ≠ 0 ∧ (φ t).inv ≫ layerDiff k s l t t' ≫ (φ t').hom = (toKilled n lam mu).map f ∧
        divEntry f = cell (seqHom (relU (glRoot (2 * s))
            (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot (glQ k (2 * s)) (glBubble k (2 * s)))
              (W t) lam mu (hw t))
          (seqHom (relU (glRoot (2 * s))
            (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot (glQ k (2 * s)) (glBubble k (2 * s)))
              (W t') lam mu (hw t'))
          (sandwichFamily (α := glRoot (2 * s)) (W t) (W t') (fun mu =>
            r • crossingStepDiagram k over ⟨p.length, hp⟩ y.colour x.colour (t.1 : ℕ) (t'.1 : ℕ)
              mu) lam) hγ := by
  intro l lam mu W
  have h : glReflect ⟨p.length, hp⟩ lam = mu := stageWeight_cross p x y q hp
  obtain ⟨K, S, M, ⟨e⟩, hS⟩ := exists_forwardModel (k := k) (over := over) hp hx hy h
  have hL : (killedLayer k s l).1 = (killedCrossing k n x y over ⟨p.length, hp⟩ lam mu h).1 := by
    change ((toKilled (k := k) n _ _).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (if hp : p.length < 2 * s - 1 then glCrossingComplex (k := k) x y over ⟨p.length, hp⟩ _ _
        else (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj 0) = _
    rw [dif_pos hp]
    rfl
  let Θ := eqToIso hL ≪≫
    ((toKilled (k := k) n lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso e
  have hw : ∀ t, lam + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) (W t) = mu := fun t =>
    (congrArg (fun w => lam + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) w) (hS t).2.2.1).symm.trans
      (M.weight _ (hS t).1)
  let φ := fun t => HomologicalComplex.Hom.isoApp Θ (layerDegree l t) ≪≫
    (toKilled (k := k) n lam mu).mapIso
      (M.isoAt (hS t).1 (hS t).2.2.1 (hS t).2.1 (hw t))
  refine ⟨hw, φ, fun t t' htt => ?_⟩
  obtain ⟨r, hr, hspan⟩ := (hS t).2.2.2 t' htt
  have hγ := S.mem _ _ htt.symm (hS t).1 (hS t').1 lam
  rw [hspan, (hS t).2.2.1, (hS t').2.2.1] at hγ
  refine ⟨(M.isoAt (hS t).1 (hS t).2.2.1 (hS t).2.1 (hw t)).inv ≫ K.d _ _ ≫
    (M.isoAt (hS t').1 (hS t').2.2.1 (hS t').2.1 (hw t')).hom, r, hγ, hr, ?_,
    M.entry_isoAt htt.symm _ _ _ _ _ _ _ _ hspan hγ⟩
  refine (iso_conj_d Θ _ _ ((toKilled (k := k) n lam mu).mapIso _)
    ((toKilled (k := k) n lam mu).mapIso _)).trans ?_
  refine ((Functor.map_comp _ _ _).trans ?_).symm
  exact congrArg (_ ≫ ·) (Functor.map_comp _ _ _)

end FoamCat

end
