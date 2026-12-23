import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Congruence
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.StackedDiagram
import Canon.Lemmas.Kontsevich.Bracketed.IntegralTerms
import Canon.Lemmas.Kontsevich.Bracketed.StringLinkDiagram

/-!
# The integral of a product of string links

A diagram of a framed string link above one of another, with the same brackets between them, is a
diagram of their product, and its integral is the product of the two integrals.

## Main results

* `FurtherNotions.BracketedIntegral.exists_presents_isStack`: the diagram of the product.
* `FurtherNotions.BracketedIntegral.diagramIntegral_eq_mul_of_isStack`: the integral of a diagram above
  another.
* `FurtherNotions.BracketedIntegral.diagramIntegral_eq_mul`: the integral of the product.
-/

open FiniteTypeFoundations Jacobi TangleB
open FiniteTypeFoundations.QTangleDecomposition
open Kontsevich (Level)

noncomputable section

namespace FurtherNotions.BracketedIntegral

variable {m : ℕ} {p : Fin m → ℝ}

/-- Diagrams on two sets of strands, placed side by side and joined one above the other, are
stacked. -/
theorem joinSpace_besideClosed_eq_stack {R : Type*} [CommRing R] {S : Type}
    (hc : IsJoining (skeletonKinds (Sum.elim (fun _ : S => false) fun _ : S => false))
      (skeletonKinds fun _ : S => false) fun x => [Sum.inl x, Sum.inr x])
    (u v : TangleSpace R (skeletonKinds fun _ : S => false)) :
    joinSpace R hc (besideClosed (fun _ => false) (fun _ => false) u v) =
      TangleSpace.stack R (skeletonKinds fun _ : S => false) (fun _ => Or.inl rfl) u v := by
  induction u using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | hof D =>
    induction v using TangleSpace.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul r a ha => simp only [map_smul, ha]
    | hof E =>
      rw [besideClosed, LinearMap.compr₂_apply, TangleSpace.beside_of_of,
        TangleSpace.closeStrands_of, joinSpace_of, TangleSpace.stack_of_of]
      refine TangleSpace.of_iso (TangleDiagram.Iso.of_same rfl (fun x => ?_) _ _ _ _ _ _ _ _)
      simp only [TangleDiagram.beside, TangleDiagram.join, TangleDiagram.stack, inlPieces,
        inrPieces, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_nil, Sum.elim_inl,
        Sum.elim_inr]
      exact congrArg (· ++ _) (List.append_nil _)

/-- The components of a diagram of strands are intervals. -/
theorem closed_of_presents_strands {L : FramedTangleB m 0} {D : QTangleDecomposition (Fin m)}
    (hD : D.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm L) : D.closed = fun _ => false := by
  obtain ⟨T, T₁, -, hT, -⟩ := hD
  exact funext fun x => hT.1 x

/-- The number of ends on the left of an end of a string link. -/
theorem endRank_of_isStringLink {T : TangleB m 0} (hT : T.IsStringLink p) (i : Fin m) (c : Bool) :
    (T.IsTopEnd (i, c) ↔ c = false) ∧ endRank T (i, c) = {j | p j < p i}.ncard := by
  have hend : ∀ i c, T.endPoint (i, c) = (p i, 0, if c then 0 else T.height) := fun i c => by
    cases c
    exacts [(hT.2 i).1, (hT.2 i).2]
  have htop : ∀ i c, T.IsTopEnd (i, c) ↔ c = false := fun i c => by
    rw [IsTopEnd, hend]
    cases c <;> simp [T.height_pos.ne]
  refine ⟨htop i c, ?_⟩
  rw [endRank, ← Set.ncard_image_of_injective {j | p j < p i} (f := fun j => (j, c))
    fun a b h => congrArg Prod.fst h]
  congr 1
  ext ⟨j, d⟩
  rw [Set.mem_ofPred_eq, htop, htop, hend, hend]
  cases c <;> cases d <;> simp

variable {L L₁ L₂ : FramedTangleB m 0} {D₁ D₂ : QTangleDecomposition (Fin m)}

/-- **The diagram of a product of string links** is a diagram of the upper one above a diagram of
the lower one. -/
theorem exists_presents_isStack (hP : L₁.IsProduct L₂ L) (hT : L.toTangleB.IsStringLink p)
    (hT₁ : L₁.toTangleB.IsStringLink p) (hT₂ : L₂.toTangleB.IsStringLink p)
    (hD₁ : D₁.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm L₁)
    (hD₂ : D₂.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm L₂) (hm : D₁.bottom = D₂.top) :
    ∃ D : QTangleDecomposition (Fin m), D.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm L ∧
      D.IsStack D₁ D₂ fun i => [Sum.inl i, Sum.inr i] := by
  obtain ⟨n, E, cE, hE, hEw, hEt, hEb⟩ := exists_stack D₁ D₂ hm
  obtain ⟨hp, h₁⟩ : ∃ hp : Autonomous.WordCat.IsPath (boundarySigns D₂.top) D₁.slabWord
      (boundarySigns D₁.top), (FramedHom.stacking.wordClass D₁.slabWord hp).IsClassOf L₁ :=
    hm ▸ ⟨D₁.isPath_slabWord, hD₁.isClassOf_slabWord⟩
  obtain ⟨D, hl, ht, hb, hD⟩ := exists_presents_of_isClassOf E
    (Equiv.sumEmpty (Fin m) (Fin 0)).symm hEw (congrArg boundarySigns hEb)
    (congrArg boundarySigns hEt)
    (FramedHom.stacking.isClassOf_wordClass_append hD₂.isClassOf_slabWord h₁ hP)
  obtain ⟨c, hc⟩ := exists_isLinkedStack (D := D) (A := D₁) (B := D₂) (hl.trans hE.levels)
    (ht.trans hEt) hm (hb.trans hEb)
  have hcl₁ := closed_of_presents_strands hD₁
  have hcl₂ := closed_of_presents_strands hD₂
  have hcl := closed_of_presents_strands hD
  have hin : ∀ {S : FramedTangleB m 0} {D : QTangleDecomposition (Fin m)},
      S.toTangleB.IsStringLink p → D.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm S → ∀ i,
        D.entryPlace i = (true, {j | p j < p i}.ncard) ∧
          D.exitPlace i = (false, {j | p j < p i}.ncard) := fun {S D} hS hD i => by
    obtain ⟨h1, h2⟩ := hD.entryPlace_eq (x := i) (i := i) rfl
    obtain ⟨h3, h4⟩ := hD.exitPlace_eq (x := i) (i := i) rfl
    obtain ⟨e1, e2⟩ := endRank_of_isStringLink hS i false
    obtain ⟨e3, e4⟩ := endRank_of_isStringLink hS i true
    exact ⟨Prod.ext (h1.2 (e1.2 rfl)) (h2.trans e2),
      Prod.ext (Bool.eq_false_iff.2 fun h => by simpa using e3.1 (h3.1 h)) (h4.trans e4)⟩
  have hL : Linkage D₁ D₂ (fun _ : Fin m => false) fun i => [Sum.inl i, Sum.inr i] := by
    refine ⟨⟨⟨fun i => by simp, fun i j hij u hu hu' => ?_, fun u => ⟨u.elim id id, ?_⟩⟩,
      fun i => ?_⟩, fun i => by simp, fun i => ?_, fun i _ => ?_, fun i hi => by simp at hi⟩
    · refine hij ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hu'
      rcases hu with rfl | rfl <;> simpa using hu'
    · cases u <;> simp
    · exact Or.inr (by simp [skeletonKinds, hcl₁, hcl₂])
    · simp [Link, hcl₁, hcl₂, hin hT₁ hD₁, hin hT₂ hD₂]
    · simp [StartsOutside, EndsOutside, hcl₁, hcl₂, hin hT₁ hD₁, hin hT₂ hD₂]
  obtain ⟨π, hπ, hπ'⟩ := hc.exists_pieces hL
  obtain rfl : π = Equiv.refl _ := Equiv.ext fun i => D.eq_of_entryPlace_eq (hπ' i).1
    (congrFun hcl i)
    (((hπ' i).2 rfl).1.trans ((hin hT₁ hD₁ i).1.trans (hin hT hD i).1.symm))
  exact ⟨D, hD, hπ⟩

/-- The integral of a diagram above another is the product of the integrals. -/
theorem diagramIntegral_eq_mul_of_isStack {K : Type*} [CommRing K] [Algebra ℚ K]
    (Φ : StrandChord.CompletedChordAlgebra K (Fin 3)) {D : QTangleDecomposition (Fin m)}
    (h : D.IsStack D₁ D₂ fun i => [Sum.inl i, Sum.inr i]) (hcl : D.closed = fun _ => false)
    (hcl₁ : D₁.closed = fun _ => false) (hcl₂ : D₂.closed = fun _ => false) :
    diagramIntegral Φ D = diagramIntegral Φ D₁ * diagramIntegral Φ D₂ := by
  obtain ⟨levels, top, bottom, joins, closed, _, _, _, _, _, _⟩ := D
  obtain ⟨levels₁, top₁, bottom₁, joins₁, closed₁, _, _, _, _, _, _⟩ := D₁
  obtain ⟨levels₂, top₂, bottom₂, joins₂, closed₂, _, _, _, _, _, _⟩ := D₂
  obtain rfl : closed = fun _ => false := hcl
  obtain rfl : closed₁ = fun _ => false := hcl₁
  obtain rfl : closed₂ = fun _ => false := hcl₂
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_mul, component_diagramIntegral]
  refine (h.integral_eq (Φ := Φ) d).trans ((map_sum _ _ _).trans
    (Finset.sum_congr rfl fun q _ => ?_))
  rw [component_diagramIntegral, component_diagramIntegral]
  exact joinSpace_besideClosed_eq_stack _ _ _

/-- **The integral of a product of string links is the product of the integrals**, when the brackets
between them agree. -/
theorem diagramIntegral_eq_mul {K : Type*} [Field K] [Algebra ℚ K]
    {Φ : StrandChord.CompletedChordAlgebra K (Fin 3)} (hΦ : StrandChord.IsAssociator K Φ)
    (hG : StrandChord.IsGroupLike Φ) (hP : L₁.IsProduct L₂ L) (hT : L.toTangleB.IsStringLink p)
    (hT₁ : L₁.toTangleB.IsStringLink p) (hT₂ : L₂.toTangleB.IsStringLink p)
    {D : QTangleDecomposition (Fin m)}
    (hD : D.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm L)
    (hD₁ : D₁.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm L₁)
    (hD₂ : D₂.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm L₂)
    (ht : Level.unsigned D.top = Level.unsigned D₁.top)
    (hm : Level.unsigned D₁.bottom = Level.unsigned D₂.top)
    (hb : Level.unsigned D.bottom = Level.unsigned D₂.bottom) :
    diagramIntegral Φ D = diagramIntegral Φ D₁ * diagramIntegral Φ D₂ := by
  have hm' : D₁.bottom = D₂.top := word_ext hm (List.map_injective_iff.2 Bool.not_injective
    (hD₁.boundarySigns_eq.2.trans (hP.1.botWord_eq_topWord.trans hD₂.boundarySigns_eq.1.symm)))
  obtain ⟨E, hE, hS⟩ := exists_presents_isStack hP hT hT₁ hT₂ hD₁ hD₂ hm'
  rw [← diagramIntegral_eq_mul_of_isStack Φ hS (closed_of_presents_strands hE)
    (closed_of_presents_strands hD₁) (closed_of_presents_strands hD₂)]
  exact diagramIntegral_eq_of_unsigned_eq hΦ hG hD hE (ht.trans (congrArg _ hS.top.symm))
    (hb.trans (congrArg _ hS.bottom.symm))

end FurtherNotions.BracketedIntegral

end
