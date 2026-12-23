/-
Colours of the faces of a system under exchanges of tetrahedra.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.Walk
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.Independence

/-!
# Colours of faces under exchanges

The subdivision of a tetrahedron and the exchange of two tetrahedra keep the pairs of a coloured
system together with the colours of all faces that stay, in both directions.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.AgreeOn`: colours of two systems that agree at given faces.
* `FurtherTheorems.GeneralisedOrbifolds.HasSamePairs`: systems with the same pairs, for given colours.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.MoveBall FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Faces

variable {W : Type} [TopologicalSpace W] {B : Set W} {T T' : TetraSystem W B} {C : Type u}
  [Category.{v} C] [MonoidalCategory C]

/-- The faces of `T` whose maps are in `G` are faces of `T'` with the same colours. -/
def AgreeOn (G : Set (stdSimplex ℝ (Fin 3) → W)) (d : T.DualData C) (d' : T'.DualData C) : Prop :=
  ∀ a, faceMapping T a ∈ G → ∃ a', faceMapping T' a' = faceMapping T a ∧ d'.obj a' = d.obj a

/-- Faces with one map have one colour. -/
theorem obj_eq_of_faceMapping_eq (d : T.DualData C) {a b : Fin T.card × Fin 4}
    (h : faceMapping T a = faceMapping T b) : d.obj a = d.obj b := by
  by_cases e : a = b
  · rw [e]
  obtain ⟨w, hw, -⟩ := exists_card_zero_le_one a.2
  exact d.obj_mate _ _ (T.mate_eq_some_of_cell_eq hw e (congrFun h w))

/-- Colours that agree outside a replacement and at its outer faces agree at all faces but the inner
ones of the first side. -/
theorem agreeOn_of_isReplacement {Z : Type} {c : Fin 5 → stdSimplex ℝ (Fin 4) → Z} {F : Z → W}
    {P : Finset (Fin 5)} {old : Fin 5 → Fin T.card} {new : Fin 5 → Fin T'.card}
    {outside : Fin T.card → Fin T'.card} (h : IsReplacement c F T T' P old new outside)
    {d : T.DualData C} {d' : T'.DualData C}
    (hout : ∀ t, t ∉ old '' ↑P → ∀ j, d'.obj (outside t, j) = d.obj (t, j))
    (houter : ∀ p ∈ P, ∀ q ∉ P, d'.obj (new q, place q p) = d.obj (old p, place p q))
    {G : Set (stdSimplex ℝ (Fin 3) → W)}
    (hG : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → faceMapping T (old p, place p q) ∉ G) : AgreeOn G d d' := by
  rintro ⟨t, j⟩ ha
  by_cases ht : t ∈ old '' ↑P
  · obtain ⟨p, hp, rfl⟩ := ht
    have e := place_succAbove p j
    by_cases hq : p.succAbove j ∈ P
    · refine absurd ha ?_
      have := hG p hp _ hq (Fin.succAbove_ne p j).symm
      rwa [e] at this
    · refine ⟨(new (p.succAbove j), place (p.succAbove j) p), ?_, ?_⟩
      · rw [← faceMapping_new h hp hq, e]
      · rw [houter p hp _ hq, e]
  · exact ⟨(outside t, j), (faceMapping_outside h ht j).symm, hout t ht j⟩

end Faces

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ) (hD : D.IsSimple)
  (hθ' : IsModular k (orbifoldTwist D)) (hr' : r' ^ 2 = premodularDim k (orbifoldTwist D))
  (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r')
  {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} (n : ℤ)

/-- **Two systems have the same pairs**, for colours that agree at the faces whose maps are in
`G`. -/
def HasSamePairs (G : Set (stdSimplex ℝ (Fin 3) → V.carrier))
    (T T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)) : Prop :=
  ∀ p, (∀ d : T.DualData D.CrossingObject, IsStrandPair (S := S) (S' := S') (V := V) Z Z' n d p →
      ∃ d' : T'.DualData D.CrossingObject,
        IsStrandPair (S := S) (S' := S') (V := V) Z Z' n d' p ∧ AgreeOn G d d') ∧
    ∀ d' : T'.DualData D.CrossingObject, IsStrandPair (S := S) (S' := S') (V := V) Z Z' n d' p →
      ∃ d : T.DualData D.CrossingObject,
        IsStrandPair (S := S) (S' := S') (V := V) Z Z' n d p ∧ AgreeOn G d d'

variable {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

include hθ hr hθ' hr' in
/-- **The exchange of a pattern whose balls have strands** keeps the colours of all faces but the
inner ones. -/
theorem exists_exchange_hasSamePairs {P : Finset (Fin 5)} (hP : 2 ≤ P.card) (hPc : 2 ≤ Pᶜ.card)
    (hball : ∀ σ, HasStrandBall D hθ.1.2 hθ'.1.2 σ P) {old : Fin 5 → Fin T.card}
    (hpat : T.IsPattern P old) (hor : T.IsOriented V.orientation) (hglue : T.IsGlued) :
    ∃ (T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)) (new : Fin 5 → Fin T'.card)
      (outside : Fin T.card → Fin T'.card) (Y : Type) (c : Fin 5 → stdSimplex ℝ (Fin 4) → Y)
      (F : Y → V.carrier), T.IsReplacement c F T' P old new outside ∧
      T'.IsOriented V.orientation ∧ T'.IsGlued ∧
      ∀ G, (∀ p ∈ P, ∀ q ∈ P, p ≠ q → faceMapping T (old p, place p q) ∉ G) →
        HasSamePairs (S := S) (S' := S') (V := V) Z Z' n G T T' := by
  have hne : P.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨σ, hσ⟩ := hpat.exists_sign hne
  obtain ⟨Q, hQ⟩ := hball σ
  obtain ⟨DA⟩ := hQ.nonempty_picture
  obtain ⟨T', new, outside, ⟨Y, c, F, hrep⟩, hor', hglue', -, hσ', key⟩ :=
    exists_labelledExchange hθ hr hθ' hr' Z Z' n DA hP hPc hpat hor hglue hσ
  refine ⟨T', new, outside, Y, c, F, hrep, hor', hglue', fun G hG p => ?_⟩
  -- the labels of the outer faces
  have houter : ∀ {X : Fin 5 → Fin 4 → D.CrossingObject} {g d d'}, IsMatching X →
      HasLabels P old X g d → HasLabels Pᶜ new X g d' → ∀ p ∈ P, ∀ q ∉ P,
        d'.obj (new q, place q p) = d.obj (old p, place p q) :=
    fun hX h h' p hp q hq => by
      rw [(h p hp).1, (h' q (Finset.mem_compl.2 hq)).1]
      exact hX _ _ fun e => hq (e ▸ hp)
  refine ⟨fun d hd => ?_, fun d' hd' => ?_⟩
  · obtain ⟨X, g, hX, hval⟩ := hQ P (Or.inl rfl) (fun q j => d.obj (old q, j))
      (fun q => Arrow.mk (d.coupon (old q)))
      ⟨fun q hq q' hq' hne => d.obj_mate _ _ (hpat.mate_old q hq q' hq' hne), fun q hq => by
        rw [← (hσ q hq).trans (cellPositive_eq_cellSign (i := false) hq).symm]
        exact ⟨rfl, rfl⟩⟩
    have hL : HasLabels P old X g d := fun q hq => by
      rw [(hX q hq).1, (hX q hq).2]
      exact ⟨fun _ => rfl, rfl⟩
    obtain ⟨d', hL', hout, hd'⟩ := (key false X g hval p).1 d hL hd
    exact ⟨d', hd', agreeOn_of_isReplacement hrep (fun t ht => (hout t ht).1)
      (houter hval.matching hL hL') hG⟩
  · obtain ⟨X, g, hX, hval⟩ := hQ Pᶜ (Or.inr rfl) (fun q j => d'.obj (new q, j))
      (fun q => Arrow.mk (d'.coupon (new q)))
      ⟨fun q hq q' hq' hne => d'.obj_mate _ _ (hrep.exchange.mate_new q (Finset.mem_compl.1 hq) q'
          (Finset.mem_compl.1 hq') hne), fun q hq => by
        rw [← (hσ' q (Finset.mem_compl.1 hq)).trans (cellPositive_eq_cellSign (i := true) hq).symm]
        exact ⟨rfl, rfl⟩⟩
    have hL' : HasLabels Pᶜ new X g d' := fun q hq => by
      rw [(hX q hq).1, (hX q hq).2]
      exact ⟨fun _ => rfl, rfl⟩
    obtain ⟨d, hL, hout, hd⟩ := (key false X g hval p).2 d' hL' hd'
    exact ⟨d, hd, agreeOn_of_isReplacement hrep (fun t ht => (hout t ht).1)
      (houter hval.matching hL hL') hG⟩

include hθ hr hD hθ' hr' in
/-- **The subdivision of a tetrahedron** keeps the colours of all faces. -/
theorem exists_star_hasSamePairs (hor : T.IsOriented V.orientation) (hglue : T.IsGlued)
    {c : C(stdSimplex ℝ (Fin 4), V.carrier)} (hc : c ∈ range T.cell) :
    ∃ (T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier))
      (s : Fin 4 → C(stdSimplex ℝ (Fin 4), V.carrier)),
      T'.IsOriented V.orientation ∧ T'.IsGlued ∧ Injective s ∧ range s ⊆ range T'.cell ∧
      (∀ j, cellFace (s j) 3 = cellFace c j) ∧
      (∀ (l m : Fin 4) (k k' : Fin 3), l.succAbove k = m → m.succAbove k' = l →
        cellFace (s l) k.castSucc = cellFace (s m) k'.castSucc) ∧
      (∀ σ ∈ range T.cell, σ ≠ c → σ ∈ range T'.cell ∧ σ ∉ range s) ∧
      ∀ G, HasSamePairs (S := S) (S' := S') (V := V) Z Z' n G T T' := by
  have := hθ.1.1
  obtain ⟨t, rfl⟩ := hc
  obtain ⟨T', star, other, hstar, hor'⟩ := exists_isStar hor t
  obtain ⟨new, outside, h⟩ := IsStar.exists_isCentreExchange (old := fun _ => t) hstar
  have hglue' := h.isGlued hglue
  have hrep := h.replacement
  have hmem : ∀ j : Fin 4, j.castSucc ∉ ({4} : Finset (Fin 5)) := by decide
  have hplace : ∀ i : Fin 4, TetraSystem.place i.castSucc 4 = 3 ∧
      TetraSystem.place 4 i.castSucc = i := by decide
  have hplace' : ∀ {l m : Fin 4} {k : Fin 3}, l.succAbove k = m →
      TetraSystem.place l.castSucc m.castSucc = k.castSucc := by decide
  have hcast : ∀ q : Fin 5, q ∉ ({4} : Finset (Fin 5)) → ∃ i : Fin 4, i.castSucc = q := by decide
  have hcell : ∀ {a b : Fin T'.card}, T'.cell a = T'.cell b → a = b := fun e =>
    eq_of_cellPoint_univ hglue' (DFunLike.congr_fun e _)
  have himg : ((fun _ => t : Fin 5 → Fin T.card) '' ↑({4} : Finset (Fin 5))) = {t} := by simp
  have houter : ∀ {d : T.DualData D.CrossingObject} {d' : T'.DualData D.CrossingObject},
      (∀ i : Fin 4, d'.obj (new i.castSucc, 3) = d.obj (t, i)) →
        ∀ p ∈ ({4} : Finset (Fin 5)), ∀ q ∉ ({4} : Finset (Fin 5)),
          d'.obj (new q, place q p) = d.obj (t, place p q) := fun hd p hp q hq => by
    obtain rfl := Finset.mem_singleton.1 hp
    obtain ⟨i, rfl⟩ := hcast q hq
    rw [(hplace i).1, (hplace i).2]
    exact hd i
  refine ⟨T', fun i => T'.cell (new i.castSucc), hor', hglue', fun i j e => ?_, ?_, fun j => ?_,
    fun l m k k' hk hk' => ?_, ?_, fun G p => ⟨fun d hd => ?_, fun d' hd' => ?_⟩⟩
  · exact Fin.castSucc_injective _ (hrep.injOn_new (by simpa using Fin.castSucc_ne_last i)
      (by simpa using Fin.castSucc_ne_last j) (hcell e))
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · have e := faceMapping_new hrep (Finset.mem_singleton_self 4) (hmem j)
    rw [(hplace j).1, (hplace j).2] at e
    exact e.symm
  · have hne : l ≠ m := fun e => Fin.succAbove_ne l k (hk.trans e.symm)
    have e := hrep.exchange.mate_new l.castSucc (hmem l) m.castSucc (hmem m)
      fun e => hne (Fin.castSucc_injective _ e)
    rw [hplace' hk, hplace' hk'] at e
    exact funext (T'.cell_face _ _ e)
  · rintro _ ⟨s, rfl⟩ hs
    have hs' : s ∉ (fun _ => t : Fin 5 → Fin T.card) '' ↑({4} : Finset (Fin 5)) := by
      rw [himg]
      rintro rfl
      exact hs rfl
    refine ⟨⟨outside s, hrep.cell_outside s hs'⟩, ?_⟩
    rintro ⟨i, hi⟩
    exact hrep.outside_ne_new hs' (hmem i) (hcell ((hrep.cell_outside s hs').trans hi.symm))
  · obtain ⟨d', hout, ho, hd'⟩ := exists_isStrandPair_star hθ hr hθ' hr' Z Z'
      (hasStrandBall_oneFour D _ _ _) (hasStrandPillow hD _) hor hor' h hglue hd
    exact ⟨d', hd', agreeOn_of_isReplacement hrep (fun t ht => (hout t ht).1) (houter ho)
      fun p hp q hq hne => absurd
        ((Finset.mem_singleton.1 hp).trans (Finset.mem_singleton.1 hq).symm) hne⟩
  · obtain ⟨d, hout, ho, hd⟩ := exists_isStrandPair_unstar hθ hr hθ' hr' Z Z'
      (hasStrandBall_oneFour D _ _ _) (hasStrandPillow hD _) hor hor' h hglue' hd'
    exact ⟨d, hd, agreeOn_of_isReplacement hrep (fun t ht => (hout t ht).1) (houter ho)
      fun p hp q hq hne => absurd
        ((Finset.mem_singleton.1 hp).trans (Finset.mem_singleton.1 hq).symm) hne⟩

include hθ hr hD hθ' hr' in
/-- **The exchange of two tetrahedra** glued at their last faces keeps the colours of all faces but
this one. -/
theorem exists_threeFour_hasSamePairs (hor : T.IsOriented V.orientation) (hglue : T.IsGlued)
    {c c' : C(stdSimplex ℝ (Fin 4), V.carrier)} (hc : c ∈ range T.cell) (hc' : c' ∈ range T.cell)
    (hne : c ≠ c') (h : cellFace c 3 = cellFace c' 3) :
    ∃ (T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier))
      (s : Fin 3 → C(stdSimplex ℝ (Fin 4), V.carrier)),
      T'.IsOriented V.orientation ∧ T'.IsGlued ∧ range s ⊆ range T'.cell ∧
      (∀ q, cellFace (s q) 3 = cellFace c q.castSucc ∧
        cellFace (s q) 2 = cellFace c' q.castSucc) ∧
      (∀ σ ∈ range T.cell, σ ≠ c → σ ≠ c' → σ ∈ range T'.cell ∧ σ ∉ range s) ∧
      ∀ G, cellFace c 3 ∉ G → HasSamePairs (S := S) (S' := S') (V := V) Z Z' n G T T' := by
  have := hθ.1.1
  obtain ⟨t, rfl⟩ := hc
  obtain ⟨t', rfl⟩ := hc'
  have hmem : ∀ p : Fin 5, p ∈ ({3, 4} : Finset (Fin 5)) → p = 3 ∨ p = 4 := by decide
  have htt : t ≠ t' := fun e => hne (congrArg T.cell e)
  have hmate : T.mate (t, 3) = some (t', 3) := by
    obtain ⟨w, hw, -⟩ := exists_card_zero_le_one (3 : Fin 4)
    exact T.mate_eq_some_of_cell_eq hw (fun e => htt (congrArg Prod.fst e)) (congrFun h w)
  let old : Fin 5 → Fin T.card := ![t, t, t, t', t]
  have hpat : T.IsPattern {3, 4} old := by
    refine ⟨fun p hp q hq e => ?_, fun p hp q hq hpq => ?_⟩
    · rcases hmem p hp with rfl | rfl <;> rcases hmem q hq with rfl | rfl
      exacts [rfl, absurd e htt.symm, absurd e htt, rfl]
    · rcases hmem p hp with rfl | rfl <;> rcases hmem q hq with rfl | rfl
      exacts [absurd rfl hpq, T.mate_symm _ _ hmate, hmate, absurd rfl hpq]
  obtain ⟨T', new, outside, Y, c, F, hrep, hor', hglue', hpairs⟩ :=
    exists_exchange_hasSamePairs hθ hr hθ' hr' Z Z' (S := S) (S' := S') n (by decide) (by decide)
      (hasStrandBall_threeFour _ _ hD) hpat hor hglue
  have hcell : ∀ {a b : Fin T'.card}, T'.cell a = T'.cell b → a = b := fun e =>
    eq_of_cellPoint_univ hglue' (DFunLike.congr_fun e _)
  have hnot : ∀ q : Fin 3, q.castSucc.castSucc ∉ ({3, 4} : Finset (Fin 5)) := by decide
  have hplace : ∀ q : Fin 3, TetraSystem.place q.castSucc.castSucc 4 = 3 ∧
      TetraSystem.place 4 q.castSucc.castSucc = q.castSucc ∧
      TetraSystem.place q.castSucc.castSucc 3 = 2 ∧
      TetraSystem.place 3 q.castSucc.castSucc = q.castSucc := by decide
  refine ⟨T', fun q => T'.cell (new q.castSucc.castSucc), hor', hglue', ?_, fun q => ⟨?_, ?_⟩, ?_,
    fun G hG => hpairs G fun p hp q hq hpq => ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨_, rfl⟩
  · have e := faceMapping_new hrep (p := 4) (by decide) (hnot q)
    rw [(hplace q).1, (hplace q).2.1] at e
    exact e.symm
  · have e := faceMapping_new hrep (p := 3) (by decide) (hnot q)
    rw [(hplace q).2.2.1, (hplace q).2.2.2] at e
    exact e.symm
  · rintro _ ⟨s, rfl⟩ hs hs'
    have ho : s ∉ old '' ↑({3, 4} : Finset (Fin 5)) := by
      rintro ⟨p, hp, rfl⟩
      rcases hmem p hp with rfl | rfl
      exacts [hs' rfl, hs rfl]
    refine ⟨⟨outside s, hrep.cell_outside s ho⟩, ?_⟩
    rintro ⟨i, hi⟩
    exact hrep.outside_ne_new ho (hnot i) (hcell ((hrep.cell_outside s ho).trans hi.symm))
  · rcases hmem p hp with rfl | rfl <;> rcases hmem q hq with rfl | rfl
    exacts [absurd rfl hpq, fun h' => hG (h ▸ h'), hG, absurd rfl hpq]

end FurtherTheorems.GeneralisedOrbifolds

end
