/-
The morphisms of surgeries of pairs of handlebodies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.EquivalentReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.RightMorphism
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.AdmissibleFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryExchanges

/-!
# The morphism of a surgery of pairs

Let a surgery change the second handlebody of a pair, with torsion Chern classes.  The triangle maps
of all admissible families of circles of the three handlebodies are one morphism between the
complexes of the two pairs, and it commutes with diffeomorphisms of the based surface.

## Main definitions

* `FurtherProofs.FloerNaturality.IsSurgeryFamily`: circles of the three handlebodies.
* `FurtherProofs.FloerNaturality.upperSurgeryHom`: the morphism.

## Main results

* `FurtherProofs.FloerNaturality.isExchangeClass_isSurgeryFamily`: the circles are a class of
  exchanges.
* `FurtherProofs.FloerNaturality.vertexIso_comp_upperSurgeryHom`,
  `FurtherProofs.FloerNaturality.upperSurgeryHom_comp_vertexIso`: it is a map of transitive
  systems.
* `FurtherProofs.FloerNaturality.upperSurgeryHom_comp_pairMap`: the morphisms are natural.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Bruschlinsky
open FloerTheory.AbsoluteGrading (isAttachingFamily_of_isDiagramFamily)
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface}

/-- The label of a pair with a torsion class. -/
theorem BodyPair.IsTorsion.label_eq {P : BodyPair F} (h : P.IsTorsion) :
    P.label = chernLabel P.lower P.upper 0 := by
  obtain ⟨κ, hκ⟩ := P.exists_label
  have key : ∀ L ∈ P.lower.windings ⊓ P.upper.windings, L κ = 0 := fun L hL =>
    h (L, L κ) (hκ ▸ ⟨hL, rfl⟩)
  rw [hκ]
  ext ⟨L, k⟩
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (map_zero L).trans ((key L h1).symm.trans h2)⟩,
    fun ⟨h1, h2⟩ => ⟨h1, (key L h1).trans ((map_zero L).symm.trans h2)⟩⟩

variable {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}
  {P Q : BodyPair F}

/-- The pairing with a torsion class is zero. -/
theorem BodyPair.IsTorsion.zero_mem_pairPairings (h : P.IsTorsion) (hk : E.k = 1) :
    0 ∈ pairPairings d P := by
  have := E.isOfType.compactSpace
  refine ⟨0, h.label_eq, ?_⟩
  have hS : _root_.Surface.IsOfType E.Surface E.d 0 0 :=
    (by have := E.d_add_one; omega : E.genus = E.d) ▸ E.isOfType
  obtain ⟨χ, hχ⟩ := exists_isClassPairing hS (isAttachingFamily_of_isDiagramFamily hk
    (isDiagramFamily_lower E) ⟨0, by omega⟩) 0
  obtain rfl : χ = 0 := by
    obtain ⟨_, _, _, _, _, _, -, -, h⟩ := hχ
    ext u
    simp [h, dualValue]
  rwa [map_zero]

/-- The generators of a pair with a torsion class are the torsion generators. -/
theorem BodyPair.IsTorsion.pairTuples_eq (h : P.IsTorsion) (hk : E.k = 1)
    (hd : F.IsReadOn (E.w m) d) {a b : CircleFamily E} (ha : IsDiagramFamily E a)
    (hb : IsDiagramFamily E b) (hab : CurveFamily.Crosses a b)
    (ha' : AreEquivalentFamilies (E.w m) (bodyCircles d m P.lower) a)
    (hb' : AreEquivalentFamilies (E.w m) (bodyCircles d m P.upper) b) :
    pairTuples d m P a b = chernTuples m 0 a b := by
  rw [FloerNaturality.pairTuples_eq hk hd h.label_eq ha hb hab ha' hb', map_zero]

/-- The generators of a pair with a torsion class in a multi-diagram. -/
theorem BodyPair.IsTorsion.gens_eq (h : P.IsTorsion) (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
    {N : ℕ} {c : Fin N → CircleFamily E} (hc : AreFamilies E c) {a b : Fin N} (hab : a ≠ b)
    (ha : AreEquivalentFamilies (E.w m) (bodyCircles d m P.lower) (c a))
    (hb : AreEquivalentFamilies (E.w m) (bodyCircles d m P.upper) (c b)) :
    hc.gens (pairTuples d m P) a b = torsionGenerators hc.multi m a b :=
  (congrArg (preimage Subtype.val) (h.pairTuples_eq hk hd (hc.isDiagramFamily a)
    (hc.isDiagramFamily b) (hc.crosses a b hab) ha hb)).trans labelGenerators_zero

/-- Families related to the circles of a handlebody are circles of it. -/
theorem Body.isReadBy_of_bodyCircles {V : Body F} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
    (hV : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), V.IsCompleteSystem a)
    {b : CircleFamily E} (hb : IsDiagramFamily E b)
    (h : AreEquivalentFamilies (E.w m) (bodyCircles d m V) b) : V.IsReadBy d b :=
  (bodyCircles_spec hk hd hV).2.of_areEquivalentFamilies hd.map_point
    (range_w_eq_singleton hk E.w m ▸ (isDiagramFamily_iff_isSystem hk).1 hb)
    (bodyCircles_spec hk hd hV).1 h

variable (d m P Q) in
/-- The families `c` are those of an admissible multi-diagram; the circles of the common first
handlebody of two pairs are those with `σ a = 0`, and the others are circles of the second ones. -/
abbrev IsSurgeryFamily {N : ℕ} (c : Fin N → CircleFamily E) (σ : Fin N → Fin 3) : Prop :=
  IsAdmissibleFamily m (exchangeSides d m P Q) c σ

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
  (h : P.IsUpperSurgery Q)
include hk hd h

/-- The circles of the three handlebodies have exchanges. -/
theorem isExchanged_of_isSurgeryFamily {N : ℕ} {c : Fin N → CircleFamily E} {σ : Fin N → Fin 3} :
    IsSurgeryFamily d m P Q c σ → IsExchanged m f (pairTuples d m P) (pairTuples d m Q) c σ :=
  fun ⟨hc, hadm, hj⟩ => by
    have hne : ∀ {i a b}, σ a = 0 → σ b = i → i ≠ 0 → a ≠ b := by
      rintro _ a _ ha rfl hi rfl
      exact hi ha
    have hj' := fun i a (ha : σ a = i) => ha ▸ hj a
    refine ⟨hc, torsionGenerators hc.multi m, fun a b ha hb => h.left.gens_eq hk hd hc
      (hne ha hb (by decide)) (hj' 0 a ha) (hj' 1 b hb), fun a b ha hb => h.right.gens_eq hk hd hc
        (hne ha hb (by decide)) (h.lower_eq ▸ hj' 0 a ha) (hj' 2 b hb),
      h.isSurgery.isExchangeRule hk hadm hd (fun a => ?_) f⟩
    have := hj a
    generalize σ a = i at this
    fin_cases i
    exacts [Body.isReadBy_of_bodyCircles hk hd P.exists_lower (hc.isDiagramFamily a) this,
      Body.isReadBy_of_bodyCircles hk hd P.exists_upper (hc.isDiagramFamily a) this,
      Body.isReadBy_of_bodyCircles hk hd Q.exists_upper (hc.isDiagramFamily a) this]

/-- **The circles of the three handlebodies** are a class of exchanges. -/
theorem isExchangeClass_isSurgeryFamily : IsExchangeClass m f (pairTuples d m P) (pairTuples d m Q)
    (IsPairSetting d m P) (IsPairSetting d m Q) (bodyCircles d m P.lower) (bodyCircles d m P.upper)
    (bodyCircles d m Q.upper) (IsSurgeryFamily d m P Q) where
  nonempty := exists_isAdmissibleFamily hk (isSystem_exchangeSides P Q hk hd)
  isSided_fst := isSidedClass_isPairSetting hk hd
  isSided_snd := isSidedClass_isPairSetting hk hd
  references_fst := hasReferences_isPairSetting hk hd
  references_snd := h.lower_eq ▸ hasReferences_isPairSetting hk hd
  isExchanged := isExchanged_of_isSurgeryFamily hk hd h
  transport_comp hc := transport_comp_turnHom _ (isExchanged_of_isSurgeryFamily hk hd h hc)
  fst := fun hc => ⟨0, h.left.zero_mem_pairPairings hk,
    ((isAdmissibleFamily_iff hk 0).1 hc).isGuardedSetting (i := 1) (by decide)⟩
  snd := fun hc => ⟨0, h.right.zero_mem_pairPairings hk, h.lower_eq ▸
    ((isAdmissibleFamily_iff hk 0).1 hc).isGuardedSetting (i := 2) (by decide)⟩
  related := fun ⟨_, _, hj⟩ => hj
  comp := fun hc he hn => hc.comp hk he hn
  exists_common := fun hc hc' i => hc.exists_common hc' hk (isSystem_exchangeSides P Q hk hd i)

/-- **The morphism of a surgery** of the second handlebody. -/
def upperSurgeryHom (v : PairVertex d m f P) (w : PairVertex d m f Q) : v.complex ⟶ w.complex :=
  exchangeHom (isExchangeClass_isSurgeryFamily hk hd h) v
    (w.rename (congrArg (bodyCircles d m) h.lower_eq))

/-- The morphism of a surgery commutes with the identifications of the complexes of the first
pair. -/
theorem vertexIso_comp_upperSurgeryHom (v v' : PairVertex d m f P) (w : PairVertex d m f Q) :
    (vertexIso (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd) v v').hom ≫
      upperSurgeryHom hk hd h v' w = upperSurgeryHom hk hd h v w :=
  vertexIso_comp_exchangeHom _ v v' _

/-- The morphism of a surgery commutes with the identifications of the complexes of the second
pair. -/
theorem upperSurgeryHom_comp_vertexIso (v : PairVertex d m f P) (w w' : PairVertex d m f Q) :
    upperSurgeryHom hk hd h v w ≫ (vertexIso (isSidedClass_isPairSetting hk hd)
      (hasReferences_isPairSetting hk hd) w w').hom = upperSurgeryHom hk hd h v w' :=
  exchangeHom_rename_comp_vertexIso hk hd _ h.lower_eq v w w'

/-- **The morphisms of surgeries are natural.** -/
theorem upperSurgeryHom_comp_pairMap {g : Diffeo F F} {P' Q' : BodyPair F}
    (h' : P'.IsUpperSurgery Q') (hP : BodyPair.move g P = P') (hQ : BodyPair.move g Q = Q')
    (v : PairVertex d m f P) (w : PairVertex d m f Q) (v' : PairVertex d m f P')
    (w' : PairVertex d m f Q') :
    upperSurgeryHom hk hd h v w ≫ (pairMap hk hd hQ w w').hom =
      (pairMap hk hd hP v v').hom ≫ upperSurgeryHom hk hd h' v' w' := by
  have hX := apply_readMotion hk hd g
  refine exchangeHom_rename_comp_pairMap hk hd _ h.lower_eq
    (isExchangeClass_isSurgeryFamily hk hd h') h'.lower_eq hP hQ (fun hg =>
      (isAdmissibleFamily_iff hk 0).2 (((isAdmissibleFamily_iff hk 0).1 hg).map _ fun i => ?_)) v w
        v' w'
  have c₁ := carries_pair hk hd hX hP
  fin_cases i
  exacts [c₁.lower .refl, c₁.upper .refl, (carries_pair hk hd hX hQ).upper .refl]

end FurtherProofs.FloerNaturality
