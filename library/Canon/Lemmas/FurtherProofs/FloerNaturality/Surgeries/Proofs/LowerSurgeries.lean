/-
The morphisms of surgeries of the first handlebody of a pair.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.LowMovedExchanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.LowerExchanges

/-!
# The morphism of a surgery of the first handlebody

Let a surgery change the first handlebody of a pair, with torsion Chern classes.  The triangle maps
of all admissible families of circles of the three handlebodies are one morphism between the
complexes of the two pairs, and it commutes with diffeomorphisms of the based surface.

## Main definitions

* `FurtherProofs.FloerNaturality.IsLowSurgeryFamily`: circles of the three handlebodies.
* `FurtherProofs.FloerNaturality.lowerSurgeryHom`: the morphism.

## Main results

* `FurtherProofs.FloerNaturality.IsSurgery.isLowExchangeRule`: the maps on all marked surfaces.
* `FurtherProofs.FloerNaturality.isLowExchangeClass_isLowSurgeryFamily`: the circles are a class
  of exchanges.
* `FurtherProofs.FloerNaturality.vertexIso_comp_lowerSurgeryHom`,
  `FurtherProofs.FloerNaturality.lowerSurgeryHom_comp_vertexIso`: it is a map of transitive
  systems.
* `FurtherProofs.FloerNaturality.lowerSurgeryHom_comp_pairMap`: the morphisms are natural.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Bruschlinsky
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface}

section Rule

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {V X X' : Body F}
  (h : IsSurgery V X X') {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {σ : Fin N → Fin 3} (hk : D.k = 1)
  (hadm : D.IsAdmissible) (hd : F.IsReadOn (D.w m) d)
  (hσ : ∀ a, ((![V, X, X'] : Fin 3 → Body F) (σ a)).IsReadBy d (D.curve a))
include h hk hadm hd hσ

/-- **The maps of surgeries** of lower circles, on all marked surfaces. -/
theorem IsSurgery.isLowExchangeRule (f : Flavour) :
    IsLowExchangeRule D m f (σ ⁻¹' {0}) (σ ⁻¹' {1}) (σ ⁻¹' {2}) (torsionGenerators D m) := by
  have H := h.isTorsionExchange hk hadm hd hσ
  have HZ := fun Z : MarkedSurface D.Surface => h.isTorsionExchange (D := markedMulti D Z) hk
    (isAdmissible_marked hadm Z) (hd.marked Z) fun a => (hσ a).marked Z
  have htop := h.symm.haveTops hk hadm hd (isReadBy_of_mem hσ 2) (isReadBy_of_mem hσ 1)
  refine ⟨H.low_fst f, H.low_snd f, fun i hi j hj l hl hij => ⟨fun Z => ?_, ?_, fun Z Δ Q hQ =>
    htop Z Δ i hi j hj hij Q hQ⟩, fun Z Δ => ?_⟩
  · rw [image_markedPoint_torsionGenerators m (H.ne_first l hl j hj).symm,
      image_markedPoint_torsionGenerators m (H.ne_second l hl i hi).symm]
    exact (HZ Z).low_product f hi hj hl
  · exact hasDomainOrder_of_hasDomainGuard m hij
      (H.low_turn.strong (mem_Iio.2 neg_one_lt_zero) i hi j hj)
  · refine AreLowExchangeMaps.congr ⟨(HZ Z).low_comp_first (htop Z Δ),
      (HZ Z).low_comp_second (htop Z Δ), (HZ Z).low_comp_upper (htop Z Δ)⟩ fun a b hab => ?_
    exact (image_markedPoint_torsionGenerators m hab Z).symm

end Rule

variable {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}
  {P Q : BodyPair F}

variable (d m) in
/-- Circles of the common second handlebody of two pairs and of their first ones. -/
def lowExchangeSides (P Q : BodyPair F) : Fin 3 → CircleFamily E :=
  ![bodyCircles d m P.upper, bodyCircles d m P.lower, bodyCircles d m Q.lower]

variable (d m P Q) in
/-- The families `c` are those of an admissible multi-diagram; the circles of the common second
handlebody of two pairs are those with `σ a = 0`, and the others are circles of the first ones. -/
abbrev IsLowSurgeryFamily {N : ℕ} (c : Fin N → CircleFamily E) (σ : Fin N → Fin 3) : Prop :=
  IsAdmissibleFamily m (lowExchangeSides d m P Q) c σ

/-- A vertex for upper circles with another name. -/
abbrev CircleVertex.renameUpper {f : Flavour} {S : TupleSystem E}
    {R : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
    {a₀ b₀ b₁ : CircleFamily E} (v : CircleVertex m f S R a₀ b₀) (h : b₀ = b₁) :
    CircleVertex m f S R a₀ b₁ :=
  { v with related_upper := h ▸ v.related_upper }

variable [Fact (1 ≤ (3 : ℝ≥0∞))] (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
include hk hd

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
variable (P Q) in
/-- The circles of each side are a system. -/
theorem isSystem_lowExchangeSides (i : Fin 3) :
    MOV.IsSystem {E.w m} (lowExchangeSides d m P Q i) := by
  fin_cases i
  exacts [(bodyCircles_spec hk hd P.exists_upper).1, (bodyCircles_spec hk hd P.exists_lower).1,
    (bodyCircles_spec hk hd Q.exists_lower).1]

variable (h : P.IsLowerSurgery Q)
include h

/-- **The circles of the three handlebodies** are a class of exchanges. -/
theorem isLowExchangeClass_isLowSurgeryFamily : IsLowExchangeClass m (pairTuples d m P)
    (pairTuples d m Q) (IsPairSetting d m P) (IsPairSetting d m Q) (bodyCircles d m P.lower)
    (bodyCircles d m Q.lower) (bodyCircles d m P.upper) (IsLowSurgeryFamily d m P Q) where
  nonempty := exists_isAdmissibleFamily hk (isSystem_lowExchangeSides P Q hk hd)
  isSided_fst := isSidedClass_isPairSetting hk hd
  isSided_snd := isSidedClass_isPairSetting hk hd
  references_fst := hasReferences_isPairSetting hk hd
  references_snd := h.upper_eq ▸ hasReferences_isPairSetting hk hd
  isExchanged := fun {N c σ} f ⟨hc, hadm, hj⟩ => by
    have hne : ∀ {i a b}, σ a = i → σ b = 0 → i ≠ 0 → a ≠ b := by
      rintro _ a _ rfl hb hi rfl
      exact hi hb
    have hj' := fun i a (ha : σ a = i) => ha ▸ hj a
    refine ⟨hc, torsionGenerators hc.multi m, fun a b ha hb => h.left.gens_eq hk hd hc
      (hne ha hb (by decide)) (hj' 1 a ha) (hj' 0 b hb), fun a b ha hb => h.right.gens_eq hk hd hc
        (hne ha hb (by decide)) (hj' 2 a ha) (h.upper_eq ▸ hj' 0 b hb),
      h.isSurgery.isLowExchangeRule hk hadm hd (fun a => ?_) f⟩
    have := hj a
    generalize σ a = i at this
    fin_cases i
    exacts [Body.isReadBy_of_bodyCircles hk hd P.exists_upper (hc.isDiagramFamily a) this,
      Body.isReadBy_of_bodyCircles hk hd P.exists_lower (hc.isDiagramFamily a) this,
      Body.isReadBy_of_bodyCircles hk hd Q.exists_lower (hc.isDiagramFamily a) this]
  fst := fun hc => ⟨0, h.left.zero_mem_pairPairings hk,
    ((isAdmissibleFamily_iff hk 1).1 hc).isGuardedSetting (i := 0) (by decide)⟩
  snd := fun hc => ⟨0, h.right.zero_mem_pairPairings hk, h.upper_eq ▸
    ((isAdmissibleFamily_iff hk 2).1 hc).isGuardedSetting (i := 0) (by decide)⟩
  related := fun ⟨_, _, hj⟩ => hj
  comp := fun hc he hn => hc.comp hk he hn
  exists_common := fun hc hc' i => hc.exists_common hc' hk (isSystem_lowExchangeSides P Q hk hd i)

variable {f : Flavour}

/-- **The morphism of a surgery** of the first handlebody. -/
def lowerSurgeryHom (v : PairVertex d m f P) (w : PairVertex d m f Q) : v.complex ⟶ w.complex :=
  lowExchangeHom (isLowExchangeClass_isLowSurgeryFamily hk hd h) v
    (w.renameUpper (congrArg (bodyCircles d m) h.upper_eq))

/-- The morphism of a surgery commutes with the identifications of the complexes of the first
pair. -/
theorem vertexIso_comp_lowerSurgeryHom (v v' : PairVertex d m f P) (w : PairVertex d m f Q) :
    (vertexIso (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd) v v').hom ≫
      lowerSurgeryHom hk hd h v' w = lowerSurgeryHom hk hd h v w :=
  vertexIso_comp_lowExchangeHom _ v v' _

/-- The morphism of a surgery commutes with the identifications of the complexes of the second
pair. -/
theorem lowerSurgeryHom_comp_vertexIso (v : PairVertex d m f P) (w w' : PairVertex d m f Q) :
    lowerSurgeryHom hk hd h v w ≫ (vertexIso (isSidedClass_isPairSetting hk hd)
      (hasReferences_isPairSetting hk hd) w w').hom = lowerSurgeryHom hk hd h v w' := by
  have key : ∀ {b₀} (e : bodyCircles d m Q.upper = b₀)
      (hR : HasReferences m (IsPairSetting d m Q) (bodyCircles d m Q.lower) b₀),
      vertexIso (isSidedClass_isPairSetting hk hd) hR (w.renameUpper e) (w'.renameUpper e) =
        vertexIso (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd) w w' := by
    rintro _ rfl _
    rfl
  rw [← key (congrArg (bodyCircles d m) h.upper_eq)
    (isLowExchangeClass_isLowSurgeryFamily hk hd h).references_snd]
  exact lowExchangeHom_comp_vertexIso _ v _ _

/-- **The morphisms of surgeries are natural.** -/
theorem lowerSurgeryHom_comp_pairMap {g : Diffeo F F} {P' Q' : BodyPair F}
    (h' : P'.IsLowerSurgery Q') (hP : BodyPair.move g P = P') (hQ : BodyPair.move g Q = Q')
    (v : PairVertex d m f P) (w : PairVertex d m f Q) (v' : PairVertex d m f P')
    (w' : PairVertex d m f Q') :
    lowerSurgeryHom hk hd h v w ≫ (pairMap hk hd hQ w w').hom =
      (pairMap hk hd hP v v').hom ≫ lowerSurgeryHom hk hd h' v' w' := by
  have hX := apply_readMotion hk hd g
  have c₁ := carries_pair hk hd hX hP
  have c₂ := carries_pair hk hd hX hQ
  have key : ∀ {b₀ b₀'} (e : bodyCircles d m Q.upper = b₀) (e' : bodyCircles d m Q'.upper = b₀'),
      ∃ hc : (readMotion hk hd g).Carries m (pairTuples d m Q) (IsPairSetting d m Q)
        (bodyCircles d m Q.lower) b₀ (pairTuples d m Q') (IsPairSetting d m Q')
        (bodyCircles d m Q'.lower) b₀', ∀ hR hR', moveIso hc (isSidedClass_isPairSetting hk hd) hR
          (isSidedClass_isPairSetting hk hd) hR' (w.renameUpper e) (w'.renameUpper e') =
            pairMap hk hd hQ w w' := by
    rintro _ _ rfl rfl
    exact ⟨c₂, fun _ _ => rfl⟩
  obtain ⟨hc, e⟩ := key (congrArg (bodyCircles d m) h.upper_eq)
    (congrArg (bodyCircles d m) h'.upper_eq)
  rw [← e (isLowExchangeClass_isLowSurgeryFamily hk hd h).references_snd
    (isLowExchangeClass_isLowSurgeryFamily hk hd h').references_snd]
  refine lowExchangeHom_comp_moveIso (isLowExchangeClass_isLowSurgeryFamily hk hd h)
    (isLowExchangeClass_isLowSurgeryFamily hk hd h') c₁ hc (fun {a b c} hg =>
      (isAdmissibleFamily_iff hk 0).2 ?_) v _ v' _
  rw [show ![(readMotion hk hd g).family a, (readMotion hk hd g).family b,
    (readMotion hk hd g).family c] = fun x => (readMotion hk hd g).family (![a, b, c] x)
      from funext fun x => by fin_cases x <;> rfl]
  refine ((isAdmissibleFamily_iff hk 0).1 hg).map (readMotion hk hd g) fun i => ?_
  fin_cases i
  exacts [c₁.upper .refl, c₁.lower .refl, c₂.lower .refl]

end FurtherProofs.FloerNaturality
