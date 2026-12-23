/-
The morphism of an exchange of pairs of handlebodies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.MovedExchanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairExchanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairMaps

/-!
# The morphism of an exchange of pairs

Let some circles of the second handlebody of a pair be exchanged for dual circles that bound in the
first one.  The triangle maps of the families of circles of the three handlebodies are one morphism
between the complexes of the two pairs.  For the exchange of no circles it is the identification of
the complexes of one pair, and it commutes with diffeomorphisms of the based surface.

## Main definitions

* `FurtherProofs.FloerNaturality.IsExchangeFamily`: circles of the three handlebodies.
* `FurtherProofs.FloerNaturality.rightHom`: the morphism.

## Main results

* `FurtherProofs.FloerNaturality.isExchangeClass_isExchangeFamily`: the circles are a class of
  exchanges.
* `FurtherProofs.FloerNaturality.vertexIso_comp_rightHom`,
  `FurtherProofs.FloerNaturality.rightHom_comp_vertexIso`: it is a map of transitive systems.
* `FurtherProofs.FloerNaturality.rightHom_refl`: the exchange of no circles.
* `FurtherProofs.FloerNaturality.rightHom_comp_pairMap`: the morphisms are natural.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **The morphism of exchanges** from a handlebody to itself is the identification, when three of
the families are a setting. -/
theorem exchangeHom_eq_vertexIso {E : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k}
    {f : Flavour} {S : TupleSystem E} {Q : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) →
      Set (Fin N) → Set (Fin N) → Prop} {a₀ b₀ : CircleFamily E}
    {R : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop}
    (hX : IsExchangeClass m f S S Q Q a₀ b₀ b₀ R) {a b b' : CircleFamily E}
    (h : R ![a, b, b'] ![0, 1, 2]) (hs : Q .minus ![a, b, b'] {0} {1, 2})
    (v w : CircleVertex m f S Q a₀ b₀) :
    exchangeHom hX v w = (vertexIso hX.isSided_fst hX.references_fst v w).hom := by
  have hm := (hX.isExchanged h).choose
  have hs' := hX.isSided_fst.of_minus (f := f) hs
  have H := hX.isSided_fst.isSided hs'
  obtain ⟨Δ, r, q, φ, hr, hq, hφ⟩ := H.choose_spec.hasMaps_upper (i := 0) (j := 1) (l := 2)
    (hij := by decide) (hjl := by decide) (hil := by decide) (by simp) (by simp)
    (.refl E.Surface)
  let u : CircleVertex m f S Q a₀ b₀ := ⟨a, b, hm.isDiagramFamily 0, hm.isDiagramFamily 1,
    hm.crosses 0 1 (by decide), hX.related h 0, hX.related h 1,
    hX.isSided_fst.pair hs' (i := 0) (j := 1) (by decide) (by simp) (by simp), _, r⟩
  let t : CircleVertex m f S Q a₀ b₀ := ⟨a, b', hm.isDiagramFamily 0, hm.isDiagramFamily 2,
    hm.crosses 0 2 (by decide), hX.related h 0, hX.related h 2,
    hX.isSided_fst.pair hs' (i := 0) (j := 2) (by decide) (by simp) (by simp), _, q⟩
  have key : exchangeHom hX u t = (vertexIso hX.isSided_fst hX.references_fst u t).hom := by
    obtain ⟨k, e⟩ : ∃ k, exchangeHom hX u t = VariableComplex.homMk φ k :=
      exchangeHom_eq_homMk hX hm (i := 0) (j := 1) (l := 2) h (by decide) (by decide) (by decide) hr
        hq hφ
    obtain ⟨k', e'⟩ := upperHom_eq_homMk hm (i := 0) (j := 1) (l := 2) H (by decide) (by decide)
      (by decide) hr hq hφ
    exact e.trans (e'.symm.trans
      ((isEdgeRelation_vertexIso hX.isSided_fst hX.references_fst).upper u q H hs').symm)
  rw [← vertexIso_comp_exchangeHom hX v u, ← exchangeHom_comp_vertexIso hX u t, key,
    vertexIso_comp, vertexIso_comp]

open BasedSurface

variable {F : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {m : Fin E.k} {P Q : BodyPair F} {f : Flavour}

variable (d m P Q) in
/-- Circles of the common first handlebody of two pairs, where `σ a = 0`, and of the second ones of
the two pairs, with guarded periodic domains. -/
def IsExchangeFamily {N : ℕ} (c : Fin N → CircleFamily E) (σ : Fin N → Fin 3) : Prop :=
  ∃ χ ∈ pairPairings d Q, IsGuardedFamily χ m (exchangeSides d m P Q) 0 c σ

/-- **Guarded families of several handlebodies** are carried along. -/
theorem IsGuardedFamily.map {ι : Type*} {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ}
    {β β' : ι → CircleFamily E} {o : ι} {N : ℕ} {c : Fin N → CircleFamily E} {σ : Fin N → ι}
    (h : IsGuardedFamily χ m β o c σ) (X : SurfaceMotion E)
    (hβ : ∀ i, AreEquivalentFamilies (E.w m) (β' i) (X.family (β i))) :
    IsGuardedFamily (X.push χ) m β' o (fun a => X.family (c a)) σ where
  areFamilies := X.areFamilies h.areFamilies
  joined a := (hβ _).trans (X.areEquivalentFamilies (h.joined a))
  isGuarded := h.isGuarded.map X

/-- A vertex for lower circles with another name. -/
abbrev CircleVertex.rename {S : TupleSystem E} {R : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) →
      Set (Fin N) → Set (Fin N) → Prop} {a₀ a₁ b₀ : CircleFamily E}
    (v : CircleVertex m f S R a₀ b₀) (h : a₀ = a₁) : CircleVertex m f S R a₁ b₀ :=
  { v with related_lower := h ▸ v.related_lower }

variable [Fact (1 ≤ (3 : ℝ≥0∞))] (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)

section Classes

variable {R R' : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop}
  (hX : IsExchangeClass m f (pairTuples d m P) (pairTuples d m Q) (IsPairSetting d m P)
    (IsPairSetting d m Q) (bodyCircles d m P.lower) (bodyCircles d m P.upper)
    (bodyCircles d m Q.upper) R) (e : Q.lower = P.lower)

/-- Morphisms of exchanges between pairs with the same first handlebody commute with the
identifications of the complexes of the second pair. -/
theorem exchangeHom_rename_comp_vertexIso (v : PairVertex d m f P) (w w' : PairVertex d m f Q) :
    exchangeHom hX v (w.rename (congrArg (bodyCircles d m) e)) ≫ (vertexIso
      (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd) w w').hom =
        exchangeHom hX v (w'.rename (congrArg (bodyCircles d m) e)) := by
  have key : ∀ {a₀} (e : bodyCircles d m Q.lower = a₀)
      (hR : HasReferences m (IsPairSetting d m Q) a₀ (bodyCircles d m Q.upper)),
      vertexIso (isSidedClass_isPairSetting hk hd) hR (w.rename e) (w'.rename e) =
        vertexIso (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd) w w' := by
    rintro _ rfl _
    rfl
  rw [← key (congrArg (bodyCircles d m) e) hX.references_snd]
  exact exchangeHom_comp_vertexIso _ v _ _

/-- Morphisms of exchanges between pairs with the same first handlebody are natural when the image
of a family of the first class is in the second one. -/
theorem exchangeHom_rename_comp_pairMap {g : Diffeo F F} {P' Q' : BodyPair F}
    (hX' : IsExchangeClass m f (pairTuples d m P') (pairTuples d m Q') (IsPairSetting d m P')
      (IsPairSetting d m Q') (bodyCircles d m P'.lower) (bodyCircles d m P'.upper)
      (bodyCircles d m Q'.upper) R') (e' : Q'.lower = P'.lower) (hP : BodyPair.move g P = P')
    (hQ : BodyPair.move g Q = Q') (hR : ∀ {a b c}, R ![a, b, c] ![0, 1, 2] →
      R' (fun x => (readMotion hk hd g).family (![a, b, c] x)) ![0, 1, 2]) (v : PairVertex d m f P)
    (w : PairVertex d m f Q) (v' : PairVertex d m f P') (w' : PairVertex d m f Q') :
    exchangeHom hX v (w.rename (congrArg (bodyCircles d m) e)) ≫ (pairMap hk hd hQ w w').hom =
      (pairMap hk hd hP v v').hom ≫
        exchangeHom hX' v' (w'.rename (congrArg (bodyCircles d m) e')) := by
  have hg := apply_readMotion hk hd g
  have c₂ := carries_pair hk hd hg hQ
  have key : ∀ {a₀ a₀'} (e : bodyCircles d m Q.lower = a₀) (e' : bodyCircles d m Q'.lower = a₀'),
      ∃ hc : (readMotion hk hd g).Carries m (pairTuples d m Q) (IsPairSetting d m Q) a₀
        (bodyCircles d m Q.upper) (pairTuples d m Q') (IsPairSetting d m Q') a₀'
        (bodyCircles d m Q'.upper), ∀ hR hR', moveIso hc (isSidedClass_isPairSetting hk hd) hR
          (isSidedClass_isPairSetting hk hd) hR' (w.rename e) (w'.rename e') =
            pairMap hk hd hQ w w' := by
    rintro _ _ rfl rfl
    exact ⟨c₂, fun _ _ => rfl⟩
  obtain ⟨hc, h⟩ := key (congrArg (bodyCircles d m) e) (congrArg (bodyCircles d m) e')
  rw [← h hX.references_snd hX'.references_snd]
  refine exchangeHom_comp_moveIso hX hX' (carries_pair hk hd hg hP) hc (fun {a b c} hc => ?_) v _ v'
    _
  rw [show ![(readMotion hk hd g).family a, (readMotion hk hd g).family b,
    (readMotion hk hd g).family c] = fun x => (readMotion hk hd g).family (![a, b, c] x)
      from funext fun x => by fin_cases x <;> rfl]
  exact hR hc

end Classes

variable (h : P.IsExchange Q)
include hk hd h

/-- The circles of the three handlebodies have exchanges. -/
theorem IsExchangeFamily.isExchanged {N : ℕ} {c : Fin N → CircleFamily E} {σ : Fin N → Fin 3} :
    IsExchangeFamily d m P Q c σ → IsExchanged m f (pairTuples d m P) (pairTuples d m Q) c σ :=
  fun ⟨_, hχ, hg⟩ => ⟨hg.areFamilies, _, fun a b _ hb => by simp only [hb]; rfl,
    fun a b _ hb => by simp only [hb]; rfl, (isExchangeSetting_exchangeTuples hk hd h hχ hg
      f).isExchangeRule (haveTops_exchangeSides hk hd h hχ hg)⟩

/-- **The circles of the three handlebodies** are a class of exchanges. -/
theorem isExchangeClass_isExchangeFamily : IsExchangeClass m f (pairTuples d m P) (pairTuples d m Q)
    (IsPairSetting d m P) (IsPairSetting d m Q) (bodyCircles d m P.lower) (bodyCircles d m P.upper)
    (bodyCircles d m Q.upper) (IsExchangeFamily d m P Q) where
  nonempty := by
    obtain ⟨χ, hχ⟩ := nonempty_pairPairings Q hk (d := d)
    obtain ⟨a, b, b', hg⟩ := exists_isGuardedFamily (o := 0) (i := 1) (j := 2) hk
      hχ.choose_spec.2.apply_realClass (isSystem_exchangeSides P Q hk hd) (by decide)
    exact ⟨_, χ, hχ, hg⟩
  isSided_fst := isSidedClass_isPairSetting hk hd
  isSided_snd := isSidedClass_isPairSetting hk hd
  references_fst := hasReferences_isPairSetting hk hd
  references_snd := h.lower_eq ▸ hasReferences_isPairSetting hk hd
  isExchanged hc := hc.isExchanged hk hd h
  transport_comp hc := transport_comp_turnHom _ (hc.isExchanged hk hd h)
  fst := fun ⟨χ, hχ, hg⟩ => ⟨χ, h.pairPairings_subset hχ, hg.isGuardedSetting (i := 1) (by decide)⟩
  snd := fun ⟨χ, hχ, hg⟩ => ⟨χ, hχ, h.lower_eq ▸ hg.isGuardedSetting (i := 2) (by decide)⟩
  related := fun ⟨_, _, hg⟩ => hg.joined
  comp := fun ⟨χ, hχ, hg⟩ he hn => ⟨χ, hχ, hg.comp he hn⟩
  exists_common := fun ⟨χ, hχ, hg⟩ ⟨χ', hχ', hg'⟩ i =>
    let ⟨b, hb, hb'⟩ := hg.exists_common hg' hk hχ.choose_spec.2.apply_realClass
      hχ'.choose_spec.2.apply_realClass (isSystem_exchangeSides P Q hk hd i)
    ⟨b, ⟨χ, hχ, hb⟩, χ', hχ', hb'⟩

/-- **The morphism of an exchange of pairs.** -/
def rightHom (v : PairVertex d m f P) (w : PairVertex d m f Q) : v.complex ⟶ w.complex :=
  exchangeHom (isExchangeClass_isExchangeFamily hk hd h) v
    (w.rename (congrArg (bodyCircles d m) h.lower_eq))

/-- **The morphism of an exchange of pairs** commutes with the identifications of the complexes of
the first pair. -/
theorem vertexIso_comp_rightHom (v v' : PairVertex d m f P) (w : PairVertex d m f Q) :
    (vertexIso (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd) v v').hom ≫
      rightHom hk hd h v' w = rightHom hk hd h v w :=
  vertexIso_comp_exchangeHom _ v v' _

/-- **The morphism of an exchange of pairs** commutes with the identifications of the complexes of
the second pair. -/
theorem rightHom_comp_vertexIso (v : PairVertex d m f P) (w w' : PairVertex d m f Q) :
    rightHom hk hd h v w ≫ (vertexIso (isSidedClass_isPairSetting hk hd)
      (hasReferences_isPairSetting hk hd) w w').hom = rightHom hk hd h v w' :=
  exchangeHom_rename_comp_vertexIso hk hd _ h.lower_eq v w w'

omit h in
/-- **The exchange of no circles** is the identification of the complexes of the pair. -/
theorem rightHom_refl (h : P.IsExchange P) (v w : PairVertex d m f P) :
    rightHom hk hd h v w = (vertexIso (isSidedClass_isPairSetting hk hd)
      (hasReferences_isPairSetting hk hd) v w).hom := by
  obtain ⟨χ, hχ⟩ := nonempty_pairPairings P hk (d := d)
  obtain ⟨a, b, b', hg⟩ := exists_isGuardedFamily (o := 0) (i := 1) (j := 2) hk
    hχ.choose_spec.2.apply_realClass (isSystem_exchangeSides P P hk hd) (by decide)
  refine exchangeHom_eq_vertexIso (isExchangeClass_isExchangeFamily hk hd h) ⟨χ, hχ, hg⟩
    ⟨χ, hχ, hg.areFamilies, by simp, by rintro _ rfl; exact hg.joined 0, ?_, ?_⟩ v w
  · rintro _ (rfl | rfl)
    exacts [hg.joined 1, hg.joined 2]
  · convert hg.isGuarded using 1 <;> ext i <;> fin_cases i <;> simp

/-- **The morphisms of exchanges of pairs are natural.** -/
theorem rightHom_comp_pairMap {g : Diffeo F F} {P' Q' : BodyPair F} (h' : P'.IsExchange Q')
    (hP : BodyPair.move g P = P') (hQ : BodyPair.move g Q = Q') (v : PairVertex d m f P)
    (w : PairVertex d m f Q) (v' : PairVertex d m f P') (w' : PairVertex d m f Q') :
    rightHom hk hd h v w ≫ (pairMap hk hd hQ w w').hom =
      (pairMap hk hd hP v v').hom ≫ rightHom hk hd h' v' w' := by
  have hX := apply_readMotion hk hd g
  refine exchangeHom_rename_comp_pairMap hk hd _ h.lower_eq
    (isExchangeClass_isExchangeFamily hk hd h') h'.lower_eq hP hQ (fun ⟨χ, hχ, hg⟩ =>
      ⟨_, push_mem_pairPairings hX hQ hχ, hg.map _ fun i => ?_⟩) v w v' w'
  have c₁ := carries_pair hk hd hX hP
  fin_cases i
  exacts [c₁.lower .refl, c₁.upper .refl, (carries_pair hk hd hX hQ).upper .refl]

end FurtherProofs.FloerNaturality
