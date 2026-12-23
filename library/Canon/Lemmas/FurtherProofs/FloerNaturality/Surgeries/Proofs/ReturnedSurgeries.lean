/-
A surgery of a pair of handlebodies followed by the surgery back.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.LoopClasses.Proofs.VertexLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.ReturnedExchanges.Proofs.MarkedTriples
import Canon.Lemmas.FurtherProofs.FloerNaturality.ReturnedExchanges.Proofs.ReturnedHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryPairs

/-!
# Surgeries there and back

One circle of the second handlebody of a pair is exchanged for a dual circle and back.  The
composite of the two morphisms is the action of the new circle.

## Main results

* `FurtherProofs.FloerNaturality.exchangeHom_comp_return`: exchanges there and back.
* `FurtherProofs.FloerNaturality.upperSurgeryHom_comp_return`: surgeries there and back.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Bruschlinsky FloerTheory.AbsoluteGrading FurtherProofs.InvolutiveCobordism
open FloerAnalysis.BDC (curveMap)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface}

/-- Windings in common have rational classes in common. -/
theorem familySpan_inf_le {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} (hk : D.k = 1)
    {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {V X Y : Body F} {i j l : Fin N}
    (hV : V.IsReadBy d (D.curve i)) (hX : X.IsReadBy d (D.curve j)) (hY : Y.IsReadBy d (D.curve l))
    (h : V.windings ⊓ Y.windings ≤ X.windings) :
    InvolutiveCobordism.familySpan hk m i ⊓ InvolutiveCobordism.familySpan hk m l ≤
      InvolutiveCobordism.familySpan hk m j := by
  have := D.isOfType.compactSpace
  have hS : _root_.Surface.IsOfType D.Surface D.d 0 0 :=
    (by have := D.d_add_one; omega : D.genus = D.d) ▸ D.isOfType
  exact systemSpan_inf_le _ hS _ fun L hL => rationalClass_mem_systemSpan _
    (hX.mem_windingSpan_iff.2 (h ⟨hV.mem_windingSpan_iff.1 hL.1, hY.mem_windingSpan_iff.1 hL.2⟩))

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {E : PointedDiagram} {m : Fin E.k} {f : Flavour}

section Classes

variable {S S' : TupleSystem E}
  {Q Q' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ b₀' : CircleFamily E}
  {R R' : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop}

/-- **An exchange and the exchange back**, as morphisms between transitive systems, when for some
families this is the action of a parity. -/
theorem exchangeHom_comp_return (hX : IsExchangeClass m f S S' Q Q' a₀ b₀ b₀' R)
    (hX' : IsExchangeClass m f S' S Q' Q a₀ b₀' b₀ R') {a b b' b'' : CircleFamily E}
    (hc : AreFamilies E ![a, b, b', b'']) (h : R ![a, b, b'] ![0, 1, 2])
    (h' : R' ![a, b', b''] ![0, 1, 2]) (h'' : Q f ![a, b, b''] {0} {1, 2})
    {Z : MarkedSurface E.Surface} {μ : (H1 E.Surface →ₗ[ℤ] ℤ) →+ ZMod 2}
    (H : ∀ (r : CirclePath S (hc.isDiagramFamily 0) (hc.isDiagramFamily 1)
      (hc.crosses 0 1 (by decide)) Z) (q : CirclePath S' (hc.isDiagramFamily 0)
      (hc.isDiagramFamily 2) (hc.crosses 0 2 (by decide)) Z)
      (t : CirclePath S (hc.isDiagramFamily 0) (hc.isDiagramFamily 3)
        (hc.crosses 0 3 (by decide)) Z) hk hS,
      turnHom (hX.isExchanged h) r q ≫ turnHom (hX'.isExchanged h') q t =
        upperHom (hX.isSided_fst.isSided h'') r t ≫ loopHom (D := withCircles (hc.isDiagramFamily 0)
          (hc.isDiagramFamily 3) (hc.crosses 0 3 (by decide))) μ m f hk hS t)
    (v : CircleVertex m f S Q a₀ b₀) (w : CircleVertex m f S' Q' a₀ b₀')
    (u : CircleVertex m f S Q a₀ b₀) :
    exchangeHom hX v w ≫ exchangeHom hX' w u =
      (vertexIso hX.isSided_fst hX.references_fst v u).hom ≫ u.loop μ hX.isSided_fst := by
  have hx := hc.crosses 0 1 (by decide)
  have hx' := hc.crosses 0 2 (by decide)
  have hx'' := hc.crosses 0 3 (by decide)
  obtain ⟨r⟩ : Nonempty (CirclePath S (hc.isDiagramFamily 0) (hc.isDiagramFamily 1) hx Z) :=
    nonempty_pathDatum _ _
  obtain ⟨q⟩ : Nonempty (CirclePath S' (hc.isDiagramFamily 0) (hc.isDiagramFamily 2) hx' Z) :=
    nonempty_pathDatum _ _
  obtain ⟨t⟩ : Nonempty (CirclePath S (hc.isDiagramFamily 0) (hc.isDiagramFamily 3) hx'' Z) :=
    nonempty_pathDatum _ _
  let s₁ : TurnVertex S S' R := ⟨a, b, b', _, _, _, hx, hx', h, Z, r, q⟩
  let s₂ : TurnVertex S' S R' := ⟨a, b', b'', _, _, _, hx', hx'', h', Z, q, t⟩
  let x := s₁.source hX
  let y := s₁.target hX
  let z := s₂.target hX'
  have e₁ : exchangeHom hX x y = s₁.hom hX := exchangeHom_eq_hom hX s₁
  have e₂ : exchangeHom hX' y z = s₂.hom hX' := exchangeHom_eq_hom hX' s₂
  have e₃ : (vertexIso hX.isSided_fst hX.references_fst x z).hom =
      upperHom (hX.isSided_fst.isSided h'') r t :=
    (isEdgeRelation_vertexIso hX.isSided_fst hX.references_fst).upper x t _ h''
  have key : exchangeHom hX x w ≫ exchangeHom hX' w z =
      (vertexIso hX.isSided_fst hX.references_fst x z).hom ≫ z.loop μ hX.isSided_fst := by
    rw [← vertexIso_comp_exchangeHom hX' w y z, ← Category.assoc]
    refine (congrArg (fun g : x.complex ⟶ y.complex => g ≫ exchangeHom hX' y z)
      (exchangeHom_comp_vertexIso hX x w y)).trans ?_
    rw [e₁, e₂, e₃]
    exact H r q t _ _
  have e₄ := loop_comp_vertexIso μ hX.isSided_fst hX.references_fst z u
  rw [← vertexIso_comp_exchangeHom hX v x w, ← exchangeHom_comp_vertexIso hX' w z u, Category.assoc,
    ← Category.assoc (exchangeHom hX x w), key, Category.assoc, e₄, ← Category.assoc,
    ← Category.assoc, vertexIso_comp, vertexIso_comp]

end Classes

variable {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
  {P Q : BodyPair F} {γ : SimpleClosedCurve (𝓡 2) F}
include hk hd

/-- **Circles of a pair for a surgery there and back**, with points in the parity of the new circle
that the first two families do not see. -/
theorem IsCircleExchange.exists_isSurgeryFamily (hγ : IsCircleExchange P.upper Q.upper γ) {g : ℕ}
    (hF : Surface.IsOfType F g 0 0) (hg : 1 < g) :
    ∃ (a b b' b'' : CircleFamily E) (hc : AreFamilies E ![a, b, b', b''])
      (Z : MarkedSurface E.Surface) (Δ : MultiAnalyticData hc.multi) (n : ℕ)
      (p : Fin n → E.Surface),
      IsSurgeryFamily d m P Q ![a, b, b', b''] ![0, 1, 2, 1] ∧ Even n ∧
      (∀ x, p x ∉ ⋃ e, familySet hc.multi.curve e) ∧ PairOff hc.multi 0 1 p ∧
      HasParity (curveParity hk d (degree (curveMap γ))) a b'' p ∧
      (∀ y ∈ torsionGenerators (markedMulti hc.multi Z) m 1 2,
        ∀ z ∈ torsionGenerators (markedMulti hc.multi Z) m 2 3, ∀ v,
          Nonempty ((markedMulti hc.multi Z).TriClass y z v) →
            v ∈ torsionGenerators (markedMulti hc.multi Z) m 1 3) ∧
      HasLoopImage (markedMultiData Z Δ) m (show (1 : Fin 4) ≠ 2 by decide)
        (show (2 : Fin 4) ≠ 3 by decide) (show (1 : Fin 4) ≠ 3 by decide) (Z.map ∘ p) := by
  obtain ⟨c, hc, Z, k, q, Δ, hadm, h₀, h₁, h₂, hr, hprod, hi⟩ := hγ.exists_hasLoopImage hk hd hF hg
  -- one more family
  have hsm := fun a => (hc.isDiagramFamily a).isSmoothEmbedding
  have hS : IsSurgeryFamily d m P Q c ![1, 1, 2] := ⟨hc, hadm, fun a => by
    fin_cases a
    exacts [h₀.areEquivalentFamilies_bodyCircles hk hd (hsm 0),
      h₁.areEquivalentFamilies_bodyCircles hk hd (hsm 1),
      h₂.areEquivalentFamilies_bodyCircles hk hd (hsm 2)]⟩
  obtain ⟨a, ha, -⟩ := hS.exists_common hS hk (isSystem_exchangeSides P Q hk hd 0)
  have hS' : IsSurgeryFamily d m P Q ![a, c 1, c 2, c 0] ![0, 1, 2, 1] := by
    have h := ha.comp hk (e := ![3, 1, 2, 0]) (by decide) (by norm_num)
    convert h using 1 <;> funext x <;> fin_cases x <;> rfl
  have hc₁ := hS'.choose
  obtain ⟨Δ₁⟩ := hc₁.multi.nonempty_multiAnalyticData
  -- points that the first two families do not see
  obtain ⟨n, p, hn, hp, hpair, hμ⟩ := exists_pairOff_hasParity (M := hc₁.multi) 3
    (curveParity hk d (degree (curveMap γ)))
  refine ⟨a, c 1, c 2, c 0, hc₁, Z, Δ₁, n, p, hS', hn, hp, hpair 0 (by decide) 1 (by decide),
    (hμ 0 (by decide)).2, hr.mem_torsion, ?_⟩
  refine hasLoopImage_cons (hi.of_hasParity hprod hr.notMem (by decide) (fun x hx => hp x ?_)
    ((Fintype.card_fin n).symm ▸ hn) (hr.hasParity hk hγ h₀ h₂) (hμ 1 (by decide)).1) hprod hc₁ Δ₁
      (notMem_familySet_marked (M := hc₁.multi) hp Z)
  obtain ⟨e, he⟩ := mem_iUnion.1 hx
  fin_cases e
  exacts [mem_iUnion.2 ⟨3, he⟩, mem_iUnion.2 ⟨1, he⟩, mem_iUnion.2 ⟨2, he⟩]

/-- **A surgery there and back** is the action of the new circle. -/
theorem upperSurgeryHom_comp_return (h : P.IsUpperSurgery Q) (h' : Q.IsUpperSurgery P)
    (hγ : IsCircleExchange P.upper Q.upper γ)
    (hle : P.lower.windings ⊓ Q.upper.windings ≤ P.upper.windings) {g : ℕ}
    (hF : Surface.IsOfType F g 0 0) (hg : 1 < g) (v v' : PairVertex d m f P)
    (w : PairVertex d m f Q) :
    upperSurgeryHom hk hd h v w ≫ upperSurgeryHom hk hd h' w v' =
      (vertexIso (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd) v v').hom ≫
        v'.loop (curveParity hk d (degree (curveMap γ))) (isSidedClass_isPairSetting hk hd) := by
  obtain ⟨a, b, b', b'', hc, Z, Δ, n, p, hS, hn, hp, hpair, hμ, htors, hi⟩ :=
    hγ.exists_isSurgeryFamily hk hd hF hg
  obtain ⟨_, hadm, hj⟩ := id hS
  -- the exchanges
  have r₀ : P.lower.IsReadBy d (hc.multi.curve 0) :=
    Body.isReadBy_of_bodyCircles hk hd P.exists_lower (hc.isDiagramFamily 0) (hj 0)
  have r₁ : P.upper.IsReadBy d (hc.multi.curve 1) :=
    Body.isReadBy_of_bodyCircles hk hd P.exists_upper (hc.isDiagramFamily 1) (hj 1)
  have r₂ : Q.upper.IsReadBy d (hc.multi.curve 2) :=
    Body.isReadBy_of_bodyCircles hk hd Q.exists_upper (hc.isDiagramFamily 2) (hj 2)
  have r₃ : P.upper.IsReadBy d (hc.multi.curve 3) :=
    Body.isReadBy_of_bodyCircles hk hd P.exists_upper (hc.isDiagramFamily 3) (hj 3)
  have hread : ∀ x, ((![P.lower, P.upper, Q.upper] : Fin 3 → Body F)
      ((![0, 1, 2, 1] : Fin 4 → Fin 3) x)).IsReadBy d (hc.multi.curve x) := fun x => by
    fin_cases x
    exacts [r₀, r₁, r₂, r₃]
  have hread' : ∀ x, ((![P.lower, Q.upper, P.upper] : Fin 3 → Body F)
      ((![0, 2, 1, 2] : Fin 4 → Fin 3) x)).IsReadBy d (hc.multi.curve x) := fun x => by
    fin_cases x
    exacts [r₀, r₁, r₂, r₃]
  have H := h.isSurgery.isExchangeRule (D := hc.multi) hk hadm hd hread f
  have H' := (h.lower_eq ▸ h'.isSurgery : IsSurgery P.lower Q.upper P.upper).isExchangeRule
    (D := hc.multi) hk hadm hd hread' f
  have T := h.isSurgery.isTorsionExchange (D := markedMulti hc.multi Z) hk
    (isAdmissible_marked hadm Z) (hd.marked (D := hc.multi) Z) fun x =>
      (hread x).marked (D := hc.multi) Z
  have key : ∀ {a₀} (e : bodyCircles d m Q.lower = a₀),
      ∃ hX : IsExchangeClass m f (pairTuples d m Q) (pairTuples d m P) (IsPairSetting d m Q)
        (IsPairSetting d m P) a₀ (bodyCircles d m Q.upper) (bodyCircles d m P.upper)
        (IsSurgeryFamily d m Q P), exchangeHom hX (w.rename e)
          (v'.rename ((congrArg (bodyCircles d m) h'.lower_eq).trans e)) =
            upperSurgeryHom hk hd h' w v' := by
    rintro _ rfl
    exact ⟨_, rfl⟩
  obtain ⟨hX', e⟩ := key (congrArg (bodyCircles d m) h.lower_eq)
  have hX := isExchangeClass_isSurgeryFamily (f := f) hk hd h
  rw [← e]
  have h₁ : IsSurgeryFamily d m P Q ![a, b, b'] ![0, 1, 2] :=
    hX.triple hS (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
  have h₂ : IsSurgeryFamily d m Q P ![a, b', b''] ![0, 1, 2] := by
    rw [IsSurgeryFamily, exchangeSides, h.lower_eq]
    exact hS.triple hk (i := 0) (j := 2) (l := 3) (by decide) (by decide) (by decide)
  have h₃ : IsPairSetting d m P f ![a, b, b''] {0} {1, 2} :=
    hX.triple_fst (hX.triple hS (i := 0) (j := 1) (l := 3) (by decide) (by decide) (by decide))
      (by simp) (by simp)
  have hS := hX.isExchanged hS
  refine exchangeHom_comp_return hX hX' hc (Z := Z) h₁ h₂ h₃ (fun r q t hk' _ => ?_) v _ v'
  exact T.comp_eq_loopHom (M := hc.multi) (i := 0) (j := 1) (l := 2) (o := 3) (hij := by decide)
    (hjl := by decide) (hlo := by decide) (hil := by decide) (hjo := by decide) (hio := by decide)
    (hk := hk') (hS := hS.isDiscSetting_fst rfl rfl) (hS' := hS.isDiscSetting_snd rfl rfl) rfl rfl
    rfl rfl (familySpan_inf_le (D := markedMulti hc.multi Z) hk (r₀.marked (D := hc.multi) Z)
      (r₁.marked (D := hc.multi) Z) (r₂.marked (D := hc.multi) Z) hle)
    htors hp ((Fintype.card_fin n).symm ▸ hn) hμ hpair hi
    (H.corner 0 rfl 1 rfl 2 rfl (by decide)) (H'.corner 0 rfl 2 rfl 3 rfl (by decide))
    (H.fst.isTopCorner (i := 0) (j := 1) (l := 3) (by rfl) (by decide) (by rfl) (by rfl))
    (h.left.gens_eq hk hd hc (by decide) (hj 0) (hj 1))
    (h.right.gens_eq hk hd hc (by decide) (h.lower_eq ▸ hj 0) (hj 2))
    (h.left.gens_eq hk hd hc (by decide) (hj 0) (hj 3))
    (isRuleHom_turnMaps hc (i := 0) (j := 1) (l := 2) (hX.isExchanged h₁))
    (isRuleHom_turnMaps hc (i := 0) (j := 2) (l := 3) (hX'.isExchanged h₂))
    (isRuleHom_upperMaps hc (i := 0) (j := 1) (l := 3) (hX.isSided_fst.isSided h₃)) r q t

end FurtherProofs.FloerNaturality
