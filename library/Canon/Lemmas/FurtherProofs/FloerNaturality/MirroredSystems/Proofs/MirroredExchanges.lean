/-
Diffeomorphisms that reverse the orientation carry exchanges of upper circles to those of lower
circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.LowExchangeHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.MirroredSystem

/-!
# Mirrored exchanges

A diffeomorphism of the surface of a diagram that reverses the orientation and carries the families
of circles of a class of exchanges of upper circles to those of a class of exchanges of lower
circles commutes with the morphisms of exchanges, and conversely.

## Main results

* `FurtherProofs.FloerNaturality.exchangeHom_comp_mirrorIso`: exchanges of upper circles.
* `FurtherProofs.FloerNaturality.lowExchangeHom_comp_mirrorIso`: exchanges of lower circles.
-/

open CategoryTheory HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
  FurtherTheory.FloerNaturality
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {m : Fin E.k} {f : Flavour} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {X : SurfaceMirror E} {S T S' T' : TupleSystem E}
  {Q U Q' U' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ c₀ a₀' b₀' c₀' : CircleFamily E}
  {R R' : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop}

/-- **Exchanges of upper circles** become exchanges of lower circles. -/
theorem exchangeHom_comp_mirrorIso (hR : IsExchangeClass m f S T Q U a₀ b₀ c₀ R)
    (hR' : IsLowExchangeClass m S' T' Q' U' b₀' c₀' a₀' R')
    (hX : X.Carries m S Q a₀ b₀ S' Q' b₀' a₀') (hX' : X.Carries m T U a₀ c₀ T' U' c₀' a₀')
    (hm : ∀ {a b c}, R ![a, b, c] ![0, 1, 2] →
      R' ![X.family a, X.family b, X.family c] ![0, 1, 2])
    (v : CircleVertex m f S Q a₀ b₀) (w : CircleVertex m f T U a₀ c₀)
    (v' : CircleVertex m f S' Q' b₀' a₀') (w' : CircleVertex m f T' U' c₀' a₀') :
    exchangeHom hR v w ≫ (mirrorIso hX' hR'.isSided_snd hR.isSided_snd hR.references_snd
        hR'.references_snd w w').hom =
      (mirrorIso hX hR'.isSided_fst hR.isSided_fst hR.references_fst hR'.references_fst v v').hom ≫
        lowExchangeHom hR' v' w' := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, h, Y, r, q⟩ := (TurnVertex.nonempty hR).some
  obtain ⟨hm₁, -⟩ := hR.isExchanged h
  have h' := hR'.isExchanged f (hm h)
  rw [show ![X.family a, X.family b, X.family c] = fun x => X.family (![a, b, c] x)
    from funext fun x => by fin_cases x <;> rfl] at h'
  obtain ⟨hm₂, G, h₁, h₂, H⟩ := h'
  have H' := H.corner 2 rfl 1 rfl 0 rfl (by decide)
  rw [← h₁ 1 0 rfl rfl, ← h₂ 2 0 rfl rfl] at H'
  let u : CircleVertex m f S Q a₀ b₀ := ⟨a, b, ha, hb, hab, hR.related h 0, hR.related h 1,
    hR.isSided_fst.pair (hR.isSided_fst.of_minus (hR.fst h)) (i := 0) (j := 1) (by decide) rfl rfl,
    _, r⟩
  let t : CircleVertex m f T U a₀ c₀ := ⟨a, c, ha, hc, hac, hR.related h 0, hR.related h 2,
    hR.isSided_snd.pair (hR.isSided_snd.of_minus (hR.snd h)) (i := 0) (j := 2) (by decide) rfl rfl,
    _, q⟩
  -- a triangle map of the images and its conjugate
  obtain ⟨Δ'⟩ := nonempty_multiAnalyticData hm₂.multi
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Y Δ') (show (1 : Fin 3) ≠ 0 by decide)
  obtain ⟨V, hV⟩ := exists_regularPath (markedMultiData Y Δ') (show (2 : Fin 3) ≠ 0 by decide)
  obtain ⟨ψ, φ', hψ, hφ'⟩ := H'.exists_isLowerMap hP hV
  obtain ⟨Δ, φ, hP₁, hV₁, hφ, e⟩ := exists_isTurnRule_mirrored X.det_neg rfl X.comp_w hm₁ hm₂
    (i := 0) (j := 1) (l := 2) (njl := by decide) (e := hX.equiv u) (fun _ => rfl)
    (e' := hX'.equiv t) (fun _ => rfl) (H'.product Y) hP hV ⟨ψ, hψ, hφ'⟩
  let r' : CirclePath S' (X.isDiagramFamily hb) (X.isDiagramFamily ha) (X.crosses ha hb hab) Y :=
    ⟨_, lowPathOf _ hP⟩
  let q' : CirclePath T' (X.isDiagramFamily hc) (X.isDiagramFamily ha) (X.crosses ha hc hac) Y :=
    ⟨_, lowPathOf _ hV⟩
  obtain ⟨r₁, er⟩ := exists_circlePath_conj X.det_neg rfl X.comp_w (e := hX.equiv u) (fun _ => rfl)
    r'
  obtain ⟨q₁, eq⟩ := exists_circlePath_conj X.det_neg rfl X.comp_w (e := hX'.equiv t) (fun _ => rfl)
    q'
  let M : MirroredPath X S' u := ⟨Y, r', r₁, er⟩
  let M' : MirroredPath X T' t := ⟨Y, q', q₁, eq⟩
  rw [← show r₁.2.1 = (conjStructures P :) from er] at hP₁ hφ
  rw [← show q₁.2.1 = (conjStructures V :) from eq] at hV₁ hφ
  obtain ⟨k, e₁⟩ : ∃ k, exchangeHom hR M.source M'.source = VariableComplex.homMk φ k :=
    exchangeHom_eq_homMk hR hm₁ (i := 0) (j := 1) (l := 2) h (by decide) (by decide) (by decide)
      hP₁ hV₁ hφ
  obtain ⟨k', e₂⟩ : ∃ k', lowExchangeHom hR' (M.target hX hR'.isSided_fst)
      (M'.target hX' hR'.isSided_snd) = VariableComplex.homMk φ' k' :=
    lowExchangeHom_eq_homMk hR' hm₂ (i := 2) (j := 1) (l := 0) (hm h) (by decide) (by decide)
      (by decide) (r := r') (q := q') r'.2.2.1 q'.2.2.1 ⟨ψ, hψ, hφ'⟩
  have key : exchangeHom hR M.source M'.source ≫ M'.hom hX' hR'.isSided_snd =
      M.hom hX hR'.isSided_fst ≫
        lowExchangeHom hR' (M.target hX hR'.isSided_fst) (M'.target hX' hR'.isSided_snd) := by
    rw [e₁, e₂]
    refine (VariableComplex.homMk_comp _ _).trans (Eq.trans ?_
      (VariableComplex.homMk_comp _ _).symm)
    congr 1
    exact e.symm
  rw [mirrorIso_eq hX _ _ _ _ v v' M, mirrorIso_eq hX' _ _ _ _ w w' M']
  change exchangeHom hR v w ≫ (vertexIso _ _ w M'.source).hom ≫ M'.hom hX' hR'.isSided_snd ≫
      (vertexIso _ _ (M'.target hX' hR'.isSided_snd) w').hom =
    ((vertexIso _ _ v M.source).hom ≫ M.hom hX hR'.isSided_fst ≫
      (vertexIso _ _ (M.target hX hR'.isSided_fst) v').hom) ≫ lowExchangeHom hR' v' w'
  rw [Category.assoc, Category.assoc, vertexIso_comp_lowExchangeHom, ← Category.assoc,
    exchangeHom_comp_vertexIso, ← vertexIso_comp_exchangeHom hR v M.source, Category.assoc,
    ← Category.assoc (exchangeHom hR M.source M'.source), key, Category.assoc,
    lowExchangeHom_comp_vertexIso]

/-- **Exchanges of lower circles** become exchanges of upper circles. -/
theorem lowExchangeHom_comp_mirrorIso (hR : IsLowExchangeClass m S T Q U a₀ c₀ b₀ R)
    (hR' : IsExchangeClass m f S' T' Q' U' b₀' a₀' c₀' R')
    (hX : X.Carries m S Q a₀ b₀ S' Q' b₀' a₀') (hX' : X.Carries m T U c₀ b₀ T' U' b₀' c₀')
    (hm : ∀ {a b c}, R ![a, b, c] ![0, 1, 2] →
      R' ![X.family a, X.family b, X.family c] ![0, 1, 2])
    (v : CircleVertex m f S Q a₀ b₀) (w : CircleVertex m f T U c₀ b₀)
    (v' : CircleVertex m f S' Q' b₀' a₀') (w' : CircleVertex m f T' U' b₀' c₀') :
    lowExchangeHom hR v w ≫ (mirrorIso hX' hR'.isSided_snd hR.isSided_snd hR.references_snd
        hR'.references_snd w w').hom =
      (mirrorIso hX hR'.isSided_fst hR.isSided_fst hR.references_fst hR'.references_fst v v').hom ≫
        exchangeHom hR' v' w' := by
  obtain ⟨b, a, c, hb, ha, hc, hab, hcb, h, Y, r, q⟩ := (LowTurnVertex.nonempty hR).some
  obtain ⟨hm₁, -⟩ := hR.isExchanged f h
  have h' := hR'.isExchanged (hm h)
  rw [show ![X.family b, X.family a, X.family c] = fun x => X.family (![b, a, c] x)
    from funext fun x => by fin_cases x <;> rfl] at h'
  obtain ⟨hm₂, G, h₁, h₂, H⟩ := h'
  have H' := H.corner 0 rfl 1 rfl 2 rfl (by decide)
  have hG := H'.product Y
  rw [← h₁ 0 1 rfl rfl, ← h₂ 0 2 rfl rfl] at hG
  let u : CircleVertex m f S Q a₀ b₀ := ⟨a, b, ha, hb, hab, hR.related h 1, hR.related h 0,
    hR.isSided_fst.pair (hR.isSided_fst.of_minus (hR.fst h)) (i := 1) (j := 0) (by decide) rfl rfl,
    _, r⟩
  let t : CircleVertex m f T U c₀ b₀ := ⟨c, b, hc, hb, hcb, hR.related h 2, hR.related h 0,
    hR.isSided_snd.pair (hR.isSided_snd.of_minus (hR.snd h)) (i := 2) (j := 0) (by decide) rfl rfl,
    _, q⟩
  -- a triangle map of the images and its conjugate
  obtain ⟨Δ'⟩ := nonempty_multiAnalyticData hm₂.multi
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Y Δ') (show (0 : Fin 3) ≠ 1 by decide)
  obtain ⟨V, hV⟩ := exists_regularPath (markedMultiData Y Δ') (show (0 : Fin 3) ≠ 2 by decide)
  obtain ⟨ψ, φ', hψ, hφ'⟩ := H'.exists_isUpperMap (S₁ := hm₂.gens S' 0 1) (S₃ := hm₂.gens T' 0 2)
    hP hV
  obtain ⟨Δ, φ, hP₁, hV₁, hφ, e⟩ := exists_isLowTurnRule_mirrored X.det_neg rfl X.comp_w hm₁ hm₂
    (l := 0) (j := 1) (i := 2) (nji := by decide) (e := hX.equiv u) (fun _ => rfl)
    (e' := hX'.equiv t) (fun _ => rfl) hG hP hV ⟨ψ, hψ, hφ'⟩
  let r' : CirclePath S' (X.isDiagramFamily hb) (X.isDiagramFamily ha) (X.crosses ha hb hab) Y :=
    ⟨_, lowPathOf _ hP⟩
  let q' : CirclePath T' (X.isDiagramFamily hb) (X.isDiagramFamily hc) (X.crosses hc hb hcb) Y :=
    ⟨_, lowPathOf _ hV⟩
  obtain ⟨r₁, er⟩ := exists_circlePath_conj X.det_neg rfl X.comp_w (e := hX.equiv u) (fun _ => rfl)
    r'
  obtain ⟨q₁, eq⟩ := exists_circlePath_conj X.det_neg rfl X.comp_w (e := hX'.equiv t) (fun _ => rfl)
    q'
  let M : MirroredPath X S' u := ⟨Y, r', r₁, er⟩
  let M' : MirroredPath X T' t := ⟨Y, q', q₁, eq⟩
  rw [← show r₁.2.1 = (conjStructures P :) from er] at hP₁ hφ
  rw [← show q₁.2.1 = (conjStructures V :) from eq] at hV₁ hφ
  obtain ⟨k, e₁⟩ : ∃ k, lowExchangeHom hR M.source M'.source = VariableComplex.homMk φ k :=
    lowExchangeHom_eq_homMk hR hm₁ (i := 2) (j := 1) (l := 0) h (by decide) (by decide) (by decide)
      hP₁ hV₁ hφ
  obtain ⟨k', e₂⟩ : ∃ k', exchangeHom hR' (M.target hX hR'.isSided_fst)
      (M'.target hX' hR'.isSided_snd) = VariableComplex.homMk φ' k' :=
    exchangeHom_eq_homMk hR' hm₂ (i := 0) (j := 1) (l := 2) (hm h) (by decide) (by decide)
      (by decide) (r := r') (q := q') r'.2.2.1 q'.2.2.1 ⟨ψ, hψ, hφ'⟩
  have key : lowExchangeHom hR M.source M'.source ≫ M'.hom hX' hR'.isSided_snd =
      M.hom hX hR'.isSided_fst ≫
        exchangeHom hR' (M.target hX hR'.isSided_fst) (M'.target hX' hR'.isSided_snd) := by
    rw [e₁, e₂]
    refine (VariableComplex.homMk_comp _ _).trans (Eq.trans ?_
      (VariableComplex.homMk_comp _ _).symm)
    congr 1
    exact e.symm
  rw [mirrorIso_eq hX _ _ _ _ v v' M, mirrorIso_eq hX' _ _ _ _ w w' M']
  change lowExchangeHom hR v w ≫ (vertexIso _ _ w M'.source).hom ≫ M'.hom hX' hR'.isSided_snd ≫
      (vertexIso _ _ (M'.target hX' hR'.isSided_snd) w').hom =
    ((vertexIso _ _ v M.source).hom ≫ M.hom hX hR'.isSided_fst ≫
      (vertexIso _ _ (M.target hX hR'.isSided_fst) v').hom) ≫ exchangeHom hR' v' w'
  rw [Category.assoc, Category.assoc, vertexIso_comp_exchangeHom, ← Category.assoc,
    lowExchangeHom_comp_vertexIso, ← vertexIso_comp_lowExchangeHom hR v M.source, Category.assoc,
    ← Category.assoc (lowExchangeHom hR M.source M'.source), key, Category.assoc,
    exchangeHom_comp_vertexIso]

end FurtherProofs.FloerNaturality
