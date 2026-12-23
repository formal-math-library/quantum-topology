/-
Diffeomorphisms of a surface commute with the morphisms of exchanges.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeHoms

/-!
# Exchanges of moved circles

A diffeomorphism of the surface of a diagram that carries the families of circles of a class of
exchanges to those of another one commutes with the morphisms of exchanges.

## Main results

* `FurtherProofs.FloerNaturality.exists_isTurnRule_moved`: the triangle maps are carried along.
* `FurtherProofs.FloerNaturality.exchangeHom_comp_moveIso`: the morphisms are natural.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.SymFamily (symmetricHomeomorph)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {m : Fin E.k} {f : Flavour} [Fact (1 ≤ (3 : ℝ≥0∞))]

section Maps

variable {X : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface} (hor : IsOrientationPreservingOn X univ)
  {w : Fin E.k → E.Surface} (hw : w = E.w) {Y : MarkedSurface E.Surface}

/-- **The triangle maps of exchanges are carried along.** -/
theorem exists_isTurnRule_moved (hX : X ∘ E.w = w) {S T : TupleSystem E}
    {S' T' : TupleSystem (repoint E w hw)} {c : Fin 3 → CircleFamily E}
    (hc : AreFamilies E c) (hc' : AreFamilies (repoint E w hw) fun x k => X ∘ c x k)
    {e : hc.gens S 0 1 ≃ hc'.gens S' 0 1} (he : ∀ x, (e x).1.1 = symmetricHomeomorph X x.1.1)
    {e' : hc.gens T 0 2 ≃ hc'.gens T' 0 2} (he' : ∀ x, (e' x).1.1 = symmetricHomeomorph X x.1.1)
    {Δ : MultiAnalyticData hc.multi}
    {r : PathDatum (D := hc.multi.pair 0 1 (by decide)) (hc.gens S 0 1)
      (markedThrough ⟨E.Surface, X, hor⟩ Y)}
    {q : PathDatum (D := hc.multi.pair 0 2 (by decide)) (hc.gens T 0 2)
      (markedThrough ⟨E.Surface, X, hor⟩ Y)} {φ : _}
    (hr : (markedData (D := hc.multi.pair 0 1 (by decide)) (markedThrough ⟨E.Surface, X, hor⟩ Y)
      (Δ.pairData 0 1 (by decide))).IsPath r.2.1)
    (hq : (markedData (D := hc.multi.pair 0 2 (by decide)) (markedThrough ⟨E.Surface, X, hor⟩ Y)
      (Δ.pairData 0 2 (by decide))).IsPath q.2.1)
    (hφ : IsTurnRule (M := hc.multi) (show (1 : Fin 3) ≠ 2 by decide) m f (hc.gens S 0 1)
      (hc.gens T 0 2) (markedThrough ⟨E.Surface, X, hor⟩ Y) Δ r.2.1 q.2.1 φ) :
    ∃ (Δ' : MultiAnalyticData hc'.multi)
      (r' : PathDatum (D := hc'.multi.pair 0 1 (by decide)) (hc'.gens S' 0 1) Y)
      (q' : PathDatum (D := hc'.multi.pair 0 2 (by decide)) (hc'.gens T' 0 2) Y) (ψ : _),
      r.2.1 = r'.2.1 ∧ q.2.1 = q'.2.1 ∧
      (markedData (D := hc'.multi.pair 0 1 (by decide)) Y
        (Δ'.pairData 0 1 (by decide))).IsPath r'.2.1 ∧
      (markedData (D := hc'.multi.pair 0 2 (by decide)) Y
        (Δ'.pairData 0 2 (by decide))).IsPath q'.2.1 ∧
      IsTurnRule (M := hc'.multi) (show (1 : Fin 3) ≠ 2 by decide) m f (hc'.gens S' 0 1)
        (hc'.gens T' 0 2) Y Δ' r'.2.1 q'.2.1 ψ ∧
      ψ ∘ₗ relabel (ZMod 2) f.levels e = relabel (ZMod 2) f.levels e' ∘ₗ φ := by
  subst hX
  obtain ⟨r', hr₁, hr'⟩ := exists_pathDatum_through (M := hc.multi) (X := ⟨E.Surface, X, hor⟩)
    (S := fun a b => {x | x.1 ∈ (![S, S, T] : Fin 3 → TupleSystem E) b (c a) (c b)})
    (T := hc'.gens S' 0 1) e (fun x => Subtype.ext (he x)) r hr
  obtain ⟨q', hq₁, hq'⟩ := exists_pathDatum_through (M := hc.multi) (X := ⟨E.Surface, X, hor⟩)
    (S := fun a b => {x | x.1 ∈ (![S, S, T] : Fin 3 → TupleSystem E) b (c a) (c b)})
    (T := hc'.gens T' 0 2) e' (fun x => Subtype.ext (he' x)) q hq
  obtain ⟨ψ, hψ⟩ := exists_comp_relabel e e' φ
  refine ⟨markedMultiData (M := hc.multi) ⟨E.Surface, X, hor⟩ Δ, r', q', ψ, hr₁, hq₁, hr', hq', ?_,
    hψ⟩
  rw [hr₁, hq₁] at hφ
  exact exists_isUpperMap_through (M := hc.multi) (X := ⟨E.Surface, X, hor⟩)
    (S := fun a b => {x | x.1 ∈ (![S, S, T] : Fin 3 → TupleSystem E) b (c a) (c b)})
    (fun x => Subtype.ext (he' x)) (fun x => Subtype.ext (he x)) hψ hφ

end Maps

variable {X : SurfaceMotion E} {S T S' T' : TupleSystem E}
  {Q U Q' U' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ c₀ a₀' b₀' c₀' : CircleFamily E}
  {R R' : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop}

/-- **The morphisms of exchanges are natural**: they commute with diffeomorphisms of the surface. -/
theorem exchangeHom_comp_moveIso (hR : IsExchangeClass m f S T Q U a₀ b₀ c₀ R)
    (hR' : IsExchangeClass m f S' T' Q' U' a₀' b₀' c₀' R')
    (hX : X.Carries m S Q a₀ b₀ S' Q' a₀' b₀') (hX' : X.Carries m T U a₀ c₀ T' U' a₀' c₀')
    (hm : ∀ {a b c}, R ![a, b, c] ![0, 1, 2] →
      R' ![X.family a, X.family b, X.family c] ![0, 1, 2])
    (v : CircleVertex m f S Q a₀ b₀) (w : CircleVertex m f T U a₀ c₀)
    (v' : CircleVertex m f S' Q' a₀' b₀') (w' : CircleVertex m f T' U' a₀' c₀') :
    exchangeHom hR v w ≫ (moveIso hX' hR.isSided_snd hR.references_snd hR'.isSided_snd
        hR'.references_snd w w').hom =
      (moveIso hX hR.isSided_fst hR.references_fst hR'.isSided_fst hR'.references_fst v v').hom ≫
        exchangeHom hR' v' w' := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, h, -, -, -⟩ := (TurnVertex.nonempty hR).some
  obtain ⟨hm₁, G, h₁, h₂, H⟩ := hR.isExchanged h
  have hm₂ : AreFamilies E fun x => X.family (![a, b, c] x) := by
    have h := (hR'.isExchanged (hm h)).choose
    rwa [show ![X.family a, X.family b, X.family c] = fun x => X.family (![a, b, c] x)
      from funext fun x => by fin_cases x <;> rfl] at h
  -- a triangle map and its image
  obtain ⟨Δ, r, q, φ, hr, hq, hφ⟩ := (H.corner 0 rfl 1 rfl 2 rfl (by decide)).hasMaps
    (hij := by decide) (hil := by decide) (S₁ := hm₁.gens S 0 1) (S₃ := hm₁.gens T 0 2)
    (X.marked (.refl E.Surface))
  let u : CircleVertex m f S Q a₀ b₀ := ⟨a, b, ha, hb, hab, hR.related h 0, hR.related h 1,
    hR.isSided_fst.pair (hR.isSided_fst.of_minus (hR.fst h)) (i := 0) (j := 1) (by decide) rfl rfl,
    _, r⟩
  let t : CircleVertex m f T U a₀ c₀ := ⟨a, c, ha, hc, hac, hR.related h 0, hR.related h 2,
    hR.isSided_snd.pair (hR.isSided_snd.of_minus (hR.snd h)) (i := 0) (j := 2) (by decide) rfl rfl,
    _, q⟩
  obtain ⟨Δ', r', q', ψ, er, eq, hr', hq', hψ, hφψ⟩ := exists_isTurnRule_moved
    X.isOrientationPreservingOn rfl X.comp_w (S' := S') (T' := T') hm₁ hm₂ (e := hX.equiv u)
    (fun _ => rfl) (e' := hX'.equiv t) (fun _ => rfl) hr hq hφ
  let M : MovedPath X S' u := ⟨_, r', r, er⟩
  let M' : MovedPath X T' t := ⟨_, q', q, eq⟩
  obtain ⟨k, e⟩ : ∃ k, exchangeHom hR M.source M'.source = VariableComplex.homMk φ k :=
    exchangeHom_eq_homMk hR hm₁ (i := 0) (j := 1) (l := 2) h (by decide) (by decide) (by decide) hr
      hq hφ
  obtain ⟨k', e'⟩ : ∃ k', exchangeHom hR' (M.target hX) (M'.target hX') =
      VariableComplex.homMk ψ k' :=
    exchangeHom_eq_homMk hR' hm₂ (i := 0) (j := 1) (l := 2) (hm h) (by decide) (by decide)
      (by decide) hr' hq' hψ
  have key : exchangeHom hR M.source M'.source ≫ M'.hom hX' =
      M.hom hX ≫ exchangeHom hR' (M.target hX) (M'.target hX') := by
    rw [e, e']
    refine (VariableComplex.homMk_comp _ _).trans (Eq.trans ?_
      (VariableComplex.homMk_comp _ _).symm)
    congr 1
    exact hφψ.symm
  rw [moveIso_eq hX _ _ _ _ v v' M, moveIso_eq hX' _ _ _ _ w w' M']
  change exchangeHom hR v w ≫ (vertexIso _ _ w M'.source).hom ≫ M'.hom hX' ≫
      (vertexIso _ _ (M'.target hX') w').hom =
    ((vertexIso _ _ v M.source).hom ≫ M.hom hX ≫ (vertexIso _ _ (M.target hX) v').hom) ≫
      exchangeHom hR' v' w'
  rw [Category.assoc, Category.assoc, vertexIso_comp_exchangeHom, ← Category.assoc,
    exchangeHom_comp_vertexIso, ← vertexIso_comp_exchangeHom hR v M.source, Category.assoc,
    ← Category.assoc (exchangeHom hR M.source M'.source), key, Category.assoc,
    exchangeHom_comp_vertexIso]

end FurtherProofs.FloerNaturality
