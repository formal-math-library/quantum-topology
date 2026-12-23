/-
Diffeomorphisms of a surface commute with the morphisms of exchanges of lower circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.LowExchangeHoms

/-!
# Exchanges of moved lower circles

A diffeomorphism of the surface of a diagram that carries the families of circles of a class of
exchanges of lower circles to those of another one commutes with the morphisms of exchanges.

## Main results

* `FurtherProofs.FloerNaturality.exists_isLowTurnRule_moved`: the triangle maps are carried along.
* `FurtherProofs.FloerNaturality.lowExchangeHom_comp_moveIso`: the morphisms are natural.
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
theorem exists_isLowTurnRule_moved (hX : X ∘ E.w = w) {S T : TupleSystem E}
    {S' T' : TupleSystem (repoint E w hw)} {c : Fin 3 → CircleFamily E}
    (hc : AreFamilies E c) (hc' : AreFamilies (repoint E w hw) fun x k => X ∘ c x k)
    {e : hc.gens S 1 0 ≃ hc'.gens S' 1 0} (he : ∀ x, (e x).1.1 = symmetricHomeomorph X x.1.1)
    {e' : hc.gens T 2 0 ≃ hc'.gens T' 2 0} (he' : ∀ x, (e' x).1.1 = symmetricHomeomorph X x.1.1)
    {Δ : MultiAnalyticData hc.multi}
    {r : PathDatum (D := hc.multi.pair 1 0 (by decide)) (hc.gens S 1 0)
      (markedThrough ⟨E.Surface, X, hor⟩ Y)}
    {q : PathDatum (D := hc.multi.pair 2 0 (by decide)) (hc.gens T 2 0)
      (markedThrough ⟨E.Surface, X, hor⟩ Y)} {φ : _}
    (hr : (markedData (D := hc.multi.pair 1 0 (by decide)) (markedThrough ⟨E.Surface, X, hor⟩ Y)
      (Δ.pairData 1 0 (by decide))).IsPath r.2.1)
    (hq : (markedData (D := hc.multi.pair 2 0 (by decide)) (markedThrough ⟨E.Surface, X, hor⟩ Y)
      (Δ.pairData 2 0 (by decide))).IsPath q.2.1)
    (hφ : IsLowTurnRule (M := hc.multi) (show (2 : Fin 3) ≠ 1 by decide) m f (hc.gens S 1 0)
      (hc.gens T 2 0) (markedThrough ⟨E.Surface, X, hor⟩ Y) Δ r.2.1 q.2.1 φ) :
    ∃ (Δ' : MultiAnalyticData hc'.multi)
      (r' : PathDatum (D := hc'.multi.pair 1 0 (by decide)) (hc'.gens S' 1 0) Y)
      (q' : PathDatum (D := hc'.multi.pair 2 0 (by decide)) (hc'.gens T' 2 0) Y) (ψ : _),
      r.2.1 = r'.2.1 ∧ q.2.1 = q'.2.1 ∧
      (markedData (D := hc'.multi.pair 1 0 (by decide)) Y
        (Δ'.pairData 1 0 (by decide))).IsPath r'.2.1 ∧
      (markedData (D := hc'.multi.pair 2 0 (by decide)) Y
        (Δ'.pairData 2 0 (by decide))).IsPath q'.2.1 ∧
      IsLowTurnRule (M := hc'.multi) (show (2 : Fin 3) ≠ 1 by decide) m f (hc'.gens S' 1 0)
        (hc'.gens T' 2 0) Y Δ' r'.2.1 q'.2.1 ψ ∧
      ψ ∘ₗ relabel (ZMod 2) f.levels e = relabel (ZMod 2) f.levels e' ∘ₗ φ := by
  subst hX
  obtain ⟨r', hr₁, hr'⟩ := exists_pathDatum_through (M := hc.multi) (X := ⟨E.Surface, X, hor⟩)
    (S := fun a b => {x | x.1 ∈ (![S, S, T] : Fin 3 → TupleSystem E) a (c a) (c b)})
    (T := hc'.gens S' 1 0) e (fun x => Subtype.ext (he x)) r hr
  obtain ⟨q', hq₁, hq'⟩ := exists_pathDatum_through (M := hc.multi) (X := ⟨E.Surface, X, hor⟩)
    (S := fun a b => {x | x.1 ∈ (![S, S, T] : Fin 3 → TupleSystem E) a (c a) (c b)})
    (T := hc'.gens T' 2 0) e' (fun x => Subtype.ext (he' x)) q hq
  obtain ⟨ψ, hψ⟩ := exists_comp_relabel e e' φ
  refine ⟨markedMultiData (M := hc.multi) ⟨E.Surface, X, hor⟩ Δ, r', q', ψ, hr₁, hq₁, hr', hq', ?_,
    hψ⟩
  rw [hr₁, hq₁] at hφ
  exact exists_isLowerMap_through (M := hc.multi) (X := ⟨E.Surface, X, hor⟩)
    (S := fun a b => {x | x.1 ∈ (![S, S, T] : Fin 3 → TupleSystem E) a (c a) (c b)})
    (fun x => Subtype.ext (he' x)) (fun x => Subtype.ext (he x)) hψ hφ

end Maps

variable {X : SurfaceMotion E} {S T S' T' : TupleSystem E}
  {Q U Q' U' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ c₀ a₀' b₀' c₀' : CircleFamily E}
  {R R' : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop}

/-- **The morphisms of exchanges are natural**: they commute with diffeomorphisms of the surface. -/
theorem lowExchangeHom_comp_moveIso (hR : IsLowExchangeClass m S T Q U a₀ c₀ b₀ R)
    (hR' : IsLowExchangeClass m S' T' Q' U' a₀' c₀' b₀' R')
    (hX : X.Carries m S Q a₀ b₀ S' Q' a₀' b₀') (hX' : X.Carries m T U c₀ b₀ T' U' c₀' b₀')
    (hm : ∀ {a b c}, R ![a, b, c] ![0, 1, 2] →
      R' ![X.family a, X.family b, X.family c] ![0, 1, 2])
    (v : CircleVertex m f S Q a₀ b₀) (w : CircleVertex m f T U c₀ b₀)
    (v' : CircleVertex m f S' Q' a₀' b₀') (w' : CircleVertex m f T' U' c₀' b₀') :
    lowExchangeHom hR v w ≫ (moveIso hX' hR.isSided_snd hR.references_snd hR'.isSided_snd
        hR'.references_snd w w').hom =
      (moveIso hX hR.isSided_fst hR.references_fst hR'.isSided_fst hR'.references_fst v v').hom ≫
        lowExchangeHom hR' v' w' := by
  obtain ⟨b, a, c, hb, ha, hc, hab, hcb, h, -, -, -⟩ := (LowTurnVertex.nonempty hR).some
  obtain ⟨hm₁, G, h₁, h₂, H⟩ := hR.isExchanged f h
  have hm₂ : AreFamilies E fun x => X.family (![b, a, c] x) := by
    have h := (hR'.isExchanged f (hm h)).choose
    rwa [show ![X.family b, X.family a, X.family c] = fun x => X.family (![b, a, c] x)
      from funext fun x => by fin_cases x <;> rfl] at h
  -- a triangle map and its image
  have H' := H.corner 2 rfl 1 rfl 0 rfl (by decide)
  rw [← h₁ 1 0 rfl rfl, ← h₂ 2 0 rfl rfl] at H'
  obtain ⟨Δ, r, q, φ, hr, hq, hφ⟩ := H'.hasMaps (hjl := by decide) (hil := by decide)
    (X.marked (.refl E.Surface))
  let u : CircleVertex m f S Q a₀ b₀ := ⟨a, b, ha, hb, hab, hR.related h 1, hR.related h 0,
    hR.isSided_fst.pair (hR.isSided_fst.of_minus (hR.fst h)) (i := 1) (j := 0) (by decide) rfl rfl,
    _, r⟩
  let t : CircleVertex m f T U c₀ b₀ := ⟨c, b, hc, hb, hcb, hR.related h 2, hR.related h 0,
    hR.isSided_snd.pair (hR.isSided_snd.of_minus (hR.snd h)) (i := 2) (j := 0) (by decide) rfl rfl,
    _, q⟩
  obtain ⟨Δ', r', q', ψ, er, eq, hr', hq', hψ, hφψ⟩ := exists_isLowTurnRule_moved
    X.isOrientationPreservingOn rfl X.comp_w (S' := S') (T' := T') hm₁ hm₂ (e := hX.equiv u)
    (fun _ => rfl) (e' := hX'.equiv t) (fun _ => rfl) hr hq hφ
  let M : MovedPath X S' u := ⟨_, r', r, er⟩
  let M' : MovedPath X T' t := ⟨_, q', q, eq⟩
  obtain ⟨k, e⟩ : ∃ k, lowExchangeHom hR M.source M'.source = VariableComplex.homMk φ k :=
    lowExchangeHom_eq_homMk hR hm₁ (i := 2) (j := 1) (l := 0) h (by decide) (by decide) (by decide)
      hr hq hφ
  obtain ⟨k', e'⟩ : ∃ k', lowExchangeHom hR' (M.target hX) (M'.target hX') =
      VariableComplex.homMk ψ k' :=
    lowExchangeHom_eq_homMk hR' hm₂ (i := 2) (j := 1) (l := 0) (hm h) (by decide) (by decide)
      (by decide) hr' hq' hψ
  have key : lowExchangeHom hR M.source M'.source ≫ M'.hom hX' =
      M.hom hX ≫ lowExchangeHom hR' (M.target hX) (M'.target hX') := by
    rw [e, e']
    refine (VariableComplex.homMk_comp _ _).trans (Eq.trans ?_
      (VariableComplex.homMk_comp _ _).symm)
    congr 1
    exact hφψ.symm
  rw [moveIso_eq hX _ _ _ _ v v' M, moveIso_eq hX' _ _ _ _ w w' M']
  change lowExchangeHom hR v w ≫ (vertexIso _ _ w M'.source).hom ≫ M'.hom hX' ≫
      (vertexIso _ _ (M'.target hX') w').hom =
    ((vertexIso _ _ v M.source).hom ≫ M.hom hX ≫ (vertexIso _ _ (M.target hX) v').hom) ≫
      lowExchangeHom hR' v' w'
  rw [Category.assoc, Category.assoc, vertexIso_comp_lowExchangeHom, ← Category.assoc,
    lowExchangeHom_comp_vertexIso, ← vertexIso_comp_lowExchangeHom hR v M.source, Category.assoc,
    ← Category.assoc (lowExchangeHom hR M.source M'.source), key, Category.assoc,
    lowExchangeHom_comp_vertexIso]

end FurtherProofs.FloerNaturality
