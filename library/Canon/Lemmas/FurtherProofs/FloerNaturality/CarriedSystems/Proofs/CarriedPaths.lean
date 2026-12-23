/-
The identifications of all paths are natural for diffeomorphisms that carry the circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.CarriedDiagrams
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.MovedTransport

/-!
# Identifications of carried paths

A diffeomorphism that carries the circles of one pointed diagram, in any order, to those of another
one carries continuation maps and the identifications of the complexes of all paths.

## Main results

* `FurtherProofs.FloerNaturality.IsCarriedDiagram.pathIso_comp_hom`: the continuation maps.
* `FurtherProofs.FloerNaturality.IsCarriedDiagram.transport_comp_hom`: the identifications over
  all marked surfaces.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {P Q : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {S : Set P.Generator} {S' : Set Q.Generator}

namespace IsCarriedDiagram

variable {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface} (h : IsCarriedDiagram P Q Φ)
  (hS : ∀ x ∈ S, h.generatorEquiv x ∈ S') {Y Y' : MarkedSurface Q.Surface}

/-- Two paths have joinings with the same counts of strips for both diagrams. -/
theorem exists_joinings {A : AnalyticData Q} {r q : PathDatum S' Y}
    (hr : (markedData Y A).IsPath r.2.1) (hq : (markedData Y A).IsPath q.2.1) :
    ∃ (B : AnalyticData P)
      (N : ℝ → (markedDiagram P (markedThrough h.surface Y)).target.Path P.d) (T : ℝ)
      (N' : ℝ → (markedDiagram Q Y).target.Path Q.d) (T' : ℝ),
      IsLowRegularJoining (markedData (markedThrough h.surface Y) B) 3
        (markedGenerator P (markedThrough h.surface Y) '' S) N (h.datum hS r).2.1 (h.datum hS q).2.1
          T ∧
      IsLowRegularJoining (markedData Y A) 3 (markedGenerator Q Y '' S') N' r.2.1 q.2.1 T' ∧
      ∀ (m : Fin P.k) (m' : Fin Q.k) {S₁ : Set P.Generator} {x y : S₁} {x' y' : S'},
        h.generatorEquiv x = x' → h.generatorEquiv y = y' → ∀ n,
          markedStrips m S₁ (markedThrough h.surface Y) N x y n =
            markedStrips m' S' Y N' x' y' n := by
  obtain ⟨N', hN', ht⟩ := exists_isLowRegularJoining (markedData Y A) (by norm_num)
    ENNReal.ofNat_ne_top r.2.2.2 q.2.2.2 hr hq
  have hc : ∀ {c : Fin P.d → Circle → P.Surface} {c' : Fin Q.d → Circle → Q.Surface},
      (range fun i => range (Φ ∘ c i)) = range (range ∘ c') →
      (range fun i => range (Homeomorph.refl Y.Carrier ∘ (markedThrough h.surface Y).map ∘ c i)) =
        range (range ∘ fun i => Y.map ∘ c' i) := fun {c c'} e => by
    have e' := congrArg (fun s : Set (Set Q.Surface) => (Y.map '' ·) '' s) e
    simp only [← range_comp] at e'
    simp only [comp_def, ← range_comp] at e' ⊢
    exact e'
  obtain ⟨A', -, hA'⟩ := exists_carriedData (D := markedDiagram Q Y)
    (Q := markedDiagram P (markedThrough h.surface Y)) (k := Homeomorph.refl Y.Carrier)
    ⟨mdifferentiable_id, mdifferentiable_id⟩ (hc h.lower) (hc h.upper)
    (fun m => ⟨⟨0, h.one' ▸ one_pos⟩, (congrArg Y.map (h.basepoint m _)).symm⟩) (markedData Y A)
  obtain ⟨B, hB⟩ := exists_markedData_isPath_iff (D := P) (markedThrough h.surface Y) A'
  obtain ⟨K, hK, hKt, hcount⟩ := hA' (h.intertwinesPaths r.2.1) (h.intertwinesPaths q.2.1)
    (isStripFamily_of_isPathJoining (markedData Y A) hN'.joins hN'.isPath) ht
  obtain ⟨N, R, hN, hNK⟩ := exists_isLowRegularJoining_of_isStripFamily A' (by norm_num)
    ENNReal.ofNat_ne_top (h.datum hS r).2.2.2 (h.datum hS q).2.2.2 hK
      fun x _ y _ φ u hu => hKt x.1 x.2 y.1 y.2 φ u hu
  refine ⟨B, N, R, N', 1, ⟨hN.joins, fun t => (hB _).2 (hN.isPath t), hN.bot, hN.top, hN.members⟩,
    hN', fun m m' {S₁ x y x' y'} hx hy n => ?_⟩
  have h₀ : markedStrips m S₁ (markedThrough h.surface Y) N x y n =
      continuationCount (range ∘ (markedDiagram P (markedThrough h.surface Y)).lower)
        (range ∘ (markedDiagram P (markedThrough h.surface Y)).upper)
        ((markedDiagram P (markedThrough h.surface Y)).w m) K
        (markedGenerator P (markedThrough h.surface Y) x).1
        (markedGenerator P (markedThrough h.surface Y) y).1 n := by
    unfold markedStrips continuationCount
    simp only [continuationModuli_congr (K := fun s t => N t s) (K' := K) hNK]
  exact h₀.trans ((hcount (h.carries_markedGenerator Y hx) (h.carries_markedGenerator Y hy) _
    n).trans (congrArg (fun z => continuationCount _ _ z _ _ _ n)
      (congrArg Y.map (h.basepoint m m'))))

variable {m : Fin P.k} {f : Flavour} {m' : Fin Q.k} (hc : IsClassClosed P S)

/-- **Continuation maps** are carried along. -/
theorem pathIso_comp_hom (hd : IsDiscSetting P f S) (hd' : IsDiscSetting Q f S')
    (r q : PathDatum S' Y) :
    (pathIso m f h.one hd (h.datum hS r) (h.datum hS q)).hom ≫ h.hom hS m f m' hc q =
      h.hom hS m f m' hc r ≫ (pathIso m' f h.one' hd' r q).hom := by
  have key : ∀ {r q : PathDatum S' Y} (A : AnalyticData Q), (markedData Y A).IsPath r.2.1 →
      (markedData Y A).IsPath q.2.1 →
      (pathIso m f h.one hd (h.datum hS r) (h.datum hS q)).hom ≫ h.hom hS m f m' hc q =
        h.hom hS m f m' hc r ≫ (pathIso m' f h.one' hd' r q).hom := by
    intro r q A hr hq
    obtain ⟨B, N, T, N', T', hN, hN', e⟩ := h.exists_joinings hS hr hq
    rw [pathIso_hom_eq hN, pathIso_hom_eq hN']
    refine (VariableComplex.homMk_comp _ _).trans (Eq.trans ?_
      (VariableComplex.homMk_comp _ _).symm)
    congr 1
    exact (levelMap_comp_chainsOn_of_injective (h.injective_member hS)
      (fun x y n => (e m m' (x' := h.member hS x) (y' := h.member hS y) rfl rfl n).symm)
      fun x z hz n => by
        obtain ⟨y, hy, ey⟩ := h.exists_of_notMem_range hS hz
        exact (e m m' (S₁ := univ) (x := ⟨x, trivial⟩) (y := ⟨y, trivial⟩) (x' := h.member hS x)
          rfl ey n).symm.trans (markedStrips_eq_zero (S := univ) (x := ⟨x, trivial⟩)
            (y := ⟨y, trivial⟩) hc (fun e => hy (e.1 x.2)) _ n)).symm
  obtain ⟨K, hK, h₁, h₂, -⟩ := exists_common S' Y r.1 q.1 q.1
  let p : PathDatum S' Y := ⟨r.1, K, h₁, hK⟩
  rw [← pathIso_trans m f h.one hd (h.datum hS r) (h.datum hS p) (h.datum hS q),
    ← pathIso_trans m' f h.one' hd' r p q]
  exact ((CommSq.mk (key (r := r) (q := p) r.1 r.2.2.1 h₁)).horiz_comp
    ⟨key (r := p) (q := q) q.1 h₂ q.2.2.1⟩).w

/-- **The identifications of all paths** are carried along. -/
theorem transport_comp_hom (hord : HasDomainOrder P S) (hc' : IsClassClosed Q S')
    (hord' : HasDomainOrder Q S') (r : PathDatum S' Y) (q : PathDatum S' Y') :
    (transport m f h.one hc hord (h.datum hS r) (h.datum hS q)).hom ≫ h.hom hS m f m' hc q =
      h.hom hS m f m' hc r ≫ (transport m' f h.one' hc' hord' r q).hom := by
  refine pathDatum_induction h.one' hc' hord' (R := fun r q =>
    (transport m f h.one hc hord (h.datum hS r) (h.datum hS q)).hom ≫ h.hom hS m f m' hc q =
      h.hom hS m f m' hc r ≫ (transport m' f h.one' hc' hord' r q).hom) (fun {Y Y' r q} e => ?_)
    (fun {Y Y' Y'' r q p} e e' => ?_) (fun {Y} r q => ?_) (fun {c r} hr => ?_) r q
  · rw [← transport_symm m f h.one hc hord, ← transport_symm m' f h.one' hc' hord']
    exact inv_comp_eq_comp_inv e
  · rw [← transport_trans m f h.one hc hord _ (h.datum hS q),
      ← transport_trans m' f h.one' hc' hord' _ q]
    exact ((CommSq.mk e).horiz_comp ⟨e'⟩).w
  · rw [transport_eq_pathIso, transport_eq_pathIso]
    exact h.pathIso_comp_hom hS hc (hord.isDiscSetting hc) (hord'.isDiscSetting hc') r q
  · have hr' : ∀ t₀, IsContinuousDatum (fun t => markedThrough h.surface (c (t₀ + t)))
        fun t => h.datum hS (r (t₀ + t)) := fun t₀ => by
      obtain ⟨A, q, e, hq⟩ := hr t₀
      exact ⟨(h.exists_data A).choose, fun t => (h.datum hS ⟨A, q t⟩).2,
        funext fun t => congrArg (h.datum hS) (congrFun e t),
        (h.exists_data A).choose_spec.2 _ _ hq⟩
    obtain ⟨h₁, e⟩ := transport_eq_homMk_id m f h.one hc hord
      (c := fun t => markedThrough h.surface (c t)) (r := fun t => h.datum hS (r t)) hr' 0 1
    obtain ⟨h₂, e'⟩ := transport_eq_homMk_id m' f h.one' hc' hord' hr 0 1
    exact (congrArg (· ≫ h.hom hS m f m' hc (r 1)) e).trans
      (congrArg (h.hom hS m f m' hc (r 0) ≫ ·) e').symm

end IsCarriedDiagram

end FurtherProofs.FloerNaturality
