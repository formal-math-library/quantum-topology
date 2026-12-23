/-
Lemmas only: signed triangles near the complex structure cancel a matching of hat complexes.
-/
import Canon.Lemmas.FloerTheory.Invariance.Differences.Proofs.MatchingData
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.Matching

/-!
# Matchings by triangles near the complex structure

In a thin triple of families with one basepoint the generators of the first pair have small
triangles to their partners and the other generators of the outer pair form pairs along lenses.
The signed triangles with one generator in the middle corner cancel this matching of the hat
complexes, for all regular paths near the complex structure that make this generator a signed cycle
and for one regular family of structures (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Proposition 9.8 and Theorem 9.5).

## Main definitions

* `FurtherProofs.ContactClass.IsThinTriple`: thin triples.

## Main results

* `FurtherProofs.ContactClass.IsThinTriple.exists_nhds_forall_isMatching`: the matching.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Degeneration FloerAnalysis.Orientation FloerTheory FloerTheory.Differences
open FloerAnalysis.HS (IsTriangleMultiplicities)
open FloerAnalysis.FlavourLevels (HasDomainAntichain IsClassClosed convolve)
open FarFloer.ContactIndependence (TriangleOrientation)
open FloerTheory.TriangleLevels (HasTriangleAntichain HasSmallTriangles signedDiscs signedTriangles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : MultiDiagram 3}

/-- **Thin triples.**  The generators `S'` of the outer pair are the partners of the generators `S`
of the first pair, to which small triangles through `θ` lead, and pairs joined by lenses.  All these
domains vanish on `Q`, and domains that vanish there tell the partners and the pairs apart. -/
structure IsThinTriple (Δ : MultiAnalyticData D) (m : Fin D.k) (θ : D.Generator 1 2)
    {S : Set (D.Generator 0 1)} {S' : Set (D.Generator 0 2)} {E : Type*} (e : S ⊕ (E ⊕ E) ≃ S')
    (Q : Set D.Surface) : Prop where
  /-- The points of `Q` lie off the circles. -/
  notMem : ∀ p ∈ Q, ∀ a k, p ∉ range (D.curve a k)
  /-- The basepoint is one of them. -/
  basepoint_mem : D.w m ∈ Q
  /-- The first set is closed under classes. -/
  isClassClosed : IsClassClosed (D.pair 0 1 (by decide)) S
  /-- So is the second. -/
  isClassClosed' : IsClassClosed (D.pair 0 2 (by decide)) S'
  /-- The domains of the first set make antichains. -/
  antichain : HasDomainAntichain (D.pair 0 1 (by decide)) S
  /-- So do those of the middle pair. -/
  antichain_middle : HasDomainAntichain (D.pair 1 2 (by decide)) univ
  /-- So do those of triangles. -/
  antichain_triangles : ∀ x ∈ S, ∀ y : D.Generator 1 2, ∀ v ∈ S', HasTriangleAntichain ∅ x y v
  /-- The points of `Q` guard the loops of the second set. -/
  guard : HasLoopGuard (D.pair 0 2 (by decide)) (range D.w) Q S'
  /-- The small triangles. -/
  small : ∀ x : S, HasSmallTriangles x.1 θ (e (.inl x)).1
  /-- Their domains vanish on `Q`. -/
  small_class : ∀ x : S, ∃ (ψ : TriangleClass (torus (range ∘ D.curve 0))
      (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 2)) x.1.1 θ.1 (e (.inl x)).1.1)
      (g : D.Surface → ℤ),
    IsTriangleIndex (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2) ψ 0 ∧
      IsTriangleMultiplicities (D.curve 0) (D.curve 1) (D.curve 2) ψ g ∧ ∀ p ∈ Q, g p = 0
  /-- The lenses of the pairs count units near the complex structure. -/
  unit : ∀ q : E, ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)) in
    𝓝[{K | (Δ.pairData 0 2 (by decide)).IsPath K}]
      complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
    (D.pair 0 2 (by decide)).IsMinusRegular 3 K →
      ∀ oac : TamedOrientations (D.pair 0 2 (by decide)),
        IsUnit (tamedCount oac m K S' (e (.inr (.inl q))) (e (.inr (.inr q))) 0)
  /-- The domains of the lenses vanish on `Q`. -/
  lens : ∀ q : E, ∃ (β : WhitneyClass (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 2))
      (e (.inr (.inl q))).1.1 (e (.inr (.inr q))).1.1) (g : D.Surface → ℤ),
    IsMaslovIndex (range ∘ D.curve 0) (range ∘ D.curve 2) β 1 ∧
      IsDomain (range ∘ D.curve 0) (range ∘ D.curve 2) β g ∧ ∀ p ∈ Q, g p = 0
  /-- The loops of the middle pair at `θ` have all jumps. -/
  loops : ∀ n : Fin D.d → ℤ, ∃ (φ : WhitneyClass (torus (range ∘ D.curve 1))
    (torus (range ∘ D.curve 2)) θ.1 θ.1) (f : D.Surface → ℤ),
      IsDomain (range ∘ D.curve 1) (range ∘ D.curve 2) φ f ∧
      IsMaslovIndex (range ∘ D.curve 1) (range ∘ D.curve 2) φ 0 ∧ (∀ p ∈ Q, f p = 0) ∧
      ∀ k t, (∀ a, D.curve 1 k (Circle.exp t) ∉ range (D.curve 2 a)) →
        HasJump f (D.curve 1 k) t (n k)
  /-- The partners and the first members of the pairs are told apart. -/
  eq_of_domain : ∀ (y y' : S ⊕ E) (φ : WhitneyClass (torus (range ∘ D.curve 0))
      (torus (range ∘ D.curve 2)) (e (Sum.map id Sum.inr y)).1.1 (e (Sum.map id Sum.inr y')).1.1)
    (g : D.Surface → ℤ), IsDomain (range ∘ D.curve 0) (range ∘ D.curve 2) φ g →
      (∀ p ∈ Q, g p = 0) → y = y'

variable {Δ : MultiAnalyticData D} {m : Fin D.k} {θ : D.Generator 1 2} {S : Set (D.Generator 0 1)}
  {S' : Set (D.Generator 0 2)} {E : Type*} {e : S ⊕ (E ⊕ E) ≃ S'} {Q : Set D.Surface}

/-- **Signed triangles near the complex structure cancel the matching** of the hat complexes. -/
theorem IsThinTriple.exists_nhds_forall_isMatching [Finite E]
    (h : IsThinTriple Δ m θ e Q) (hk : D.k = 1) :
    ∃ O ∈ 𝓝 (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)),
      ∀ L : Fin 3 → Fin 3 → D.PathOn, L 0 1 ∈ O → L 1 2 ∈ O → L 0 2 ∈ O →
        Δ.IsRegularPath 3 0 1 (by decide) (L 0 1) → Δ.IsRegularPath 3 1 2 (by decide) (L 1 2) →
        Δ.IsRegularPath 3 0 2 (by decide) (L 0 2) → ∃ K, Δ.IsRegularFamily 3 L 0 1 2 K ∧
          ∀ {oab : CoherentOrientation {P : D.PathOn | (Δ.pairData 0 1 (by decide)).IsPath P}
              (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 1))}
            {obc : CoherentOrientation {P : D.PathOn | (Δ.pairData 1 2 (by decide)).IsPath P}
              (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 2))}
            {oac : CoherentOrientation {P : D.PathOn | (Δ.pairData 0 2 (by decide)).IsPath P}
              (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 2))} {𝒦 : Set D.FamilyOn}
            {G : Set (D.Generator 0 1)}
            (τ : TriangleOrientation oab obc oac (L 0 1) (L 1 2) (L 0 2) 𝒦 G), K ∈ 𝒦 →
            (∀ y k, signedDiscs obc (L 1 2) (D.w m) θ y k = 0) →
            IsMatching e (fun x y => signedDiscs oab (L 0 1) (D.w m) x.1 y.1)
              (fun x y => signedDiscs oac (L 0 2) (D.w m) x.1 y.1)
              (fun x v => signedTriangles τ K (D.w m) x.1 θ v.1) Flavour.hat := by
  classical
  have hij : (0 : Fin 3) ≠ 1 := by decide
  have hjl : (1 : Fin 3) ≠ 2 := by decide
  have hil : (0 : Fin 3) ≠ 2 := by decide
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hQoff : Q ⊆ offCurves (range ∘ D.curve 0) (range ∘ D.curve 2) := fun p hp =>
    mem_offCurves_of_notMem (h.notMem p hp 0) (h.notMem p hp 2)
  have hac : HasDomainAntichain (D.pair 0 2 hil) S' := h.guard.hasDomainAntichain hQoff
  have : Finite (D.Generator 0 1) := (D.pair 0 1 hij).finite_generator
  have : Finite (D.Generator 0 2) := (D.pair 0 2 hil).finite_generator
  obtain ⟨O, hO, hcard⟩ := TriangleLevels.exists_nhds_forall_card_levelTriangle_zero Δ hij hjl hil
    (by decide) hp hp' m hk (y := θ) (R := fun x v => ∃ x' : S, x = x'.1 ∧ v = (e (.inl x')).1)
    (fun x v ⟨x', hx, hv⟩ => hx ▸ hv ▸ h.small x')
  refine ⟨_, inter_mem hO (eventually_nhdsWithin_iff.1 (eventually_all.2 h.unit)),
    fun L ⟨h₁O, _⟩ ⟨h₂O, _⟩ ⟨h₃O, h₃u⟩ r₁ r₂ r₃ => ?_⟩
  -- the family
  obtain ⟨K, hK, hone⟩ := hcard _ h₁O _ h₂O _ h₃O r₁.path r₂.path r₃.path
    (Δ.IsRegularFamily 3 L 0 1 2) fun T hT => by
      obtain ⟨hex, U, hU, hd, hUP⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles hij hjl
        hil r₁.path r₂.path r₃.path hp hp' (fun T _ => Δ.hasTriangleCoefficients hij hjl _ _ _ T)
        (fun T _ => Δ.hasTriangleFredholm hij hjl hil r₁.path r₂.path r₃.path hp hp' T) T hT
      exact ⟨hex, U, hU, hd, fun M hM => ⟨hUP M hM, T, hT, M.2⟩⟩
  refine ⟨K, hK, fun {oab obc oac 𝒦 G} τ hK𝒦 hzero => ?_⟩
  obtain ⟨-, T, -, hfam⟩ := id hK
  obtain ⟨õ, hõ⟩ := exists_tamedExtension (A := Δ.pairData 0 2 hil) oac
  set f : S → S' → ℤ → ℤ := fun x v => signedTriangles τ K (D.w m) x.1 θ v.1
  set c : S → S → ℤ → ℤ := fun x y => signedDiscs oab (L 0 1) (D.w m) x.1 y.1
  set c' : S' → S' → ℤ → ℤ := fun x y => signedDiscs oac (L 0 2) (D.w m) x.1 y.1 with hc'
  have hc'õ : c' = tamedCount õ m (L 0 2) S' := funext fun x => funext fun y => funext fun n =>
    finsum_congr fun t => (FarFloer.Signs.diskSign_eq_of_sign_eq (o := oac) (o' := õ)
      r₃.path (FarFloer.Signs.isTamedPath_of_isPath (A := Δ.pairData 0 2 hil) r₃.path)
      (fun r b hr hb => hõ _ _ r b r₃.path hr hb) _).symm
  have hreg₃ : (D.pair 0 2 hil).IsMinusRegular 3 (L 0 2) := r₃.isMinusRegular
  have hnf : ∀ x v n, n < 0 → f x v n = 0 := fun x v n hn => by
    by_contra h'
    obtain ⟨t⟩ := TriangleLevels.nonempty_of_triangleWeightCount_ne_zero h'
    obtain ⟨g, -, h0, hm⟩ := exists_values_of_rigid Δ hfam h.notMem t.1
    exact hn.not_ge (hm _ h.basepoint_mem n t.2 ▸ h0 _ h.basepoint_mem)
  have hsq : convolve c' c' = 0 := hc'õ ▸ convolve_signedDiscs_self_eq_zero (D := D.pair 0 2 hil)
    (Δ.pairData 0 2 hil) hk r₃.path m õ hreg₃
    (fun P (h : (Δ.pairData 0 2 hil).IsPath P) => FarFloer.Signs.isTamedPath_of_isPath h)
    h.isClassClosed' hac
  -- the Leibniz rule on the two sets
  have hcomm : convolve f c' = convolve c f := by
    funext x v n
    have hL := TriangleLevels.convolve_signedTriangles_comm_of_antichain Δ hij hjl hil hp hp' r₁ r₂
      r₃ hK hk m h.antichain h.isClassClosed h.antichain_middle (fun _ _ _ => Iff.rfl) hac
      h.isClassClosed' (fun x hx y _ v hv => h.antichain_triangles x hx y v hv) x.2
      (mem_univ θ) v.2 τ hK𝒦 hzero n
    have h₁ := convolve_subtype (S := S) (a := signedDiscs oab (L 0 1) (D.w m))
      (b := fun (x' : D.Generator 0 1) (v : D.Generator 0 2) => signedTriangles τ K (D.w m) x' θ v)
      (x := x.1) (z := v.1) (n := n) (fun y hy k => Or.inl <| by_contra fun h' =>
          (DiscLevels.nonempty_of_weightCount_ne_zero h').elim fun t =>
            hy ((h.isClassClosed x.1 y ⟨t.1.1.1⟩).1 x.2))
    have h₂ := convolve_subtype (S := S')
      (a := fun (x : D.Generator 0 1) (v' : D.Generator 0 2) => signedTriangles τ K (D.w m) x θ v')
      (b := signedDiscs oac (L 0 2) (D.w m))
      (x := x.1) (z := v.1) (n := n) (fun y hy k => Or.inr <| by_contra fun h' =>
          (DiscLevels.nonempty_of_weightCount_ne_zero h').elim fun t =>
            hy ((h.isClassClosed' y v.1 ⟨t.1.1.1⟩).2 v.2))
    exact (h₂.symm.trans hL.symm).trans h₁
  exact ⟨fun x y n hn => DiscLevels.weightCount_of_neg
      (nonneg_of_disc (Δ.pairData 0 1 hij) r₁.path m) x.1 y.1 hn,
    fun x y n hn => DiscLevels.weightCount_of_neg
      (nonneg_of_disc (Δ.pairData 0 2 hil) r₃.path m) x.1 y.1 hn, hnf, hsq, hcomm, fun x =>
    TriangleLevels.isUnit_signedTriangles_zero Δ hij hjl hil hp hp' m r₁ r₂ r₃ hK τ hK𝒦
      (hone x.1 (e (.inl x)).1 ⟨x, rfl, rfl⟩), fun q => hc'õ ▸ h₃u r₃.path q hreg₃ õ,
    Or.inr ⟨(finite_singleton (0 : ℤ)).bddBelow, not_transGen_step_zero Δ hij hjl hil m
      r₃.path hfam h.notMem h.basepoint_mem h.loops e
      (fun x y n h' => TriangleLevels.nonempty_of_triangleWeightCount_ne_zero h')
      (fun y y' n h' => DiscLevels.nonempty_of_weightCount_ne_zero h') h.small_class h.lens
      Subset.rfl Subset.rfl h.eq_of_domain hk h.guard⟩⟩

end FurtherProofs.ContactClass

end
