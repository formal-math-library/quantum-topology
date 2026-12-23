/-
Lemmas only: a matching by signed triangles near the complex structure.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.NearlySymmetric
import Canon.Lemmas.FloerApplications.Signs.Marked.MoveTriple
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.Systems
import Canon.Lemmas.FloerTheory.HFInvariance.Finger.Proofs.StepClasses
import Canon.Lemmas.FloerTheory.HFInvariance.PointedMatching
import Canon.Lemmas.FloerTheory.Invariance.Differences.Proofs.BaseTriple
import Canon.Lemmas.FloerTheory.Invariance.MatchingCore
import Canon.Lemmas.FloerTheory.Invariance.Proofs.SignedDiscs
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.RegionUnits
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusRelation

/-!
# A matching by triangles from the data of a move

Let three families with one basepoint carry a system for tamed triangles, let sets of generators
of the outer pairs be closed under classes with antichains of domains, and let the middle corner
be a signed cycle at regular paths arbitrarily near the complex structure.  Where each source has a
small triangle to its partner and each pair a lens, and classes read at finitely many points tell
the targets apart beside a guard of loops, there are regular paths of the outer pairs and a family
whose signed triangles cancel the matching in the flavour (Ozsváth and Szabó, *Holomorphic disks
and topological invariants for closed three-manifolds*, Proposition 9.8 and Theorem 9.5, with
Lemmas 4.13 and 4.14).

## Main results

* `FloerTheory.Differences.exists_isMatching_of_triangles`: the paths and the matching.
* `FloerTheory.Differences.exists_systems_forall_isMatching`: on the triple of a move, the first
  triple of systems too.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Degeneration FloerAnalysis.Orientation
open FloerAnalysis.HS (IsTriangleMultiplicities)
open FloerAnalysis.FlavourLevels (HasDomainAntichain HasStrongDomainAntichain IsClassClosed
  IsPlusRegular convolve HasFiniteSupport)
open FarFloer.ContactIndependence (TriangleOrientation)
open FarFloer.Signs (IsTamedTriangleFamily restrictPaths restrictTriangle)
open FloerTheory.TriangleLevels (HasTriangleAntichain HasSmallTriangles signedDiscs signedTriangles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerTheory.Differences

/-- A convolution over all middle generators is one over a set off which a factor vanishes. -/
theorem convolve_subtype {A B C R : Type*} [CommRing R] [Finite B] {S : Set B}
    {a : A → B → ℤ → R} {b : B → C → ℤ → R} {x : A} {z : C} {n : ℤ}
    (h : ∀ y ∉ S, ∀ k, a x y k = 0 ∨ b y z (n - k) = 0) :
    convolve a b x z n = convolve (fun x (y : S) => a x y) (fun (y : S) z => b y z) x z n := by
  unfold convolve
  rw [finsum_set_coe_eq_finsum_mem (f := fun y => ∑ k ∈ Finset.Icc 0 n, a x y k * b y z (n - k))]
  classical
  refine finsum_congr fun y => ?_
  rw [finsum_eq_if]
  split_ifs with hy
  · rfl
  · exact Finset.sum_eq_zero fun k _ => by rcases h y hy k with e | e <;> simp [e]

section Generic

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hall : ∀ a, a = i ∨ a = j ∨ a = l)
  (hk : D.k = 1) (m : Fin D.k)
  {oab : TamedOrientations (D.pair i j hij)} {obc : TamedOrientations (D.pair j l hjl)}
  {oac : TamedOrientations (D.pair i l hil)}
  (htri : ∀ Jab Jbc Jac, IsTamedPath (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) Jab →
    IsTamedPath (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) Jbc →
    IsTamedPath (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) Jac →
    ∃ G₀, Nonempty (TriangleOrientation oab obc oac Jab Jbc Jac
      {K | IsTamedTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) K} G₀))
  {Gab : Set (D.Generator i j)} {Gbc : Set (D.Generator j l)} {Gac : Set (D.Generator i l)}
  (hab : HasDomainAntichain (D.pair i j hij) Gab) (hab' : IsClassClosed (D.pair i j hij) Gab)
  (hbc : HasDomainAntichain (D.pair j l hjl) Gbc) (hbc' : IsClassClosed (D.pair j l hjl) Gbc)
  (hac' : IsClassClosed (D.pair i l hil) Gac)
  (hanti : ∀ x ∈ Gab, ∀ y ∈ Gbc, ∀ v ∈ Gac, HasTriangleAntichain ∅ x y v)
  {θ : D.Generator j l} (hθ : θ ∈ Gbc) [Fact (1 ≤ (3 : ℝ≥0∞))]
  (hcyc : ∀ O ∈ 𝓝 (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)),
    ∃ P ∈ O, Δ.IsRegularPath 3 j l hjl P ∧
      ∀ (y : D.Generator j l) (k : ℤ), signedDiscs obc P (D.w m) θ y k = 0)
  {E : Type*} [Finite E] (e : Gab ⊕ (E ⊕ E) ≃ Gac)
  (hregion : ∀ x : Gab, HasSmallTriangles x.1 θ (e (.inl x)).1)
  (hunit : ∀ q : E, ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)) in
    𝓝[{K | (Δ.pairData i l hil).IsPath K}]
      complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
    (D.pair i l hil).IsMinusRegular 3 K →
      IsUnit (tamedCount oac m K Gac (e (.inr (.inl q))) (e (.inr (.inr q))) 0))
  {Q : Set D.Surface} (hQfin : Q.Finite) (hQ : ∀ p ∈ Q, ∀ a k, p ∉ range (D.curve a k))
  (hw : D.w m ∈ Q)
  (hfree : ∀ n : Fin D.d → ℤ, ∃ (φ : WhitneyClass (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) θ.1 θ.1) (f : D.Surface → ℤ),
      IsDomain (range ∘ D.curve j) (range ∘ D.curve l) φ f ∧
      IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 0 ∧ (∀ p ∈ Q, f p = 0) ∧
      ∀ k t, (∀ a, D.curve j k (Circle.exp t) ∉ range (D.curve l a)) →
        HasJump f (D.curve j k) t (n k))
  (hsmall : ∀ x : Gab, ∃ (ψ : TriangleClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1.1 θ.1 (e (.inl x)).1.1)
      (g : D.Surface → ℤ),
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
      IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ g ∧ ∀ p ∈ Q, g p = 0)
  (hlens : ∀ q : E, ∃ (β : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
      (e (.inr (.inl q))).1.1 (e (.inr (.inr q))).1.1) (g : D.Surface → ℤ),
    IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) β 1 ∧
      IsDomain (range ∘ D.curve i) (range ∘ D.curve l) β g ∧ ∀ p ∈ Q, g p = 0)
  (hsep : ∀ (y y' : Gab ⊕ E) (φ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) (e (Sum.map id Sum.inr y)).1.1 (e (Sum.map id Sum.inr y')).1.1)
    (g : D.Surface → ℤ), IsDomain (range ∘ D.curve i) (range ∘ D.curve l) φ g →
      (∀ p ∈ Q, g p = 0) → y = y')
  {F : Flavour}
  (hflav : (BddBelow F.levels ∧ HasLoopGuard (D.pair i l hil) (range D.w) Q Gac) ∨
    (HasStrongDomainAntichain (D.pair i j hij) Gab ∧ HasLoopGuard (D.pair i l hil) ∅ Q Gac))

include hall hk htri hab hab' hbc hbc' hac' hanti hθ hcyc hregion hunit hQfin hQ hw hfree hsmall
  hlens hsep hflav

/-- **Signed triangles near the complex structure cancel the matching** at regular paths of the
outer pairs. -/
theorem exists_isMatching_of_triangles :
    ∃ J J', IsPlusRegular (Δ.pairData i j hij) J ∧ IsPlusRegular (Δ.pairData i l hil) J' ∧
      ∃ f, IsMatching e (tamedCount oab m J Gab) (tamedCount oac m J' Gac) f F := by
  classical
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hQoff : Q ⊆ offCurves (range ∘ D.curve i) (range ∘ D.curve l) := fun p h =>
    mem_offCurves_of_notMem (hQ p h i) (hQ p h l)
  have hguard : HasLoopGuard (D.pair i l hil) (range D.w) Q Gac :=
    hflav.elim And.right fun h => h.2.mono (empty_subset _) Subset.rfl
  have hac : HasDomainAntichain (D.pair i l hil) Gac := hguard.hasDomainAntichain hQoff
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  -- the paths
  obtain ⟨O, hO, hcard⟩ := TriangleLevels.exists_nhds_forall_card_levelTriangle_zero Δ hij hjl hil
    hall hp hp' m hk (y := θ) (R := fun x v => ∃ x' : Gab, x = x'.1 ∧ v = (e (.inl x')).1)
    (fun x v ⟨x', hx, hv⟩ => hx ▸ hv ▸ hregion x')
  obtain ⟨J₂, hJ₂O, hJ₂, hzero⟩ := hcyc O hO
  obtain ⟨J₁, hJ₁O, -, hJ₁⟩ :=
    (Δ.pairData i j hij).toNearlySymmetricData.exists_generic_near_complexStructure
      (Δ.holdsForGenericPath_isRegularPath hp hp' hij) hO
  obtain ⟨J₃, ⟨hJ₃O, hJ₃u⟩, hJ₃p, hJ₃⟩ :=
    (Δ.pairData i l hil).toNearlySymmetricData.exists_generic_near_complexStructure
      (Δ.holdsForGenericPath_isRegularPath hp hp' hil)
      (inter_mem hO (eventually_nhdsWithin_iff.1 (eventually_all.2 hunit)))
  let L : Fin N → Fin N → D.PathOn := fun a b => if a = i then if b = j then J₁ else J₃ else J₂
  have e₁ : L i j = J₁ := (if_pos rfl).trans (if_pos rfl)
  have e₂ : L j l = J₂ := if_neg hij.symm
  have e₃ : L i l = J₃ := (if_pos rfl).trans (if_neg hjl.symm)
  have r₁ : Δ.IsRegularPath 3 i j hij (L i j) := e₁.symm ▸ hJ₁
  have r₂ : Δ.IsRegularPath 3 j l hjl (L j l) := e₂.symm ▸ hJ₂
  have r₃ : Δ.IsRegularPath 3 i l hil (L i l) := e₃.symm ▸ hJ₃
  -- the family and its system
  obtain ⟨K, hK, hone⟩ := hcard _ (e₁.symm ▸ hJ₁O) _ (e₂.symm ▸ hJ₂O) _ (e₃.symm ▸ hJ₃O)
    r₁.path r₂.path r₃.path (Δ.IsRegularFamily 3 L i j l) fun T hT => by
      obtain ⟨hex, U, hU, hd, hUP⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles hij hjl
        hil r₁.path r₂.path r₃.path hp hp' (fun T _ => Δ.hasTriangleCoefficients hij hjl _ _ _ T)
        (fun T _ => Δ.hasTriangleFredholm hij hjl hil r₁.path r₂.path r₃.path hp hp' T) T hT
      exact ⟨hex, U, hU, hd, fun M hM => ⟨hUP M hM, T, hT, M.2⟩⟩
  obtain ⟨-, T, -, hfam⟩ := id hK
  have t₁ := fun P (h : (Δ.pairData i j hij).IsPath P) => FarFloer.Signs.isTamedPath_of_isPath h
  have t₂ := fun P (h : (Δ.pairData j l hjl).IsPath P) => FarFloer.Signs.isTamedPath_of_isPath h
  have t₃ := fun P (h : (Δ.pairData i l hil).IsPath P) => FarFloer.Signs.isTamedPath_of_isPath h
  obtain ⟨G₀, ⟨o₀⟩⟩ := htri _ _ _ (t₁ _ r₁.path) (t₂ _ r₂.path) (t₃ _ r₃.path)
  let o := restrictTriangle o₀ t₁ t₂ t₃
  have hang : ∀ a k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => D.curve a k (Circle.exp t) :=
    fun a k => (D.curve_isSmoothEmbedding a k).contMDiff.comp contMDiff_circleExp
  have hK𝒦 : IsTamedTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) K :=
    FarFloer.Signs.isTamedTriangleFamily_of_isTriangleFamily (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (hang i) (hang j) (hang l) hfam
  -- the restricted systems have the tamed signs
  have hdiscs : ∀ {a b : Fin N} (h : a ≠ b) (os : TamedOrientations (D.pair a b h))
      (ht : ∀ P, (Δ.pairData a b h).IsPath P → IsTamedPath (torus (range ∘ D.curve a))
        (torus (range ∘ D.curve b)) P) {P : D.PathOn} (_ : (Δ.pairData a b h).IsPath P)
      (x y : D.Generator a b) (n : ℤ),
      signedDiscs (restrictPaths os ht) P (D.w m) x y n = signedDiscs os P (D.w m) x y n :=
    fun h os ht P hP x y n => finsum_congr fun t =>
      FarFloer.Signs.diskSign_eq_of_sign_eq (o := os) (o' := restrictPaths os ht) (ht _ hP) hP
        (fun _ _ _ _ => rfl) _
  set f : Gab → Gac → ℤ → ℤ := fun x v n => signedTriangles o K (D.w m) x.1 θ v.1 n with hf
  set c := tamedCount oab m (L i j) Gab with hc
  set c' := tamedCount oac m (L i l) Gac with hc'
  have hreg₁ : (D.pair i j hij).IsMinusRegular 3 (L i j) := r₁.isMinusRegular
  have hreg₃ : (D.pair i l hil).IsMinusRegular 3 (L i l) := r₃.isMinusRegular
  refine ⟨L i j, L i l, ⟨r₁.path, hreg₁⟩, ⟨r₃.path, hreg₃⟩, f, ?_⟩
  have hnc : ∀ x y n, n < 0 → c x y n = 0 := fun x y n hn =>
    DiscLevels.weightCount_of_neg (nonneg_of_disc (Δ.pairData i j hij) r₁.path m) x.1 y.1 hn
  have hnc' : ∀ x y n, n < 0 → c' x y n = 0 := fun x y n hn =>
    DiscLevels.weightCount_of_neg (nonneg_of_disc (Δ.pairData i l hil) r₃.path m) x.1 y.1 hn
  have hnf : ∀ x v n, n < 0 → f x v n = 0 := fun x v n hn => by
    by_contra h
    obtain ⟨t⟩ := TriangleLevels.nonempty_of_triangleWeightCount_ne_zero h
    obtain ⟨g, -, h0, hm⟩ := exists_values_of_rigid Δ hfam hQ t.1
    exact hn.not_ge (hm _ hw n t.2 ▸ h0 _ hw)
  have hsq : convolve c' c' = 0 := convolve_signedDiscs_self_eq_zero (D := D.pair i l hil)
    (Δ.pairData i l hil) hk r₃.path m oac hreg₃ t₃ hac' hac
  -- the Leibniz rule on the two sets
  have hcomm : convolve f c' = convolve c f := by
    funext x v n
    have hL := TriangleLevels.convolve_signedTriangles_comm_of_antichain Δ hij hjl hil hp hp' r₁ r₂
      r₃ hK hk m hab hab' hbc hbc' hac hac' hanti x.2 hθ v.2 o hK𝒦
      (fun y k => (hdiscs hjl obc t₂ r₂.path θ y k).trans (e₂.symm ▸ hzero y k)) n
    have h₁ := convolve_subtype (S := Gab) (a := signedDiscs (restrictPaths oab t₁) (L i j) (D.w m))
      (b := fun (x' : D.Generator i j) (v : D.Generator i l) => signedTriangles o K (D.w m) x' θ v)
      (x := x.1) (z := v.1) (n := n) (fun y hy k => Or.inl <|
        (hdiscs hij oab t₁ r₁.path x.1 y k).trans <| by_contra fun h =>
          (DiscLevels.nonempty_of_weightCount_ne_zero h).elim fun t =>
            hy ((hab' x.1 y ⟨t.1.1.1⟩).1 x.2))
    have h₂ := convolve_subtype (S := Gac)
      (a := fun (x : D.Generator i j) (v' : D.Generator i l) => signedTriangles o K (D.w m) x θ v')
      (b := signedDiscs (restrictPaths oac t₃) (L i l) (D.w m))
      (x := x.1) (z := v.1) (n := n) (fun y hy k => Or.inr <|
        (hdiscs hil oac t₃ r₃.path y v.1 (n - k)).trans <| by_contra fun h =>
          (DiscLevels.nonempty_of_weightCount_ne_zero h).elim fun t =>
            hy ((hac' y v.1 ⟨t.1.1.1⟩).2 v.2))
    refine (Eq.trans ?_ ((h₂.symm.trans hL.symm).trans h₁)).trans ?_ <;>
      refine finsum_congr fun y => Finset.sum_congr rfl fun k _ => ?_
    · exact congrArg _ (hdiscs hil oac t₃ r₃.path y.1 v.1 (n - k)).symm
    · exact congrArg (fun r => r * _) (hdiscs hij oab t₁ r₁.path x.1 y.1 k)
  refine ⟨hnc, hnc', hnf, hsq, hcomm, fun x =>
    TriangleLevels.isUnit_signedTriangles_zero Δ hij hjl hil hp hp' m r₁ r₂ r₃ hK o hK𝒦
      (hone x.1 (e (.inl x)).1 ⟨x, rfl, rfl⟩), fun q => ?_, ?_⟩
  · exact Eq.subst (motive := fun P : D.PathOn => IsUnit
      (tamedCount oac m P Gac (e (.inr (.inl q))) (e (.inr (.inr q))) 0)) e₃.symm
      (hJ₃u hJ₃p q hJ₃.isMinusRegular)
  have htri' : ∀ x y n, f x y n ≠ 0 → Nonempty (MinusTriangle.LevelTriangle (D.curve i) (D.curve j)
      (D.curve l) (D.w m) K x.1 θ y.1 n) :=
    fun x y n h => TriangleLevels.nonempty_of_triangleWeightCount_ne_zero h
  have hdisc : ∀ y y' n, c' y y' n ≠ 0 → Nonempty (DiscLevels.Counted
      (fun a b (t : Disc (D.curve i) (D.curve l) (L i l) a b) => t.1.1) (D.w m) y.1 y'.1 n) :=
    fun y y' n h => DiscLevels.nonempty_of_weightCount_ne_zero h
  rcases hflav with ⟨hb, -⟩ | ⟨hs, hg⟩
  · exact Or.inr ⟨hb, not_transGen_step_zero Δ hij hjl hil m r₃.path hfam hQ hw hfree e htri' hdisc
      hsmall hlens Subset.rfl Subset.rfl hsep hk hguard⟩
  refine Or.inl ⟨hasFiniteSupport_signedDiscs (D := D.pair i j hij) (Δ.pairData i j hij) hk r₁.path
      m oab hp hp' hreg₁ hs,
    hasFiniteSupport_signedDiscs (D := D.pair i l hil) (Δ.pairData i l hil) hk r₃.path m oac hp hp'
      hreg₃ (hg.hasStrongDomainAntichain hQoff), ?_,
    not_transGen_step Δ hij hjl hil m r₃.path hfam hQ hw hfree e htri' hdisc
      hsmall hlens Subset.rfl Subset.rfl hsep hg⟩
  exact hasFiniteSupport_triangleWeightCount_third Δ hij hjl hil hfam hQfin hQ _ hw (G := Gab)
    (G' := Gac) hfree fun v hv φ g hμ hg' h0 p hp =>
      hg v hv φ g hμ hg' (fun _ h => absurd h (notMem_empty _)) h0 p (hQoff hp)

end Generic

open FloerAnalysis.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower isDiagramFamily_upper)
open FarFloer.Signs (moveTriple)

/-- The triple of a move of the upper circles of `D` to `c`. -/
abbrev upperTriple {D : PointedDiagram} {c : Fin D.d → Circle → D.Surface}
    (hc : IsDiagramFamily D c) (hbc : CurveFamily.Crosses D.upper c)
    (hx : CurveFamily.Crosses D.lower c)
    (h3 : Manifold3.circleSet D.lower ∩ Manifold3.circleSet D.upper ∩ Manifold3.circleSet c = ∅) :
    MultiDiagram 3 :=
  moveTriple (isDiagramFamily_lower D) (isDiagramFamily_upper D) hc D.crosses hbc hx h3

variable {D : PointedDiagram} (hk : D.k = 1) (m : Fin D.k)
  {c : Fin D.d → Circle → D.Surface} (hc : IsDiagramFamily D c)
  (hbc : CurveFamily.Crosses D.upper c) (hx : CurveFamily.Crosses D.lower c)
  (h3 : Manifold3.circleSet D.lower ∩ Manifold3.circleSet D.upper ∩ Manifold3.circleSet c = ∅)
  (hspan : ∀ i, ∃ n : Fin D.d → ℤ, ∀ u : C(D.Surface, Circle),
    Circle.degree (u.comp ⟨c i, (hc.isSmoothEmbedding i).isEmbedding.continuous⟩) =
      ∑ k, n k * Circle.degree
        (u.comp ⟨D.upper k, (D.upper_isSmoothEmbedding k).isEmbedding.continuous⟩))
  (hjoined : ∀ y y' : ↥(torus (range ∘ D.upper) ∩ torus (range ∘ c)),
    Nonempty (WhitneyClass (torus (range ∘ D.upper)) (torus (range ∘ c))
      (y : SymmetricProductSpace D.Surface D.d) y'))
  (Δ : MultiAnalyticData (upperTriple hc hbc hx h3))

variable {S : Set D.Generator} {Gbc : Set ((upperTriple hc hbc hx h3).Generator 1 2)}
  {S' : Set (withCircles (isDiagramFamily_lower D) hc hx).Generator}
  (hS : HasDomainAntichain D S) (hS' : IsClassClosed D S)
  (hbc₁ : HasDomainAntichain ((upperTriple hc hbc hx h3).pair 1 2 (by decide)) Gbc)
  (hbc₂ : IsClassClosed ((upperTriple hc hbc hx h3).pair 1 2 (by decide)) Gbc)
  (hT : IsClassClosed (withCircles (isDiagramFamily_lower D) hc hx) S')
  (hanti : ∀ (x : (upperTriple hc hbc hx h3).Generator 0 1), x ∈ S →
    ∀ (y : (upperTriple hc hbc hx h3).Generator 1 2), y ∈ Gbc →
    ∀ (v : (upperTriple hc hbc hx h3).Generator 0 2), v ∈ S' →
    HasTriangleAntichain ∅ x y v)
  {θ : (upperTriple hc hbc hx h3).Generator 1 2} (hθ : θ ∈ Gbc) [Fact (1 ≤ (3 : ℝ≥0∞))]
  {obcd : CoherentOrientation
    {P : (upperTriple hc hbc hx h3).PathOn | (Δ.pairData 1 2 (by decide)).IsPath P}
    (torus (range ∘ (upperTriple hc hbc hx h3).curve 1))
    (torus (range ∘ (upperTriple hc hbc hx h3).curve 2))}
  (hcyc : ∀ Good : (upperTriple hc hbc hx h3).PathOn → Prop,
    (Δ.pairData 1 2 (by decide)).HoldsForGenericPath Good →
    ∀ O ∈ 𝓝 (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)),
      ∃ P ∈ O, Δ.IsGoodPath 3 1 2 (by decide) P ∧ Good P ∧
        ∀ (y : (upperTriple hc hbc hx h3).Generator 1 2) (k : ℤ),
          signedDiscs obcd P (D.w m) θ y k = 0)
  {E : Type*} [Finite E] (e : S ⊕ (E ⊕ E) ≃ S')
  (hregion : ∀ x : S, HasSmallTriangles (D := upperTriple hc hbc hx h3) (i := 0) (j := 1) (l := 2)
    x.1 θ (e (.inl x)).1)
  (hunit : ∀ q : E, ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)) in
    𝓝[{K : (upperTriple hc hbc hx h3).PathOn | (Δ.pairData 0 2 (by decide)).IsPath K}]
      complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
    ((upperTriple hc hbc hx h3).pair 0 2 (by decide)).IsMinusRegular 3 K →
      ∀ o : TamedOrientations (withCircles (isDiagramFamily_lower D) hc hx),
        IsUnit (tamedCount o m K S' (e (.inr (.inl q))) (e (.inr (.inr q))) 0))
  {Q : Set D.Surface} (hQfin : Q.Finite)
  (hQ : ∀ p ∈ Q, ∀ k, p ∉ range (D.lower k) ∧ p ∉ range (D.upper k) ∧ p ∉ range (c k))
  (hw : D.w m ∈ Q)
  (hfree : ∀ n : Fin D.d → ℤ, ∃ (φ : WhitneyClass (torus (range ∘ D.upper))
    (torus (range ∘ c)) θ.1 θ.1) (f : D.Surface → ℤ),
      IsDomain (range ∘ D.upper) (range ∘ c) φ f ∧
      IsMaslovIndex (range ∘ D.upper) (range ∘ c) φ 0 ∧ (∀ p ∈ Q, f p = 0) ∧
      ∀ k t, (∀ a, D.upper k (Circle.exp t) ∉ range (c a)) →
        HasJump f (D.upper k) t (n k))
  (hsmall : ∀ x : S, ∃ (ψ : TriangleClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (torus (range ∘ c)) x.1.1 θ.1 (e (.inl x)).1.1)
      (g : D.Surface → ℤ),
    IsTriangleIndex (range ∘ D.lower) (range ∘ D.upper) (range ∘ c) ψ 0 ∧
      IsTriangleMultiplicities D.lower D.upper c ψ g ∧ ∀ p ∈ Q, g p = 0)
  (hlens : ∀ q : E, ∃ (β : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ c))
      (e (.inr (.inl q))).1.1 (e (.inr (.inr q))).1.1) (g : D.Surface → ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ c) β 1 ∧
      IsDomain (range ∘ D.lower) (range ∘ c) β g ∧ ∀ p ∈ Q, g p = 0)
  (hsep : ∀ (y y' : S ⊕ E) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ c)) (e (Sum.map id Sum.inr y)).1.1 (e (Sum.map id Sum.inr y')).1.1)
    (g : D.Surface → ℤ), IsDomain (range ∘ D.lower) (range ∘ c) φ g →
      (∀ p ∈ Q, g p = 0) → y = y')
  {F : Flavour}
  (hflav : (BddBelow F.levels ∧
      HasLoopGuard (withCircles (isDiagramFamily_lower D) hc hx) (range D.w) Q S') ∨
    (HasStrongDomainAntichain D S ∧
      HasLoopGuard (withCircles (isDiagramFamily_lower D) hc hx) ∅ Q S'))

include hk hspan hjoined Δ hS hS' hbc₁ hbc₂ hT hanti hθ hcyc hregion hunit hQfin hQ hw hfree
  hsmall hlens hsep hflav

/-- **One triple of systems of a move, and matchings for all that follow it**: the data of
`FloerTheory.Differences.exists_isMatching_of_triangles` on the triple of a move of the upper circles
give a first triple such that every pair of systems related by it has regular paths with a
matching. -/
theorem exists_systems_forall_isMatching :
    ∃ (o₀ : TamedOrientations D)
      (obc : TamedOrientations (withCircles (isDiagramFamily_upper D) hc hbc))
      (q₀ : TamedOrientations (withCircles (isDiagramFamily_lower D) hc hx)),
      ∀ (õ : TamedOrientations D)
        (q : TamedOrientations (withCircles (isDiagramFamily_lower D) hc hx)),
        (∀ Jab Jbc Jac 𝒦 G₀, Nonempty (TriangleOrientation o₀ obc q₀ Jab Jbc Jac 𝒦 G₀) →
          Nonempty (TriangleOrientation õ obc q Jab Jbc Jac 𝒦 G₀)) →
        ∃ (A : AnalyticData D) (A' : AnalyticData (withCircles (isDiagramFamily_lower D) hc hx))
          (J : FlavourLevels.PlusPath D)
          (J' : FlavourLevels.PlusPath (withCircles (isDiagramFamily_lower D) hc hx)),
          IsPlusRegular A J ∧ IsPlusRegular A' J' ∧
            ∃ f, IsMatching e (tamedCount õ m J S) (tamedCount q m J' S') f F := by
  have hno : ∀ i j k, range (D.lower i) ∩ range (D.upper j) ∩ range (c k) = ∅ := fun i j k =>
    subset_empty_iff.1 fun p ⟨⟨h₁, h₂⟩, h₃⟩ =>
      h3.subset ⟨⟨mem_iUnion.2 ⟨i, h₁⟩, mem_iUnion.2 ⟨j, h₂⟩⟩, mem_iUnion.2 ⟨k, h₃⟩⟩
  have hsmooth : ∀ a k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
      fun t : ℝ => (upperTriple hc hbc hx h3).curve a k (Circle.exp t) :=
    fun a k =>
      ((upperTriple hc hbc hx h3).curve_isSmoothEmbedding a k).contMDiff.comp contMDiff_circleExp
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have := NeZero.mk D.d_pos.ne'
  obtain ⟨oab, -, -, -⟩ := FarFloer.Signs.hasTamedTriangleSystems D.Surface D.d D.lower D.upper c
    D.d_pos hno ((upperTriple hc hbc hx h3).isCurveFamily_curve 0)
    ((upperTriple hc hbc hx h3).isCurveFamily_curve 1)
    ((upperTriple hc hbc hx h3).isCurveFamily_curve 2) D.crosses hbc hx (hsmooth 0) (hsmooth 1)
    (hsmooth 2)
  obtain ⟨o₀, obc, q₀, -, hobc, hbase⟩ := exists_baseTriple_of_data hk hc hbc hx hno hspan hjoined
    oab (A := Δ.pairData 1 2 (by decide)) obcd
  refine ⟨o₀, obc, q₀, fun õ q hrel => ⟨Δ.pairData 0 1 (by decide), Δ.pairData 0 2 (by decide), ?_⟩⟩
  refine exists_isMatching_of_triangles (D := upperTriple hc hbc hx h3) Δ (i := 0) (j := 1) (l := 2)
    (by decide)
    (by decide) (by decide) (by decide) hk m (oab := õ) (obc := obc) (oac := q)
    (fun Jab Jbc Jac ha hb hc' => (hbase Jab Jbc Jac ha hb hc').imp fun G₀ h => hrel _ _ _ _ _ h)
    hS hS' hbc₁ hbc₂ hT (fun x hx' => hanti x hx') hθ (fun O hO => ?_) e hregion
    (fun q' => ?_) hQfin (fun p hp a k => ?_) hw hfree hsmall hlens hsep hflav
  · obtain ⟨P, hPO, hP, -, hzero⟩ := hcyc (fun _ => True)
      (HS.holdsForGenericPath_of_forall _ fun _ => trivial) O hO
    refine ⟨P, hPO, hP.toIsRegularPath, fun y k => ?_⟩
    rw [← hzero y k]
    exact finsum_congr fun t => hobc hP.path _ _
  · exact Eventually.mono (hunit q') fun (K : (upperTriple hc hbc hx h3).PathOn) hK hr => hK hr q
  · fin_cases a
    exacts [(hQ p hp k).1, (hQ p hp k).2.1, (hQ p hp k).2.2]

end FloerTheory.Differences

end
