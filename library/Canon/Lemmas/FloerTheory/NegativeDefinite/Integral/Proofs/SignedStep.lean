/-
Lemmas only: signed counts of selected triangles at one quadruple, with systems before the paths.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SignedTriangles
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerTheory.NegativeDefinite.Integral.Proofs.PointTwist
import Canon.Lemmas.FloerTheory.NegativeDefinite.Integral.Proofs.SelectedSigns
import Canon.Lemmas.FloerTheory.NegativeDefinite.Integral.Proofs.TopSystem
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.GenericFamilies

/-!
# The signed step at one quadruple

At a small quadruple there are finitely many systems of orientations of the first two pairs of
the lower circles, one for each choice of signs in the bands of the meridian and middle families,
chosen before any path.  At generic paths and families with the middle path near the complex
structure and the first top a cycle modulo two, one of them makes the signed counts of the
triangles with the top, selected invariantly under splicing, a chain map over the integers whose
reduction is the number of these triangles.

## Main definitions

* `FloerTheory.NegativeDefinite.HasSignedSelections`: every selection has a signed lift.

## Main results

* `FloerTheory.NegativeDefinite.exists_signedStep_topFirst`: the systems and the signed counts.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame FloerAnalysis.Degeneration
open FloerAnalysis.MinusTriangle FloerAnalysis.BasepointChange FloerTheory.TriangleLevels
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- Every selection of triangle classes with second corner `θ`, invariant under splicing, has at
`p` integral coefficients of its rigid triangles alone that vanish in negative multiplicities,
reduce to their numbers and are a chain map for the systems of the first and of the outer pair. -/
def HasSignedSelections {N : ℕ} (D : MultiDiagram N) {i j l : Fin N} (p : D.Surface)
    (θ : D.Generator j l) {𝒥ab 𝒥ac : Set D.PathOn}
    (oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)))
    (oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)))
    (Jab Jac : D.PathOn) (K : D.FamilyOn) : Prop :=
  ∀ P : ∀ x y v : SymmetricProductSpace D.Surface D.d,
      TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x y v → Prop,
    (∀ (x x' : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (φ : WhitneyClass _ _ x.1 x'.1) (ψ : TriangleClass _ _ _ x'.1 y.1 v.1),
      P _ _ _ (spliceFirst φ ψ) ↔ P _ _ _ ψ) →
    (∀ (x : D.Generator i j) (y y' : D.Generator j l) (v : D.Generator i l)
      (φ : WhitneyClass _ _ y.1 y'.1) (ψ : TriangleClass _ _ _ x.1 y'.1 v.1),
      P _ _ _ (spliceSecond φ ψ) ↔ P _ _ _ ψ) →
    (∀ (x : D.Generator i j) (y : D.Generator j l) (v' v : D.Generator i l)
      (ψ : TriangleClass _ _ _ x.1 y.1 v'.1) (φ : WhitneyClass _ _ v'.1 v.1),
      P _ _ _ (spliceThird ψ φ) ↔ P _ _ _ ψ) →
    ∃ f : D.Generator i j → D.Generator i l → ℤ → ℤ,
      (∀ x v n, n < 0 → f x v n = 0) ∧
      (∀ x v n, f x v n ≠ 0 → ∃ ψ : TriangleClass (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 θ.1 v.1,
        P _ _ _ ψ ∧ IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
          ψ 0 ∧ IsTriangleMultiplicity p ψ n) ∧
      (∀ x v n, (f x v n : ZMod 2) = selectedLevelCount (range ∘ D.curve i) (range ∘ D.curve j)
        (range ∘ D.curve l) p (θ := θ.1) (fun x' v' ψ => P x' θ.1 v' ψ) K x.1 v.1 n) ∧
      FlavourLevels.convolve (signedDiscs oab Jab p) f =
        FlavourLevels.convolve f (signedDiscs oac Jac p)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} (h : F.IsSmall Q K circ lo hi ch q hε hε') (hε20 : ε < 1 / 20)
  (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
  (Δ : MultiAnalyticData (F.quadruple h hS hc))

include hε20 in
/-- **The signed step at a quadruple.**  One of finitely many systems, given before the paths,
makes every selection of the triangles with the first top a chain map over the integers that
lifts their number modulo two. -/
theorem exists_signedStep_topFirst :
    ∃ V ∈ 𝓝 (complexStructurePath (d := (F.quadruple h hS hc).d)
        (SymmetricProductSpace (F.quadruple h hS hc).Surface (F.quadruple h hS hc).d)),
    ∃ (o₁ : (Fin t → ℤˣ) → CoherentOrientation
        {J : (F.quadruple h hS hc).PathOn | (Δ.pairData 0 1 (by decide)).IsPath J}
        (torus (range ∘ (F.quadruple h hS hc).curve 0))
        (torus (range ∘ (F.quadruple h hS hc).curve 1)))
      (o₂ : (Fin t → ℤˣ) → CoherentOrientation
        {J : (F.quadruple h hS hc).PathOn | (Δ.pairData 0 2 (by decide)).IsPath J}
        (torus (range ∘ (F.quadruple h hS hc).curve 0))
        (torus (range ∘ (F.quadruple h hS hc).curve 2))),
      Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun L _ =>
        J 1 2 ∈ V →
        (∀ y (k : ℤ), DiscLevels.count ((F.quadruple h hS hc).curve 1)
          ((F.quadruple h hS hc).curve 2) F.base (J 1 2) (h.topFirst hS hc) y k = 0) →
        LevelEnds ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 1)
          ((F.quadruple h hS hc).curve 2) F.base (J 0 1) (J 1 2) (J 0 2) (L 0 1 2) →
        ∃ s, HasSignedSelections (F.quadruple h hS hc) ((F.quadruple h hS hc).w ⟨0, Nat.one_pos⟩)
          (h.topFirst hS hc) (o₁ s) (o₂ s) (J 0 1) (J 0 2) (L 0 1 2) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp4 : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp4' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  -- the points, where the twists are taken
  obtain ⟨p, hp, htwist⟩ := exists_twist_topFirst h hε20 hS hc Δ
  obtain ⟨obc₀, oab, obc, oac, hsys⟩ := exists_systems_of_signs Δ (i := 0) (j := 1) (l := 2)
    (by decide) (by decide) (by decide) hp (z := F.base)
    (fun n m hm => (F.quadruple h hS hc).w_notMem ⟨0, Nat.one_pos⟩ n (mem_iUnion.2 ⟨m, hm⟩))
  obtain ⟨V, hV, htwist⟩ := htwist obc₀
  refine ⟨V, hV, oab, oac, fun i j J => ∀ hij : i < j, Δ.IsRegularPath 4 i j hij.ne J,
    fun i j hij => ?_, fun J hJ => ?_⟩
  · obtain ⟨G, hG, hd, hgood⟩ :=
      Δ.holdsForGenericPath_isRegularPath hp4 hp4' hij.ne
    exact ⟨G, hG, hd, fun P hP _ => hgood P hP⟩
  have h₁ : Δ.IsRegularPath 4 0 1 (by decide) (J 0 1) := hJ 0 1 (by decide) (by decide)
  have h₂ : Δ.IsRegularPath 4 1 2 (by decide) (J 1 2) := hJ 1 2 (by decide) (by decide)
  have h₃ : Δ.IsRegularPath 4 0 2 (by decide) (J 0 2) := hJ 0 2 (by decide) (by decide)
  refine ⟨fun i j l L => Δ.IsRegularFamily 4 J i j l L,
    fun i j l hij hjl => FarFloer.Signs.holdsForGenericTriangleFamily_isRegularFamily Δ hij.ne
      hjl.ne (hij.trans hjl).ne (hJ i j hij hij).path (hJ j l hjl hjl).path
      (hJ i l (hij.trans hjl) (hij.trans hjl)).path,
    fun L _ hL _ hJV hcyc hends => ?_⟩
  have hK := hL 0 1 2 (by decide) (by decide)
  obtain ⟨-, T, -, hfam⟩ := id hK
  obtain ⟨s, hs⟩ := htwist (J 1 2) hJV h₂.path (fun x y φ hμ O hO => Int.isUnit_iff.2
    (FarFloer.Signs.diskSign_eq_one_or_of_isRegularDisc (Δ.pairData 1 2 (by decide)) hp4 hp4'
      (fun _ hK => hK) obc₀ h₂.path hμ (fun u hu => h₂.regular h₂.path x y u
        (TR.mem_moduliSpace_iff_isDisc.1 hu).1 (GLUA.exists_ne_of_isMaslovIndex
          ((F.quadruple h hS hc).isCurveFamily_curve 1) ((F.quadruple h hS hc).isCurveFamily_curve 2)
          ((F.quadruple h hS hc).transverse 1 2 (by decide)) x.2 hμ one_ne_zero hu.2.choose
          hu.2.choose_spec.1)) hO)) hcyc
  obtain ⟨𝒦, G, hK𝒦, ⟨o⟩⟩ := (hsys s).2 h₁.path h₂.path h₃.path hfam
  refine ⟨s, fun P hfirst hsecond hthird => ⟨fun x v =>
    selectedSignedTriangles Δ P o (L 0 1 2) F.base x (h.topFirst hS hc) v, fun x v n hn => ?_,
    fun x v n hne => ?_,
    fun x v n => cast_selectedSignedTriangles Δ hp4 hp4' h₁ h₂ h₃ hK ⟨0, Nat.one_pos⟩ o hK𝒦 P
      hends x _ v n,
    convolve_selectedSignedTriangles_comm Δ hp4 hp4' h₁ h₂ h₃ hK rfl ⟨0, Nat.one_pos⟩ o hK𝒦 P
      hends hfirst hsecond hthird (hs (obc s) (hsys s).1)⟩⟩
  · exact triangleWeightCount_of_neg hends x _ v hn
  · obtain ⟨T', hT'⟩ : ∃ T' : LevelTriangle ((F.quadruple h hS hc).curve 0)
        ((F.quadruple h hS hc).curve 1) ((F.quadruple h hS hc).curve 2) F.base (L 0 1 2) x
        (h.topFirst hS hc) v n, P _ _ _ T'.1.1.1 := by
      by_contra! hno
      exact hne (finsum_eq_zero_of_forall_eq_zero fun T' => if_neg (hno T'))
    exact ⟨T'.1.1.1, hT', T'.1.1.2, T'.2⟩

end FloerTheory.NegativeDefinite

end
