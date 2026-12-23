import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.LensSpace.Integral.Proofs.WindingTopCycle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Marked.Proofs.TriangleSystems
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Triangle.Proofs.BaseSystems
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Triangle.Proofs.RigidMatching
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Triangle.Proofs.Systems

/-!
# Systems on a winding triple

The surgery's pair of a winding triple has no periodic domain off a basepoint, as the surgery is a
rational homology sphere, and the generators of the winding family and the cores are joined.  So
any two systems of orientations of these pairs, in particular one in which the distinguished
point is a cycle, carry with some system of the knot's pair one for the triangles of all nearly
symmetric families, the same for both basepoints.

## Main results

* `FurtherProofs.DInvariant.FarFloer.LensSpace.exists_system_of_rigid`: on a triple of a
  multi-diagram.
* `FurtherProofs.DInvariant.FarFloer.LensSpace.exists_surgerySystem`: on a winding triple.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis FloerAnalysis.Orientation
  FloerAnalysis.Surgery FarFloer.Signs FurtherProofs.DInvariant.FarFloer.Signs
  FarFloer.ContactIndependence

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.LensSpace

/-- **Systems on a rigid and a joined pair.**  If the loops of the first pair have constant domains
and the generators of the second are joined, any systems of the two for the paths of the data
have one of the third pair with which they orient all triangles of the data. -/
theorem exists_system_of_rigid (htamed : HasTamedTriangleSystems) {n : ℕ} {N : MultiDiagram n}
    (Δ : MultiAnalyticData N) {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hconst : ∀ (x : ↥(torus (range ∘ N.curve i) ∩ torus (range ∘ N.curve j)))
      (φ : WhitneyClass (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))
        (x : SymmetricProductSpace N.Surface N.d) x) (f : N.Surface → ℤ),
      IsDomain (range ∘ N.curve i) (range ∘ N.curve j) φ f →
        ∃ c, ∀ p ∈ offCurves (range ∘ N.curve i) (range ∘ N.curve j), f p = c)
    (hjoined : ∀ y y' : ↥(torus (range ∘ N.curve j) ∩ torus (range ∘ N.curve l)),
      Nonempty (WhitneyClass (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l))
        (y : SymmetricProductSpace N.Surface N.d) y'))
    (oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
      (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)))
    (obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
      (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l))) :
    ∃ oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
        (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l)),
      ∀ (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)),
        (Δ.pairData i j hij).IsPath Jab → (Δ.pairData j l hjl).IsPath Jbc →
        (Δ.pairData i l hil).IsPath Jac →
        ∃ (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)))
          (G : Set (N.Generator i j)),
          (∀ (T : ℝ) (K), IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j)
            (range ∘ N.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K → K ∈ 𝒦) ∧
          Nonempty (TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) := by
  have : NeZero N.d := ⟨N.d_pos.ne'⟩
  obtain ⟨F, hF⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨-, -, -, hdiag, -, hVab, hg⟩ := (hF i j).1
  obtain ⟨-, -, -, -, -, hVlj, -⟩ := (hF l j).1
  have hang : ∀ m k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => N.curve m k (Circle.exp θ) :=
    fun m k => (N.curve_isSmoothEmbedding m k).contMDiff.comp contMDiff_circleExp
  obtain ⟨Oab, Obc, Oac, hO⟩ := exists_baseSystems htamed N.d_pos
    (N.no_triple_point i j l hij hjl hil) (N.isCurveFamily_curve i)
    (N.isCurveFamily_curve j) (N.isCurveFamily_curve l) (N.transverse i j hij)
    (N.transverse j l hjl) (N.transverse i l hil) (hang i) (hang j) (hang l) Δ.marked
    Δ.nearDiagonal Δ.metric hdiag hg (disjoint_union_right.1 hVab).1
    (disjoint_union_right.1 hVab).2 (disjoint_union_right.1 hVlj).1
  have htame : ∀ {a b : Fin n} (h : a ≠ b)
      {P : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)},
      (Δ.pairData a b h).IsPath P →
        IsTamedPath (torus (range ∘ N.curve a)) (torus (range ∘ N.curve b)) P :=
    fun h _ hP => isTamedPath_of_isPath (D := N.pair _ _ h) hP
  let o₀ab := restrictPaths (𝒥 := {P | (Δ.pairData i j hij).IsPath P}) Oab fun _ hP => htame hij hP
  let o₀bc := restrictPaths (𝒥 := {P | (Δ.pairData j l hjl).IsPath P}) Obc fun _ hP => htame hjl hP
  let o₀ac := restrictPaths (𝒥 := {P | (Δ.pairData i l hil).IsPath P}) Oac fun _ hP => htame hil hP
  obtain ⟨oac, hoac⟩ := exists_system_forall_of_rigid (o₀ab := o₀ab) (oab := oab)
    (o₀bc := o₀bc) (obc := obc) (N.isCurveFamily_curve i) (N.isCurveFamily_curve j)
    (N.isCurveFamily_curve l) (N.transverse i j hij) (N.transverse j l hjl)
    (N.transverse i l hil) (hang i) (hang j) (hang l) hconst hjoined
    (fun _ hP => htame hij hP) (fun _ hP => htame hjl hP)
    (fun _ h₀ _ h₁ => exists_joiningPath_of_isPath (D := N.pair i j hij) h₀ h₁)
    (fun _ h₀ _ h₁ => exists_joiningPath_of_isPath (D := N.pair j l hjl) h₀ h₁)
    (Δ.pairData i j hij).toNearlySymmetricData.isPath_complexStructurePath
    (Δ.pairData j l hjl).toNearlySymmetricData.isPath_complexStructurePath
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) o₀ac
  refine ⟨oac, fun Jab Jbc Jac h₁ h₂ h₃ => ?_⟩
  obtain ⟨𝒦, G, h𝒦, ⟨base⟩⟩ := hO Jab Jbc Jac h₁ h₂ h₃
  exact ⟨𝒦, G, h𝒦, hoac _ _ _ _ _ (restrictTriangle base (fun _ hP => htame hij hP)
    (fun _ hP => htame hjl hP) fun _ hP => htame hil hP)⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) (a b : ℕ)

/-- **The systems of a winding triple.**  Let the surgery's diagram have no periodic domain, as
for a slope other than zero.  Then any systems of its pair and of the winding family and the cores
have one of the knot's pair with which they orient the triangles of all families of the data, for
either basepoint. -/
theorem exists_surgerySystem (htamed : HasTamedTriangleSystems)
    (hper : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.winding a b))
      (range (F.tripleZ a b).w) f → ∀ q ∉ circleSet F.lower ∪ circleSet (F.winding a b), f q = 0)
    (Δ : MultiAnalyticData (F.tripleW a b))
    (oab : CoherentOrientation
      {P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
        (Δ.pairData 0 1 (by decide)).IsPath P}
      (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b)))
    (obc : CoherentOrientation
      {P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
        (Δ.pairData 1 2 (by decide)).IsPath P}
      (torus (range ∘ F.winding a b)) (torus (range ∘ F.core))) :
    ∃ oac : CoherentOrientation
        {P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
          (Δ.pairData 0 2 (by decide)).IsPath P}
        (torus (range ∘ F.lower)) (torus (range ∘ F.core)),
      ∀ (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
        (Δ.pairData 0 1 (by decide)).IsPath Jab → (Δ.pairData 1 2 (by decide)).IsPath Jbc →
        (Δ.pairData 0 2 (by decide)).IsPath Jac →
        ∃ (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
          (G : Set ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.winding a b))),
          (∀ (T : ℝ) (K), IsTriangleFamily (range ∘ (F.tripleW a b).curve 0)
            (range ∘ (F.tripleW a b).curve 1) (range ∘ (F.tripleW a b).curve 2) Δ.marked
            Δ.nearDiagonal Δ.metric Jab Jbc Jac T K → K ∈ 𝒦) ∧
          Nonempty (TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) := by
  refine exists_system_of_rigid htamed Δ (N := F.tripleW a b) (i := 0) (j := 1) (l := 2) _ _ _
    (fun x φ f hf => ?_) (fun y y' => nonempty_whitneyClass_winding_core F a b y y') oab obc
  exact ⟨f F.zPoint, fun p hp => sub_eq_zero.1 (hper _
    (((F.tripleZ a b).pair 0 1 (by decide)).isPeriodicDomain_sub_const hf fun _ => rfl) p hp)⟩

end FurtherProofs.DInvariant.FarFloer.LensSpace

end
