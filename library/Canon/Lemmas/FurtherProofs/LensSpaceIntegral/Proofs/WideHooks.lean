/-
Lemmas only: the hooks of a knot with a lens space surgery are one-dimensional modulo each prime.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.ClassHook
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.SurgerySystems
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.SurgeryAdmissible
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingBreakings
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingFrameExists
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.HookChoice
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.HookTorsion
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.RankBound
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.WideClasses

/-!
# The hooks of a knot with a lens space surgery

Let a surgery of slope `p ≥ 1` on a knot be a lens space.  The surgeries of all slopes above `p`
have signed hat groups of dimension at most the slope, so every class of a wide winding diagram has
one dimension of homology modulo every prime.  Near the complex structure these classes are the
hooks of the signed full complex of the knot (Ozsváth and Szabó, Theorem 4.4, with signs).

## Main results

* `FurtherProofs.LensSpaceIntegral.exists_hooks_eq_one_of_classes`: from the classes to the hooks.
* `FurtherProofs.LensSpaceIntegral.exists_wide_path`: one path for all hooks.
-/

noncomputable section

open Set Function Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FarFloer.Signs FarFloer.ContactIndependence FarFloer.LensSpace KnotFloer FloerAnalysis.BP
open Metric (sphere)
open scoped Manifold ContDiff Topology Real ENNReal

namespace FurtherProofs.LensSpaceIntegral

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {a b : ℕ} {Hb H : Fin d → ℝ → ℝ}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

/-- **From the classes to the hooks.**  If every class of a winding diagram has one dimension of
homology modulo every prime at generic paths, then at generic paths of the knot's diagram near the
complex structure so have, for every system of orientations, the hooks of all classes that lie
over the generators of the knot's diagram. -/
theorem exists_hooks_eq_one_of_classes (hends : HasSignedEnds)
    {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N}
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    (hK : ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf
      (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K)
    (hfd : ∃ (Q K' : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
      HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
      F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
      ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K')
    (hT : T.IsZeroFramed)
    (hN : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
      (fun _ => ((a + b + 1 : ℕ) : ℤ)) (fun _ => 1) oN)
    (hDZ : ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf oN)
    (Δ : MultiAnalyticData (F.tripleW a b)) (hz : F.zPoint ∈ Δ.marked)
    {lab : (F.tripleW a b).Generator 0 1 → ZMod (a + b + 1)}
    (hlab : ∀ x y, Nonempty (WhitneyClass (torus (range ∘ F.lower))
      (torus (range ∘ F.winding a b)) x.1 y.1) → lab y = lab x)
    (hclass : ∀ (l : ℕ) [Fact l.Prime], (Δ.pairData 0 1 (by decide)).HoldsForGenericPath fun J =>
        ∀ (or : CoherentOrientation {P : (F.tripleW a b).PathOn |
          (Δ.pairData 0 1 (show (0 : Fin 3) ≠ 1 by decide)).IsPath P}
          (torus (range ∘ (F.tripleW a b).curve 0)) (torus (range ∘ (F.tripleW a b).curve 1)))
          (r : ZMod (a + b + 1)),
        Nat.card (lab ⁻¹' {r} : Set ((F.tripleW a b).Generator 0 1)) =
          2 * blockRank (reduceMod
            (blockedDifferential (D := (F.tripleW a b).pair 0 1 (by decide)) ∅ or J) l)
            (lab ⁻¹' {r}) + 1) :
    ∃ O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
      O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)) ∧
      ∃ P : (F.tripleW a b).PathOn → Prop,
        (Δ.pairData 0 2 (by decide)).HoldsForGenericPath P ∧
        ∀ J₂ ∈ O, (Δ.pairData 0 2 (by decide)).IsPath J₂ → P J₂ →
          ∀ (o₂ : CoherentOrientation {P : (F.tripleW a b).PathOn |
              (Δ.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).IsPath P}
              (torus (range ∘ (F.tripleW a b).curve 0)) (torus (range ∘ (F.tripleW a b).curve 2)))
            (l : ℕ) [Fact l.Prime] (t : ℤ),
            (∃ (r : ZMod (a + b + 1)) (E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃
                {x // lab x ∈ ({r} : Set (ZMod (a + b + 1)))}),
              ∀ v, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ ∧
                v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∧ k ≤ a + b ∧
                t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ ∧
                (E v).1.1 = SymmetricProductSpace.mk fun j => F.winding a b j
                  (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) →
            regionDim (signedKnotDifferential (D := (F.tripleW a b).pair 0 2 (by decide)) o₂ J₂
                (ZMod l)) (fun v => F.coreGrading Hb v.1)
              {p : ℤ × ℤ | max p.1 (p.2 - t) = 0} = 1 := by
  classical
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  -- the diagrams and their periodic domains
  obtain ⟨Q, K', circ, lo, hi, ch, sq, hfar, hwQ, hzQ, hband⟩ := hfd
  have hHK : Disjoint F.halfBands K' := disjoint_left.2 fun x hx hxK => by
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact hband j p (abs_le.2 hp.2) hxK
  have hn : ((a + b + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  have hDW := F.isDiagramOf_tripleW a b hDZ
  have hadmW := isAdmissible_of_isOrientedDehnSurgery hT hn hN hDW rfl
  have hadmZ := isAdmissible_of_isOrientedDehnSurgery hT hn hN hDZ rfl
  have hnull := fun f hf => F.eq_zero_of_isPeriodicDomain (a := a) (b := b) (f := f) hT hn hN hDZ hf
  set D₂ := (F.tripleW a b).pair 0 2 (show (0 : Fin 3) ≠ 2 by decide)
  have : Subsingleton (Fin D₂.k) := inferInstanceAs (Subsingleton (Fin 1))
  have hD₂ : D₂.IsDiagramOf (Manifold.sphereOrientation 3) := by
    obtain ⟨H₁, H₂, ι, hc, -⟩ := hK
    exact ⟨H₁, H₂, ι, hc⟩
  have hR : IsRigid D₂ (∅ : Finset D₂.Surface) :=
    ⟨fun _ _ => Finset.sum_empty, fun _ hf _ =>
      hD₂.eq_zero_of_forall_isNull rfl Diag.isNull_sphere_three hf⟩
  obtain ⟨M, hM⟩ := D₂.exists_grading_of_periodic_null ⟨0, one_pos⟩
    fun f hf p hp => hR.eq_zero f hf (fun x hx => absurd hx (Finset.notMem_empty x)) p
      (fun h => hp h)
  obtain ⟨O₁₂, hO₁₂, P₁₂, hP₁₂, hθ⟩ := exists_thetaSystems F a b Δ
  obtain ⟨O, hO, hchoice⟩ := exists_hook_choice hW hadmW hadmZ Δ hz
    ((Δ.pairData 0 1 (by decide)).holdsForGenericPath_forall fun l : Nat.Primes =>
      @hclass l ⟨l.2⟩) hP₁₂ hO₁₂
  refine ⟨O, hO, _, holdsForGenericPath_and _
    (Δ.holdsForGenericPath_isGoodPath (p := 4) (by norm_num) (by norm_num) _
      (F.isAdmissible_knotPair_w hK))
    ((F.zData Δ hz).holdsForGenericPath_isGoodPath (p := 4) (by norm_num) (by norm_num) _
      (F.isAdmissible_knotPair_z hK)), fun J₂ hJ₂ _ hg o₂ l hl t hrE => ?_⟩
  obtain ⟨r, E, hE⟩ := hrE
  obtain ⟨J, rfl, hJ₁P, hJ₁₂P, hJ₁₂O, hgood, L, hregW, hregZ, hone⟩ :=
    hchoice J₂ hJ₂ hg.1 hg.2
  have hpath : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j) :=
    fun i j h => (hgood i j h).1.path
  -- the systems
  obtain ⟨obc, hcW, hcZ⟩ := hθ _ hJ₁₂O (hpath 1 2 (by decide)) hJ₁₂P
  obtain ⟨oab⟩ := nonempty_pointedOrientation (Δ.pairData 0 1 (show (0 : Fin 3) ≠ 1 by decide))
  obtain ⟨oac, hsys⟩ := exists_surgerySystem F a b hasTamedTriangleSystems hnull Δ oab obc
  obtain ⟨𝒦, G, h𝒦, ⟨o⟩⟩ := hsys _ _ _ (hpath 0 1 (by decide)) (hpath 1 2 (by decide))
    (hpath 0 2 (by decide))
  obtain ⟨-, T', -, hfam⟩ := id hregW
  -- the class and the hook over the integers
  have : Finite D₂.Generator := D₂.finite_generator
  have : Finite {x // lab x ∈ ({r} : Set (ZMod (a + b + 1)))} :=
    @Finite.of_equiv _ _ D₂.finite_generator E
  have : Finite ((F.tripleW a b).pair 0 1 (show (0 : Fin 3) ≠ 1 by decide)).Generator :=
    PointedDiagram.finite_generator _
  let dW := blockedDifferential (D := (F.tripleW a b).pair 0 1 (by decide)) ∅ oab (J 0 1)
  let pos : D₂.Generator → D₂.Generator × ℤ := fun v => (v, min 0 (t - F.coreGrading Hb v.1))
  let δ : ({x // lab x ∈ ({r} : Set (ZMod (a + b + 1)))} →₀ ℤ) →ₗ[ℤ]
      ({x // lab x ∈ ({r} : Set (ZMod (a + b + 1)))} →₀ ℤ) :=
    linearCombination ℤ fun x => equivFunOnFinite.symm fun y => dW (single x.1 1) y.1
  let Hint : CoherentOrientation {P : (F.tripleW a b).PathOn |
      (Δ.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).IsPath P}
      (torus (range ∘ (F.tripleW a b).curve 0)) (torus (range ∘ (F.tripleW a b).curve 2)) →
      (D₂.Generator →₀ ℤ) →ₗ[ℤ] (D₂.Generator →₀ ℤ) := fun oo =>
    linearCombination ℤ fun v => equivFunOnFinite.symm fun w =>
      signedKnotEntry (D := D₂) oo (J 0 2) (pos v) (pos w)
  have hδ : ∀ x y, δ (single x 1) y = dW (single x.1 1) y.1 := fun x y => by simp [δ]
  have hH : ∀ oo v w, Hint oo (single v 1) w =
      signedKnotEntry (D := D₂) oo (J 0 2) (pos v) (pos w) := fun oo v w => by simp [Hint]
  obtain ⟨E₀, hE₀⟩ := exists_class_equiv_hook F hW Δ hz hadmZ (fun i j h => (hgood i j h).1)
    (fun i j h => (hgood i j h).2) hregW o (h𝒦 T' L hfam) hends hcW hcZ hM hnull hone hfar hHK
    hwQ hzQ (F.isAdmissibleDiagram_far hK) hlab E hE δ hδ (Hint oac) (hH oac)
  -- the given system differs by signs of the generators
  obtain ⟨s, hs⟩ := exists_signs_signedCount_eq_of_one
    (A := Δ.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)) rfl hR oac o₂
  obtain ⟨E₂, hE₂⟩ := exists_equiv_of_signs (H' := Hint o₂) s
    (fun v w => (hH o₂ v w).trans ((hs _ _ _ _).trans
      (congrArg₂ (· * ·) Int.cast_id.symm (hH oac v w).symm))) E₀ hE₀
  -- read modulo the prime
  refine regionDim_hook_eq_one_of_equiv (d := dW) (P := lab ⁻¹' {r}) δ hδ (Hint o₂)
    (fun v w => ?_) E₂ hE₂ (hJ₁P ⟨l, hl.out⟩ oab r)
  rw [hH]
  exact signedKnotDifferential_single_apply (D := D₂) o₂ (J 0 2) ⟨0, one_pos⟩ hM _ _ _

/-- **Each class of odd size has one dimension** in a diagram of the surgery of a slope above a lens
space surgery, if the label of the classes has as many values as the slope. -/
theorem holdsForGenericPath_class_surgery (hends : HasSignedEnds)
    (hhat : FarFloer.Based.HasHatSignedEnds) (hT : T.IsZeroFramed) {p : ℕ} {q : ℤ} (hp : 1 ≤ p)
    (hq : IsCoprime (p : ℤ) q)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ)) (fun _ => 1)
      oM)
    (e : Manifold3.LensSpace p q ≃ₜ M) {n : ℕ} (hn : p ≤ n) {N : BordismB.ClosedOrientedManifold 3}
    (hN : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (n : ℤ)) (fun _ => 1)
      N.orientation)
    {D : PointedDiagram} (hk : D.k = 1) (hD : D.IsDiagramOf N.orientation) (A : AnalyticData D)
    (l : ℕ) [Fact l.Prime] {L : Type} [Fintype L] (hL : Fintype.card L = n) (lab : D.Generator → L)
    (hlab : ∀ x y : D.Generator, Nonempty (WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y) → lab y = lab x)
    (hodd : ∀ i, Odd (Nat.card (lab ⁻¹' {i} : Set D.Generator))) :
    A.HoldsForGenericPath fun J =>
      ∀ (or : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
          (torus (range ∘ D.upper))) (i : L),
        Nat.card (lab ⁻¹' {i} : Set D.Generator) =
          2 * blockRank (reduceMod (blockedDifferential ∅ or J) l) (lab ⁻¹' {i}) + 1 := by
  have : Finite D.Generator := D.finite_generator
  obtain ⟨t, ht, hd, h⟩ :=
    holdsForGenericPath_natCard_le_surgery hends hhat hT hp hq hM e hn hN hk hD A l
  refine ⟨t, ht, hd, fun J hJ or => ?_⟩
  obtain ⟨hsq, hcard⟩ := h J hJ or
  refine natCard_class_eq_two_mul_blockRank_add_one hsq (fun x y hxy => ?_) hodd (by omega)
  rw [reduceMod_single_apply] at hxy
  exact eq_of_blockedDifferential_ne_zero or lab hlab fun h0 =>
    hxy ((congrArg Int.cast h0).trans Int.cast_zero)

/-- **One path for all hooks.**  If the surgery of slope `p ≥ 1` along the tube of a frame is a lens
space, some triple of the frame has data such that, with any generic property, some path of the
knot's diagram has it and all hooks within the bound of the levels are one-dimensional modulo every
prime. -/
theorem exists_wide_path (hends : HasSignedEnds) (hhat : FarFloer.Based.HasHatSignedEnds)
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    (hK : ∀ a b, ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf
      (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K)
    (hsurg : ∀ (a b : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      (o : Manifold.Orientation (𝓡 3) Y),
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => ((a + b + 1 : ℕ) : ℤ))
        (fun _ => 1) o →
      ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf o)
    (hfd : ∃ (Q K' : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
      HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
      F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
      ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K')
    (hodd : Odd (Nat.card ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))))
    (hT : T.IsZeroFramed) {p : ℕ} {q : ℤ} (hp : 1 ≤ p) (hq : IsCoprime (p : ℤ) q)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ)) (fun _ => 1)
      oM)
    (e : Manifold3.LensSpace p q ≃ₜ M) :
    ∃ (B a b : ℕ) (Δ : MultiAnalyticData (F.tripleW a b)), F.zPoint ∈ Δ.marked ∧
      (∀ v : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)), |F.coreGrading Hb v.1| ≤ B) ∧
      ∀ P : (F.tripleW a b).PathOn → Prop, (Δ.pairData 0 2 (by decide)).HoldsForGenericPath P →
        ∃ J, (Δ.pairData 0 2 (by decide)).IsPath J ∧ P J ∧ ∀ t : ℤ, |t| ≤ B →
          ∀ (o : CoherentOrientation {Q : (F.tripleW a b).PathOn |
              (Δ.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).IsPath Q}
              (torus (range ∘ (F.tripleW a b).curve 0)) (torus (range ∘ (F.tripleW a b).curve 2)))
            (l : ℕ) [Fact l.Prime],
            regionDim (signedKnotDifferential (D := (F.tripleW a b).pair 0 2 (by decide)) o J
                (ZMod l)) (fun v => F.coreGrading Hb v.1)
              {p : ℤ × ℤ | max p.1 (p.2 - t) = 0} = 1 := by
  obtain ⟨B, a, b, hab, hB, lab, hlab, hoddl, hcl⟩ := exists_wide_classes F hW hodd p
  obtain ⟨N, hN⟩ := exists_closed_isOrientedDehnSurgery
    ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩ T hM.2.1
    (p := fun _ => ((a + b + 1 : ℕ) : ℤ)) (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨Δ, hz⟩ := F.exists_data_mem_marked (a := a) (b := b)
  have hDZ := hsurg a b N.carrier N.orientation hN
  obtain ⟨O, hO, P₀, hP₀, hhook⟩ := exists_hooks_eq_one_of_classes hends hW (hK a b) hfd hT hN hDZ
    Δ hz hlab fun l _ => holdsForGenericPath_class_surgery hends hhat hT hp hq hM e hab hN rfl
      (F.isDiagramOf_tripleW a b hDZ) (Δ.pairData 0 1 (by decide)) l (ZMod.card _) lab hlab hoddl
  refine ⟨B, a, b, Δ, hz, hB, fun P hP => ?_⟩
  obtain ⟨J, hJO, hJ, hJP, hJP₀⟩ :=
    (Δ.pairData 0 2 (by decide)).exists_generic_near_complexStructure
      (holdsForGenericPath_and _ hP hP₀) hO
  exact ⟨J, hJ, hJP, fun t ht o l _ => hhook J hJO hJ hJP₀ o l t (hcl t ht)⟩

end FurtherProofs.LensSpaceIntegral

end
