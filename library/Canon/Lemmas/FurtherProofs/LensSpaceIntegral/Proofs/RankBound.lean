/-
Lemmas only: the signed hat groups of the surgeries above a lens space surgery.
-/
import Canon.Lemmas.FloerAnalysis.SURG.FramingShift
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.HatGroups
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.HatTriangle
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.LensGroups
import Canon.Lemmas.FurtherProofs.SignedTriangle.Proofs.Frame

/-!
# The dimension of the signed hat groups above a lens space surgery

The inequality of the surgery triangle bounds the signed hat groups of a surgery modulo a prime by
those of the surgery with slope one less and of the manifold itself.  So if the surgery of slope
`p ≥ 1` on a knot of the three-sphere is a lens space, the groups of the surgery of slope `n ≥ p`
have at most `n` dimensions (Ozsváth and Szabó, *On knot Floer homology and lens space surgeries*,
with signs).

## Main definitions

* `FurtherProofs.LensSpaceIntegral.HasRankBound`: the bound for all diagrams of a manifold.

## Main results

* `FurtherProofs.LensSpaceIntegral.HasRankBound.triangle`: the bound in a surgery triangle.
* `FurtherProofs.LensSpaceIntegral.holdsForGenericPath_natCard_le_surgery`: above a lens space.
-/

open Set Module HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.BP
  FarFloer.LensSpace
open FarFloer.Signs (HasSignedEnds blockedDifferential)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.LensSpaceIntegral

/-- The signed hat groups of all diagrams with one basepoint have at most `n` dimensions modulo
`l`. -/
def HasRankBound (l : ℕ) {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (n : ℕ) : Prop :=
  ∀ D : PointedDiagram, D.k = 1 → D.IsDiagramOf o → HasHatBound l ⟨D, ∅⟩ n

variable {l : ℕ} [Fact l.Prime]

/-- A lens space has the order of its first homology. -/
theorem hasRankBound_lensSpace (hends : HasSignedEnds) (hhat : FarFloer.Based.HasHatSignedEnds)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {p : ℕ} [NeZero p] {q : ℤ}
    (hq : IsCoprime (p : ℤ) q) (e : LensSpace p q ≃ₜ M) (hM : IsRationalHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) : HasRankBound l o p := fun D hk hD => by
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  refine hasHatBound_of_rank hk (isRigid_empty_of_isRationalHomologySphere hM hD hk) A
    fun R hR => ?_
  obtain ⟨J, hJ, h⟩ := Grid.exists_and_of_holdsForGenericPath A.toNearlySymmetricData hR
    (holdsForGenericPath_natCard_lensSpace hends hhat hq e hM hk hD A l)
  obtain ⟨or⟩ := FarFloer.Signs.nonempty_pointedOrientation A
  exact ⟨J, hJ, or, (h or).2.le⟩

/-- **The bound in a surgery triangle.** -/
theorem HasRankBound.triangle (hends : HasSignedEnds) (hhat : FarFloer.Based.HasHatSignedEnds)
    {Y N N' : BordismB.ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) Y.carrier 1}
    {T : Knot.Tube K} {a : ℤ} (hY : IsRationalHomologySphere (𝓡 3) Y.carrier)
    (hN : IsRationalHomologySphere (𝓡 3) N.carrier)
    (hN' : IsRationalHomologySphere (𝓡 3) N'.carrier)
    (hs : IsOrientedDehnSurgery Y.orientation T (fun _ => a) (fun _ => 1) N.orientation)
    (hs' : IsOrientedDehnSurgery Y.orientation T (fun _ => a + 1) (fun _ => 1) N'.orientation)
    {m n : ℕ} (h₃ : HasRankBound l Y.orientation m) (h₁ : HasRankBound l N.orientation n) :
    HasRankBound l N'.orientation (n + m) := fun D hk hD => by
  have : ConnectedSpace Y.carrier := hY.2.2.2.2.1
  have : ConnectedSpace N'.carrier := hN'.2.2.2.2.1
  have e₀ := (isOrientedDehnSurgery_twist_iff (T := T) 0 a).2
    (by rwa [zero_add] : IsOrientedDehnSurgery Y.orientation T (fun _ => 0 + a) (fun _ => 1)
      N.orientation)
  have e₁ := (isOrientedDehnSurgery_twist_iff (T := T) 1 a).2
    (by rwa [add_comm] : IsOrientedDehnSurgery Y.orientation T (fun _ => 1 + a) (fun _ => 1)
      N'.orientation)
  obtain ⟨S, _, _, _, _, _, t, F, hS, haux, hcoarse, ε₀, hε₀, hF⟩ :=
    SignedTriangle.exists_sphereFreeFrame e₀.2.1 e₀ e₁
  obtain ⟨Q, R, circ, lo, hi, ch, q', ε₁, hε₁, hsig⟩ :=
    exists_hatTriangles F haux hS hcoarse (Fact.out : l.Prime)
  set ε := min (min ε₀ ε₁) 1 / 2
  have hm : 0 < min (min ε₀ ε₁) 1 := lt_min (lt_min hε₀ hε₁) one_pos
  have hε : 0 < ε := half_pos hm
  obtain ⟨hlt, hε'⟩ := lt_min_iff.1 (half_lt_self hm : ε < _)
  obtain ⟨hsm, hΔ⟩ := hsig ε hε hε'.le (hlt.trans_le (min_le_right _ _))
  obtain ⟨hc, -, d₀, d₁, d₃⟩ :=
    hF Q R circ lo hi ch q' ε hε hε'.le hsm (hlt.trans_le (min_le_left _ _))
  have g₁ : ((F.quadruple hsm hS hc).pair 0 1 (by decide)).IsDiagramOf N.orientation := d₀
  have g₂ : ((F.quadruple hsm hS hc).pair 0 2 (by decide)).IsDiagramOf N'.orientation := d₁
  have g₃ : ((F.quadruple hsm hS hc).pair 0 3 (by decide)).IsDiagramOf Y.orientation := d₃
  obtain ⟨Δ, htri⟩ := hΔ hc fun j hj => by
    fin_cases j
    exacts [(hj rfl).elim, ⟨N, hN, g₁⟩, ⟨N', hN', g₂⟩, ⟨Y, hY, g₃⟩]
  refine HasHatBound.of_isDiagramOf hends hhat hN' (hasHatBound_of_rank rfl
    (isRigid_empty_of_isRationalHomologySphere hN' g₂ rfl) (Δ.pairData 0 2 (by decide))
    fun R₂ hR₂ => ?_) rfl g₂ hk hD
  obtain ⟨J₁, J₂, J₃, hJ₁, hJ₂, hJ₃, o₁, o₂, o₃, hle⟩ := htri _ R₂ _
    ((h₁ _ rfl g₁).natCard_le (isRigid_empty_of_isRationalHomologySphere hN g₁ rfl) _) hR₂
    ((h₃ _ rfl g₃).natCard_le (isRigid_empty_of_isRationalHomologySphere hY g₃ rfl) _)
  refine ⟨J₂, hJ₂, o₂, ?_⟩
  have k₁ := (hJ₁ o₁).2
  have k₃ := (hJ₃ o₃).2
  have key : ∀ {c₁ c₂ c₃ r₁ r₂ r₃ : ℕ}, c₂ + 2 * (r₁ + r₃) ≤ c₁ + c₃ + 2 * r₂ →
      c₁ ≤ n + 2 * r₁ → c₃ ≤ m + 2 * r₃ → c₂ ≤ n + m + 2 * r₂ := by
    intros
    omega
  exact key hle k₁ k₃

open Metric (sphere)

/-- The three-sphere has one dimension. -/
theorem hasRankBound_sphere (hends : HasSignedEnds) (hhat : FarFloer.Based.HasHatSignedEnds) :
    HasRankBound l (Manifold.sphereOrientation 3) 1 := fun D hk hD => by
  have : Finite D.Generator := D.finite_generator
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  refine hasHatBound_of_rank hk (isRigid_empty_of_isRationalHomologySphere
    (isRationalHomologySphere_of_homeomorph_sphere
      (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) hD hk) A fun R hR => ?_
  obtain ⟨J, hJ, h⟩ := Grid.exists_and_of_holdsForGenericPath A.toNearlySymmetricData hR
    (holdsForGenericPath_hatGroup_sphere hends hhat hk hD A)
  obtain ⟨or⟩ := FarFloer.Signs.nonempty_pointedOrientation A
  exact ⟨J, hJ, or, (natCard_eq_add_two_mul_finrank_of_addEquiv l (h or).1 (h or).2.some).le⟩

/-- **The bound above a lens space surgery.**  If the surgery of slope `p ≥ 1` on a knot of the
three-sphere is a lens space, the signed hat groups of the surgery of slope `n ≥ p` have at most
`n` dimensions modulo every prime. -/
theorem hasRankBound_surgery (hends : HasSignedEnds) (hhat : FarFloer.Based.HasHatSignedEnds)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    (hT : T.IsZeroFramed) {p : ℕ} {q : ℤ} (hp : 1 ≤ p) (hq : IsCoprime (p : ℤ) q)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ)) (fun _ => 1)
      oM)
    (e : LensSpace p q ≃ₜ M) {n : ℕ} (hn : p ≤ n) (N : BordismB.ClosedOrientedManifold 3)
    (hN : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (n : ℤ)) (fun _ => 1)
      N.orientation) : HasRankBound l N.orientation n := by
  induction n, hn using Nat.le_induction generalizing N with
  | base =>
    have : NeZero p := ⟨by omega⟩
    obtain ⟨f, -⟩ := hM.exists_diffeomorph hN
    have hrat := (isRationalHomologySphere_and_firstHomologyOrder hT (by omega) hN).1
    have : ConnectedSpace N.carrier := hrat.2.2.2.2.1
    exact hasRankBound_lensSpace hends hhat hq (e.trans f.toHomeomorph) hrat _
  | succ n hn ih =>
    obtain ⟨N', hN'⟩ := exists_closed_isOrientedDehnSurgery
      ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩ T hM.2.1
      (p := fun _ => (n : ℤ)) (q := fun _ => 1) fun _ => isCoprime_one_right
    exact HasRankBound.triangle hends hhat
      (Y := ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩)
      (isRationalHomologySphere_of_homeomorph_sphere (Homeomorph.refl _))
      (isRationalHomologySphere_and_firstHomologyOrder hT (by omega) hN').1
      (isRationalHomologySphere_and_firstHomologyOrder hT (by omega) hN).1 hN'
      (by exact_mod_cast hN) (hasRankBound_sphere hends hhat) (ih N' hN')

/-- **The signed complexes above a lens space surgery**: at generic paths they have square zero
and, modulo every prime, homology of dimension at most the slope. -/
theorem holdsForGenericPath_natCard_le_surgery (hends : HasSignedEnds)
    (hhat : FarFloer.Based.HasHatSignedEnds)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    (hT : T.IsZeroFramed) {p : ℕ} {q : ℤ} (hp : 1 ≤ p) (hq : IsCoprime (p : ℤ) q)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ)) (fun _ => 1)
      oM)
    (e : LensSpace p q ≃ₜ M) {n : ℕ} (hn : p ≤ n) {N : BordismB.ClosedOrientedManifold 3}
    (hN : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (n : ℤ)) (fun _ => 1)
      N.orientation)
    {D : PointedDiagram} (hk : D.k = 1) (hD : D.IsDiagramOf N.orientation) (A : AnalyticData D)
    (l : ℕ) [Fact l.Prime] :
    A.HoldsForGenericPath fun J =>
      ∀ or : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)),
        reduceMod (blockedDifferential ∅ or J) l ∘ₗ reduceMod (blockedDifferential ∅ or J) l = 0 ∧
          Nat.card D.Generator ≤ n + 2 * finrank (ZMod l)
            (LinearMap.range (reduceMod (blockedDifferential ∅ or J) l)) :=
  (hasRankBound_surgery hends hhat hT hp hq hM e hn N hN D hk hD).natCard_le
    (isRigid_empty_of_isRationalHomologySphere
      (isRationalHomologySphere_and_firstHomologyOrder hT (by omega) hN).1 hD hk) A

end FurtherProofs.LensSpaceIntegral
