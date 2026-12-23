/-
Lemmas only: paths and a family at which the signed triangles of taking one index out are a chain
map.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateTriples
import Canon.Lemmas.FloerApplications.Signs.CoordinateUnique
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.PairSystems
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedBridge
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.PartClasses
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaPaths
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.CoordinateTheta
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.SignedTriangles
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.Windings

/-!
# Signed triangles of taking one index out

For any data of the first pair there are, as near the complex structure as wanted, a path of these
data with any generic property, a path of the third pair with any property met near the complex
structure, and a family between them whose triangles, with signs and twisted coefficients, are a
chain map between torsion parts: for every system of orientations of the first pair and some
system of the third, which is a coordinate system if the first one is.

## Main results

* `FloerTheory.TwistedInfinity.exists_signedThetaPaths`: the choice.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.Degeneration FloerTheory.TorsionNonvanishing
open FloerTheory.AbsoluteGrading (IsTorsionAt)
open FloerTheory.TorsionNonvanishing.WindFrame
open FloerAnalysis.Surgery (trianglesVanishingAt)
open FarFloer.ContactIndependence (TriangleOrientation)
open FarFloer.Signs (IsCoordinateSystem IsTamedTriangleFamily)
open FloerAnalysis.Orientation (IsTamedPath)

noncomputable section

namespace FloerTheory.TwistedInfinity

section Systems

variable {N : ℕ} (D : MultiDiagram N) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hk : D.k = 1)

/-- The systems of three pairs carry one for triangles at all tamed paths. -/
private def AreTriangleSystems (oab : TamedSystem (D.pair i j hij))
    (obc : TamedSystem (D.pair j l hjl)) (oac : TamedSystem (D.pair i l hil)) : Prop :=
  ∀ Jab Jbc Jac, IsTamedPath (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) Jab →
    IsTamedPath (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) Jbc →
    IsTamedPath (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) Jac →
    ∃ G, Nonempty (TriangleOrientation oab obc oac Jab Jbc Jac
      {K | IsTamedTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) K} G)

variable {D hij hjl hil} {Oab : TamedSystem (D.pair i j hij)} {Obc : TamedSystem (D.pair j l hjl)}
  {Oac : TamedSystem (D.pair i l hil)}

include hk in
/-- **Systems around a pair of corners.**  For any system `os` of the first pair there are systems
of all three that carry one for triangles and have the given signs at discs to the generators joined
to two given ones, up to signs `μ` at the generators.  If `os` is a coordinate system, then so is
the third one. -/
private theorem exists_system_at (hab : IsCoordinateSystem Oab) (hac : IsCoordinateSystem Oac)
    (hO : AreTriangleSystems D hij hjl hil Oab Obc Oac) (os : TamedSystem (D.pair i j hij))
    (x₀ : D.Generator i j) (y₀ : D.Generator j l) :
    ∃ (oab : TamedSystem (D.pair i j hij)) (obc : TamedSystem (D.pair j l hjl))
      (oac : TamedSystem (D.pair i l hil)) (μ : D.Generator i j → ℤˣ),
      (IsCoordinateSystem os → IsCoordinateSystem oac) ∧
      AreTriangleSystems D hij hjl hil oab obc oac ∧
      (∀ (x y : D.Generator i j) (J : D.PathOn) (t : Disc (D.curve i) (D.curve j) J x y),
        Nonempty (Cls (D.curve i) (D.curve j) x₀ y) →
          oab.diskSign (x := x) (y := y) J t.1.1 t.2.1 =
            (μ x * μ y : ℤˣ) * os.diskSign (x := x) (y := y) J t.1.1 t.2.1) ∧
      ∀ (x y : D.Generator j l) (J : D.PathOn) (t : Disc (D.curve j) (D.curve l) J x y),
        Nonempty (Cls (D.curve j) (D.curve l) y₀ y) →
          obc.diskSign (x := x) (y := y) J t.1.1 t.2.1 =
            Obc.diskSign (x := x) (y := y) J t.1.1 t.2.1 := by
  by_cases hos : IsCoordinateSystem os
  · obtain ⟨μ, hμ⟩ := hos.exists_hasSignRatio hab
    exact ⟨Oab, Obc, Oac, μ, fun _ => hac, hO, fun x y J t _ =>
      FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio (hμ x y t.1.1) J t.2.1, fun _ _ _ _ _ => rfl⟩
  have := NeZero.mk D.d_pos.ne'
  have hs : ∀ a k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => D.curve a k (Circle.exp t) :=
    fun a k => (D.curve_isSmoothEmbedding a k).contMDiff.comp contMDiff_circleExp
  have hc := D.isCurveFamily_curve
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hconn : IsPreconnected (⋃ m, range (D.curve j m))ᶜ :=
    isPreconnected_of_forall (D.w ⟨0, by omega⟩) fun p hp => by
      obtain ⟨m, hm, -⟩ := D.component j p hp
      obtain rfl := Subsingleton.elim m ⟨0, by omega⟩
      exact ⟨_, connectedComponentIn_subset _ _, hm, mem_connectedComponentIn hp,
        isPreconnected_connectedComponentIn⟩
  obtain ⟨oab, obc, oac, h₁, h₂, h⟩ := FarFloer.Signs.exists_system_forall_at
    (hc i) (hc j) (hc l) (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil)
    (hs i) (hs j) (hs l) hconn (fun _ h => h)
    (fun _ h₀ _ h₁ => FarFloer.Signs.exists_joiningPath_of_tamed h₀ h₁)
    (isTamedPath_complexPath (D.pair i j hij)) (fun _ _ _ => rfl)
    (fun _ h => h) (fun _ h₀ _ h₁ => FarFloer.Signs.exists_joiningPath_of_tamed h₀ h₁)
    (isTamedPath_complexPath (D.pair j l hjl)) (fun _ _ _ => rfl) (o₀ab := Oab) (o₀bc := Obc) Oac
    os Obc x₀ y₀
  refine ⟨oab, obc, oac, 1, fun h => (hos h).elim, fun Jab Jbc Jac ha hb hc' => ?_,
    fun x y J t hy => ?_, fun x y J t hy => ?_⟩
  · obtain ⟨G, ⟨O⟩⟩ := hO Jab Jbc Jac ha hb hc'
    exact ⟨G, h _ _ _ _ _ O⟩
  · exact FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio (h₁ t.1.1 hy) J t.2.1
  · rw [FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio (h₂ t.1.1 hy) J t.2.1, Units.val_one,
      one_mul]

end Systems

/-- A common sign of the terms of a sum. -/
private theorem finsum_unit_mul {ι R : Type*} [CommRing R] (ε : ℤˣ) (s : ι → ℤ) (w : ι → R) :
    ∑ᶠ t, ((ε * s t : ℤ) : R) * w t = ((ε : ℤ) : R) * ∑ᶠ t, (s t : R) * w t := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [finsum_neg_distrib]

/-- Signs at the generators do not matter for chain maps. -/
private theorem mul_eq_mul_of_signs {G G' R : Type*} {_ : Fintype G} {_ : Fintype G'} [CommRing R]
    {M' : Matrix G' G' R} {T T₀ : Matrix G' G R} {M M₀ : Matrix G G R} {μ : G → ℤˣ}
    (h : M' * T₀ = T₀ * M₀) (hT : ∀ c a, T c a = ((μ a : ℤ) : R) * T₀ c a)
    (hM : ∀ c a, M₀ c a = (((μ a * μ c : ℤˣ) : ℤ) : R) * M c a) : M' * T = T * M := by
  classical
  let S : Matrix G G R := .diagonal fun a => ((μ a : ℤ) : R)
  have hS : S * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg _ (funext fun a => by
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one])
  have h1 : T = T₀ * S := Matrix.ext fun c a => by rw [hT, Matrix.mul_diagonal, mul_comm]
  have h2 : M₀ = S * M * S := Matrix.ext fun c a => by
    rw [hM, Matrix.mul_diagonal, Matrix.diagonal_mul, Units.val_mul, Int.cast_mul, mul_assoc,
      mul_comm]
  rw [h1, ← Matrix.mul_assoc, h, h2]
  simp only [Matrix.mul_assoc, hS, Matrix.mul_one]

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ} {F : WindFrame X d k} {A : Finset (Fin k)} {j : Fin k} {n : ℤ} {h : Fin d → ℝ → ℝ}

/-- **The paths and the family**, at which the signed triangles are a chain map. -/
theorem exists_signedThetaPaths {η ψ : ℝ} (hs : F.IsThetaShift A j n h η ψ) (hd : 0 < d)
    (hb : ∀ q r, |h q r| + 2 * |η| < 1) (hη : 0 < η) (hw : F.IsWinding n h)
    (hw' : F.IsWinding n (F.shiftHeights j h η ψ)) (hn : n ≠ 0)
    (hadm : (hs.triple hd (hw.isPreconnected A) (hw'.isPreconnected _)).IsAdmissible)
    {ι : Type*} [Finite ι]
    (x y v : ι → SymmetricProductSpace
      (hs.triple hd (hw.isPreconnected A) (hw'.isPreconnected _)).Surface
      (hs.triple hd (hw.isPreconnected A) (hw'.isPreconnected _)).d)
    (Ds : ι → Set (hs.triple hd (hw.isPreconnected A) (hw'.isPreconnected _)).Surface)
    (hone : ∀ Δ i, HasOneTriangleAt
      (M := hs.triple hd (hw.isPreconnected A) (hw'.isPreconnected _)) Δ 0 1 2 (x i) (y i) (v i)
        (Ds i))
    {θ : (hs.triple hd (hw.isPreconnected A) (hw'.isPreconnected _)).Generator 1 2}
    (hθ : θ.1 = F.thetaPoint A j n h ψ)
    (Δ₁ : AnalyticData (windDiagram hd A hw))
    {P Q : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace X d) → Prop}
    (hP : ∀ Δ' : AnalyticData (windDiagram hd A hw), Δ'.HoldsForGenericPath P)
    (hQ : ∀ Δ' : AnalyticData (windDiagram hd (A.erase j) hw'), HoldsNearComplexStructure Δ' Q)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace X d))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace X d))) :
    ∃ (J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace X d))
      (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace X d)),
      J ∈ O ∧ Δ₁.IsPath J ∧ P J ∧ Q J' ∧
      (∀ i, (trianglesVanishingAt (hs.triple hd (hw.isPreconnected A) (hw'.isPreconnected _)) 0 1 2
        K (x i) (y i) (v i) (Ds i)).ncard = 1) ∧
      (∀ a b (t : Weighted.Triangle (S := X) F.lower (F.family A n h)
          (F.family (A.erase j) n (F.shiftHeights j h η ψ)) K a θ b) (p : X),
          p ∉ (⋃ l, familySet
            (hs.triple hd (hw.isPreconnected A) (hw'.isPreconnected _)).curve l) →
            ∀ m, IsTriangleMultiplicity p t.1.1 m → 0 ≤ m) ∧
      ∀ (os : TamedSystem (windDiagram hd A hw)) (x₀ : (windDiagram hd A hw).Generator),
        IsTorsionAt _ x₀ →
        ∀ v₀ : (windDiagram hd (A.erase j) hw').Generator, IsTorsionAt _ v₀ →
        ∃ (os' : TamedSystem (windDiagram hd (A.erase j) hw'))
          (σ : ∀ a b, Weighted.Triangle (S := X) F.lower (F.family A n h)
            (F.family (A.erase j) n (F.shiftHeights j h η ψ)) K a θ b → ℤˣ),
          (IsCoordinateSystem os → IsCoordinateSystem os') ∧
          let G : Set (Gen F.lower (F.family A n h)) := part _ x₀
          let G' : Set (Gen F.lower (F.family (A.erase j) n (F.shiftHeights j h η ψ))) := part _ v₀
          ∀ [Fintype G] [Fintype G'] {s : ℕ} (e : Fin s ↪ Fin k), (∀ i, e i ∈ A) →
          ∀ {R : Type} [CommRing R] (u : Fin (s + s) → R),
          let T : Matrix G' G R := signedTriangleMatrix (S := X) F.lower (F.family A n h)
                (F.family (A.erase j) n (F.shiftHeights j h η ψ)) (windPoints F e) K u G θ G' σ
          let M : Matrix G G R := signedTwistedMatrix os J (windPoints F e) u (part _ x₀)
          let M' : Matrix G' G' R := signedTwistedMatrix os' J' (windPoints F e) u (part _ v₀)
          M' * T = T * M := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  let M := hs.triple hd (hw.isPreconnected A) (hw'.isPreconnected (A.erase j))
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  obtain ⟨_, hJ₀⟩ := id Δ.exists_isNearlySymmetric
  -- where every generic set of families has one triangle at each place
  obtain ⟨O', hO', hfamily⟩ := exists_nhds_forall_generic (hJ₀ 0 1).1 (hJ₀ 1 2).1
    (Q := fun K => ∀ i, (trianglesVanishingAt M 0 1 2 K (x i) (y i) (v i) (Ds i)).ncard = 1)
    fun J hJ hlim K hK hKlim => eventually_all.2 fun i => hone Δ i J hJ hlim K hK hKlim
  -- where the distinguished point is a signed cycle
  have hsm : ∀ a k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => M.curve a k (Circle.exp t) :=
    fun a k => (M.curve_isSmoothEmbedding a k).contMDiff.comp contMDiff_circleExp
  obtain ⟨Oab, Obc, Oac, hOab, hObc, hOac, hsys⟩ := FarFloer.Signs.exists_coordinateTriangleSystems
    M.d_pos (M.no_triple_point 0 1 2 h01 h12 h02) (M.isCurveFamily_curve 0)
    (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2) (M.transverse 0 1 h01)
    (M.transverse 1 2 h12) (M.transverse 0 2 h02) (hsm 0) (hsm 1) (hsm 2)
  obtain ⟨V, hV, hcycle⟩ := eventually_finsum_diskSign_eq_zero hs hη hd _ _ Δ θ hObc
  -- the three paths
  obtain ⟨J₁, hJ₁O, hJ₁A, hJ₁, hJ₁P, hJ₁g⟩ := exists_path_of_two_data Δ₁ (Δ.pairData 0 1 h01)
    (fun B => holdsForGenericPath_both (hP B)
      (holdsForGenericPath_isGoodPath_of_data Δ (p := 3) hp hp' h01 (hadm.pair h01) B))
    (inter_mem hO hO')
  obtain ⟨J₃, hJ₃O, hJ₃, hJ₃g, hJ₃Q⟩ := hQ (Δ.pairData 0 2 h02) _
    (fun B => holdsForGenericPath_isGoodPath_of_data Δ (p := 3) hp hp' h02 (hadm.pair h02) B) O' hO'
  obtain ⟨J₂, hJ₂O, hJ₂, hJ₂g, hJ₂θ⟩ := (Δ.pairData 1 2 h12).exists_generic_near_complexStructure
    (holdsForGenericPath_both (Δ.holdsForGenericPath_isGoodPath (p := 3) hp hp' h12 (hadm.pair h12))
      (hs.holdsForGenericPath_thetaCycle.{0} hη hd _ _ (Δ.pairData 1 2 h12))) (inter_mem hO' hV)
  let J : Fin 3 → Fin 3 → M.PathOn := fun a b => if a = 0 then (if b = 1 then J₁ else J₃) else J₂
  have g₁ : Δ.IsGoodPath 3 0 1 h01 (J 0 1) := hJ₁g hJ₁
  have g₂ : Δ.IsGoodPath 3 1 2 h12 (J 1 2) := hJ₂g
  have g₃ : Δ.IsGoodPath 3 0 2 h02 (J 0 2) := hJ₃g hJ₃
  -- the family
  obtain ⟨K, hK, hKone⟩ := hfamily J₁ hJ₁O.2 J₂ hJ₂O.1 J₃ hJ₃O hJ₁ hJ₂ hJ₃
    (Δ.IsRegularFamily 3 J 0 1 2) fun T hT => by
      obtain ⟨hex, G, hG, hGd, hGP⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles h01 h12
        h02 hJ₁ hJ₂ hJ₃ hp hp' (fun T _ => Δ.hasTriangleCoefficients h01 h12 _ _ _ T)
        (fun T _ => Δ.hasTriangleFredholm h01 h12 h02 hJ₁ hJ₂ hJ₃ hp hp' T) T hT
      exact ⟨hex, G, hG, hGd, fun L hL => ⟨hGP L hL, T, hT, L.2⟩⟩
  obtain ⟨-, T, -, hfam⟩ := id hK
  -- the discs from the distinguished point
  obtain ⟨hfin, hdisc⟩ := hJ₂θ θ hθ
  have hobc := hcycle J₂ hJ₂O.2 g₂.toIsRegularPath hfin
    (fun b t => (hdisc 1 (fun _ => F.z) (fun _ => F.z_notMem_family hs.small.abs_lt)
      (fun _ => F.z_notMem_family hs.small_shift.abs_lt)
      fun _ l _ q hq => F.windBand_ne_z A n l hq).1 b t 0) fun b => by
    have := hfin b
    have := Fintype.ofFinite (Disc (M.curve 1) (M.curve 2) J₂ θ b)
    refine Eq.trans ?_ ((hdisc 0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
      fun i => i.elim0).2 (ZMod 2) Fin.elim0 b)
    refine Eq.trans ?_ (finsum_eq_sum_of_fintype _).symm
    simp [Weighted.discWeight, Weighted.weight]
  refine ⟨J₁, J₃, K, hJ₁O.1, hJ₁A, hJ₁P, hJ₃Q, hKone,
    fun a b t p hp m hm => (Δ.multiplicity_nonneg_of_triangle hfam t.2.2 hp hm).1,
    fun os x₀ hx₀ v₀ hv₀ => ?_⟩
  obtain ⟨oab', obc', oac, μ, hcoord, htri, hab, hbc⟩ := exists_system_at (D := M) rfl hOab hOac
    hsys os x₀ θ
  have htame : ∀ {a b : Fin 3} (hab : a ≠ b) {L : M.PathOn}, (Δ.pairData a b hab).IsPath L →
      IsTamedPath (torus (range ∘ M.curve a)) (torus (range ∘ M.curve b)) L := fun _ _ hL =>
    FarFloer.Signs.isTamedPath_of_isPath hL
  obtain ⟨G₀, ⟨o⟩⟩ := htri (J 0 1) (J 1 2) (J 0 2) (htame h01 g₁.path) (htame h12 g₂.path)
    (htame h02 g₃.path)
  obtain ⟨σ, κ, hsum⟩ := exists_triangleSigns Δ h01 h12 h02 hp hp' g₁.toIsRegularPath
    g₂.toIsRegularPath g₃.toIsRegularPath hK rfl o
  refine ⟨oac, fun a b t => μ a * σ a θ b t, hcoord, ?_⟩
  intro G G' i₁ i₂ s e he R _ u
  have hq := windPoints_notMem hw hn A e
  have hq' := windPoints_notMem hw' hn (A.erase j) e
  have hmid : ∀ b, ∑ᶠ t : Disc (M.curve 1) (M.curve 2) (J 1 2) θ b,
      ((obc'.diskSign (x := θ) (y := b) (J 1 2) t.1.1 t.2.1 : ℤ) : R) *
        Weighted.discWeight u (M.curve 1) (M.curve 2) (windPoints F e) (J 1 2) t = 0 := fun b => by
    have : Finite (Disc (M.curve 1) (M.curve 2) (J 1 2) θ b) := hfin b
    refine finsum_sign_mul_discWeight_eq_zero (S := M.Surface) (α := M.curve 1) (β := M.curve 2)
      (fun i hm => hm.elim (fun h => hq i (Or.inr h)) fun h => hq' i (Or.inr h))
      ((hdisc (s + s) (windPoints F e) (fun i hm => hq i (Or.inr hm))
      (fun i hm => hq' i (Or.inr hm)) fun i l _ q hlq => ?_).1 b)
      ((finsum_congr fun t => hbc θ b _ t ⟨t.1.1⟩).trans (hobc b)) u
    refine Fin.addCases (fun i hi => ?_) (fun i hi => ?_) i
    · rw [windPoints, Fin.append_left] at hi
      exact F.windBand_ne_turn n (he i) (abs_of_pos F.gap_pos) l hlq hi
    · rw [windPoints, Fin.append_right] at hi
      exact F.windBand_ne_turn n (he i) (by rw [abs_neg, abs_of_pos F.gap_pos]) l hlq hi
  have : Finite (Gen (M.curve 1) (M.curve 2)) := (M.pair 1 2 h12).finite_generator
  let : Fintype (part (M.pair 0 1 h01) x₀) := i₁
  let : Fintype (part (M.pair 0 2 h02) v₀) := i₂
  have hmul := signedTwistedMatrix_mul_signedTriangleMatrix (hs.triangleInputs_parts hd _ _ hb Δ
    hadm (J := J) (K := K) g₁ g₂ g₃ hK hθ hfin hx₀ hv₀ hq hq') (M.isCurveFamily_curve 0)
    (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2) (M.transverse 0 1 h01)
    (M.transverse 1 2 h12) (M.transverse 0 2 h02) σ κ (fun a _ c _ ψ => hsum a θ c ψ) u hmid
  exact mul_eq_mul_of_signs (μ := fun a => μ a.1) hmul (fun c a => finsum_unit_mul _ _ _) fun c a =>
    (finsum_congr fun t => congrArg (fun z : ℤ => (z : R) * _)
      (hab a.1 c.1 _ t ((mem_part_iff rfl).1 c.2))).trans (finsum_unit_mul _ _ _)

end FloerTheory.TwistedInfinity

end
