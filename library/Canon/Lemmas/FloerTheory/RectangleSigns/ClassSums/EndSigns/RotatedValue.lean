/-
The sign of the upper triangle at the turned lower neck.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.EndSigns.LowerUnit
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedTriangle
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedFrame
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAssociativity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationFamily

/-!
# The upper triangle at the turned neck

The lower neck of a rectangle is an upper neck of the turned rectangle, where the triangle of the
first, second and fourth subsets is read rotated twice.  The sign of the triangle system in the
turned frames at this reading is that of the triangle, times the sign of two rotations at its
ends (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
§8.4.3, with signs).

## Main results

* `FloerTheory.RectangleSigns.turnedUpper_mem_triangleModuli`: the triangle read rotated twice.
* `FloerTheory.RectangleSigns.turnedUpper_sign_eq`: its sign in the turned frames.
* `FloerTheory.RectangleSigns.exists_lowerNeckValue`: **the value at the lower neck**, minus the
  sign of the turn times a unit of the first corner times the two triangles.
-/

open Set Metric HeegaardFloer FloerAnalysis.Orientation
open FloerAnalysis (EndomorphismFamily TriangleClass puncturedTriangle triangleModuli rotateClass
  rotateFamily rotateTriangle turnedUpperTriangle)
open FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip IsOverTriangle triangleOperator frameStructure
  triangleSections triangleTargets triangleForms TriangleOrientation IsTriangleLinearization)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Ta Tb Td : Set X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {U : C(closedBall (0 : ℂ) 1, X)}

/-- Squares at the points of the triangle without vertices. -/
theorem rotateFamily_rotateFamily_sq (hsq : ∀ z ∈ puncturedTriangle, ∀ q w, K z q (K z q w) = -w) :
    ∀ z ∈ puncturedTriangle, ∀ q w,
      rotateFamily (rotateFamily K) z q (rotateFamily (rotateFamily K) z q w) = -w :=
  fun _ hz => hsq _ (FloerAnalysis.vertexShiftFun_mem_puncturedTriangle
    (FloerAnalysis.vertexShiftFun_mem_puncturedTriangle hz))

/-- The open disc contains no vertex. -/
theorem ball_subset_puncturedTriangle : ball (0 : ℂ) 1 ⊆ puncturedTriangle := fun z hz =>
  ⟨ball_subset_closedBall hz, fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩

/-- **The triangle read rotated twice** is one of the family rotated twice. -/
theorem turnedUpper_mem_triangleModuli {x w v : X} {ψ : TriangleClass Ta Tb Td x w v}
    (hsq : ∀ z ∈ puncturedTriangle, ∀ q w, K z q (K z q w) = -w)
    (hU : U ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ) :
    turnedUpperTriangle U ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (rotateFamily (rotateFamily K))
      (rotateClass (rotateClass ψ)) :=
  FloerAnalysis.rotateTriangle_mem_triangleModuli
    (fun _ hz => hsq _ (FloerAnalysis.vertexShiftFun_mem_puncturedTriangle
      (ball_subset_puncturedTriangle hz)))
    (FloerAnalysis.rotateTriangle_mem_triangleModuli
      (fun z hz => hsq z (ball_subset_puncturedTriangle hz)) hU)

variable [Fact ((1 : ℝ≥0∞) ≤ 4)] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {Tc : Set X}
  {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {Pab Pbd Pad : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation Pab Ta Tb} {obd : CoherentOrientation Pbd Tb Td}
  {oad : CoherentOrientation Pad Ta Td}
  {Jab Jbd Jad : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Ta ∩ Tb)}
  {x : ↥(Ta ∩ Tb)} {w : ↥(Tb ∩ Td)} {v : ↥(Ta ∩ Td)}
  {ψ : TriangleClass Ta Tb Td (x : X) w v} {r : StripRep d X}

/-- **The sign in the turned frames of the triangle read rotated twice** is the sign of the
triangle, times that of two rotations at its ends. -/
theorem turnedUpper_sign_eq (F : FramedQuadruple (d := d) Ta Tb Tc Td) (hF : F.ExtendsLocally)
    (o : TriangleOrientation oab obd oad Jab Jbd Jad 𝒦 G) (hk : K ∈ 𝒦)
    (ho : ∀ q g, o.sign ψ K q g = triangleOrientationSign sgn F.abd x.1 w.1 v.1 K q g)
    (hs : IsSignSystem s) (hins : IsNormalised s) (ht : IsTriangleSignSystem s sgn)
    (hK : IsTamedTriangleFamily Ta Tb Td K)
    (hsq : ∀ z ∈ puncturedTriangle, ∀ q w, K z q (K z q w) = -w)
    (hU : U ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ) {ρ : ℤ}
    (hρ : IsRotatedTriangleSign sgn (F.abd.ab.angle x) (F.abd.bc.angle w) (F.abd.ac.angle v) ρ)
    (hρu : ρ = 1 ∨ ρ = -1)
    (hSc : IsTriangleFredholmFamily
      (triangleScalingOperator r (rotateFamily (rotateFamily K))) (Icc 0 1))
    (hr : IsOverTriangle r (rotateFamily (rotateFamily K)) (rotateClass (rotateClass ψ)))
    (hA : HasStructureEnds (frameStructure r (rotateFamily (rotateFamily K))))
    (hmap : ∀ p ∈ triangleStrip, r.map p = diskExtension (turnedUpperTriangle U) (stripPoint p))
    (hlin : IsTriangleLinearization r (rotateFamily (rotateFamily K)))
    (hb : (noBorder d).IsFraming (triangleOperator r (rotateFamily (rotateFamily K)))
      (triangleSections d) (triangleTargets d) (triangleForms d)) :
    triangleOrientationSign sgn F.turned.acd w.1 v.1 x.1 (rotateFamily (rotateFamily K)) r
        (noBorder d) =
      ρ * o.triangleSign K ψ U := by
  have h := triangleSign_eq_rotated (Tα := Tb) (Tβ := Td) (Tγ := Ta) (F := F.turned.acd)
    (x := w) (y := ⟨v.1, v.2.2, v.2.1⟩) (v := x) (ψ' := ψ) o hk
    (fun q g => by rw [rotatedTriple_turned_acd]; exact ho q g) hs hins ht hF.turned.2.1 hK
    (isRotatedFamily_rotateFamily_rotateFamily K) hSc
    (by rw [rotatedTriple_turned_acd]; exact hρ) (turnedUpper_mem_triangleModuli hsq hU) hU
    (FloerAnalysis.rotateTriangle_rotateTriangle_rotateTriangle U).symm hr hA hmap
    (rotateFamily_rotateFamily_sq hsq) hlin hb
  rw [h]
  rcases hρu with rfl | rfl <;> ring

variable {Pbc Pcd Pbd' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {obc : CoherentOrientation Pbc Tb Tc} {ocd : CoherentOrientation Pcd Tc Td}
  {obd' : CoherentOrientation Pbd' Tb Td}
  {Jbc Jcd Jbd' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦₃ : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G₃ : Set ↥(Tb ∩ Tc)}
  {sgnR : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}

/-- **The value at the lower neck**: the sign of the first triangle times that of the second read
rotated twice in the turned frames is minus the sign of the turn times a unit of the first corner
times the signs of the two triangles. -/
theorem exists_lowerNeckValue (hsys : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgnR φ))
    (hneck : ∀ (a b m c e : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric m → IsGeneric c →
      IsGeneric e → IsNeckSign a b m c e (sgn a b m) (sgn m c e)
        (fun T => sgnR ![a, b, c, e] (2 * (T : ℝ)) (neckHeight_le T)) fun _ => 1)
    (ht : IsTriangleSignSystem s sgn) (hs : IsSignSystem s) (hins : IsNormalised s)
    (hfirst : ∀ (a' a b c e : Fin d → ℝ), IsGeneric a' → IsGeneric a → IsGeneric b → IsGeneric c →
      IsGeneric e → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign (-1) hH ![a, b, c, e] ![a', b, c, e] a' a
        (s a' a) (sgnR ![a, b, c, e] H hH) (sgnR ![a', b, c, e] H hH)
        ((-1) ^ ((endParity a + endParity b + endParity c + endParity e) *
          (endParity a' + endParity a)).val))
    (hlast : ∀ (a b c e e' : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric e →
      IsGeneric e' → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign 1 hH ![a, b, c, e] ![a, b, c, e'] e e'
        (s e e') (sgnR ![a, b, c, e] H hH) (sgnR ![a, b, c, e'] H hH) 1)
    {F : FramedQuadruple (d := d) Ta Tb Tc Td} (hF : F.ExtendsLocally)
    {K₃ K₄ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} (hK₃ : IsTamedTriangleFamily Tb Tc Td K₃)
    (hK₄ : IsTamedTriangleFamily Ta Tb Td K₄)
    (hsq : ∀ z ∈ puncturedTriangle, ∀ q w, K₄ z q (K₄ z q w) = -w)
    (o₃ : TriangleOrientation obc ocd obd' Jbc Jcd Jbd' 𝒦₃ G₃)
    (o₄ : TriangleOrientation oab obd oad Jab Jbd Jad 𝒦 G) (hk₄ : K₄ ∈ 𝒦)
    (θ : ↥(Tb ∩ Tc)) (θ' : ↥(Tc ∩ Td)) :
    ∃ μ : ↥(Ta ∩ Tb) → ℤ, (∀ x, μ x = 1 ∨ μ x = -1) ∧
      ∀ (x : ↥(Ta ∩ Tb)) (w : ↥(Tb ∩ Td)) (v : ↥(Ta ∩ Td))
        (ψ₃ : TriangleClass Tb Tc Td (θ : X) θ' w) (ψ₄ : TriangleClass Ta Tb Td (x : X) w v),
        (∀ q g, o₄.sign ψ₄ K₄ q g = triangleOrientationSign sgn F.abd x.1 w.1 v.1 K₄ q g) →
        ∀ (u₃ U : C(closedBall (0 : ℂ) 1, X)), U ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K₄ ψ₄ →
        ∀ (r : StripRep d X),
          IsTriangleFredholmFamily
            (triangleScalingOperator r (rotateFamily (rotateFamily K₄))) (Icc 0 1) →
          IsOverTriangle r (rotateFamily (rotateFamily K₄)) (rotateClass (rotateClass ψ₄)) →
          HasStructureEnds (frameStructure r (rotateFamily (rotateFamily K₄))) →
          (∀ p ∈ triangleStrip, r.map p = diskExtension (turnedUpperTriangle U) (stripPoint p)) →
          IsTriangleLinearization r (rotateFamily (rotateFamily K₄)) →
          (noBorder d).IsFraming (triangleOperator r (rotateFamily (rotateFamily K₄)))
            (triangleSections d) (triangleTargets d) (triangleForms d) →
          ∀ (n σ : ℤ), σ = 1 ∨ σ = -1 →
            IsTurnModelSign n (F.angles x θ θ' v n) (sgnR (F.angles x θ θ' v n))
              (sgnR (F.turned.angles θ θ' v x n)) σ →
            o₃.triangleSign K₃ ψ₃ u₃ * triangleOrientationSign sgn F.turned.acd w.1 v.1 x.1
                (rotateFamily (rotateFamily K₄)) r (noBorder d) =
              -σ * (μ x * (o₃.triangleSign K₃ ψ₃ u₃ * o₄.triangleSign K₄ ψ₄ U)) := by
  obtain ⟨μ, hμ, hunit⟩ :=
    exists_lowerUnit hsys hneck ht hs hins hfirst hlast hF hK₃ hK₄ θ θ'
  refine ⟨μ, hμ, fun x w v ψ₃ ψ₄ ho₄ u₃ U hU r hSc hr hA hmap hlin hb n σ hσ hturn => ?_⟩
  obtain ⟨ρ, hρu, hρ⟩ := exists_isRotatedTriangleSign ht.isModelSign
    (F.abd.ab.isGeneric _ x.2) (F.abd.bc.isGeneric _ w.2) (F.abd.ac.isGeneric _ v.2)
  rw [turnedUpper_sign_eq F hF o₄ hk₄ ho₄ hs hins ht hK₄ hsq hU hρ hρu hSc hr hA hmap hlin hb]
  by_cases h₃ : o₃.triangleSign K₃ ψ₃ u₃ = 0
  · simp [h₃]
  by_cases h₄ : o₄.triangleSign K₄ ψ₄ U = 0
  · simp [h₄]
  obtain ⟨r₃, b₃, hr₃, hb₃, he₃⟩ := exists_evenFraming_of_triangleSign o₃ h₃
  obtain ⟨r₄, b₄, hr₄, hb₄, he₄⟩ := exists_evenFraming_of_triangleSign o₄ h₄
  rw [← hunit x w v ψ₃ ψ₄ r₃ r₄ b₃ b₄ hr₃ hr₄ hb₃ hb₄ he₃ he₄ n σ hturn ρ hρ]
  rcases hσ with rfl | rfl <;> ring

end FloerTheory.RectangleSigns

end
