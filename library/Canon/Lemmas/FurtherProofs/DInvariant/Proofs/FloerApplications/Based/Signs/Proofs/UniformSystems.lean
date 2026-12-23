import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Transfer
import Canon.Lemmas.FloerApplications.Signs.Triangle.HomotopicCorners
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Signs.Proofs.TriangleSystems
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Triangle.Proofs.BlockMatching
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Triangle.Proofs.Systems

/-!
# Systems chosen before the paths

On the triple of a move of a based diagram the systems of two pairs, changed on classes that tell
the basepoints apart, have a system of the remaining pair with which they carry systems for
triangles over all paths at once, and this works from either outer pair.  The change leaves the
signed hat counts alone.  So the partners of a system do not depend on the paths at which the
triangle map is taken.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Based.hatSigned_congr`: the change leaves the hat counts
  alone.
* `FurtherProofs.DInvariant.FarFloer.Based.exists_thirdSystem_forall`: from the first two pairs.
* `FurtherProofs.DInvariant.FarFloer.Based.exists_firstSystem_forall`: from the last two pairs.
-/

open scoped Manifold ContDiff

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.ContactIndependence

open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)

open FarFloer.Signs (restrictPaths)

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Based

open _root_.FarFloer _root_.FarFloer.Based

/-- Systems that agree where the multiplicities at the basepoints are equal have equal signed hat
counts. -/
theorem hatSigned_congr {D : BasedDiagram} {A : Based.AnalyticData D} {o o' : Systems A}
    (h : ∀ ⦃x y : D.Generator⦄
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (F : D.Surface → ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ F → (∀ i j, F (D.w i) = F (D.w j)) →
        HasSignRatio o o' φ 1)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) :
    hatSigned o' J = hatSigned o J := by
  have hcount : ∀ x y : D.Generator, o'.signedCount J x y (IsHatClass D x y) =
      o.signedCount J x y (IsHatClass D x y) := fun x y =>
    Signs.signedCount_congr J fun φ hφ => by
      obtain ⟨F, hF⟩ := exists_isDomain φ
      have h0 : ∀ i, F (D.w i) = 0 := fun i =>
        ((hF _ (D.w_notMem i) 0).1 ((hφ.2 i 0).2 rfl)).symm
      exact h φ F hF fun i j => by rw [h0 i, h0 j]
  simp only [CoherentOrientation.signedDifferential, hcount]

variable {D : BasedDiagram} {a b c : Fin D.d → Circle → D.Surface}
  (ha : IsDiagramFamily D a)
  (hb : IsDiagramFamily D b) (hc : IsDiagramFamily D c) (hab : CurveFamily.Crosses a b)
  (hbc : CurveFamily.Crosses b c) (hac : CurveFamily.Crosses a c)
  (hjoined : ∀ y y' : ↥(torus (range ∘ b) ∩ torus (range ∘ c)),
    Nonempty (WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
      (y : SymmetricProductSpace D.Surface D.d) y'))
  (Aab : Based.AnalyticData (withCircles ha hb hab)) (Abc : Based.AnalyticData
      (withCircles hb hc hbc))
  (Aac : Based.AnalyticData (withCircles ha hc hac))
  (Oab : CoherentOrientation
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
    IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J}
    (torus (range ∘ a)) (torus (range ∘ b)))
  (Obc : CoherentOrientation
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
    IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) J}
    (torus (range ∘ b)) (torus (range ∘ c)))
  (Oac : CoherentOrientation
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
    IsTamedPath (torus (range ∘ a)) (torus (range ∘ c)) J}
    (torus (range ∘ a)) (torus (range ∘ c)))

include hjoined

/-- **The third system before the paths.**  Let the circles of `c` be combinations of those of
`b`.  Any systems of the first two pairs have, after changes that keep the hat counts, one of the
third with which they carry a system for triangles at all paths, families and sets where three
given systems for all tamed paths do. -/
theorem exists_thirdSystem_forall
    (hd : 2 ≤ D.d ∨ Signs.HasLoopsIn (torus (range ∘ b)) (torus (range ∘ c)))
    (hspan : ∀ m, ∃ e : Fin D.d → ℤ, ∀ u : C(D.Surface, Circle),
      Circle.degree (u.comp ⟨c m, (hc.isSmoothEmbedding m).isEmbedding.continuous⟩) =
        ∑ k, e k * Circle.degree (u.comp ⟨b k, (hb.isSmoothEmbedding k).isEmbedding.continuous⟩))
    (oab : CoherentOrientation {K | Aab.IsPath K} (torus (range ∘ a)) (torus (range ∘ b)))
    (obc : CoherentOrientation {K | Abc.IsPath K} (torus (range ∘ b)) (torus (range ∘ c))) :
    ∃ (oab' : Systems Aab) (obc' : Systems Abc) (oac : Systems Aac),
      (∀ J, hatSigned oab' J = hatSigned oab J) ∧ (∀ J, hatSigned obc' J = hatSigned obc J) ∧
      ∀ (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
        (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)))
        (G : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))),
        TriangleOrientation Oab Obc Oac Jab Jbc Jac 𝒦 G →
          Nonempty (TriangleOrientation oab' obc' oac Jab Jbc Jac 𝒦 G) := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have := NeZero.mk D.d_pos.ne'
  have hA := (withCircles ha hb hab).isCurveFamily_lower
  have hB := (withCircles ha hb hab).isCurveFamily_upper
  have hC := (withCircles ha hc hac).isCurveFamily_upper
  have tac : ∀ J ∈ {K | Aac.IsPath K}, IsTamedPath (torus (range ∘ a)) (torus (range ∘ c)) J :=
    fun _ h => isTamedPath_of_isPath h
  have tab : ∀ J ∈ {K | Aab.IsPath K}, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J :=
    fun _ h => isTamedPath_of_isPath h
  have tbc : ∀ J ∈ {K | Abc.IsPath K}, IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) J :=
    fun _ h => isTamedPath_of_isPath h
  obtain ⟨oab', obc', oac, h₁, h₂, h⟩ := Signs.exists_system_forall_of_blocks hA hB hC hab hbc hac
    (fun k => contMDiff_circle_angle (ha.isSmoothEmbedding k))
    (fun k => contMDiff_circle_angle (hb.isSmoothEmbedding k))
    (fun k => contMDiff_circle_angle (hc.isSmoothEmbedding k)) (p := D.w)
    (fun i => ⟨fun h => h.elim (ha.w_notMem i) (hb.w_notMem i),
      fun h => h.elim (hb.w_notMem i) (hc.w_notMem i)⟩)
    (hd.elim (fun h => Signs.joined_corners D.isOfType (Or.inl h) hB hC hspan hjoined)
      fun h => Signs.joined_corners_of_loops h hjoined)
    tab (fun _ h₀ _ h₁ => exists_joiningPath_of_isPath h₀ h₁)
    Aab.toNearlySymmetricData.isPath_complexStructurePath (fun _ _ _ => rfl)
    tbc (fun _ h₀ _ h₁ => exists_joiningPath_of_isPath h₀ h₁)
    Abc.toNearlySymmetricData.isPath_complexStructurePath (fun _ _ _ => rfl)
    (fun q hq => (hb.component q hq).exists) (o₀ab := restrictPaths Oab tab)
    (o₀bc := restrictPaths Obc tbc) (restrictPaths Oac tac) oab obc
  exact ⟨oab', obc', oac, fun J => hatSigned_congr (D := withCircles ha hb hab) h₁ J,
    fun J => hatSigned_congr (D := withCircles hb hc hbc) h₂ J,
    fun _ _ _ _ _ O => h _ _ _ _ _ (Signs.restrictTriangle O tab tbc tac)⟩

/-- **The first system before the paths.**  Let the circles of `b` be combinations of those of
`c`.  Any systems of the last two pairs have, after changes that keep the hat counts, one of the
first with which they carry a system for triangles at all paths, families and sets where three
given systems for all tamed paths do. -/
theorem exists_firstSystem_forall
    (hd : 2 ≤ D.d ∨ Signs.HasLoopsIn (torus (range ∘ c)) (torus (range ∘ b)))
    (hspan : ∀ m, ∃ e : Fin D.d → ℤ, ∀ u : C(D.Surface, Circle),
      Circle.degree (u.comp ⟨b m, (hb.isSmoothEmbedding m).isEmbedding.continuous⟩) =
        ∑ k, e k * Circle.degree (u.comp ⟨c k, (hc.isSmoothEmbedding k).isEmbedding.continuous⟩))
    (oac : CoherentOrientation {K | Aac.IsPath K} (torus (range ∘ a)) (torus (range ∘ c)))
    (obc : CoherentOrientation {K | Abc.IsPath K} (torus (range ∘ b)) (torus (range ∘ c))) :
    ∃ (oac' : Systems Aac) (obc' : Systems Abc) (oab : Systems Aab),
      (∀ J, hatSigned oac' J = hatSigned oac J) ∧ (∀ J, hatSigned obc' J = hatSigned obc J) ∧
      ∀ (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
        (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)))
        (G : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))),
        TriangleOrientation Oab Obc Oac Jab Jbc Jac 𝒦 G →
          Nonempty (TriangleOrientation oab obc' oac' Jab Jbc Jac 𝒦 G) := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have := NeZero.mk D.d_pos.ne'
  have hA := (withCircles ha hb hab).isCurveFamily_lower
  have hB := (withCircles ha hb hab).isCurveFamily_upper
  have hC := (withCircles ha hc hac).isCurveFamily_upper
  have tac : ∀ J ∈ {K | Aac.IsPath K}, IsTamedPath (torus (range ∘ a)) (torus (range ∘ c)) J :=
    fun _ h => isTamedPath_of_isPath h
  have tab : ∀ J ∈ {K | Aab.IsPath K}, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J :=
    fun _ h => isTamedPath_of_isPath h
  have tbc : ∀ J ∈ {K | Abc.IsPath K}, IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) J :=
    fun _ h => isTamedPath_of_isPath h
  obtain ⟨oac', obc', oab, h₁, h₂, h⟩ := Signs.exists_system_forall_converse_of_blocks
    hA hB hC hab hbc hac
    (fun k => contMDiff_circle_angle (ha.isSmoothEmbedding k))
    (fun k => contMDiff_circle_angle (hb.isSmoothEmbedding k))
    (fun k => contMDiff_circle_angle (hc.isSmoothEmbedding k)) (p := D.w)
    (fun i => ⟨fun h => h.elim (ha.w_notMem i) (hb.w_notMem i),
      fun h => h.elim (hb.w_notMem i) (hc.w_notMem i)⟩)
    (hd.elim (fun h => Signs.joined_corners_converse D.isOfType (Or.inl h) hB hC hspan hjoined)
      fun h => Signs.joined_corners_converse_of_loops h hjoined)
    tbc (fun _ h₀ _ h₁ => exists_joiningPath_of_isPath h₀ h₁)
    Abc.toNearlySymmetricData.isPath_complexStructurePath (fun _ _ _ => rfl)
    tac (fun _ h₀ _ h₁ => exists_joiningPath_of_isPath h₀ h₁)
    Aac.toNearlySymmetricData.isPath_complexStructurePath (fun _ _ _ => rfl)
    (fun q hq => (hc.component q hq).exists) (o₀bc := restrictPaths Obc tbc)
    (o₀ac := restrictPaths Oac tac) (restrictPaths Oab tab) oac obc
  exact ⟨oac', obc', oab, fun J => hatSigned_congr (D := withCircles ha hc hac) h₁ J,
    fun J => hatSigned_congr (D := withCircles hb hc hbc) h₂ J,
    fun _ _ _ _ _ O => h _ _ _ _ _ (Signs.restrictTriangle O tab tbc tac)⟩

end FurtherProofs.DInvariant.FarFloer.Based

end
