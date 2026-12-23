/-
Systems of two pairs of a triple of families with signed hat maps for all their common twists.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.BaseSystems
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.HatSignedEnds
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.TriangleLaws
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.Twist
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.TripleSign

/-!
# Hat maps of twisted systems

The sign of a triple of families of circles twists the systems of the first and of the third pair
together with those of triangles.  So a system of either of these pairs has one of the other, chosen
before the sign, such that the twists of the two have signed hat maps.

## Main definitions

* `FurtherNotions.SuturedTransfer.HaveTwistedMaps`: two systems whose twists have hat maps.

## Main results

* `FurtherNotions.SuturedTransfer.exists_third_haveTwistedMaps`,
  `FurtherNotions.SuturedTransfer.exists_first_haveTwistedMaps`: the systems.
* `FurtherNotions.SuturedTransfer.hasTwistedGroups_iff_of_maps`: the groups.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.ContactIndependence
open FarFloer.Based FarFloer.Sutured
open FarFloer.Signs (restrictPaths offTriple)

noncomputable section

namespace FurtherNotions.SuturedTransfer

/-- For each rule of the two families some sign of the triple has the signs of both. -/
def HaveTripleSigns {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {Λ : Type*}
    (a b c : Fin d → Circle → S) (R R' : Λ → (S → ℤ) → ℤˣ → Prop) : Prop :=
  ∀ l, ∃ G, IsTripleSign a b c G ∧ ∀ F ε, R l F ε ∨ R' l F ε → G (fun p => F p) = ε

variable {n : ℕ} {N : FarFloer.Based.MultiDiagram n} {Δ : MultiAnalyticData N} {i j l : Fin n}
  {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} [Fact ((1 : ℝ≥0∞) ≤ 4)] {θ : N.Generator j l}

variable (Δ hij hjl hil θ) in
/-- For every sign of the triple some twists of the two systems have signed hat maps. -/
def HaveTwistedMaps (p : TamedSystems (N.pair i j hij)) (q : TamedSystems (N.pair i l hil)) :
    Prop :=
  ∀ G, IsTripleSign (N.curve i) (N.curve j) (N.curve l) G →
    ∃ (p₁ : TamedSystems (N.pair i j hij)) (q₁ : TamedSystems (N.pair i l hil)),
      IsTwist (fun F ε => G (fun z => F z) = ε) univ p p₁ ∧
      IsTwist (fun F ε => G (fun z => F z) = ε) univ q q₁ ∧
      HasGenericHatMap Δ hij hjl hil (restrictPaths p₁ (paths_subset_tamed (Δ.pairData i j hij)))
        (restrictPaths q₁ (paths_subset_tamed (Δ.pairData i l hil))) θ

/-- Systems that carry systems for triangles wherever base systems do have twisted maps. -/
theorem haveTwistedMaps_of_systems (hadm : N.IsAdmissible)
    {p p' : TamedSystems (N.pair i j hij)} {q q' : TamedSystems (N.pair i l hil)}
    (hp : IsTwist (fun _ ε => ε = 1) univ p p') (hq : IsTwist (fun _ ε => ε = 1) univ q q')
    {obc : Systems (Δ.pairData j l hjl)} (hθ : HasNearCycle Δ hjl obc θ)
    (hsys : ∀ (Jab Jbc Jac : N.PathOn) (T : ℝ) (K : N.FamilyOn),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac →
      IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K →
      ∃ (𝒦 : Set N.FamilyOn) (G : Set (N.Generator i j)),
        K ∈ 𝒦 ∧ Nonempty (TriangleOrientation p' obc q' Jab Jbc Jac 𝒦 G)) :
    HaveTwistedMaps Δ hij hjl hil θ p q := by
  have : ConnectedSpace N.Surface := N.isOfType.connectedSpace
  intro G hG
  obtain ⟨p₁, q₁, h₁, h₂, h⟩ := hG.exists_twists (N.isCurveFamily_curve i)
    (N.isCurveFamily_curve j) (N.isCurveFamily_curve l) (N.transverse i j hij)
    (N.transverse i l hil) p' obc q'
  refine ⟨p₁, q₁, fun x _ φ F ε hF h0 hε J r hJ hr b hb => ?_,
    fun x _ φ F ε hF h0 hε J r hJ hr b hb => ?_,
    hasGenericHatMap_of_systems hasHatSignedEnds hadm
      (fun Jab Jbc Jac T K k₁ k₂ k₃ hK => ?_) hθ⟩
  · rw [h₁ φ F hF J r hJ hr b hb, hp x trivial φ F 1 hF h0 rfl J r hJ hr b hb, hε, Units.val_one,
      one_mul]
  · rw [h₂ φ F hF J r hJ hr b hb, hq x trivial φ F 1 hF h0 rfl J r hJ hr b hb, hε, Units.val_one,
      one_mul]
  · obtain ⟨𝒦, G₀, hK𝒦, ⟨B⟩⟩ := hsys Jab Jbc Jac T K k₁ k₂ k₃ hK
    obtain ⟨O⟩ := h Jab Jbc Jac 𝒦 G₀ B
    exact ⟨𝒦, G₀, hK𝒦, ⟨FarFloer.Signs.restrictTriangle O
      (paths_subset_tamed (Δ.pairData i j hij)) Subset.rfl
      (paths_subset_tamed (Δ.pairData i l hil))⟩⟩

variable (hadm : N.IsAdmissible)
  (hjoined : ∀ y y' : N.Generator j l,
    Nonempty (WhitneyClass (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l))
      (y : SymmetricProductSpace N.Surface N.d) y'))
  {obc : Systems (Δ.pairData j l hjl)} (hθ : HasNearCycle Δ hjl obc θ)
include hadm hjoined hθ

/-- **From the first pair.**  Each of its systems has one of the third with maps for all twists. -/
theorem exists_third_haveTwistedMaps
    (hd : 2 ≤ N.d ∨
      FarFloer.Signs.HasLoopsIn (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)))
    (hspan : ∀ m, ∃ e : Fin N.d → ℤ, ∀ u : C(N.Surface, Circle),
      Circle.degree (u.comp ⟨N.curve l m, (N.curve_isSmoothEmbedding l m).isEmbedding.continuous⟩) =
        ∑ c, e c * Circle.degree
          (u.comp ⟨N.curve j c, (N.curve_isSmoothEmbedding j c).isEmbedding.continuous⟩))
    (p : TamedSystems (N.pair i j hij)) :
    ∃ q : TamedSystems (N.pair i l hil), HaveTwistedMaps Δ hij hjl hil θ p q := by
  obtain ⟨Oab, Obc, Oac, hO⟩ := hasTamedTriangleBase_of_tamed
    FarFloer.Signs.hasTamedTriangleSystems Δ hij hjl hil
  have : ConnectedSpace N.Surface := N.isOfType.connectedSpace
  have := NeZero.mk N.d_pos.ne'
  have hsm := fun (m : Fin n) k => contMDiff_circle_angle (D := N.pair i l hil)
    (N.curve_isSmoothEmbedding m k)
  obtain ⟨p', obc', q, h₁, h₂, h⟩ := FarFloer.Signs.exists_system_forall_of_blocks
    (N.isCurveFamily_curve i) (N.isCurveFamily_curve j) (N.isCurveFamily_curve l)
    (N.transverse i j hij) (N.transverse j l hjl) (N.transverse i l hil) (hsm i) (hsm j) (hsm l)
    (p := N.w)
    (fun m => ⟨fun h => h.elim (N.w_notMem m i) (N.w_notMem m j),
      fun h => h.elim (N.w_notMem m j) (N.w_notMem m l)⟩)
    (hd.elim (fun h => FarFloer.Signs.joined_corners N.isOfType (Or.inl h)
      (N.isCurveFamily_curve j) (N.isCurveFamily_curve l) hspan hjoined)
      fun h => FarFloer.Signs.joined_corners_of_loops h hjoined)
    (fun _ h => h) (fun _ h₀ _ h₁ => FarFloer.Signs.exists_joiningPath_of_tamed h₀ h₁)
    (isTamedPath_complexStructurePath (N.pair i j hij)) (fun _ _ _ => rfl)
    (fun _ h => isTamedPath_of_isPath (A := Δ.pairData j l hjl) h)
    (fun _ h₀ _ h₁ => exists_joiningPath_of_isPath (A := Δ.pairData j l hjl) h₀ h₁)
    (Δ.pairData j l hjl).toNearlySymmetricData.isPath_complexStructurePath (fun _ _ _ => rfl)
    (fun q hq => (N.component j q hq).exists)
    (o₀ab := Oab) (o₀bc := restrictPaths Obc (paths_subset_tamed (Δ.pairData j l hjl)))
    Oac p obc
  have e₂ : ∀ J, hatSigned obc' J = hatSigned obc J := fun J =>
    hatSigned_congr (D := N.pair j l hjl) h₂ J
  refine ⟨q, haveTwistedMaps_of_systems (p' := p') (q' := q) (obc := obc') hadm
    (fun x _ φ F ε hF h0 hε => hε ▸ h₁ φ F hF fun a b => (h0 a).trans (h0 b).symm)
    (fun x _ φ F ε _ _ hε J r _ _ b _ => by rw [hε, Units.val_one, one_mul])
    (by simpa only [HasNearCycle, e₂] using hθ) fun Jab Jbc Jac T K k₁ k₂ k₃ hK => ?_⟩
  obtain ⟨𝒦, G₀, hK𝒦, ⟨B⟩⟩ := hO Jab Jbc Jac T K k₁ k₂ k₃ hK
  exact ⟨𝒦, G₀, hK𝒦, h _ _ _ _ _ (FarFloer.Signs.restrictTriangle B Subset.rfl
    (paths_subset_tamed (Δ.pairData j l hjl)) Subset.rfl)⟩

/-- **From the third pair.**  Each of its systems has one of the first with maps for all twists. -/
theorem exists_first_haveTwistedMaps
    (hd : 2 ≤ N.d ∨
      FarFloer.Signs.HasLoopsIn (torus (range ∘ N.curve l)) (torus (range ∘ N.curve j)))
    (hspan : ∀ m, ∃ e : Fin N.d → ℤ, ∀ u : C(N.Surface, Circle),
      Circle.degree (u.comp ⟨N.curve j m, (N.curve_isSmoothEmbedding j m).isEmbedding.continuous⟩) =
        ∑ c, e c * Circle.degree
          (u.comp ⟨N.curve l c, (N.curve_isSmoothEmbedding l c).isEmbedding.continuous⟩))
    (q : TamedSystems (N.pair i l hil)) :
    ∃ p : TamedSystems (N.pair i j hij), HaveTwistedMaps Δ hij hjl hil θ p q := by
  obtain ⟨Oab, Obc, Oac, hO⟩ := hasTamedTriangleBase_of_tamed
    FarFloer.Signs.hasTamedTriangleSystems Δ hij hjl hil
  have : ConnectedSpace N.Surface := N.isOfType.connectedSpace
  have := NeZero.mk N.d_pos.ne'
  have hsm := fun (m : Fin n) k => contMDiff_circle_angle (D := N.pair i l hil)
    (N.curve_isSmoothEmbedding m k)
  obtain ⟨q', obc', p, h₁, h₂, h⟩ := FarFloer.Signs.exists_system_forall_converse_of_blocks
    (N.isCurveFamily_curve i) (N.isCurveFamily_curve j) (N.isCurveFamily_curve l)
    (N.transverse i j hij) (N.transverse j l hjl) (N.transverse i l hil) (hsm i) (hsm j) (hsm l)
    (p := N.w)
    (fun m => ⟨fun h => h.elim (N.w_notMem m i) (N.w_notMem m j),
      fun h => h.elim (N.w_notMem m j) (N.w_notMem m l)⟩)
    (hd.elim (fun h => FarFloer.Signs.joined_corners_converse N.isOfType (Or.inl h)
      (N.isCurveFamily_curve j) (N.isCurveFamily_curve l) hspan hjoined)
      fun h => FarFloer.Signs.joined_corners_converse_of_loops h hjoined)
    (fun _ h => isTamedPath_of_isPath (A := Δ.pairData j l hjl) h)
    (fun _ h₀ _ h₁ => exists_joiningPath_of_isPath (A := Δ.pairData j l hjl) h₀ h₁)
    (Δ.pairData j l hjl).toNearlySymmetricData.isPath_complexStructurePath (fun _ _ _ => rfl)
    (fun _ h => h) (fun _ h₀ _ h₁ => FarFloer.Signs.exists_joiningPath_of_tamed h₀ h₁)
    (isTamedPath_complexStructurePath (N.pair i l hil)) (fun _ _ _ => rfl)
    (fun q hq => (N.component l q hq).exists)
    (o₀bc := restrictPaths Obc (paths_subset_tamed (Δ.pairData j l hjl))) (o₀ac := Oac)
    Oab q obc
  have e₂ : ∀ J, hatSigned obc' J = hatSigned obc J := fun J =>
    hatSigned_congr (D := N.pair j l hjl) h₂ J
  refine ⟨p, haveTwistedMaps_of_systems (p' := p) (q' := q') (obc := obc') hadm
    (fun x _ φ F ε _ _ hε J r _ _ b _ => by rw [hε, Units.val_one, one_mul])
    (fun x _ φ F ε hF h0 hε => hε ▸ h₁ φ F hF fun a b => (h0 a).trans (h0 b).symm)
    (by simpa only [HasNearCycle, e₂] using hθ) fun Jab Jbc Jac T K k₁ k₂ k₃ hK => ?_⟩
  obtain ⟨𝒦, G₀, hK𝒦, ⟨B⟩⟩ := hO Jab Jbc Jac T K k₁ k₂ k₃ hK
  exact ⟨𝒦, G₀, hK𝒦, h _ _ _ _ _ (FarFloer.Signs.restrictTriangle B Subset.rfl
    (paths_subset_tamed (Δ.pairData j l hjl)) Subset.rfl)⟩

omit [Fact ((1 : ℝ≥0∞) ≤ 4)] hadm hjoined hθ in
/-- **Groups from the first pair to the third**, when hat maps of two systems keep the groups. -/
theorem HasTwistedGroups.of_maps {Λ : Type*} {S : Set (N.pair i j hij).Generator}
    {S' : Set (N.pair i l hil).Generator} {R : Λ → SignRule (N.pair i j hij)}
    {R' : Λ → SignRule (N.pair i l hil)} {G : Λ → ModuleCat.{0} ℤ} (hG : HasTwistedGroups R S G)
    (hR : HaveTripleSigns (N.curve i) (N.curve j) (N.curve l) R R')
    (htot : ∀ m, IsTotalOn (R' m) S')
    (hmaps : ∀ p : TamedSystems (N.pair i j hij), ∃ q : TamedSystems (N.pair i l hil),
      HaveTwistedMaps Δ hij hjl hil θ p q)
    (hkeep : ∀ (p : TamedSystems (N.pair i j hij)) (q : TamedSystems (N.pair i l hil)),
      HasGenericHatMap Δ hij hjl hil (restrictPaths p (paths_subset_tamed (Δ.pairData i j hij)))
        (restrictPaths q (paths_subset_tamed (Δ.pairData i l hil))) θ → KeepsGroup p S q S') :
    HasTwistedGroups R' S' G := by
  refine hG.of_pairs htot fun p => ?_
  obtain ⟨q, hq⟩ := hmaps p
  refine ⟨q, fun m => ?_⟩
  obtain ⟨G, hG, hs⟩ := hR m
  obtain ⟨p₁, q₁, h₁, h₂, hmap⟩ := hq G hG
  exact ⟨p₁, q₁, h₁.mono (subset_univ S) fun F ε h => hs F ε (Or.inl h),
    h₂.mono (subset_univ S') fun F ε h => hs F ε (Or.inr h), hkeep _ _ hmap⟩

omit [Fact ((1 : ℝ≥0∞) ≤ 4)] hadm hjoined hθ in
/-- **Groups from the third pair to the first**, when hat maps of two systems keep the groups. -/
theorem HasTwistedGroups.of_maps_back {Λ : Type*} {S : Set (N.pair i j hij).Generator}
    {S' : Set (N.pair i l hil).Generator} {R : Λ → SignRule (N.pair i j hij)}
    {R' : Λ → SignRule (N.pair i l hil)} {G : Λ → ModuleCat.{0} ℤ} (hG : HasTwistedGroups R' S' G)
    (hR : HaveTripleSigns (N.curve i) (N.curve j) (N.curve l) R R')
    (htot : ∀ m, IsTotalOn (R m) S)
    (hmaps : ∀ q : TamedSystems (N.pair i l hil), ∃ p : TamedSystems (N.pair i j hij),
      HaveTwistedMaps Δ hij hjl hil θ p q)
    (hkeep : ∀ (p : TamedSystems (N.pair i j hij)) (q : TamedSystems (N.pair i l hil)),
      HasGenericHatMap Δ hij hjl hil (restrictPaths p (paths_subset_tamed (Δ.pairData i j hij)))
        (restrictPaths q (paths_subset_tamed (Δ.pairData i l hil))) θ → KeepsGroup q S' p S) :
    HasTwistedGroups R S G := by
  refine hG.of_pairs htot fun q => ?_
  obtain ⟨p, hp⟩ := hmaps q
  refine ⟨p, fun m => ?_⟩
  obtain ⟨G, hG, hs⟩ := hR m
  obtain ⟨p₁, q₁, h₁, h₂, hmap⟩ := hp G hG
  exact ⟨q₁, p₁, h₂.mono (subset_univ S') fun F ε h => hs F ε (Or.inr h),
    h₁.mono (subset_univ S) fun F ε h => hs F ε (Or.inl h), hkeep _ _ hmap⟩

omit [Fact ((1 : ℝ≥0∞) ≤ 4)] hjoined hθ in
/-- **Two closed sets have the same twisted groups** when any two systems with signed hat maps have
the same groups on them, at some paths in any generic sets. -/
theorem hasTwistedGroups_iff_of_maps {Λ : Type*} {S : Set (N.pair i j hij).Generator}
    {S' : Set (N.pair i l hil).Generator} (hS : IsClassClosed S) (hS' : IsClassClosed S')
    {R : Λ → SignRule (N.pair i j hij)} {R' : Λ → SignRule (N.pair i l hil)}
    (hR : HaveTripleSigns (N.curve i) (N.curve j) (N.curve l) R R')
    (htot : ∀ m, IsTotalOn (R m) S) (htot' : ∀ m, IsTotalOn (R' m) S')
    (hthird : ∀ p : TamedSystems (N.pair i j hij), ∃ q : TamedSystems (N.pair i l hil),
      HaveTwistedMaps Δ hij hjl hil θ p q)
    (hfirst : ∀ q : TamedSystems (N.pair i l hil), ∃ p : TamedSystems (N.pair i j hij),
      HaveTwistedMaps Δ hij hjl hil θ p q)
    (hkeep : ∀ o₁ o₃, HasGenericHatMap Δ hij hjl hil o₁ o₃ θ → ∀ Good Good' :
      EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d) → Prop,
      (Δ.pairData i l hil).HoldsForGenericPath Good →
      (Δ.pairData i j hij).HoldsForGenericPath Good' →
      ∃ J J', Good J ∧ Good' J' ∧ Nonempty (hatGroupOn o₁ J' S ≃+ hatGroupOn o₃ J S'))
    (H : Λ → ModuleCat.{0} ℤ) : HasTwistedGroups R S H ↔ HasTwistedGroups R' S' H := by
  refine ⟨fun h => h.of_maps hR htot' hthird fun p q hpq =>
      keepsGroup_of_generic (hadm.pair hil) hS' (Δ.pairData i j hij) (Δ.pairData i l hil)
        fun Good Good' hg hg' => ?_,
    fun h => h.of_maps_back hR htot hfirst fun p q hpq =>
      keepsGroup_of_generic (hadm.pair hij) hS (Δ.pairData i l hil) (Δ.pairData i j hij)
        fun Good Good' hg hg' => ?_⟩
  · obtain ⟨J, J', hJ, hJ', e⟩ := hkeep _ _ hpq _ _ hg' hg
    exact ⟨J', J, hJ', hJ, e⟩
  · obtain ⟨J, J', hJ, hJ', ⟨e⟩⟩ := hkeep _ _ hpq _ _ hg hg'
    exact ⟨J, J', hJ, hJ', ⟨e.symm⟩⟩

end FurtherNotions.SuturedTransfer

end
