/-
Lemmas only: selected generators across a birth and a death of two crossings.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Pair
import Canon.Lemmas.FloerTheory.SuturedRefined.SelectedPart
import Canon.Lemmas.FloerTheory.SuturedRefined.Translate.Proofs.HatTruncation

/-!
# Selected generators across a birth and a death

When the upper circles `c` differ from translates of `b` by two new crossings, the matchings by
units of a birth and of a death use only the entries from a generator to its translate and within
the new pairs.  A signed triangle map cut down along closed sets that correspond under the
translates keeps these entries and has no others, so the sets are partners.

## Main results

* `FarFloer.Sutured.hasSelectedPartners_of_birth`,
  `FarFloer.Sutured.hasSelectedPartners_of_death`: the two directions.
-/

open Set Function Filter Topology Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.HS
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)
open FarFloer.Signs (IsBirthCrossing IsBirthWindows IsWindowData IsTranslateBy exists_birthAngles
  bijective_homology_of_finger bijective_homology_of_finger_death)
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Sutured

variable {D : BasedDiagram} {a b c : Fin D.d → Circle → D.Surface}
  {ha : IsDiagramFamily D a} {hb : IsDiagramFamily D b} {hc : IsDiagramFamily D c}
  {hab : CurveFamily.Crosses a b} {hac : CurveFamily.Crosses a c}
  {θ : SymmetricProductSpace D.Surface D.d} {T : D.Surface → D.Surface} {p p' : D.Surface}
  {k₀ i₀ : Fin D.d} {lo₀ hi₀ : ℝ} {Q K : Set D.Surface} {circ : D.Surface → Fin D.d}
  {lo hi : D.Surface → ℝ} {ch : D.Surface → OpenPartialHomeomorph (univ : Set D.Surface) ℂ}
  {qq : D.Surface → ZMod 4 → D.Surface} {side : D.Surface → ℤ}
  {S : Set (withCircles ha hc hac).Generator} {S' : Set (withCircles ha hb hab).Generator}

variable (hcr : IsBirthCrossing (range ∘ a) (range ∘ b) (range ∘ c) k₀ i₀ T p p')
  (hfar : IsWindowData a b Q K circ lo hi ch qq) (hwQ : range D.w ⊆ Q)
  (hcK : Disjoint (circleSet c) K)
  (hK₀ : a k₀ (Circle.exp lo₀) ∈ K ∧ a k₀ (Circle.exp hi₀) ∈ K)
  (hside : ∀ f : D.Surface → ℤ, (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c,
      ∀ u' ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) u,
        f u' = f u) →
    ∀ m n : ℤ, HasJump f (a k₀) hi₀ m → HasJump f (a k₀) lo₀ n →
    ∀ u ∈ Q, ∀ v ∈ Q, v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) u →
      f v - f u = (side v - side u) * (m - n))
  (hW : IsBirthWindows a b circ lo hi T p p' k₀ lo₀ hi₀)
  (hadm : (withCircles ha hb hab).IsAdmissible)
  (hS : IsClassClosed S) (hS' : IsClassClosed S')
  (hcompat : ∀ x v, IsTranslateBy a T x.1 v.1 → (x ∈ S' ↔ v ∈ S))
  (hPP : HasSelectedPartners (withCircles ha hc hac) (withCircles ha hc hac) S S)
  (hQQ : HasSelectedPartners (withCircles ha hb hab) (withCircles ha hb hab) S' S')
include hcr hfar hwQ hcK hK₀ hside hW hadm hS hS' hcompat hPP hQQ

/-- **A birth.**  Corresponding closed sets are partners towards the diagram with the two new
crossings. -/
theorem hasSelectedPartners_of_birth (hpair : HasHatPairUnits (withCircles ha hc hac) p p')
    (hsq : HasHatSquareZero (withCircles ha hc hac))
    (hsq' : HasHatSquareZero (withCircles ha hb hab))
    (hmaps : HasHatTriangleMaps ha hb hc hab hac θ (IsTranslateBy a T)) :
    HasSelectedPartners (withCircles ha hc hac) (withCircles ha hb hab) S S' := by
  classical
  obtain ⟨E, par, par', e, hx, hx', hxT, hm, hm', hpts, hwc, hwc₀, hinj⟩ :=
    exists_birthAngles hcr hfar hW
  have := (withCircles ha hb hab).finite_generator
  have hfinY := (withCircles ha hc hac).finite_generator
  set e' := (Equiv.sumCongr (Equiv.Set.univ _) (Equiv.refl _)).trans
    (e.trans (Equiv.Set.univ _).symm) with he'
  have : Finite E := Finite.of_injective (fun m => e (.inr (.inl m)))
    fun m m' h => Sum.inl_injective (Sum.inr_injective (e.injective h))
  have haf := (withCircles ha hb hab).isCurveFamily_lower
  have hbf := (withCircles ha hb hab).isCurveFamily_upper
  have hcf := (withCircles ha hc hac).isCurveFamily_upper
  obtain ⟨A, A', hmap⟩ := hmaps
  refine hasSelectedPartners_of_pairs hPP hQQ A A' fun o' => ?_
  obtain ⟨o, hmap⟩ := hmap o'
  refine ⟨o, fun Good Good' hG hG' => ?_⟩
  obtain ⟨J, J', hJ, hJ', ⟨hgJ, hsJ, hdJ⟩, ⟨hgJ', -, hdJ'⟩, hnJ, -, F, hFsupp, hcomm, hunit⟩ :=
    hmap _ _ (holdsForGenericPath_orbitSigns_square hsq A hG)
      (holdsForGenericPath_orbitSigns_square hsq' A' hG') _ (fun _ => True) (hpair A)
      (Eventually.of_forall fun _ => trivial)
  obtain ⟨F', hcomm', hsame, hsub, hiso⟩ := exists_hatTruncation o o' hcomm hS hS'
  refine ⟨J, J', hgJ, hgJ', hiso ?_⟩
  exact bijective_homology_of_finger haf hbf hcf hfar hwQ hcK hadm hK₀ hside e'
    (pX := fun x => x.1.1) (pY := fun y => y.1.1)
    (par := fun i => par (Sum.map (·.1) id i)) (par' := fun i => par' (Sum.map (·.1) id i))
    (by rintro (x | m); exacts [hx x.1, hm m]) (by rintro (x | m); exacts [hx' x.1, hm' m])
    (fun i => hwc _) (fun i => hwc₀ _)
    (fun i j h => (Sum.map_injective.2 ⟨Subtype.val_injective, injective_id⟩) (hinj _ _ h))
    (hdJ' o') (hdJ o) hcomm'
    (fun x => by
      have ht : IsTranslateBy a T x.1.1 (e (.inl x.1)).1 :=
        ⟨_, fun k => ⟨_, rfl⟩, hx x.1, hxT x.1⟩
      rw [hsame x (e' (.inl x)) (hcompat x.1 (e (.inl x.1)) ht)]
      exact hunit x _ ht)
    (fun m => by
      obtain ⟨R, h₁, h₂⟩ := hpts m
      exact hnJ hsJ o _ _ R h₁ h₂)
    (fun x y h => ⟨θ, hFsupp x y (hsub x y h)⟩)
    fun y y' h => by
      obtain ⟨φ, f, hf, hfw, hnn⟩ := exists_domain_of_hatSigned_ne_zero A hJ o h
      exact ⟨φ, f, hf, hfw, fun v hv => hnn v fun hv' =>
        hv'.elim (fun h' => hv.1.2 (Or.inl h')) hv.2⟩

/-- **A death.**  Corresponding closed sets are partners towards the diagram without the two new
crossings. -/
theorem hasSelectedPartners_of_death (hpair : HasHatPairUnits (withCircles ha hc hac) p p')
    (hsq : HasHatSquareZero (withCircles ha hc hac))
    (hmaps : HasHatTriangleMaps ha hc hb hac hab θ fun x v => IsTranslateBy a T v x) :
    HasSelectedPartners (withCircles ha hb hab) (withCircles ha hc hac) S' S := by
  classical
  obtain ⟨E, par, par', e, hx, hx', hxT, hm, hm', hpts, hwc, hwc₀, hinj⟩ :=
    exists_birthAngles hcr hfar hW
  have := (withCircles ha hb hab).finite_generator
  have hfinY := (withCircles ha hc hac).finite_generator
  set e' := (Equiv.sumCongr (Equiv.Set.univ _) (Equiv.refl _)).trans
    (e.trans (Equiv.Set.univ _).symm) with he'
  have : Finite E := Finite.of_injective (fun m => e (.inr (.inl m)))
    fun m m' h => Sum.inl_injective (Sum.inr_injective (e.injective h))
  have haf := (withCircles ha hb hab).isCurveFamily_lower
  have hbf := (withCircles ha hb hab).isCurveFamily_upper
  have hcf := (withCircles ha hc hac).isCurveFamily_upper
  obtain ⟨A, A', hmap⟩ := hmaps
  refine hasSelectedPartners_of_pairs hQQ hPP A A' fun o' => ?_
  obtain ⟨o, hmap⟩ := hmap o'
  refine ⟨o, fun Good Good' hG hG' => ?_⟩
  obtain ⟨J, J', hJ, hJ', hgJ, ⟨hgJ', hsJ', hdJ'⟩, -, hnJ', F, hFsupp, hcomm, hunit⟩ :=
    hmap _ _ hG (holdsForGenericPath_orbitSigns_square hsq A' hG')
      (fun _ => True) _ (Eventually.of_forall fun _ => trivial) (hpair A')
  obtain ⟨F', hcomm', hsame, hsub, hiso⟩ := exists_hatTruncation o o' hcomm hS' hS
  refine ⟨J, J', hgJ, hgJ', hiso ?_⟩
  have hoff : (univ \ (circleSet a ∪ circleSet b)) \ circleSet c =
      (univ \ (circleSet a ∪ circleSet c)) \ circleSet b := by
    ext u
    simp only [Set.mem_sdiff, mem_univ, true_and, mem_union]
    tauto
  exact bijective_homology_of_finger_death haf hbf hcf hfar hwQ hcK hadm hK₀ hside e'
    (pX := fun x => x.1.1) (pY := fun y => y.1.1)
    (par := Sum.elim (fun x => par' (.inl x.1)) fun m => par (.inr m))
    (par' := Sum.elim (fun x => par (.inl x.1)) fun m => par' (.inr m))
    (by rintro (x | m); exacts [hx' x.1, hm m]) (by rintro (x | m); exacts [hx x.1, hm' m])
    (by rintro (x | m) q hq; exacts [(hwc (.inl x.1) q hq).symm, hwc (.inr m) q hq])
    (by rintro (x | m); exacts [(hwc₀ (.inl x.1)).symm, hwc₀ (.inr m)])
    (fun i j hij => Sum.map_injective.2 ⟨Subtype.val_injective, injective_id⟩
      (hinj (Sum.map (·.1) id i) (Sum.map (·.1) id j) fun q hq => by
        rcases i with x | m <;> rcases j with x' | m' <;>
          simpa only [Sum.map_inl, Sum.map_inr, id_eq, Sum.elim_inl, Sum.elim_inr, hwc _ q hq]
            using hij q hq))
    (hdJ' o') hcomm'
    (fun x => by
      have ht : IsTranslateBy a T x.1.1 (e (.inl x.1)).1 :=
        ⟨_, fun k => ⟨_, rfl⟩, hx x.1, hxT x.1⟩
      rw [hsame (e' (.inl x)) x (hcompat x.1 (e (.inl x.1)) ht).symm]
      exact hunit _ x ht)
    (fun m => by
      obtain ⟨R, h₁, h₂⟩ := hpts m
      exact hnJ' hsJ' o' _ _ R h₁ h₂)
    (fun y x h => by
      obtain ⟨f, hdom, hfw, hnn⟩ := hFsupp y x (hsub y x h)
      exact ⟨θ, f, hdom, hfw, fun v hv => hnn v (hoff ▸ hv)⟩)
    fun y y' h => by
      obtain ⟨φ, f, hf, hfw, hnn⟩ := exists_domain_of_hatSigned_ne_zero A' hJ' o' h
      exact ⟨φ, f, hf, hfw, fun v hv => hnn v fun hv' =>
        hv'.elim (fun h' => hv.1.2 (Or.inl h')) hv.2⟩

end FarFloer.Sutured

end
