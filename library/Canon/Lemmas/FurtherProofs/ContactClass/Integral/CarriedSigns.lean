/-
Orientations carried by a diffeomorphism along a path of almost complex structures.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport
import Canon.Lemmas.FloerApplications.Signs.PathCongr
import Canon.Lemmas.FloerApplications.Signs.Transport.Extension
import Canon.Lemmas.FloerApplications.Sutured.OrientationPullback
import Canon.Lemmas.FloerAnalysis.GLUB.StripDisk
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Transported
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SectionMaps
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FrameConjugation
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DomainsGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SignRatio
import Canon.Lemmas.HeegaardFloer.NearlySymmetricTransport

/-!
# Carried signs

A diffeomorphism carries the representatives of classes of discs, with their operators.  So it
carries the signs of a system of orientations to those of another one, after transport along a path
of almost complex structures.  Such correspondences can be inverted and composed, and they carry the
orientations in the sense of `FarFloer.ContactIndependence.CarriesOrientation`.

## Main definitions

* `FurtherProofs.ContactClass.CarriesSigns Φ L J' o o'`: the signs of `o` go to those of `o'`.

## Main results

* `FurtherProofs.ContactClass.CarriesSigns.symm`,
  `FurtherProofs.ContactClass.CarriesSigns.trans`: these correspondences form a groupoid.
* `FurtherProofs.ContactClass.CarriesSigns.carriesOrientation`: the orientations are carried.
-/

open scoped Manifold ContDiff
open Set SingularInstanton HeegaardFloer HeegaardFloer.Conjugation HeegaardFloer.ModuliTransport
  FloerAnalysis FloerAnalysis.Orientation FarFloer.ContactIndependence
open FarFloer.Sutured (pushRep classImage intersectionImage isOver_pushRep operator_pushRep
  pushRep_pushRep_symm)

noncomputable section

namespace FurtherProofs.ContactClass

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- Representatives with one map lie over one class. -/
theorem class_eq_of_map_eq {x y : X} {φ φ' : WhitneyClass Tα Tβ x y} {r r' : StripRep d X}
    (hr : r.IsOver φ) (hr' : r'.IsOver φ') (h : ∀ p ∈ strip, r'.map p = r.map p) : φ' = φ := by
  obtain ⟨⟨u, hu, rfl, hru⟩, -⟩ := hr
  obtain ⟨⟨v, hv, rfl, hrv⟩, -⟩ := hr'
  obtain rfl : v = u := GLUB.eq_of_stripForm_eq hv hu fun p hp => by
    rw [← diskExtension_stripPoint_eq, ← diskExtension_stripPoint_eq, ← hrv p hp, ← hru p hp,
      h p hp]
  rfl

section Reframe

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y} {e : Fin d ↪ Fin d} {r r' : StripRep d X} {b : StripBorder d}

/-- **The order of the coordinates** of a frame does not change the signs. -/
theorem sign_extendBorder (o : CoherentOrientation 𝒥 Tα Tβ) (hJ : J ∈ 𝒥)
    (hac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ) (hr' : r'.IsOver φ)
    (hm : ∀ p ∈ strip, r'.map p = r.map p)
    (hfr : ∀ p ∈ strip, ∀ v, r'.frame p (extendCoord e v) = r.frame p v)
    (hsp : ∀ ξ ∈ stripSections d, r'.operator J (extendCoord e ∘ ξ) =
      extendCoord e ∘ r.operator J ξ)
    (hb : (extendBorder e b).IsFraming (r'.operator J) (stripSections d) (stripTargets d)
      (stripForms d)) :
    b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) ∧
      o.sign φ J r' (extendBorder e b) = o.sign φ J r b := by
  have he : Function.Surjective e := Finite.injective_iff_surjective.1 e.injective
  have hres : ∀ w : Fin d → ℂ, extendCoord e (restrictCoord e w) = w := fun w => funext fun j => by
    obtain ⟨i, rfl⟩ := he j
    exact e.injective.extend_apply _ _ _
  have hex : ∀ v : Fin d → ℂ, restrictCoord e (extendCoord e v) = v := fun v => funext fun i =>
    e.injective.extend_apply _ _ _
  set G := frameChange r r' 0
  set H := frameChange r' r 0
  have hG : ∀ p ∈ strip, ∀ v, G p v = extendCoord e v := fun p hp v => by
    show r'.coframe p (r.frame (p.1, p.2 - 0) v) = _
    rw [sub_zero, Prod.mk.eta, ← hfr p hp v]
    exact DFunLike.congr_fun (hr'.2.1 p hp).2 _
  have hH : ∀ p ∈ strip, ∀ w, H p w = restrictCoord e w := fun p hp w => by
    show r.coframe p (r'.frame (p.1, p.2 - 0) w) = _
    rw [sub_zero, Prod.mk.eta, ← hres w, hfr p hp, hres w]
    exact DFunLike.congr_fun (hr.2.1 p hp).2 _
  have hm' : ∀ p ∈ strip, r.map p = r'.map p := fun p hp => (hm p hp).symm
  have hGb : HasBoundedDeriv G strip := hasBoundedDeriv_frameChange (c := 0)
    (isSmoothlyOver_of_isOver hr) (isSmoothlyOver_of_isOver hr') fun p hp => by
      simpa using hm p hp
  have hHb : HasBoundedDeriv H strip := hasBoundedDeriv_frameChange (c := 0)
    (isSmoothlyOver_of_isOver hr') (isSmoothlyOver_of_isOver hr) fun p hp => by
      simpa using hm' p hp
  have h0 : extendCoord e (0 : Fin d → ℂ) = 0 :=
    (congrArg (extendCoord e) (show (0 : Fin d → ℂ) = restrictCoord e 0 from rfl)).trans (hres 0)
  have hGξ : ∀ ξ : ℝ × ℝ → Fin d → ℂ, (∀ p ∉ strip, ξ p = 0) →
      fieldMul G ξ = extendCoord e ∘ ξ := fun ξ hξ => funext fun p => by
    show G p (ξ p) = extendCoord e (ξ p)
    by_cases hp : p ∈ strip
    · rw [hG p hp]
    · rw [hξ p hp, map_zero, h0]
  have hrefr : ∀ r₁ r₂ : StripRep d X, ∀ ξ, r₁.reframe r₂ 0 ξ = fieldMul (frameChange r₁ r₂ 0) ξ :=
    fun r₁ r₂ ξ => funext fun p => by
      simp [StripRep.reframe, fieldMul, frameChange, sub_zero]
  have hop : ∀ ξ ∈ stripSections d,
      r'.operator J (fieldMul G ξ) = fieldMul G (r.operator J ξ) := fun ξ hξ => by
    rw [hGξ ξ hξ.1.1, hGξ (r.operator J ξ) fun p hp => by simp [StripRep.operator, hp]]
    exact hsp ξ hξ
  have hreal : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → ∀ v, v ∈ realVectors d →
      G p v ∈ realVectors d ∧ H p v ∈ realVectors d := fun p hp he v hv =>
    ⟨frameChange_mem_realVectors hr' hr hm hp he hv,
      frameChange_mem_realVectors hr hr' hm' hp he hv⟩
  -- the framing of the changed operator gives one of the first
  let C := fieldChange hGb hHb (fun p hp v => ⟨frameChange_frameChange hr' hr hp v,
    frameChange_frameChange hr hr' hp v⟩) hreal
  obtain ⟨hA₀, hB₀⟩ := hasUniformDerivBounds_coefficients hr' hac
  have hint : C.Intertwines (r'.operator J) (r.operator J) :=
    ⟨isLinearMap_operator r' J, fun u hu => by
      rw [operator_eq_fieldOperator]
      exact fieldOperator_mem_targets hA₀ hB₀ ⟨u, hu⟩,
    fun u hu => by
      show _ = fieldMul H (r'.operator J (fieldMul G u))
      rw [hop u hu]
      funext p
      by_cases hp : p ∈ strip
      · exact (frameChange_frameChange hr' hr hp _).symm
      · show r.operator J u p = H p (G p (r.operator J u p))
        simp [StripRep.operator, hp]⟩
  obtain ⟨m, n, ψ, Q, M⟩ := b
  have hψ : ∀ j, ∀ p ∉ strip, ψ j p = 0 := fun j p hp => by
    have h1 := (hb.1 j).1 p hp
    rw [← hex (ψ j p), show extendCoord e (ψ j p) = 0 from h1]
    rfl
  have hQ : ∀ i, ∃ (p : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ), p ∈ strip ∧
      ∀ u, Q u i = ℓ (extendCoord e (u p)) := fun i => by
    obtain ⟨p, ℓ, hp, h⟩ := hb.2.1 i
    refine ⟨p, ℓ, hp, fun u => ?_⟩
    have h1 := congrFun h (extendCoord e ∘ u)
    show Q u i = ℓ ((extendCoord e ∘ u) p)
    rw [← h1]
    show Q u i = Q (restrictCoord e ∘ (extendCoord e ∘ u)) i
    rw [show restrictCoord e ∘ (extendCoord e ∘ u) = u from funext fun q => hex _]
  have hback : (extendBorder e ⟨m, n, ψ, Q, M⟩).transport C.out C.back =
      (⟨m, n, ψ, Q, M⟩ : StripBorder d) := by
    have h1 : (fun j => fieldMul H (extendCoord e ∘ ψ j)) = ψ := by
      funext j p
      show H p (extendCoord e (ψ j p)) = ψ j p
      by_cases hp : p ∈ strip
      · rw [hH p hp, hex]
      · rw [hψ j p hp, h0, map_zero]
    have h2 : (fun u => Q (restrictCoord e ∘ fieldMul G u)) = Q := by
      funext u i
      obtain ⟨p, ℓ, hp, h⟩ := hQ i
      rw [h, h]
      show ℓ (extendCoord e (restrictCoord e (G p (u p)))) = _
      rw [hG p hp, hex]
    show (⟨m, n, fun j => fieldMul H (extendCoord e ∘ ψ j),
      fun u => Q (restrictCoord e ∘ fieldMul G u), M⟩ : StripBorder d) = _
    rw [h1, h2]
  have hb₀ : Border.IsFraming (⟨m, n, ψ, Q, M⟩ : StripBorder d) (r.operator J) (stripSections d)
      (stripTargets d) (stripForms d) := hback ▸ C.isFraming hint hb
  have hout : Border.transport (r.reframe r' 0) (r'.reframe r (-0))
      (⟨m, n, ψ, Q, M⟩ : StripBorder d) = extendBorder e ⟨m, n, ψ, Q, M⟩ := by
    have h1 : (fun j => r.reframe r' 0 (ψ j)) = fun j => extendCoord e ∘ ψ j :=
      funext fun j => (hrefr r r' _).trans (hGξ _ (hψ j))
    have h2 : (fun u => Q (r'.reframe r (-0) u)) = fun u => Q (restrictCoord e ∘ u) := by
      funext u i
      obtain ⟨p, ℓ, hp, h⟩ := hQ i
      rw [h, h, neg_zero, hrefr]
      show ℓ (extendCoord e (H p (u p))) = _
      rw [hH p hp]
      rfl
    show (⟨m, n, fun j => r.reframe r' 0 (ψ j), fun u => Q (r'.reframe r (-0) u), M⟩ :
      StripBorder d) = _
    rw [h1, h2]
    rfl
  have hs := o.sign_reframe φ J r (r', 0) _ hJ hr hr' (fun p hp => by simpa using hm p hp)
    (fun ξ hξ p _ => by
      show r'.operator J (r.reframe r' 0 ξ) p = r.reframe r' 0 (r.operator J ξ) p
      rw [hrefr, hrefr, hop ξ hξ]) hb₀
  rw [hout] at hs
  exact ⟨hb₀, hs⟩

end Reframe

section Maps

variable {X' X'' : Type*} [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] [TopologicalSpace X''] [ChartedSpace (Fin d → ℂ) X'']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'']
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
  {Ψ : X' ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X''}

/-- The path of structures that the diffeomorphism `Φ` makes of `J`. -/
def carriedPath (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X')
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X' :=
  HeegaardFloer.NearlySymmetricTransport.transport Φ J

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- A diffeomorphism intertwines a path with the carried one. -/
theorem intertwines_carriedPath (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X')
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : Intertwines Φ J (carriedPath Φ J) :=
  HeegaardFloer.NearlySymmetricTransport.intertwines_transport Φ J

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The carried path is the only one that the diffeomorphism intertwines with the first one. -/
theorem carriedPath_eq {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'} (h : Intertwines Φ J J') :
    carriedPath Φ J = J' := by
  refine funext fun s => funext fun y => ContinuousLinearMap.ext fun w => ?_
  obtain ⟨x, rfl⟩ := Φ.surjective y
  obtain ⟨v, rfl⟩ := mfderiv_surjective Φ x w
  exact (intertwines_carriedPath Φ J s x v).symm.trans (h s x v)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X''] in
/-- Carrying representatives is functorial. -/
theorem pushRep_trans (r : StripRep d X) :
    pushRep (Φ.trans Ψ) r = pushRep Ψ (pushRep Φ r) := by
  have h1 : ∀ m, diffeoDeriv (Φ.trans Ψ) m = (diffeoDeriv Ψ (Φ m)).comp (diffeoDeriv Φ m) :=
    fun m => mfderiv_comp m (Ψ.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) m)
  have h2 : ∀ m, diffeoDeriv (Φ.trans Ψ).symm m =
      (diffeoDeriv Φ.symm (Ψ.symm m)).comp (diffeoDeriv Ψ.symm m) := fun m =>
    mfderiv_comp m (Φ.symm.mdifferentiable (by simp) _) (Ψ.symm.mdifferentiable (by simp) m)
  refine Prod.ext rfl (Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) rfl))
  · show (diffeoDeriv (Φ.trans Ψ) (r.map p)).comp (r.frame p) = _
    rw [h1]
    rfl
  · show (r.coframe p).comp (diffeoDeriv (Φ.trans Ψ).symm (Ψ (Φ (r.map p)))) = _
    rw [h2, Ψ.symm_apply_apply]
    rfl

variable {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')}
  {𝒥'' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'')} {Tα' Tβ' : Set X'} {Tα'' Tβ'' : Set X''}
  {o : CoherentOrientation 𝒥 Tα Tβ} {o' : CoherentOrientation 𝒥' Tα' Tβ'}
  {o'' : CoherentOrientation 𝒥'' Tα'' Tβ''} {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {L' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
  {J'' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X''}

/-- The diffeomorphism `Φ` carries the tori to the tori and the path `L 1` to `J'`, and it carries
the signs of `o` for the path `L 0`, transported along the paths `L τ`, to those of `o'`. -/
structure CarriesSigns (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X')
    (L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')
    (o : CoherentOrientation 𝒥 Tα Tβ) (o' : CoherentOrientation 𝒥' Tα' Tβ') : Prop where
  image_lower : Φ '' Tα = Tα'
  image_upper : Φ '' Tβ = Tβ'
  zero_mem : L 0 ∈ 𝒥
  mem : J' ∈ 𝒥'
  intertwines : Intertwines Φ (L 1) J'
  exists_sign ⦃x y : ↥(Tα ∩ Tβ)⦄ ⦃x' y' : ↥(Tα' ∩ Tβ')⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
    (φ' : WhitneyClass Tα' Tβ' (x' : X') y') (r : StripRep d X) (hr : r.IsOver φ)
    (hr' : (pushRep Φ r).IsOver φ') : ∃ (f b : StripBorder d) (σ : ℤ),
      f.IsFraming (r.operator (L 0)) (stripSections d) (stripTargets d) (stripForms d) ∧
      b.IsFraming (r.operator (L 1)) (stripSections d) (stripTargets d) (stripForms d) ∧
      TransportSign (fun τ => r.operator (L τ)) (stripSections d) (stripTargets d) (stripForms d)
        f b σ ∧ o'.sign φ' J' (pushRep Φ r) b = σ * o.sign φ (L 0) r f

/-- **Signs are carried along paths of the system**, if they are carried at the end. -/
theorem carriesSigns_of_end (hα : Φ '' Tα = Tα') (hβ : Φ '' Tβ = Tβ') (hT : HasTransports 𝒥 Tα Tβ)
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, L τ ∈ 𝒥) (hLc : ContinuousOn L (Icc 0 1)) (hJ' : J' ∈ 𝒥')
    (hi : Intertwines Φ (L 1) J')
    (hs : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ ⦃x' y' : ↥(Tα' ∩ Tβ')⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
      (φ' : WhitneyClass Tα' Tβ' (x' : X') y') (r : StripRep d X) (b : StripBorder d), r.IsOver φ →
      (pushRep Φ r).IsOver φ' →
      b.IsFraming (r.operator (L 1)) (stripSections d) (stripTargets d) (stripForms d) →
        o'.sign φ' J' (pushRep Φ r) b = o.sign φ (L 1) r b) : CarriesSigns Φ L J' o o' where
  image_lower := hα
  image_upper := hβ
  zero_mem := hL 0 (left_mem_Icc.2 zero_le_one)
  mem := hJ'
  intertwines := hi
  exists_sign x y x' y' φ φ' r hr hr' := by
    have hLr := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) => (⟨hL τ hτ, hr⟩ : L τ ∈ 𝒥 ∧ r.IsOver φ)
    obtain ⟨f, b, σ, hf, hb, hσ⟩ := hT φ L (fun _ => r) hLr hLc (isContinuousFamily_const hr)
    exact ⟨f, b, σ, hf, hb, hσ, (hs φ φ' r b hr hr' hb).trans (o.sign_transport φ L (fun _ => r) f b
      σ hLr hLc (isContinuousFamily_const hr) hf hb hσ)⟩

/-- **Signed counts agree** at two paths for which the diffeomorphism carries the signs. -/
theorem signedCount_eq_of_sign_eq (hα : Φ '' Tα = Tα') (hβ : Φ '' Tβ = Tβ')
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : J ∈ 𝒥) (hJ' : J' ∈ 𝒥') (hi : Intertwines Φ J J')
    {x y : ↥(Tα ∩ Tβ)}
    (hs : ∀ (φ : WhitneyClass Tα Tβ (x : X) y) (r : StripRep d X) (b : StripBorder d), r.IsOver φ →
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
        o'.sign (x := intersectionImage hα hβ x) (y := intersectionImage hα hβ y)
          (classImage hα hβ rfl rfl φ) J' (pushRep Φ r) b = o.sign φ J r b)
    {C : WhitneyClass Tα Tβ (x : X) y → Prop} {C' : WhitneyClass Tα' Tβ' (Φ x) (Φ y) → Prop}
    (hC : ∀ φ, C' (classImage hα hβ rfl rfl φ) ↔ C φ) :
    o'.signedCount J' (intersectionImage hα hβ x) (intersectionImage hα hβ y) C' =
      o.signedCount J x y C := by
  classical
  have hP : MapsTo (fun _ => J') {J} 𝒥' := fun _ _ => hJ'
  have hPi : ∀ K ∈ ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)), Intertwines Φ K J' := by
    rintro _ rfl
    exact hi
  refine (FarFloer.Sutured.signedCount_pullback hα hβ hP continuousOn_const hPi o' rfl hC).trans
    (finsum_congr fun φ => if_congr Iff.rfl (finsum_mem_congr rfl fun O _ => ?_) rfl)
  exact FarFloer.Signs.diskSign_eq_of_sign_eq (o := o)
    (o' := FarFloer.Sutured.pullbackOrientation hα hβ hP continuousOn_const hPi o') hJ rfl
    (fun r b hr hb => hs φ r b hr hb) O

/-- The signs are carried back by the inverse, along the reversed path. -/
theorem CarriesSigns.symm (h : CarriesSigns Φ L J' o o') :
    CarriesSigns Φ.symm (fun τ => carriedPath Φ (L (1 - τ))) (L 0) o' o where
  image_lower := FarFloer.Sutured.image_symm_eq h.image_lower
  image_upper := FarFloer.Sutured.image_symm_eq h.image_upper
  zero_mem := by
    rw [sub_zero, carriedPath_eq h.intertwines]
    exact h.mem
  mem := h.zero_mem
  intertwines := by
    rw [sub_self]
    exact (intertwines_carriedPath Φ (L 0)).symm
  exists_sign x' y' x y φ' φ r' hr' hr := by
    have e := pushRep_pushRep_symm (Φ := Φ) r'
    have hop : ∀ τ, r'.operator (carriedPath Φ (L (1 - τ))) =
        (pushRep Φ.symm r').operator (L (1 - τ)) := fun τ => by
        conv_lhs => rw [← e]
        exact operator_pushRep (intertwines_carriedPath Φ (L (1 - τ))) _
    obtain ⟨f, b, σ, hf, hb, hσ, hs⟩ := h.exists_sign φ φ' _ hr (e.symm ▸ hr')
    rw [e] at hs
    have hlin := fun t ht => (hσ.1 t ht).isLinearMap (U0 := sectionSubmodule d)
    refine ⟨b, f, σ, by rw [hop, sub_zero]; exact hb, by rw [hop, sub_self]; exact hf, ?_, ?_⟩
    · simp only [hop]
      exact TransportSign.reverse (U0 := sectionSubmodule d) (T0 := targetSubmodule d) hlin hσ
    · rw [sub_zero, carriedPath_eq h.intertwines, hs]
      rcases Int.isUnit_iff.1 (TransportSign.isUnit (U0 := sectionSubmodule d)
        (T0 := targetSubmodule d) hlin hσ hf hb) with hσ1 | hσ1 <;> simp [hσ1]

/-- First the paths `L`, then the paths that `Φ` carries to `L'`. -/
def joinedPath (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X')
    (L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (L' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')
    (τ : ℝ) : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X :=
  if τ ≤ 1 / 2 then L (2 * τ) else carriedPath Φ.symm (L' (2 * τ - 1))

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The joined path begins as the first one. -/
@[simp]
theorem joinedPath_zero : joinedPath Φ L L' 0 = L 0 := by
  rw [joinedPath, if_pos (by norm_num), mul_zero]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The joined path ends as the second one. -/
@[simp]
theorem joinedPath_one : joinedPath Φ L L' 1 = carriedPath Φ.symm (L' 1) := by
  rw [joinedPath, if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X''] in
/-- The two diffeomorphisms carry the end of the joined path to that of the second one. -/
theorem intertwines_joinedPath (h : Intertwines Ψ (L' 1) J'') :
    Intertwines (Φ.trans Ψ) (joinedPath Φ L L' 1) J'' := fun s m v => by
  have hc : ∀ w, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Φ.trans Ψ) m w =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Ψ (Φ m)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ m w) := fun w => DFunLike.congr_fun
    (mfderiv_comp m (Ψ.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) m)) w
  rw [joinedPath_one, hc, hc]
  have hi : Intertwines Φ (carriedPath Φ.symm (L' 1)) (L' 1) :=
    (intertwines_carriedPath Φ.symm (L' 1)).symm
  exact (congrArg _ (hi s m v)).trans (h s _ _)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- **Transport along a joined path** is that along both paths. -/
theorem transportSign_joinedPath (hi : Intertwines Φ (L 1) (L' 0)) {r : StripRep d X}
    {f g b : StripBorder d} {σ σ' : ℤ}
    (hg : g.IsFraming (r.operator (L 1)) (stripSections d) (stripTargets d) (stripForms d))
    (h : TransportSign (fun τ => r.operator (L τ)) (stripSections d) (stripTargets d) (stripForms d)
      f g σ)
    (h' : TransportSign (fun τ => (pushRep Φ r).operator (L' τ)) (stripSections d) (stripTargets d)
      (stripForms d) g b σ') :
    TransportSign (fun τ => r.operator (joinedPath Φ L L' τ)) (stripSections d) (stripTargets d)
      (stripForms d) f b (σ * σ') := by
  refine transportSign_congr (fun τ _ u _ => ?_) (TransportSign.trans (U0 := sectionSubmodule d)
    (T0 := targetSubmodule d) (D' := fun τ => (pushRep Φ r).operator (L' τ))
    ((h.1 1 (right_mem_Icc.2 zero_le_one)).isLinearMap (U0 := sectionSubmodule d))
    (operator_pushRep hi r) hg h h')
  rw [joinedPath]
  split_ifs
  · rfl
  · exact congrFun (operator_pushRep (intertwines_carriedPath Φ.symm (L' _)).symm r) u

/-- **Carried signs compose.** -/
theorem CarriesSigns.trans (h : CarriesSigns Φ L J' o o') (h' : CarriesSigns Ψ L' J'' o' o'')
    (hL : L' 0 = J') : CarriesSigns (Φ.trans Ψ) (joinedPath Φ L L') J'' o o'' where
  image_lower := (image_comp Ψ Φ Tα).trans (h.image_lower ▸ h'.image_lower)
  image_upper := (image_comp Ψ Φ Tβ).trans (h.image_upper ▸ h'.image_upper)
  zero_mem := by
    rw [joinedPath_zero]
    exact h.zero_mem
  mem := h'.mem
  intertwines := intertwines_joinedPath h'.intertwines
  exists_sign x y x'' y'' φ φ'' r hr hr'' := by
    rw [pushRep_trans] at hr'' ⊢
    let x' := intersectionImage h.image_lower h.image_upper x
    let y' := intersectionImage h.image_lower h.image_upper y
    let φ' : WhitneyClass Tα' Tβ' (x' : X') y' := classImage h.image_lower h.image_upper rfl rfl φ
    have hr' : (pushRep Φ r).IsOver φ' := isOver_pushRep h.image_lower h.image_upper rfl rfl hr
    obtain ⟨f, b, σ, hf, hb, hσ, hs⟩ := h.exists_sign φ φ' r hr hr'
    obtain ⟨f', b', σ', hf', hb', hσ', hs'⟩ := h'.exists_sign φ' φ'' _ hr' hr''
    have hop : ∀ τ, r.operator (carriedPath Φ.symm (L' τ)) = (pushRep Φ r).operator (L' τ) :=
      fun τ => (operator_pushRep (intertwines_carriedPath Φ.symm (L' τ)).symm r).symm
    have h1 : (pushRep Φ r).operator (L' 0) = r.operator (L 1) := by
      rw [hL, operator_pushRep h.intertwines]
    have hlin := (hσ.1 1 (right_mem_Icc.2 zero_le_one)).isLinearMap (U0 := sectionSubmodule d)
    have hσ₁ := transportSign_change_right (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
      hlin hb (h1 ▸ hf') hσ
    have hs₁ := o'.sign_mul_relSign φ' J' _ b f' h.mem hr' (by rwa [operator_pushRep h.intertwines])
      (by rwa [← hL])
    rw [operator_pushRep h.intertwines, hs] at hs₁
    refine ⟨f, b', σ * relSign (r.operator (L 1)) (stripSections d) (stripTargets d) (stripForms d)
      b f' * σ', by rwa [joinedPath_zero], by rwa [joinedPath_one, hop], ?_, ?_⟩
    · exact transportSign_joinedPath (hL ▸ h.intertwines) (h1 ▸ hf') hσ₁ hσ'
    · rw [joinedPath_zero, hs', hL, hs₁]
      ring

/-- Every framing computes the carried sign. -/
theorem CarriesSigns.sign_eq (h : CarriesSigns Φ L J' o o') {x y : ↥(Tα ∩ Tβ)}
    {x' y' : ↥(Tα' ∩ Tβ')}
    {φ : WhitneyClass Tα Tβ (x : X) y} {φ' : WhitneyClass Tα' Tβ' (x' : X') y'} {r : StripRep d X}
    (hr : r.IsOver φ) (hr' : (pushRep Φ r).IsOver φ') {f b : StripBorder d} {σ : ℤ}
    (hf : f.IsFraming (r.operator (L 0)) (stripSections d) (stripTargets d) (stripForms d))
    (hb : b.IsFraming (r.operator (L 1)) (stripSections d) (stripTargets d) (stripForms d))
    (hσ : TransportSign (fun τ => r.operator (L τ)) (stripSections d) (stripTargets d)
      (stripForms d) f b σ) : o'.sign φ' J' (pushRep Φ r) b = σ * o.sign φ (L 0) r f := by
  obtain ⟨f₀, b₀, σ₀, hf₀, hb₀, hσ₀, hs⟩ := h.exists_sign φ φ' r hr hr'
  have hlin := fun t ht => (hσ.1 t ht).isLinearMap (U0 := sectionSubmodule d)
  have hop := operator_pushRep h.intertwines r
  have h1 := o'.sign_mul_relSign φ' J' _ b₀ b h.mem hr' (by rwa [hop]) (by rwa [hop])
  have h2 := o.sign_mul_relSign φ (L 0) r f₀ f h.zero_mem hr hf₀ hf
  have h0 := hlin 0 (left_mem_Icc.2 zero_le_one)
  have h3 : σ = relSign (r.operator (L 0)) (stripSections d) (stripTargets d) (stripForms d) f f₀ *
      σ₀ * relSign (r.operator (L 1)) (stripSections d) (stripTargets d) (stripForms d) b₀ b :=
    hσ.eq_sign (transportSign_change_right (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
      (hlin 1 (right_mem_Icc.2 zero_le_one)) hb₀ hb (transportSign_change_left
        (U0 := sectionSubmodule d) (T0 := targetSubmodule d) h0 hf hf₀ hσ₀))
  have h4 : relSign (r.operator (L 0)) (stripSections d) (stripTargets d) (stripForms d) f f₀ *
      relSign (r.operator (L 0)) (stripSections d) (stripTargets d) (stripForms d) f₀ f = 1 :=
    (relSign_trans (U0 := sectionSubmodule d) (T0 := targetSubmodule d) h0 hf hf₀ hf).trans
      (relSign_self hf (sectionSubmodule d).zero_mem (targetSubmodule d).zero_mem h0.map_zero)
  rw [h1, h2, h3, hs, hop]
  linear_combination -(σ₀ * o.sign φ (L 0) r f₀ * relSign (r.operator (L 1)) (stripSections d)
    (stripTargets d) (stripForms d) b₀ b) * h4

/-- **The orientations are carried.** -/
theorem CarriesSigns.carriesOrientation (h : CarriesSigns Φ L J' o o')
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J') :
    CarriesOrientation univ Φ L J' o o' fun _ => 1 := by
  refine ⟨h.zero_mem, h.mem, fun x y x' y' hx hy φ φ' e r r' f b σ hr hr' him hsp hf hσ hb => ?_⟩
  have hr₁ : (pushRep Φ r).IsOver (classImage h.image_lower h.image_upper hx hy φ) :=
    isOver_pushRep h.image_lower h.image_upper hx hy hr
  obtain rfl := class_eq_of_map_eq hr₁ hr' fun p hp => (him p hp).2.1
  have hop := operator_pushRep h.intertwines r
  obtain ⟨hb₁, hs⟩ := sign_extendBorder o' h.mem hJ' hr₁ hr' (fun p hp => (him p hp).2.1)
    (fun p hp v => (him p hp).2.2 v) (fun ξ hξ => by rw [hop]; exact hsp.1 ξ hξ) hb
  rw [hs, h.sign_eq hr hr₁ hf (by rwa [← hop]) hσ]
  simp

end Maps

end FurtherProofs.ContactClass

end
