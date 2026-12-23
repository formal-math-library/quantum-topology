/-
A component of the colour of two strands and its parallel after a handle slide.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.BoxCoupon
import Canon.Lemmas.FurtherNotions.KirbyCable.BoxedLines
import Canon.Lemmas.FurtherNotions.KirbyCable.CouponCubes
import Canon.Lemmas.FurtherNotions.KirbyCable.ExistsLongBoxes
import Canon.Lemmas.FurtherNotions.KirbyCable.FootCoupon
import Canon.Lemmas.FurtherNotions.KirbyCable.OutsideCubes
import Canon.Lemmas.FurtherNotions.KirbyRoute.Shape
import Canon.Lemmas.FurtherNotions.KirbyRoute.Shown

/-!
# A component of the colour of two strands after a handle slide

After a handle slide the component over which the other one slides has a parallel.  The two strands
are read as one component of the colour of two strands, and the value of the picture stays the same.

## Main results

* `FurtherNotions.KirbyCable.exists_cabled`: the picture with such a component.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.exists_cabled`: the same in terms of
  the picture before the slide.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Skein
open FurtherNotions.KirbyPlug FurtherNotions.CubeReplace FurtherNotions.RelativeHandlebody FurtherNotions.KirbySlide
open FurtherNotions.KirbySlide (boxed)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbyCable

attribute [local instance] KirbyValue.rightRigidCategory

variable {s t N : ℕ} {V : OneHandlebody s t} (S : V.StraightSlide)
  (u : AttachingMap → Bool → Arrow (KirbyFeet N))

/-- **A component of colour two has the value of the component and its parallel.** -/
theorem exists_cabled (hup : ∀ φ ∈ V.region.feet, IsUpright φ)
    (hu : V.IsColouring S.radii S.after (KirbyPlug.strands 1) u) {D' : FeetDiagram N s t}
    (hD' : D'.figure = slidFigure S u (Arrow.mk (Enlargement.incl turnBack))) :
    ∃ D : FeetDiagram N s t, D.figure = cabledFigure S u (Arrow.mk (Enlargement.incl turnBack)) ∧
      closedVal D = closedVal D' := by
  classical
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_isCubes_couponCube S
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_isCabledCoupon_foot (N := N) S
  obtain ⟨δ₃, hδ₃, h₃⟩ := exists_outside_eq (N := N) S
  have hr : ∀ φ ∈ V.region.feet, ∃ r, ∀ e, IsUprightFoot φ e r := fun φ hφ => by
    obtain ⟨r, hr, h⟩ := hup φ hφ
    exact ⟨r, fun e => ⟨hr, h e⟩⟩
  choose! r hr using hr
  obtain ⟨a, b, κ, hκ, side, y, η, ε, Ψ, h, hab⟩ := exists_isLongBoxes S hup (r := fun φ _ => r φ)
    (fun φ hφ e => hr φ hφ e) (δ := min (1 / 2) (min δ₁ (min δ₂ δ₃))) (by positivity)
  have hkl : ∀ φ e, φ ∈ V.region.feet → ∃ k l,
      IsFootProfile (V.legSide φ) (S.radii φ e) (a φ e) (b φ e) k l := fun φ e hφ => by
    obtain ⟨h4, h5, h6⟩ := hab φ hφ e
    have h7 := ((OneHandlebody.isCut_cutRadius (V := V) fun _ _ => S.radius_mem).mem φ hφ e).1
    exact exists_isFootProfile _ (one_half_pos.trans h7) h4 h5
      (by linarith [min_le_left (1 / 2 : ℝ) (min δ₁ (min δ₂ δ₃))])
  choose! k l hkl using hkl
  have hs : ∀ δ, min δ₁ (min δ₂ δ₃) ≤ δ → IsSmallShells S (fun φ _ => r φ) a b k l δ :=
    fun δ hδ => ⟨fun φ hφ e => hr φ hφ e, fun φ hφ e => hkl φ e hφ, fun φ hφ e => (hab φ hφ e).2.1,
      fun φ hφ e => (hab φ hφ e).2.2.trans_le
        (add_le_add_right ((min_le_right _ _).trans hδ) _)⟩
  have hs₁ := hs _ (min_le_left _ _)
  have hs₂ := hs _ ((min_le_right _ _).trans (min_le_left _ _))
  have hs₃ := hs _ ((min_le_right _ _).trans (min_le_right _ _))
  have : Finite V.region.feet := V.region.isFeet.finite
  have : Finite (FootIndex V) := .of_injective
    (fun x : FootIndex V => ((⟨x.1.1, x.2⟩ : V.region.feet), x.1.2)) fun x y h => by
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2)
  let cube : κ × Bool → Option (FootIndex V) := fun x => Sum.elim
    (fun x => if h : x.1 ∈ V.region.feet then some ⟨x, h⟩ else none) (fun _ => none) (side x)
  let up : CouponSide → Bool → Bool := Sum.elim (fun x e => xor e (V.legSide x.1)) fun _ _ => true
  have hcube : ∀ i, ∃ (X Y : Boundary (KirbyFeet N)) (hX : X.IsCentred) (hY : Y.IsCentred)
      (E F : Diagram X Y), MeetsIn D'.figure (couponCube S (fun φ _ => r φ) k l i) E.figure ∧
      (∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => couponCube S (fun φ _ => r φ) k l i
        (F.plaque c q)) q (0, 1)).2.2) ∧
      E.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hX hY =
        F.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hX hY ∧
      F.figure.map (couponCube S (fun φ _ => r φ) k l i) = outside (⋃ k, Ψ k '' Icc 0 1)
        (inside (couponCube S (fun φ _ => r φ) k l i '' Icc 0 1)
          (cabledFigure S u (Arrow.mk (Enlargement.incl turnBack)))) ⊔
        ⨆ x ∈ cube ⁻¹' {i}, (armEnd N x.2 (up (side x) x.2)).map (Ψ x.1) := by
    have key : ∀ {i} {v : κ × Bool → Bool} {J : Set (κ × Bool)}, (∀ x, x ∈ J ↔ cube x = i) →
        (∀ x ∈ J, v x = up (side x) x.2) → ⨆ x ∈ J, (armEnd N x.2 (v x)).map (Ψ x.1) =
          ⨆ x ∈ cube ⁻¹' {i}, (armEnd N x.2 (up (side x) x.2)).map (Ψ x.1) := by
      rintro i v J hJ hv
      obtain rfl : J = cube ⁻¹' {i} := Set.ext hJ
      exact iSup_congr fun x => iSup_congr fun hx => by rw [hv x hx]
    rintro (_ | ⟨⟨φ, e⟩, hφ⟩)
    · obtain ⟨X, Y, hX, hY, E, F, hE, hF, hv, hFF⟩ := IsLongBoxes.isCabledCoupon_box S u h
      refine ⟨X, Y, hX, hY, E, F, hD' ▸ hE, hF, hv, hFF.trans (congrArg _ (key ?_ ?_))⟩
      · intro x
        have h4 := h.mem_feet x
        cases h5 : side x with
        | inl z => simp [cube, h5, h4 z.1 z.2 h5]
        | inr z => simp [cube, h5]
      · rintro x ⟨z, hz⟩
        simp [up, ← hz]
    · obtain ⟨X, Y, hX, hY, E, F, hE, hF, hv, hFF⟩ := h₂ _ a b k l hs₂ h u hu φ hφ e
      refine ⟨X, Y, hX, hY, E, F, hD' ▸ hE, hF, hv, hFF.trans (congrArg _ (key ?_ ?_))⟩
      · intro x
        have h4 := h.mem_feet x
        cases h5 : side x with
        | inl z => simp [cube, h5, h4 z.1 z.2 h5]
        | inr z => simp [cube, h5]
      · intro x (hx : side x = _)
        simp [up, hx]
  choose X Y hX hY E F hE hF hEF hFF using hcube
  obtain ⟨D, hD, hv⟩ := exists_presentedVal_eq_of_cabled (isCentred_footBoundary _ s)
    (isCentred_footBoundary _ t) (D := cabledFigure S u (Arrow.mk (Enlargement.incl turnBack)))
    (h₁ _ a b k l hs₁) hX hY E F hE hF hEF h.isCubes cube (fun k e => up (side (k, e)) e) hFF
    (fun k => IsLongBoxes.meetsIn S u _ h k) (hD' ▸ h₃ _ a b k l hs₃ h u _)
  exact ⟨D, hD, by rw [closedVal, closedVal, hv]⟩

end FurtherNotions.KirbyCable

namespace FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

open FurtherNotions.KirbyRoute FurtherNotions.KirbyCable

attribute [local instance] KirbyValue.rightRigidCategory

variable {s t N : ℕ} {V : OneHandlebody s t} (S : V.StraightSlide)

/-- **After a handle slide the second component and its parallel have the value of one component of
the colour of two strands.** -/
theorem exists_cabled (hup : ∀ φ ∈ V.handles, IsUpright φ) {ι : Fin N → AttachingMap}
    {u u' : AttachingMap → Bool → Arrow (KirbyFeet N)}
    (hu' : V.IsPlugged (cutRadius fun _ => S.radius) (slideBands S slidCurves) ι u')
    {D' : FeetDiagram N s t} (hD' : D'.figure =
      boxed (toCube V.height ∘ slidePoint S.centre S.scale) true (KirbyPlug.strands 1)
        (boxArrow _ true) (V.picture (cutRadius fun _ => S.radius) (slideBands S slidCurves)
          (KirbyPlug.strands 1) u')) :
    ∃ D : FeetDiagram N s t, shape D.figure =
        shape (boxed (toCube V.height ∘ slidePoint S.centre S.scale) false (KirbyPlug.strands 1)
          (boxArrow (KirbyPlug.handles KirbyValue.isRibbon_twist kirbyRings N) false)
          (V.picture (cutRadius fun _ => S.radius) (slideBands S slideCurves) (KirbyPlug.strands 1)
            u)) ∧
      (∀ z ∈ D.figure.1,
        (z.1 ∈ V.coreSet (slideBands S slideCurves) (Fin.natAdd S.count 1) →
          z.2.2.2 = KirbyPlug.strands 2) ∧
        (z.1 ∉ V.coreSet (slideBands S slideCurves) (Fin.natAdd S.count 1) →
          z.2.2.2 = KirbyPlug.strands 1)) ∧
      D.figure.2 = D'.figure.2 ∧ closedVal D = closedVal D' := by
  obtain ⟨D, hD, e⟩ := KirbyCable.exists_cabled S u' (V.isUpright_of_mem_feet hup)
    hu'.isColouring hD'
  refine ⟨D, ?_, ?_, ?_, e⟩
  · rw [hD]
    refine Prod.ext (Set.ext fun x => ⟨?_, ?_⟩) ?_
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · refine image_insert_eq.trans (Eq.trans ?_ image_insert_eq.symm)
      refine congrArg (insert _) (Set.ext fun x => ⟨?_, ?_⟩)
      all_goals
        rintro ⟨_, ⟨φ, hφ, e, rfl⟩, rfl⟩
        exact ⟨_, ⟨φ, hφ, e, rfl⟩, rfl⟩
  · rw [hD]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨fun h => by rw [if_pos h], fun h => by rw [if_neg h]⟩
  · rw [hD, hD']
    rfl

end FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

end
