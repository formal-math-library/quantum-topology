/-
Over the Gaussian integers the complex of a diagram without crossings detects signs and circles.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CircleMorphisms
import Canon.Lemmas.ClarkMorrisonWalker.EntryHomotopy
import Canon.Lemmas.ClarkMorrisonWalker.FaithfulScalars
import Canon.Lemmas.ClarkMorrisonWalker.FreeSphere
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.Tight

/-!
# Complexes of diagrams without crossings

The complex of a diagram without crossings is one object in degree zero, so homotopic maps between
two such complexes are equal.  Over the Gaussian integers at `ω = i` morphisms from nothing to `k`
circles are free of rank `2 ^ k`: the identity of the circles is not its negative, and it does not
factor through fewer circles.

## Main results

* `ClarkMorrisonWalker.comp_eq_zero_of_discs`: a circle that is born and dies gives zero.
* `ClarkMorrisonWalker.eq_of_homotopy`: homotopic maps are equal.
* `ClarkMorrisonWalker.isEmpty_homotopy_neg`: no equivalence is homotopic to its negative.
* `ClarkMorrisonWalker.loops_eq`: equivalent complexes have equally many circles.
-/

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan CategoryTheory Sum

section objects

variable {S T : DisorientedSmoothing} [Finite S.Circle] [IsEmpty S.Source] [IsEmpty S.Sink]

/-- Over the Gaussian integers twice the identity of circles without marks is not zero. -/
theorem two_smul_id_ne_zero :
    (2 : GaussianInt) • 𝟙 (DisCob.of S : DisCob GaussianInt gaussianI) ≠ 0 := by
  classical
  intro h
  let _ : Fintype S.Circle := Fintype.ofFinite _
  refine absurd (Fintype.linearIndependent_iff.1 (DisCob.linearIndependent_cups (S := S)
    fun c => (DisCob.smul_id_empty_eq_zero_iff c).1) (fun _ => 2) ?_ fun _ => true) (by decide)
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [← Category.comp_id (DisCob.ofSurface _), ← Linear.comp_smul, h, Limits.comp_zero]

variable [Finite T.Circle] [IsEmpty T.Source] [IsEmpty T.Sink]

/-- The identity of circles does not factor through fewer circles. -/
theorem natCard_circle_le_of_retract {f : (DisCob.of S : DisCob GaussianInt gaussianI) ⟶ DisCob.of T}
    {g : DisCob.of T ⟶ DisCob.of S} (h : f ≫ g = 𝟙 _) :
    Nat.card S.Circle ≤ Nat.card T.Circle := by
  classical
  let _ : Fintype S.Circle := Fintype.ofFinite _
  let _ : Fintype T.Circle := Fintype.ofFinite _
  let b := DisCob.cupsBasis S fun c => (DisCob.smul_id_empty_eq_zero_iff c).1
  let b' := DisCob.cupsBasis T fun c => (DisCob.smul_id_empty_eq_zero_iff c).1
  have := Module.Finite.of_basis b
  have := Module.Finite.of_basis b'
  have key := LinearMap.finrank_le_finrank_of_injective
    (f := Linear.rightComp GaussianInt (DisCob.of DisorientedSmoothing.empty) f)
    (Function.LeftInverse.injective (g := (· ≫ g)) fun x => by
      show (x ≫ f) ≫ g = x
      rw [Category.assoc, h, Category.comp_id])
  rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis b', Fintype.card_fun,
    Fintype.card_fun, Fintype.card_bool] at key
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact (Nat.pow_le_pow_iff_right one_lt_two).1 key

end objects

/-- **The sphere is zero**: two discs on one circle compose to zero. -/
theorem comp_eq_zero_of_discs {R : Type} [CommRing R] {ω : Rˣ} {S T U : DisorientedSmoothing}
    [Finite S.Circle] [Finite U.Circle] [IsEmpty S.Sink] [IsEmpty U.Source]
    {f : DisorientedSurface S T} {g : DisorientedSurface T U}
    [Subsingleton f.Region] [Subsingleton g.Region] (C : T.Circle) (hf : f.eulerChar = 1)
    (hg : g.eulerChar = 1) (hf₀ : ∀ r, f.dots r = 0) (hg₀ : ∀ r, g.dots r = 0) :
    (DisCob.ofSurface f : (DisCob.of S : DisCob R ω) ⟶ _) ≫ DisCob.ofSurface g = 0 := by
  let M := f.comp g
  let r₀ : M.Region := Quot.mk _ (inl (f.regionOf (inr (inl C))))
  have hr : ∀ r, r = r₀ := fun r => Quot.inductionOn r (by
    rintro (r | r)
    · exact congrArg (fun r => Quot.mk _ (inl r)) (Subsingleton.elim _ _)
    · exact (Quot.sound (.inl ⟨C, rfl, congrArg inr (Subsingleton.elim _ _)⟩)).symm)
  have h : M.euler r₀ = 2 := by
    have h := DisorientedSurface.eulerChar_comp f g
    rw [hf, hg, DisorientedSurface.eulerChar, finsum_eq_single _ r₀ fun r h => absurd (hr r) h,
      DisorientedSurface.natCard_entry, Nat.card_of_isEmpty, Nat.card_of_isEmpty] at h
    exact (sub_zero _).symm.trans h
  refine (DisCob.ofCobordism_comp _ _).trans (ofSurface_eq_zero_of_sphere M r₀ (fun p hp => ?_) h
    (DisorientedSurface.dots_comp hf₀ hg₀ r₀))
  have : Finite (M.BoundaryCurve r₀) := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
  have : Nonempty (M.BoundaryCurve r₀) := ⟨Quot.mk _ ⟨p, hp⟩⟩
  obtain ⟨k, hk⟩ := M.exists_genus r₀
  exact absurd (h.symm.trans hk) (by
    have : 0 < Nat.card (BoundaryCurveOf M.seamOf M.regionOf r₀) :=
      Nat.card_pos (α := M.BoundaryCurve r₀)
    omega)

variable {X Y : OrientedTangleDiagram []}

/-- States of a diagram without crossings have height zero. -/
theorem stateHeight_eq_zero (hX : X.numCrossings = 0) (s : X.toCode.1.State) :
    X.toCode.1.stateHeight X.toCode.2 s = 0 :=
  Finset.sum_eq_zero fun c _ => (Fin.cast hX c).elim0

/-- **Between diagrams without crossings homotopic chain maps are equal.** -/
theorem eq_of_homotopy {R : Type} [CommRing R] {ω : Rˣ} (hX : X.numCrossings = 0)
    (hY : Y.numCrossings = 0) {φ ψ : recordComplex R ω X ⟶ recordComplex R ω Y}
    (H : Homotopy φ ψ) : φ = ψ := by
  ext i : 1
  have hk := H.comm i
  rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1)] at hk
  have h1 : (recordComplex R ω X).d i (i + 1) = 0 :=
    funext fun s => funext fun t => absurd
      ((stateHeight_eq_zero hX t.1).symm.trans t.2) (by
        have := (stateHeight_eq_zero hX s.1).symm.trans s.2
        omega)
  have h2 : (recordComplex R ω Y).d (i - 1) i = 0 :=
    funext fun s => funext fun t => absurd
      ((stateHeight_eq_zero hY t.1).symm.trans t.2) (by
        have := (stateHeight_eq_zero hY s.1).symm.trans s.2
        omega)
  rwa [h1, h2, Limits.zero_comp, Limits.comp_zero, zero_add, zero_add] at hk

/-- The state of a diagram without crossings has no marks. -/
theorem isEmpty_marks (hX : X.numCrossings = 0) (s : X.toCode.1.State) :
    IsEmpty (X.toCode.1.disorientedSmoothing X.toCode.2 s).Source ∧
      IsEmpty (X.toCode.1.disorientedSmoothing X.toCode.2 s).Sink :=
  ⟨⟨fun x => (Fin.cast hX x.1).elim0⟩, ⟨fun x => (Fin.cast hX x.1).elim0⟩⟩

/-- The identity of a diagram without crossings is not its negative. -/
theorem id_ne_neg (hX : X.numCrossings = 0) :
    𝟙 (recordComplex GaussianInt gaussianI X) ≠ -𝟙 _ := fun h => by
  let s : X.toCode.1.State := fun c => (Fin.cast hX c).elim0
  obtain ⟨_, _⟩ := isEmpty_marks hX s
  refine two_smul_id_ne_zero (S := X.toCode.1.disorientedSmoothing X.toCode.2 s) ?_
  have hs := chainEntry_id_self (R := GaussianInt) (ω := gaussianI) s
  have hn : chainEntry (-𝟙 (recordComplex GaussianInt gaussianI X)) s s = -𝟙 _ :=
    (chainEntry_eq_f _ ⟨s, rfl⟩ ⟨s, rfl⟩).trans
      (congrArg Neg.neg ((chainEntry_eq_f _ ⟨s, rfl⟩ ⟨s, rfl⟩).symm.trans hs))
  rw [← h, hs] at hn
  rw [two_smul]
  exact eq_neg_iff_add_eq_zero.1 hn

/-- **A homotopy equivalence from a diagram without crossings is not homotopic to its negative**,
over the Gaussian integers at `ω = i`, nor is its inverse. -/
theorem isEmpty_homotopy_neg (hX : X.numCrossings = 0)
    {C : CochainComplex (Mat_ (DisCob GaussianInt gaussianI)) ℤ}
    (e : HomotopyEquiv (recordComplex GaussianInt gaussianI X) C) :
    IsEmpty (Homotopy e.hom (-e.hom)) ∧ IsEmpty (Homotopy e.inv (-e.inv)) := by
  have key : ∀ φ : recordComplex GaussianInt gaussianI X ⟶ recordComplex GaussianInt gaussianI X,
      Homotopy φ (𝟙 _) → Homotopy φ (-φ) → False := fun φ H K => id_ne_neg hX (by
    have h := eq_of_homotopy hX hX K
    rwa [eq_of_homotopy hX hX H] at h)
  exact ⟨⟨fun H => key _ e.homotopyHomInvId ((H.compRight e.inv).trans
      (Homotopy.ofEq (Preadditive.neg_comp _ _)))⟩,
    ⟨fun H => key _ e.homotopyHomInvId ((H.compLeft e.hom).trans
      (Homotopy.ofEq (Preadditive.comp_neg _ _)))⟩⟩

/-- The circles of a diagram without crossings are its components. -/
theorem natCard_circle (hX : X.numCrossings = 0) (s : X.toCode.1.State) :
    Nat.card (X.toCode.1.disorientedSmoothing X.toCode.2 s).Circle = X.arcs.loops := by
  refine (Nat.card_eq_of_bijective (fun l => (⟨X.toCode.1.loopCircle s l, fun d _ =>
    X.toCode.1.dartCircle_ne_loopCircle s d l⟩ : X.toCode.1.UnmarkedCircle X.toCode.2 s))
    ⟨fun l l' h => Sum.inr_injective (congrArg Subtype.val h), fun C => ?_⟩).symm.trans
    (Nat.card_fin _)
  rcases X.toCode.1.exists_eq_dartCircle_or_eq_loopCircle s C.1 with ⟨y, -⟩ | ⟨l, hl⟩
  exacts [(Fin.cast hX y.1).elim0, ⟨l, Subtype.ext hl.symm⟩]

/-- **Equivalent complexes of diagrams without crossings have equally many circles.** -/
theorem loops_eq (hX : X.numCrossings = 0) (hY : Y.numCrossings = 0)
    (e : HomotopyEquiv (recordComplex GaussianInt gaussianI X)
      (recordComplex GaussianInt gaussianI Y)) : X.arcs.loops = Y.arcs.loops := by
  have key : ∀ {X Y : OrientedTangleDiagram []} (_ : X.numCrossings = 0) (_ : Y.numCrossings = 0)
      (_ : HomotopyEquiv (recordComplex GaussianInt gaussianI X)
        (recordComplex GaussianInt gaussianI Y)), X.arcs.loops ≤ Y.arcs.loops := by
    intro X Y hX hY e
    let s : X.toCode.1.State := fun c => (Fin.cast hX c).elim0
    let t : Y.toCode.1.State := fun c => (Fin.cast hY c).elim0
    obtain ⟨_, _⟩ := isEmpty_marks hX s
    obtain ⟨_, _⟩ := isEmpty_marks hY t
    rw [← natCard_circle hX s, ← natCard_circle hY t]
    refine natCard_circle_le_of_retract (f := chainEntry e.hom s t) (g := chainEntry e.inv t s) ?_
    refine Eq.trans ?_ ((congrArg (chainEntry · s s)
      (eq_of_homotopy hX hX e.homotopyHomInvId)).trans (chainEntry_id_self s))
    refine (Eq.trans ?_ (chainEntry_comp_eq_sum e.hom e.inv s s).symm)
    exact (Fintype.sum_eq_single (f := fun v => chainEntry e.hom s v ≫ chainEntry e.inv v s) t
      fun b hb => absurd (funext fun c => (Fin.cast hY c).elim0) hb).symm
  exact le_antisymm (key hX hY e) (key hY hX e.symm)

end ClarkMorrisonWalker
