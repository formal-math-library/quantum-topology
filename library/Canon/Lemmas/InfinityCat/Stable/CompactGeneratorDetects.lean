import Canon.InfinityCat.CompactGenerator
import Canon.Lemmas.InfinityCat.HomotopyOfTStructure
import Canon.Lemmas.InfinityCat.Stable.OrthogonalClosure
import Canon.Lemmas.InfinityCat.Stable.OrthogonalDetects

/-!
# Compact generators detect zero objects

In a stable infinity-category with triangulated homotopy category, an object that receives only
zero maps from the shifts of a compact generator is zero: the objects without maps to such an
object and its shifts form a class closed under colimits and fibres that contains the generator.

See more: Lurie, *Higher algebra*, Section 1.4.4.

## Main results

* `InfinityCat.isZero_of_generators`: the statement for a set of generators.
* `InfinityCat.isZero_of_isCompactGenerator`: for a compact generator.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory InfinityFoundations

namespace InfinityCat

variable {C : SSet.{u}} [HasShift (hoFunctor.obj C) ℤ] [HasZeroObject (hoFunctor.obj C)]
  [Preadditive (hoFunctor.obj C)] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
  [Pretriangulated (hoFunctor.obj C)]
  {φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))}

/-- A pullback square with a zero corner gives a distinguished triangle on the other corners. -/
theorem exists_distTriang_of_isPullbackSquare (hC : IsStableCategory C)
    (hd : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    {a b z y : C _⦋0⦌} {f'' : Edge a z} {g : Edge z y} {g'' : Edge a b} {f : Edge b y}
    {h : Edge a y} (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h)
    (hz : IsZeroVertex C z) (hp : IsPullbackSquare τ₁ τ₂) :
    ∃ (p : hoObj a ⟶ hoObj b) (q : hoObj b ⟶ hoObj y) (r : hoObj y ⟶ (hoObj a)⟦(1 : ℤ)⟧),
      Triangle.mk p q r ∈ distTriang (hoFunctor.obj C) := by
  have := hC.quasicategory
  obtain ⟨w, h₁, h₂⟩ := exists_square_map τ₁ τ₂
  obtain ⟨hb, hv, hiff⟩ := NerveSquare.isPushoutSquare_congr
    (τ₁ := (unitSquareTriangle 0 1).map w) (τ₂ := (unitSquareTriangle 1 0).map w) h₁ h₂
  have ha : w.app _ (unitSquareVertex 0 0) = a :=
    ((unitSquareEdge 0 0 1 0).map w).src_eq.symm.trans ((congrArg (C.δ 1)
      (((unitSquareTriangle 1 0).map w).d₂.symm.trans
        ((congrArg (C.δ 2) h₂).trans τ₂.d₂))).trans g''.src_eq)
  have hy : w.app _ (unitSquareVertex 1 1) = y :=
    ((unitSquareEdge 1 0 1 1).map w).tgt_eq.symm.trans ((congrArg (C.δ 0)
      (((unitSquareTriangle 1 0).map w).d₀.symm.trans
        ((congrArg (C.δ 0) h₂).trans τ₂.d₀))).trans f.tgt_eq)
  subst ha hb hy
  obtain ⟨p, q, r, hT⟩ := exists_distTriang_of_isCoexactTriangle hd hC (F := diagramVertex w) (by
    unfold IsCoexactTriangle squareCorner
    rw [homOfVertex_diagramVertex_eq]
    exact ⟨hv.symm ▸ hz, hiff.2 ((hC.pullback_iff_pushout τ₁ τ₂ hz).1 hp)⟩)
  have e : ∀ i j : Fin 2,
      hoObj (squareCorner C (diagramVertex w) i j) = hoObj (w.app _ (unitSquareVertex i j)) :=
    fun i j => by rw [squareCorner, homOfVertex_diagramVertex_eq]
  exact ⟨_, _, _, distinguished_of_iso_objects hT (eqToIso (e 0 0)) (eqToIso (e 1 0))
    (eqToIso (e 1 1))⟩

/-- **Generators detect zero objects.**  If every class that contains `G` and is closed under small
colimits and fibres is everything, an object with no nonzero map from a shift of a member of `G`
is zero. -/
theorem isZero_of_generators (hC : IsStableCategory C)
    (hd : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    {G : Set (C _⦋0⦌)}
    (hgen : ∀ P : C _⦋0⦌ → Prop, (∀ x ∈ G, P x) →
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C)
        (c : (SSet.coconeSpace p) _⦋0⦌),
          (∀ v : K _⦋0⦌, P (p.app _ v)) → SSet.IsColimitCocone c → P (SSet.coconeApex c)) →
      (∀ (a b z y : C _⦋0⦌) (f'' : Edge a z) (g : Edge z y) (g'' : Edge a b) (f : Edge b y)
        (h : Edge a y) (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
          SSet.IsZeroVertex C z → SSet.IsPullbackSquare τ₁ τ₂ → P b → P y → P a) →
      ∀ y, P y)
    {X : hoFunctor.obj C}
    (hX : ∀ x ∈ G, ∀ (n : ℤ) (g : (hoObj x)⟦n⟧ ⟶ X), g = 0) : IsZero X := by
  let N : Set (C _⦋0⦌) :=
    {y | ∀ x ∈ G, ∀ (n : ℤ) (g : (hoObj x)⟦n⟧ ⟶ hoObj y), g = 0}
  have hN : ∀ y ∈ N, ∀ v, IsSuspension C v y → v ∈ N := fun y hy v h x hx n g => by
    obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension φ h
    refine (shiftFunctor _ (1 : ℤ)).map_injective ?_
    rw [Functor.map_zero, ← cancel_mono e.hom, zero_comp,
      ← cancel_epi ((shiftFunctorAdd' _ n 1 (n + 1) rfl).hom.app (hoObj x)), comp_zero]
    exact hy x hx (n + 1) _
  have hN' : ∀ y ∈ N, ((hoObj y)⟦(1 : ℤ)⟧).as.as ∈ N := fun y hy x hx n => by
    suffices ∀ g : (hoObj x)⟦n⟧ ⟶ (hoObj y)⟦(1 : ℤ)⟧, g = 0 from this
    intro g
    refine (shiftFunctor _ (-1 : ℤ)).map_injective ?_
    rw [Functor.map_zero, ← cancel_mono (shiftShiftNeg (hoObj y) (1 : ℤ)).hom, zero_comp]
    refine (cancel_epi ((shiftFunctorAdd' _ n (-1) (n + -1) rfl).hom.app (hoObj x))).1 ?_
    exact (hy x hx (n + -1) _).trans comp_zero.symm
  let P : Set (C _⦋0⦌) := {v | ∀ y ∈ N, Subsingleton (hoObj v ⟶ hoObj y)}
  have hPx : ∀ x ∈ G, x ∈ P := fun x hx y hy => subsingleton_of_forall_eq 0 fun g => by
    rw [← cancel_epi ((shiftFunctorZero (hoFunctor.obj C) ℤ).hom.app (hoObj x)), comp_zero]
    exact hy x hx 0 _
  have hP := hgen (· ∈ P) hPx (isClosedUnderSmallColimits_leftOrthogonal hC hN
    fun y => exists_isSuspension_to hC y) fun a b z y _ _ _ _ _ τ₁ τ₂ hz hp hb hy => by
      obtain ⟨p, q, r, hT⟩ := exists_distTriang_of_isPullbackSquare hC hd τ₁ τ₂ hz hp
      refine fun y' hy' => subsingleton_of_forall_eq 0 fun f => ?_
      have h₀ : (Triangle.mk p q r).invRotate.mor₁ ≫ f = 0 := by
        suffices ∀ g : (hoObj y)⟦(-1 : ℤ)⟧ ⟶ hoObj y', g = 0 from this _
        intro g
        refine (shiftFunctor _ (1 : ℤ)).map_injective ?_
        rw [Functor.map_zero, ← cancel_epi (shiftNegShift (hoObj y) (1 : ℤ)).inv]
        exact @Subsingleton.elim _ (hy _ (hN' y' hy')) _ _
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) f h₀
      exact hg.trans ((congrArg _ (@Subsingleton.elim _ (hb y' hy') g 0)).trans comp_zero)
  rw [IsZero.iff_id_eq_zero]
  exact @Subsingleton.elim _ (hP X.as.as X.as.as fun x hx n g => hX x hx n g) _ _

/-- **Compact generators detect zero objects.** -/
theorem isZero_of_isCompactGenerator (hC : IsStableCategory C)
    (hd : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    {x : C _⦋0⦌} (hx : IsCompactGenerator.{w} x) {X : hoFunctor.obj C}
    (hX : ∀ (n : ℤ) (g : (hoObj x)⟦n⟧ ⟶ X), g = 0) : IsZero X :=
  isZero_of_generators hC hd (G := {x}) (fun P hP hcol hfib => hx.2 P (hP x rfl) hcol hfib)
    fun _ h => h ▸ hX

end InfinityCat
