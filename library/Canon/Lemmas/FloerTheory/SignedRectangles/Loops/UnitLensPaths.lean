/-
Lemmas only: paths whose lenses count units, and when their tops are cycles.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.LabelledLeibniz
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.TopTransfer

/-!
# Paths with units at the lenses

A path of a pair of the auxiliary quadruple whose lenses to flips count units is a signed lens
path as soon as no arrow leaves a tuple of upper crossings without the basepoint; modulo two it
always is one.  On a pair with one such tuple that happens when the tuple is, with a unit, the
product of two cycles at one label (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Section 9.1, with signs).

## Main definitions

* `FloerTheory.SignedRectangles.IsUnitLensPath`: units at the lenses.

## Main results

* `FloerTheory.SignedRectangles.IsUnitLensPath.isSignedLensPath_of_rows`: from cycles at the tops.
* `FloerTheory.SignedRectangles.IsUnitLensPath.isSignedLensPath_mod_two`: modulo two.
* `FloerTheory.SignedRectangles.IsUnitLensPath.row_eq_zero_of_triangle`: the top of a product.
* `FloerTheory.SignedRectangles.IsSignedLensPath.map`: along homomorphisms of rings.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable
open FloerAnalysis.Degeneration (Gen Disc)
open FloerAnalysis.Weighted (Triangle)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.SignedRectangles

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} (F : TriangleFrame S t) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hε8 : ε < 1 / 8)
  (hr : ε ≤ F.radius) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
  {Λ : Type*} [CommRing Λ] {R : Type*} [CommRing R]

/-- A path of two families with a table in which every lens to a flip has a unit as signed
count. -/
def IsUnitLensPath (U : Λ) (a b : Fin 4) (hab : a ≠ b)
    {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (sg : ∀ y x, Disc (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) J y x → R) : Prop :=
  ∃ T : RegionTable (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)
      (F.auxMarked ε a b) (Fin t × Bool) ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' a b)),
    F.IsAuxTable T ∧
      IsLensPair (D := (F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab) T Sum.inl
        (auxValues t U) (F.auxPoints ε) (auxBaseIndex t) J ∧
      ∀ (y x : ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab).Generator) i s,
        IsFlip T Sum.inl y.1 x.1 i →
        IsUnit (lensSign (D := (F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab) T sg
          y x (i, s))

variable {F hε hε' hε8 hr hS hconn}

omit [RiemannSurface S] [Nonempty S] in
/-- A tuple without lower crossings takes the upper one in every band. -/
theorem exists_eq_auxTuple_upper {a b : Fin 4}
    {T : RegionTable (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)
      (F.auxMarked ε a b) (Fin t × Bool) ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' a b))}
    (hT : F.IsAuxTable T) (hd : IsCurveFamily (F.auxFamilies hε hε' a))
    {x : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)}
    (h0 : lowerCount T Sum.inl x.1 = 0) :
    ∃ p : ↥(F.auxMeets hε hε' a b), x.1 = F.auxTuple ε a b (fun _ => true) p := by
  obtain ⟨s, p, hx⟩ := hT.exists_eq_auxTuple hd x.2
  rw [hx, hT.lowerCount_auxTuple, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  exact ⟨p, hx.trans (congrArg (fun s => F.auxTuple ε a b s p)
    (funext fun i => Bool.eq_true_of_not_eq_false (h0 (Finset.mem_univ i))))⟩

omit [RiemannSurface S] [Nonempty S] in
/-- **Every band of a tuple of upper crossings has a flip.** -/
theorem exists_flip_of_upper {a b : Fin 4}
    {T : RegionTable (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)
      (F.auxMarked ε a b) (Fin t × Bool) ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' a b))}
    (hT : F.IsAuxTable T) (hd : IsCurveFamily (F.auxFamilies hε hε' a))
    {x : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)}
    (h0 : lowerCount T Sum.inl x.1 = 0) (i : Fin t) :
    ∃ y : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b), IsFlip T Sum.inl x.1 y.1 i := by
  classical
  obtain ⟨p, hp⟩ := exists_eq_auxTuple_upper hT hd h0
  refine ⟨⟨_, F.auxTuple_mem hε hε' (update (fun _ => true) i false) p.2⟩, fun c => ?_⟩
  rw [hp, hT.count_auxTuple, hT.count_auxTuple]
  rcases c with ⟨l, u⟩ | q
  · simp only [Sum.elim_inl, Sum.inl.injEq, Prod.mk.injEq]
    by_cases hl : l = i
    · subst hl
      cases u <;> simp
    · simp [hl]
  · simp

variable {U : Λ} {a b : Fin 4} {hab : a ≠ b}
  {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {sg : ∀ y x, Disc (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) J y x → R}

/-- **A signed lens path along a homomorphism of rings.** -/
theorem IsSignedLensPath.map (h : IsSignedLensPath F hε hε' hε8 hr hS hconn U a b hab sg)
    {R' : Type*} [CommRing R'] (φ : R →+* R') :
    IsSignedLensPath F hε hε' hε8 hr hS hconn U a b hab fun y x d => φ (sg y x d) := by
  obtain ⟨T, hT, hl, hunit, hcancel⟩ := h
  refine ⟨T, hT, hl, fun y x i s hf => ?_, fun top y i h0 hf => ?_⟩
  · exact Eq.subst (motive := IsUnit) (map_lensSign hl φ s hf) ((hunit y x i s hf).map φ)
  · exact (congrArg₂ (· + ·) (map_lensSign hl φ true hf) (map_lensSign hl φ false hf)).symm.trans
      ((map_add φ _ _).symm.trans ((congrArg φ (hcancel top y i h0 hf)).trans φ.map_zero))

namespace IsUnitLensPath

variable (h : IsUnitLensPath F hε hε' hε8 hr hS hconn U a b hab sg)
include h

/-- It is such a path without the signs. -/
theorem isAuxLensPath : F.IsAuxLensPath hε hε' hε8 hr hS hconn U a b hab J :=
  h.imp fun _ hT => ⟨hT.1, hT.2.1⟩

/-- **Cycles at the tops make it a signed lens path.** -/
theorem isSignedLensPath_of_rows
    (hrow : ∀ p ∈ F.auxMeets hε hε' a b,
      ∀ top : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b),
      top.1 = F.auxTuple ε a b (fun _ => true) p → ∀ y,
        levelCount (sg top y) (fun d m => IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a)
          (range ∘ F.auxFamilies hε hε' b) (F.auxPoints ε (auxBaseIndex t)) d.1.1 m) 0 = 0) :
    IsSignedLensPath F hε hε' hε8 hr hS hconn U a b hab sg := by
  have hd := F.isCurveFamily_auxFamilies hε hε' (by linarith) hr a
  obtain ⟨T, hT, hl, hunit⟩ := h
  refine ⟨T, hT, hl, hunit, fun top y i h0 hflip => ?_⟩
  obtain ⟨p, hp⟩ := exists_eq_auxTuple_upper hT hd (x := top) h0
  exact lensSign_add_eq_zero hl hflip (hrow p p.2 top hp y)

/-- **Modulo two it is a signed lens path.** -/
theorem isSignedLensPath_mod_two (φ : R →+* ZMod 2) :
    IsSignedLensPath F hε hε' hε8 hr hS hconn U a b hab fun y x d => φ (sg y x d) := by
  obtain ⟨T, hT, hl, hunit⟩ := h
  have hone : ∀ z : ZMod 2, IsUnit z → z = 1 := fun z hz => by
    have := hz.ne_zero
    revert z
    decide
  refine ⟨T, hT, hl, fun y x i s hf => ?_, fun top y i _ hf => ?_⟩
  · exact Eq.subst (motive := IsUnit) (map_lensSign hl φ s hf) ((hunit y x i s hf).map φ)
  · refine (congrArg₂ (· + ·) ((map_lensSign hl φ true hf).symm.trans
      (hone _ ((hunit top y i true hf).map φ))) ((map_lensSign hl φ false hf).symm.trans
        (hone _ ((hunit top y i false hf).map φ)))).trans ?_
    decide

variable {c : Fin 4} {hac : a ≠ c} {hbc : b ≠ c}
  {Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {sB : ∀ y y', Disc (F.auxFamilies hε hε' b) (F.auxFamilies hε hε' c) Jbc y y' → R}
  {sC : ∀ v v', Disc (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' c) Jac v v' → R}
  {sN : ∀ x y v, Triangle (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)
    (F.auxFamilies hε hε' c) K x y v → R}
  {κ : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) → R}

open scoped Classical in
/-- **The top of a product of two cycles is a cycle** without the basepoint where it has a unit
at one label and is the only tuple of upper crossings of its pair. -/
theorem row_eq_zero_of_triangle (hB : IsUnitLensPath F hε hε' hε8 hr hS hconn U b c hbc sB)
    (hC : IsUnitLensPath F hε hε' hε8 hr hS hconn U a c hac sC) (habl : a < b) (hbcl : b < c)
    (h02 : ¬(a = 0 ∧ c = 2))
    (hlA : DiscLevelled (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) (F.auxPoints ε)
      (auxBaseIndex t) J)
    (hlB : DiscLevelled (F.auxFamilies hε hε' b) (F.auxFamilies hε hε' c) (F.auxPoints ε)
      (auxBaseIndex t) Jbc)
    (hlC : DiscLevelled (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' c) (F.auxPoints ε)
      (auxBaseIndex t) Jac)
    (hlN : TriangleLevelled (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)
      (F.auxFamilies hε hε' c) (F.auxPoints ε) (auxBaseIndex t) K)
    {x : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)}
    {y : Gen (F.auxFamilies hε hε' b) (F.auxFamilies hε hε' c)}
    (hzA : ∀ x', levelCount (sg x x') (fun d m => IsClassMultiplicity
      (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)
      (F.auxPoints ε (auxBaseIndex t)) d.1.1 m) 0 = 0)
    (hzB : ∀ y', levelCount (sB y y') (fun d m => IsClassMultiplicity
      (range ∘ F.auxFamilies hε hε' b) (range ∘ F.auxFamilies hε hε' c)
      (F.auxPoints ε (auxBaseIndex t)) d.1.1 m) 0 = 0)
    (hsum : ∀ v ψ, Finite {d // MinusTriangle.glue (range ∘ F.auxFamilies hε hε' a)
        (range ∘ F.auxFamilies hε hε' b) (range ∘ F.auxFamilies hε hε' c) J Jbc Jac K x y v d = ψ} →
      ∑ᶠ d : {d // MinusTriangle.glue (range ∘ F.auxFamilies hε hε' a)
        (range ∘ F.auxFamilies hε hε' b) (range ∘ F.auxFamilies hε hε' c) J Jbc Jac K x y v d = ψ},
          FarFloer.Signs.configurationSign sg sB sC sN κ x y v d.1 = 0)
    {p : S} (hp : p ∈ F.auxMeets hε hε' a c)
    {top : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' c)}
    (htop : top.1 = F.auxTuple ε a c (fun _ => true) p) {e : ℤ × ℤ}
    (hu : IsUnit ((labelledLevels (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)
      (F.auxFamilies hε hε' c) (F.auxPoints ε) (auxBaseIndex t) sN (auxSteps t) x y top 0).coeff e))
    (v : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' c)) :
    levelCount (sC top v) (fun d m => IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a)
      (range ∘ F.auxFamilies hε hε' c) (F.auxPoints ε (auxBaseIndex t)) d.1.1 m) 0 = 0 := by
  have hε4 : ε < 1 / 4 := by linarith
  have hd := F.isCurveFamily_auxFamilies hε hε' (by linarith) hr a
  have : Finite (Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)) :=
    ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab).finite_generator
  have : Finite (Gen (F.auxFamilies hε hε' b) (F.auxFamilies hε hε' c)) :=
    ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair b c hbc).finite_generator
  have : Finite (Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' c)) :=
    ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair a c hac).finite_generator
  have key := convolve_discs_labelledLevels (α := F.auxFamilies hε hε' a)
    (β := F.auxFamilies hε hε' b) (γ := F.auxFamilies hε hε' c)
    (sA := sg) (sB := sB) (sC := sC) (sN := sN) (κ := κ)
    (fun i k => ⟨auxPoints_notMem_range hε8 hr i a k, auxPoints_notMem_range hε8 hr i b k,
      auxPoints_notMem_range hε8 hr i c k⟩) hlA hlB hlC hlN (v := v) 0 (hsum v) (auxSteps t)
    (fun x' => h.isAuxLensPath.label_eq_zero habl x x')
    (fun y' => hB.isAuxLensPath.label_eq_zero hbcl y y')
    (fun v' => hC.isAuxLensPath.label_eq_zero (habl.trans hbcl) v' v) e
  simp only [convolve_zero, hzA, hzB, zero_mul, finsum_zero, mul_zero, add_zero] at key
  by_contra hne
  obtain ⟨T, hT, hl, -⟩ := hC
  have h0 : lowerCount T Sum.inl top.1 = 0 := htop ▸ lowerCount_auxTuple_upper hT ⟨p, hp⟩
  obtain ⟨i, hi⟩ := exists_flip_of_levelCount_ne_zero hl (y := top) (x := v) hne
  rw [finsum_eq_single _ top fun v' hv' => ?_] at key
  · exact hne (hu.mul_right_eq_zero.1 key.symm)
  · rw [mul_eq_zero_of_right]
    by_contra hne'
    obtain ⟨j, hj⟩ := exists_flip_of_levelCount_ne_zero hl (y := v') (x := v) hne'
    have hi' := hi.lowerCount_eq hl.injective
    have hj' := hj.lowerCount_eq hl.injective
    exact hv' (Subtype.ext (hT.eq_of_lowerCount_eq_zero hε4 hr (habl.trans hbcl) hd v'.2 top.2
      ((Nat.succ.inj (hj'.symm.trans hi')).trans h0) h0 fun ha hc => absurd ⟨ha, hc⟩ h02))

end IsUnitLensPath

end FloerTheory.SignedRectangles

end
