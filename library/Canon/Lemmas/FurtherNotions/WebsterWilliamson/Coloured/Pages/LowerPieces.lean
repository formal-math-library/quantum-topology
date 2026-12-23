import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.DegreeMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.GradedClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.LevelPieces
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.LevelLifts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.StrandsMaps

/-!
# The maps of the letters between the pieces of the weight filtration

For given levels of the letters of a coloured diagram, the maps from the regular sheaf to the
constant sheaf on the closed substack where the first columns of the square blocks vanish are the
classes of the web for the levels. Let one level grow by one. If the inverse image of a class is a
combination of powers of the Chern class of the next column, with classes for the new levels as
coefficients, then the map between the cohomology of the webs takes it to the last coefficient.

## Main definition

* `FurtherNotions.WebsterWilliamson.levelEquiv c I s b`: the maps are the classes of the web.

## Main results

* `FurtherNotions.WebsterWilliamson.levelEquiv_regularShiftEnd`: the classes commute with the Frobenius
  map.
* `FurtherNotions.WebsterWilliamson.lower_levelEquiv`: the map for a level that grows.
-/

open CategoryTheory WebsterWilliamson QuotientStack _root_.StatementNotions.WebsterWilliamson
open scoped DirectSum

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

section Overlap

variable {k : Type} [Field k] {R S T : QuotientStack k} {U : OpenPart S} {U' : OpenPart T}

/-- The restriction of a map to open substacks, followed by an inclusion. -/
theorem comp_inclusion_comp_restrict (φ : Map S T)
    (h : ∀ (A : Type) [CommRing A] [Algebra k A], ∀ x ∈ U.1 A, φ.onPoints x ∈ U'.1 A)
    (ψ : Map T R) : (ψ.comp U'.inclusion).comp (φ.restrict h) = ψ.comp (φ.comp U.inclusion) :=
  rfl

/-- A map respects the inverse image of a closed substack, if a composite respects it. -/
theorem respectsClosed_of_comp {φ : Map T R} {θ : Map S T} {π : Map S R} (e : φ.comp θ = π)
    {V : OpenPart R} (h : π.RespectsClosed U V) : θ.RespectsClosed U (openPreimage φ V) := by
  subst e
  exact h

variable {N : ℕ} {V W W' : Web N} (m : W.Move W') {D D' : V.Vertex → Set (Fin N)}
  {h : V.flags.IsCut D} {h' : V.flags.IsCut D'} (g : h.web.Hom W) [Fintype V.Vertex]
  (φ : Map (V.flags.stack k) S)

/-- Maps from the overlap of two open cells factor through the first one. -/
theorem comp_inclusion_overlap :
    (φ.comp (h.entry k).openPart.inclusion).comp (m.overlap g k).inclusion =
      φ.comp (m.ofOverlap g k) :=
  rfl

/-- Maps from the overlap of two open cells factor through the second one. -/
theorem comp_toNextCell (hc : m.index ∉ D (m.cutPivot g).vertex)
    (hD : ∀ a i, i ∈ D' a ↔ i ∈ D a ∨ a = (m.cutPivot g).vertex ∧ i = m.index) :
    (φ.comp (h'.entry k).openPart.inclusion).comp (m.toNextCell h' g k hc hD) =
      φ.comp (m.ofOverlap g k) :=
  comp_inclusion_comp_restrict (U := m.overlap g k) (U' := (h'.entry k).openPart)
    (h.entry k).openPart.inclusion _ φ

end Overlap

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

section Composite

variable {O S T R : QuotientStack k} {φ : Map S T} {ψ : Map S R} {hφ : φ.IsSmooth}
  {hψ : ψ.IsSmooth} {U : OpenPart S} {V : OpenPart T} {h : φ.RespectsClosed U V} {s b : ℤ}
  {θ : Map O S} (hθ : θ.IsSmooth) {π : Map O T} (hπ : π.IsSmooth) {ρ : Map O R} (hρ : ρ.IsSmooth)
  (e : φ.comp θ = π) (e' : ψ.comp θ = ρ) {U' : OpenPart O} (hU' : θ.RespectsClosed U' U)
  (hV : π.RespectsClosed U' V)

include e' in
/-- The inverse image of the restriction of a class to a closed substack. -/
theorem pullClosed_restrict (y : regularShift F ℓ R s ⟶ constantTwist F ℓ R b) :
    pullClosed F ℓ s b @hθ hU' (classPull @hψ ((twistIso (constantIso F @hψ ℓ) b).hom ≫
      (toClosed F ℤ_[ℓ] U).app (constantTwist F ℓ S b)) y) =
        classPull @hρ ((twistIso (constantIso F @hρ ℓ) b).hom ≫
          (toClosed F ℤ_[ℓ] U').app (constantTwist F ℓ O b)) y := by
  refine classPull_classPull @hψ y @hθ @hρ e' ?_
  have h₁ := derivedPlusCompIso_comp_twistIso (map_constantIso_comp F ℓ @hψ @hθ @hρ e' b)
  have h₂ := comp_mapClosed @hθ hU' (twistIso (constantIso F @hθ ℓ) b).hom
  rw [Functor.map_comp, Category.assoc, h₂, ← Category.assoc, ← Category.assoc, h₁]

include hθ e e' hU' in
/-- If the inverse images of classes on a closed substack are restrictions of classes of another
quotient stack, then this remains true for smaller inverse images. -/
theorem pullClosed_eq_of_comp {z : regularShift F ℓ T s ⟶
      (closedPart F ℤ_[ℓ] V false).obj (constantTwist F ℓ T b)}
    {y : regularShift F ℓ R s ⟶ constantTwist F ℓ R b}
    (H : pullClosed F ℓ s b @hφ h z = classPull @hψ ((twistIso (constantIso F @hψ ℓ) b).hom ≫
      (toClosed F ℤ_[ℓ] U).app (constantTwist F ℓ S b)) y) :
    pullClosed F ℓ s b @hπ hV z = classPull @hρ ((twistIso (constantIso F @hρ ℓ) b).hom ≫
      (toClosed F ℤ_[ℓ] U').app (constantTwist F ℓ O b)) y :=
  (pullClosed_pullClosed @hφ h @hθ @hπ e hU' hV z).symm.trans
    ((congrArg (pullClosed F ℓ s b @hθ hU') H).trans (pullClosed_restrict @hθ @hρ e' hU' y))

end Composite

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ)

section Sum

variable {c} {O M T T' : QuotientStack k} {φ : Map M T} {φ' : Map M T'} {hφ : φ.IsSmooth}
  {hφ' : φ'.IsSmooth} {U : OpenPart M} {V : OpenPart T} {V' : OpenPart T'}
  {h : φ.RespectsClosed U V} {h' : φ'.RespectsClosed U V'} {s b : ℤ} {d : ℕ} {t : Fin d → ℤ}
  {ht : ∀ i, t i + (i : ℕ) = b} {χ : Character M} {θ : Map O M} (hθ : θ.IsSmooth) {π : Map O T}
  (hπ : π.IsSmooth) {π' : Map O T'} (hπ' : π'.IsSmooth) (e : φ.comp θ = π) (e' : φ'.comp θ = π')
  {U' : OpenPart O} (hU' : θ.RespectsClosed U' U) (hV : π.RespectsClosed U' V)
  (hV' : π'.RespectsClosed U' V') {χ' : Character O} (hχ : χ.pullback θ = χ')

include hθ e e' hU' hχ in
/-- The inverse image of a combination of powers of a Chern class. -/
theorem pullClosed_eq_sum_of_comp {z : regularShift F ℓ T s ⟶
      (closedPart F ℤ_[ℓ] V false).obj (constantTwist F ℓ T b)}
    {z' : ∀ i, regularShift F ℓ T' s ⟶
      (closedPart F ℤ_[ℓ] V' false).obj (constantTwist F ℓ T' (t i))}
    (H : pullClosed F ℓ s b @hφ h z = ∑ i, pullClosed F ℓ s (t i) @hφ' h' (z' i) ≫
      (closedPart F ℤ_[ℓ] U false).map (chernPow c χ i (ht i))) :
    pullClosed F ℓ s b @hπ hV z = ∑ i, pullClosed F ℓ s (t i) @hπ' hV' (z' i) ≫
      (closedPart F ℤ_[ℓ] U' false).map (chernPow c χ' i (ht i)) := by
  refine (pullClosed_pullClosed @hφ h @hθ @hπ e hU' hV z).symm.trans ((congrArg (pullClosed F ℓ s b
    @hθ hU') H).trans ((map_sum ..).trans (Finset.sum_congr rfl fun i _ ↦ ?_)))
  refine (classPull_naturality @hθ _ (map_comp_mapClosed @hθ
    (map_chernPow c χ @hθ hχ (ht i)) hU')).trans ?_
  exact congrArg (· ≫ _) (pullClosed_pullClosed @hφ' h' @hθ @hπ' e' hU' hV' (z' i))

end Sum

section Vanishing

variable {c} {O R R' : QuotientStack k} {ρ : Map O R} (hρ : ρ.IsSmooth) {ρ' : Map O R'}
  (hρ' : ρ'.IsSmooth) {U : OpenPart O} {s a b : ℤ} {ε d : ℕ} {t : Fin d → ℤ}
  {ht : ∀ i, t i + (i : ℕ) = b} {χ : Character O} (hs : s + ε = 2 * a) (hε : ε ≤ 1)

include hε in
/-- A class that is a combination of powers of a Chern class on a closed substack. -/
theorem sub_sum_mem_vanishing {y : regularShift F ℓ R s ⟶ constantTwist F ℓ R b}
    {y' : ∀ i, regularShift F ℓ R' s ⟶ constantTwist F ℓ R' (t i)}
    (H : classPull @hρ ((twistIso (constantIso F @hρ ℓ) b).hom ≫
        (toClosed F ℤ_[ℓ] U).app (constantTwist F ℓ O b)) y =
      ∑ i, classPull @hρ' ((twistIso (constantIso F @hρ' ℓ) (t i)).hom ≫
        (toClosed F ℤ_[ℓ] U).app (constantTwist F ℓ O (t i))) (y' i) ≫
          (closedPart F ℤ_[ℓ] U false).map (chernPow c χ i (ht i))) :
    pullSum F ℓ @hρ a ε (sumClass hs b y) - ∑ i : Fin d, (c.mulSum χ ^ (i : ℕ))
      (pullSum F ℓ @hρ' a ε (sumClass hs (t i) (y' i))) ∈ vanishing F ℓ a ε U := by
  let x := classPull @hρ (twistIso (constantIso F @hρ ℓ) b).hom y
  let x' (i) := classPull @hρ' (twistIso (constantIso F @hρ' ℓ) (t i)).hom (y' i)
  have h₁ : sumClass hs b (x - ∑ i, x' i ≫ chernPow c χ i (ht i)) =
      pullSum F ℓ @hρ a ε (sumClass hs b y) - ∑ i : Fin d, (c.mulSum χ ^ (i : ℕ))
        (pullSum F ℓ @hρ' a ε (sumClass hs (t i) (y' i))) := by
    rw [map_sub, map_sum, pullSum_sumClass hs @hρ]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [pullSum_sumClass hs @hρ', mulSum_pow_sumClass hs _ hε]
  rw [← h₁, sumClass_mem_vanishing_iff hs _ hε, Preadditive.sub_comp, sub_eq_zero,
    Preadditive.sum_comp]
  refine (classPull_comp @hρ y _).trans (H.trans (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [← classPull_comp @hρ', Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((toClosed F ℤ_[ℓ] U).naturality (chernPow c χ i (ht i))).symm

end Vanishing

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} [IsAlgClosed F]

section Equiv

variable (I : Levels μ w) (s b : ℤ)

/-- The maps to the constant sheaf on the closed substack where the first columns of the square
blocks vanish are the classes of the web for the levels. -/
def levelEquiv : (regularShift F ℓ
      ((Web.kernelWeb (letterCorner μ w) fun t ↦ (I t : ℕ)).stack k) s ⟶
        (closedPart F ℤ_[ℓ] (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ I t) 1) false).obj
          (constantTwist F ℓ ((Web.kernelWeb (letterCorner μ w) fun t ↦ (I t : ℕ)).stack k) b))
            ≃ₗ[ℤ_[ℓ]] (regularShift F ℓ ((LevelWebs.closed.web I).stack k) s ⟶
              constantTwist F ℓ ((LevelWebs.closed.web I).stack k) b) :=
  (exists_levelEquiv c I s b).choose.toLinearEquiv fun r z ↦
    ((exists_levelEquiv c I s b).choose_spec (r • z) _).2 <|
      (classPull_smul r (isSmooth_levelToKernel I k) _ z).trans
        ((congrArg (r • ·) (((exists_levelEquiv c I s b).choose_spec z _).1 rfl)).trans
          (classPull_smul r (isSmooth_levelMap I k) _ _).symm)

variable {I s b}

/-- The inverse images on the cell determine the classes of the web. -/
theorem levelEquiv_eq_iff {z y} : levelEquiv c I s b z = y ↔
    classPull (isSmooth_levelToKernel I k) (mapClosed (isSmooth_levelToKernel I k)
        (respectsClosed_openPreimage _ _)
          (twistIso (constantIso F (isSmooth_levelToKernel I k) ℓ) b).hom) z =
      classPull (isSmooth_levelMap I k)
        ((twistIso (constantIso F (isSmooth_levelMap I k) ℓ) b).hom ≫
          (toClosed F ℤ_[ℓ] (openPreimage (levelToKernel I k)
            (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ I t) 1))).app
              (constantTwist F ℓ ((levelCut I).cell k) b)) y :=
  (exists_levelEquiv c I s b).choose_spec z y

/-- The classes of the web commute with the Frobenius map. -/
theorem levelEquiv_regularShiftEnd (z) : levelEquiv (F := F) (ℓ := ℓ) (k := k) c I s b
    (regularShiftEnd F ℓ _ s ≫ z) = regularShiftEnd F ℓ _ s ≫ levelEquiv c I s b z :=
  (levelEquiv_eq_iff c).2 ((classPull_regularShiftEnd (isSmooth_levelToKernel I k) z).trans
    ((congrArg (regularShiftEnd F ℓ _ s ≫ ·) ((levelEquiv_eq_iff c).1 rfl)).trans
      (classPull_regularShiftEnd (isSmooth_levelMap I k) _).symm))

end Equiv

variable {I J : Levels μ w} {t : Fin w.length} (h : I.IsNext t J)

omit [Fintype k] [IsAlgClosed F] in
include h in
/-- The number of the powers of the class of the index that is moved. -/
theorem rank_closed_move : (LevelWebs.closed.move h).rank = I t + 1 := by
  refine Eq.trans ?_ (LevelWebs.rank_move h)
  have h₁ : letterMiddle w t ≠ 0 := fun h ↦ by simpa [letterMiddle] using congrArg Fin.val h
  have h₂ := closedWeb_edge_eq (N := ∑ r, μ r)
    (fun a ↦ colourStarts (wordColours μ w (fun t ↦ J t) a)) h₁
  exact congrArg Finset.card (Finset.filter_congr fun x _ ↦
    iff_of_eq (congrArg₂ (· = ·) (congrFun h₂ x) (congrFun h₂ _)))

omit [Fintype k] [IsAlgClosed F] in
/-- The column of the letter that is moved. -/
theorem col_eq_index {m : Fin (letterSize μ w t)} (hm : (m : ℕ) = I t) :
    (letterCorner μ w t).col m = (LevelWebs.closed.move h).index :=
  Fin.ext (congrArg₂ (· + ·) (sum_Iio_lo w[t].1 fun _ hr hr' ↦
    congrArg _ (Soergel.Singular.adjSwap_apply_of_ne w[t].1 hr hr')) hm)

variable {hI : ((flagsToKernel (letterCorner μ w) fun t ↦ (I t : ℕ)).map k).IsSmooth}
  {hJ : ((flagsToKernel (letterCorner μ w) fun t ↦ (J t : ℕ)).map k).IsSmooth}
  {hUJ : (entryOpen (W := colouredWeb μ w) (Web.kernelEntries (letterCorner μ w) fun t ↦ I t) k).1 ≤
    (entryOpen (W := colouredWeb μ w) (Web.kernelEntries (letterCorner μ w) fun t ↦ J t) k).1}
  {hU' : ((flagsToKernel (letterCorner μ w) fun t ↦ (J t : ℕ)).map k).RespectsClosed
    (entryOpen (W := colouredWeb μ w) (Web.kernelEntries (letterCorner μ w) fun t ↦ J t) k)
      (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ J t) 1)}
  {hU : ((flagsToKernel (letterCorner μ w) fun t ↦ (I t : ℕ)).map k).RespectsClosed
    (entryOpen (W := colouredWeb μ w) (Web.kernelEntries (letterCorner μ w) fun t ↦ I t) k)
      (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ I t) 1)}
  {s a b : ℤ} {ε d : ℕ} {τ : Fin (d + 1) → ℤ} {hτ : ∀ i, τ i + (i : ℕ) = b} (hs : s + ε = 2 * a)
  (hε : ε ≤ 1)

/-- **The map for a level that grows.** Where the first columns for the new levels vanish, let the
inverse image of a class be a combination of powers of the Chern class of the next column. Then the
map between the classes of the webs takes it to the last coefficient. -/
theorem lower_levelEquiv (hd : (I t : ℕ) = d) {m : Fin (letterSize μ w t)} (hm : (m : ℕ) = I t)
    {z : regularShift F ℓ ((Web.kernelWeb (letterCorner μ w) fun t ↦ (I t : ℕ)).stack k) s ⟶
      (closedPart F ℤ_[ℓ] (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ I t) 1) false).obj
        (constantTwist F ℓ ((Web.kernelWeb (letterCorner μ w) fun t ↦ (I t : ℕ)).stack k) b)}
    {z' : ∀ i, regularShift F ℓ ((Web.kernelWeb (letterCorner μ w) fun t ↦ (J t : ℕ)).stack k) s ⟶
      (closedPart F ℤ_[ℓ] (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ J t) 1) false).obj
        (constantTwist F ℓ ((Web.kernelWeb (letterCorner μ w) fun t ↦ (J t : ℕ)).stack k) (τ i))}
    (H : pullClosed F ℓ s b @hI hU z ≫ closedRestrict F ℤ_[ℓ]
        (constantTwist F ℓ ((colouredWeb μ w).flags.stack k) b) hUJ =
      ∑ i, pullClosed F ℓ s (τ i) @hJ hU' (z' i) ≫ (closedPart F ℤ_[ℓ] (entryOpen
        (W := colouredWeb μ w) (Web.kernelEntries (letterCorner μ w) fun t ↦ J t) k) false).map
          (chernPow c ((colouredWeb μ w).flags.strandCharacter k ((colouredWeb μ w).right
            (letterCorner μ w t).vertex) ((letterCorner μ w t).col m) fun _ ↦ id) i (hτ i))) :
    (LevelWebs.closed.move h).lower (c.flagTheory a hε) (sumClass hs b (levelEquiv c I s b z)) =
      sumClass hs (τ (Fin.last d)) (levelEquiv c J s (τ (Fin.last d)) (z' (Fin.last d))) := by
  let θ := (LevelWebs.closed.move h).ofOverlap (toLevelWeb I) k
  have hθ : θ.IsSmooth := Map.IsSmooth.comp (OpenPart.isSmooth_inclusion _)
    (OpenPart.isSmooth_inclusion _)
  have hι : ((LevelWebs.closed.move h).overlap (toLevelWeb I) k).inclusion.IsSmooth :=
    OpenPart.isSmooth_inclusion _
  have hν : (toNextLevelCell h k).IsSmooth := isSmooth_toNextLevelCell h k
  have hρ : ((levelMap I k).comp
    ((LevelWebs.closed.move h).overlap (toLevelWeb I) k).inclusion).IsSmooth :=
    Map.IsSmooth.comp (isSmooth_levelMap I k) @hι
  have hρ' : ((levelMap J k).comp (toNextLevelCell h k)).IsSmooth :=
    Map.IsSmooth.comp (isSmooth_levelMap J k) @hν
  have hπ : (((flagsToKernel (letterCorner μ w) fun t ↦ (I t : ℕ)).map k).comp θ).IsSmooth :=
    Map.IsSmooth.comp @hI @hθ
  have hπ' : (((flagsToKernel (letterCorner μ w) fun t ↦ (J t : ℕ)).map k).comp θ).IsSmooth :=
    Map.IsSmooth.comp @hJ @hθ
  have e : (levelToKernel I k).comp ((LevelWebs.closed.move h).overlap (toLevelWeb I) k).inclusion =
      ((flagsToKernel (letterCorner μ w) fun t ↦ (I t : ℕ)).map k).comp θ :=
    comp_inclusion_overlap (LevelWebs.closed.move h) (toLevelWeb I) ((toKernelWeb I).map k)
  have e' : (levelToKernel J k).comp (toNextLevelCell h k) =
      ((flagsToKernel (letterCorner μ w) fun t ↦ (J t : ℕ)).map k).comp θ :=
    comp_toNextCell (LevelWebs.closed.move h) (toLevelWeb I) ((toKernelWeb J).map k)
      (index_notMem_levelColumns h) (mem_levelColumns_iff h)
  have hθU := respectsClosed_openPreimage θ
    (entryOpen (W := colouredWeb μ w) (Web.kernelEntries (letterCorner μ w) fun t ↦ J t) k)
  have hV₀ : ((flagsToKernel (letterCorner μ w) fun t ↦ (I t : ℕ)).map k).RespectsClosed
      (entryOpen (W := colouredWeb μ w) (Web.kernelEntries (letterCorner μ w) fun t ↦ J t) k)
        (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ I t) 1) :=
    fun A _ _ x hx ↦ hUJ A _ _ (hU A x hx)
  have hV := hV₀.comp hθU rfl
  have hV' := hU'.comp hθU rfl
  have hχ : ((colouredWeb μ w).flags.strandCharacter k ((colouredWeb μ w).right
      (letterCorner μ w t).vertex) ((letterCorner μ w t).col m) fun _ ↦ id).pullback θ =
        nextCharacter h k := by
    rw [col_eq_index h hm]
    rfl
  have H₁ := pullClosed_eq_sum_of_comp @hθ @hπ @hπ' rfl rfl hθU hV hV' hχ
    ((pullClosed_comp_closedRestrict @hI hU hV₀ hUJ z).symm.trans H)
  have H₂ := pullClosed_eq_of_comp @hι @hπ @hρ e rfl (respectsClosed_of_comp e hV) hV
    ((levelEquiv_eq_iff c).1 (Eq.refl (levelEquiv c I s b z)))
  have H₃ (i) := pullClosed_eq_of_comp @hν @hπ' @hρ' e' rfl (respectsClosed_of_comp e' hV') hV'
    ((levelEquiv_eq_iff c).1 (Eq.refl (levelEquiv c J s (τ i) (z' i))))
  have H₄ := sub_sum_mem_vanishing @hρ @hρ' hs hε (H₂.symm.trans (H₁.trans
    (Finset.sum_congr rfl fun i _ ↦ congrArg (· ≫ _) (H₃ i))))
  have key {r : ℕ} (hr : (LevelWebs.closed.move h).rank = r)
      {x' : Fin r → ⨁ n, Piece F ℓ ((LevelWebs.closed.web J).stack k) a ε n}
      (H : pullSum F ℓ @hρ a ε (sumClass hs b (levelEquiv c I s b z)) - ∑ i : Fin r,
        (c.mulSum (nextCharacter h k) ^ (i : ℕ)) (pullSum F ℓ @hρ' a ε (x' i)) ∈
          vanishing F ℓ a ε (openPreimage θ (entryOpen (W := colouredWeb μ w)
            (Web.kernelEntries (letterCorner μ w) fun t ↦ J t) k))) (h' : r - 1 < r) :
      (LevelWebs.closed.move h).lower (c.flagTheory a hε) (sumClass hs b (levelEquiv c I s b z)) =
        x' ⟨r - 1, h'⟩ := by
    subst hr
    exact lower_move_eq h c hε (fun A _ _ x hx ↦ (mem_levelOpen_one_iff (fun t ↦ (J t : ℕ))
      (injective_letterCorner μ w) A (θ.onPoints x)).1 hx) @hρ @hρ' H
  exact key ((rank_closed_move h).trans (congrArg (· + 1) hd)) H₄ d.lt_succ_self

end FurtherNotions.WebsterWilliamson
