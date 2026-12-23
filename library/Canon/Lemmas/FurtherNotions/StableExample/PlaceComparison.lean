import Canon.Lemmas.InfinityCat.KanExtension.ColimitTransportNerve
import Canon.Lemmas.FurtherNotions.StableExample.PlaceCones

/-!
# Cones on the same integers

Two cones on the same diagram of integers give a map on the chains that miss one of two further
places.  When the first is a colimit cone the map extends to all chains, and when the edge between
the two last places is then invertible, the second is a colimit cone too.

## Main results

* `FurtherNotions.StableExample.Places.exists_misses`: the map of two cones.
* `FurtherNotions.StableExample.Places.isColimitOver_of_lows_eq`: the second colimit cone.
-/

universe w v u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.DGNerve
  InfinityCat.RightCompleteness FurtherTheory.DerivedInfinityCategory

noncomputable section

namespace FurtherNotions.StableExample.Places

variable {r : ℕ}

/-- The places without the distinction of the further ones. -/
def collapse (r : ℕ) : Places.{w} r ⥤ Places.{w} 0 :=
  (elim ⟨low, fun _ _ => low_le_low.2⟩ (OrderHom.const _ (high 0))
    fun a _ => low_le_high a 0).monotone.functor

theorem collapse_atPlace (i : Fin (r + 1)) (x : Places.{w} 0) :
    (collapse r).obj ((atPlace i).obj x) = x := by
  obtain ⟨a, rfl⟩ | ⟨j, rfl⟩ := cases x
  · rfl
  · exact congrArg high (Subsingleton.elim (α := Fin 1) _ _)

/-- **Two cones with the same integers** are given by one map on the chains that miss one of two
further places. -/
theorem exists_misses {U : SSet.{w}} (G : Fin 2 → (nerve (Places.{w} 0) ⟶ U))
    (h : lows 0 ≫ G 0 = lows 0 ≫ G 1) :
    ∃ f : (chainsWith (Misses.{w} (r := 1)) misses_anti : SSet.{w}) ⟶ U,
      ∀ (i : Fin 2) {d : ℕ} (x : (nerve (Places.{w} 0)) _⦋d⦌) hx,
        f.app (op ⦋d⦌) ⟨(nerveMap (atPlace i)).app _ x, hx⟩ = (G i).app _ x := by
  have hG : ∀ i j, lows 0 ≫ G i = lows 0 ≫ G j := fun i j => by
    fin_cases i <;> fin_cases j
    exacts [rfl, h, h.symm, rfl]
  have huniq : ∀ {i j : Fin 2} {d : ℕ} {x y : (nerve (Places.{w} 0)) _⦋d⦌},
      (nerveMap (atPlace i)).app _ x = (nerveMap (atPlace j)).app _ y →
        (G i).app _ x = (G j).app _ y := fun {i j d x y} e => by
    obtain rfl : x = y := nerve.ext_of_isThin (funext fun l => (collapse_atPlace i _).symm.trans
      ((congrArg (fun z : ComposableArrows (Places.{w} 1) d => (collapse 1).obj (z.obj l)) e).trans
        (collapse_atPlace j _)))
    obtain rfl | hij := eq_or_ne i j
    · rfl
    · obtain ⟨κ, rfl⟩ := exists_lows_eq (x := x) ⟨0, fun ⟨l, hl⟩ => hij (high_injective (by
        have := congrArg (fun z : ComposableArrows (Places.{w} 1) d => z.obj l) e
        change (atPlace i).obj (x.obj l) = (atPlace j).obj (x.obj l) at this
        rw [hl] at this
        exact this))⟩
      exact congrArg (fun φ => φ.app (op ⦋d⦌) κ) (hG i j)
  obtain ⟨f, hf⟩ := exists_hom_of_relation
    (W := (chainsWith (Misses.{w} (r := 1)) misses_anti : SSet.{w})) (U := U)
    (fun d x w => ∃ i y, (nerveMap (atPlace i)).app (op ⦋d⦌) y = x.1 ∧ w = (G i).app (op ⦋d⦌) y)
    (by
      rintro m n θ x _ ⟨i, y, hy, rfl⟩
      exact ⟨i, (nerve (Places.{w} 0)).map θ.op y, (NatTrans.naturality_apply _ _ _).trans
        (congrArg ((nerve (Places.{w} 1)).map θ.op) hy),
          (NatTrans.naturality_apply (G i) _ _).symm⟩)
    (fun d x => by
      obtain ⟨j, hj⟩ := x.2
      obtain ⟨i, hi⟩ : ∃ i : Fin 2, ∀ l, l ≠ j → l = i := ⟨j.rev, by fin_cases j <;> decide⟩
      refine ⟨_, i, (nerveMap (collapse 1)).app _ x.1,
        nerve.ext_of_isThin (funext fun l => ?_), rfl⟩
      change (atPlace i).obj ((collapse 1).obj (chainHom x.1 l)) = chainHom x.1 l
      obtain ⟨a, ha⟩ | ⟨m, hm⟩ := cases (chainHom x.1 l)
      · rw [← ha]
        rfl
      · obtain rfl := hi m (by
          rintro rfl
          exact hj ⟨l, hm.symm⟩)
        rw [← hm]
        rfl)
    (by
      rintro d x _ _ ⟨i, y, hy, rfl⟩ ⟨j, y', hy', rfl⟩
      exact huniq (hy.trans hy'.symm))
  refine ⟨f, fun i d x hx => ?_⟩
  obtain ⟨j, y, hy, e⟩ := hf d ⟨_, hx⟩
  exact e.trans (huniq hy)

open EnrichedDGCategory Simplex MonoidalCategory

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {P : Set C} {T : C}
  {p : (adjacentChains.{max u v} : SSet.{max u v}) ⟶ (objectsIn k P : SSet.{max u v})}
  {b : TopCocone (p ≫ (objectsIn k P).ι) T}

/-- **A cone on the same integers as a colimit cone is a colimit cone** if the edges between the
two apexes are invertible. -/
theorem isColimitOver_of_lows_eq [Quasicategory (objectsIn k P : SSet.{max u v})]
    (hb : b.IsUniversal P) {s : (apexSlice k P T) _⦋0⦌} (hs : IsStronglyInitial s)
    {g g' : nerve (Places.{max u v} 0) ⟶ (objectsIn k P : SSet.{max u v})}
    (hg : adjacentChains.ι ≫ lows 0 ≫ g = p)
    (hgs : ∀ (a : ℕ) (κ : (adjacentChains.{max u v} : SSet.{max u v}) _⦋a⦌),
      IsThrough (b.simplex κ) s.1 (g.app (op ⦋a + 0 + 1⦌) (joinChain κ.1 OrderHom.id)).1)
    (e : lows 0 ≫ g = lows 0 ≫ g')
    (hinv : ∀ h : nerve (Places.{max u v} 1) ⟶ (objectsIn k P : SSet.{max u v}),
      nerveMap (atPlace 0) ≫ h = g → nerveMap (atPlace 1) ≫ h = g' →
        Nonempty (Edge.mk' (h.app (op ⦋1⦌) (highs OrderHom.id))).InvStruct) :
    NerveCone.IsColimitOver (Limits.terminal.from (objectsIn k P : SSet.{max u v}))
      (nerveMap topCone ≫ nerveMap ofIndex ≫ g') := by
  obtain ⟨f, hf⟩ := exists_misses ![g, g'] e
  have hf₀ : ∀ {d : ℕ} (x : (nerve (Places.{max u v} 0)) _⦋d⦌)
      {x' : (nerve (Places.{max u v} 1)) _⦋d⦌} (hx : Misses (Set.range x'.obj)),
      (nerveMap (atPlace 0)).app _ x = x' → f.app (op ⦋d⦌) ⟨x', hx⟩ = g.app _ x := by
    rintro d x _ hx rfl
    exact hf 0 x hx
  obtain ⟨h, hh⟩ := exists_extension_of_isStronglyInitial hb hs f
    (fun {a} κ => (hf₀ ((lows 0).app _ κ.1) _ rfl).trans (congrArg (fun φ => φ.app (op ⦋a⦌) κ) hg))
    fun a κ h => Eq.mpr (congrArg (IsThrough (b.simplex κ) s.1) (congrArg Subtype.val
        (hf₀ (joinChain κ.1 OrderHom.id) h (nerveMap_atPlace_joinChain 0 κ.1)))) (hgs a κ)
  have hmiss : ∀ (i : Fin 2) {d : ℕ} (x : (nerve (Places.{max u v} 0)) _⦋d⦌),
      Misses (Set.range ((nerveMap (atPlace i)).app (op ⦋d⦌) x).obj) := fun i d x => by
    refine ⟨i.rev, fun ⟨l, hl⟩ => ?_⟩
    change (atPlace i).obj (chainHom x l) = high i.rev at hl
    obtain ⟨a, ha⟩ | ⟨j, hj⟩ := cases (chainHom x l)
    · rw [← ha] at hl
      exact low_ne_high _ _ hl
    · rw [← hj] at hl
      have := high_injective hl
      fin_cases i <;> exact absurd this (by decide)
  have hh' : ∀ i, nerveMap (atPlace i) ≫ h = (![g, g'] : Fin 2 → _) i := fun i => by
    ext ⟨⟨d⟩⟩ x
    exact (congrArg (fun φ => φ.app (op ⦋d⦌) ⟨_, hmiss i x⟩) hh).trans (hf i x _)
  let α : toPlaces.{max u v} 0 ⋙ atPlace (0 : Fin 2) ⟶ toPlaces 0 ⋙ atPlace 1 :=
    { app := fun x => homOfLE (by
        rcases x with x | x
        · exact le_rfl
        · exact high_le_high.2 (Fin.zero_le _))
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  have : Quasicategory (⊤_ SSet.{max u v}) := by
    rw [quasicategory_iff_innerFibration, innerFibration_iff,
      Subsingleton.elim (Limits.terminal.from (⊤_ SSet.{max u v})) (𝟙 _)]
    exact innerFibrations.id_mem _
  have hcone : ∀ i, nerveMap (toPlaces 0 ⋙ atPlace i) ≫ h =
      nerveMap topCone ≫ nerveMap ofIndex ≫ (![g, g'] : Fin 2 → _) i := fun i => by
    rw [← hh' i, ← topCone_ofIndex]
    rfl
  have hF : atEnd 0 (leftHomotopy α ≫ h) = nerveMap topCone ≫ nerveMap ofIndex ≫ g :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ h) (atEnd_zero_leftHomotopy α)).trans (hcone 0))
  have hF' : atEnd 1 (leftHomotopy α ≫ h) = nerveMap topCone ≫ nerveMap ofIndex ≫ g' :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ h) (atEnd_one_leftHomotopy α)).trans (hcone 1))
  rw [← hF']
  refine NerveCone.IsColimitOver.atEnd_one (by
    rw [hF]
    exact isColimitOver_of_isStronglyInitial hb hs hg hgs) (fun v => ?_) fun r w _ =>
      ⟨Limits.terminal.from _, Limits.terminal.hom_ext _ _, Limits.terminal.hom_ext _ _,
        fun _ => SSet.yonedaEquiv.symm.injective (Limits.terminal.hom_ext _ _)⟩
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective v
  have e : component (leftHomotopy α ≫ h) (nerveEquiv.symm x) =
      h.app (op ⦋1⦌) (ComposableArrows.mk₁ (α.app x)) :=
    (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
      ((SSet.yonedaEquiv_comp _ _).trans
        (congrArg (h.app (op ⦋1⦌)) (component_leftHomotopy α x)))
  refine isCoCartesianEdge_of_invStruct _ ?_
  rw [e]
  rcases x with x | i
  · refine Eq.mpr (congrArg (fun t => Nonempty (Edge.mk' t).InvStruct) (?_ : _ =
      (Edge.id (h.app (op ⦋0⦌) (nerveEquiv.symm (low (levelUnder x))))).edge))
        ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
    refine Eq.trans (congrArg (h.app (op ⦋1⦌)) ?_)
      (NatTrans.naturality_apply h (SimplexCategory.σ 0).op (nerveEquiv.symm (low (levelUnder x))))
    exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  · refine Eq.mp (congrArg (fun t => Nonempty (Edge.mk' (h.app (op ⦋1⦌) t)).InvStruct) ?_)
      (hinv h (hh' 0) (hh' 1))
    exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)

end FurtherNotions.StableExample.Places
