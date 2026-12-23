import Canon.HigherFusion.Ribbon.Picture

/-!
# Functions on gap regions

The gap region of a cell is its strand region without the intervals of the last direction.
Functions on it pull back along tubes, by zero where the tube is not defined or its image lies
over an interval.  They are a diagram on cells and tubes that is a point where some direction has
no gap.

## Main definitions and results

* `FurtherTheory.pullRegion`, `FurtherTheory.regionFunctions`: this diagram.
* `FurtherTheory.isEmpty_gapRegion`: without a gap in some direction the gap region is empty.
* `FurtherTheory.middle_mem_gapRegion`: with a gap in each it has a point over every parameter.
-/

open CategoryTheory Opposite HigherBord HigherFusion

noncomputable section

namespace FurtherTheory

/-- The strand region without the intervals of the last direction. -/
def gapRegion (J : Cell) : Set (SpacePoint J.dim) :=
  {x | x ∈ J.tubeSpace ∧ ¬ J.InSlab 2 x}

variable (S : Type) [Zero S]

open scoped Classical in
/-- The pull-back of a function on the gap region along a tube, by zero. -/
def pullRegion {J K : Cell} (f : TubeMap J K) (φ : gapRegion K → S) (x : gapRegion J) : S :=
  if h : x.1 ∈ f.U ∧ ¬ K.InSlab 2 (f.toTarget x.1) then φ ⟨f.toTarget x.1, f.mapsTo _ h.1, h.2⟩
  else 0

variable {S}

/-- Where the image is in the gap region the pull-back is the value there. -/
theorem pullRegion_of_mem {J K : Cell} (f : TubeMap J K) (φ : gapRegion K → S) (x : gapRegion J)
    (hx : x.1 ∈ f.U) (y : gapRegion K) (hy : f.toTarget x.1 = y.1) :
    pullRegion S f φ x = φ y :=
  (dif_pos ⟨hx, fun h => y.2.2 (hy ▸ h)⟩).trans (congrArg φ (Subtype.ext hy))

/-- Elsewhere it is zero. -/
theorem pullRegion_of_not {J K : Cell} (f : TubeMap J K) (φ : gapRegion K → S) (x : gapRegion J)
    (h : x.1 ∈ f.U → K.InSlab 2 (f.toTarget x.1)) : pullRegion S f φ x = 0 :=
  dif_neg fun h' => h'.2 (h h'.1)

/-- Pulling back along a composite is pulling back twice. -/
theorem pullRegion_comp {J K N : Cell} (f : TubeMap J K) (g : TubeMap K N) (φ : gapRegion N → S) :
    pullRegion S (f.comp g) φ = pullRegion S f (pullRegion S g φ) := by
  funext x
  by_cases hf : x.1 ∈ f.U
  · by_cases hK : K.InSlab 2 (f.toTarget x.1)
    · rw [pullRegion_of_not f _ x fun _ => hK, pullRegion_of_not _ φ x fun h => ?_]
      have he : (f.comp g).toTarget x.1 = g.toTarget (f.toTarget x.1) :=
        Prod.ext (TubeMap.compMap_of_mem f g h)
            (ExtSimplex.map_comp (f := f.param) (g := g.param) x.1.2)
      exact he ▸ (g.cut _ h.2 hK).1
    · rw [pullRegion_of_mem f _ x hf ⟨f.toTarget x.1, f.mapsTo _ hf, hK⟩ rfl]
      by_cases hg : f.toTarget x.1 ∈ g.U
      · have he : (f.comp g).toTarget x.1 = g.toTarget (f.toTarget x.1) :=
          Prod.ext (TubeMap.compMap_of_mem f g ⟨hf, hg⟩)
              (ExtSimplex.map_comp (f := f.param) (g := g.param) x.1.2)
        by_cases hN : N.InSlab 2 (g.toTarget (f.toTarget x.1))
        · rw [pullRegion_of_not g _ _ fun _ => hN,
            pullRegion_of_not _ φ x fun _ => he.symm ▸ hN]
        · rw [pullRegion_of_mem g _ _ hg ⟨g.toTarget (f.toTarget x.1), g.mapsTo _ hg, hN⟩ rfl,
            pullRegion_of_mem _ φ x (show x.1 ∈ (f.comp g).U from ⟨hf, hg⟩)
              ⟨g.toTarget (f.toTarget x.1), g.mapsTo _ hg, hN⟩ he]
      · rw [pullRegion_of_not g _ _ fun h => absurd h hg,
          pullRegion_of_not _ φ x fun h : x.1 ∈ TubeMap.compSet f g => absurd h.2 hg]
  · rw [pullRegion_of_not f _ x fun h => absurd h hf,
      pullRegion_of_not _ φ x fun h : x.1 ∈ TubeMap.compSet f g => absurd h.1 hf]

variable (S) in
/-- The functions on gap regions, pulled back along tubes by zero. -/
def regionFunctions : Cellᵒᵖ ⥤ Type where
  obj J := gapRegion J.unop → S
  map f := TypeCat.ofHom (pullRegion S f.unop)
  map_id J := ConcreteCategory.hom_ext _ _ fun φ => funext fun x =>
    pullRegion_of_mem (TubeMap.id J.unop) φ x ((TubeMap.id_U J.unop).symm ▸ x.2.1) x
      (Prod.ext (TubeMap.id_ψ _ x.2.1) (ExtSimplex.map_id x.1.2))
  map_comp f g := ConcreteCategory.hom_ext _ _ fun φ => pullRegion_comp g.unop f.unop φ

/-- Without a gap in some direction the gap region is empty. -/
theorem isEmpty_gapRegion {J : Cell} (i : Fin 3) (h : J.len i = 0) : IsEmpty (gapRegion J) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨hl, hr⟩ := x.2.1.1 i
  have hj : Fin.last (J.len i) = 0 := Fin.ext h
  rw [hj] at hr
  have hs : J.InSlab i x.1 := ⟨0, hl.le, hr.le⟩
  fin_cases i
  exacts [x.2.1.2.1 hs, x.2.1.2.2 hs, x.2.2 hs]

/-- With a gap in every direction the middles of the first gaps lie in the gap region. -/
theorem middle_mem_gapRegion (J : Cell) (h : ∀ i, 0 < J.len i) (s : ExtSimplex J.dim) :
    ((fun i => ((J.I i).b 0 s + (J.I i).a ⟨1, Nat.succ_lt_succ (h i)⟩ s) / 2, s) :
      SpacePoint J.dim) ∈ gapRegion J := by
  let m : Fin 3 → ℝ := fun i => ((J.I i).b 0 s + (J.I i).a ⟨1, Nat.succ_lt_succ (h i)⟩ s) / 2
  have hgap : ∀ i, (J.I i).b 0 s < m i ∧ m i < (J.I i).a ⟨1, Nat.succ_lt_succ (h i)⟩ s := by
    intro i
    have := J.separated i (j := 0) (j' := ⟨1, Nat.succ_lt_succ (h i)⟩) Nat.zero_lt_one s
    simp only [m]
    constructor <;> linarith
  have hslab : ∀ i, ¬ J.InSlab i ((m, s) : SpacePoint J.dim) := by
    rintro i ⟨j, hl, hr⟩
    obtain ⟨h1, h2⟩ := hgap i
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · obtain rfl : j = 0 := Fin.ext hj
      exact absurd hr (not_le.2 h1)
    · exact absurd hl (not_le.2 (h2.trans_le ((J.I i).a_mono _ _ (show (1 : ℕ) ≤ j from hj) s)))
  refine ⟨⟨fun i => ?_, hslab 0, hslab 1⟩, hslab 2⟩
  obtain ⟨h1, h2⟩ := hgap i
  exact ⟨((J.I i).lt 0 s).trans h1, h2.trans_le
    (((J.I i).lt _ s).le.trans ((J.I i).b_mono _ _ (Fin.le_last _) s))⟩

end FurtherTheory
