import Canon.Lemmas.HigherCat.DiscreteSegal
import Canon.Lemmas.HigherCat.FirstDirection
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.HigherCat.OneFoldSlice
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.HigherCat.Suspension

/-!
# The suspension of a Kan complex is a Segal space

The level `(m, k)` of the suspension of an n-uple simplicial space `Z` is the disjoint union,
over the monotone maps from `⦋m⦌` to `⦋1⦌`, of the level `k` of `Z` for the maps that are not
constant and of a point for the constant ones. It is a Kan complex when the level `k` of `Z`
is one: a horn lies over a single map to `⦋1⦌`, so in a point or in a copy of the level of `Z`.
A monotone map from `⦋m + l⦌` to `⦋1⦌` is a pair of monotone maps from `⦋m⦌` and from `⦋l⦌`, the
first ending where the second begins, and at most one of the two is not constant; so the Segal
squares of the levels are pullback squares, over a level `0` that has only constant paths.
Hence the levels `(m, k)`, for fixed `k`, form a Segal space.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.suspensionLevelIncl`, `suspensionLevelRetract`: the inclusion
  of a level of `Z` into a level of its suspension, and a retraction.
* `HigherCat.NUpleSimplicialSpace.glueToOne`: the monotone map from `⦋m + l⦌` to `⦋1⦌` glued from
  two monotone maps.

## Main results

* `HigherCat.NUpleSimplicialSpace.kanComplex_suspensionLevel`: the levels are Kan complexes.
* `HigherCat.NUpleSimplicialSpace.isPullback_suspension_curry_map`: the Segal squares are
  pullback squares.
* `HigherCat.NUpleSimplicialSpace.isSegalSpace_suspension_curry_comp_evaluation`: the levels
  `(m, k)` form a Segal space.
* `HigherCat.NUpleSimplicialSpace.isNFoldSegal_suspension`: the suspension of a Kan complex is
  a 1-fold Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ} (Z : NUpleSimplicialSpace.{u} n)

/-- A simplicial operator in the first direction acts on the map to `⦋1⦌` of a simplex of the
suspension by composition. -/
theorem suspension_curry_map_fst {a b : SimplexCategory} (φ : a ⟶ b)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (j : SimplexCategoryᵒᵖ)
    (p : (((suspension.obj Z).curry.obj (op b)).obj k).obj j) :
    ((((suspension.obj Z).curry.map φ.op).app k).app j p).1.1.down = φ ≫ p.1.1.down :=
  rfl

/-- A simplicial operator in the first direction keeps the simplex of `Z` of a simplex of the
suspension, and forgets it when the composite map to `⦋1⦌` is constant. -/
theorem suspension_curry_map_snd {a b : SimplexCategory} (φ : a ⟶ b)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (j : SimplexCategoryᵒᵖ)
    (p : (((suspension.obj Z).curry.obj (op b)).obj k).obj j) :
    ((((suspension.obj Z).curry.map φ.op).app k).app j p).1.2 =
      if IsConstantMap (φ ≫ p.1.1.down) then none else p.1.2 := by
  show (if IsConstantMap (φ ≫ p.1.1.down) then none else p.1.2.map _) = _
  split_ifs with h
  · rfl
  · have e := Z.map_id k
    cases hz : p.1.2 with
    | none => rfl
    | some z => exact congrArg some (congrArg (fun t : Z.obj k ⟶ Z.obj k => t.app j z) e)

section Level

variable (K : Fin (n + 1) → SimplexCategory)

/-- The map from a level of the suspension to the discrete simplicial set of the maps to `⦋1⦌`. -/
def suspensionLevelToDiscrete :
    suspensionLevel Z K ⟶ discrete.obj (ULift.{u} (K 0 ⟶ ⦋1⦌)) where
  app j := ↾(fun p : SuspensionSimplex Z K j => p.1.1)
  naturality _ _ _ := rfl

/-- The inclusion of `Z` into a level of its suspension at a map to `⦋1⦌` that is not constant. -/
def suspensionLevelIncl (c : K 0 ⟶ ⦋1⦌) (hc : ¬ IsConstantMap c) :
    Z.obj (op (restIndex K)) ⟶ suspensionLevel Z K where
  app _ := ↾(fun z => ⟨(⟨c⟩, some z), iff_of_false (Option.some_ne_none z) hc⟩)
  naturality _ _ _ := rfl

/-- A retraction of a level of the suspension onto `Z`, for a vertex `x` of `Z`. -/
def suspensionLevelRetract (x : (Z.obj (op (restIndex K))) _⦋0⦌) :
    suspensionLevel Z K ⟶ Z.obj (op (restIndex K)) where
  app j := ↾(fun p : SuspensionSimplex Z K j =>
    p.1.2.getD ((SSet.const (X := suspensionLevel Z K) x).app j p))
  naturality j j' θ := by
    ext p
    obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := p
    cases z with
    | none =>
      exact NatTrans.naturality_apply (SSet.const (X := suspensionLevel Z K) x) θ ⟨(⟨c⟩, none), hp⟩
    | some z' => rfl

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- A level of the suspension of `Z` is a Kan complex when the corresponding level of `Z` is: a
horn in it lies over one map to `⦋1⦌`, hence in a point or in a copy of the level of `Z`. -/
theorem kanComplex_suspensionLevel [SSet.KanComplex (Z.obj (op (restIndex K)))] :
    SSet.KanComplex (suspensionLevel Z K) := by
  rw [SSet.KanComplex, isFibrant_iff, fibration_iff]
  intro A B i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨m, ⟨i⟩⟩ := hi
  constructor
  intro f g sq
  obtain ⟨c, hc⟩ := discrete_horn_const m i (f ≫ suspensionLevelToDiscrete Z K)
  have hfc : ∀ (j : SimplexCategoryᵒᵖ) (s : (Λ[m + 1, i] : SSet.{u}).obj j),
      (f.app j s).1.1 = c :=
    fun j s => congrArg (fun t : (Λ[m + 1, i] : SSet.{u}) ⟶ _ => t.app j s) hc
  by_cases hconst : IsConstantMap c.down
  · refine ⟨⟨{ l := SSet.const (⟨(c, none), iff_of_true rfl hconst⟩ : (suspensionLevel Z K) _⦋0⦌)
               fac_left := ?_
               fac_right := by apply IsTerminal.hom_ext terminalIsTerminal }⟩⟩
    ext j s
    exact (SuspensionSimplex.ext_of_isConstantMap (congrArg ULift.down (hfc j s))
      ((hfc j s) ▸ hconst)).symm
  · obtain ⟨j₀, hj₀⟩ := exists_ne i
    obtain ⟨x, hx⟩ : ∃ x, (f.app _ ((Λ[m + 1, i] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op (SSet.horn.face i j₀ hj₀))).1.2 = some x := by
      rw [← Option.ne_none_iff_exists']
      exact fun h => hconst ((hfc _ _) ▸ (f.app _ _).2.1 h)
    obtain ⟨τ, hτ⟩ := SSet.KanComplex.hornFilling (f ≫ suspensionLevelRetract Z K x)
    refine ⟨⟨{ l := τ ≫ suspensionLevelIncl Z K c.down hconst
               fac_left := ?_
               fac_right := by apply IsTerminal.hom_ext terminalIsTerminal }⟩⟩
    rw [← Category.assoc, ← hτ]
    ext j s
    obtain ⟨z, hz⟩ : ∃ z, (f.app j s).1.2 = some z := by
      rw [← Option.ne_none_iff_exists']
      exact fun h => hconst ((hfc j s) ▸ (f.app j s).2.1 h)
    refine SuspensionSimplex.ext (congrArg ULift.down (hfc j s)).symm ?_
    show some ((f.app j s).1.2.getD _) = (f.app j s).1.2
    rw [hz]
    rfl

end Level

section Segal

open SimplexCategory

/-- The value of a monotone map to `⦋1⦌` at a vertex of the front face. -/
theorem subinterval_zero_comp_apply {m l : ℕ} (c : ⦋m + l⦌ ⟶ ⦋1⦌) (v : Fin (m + 1)) :
    (subinterval (n := m + l) 0 m (by omega) ≫ c).toOrderHom v =
      c.toOrderHom (⟨v.1, by omega⟩ : Fin (m + l + 1)) :=
  rfl

/-- The value of a monotone map to `⦋1⦌` at a vertex of the back face. -/
theorem subinterval_comp_apply {m l : ℕ} (c : ⦋m + l⦌ ⟶ ⦋1⦌) (v : Fin (l + 1)) :
    (subinterval (n := m + l) m l le_rfl ≫ c).toOrderHom v =
      c.toOrderHom (⟨v.1 + m, by omega⟩ : Fin (m + l + 1)) :=
  rfl

/-- A monotone map from `⦋m + l⦌` is determined by its restrictions to the front and back
faces. -/
theorem hom_ext_of_subinterval {m l : ℕ} {c c' : ⦋m + l⦌ ⟶ ⦋1⦌}
    (h₁ : subinterval (n := m + l) 0 m (by omega) ≫ c =
      subinterval (n := m + l) 0 m (by omega) ≫ c')
    (h₂ : subinterval (n := m + l) m l le_rfl ≫ c = subinterval (n := m + l) m l le_rfl ≫ c') :
    c = c' := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext (v : Fin (m + l + 1))
  by_cases hv : v.1 ≤ m
  · exact congrArg (fun φ : ⦋m⦌ ⟶ ⦋1⦌ => φ.toOrderHom (⟨v.1, by omega⟩ : Fin (m + 1))) h₁
  · have h := congrArg (fun φ : ⦋l⦌ ⟶ ⦋1⦌ => φ.toOrderHom (⟨v.1 - m, by omega⟩ : Fin (l + 1))) h₂
    have e : (⟨v.1 - m + m, by omega⟩ : Fin (m + l + 1)) = v := Fin.ext (by simp; omega)
    simpa only [subinterval_comp_apply, e] using h

/-- A monotone map from `⦋m + l⦌` to `⦋1⦌` whose restrictions to the front and back faces are
constant is constant. -/
theorem isConstantMap_of_subinterval {m l : ℕ} {c : ⦋m + l⦌ ⟶ ⦋1⦌}
    (h₁ : IsConstantMap (subinterval (n := m + l) 0 m (by omega) ≫ c))
    (h₂ : IsConstantMap (subinterval (n := m + l) m l le_rfl ≫ c)) : IsConstantMap c := by
  have e₁ : c.toOrderHom (⟨0, by omega⟩ : Fin (m + l + 1)) =
      c.toOrderHom (⟨m, by omega⟩ : Fin (m + l + 1)) := h₁
  have e₂ : c.toOrderHom (⟨0 + m, by omega⟩ : Fin (m + l + 1)) =
      c.toOrderHom (⟨l + m, by omega⟩ : Fin (m + l + 1)) := h₂
  have e₃ : (⟨0 + m, by omega⟩ : Fin (m + l + 1)) = ⟨m, by omega⟩ := Fin.ext (by simp)
  have e₄ : (⟨l + m, by omega⟩ : Fin (m + l + 1)) = Fin.last (m + l) := Fin.ext (by simp; omega)
  rw [e₃, e₄] at e₂
  exact e₁.trans e₂

/-- Two monotone maps to `⦋1⦌`, the first ending where the second begins, glue to a monotone map
from `⦋m + l⦌`. -/
def glueToOne {m l : ℕ} (c₁ : ⦋m⦌ ⟶ ⦋1⦌) (c₂ : ⦋l⦌ ⟶ ⦋1⦌)
    (h : c₁.toOrderHom (Fin.last m) = c₂.toOrderHom 0) : ⦋m + l⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom
    { toFun := fun v : Fin (m + l + 1) =>
        if hv : v.1 ≤ m then c₁.toOrderHom (⟨v.1, by omega⟩ : Fin (m + 1))
        else c₂.toOrderHom (⟨v.1 - m, by omega⟩ : Fin (l + 1))
      monotone' := by
        intro v w hvw
        have hvw' : v.1 ≤ w.1 := hvw
        dsimp only
        split_ifs with hv hw hw
        · exact c₁.toOrderHom.monotone (show (⟨v.1, _⟩ : Fin (m + 1)) ≤ ⟨w.1, _⟩ from hvw')
        · exact (c₁.toOrderHom.monotone (Fin.le_last _)).trans
            (h ▸ c₂.toOrderHom.monotone (Fin.zero_le _))
        · omega
        · exact c₂.toOrderHom.monotone
            (show (⟨v.1 - m, _⟩ : Fin (l + 1)) ≤ ⟨w.1 - m, _⟩ from Nat.sub_le_sub_right hvw' m) }

/-- The restriction of a glued map to the front face is its first part. -/
theorem subinterval_zero_comp_glueToOne {m l : ℕ} (c₁ : ⦋m⦌ ⟶ ⦋1⦌) (c₂ : ⦋l⦌ ⟶ ⦋1⦌)
    (h : c₁.toOrderHom (Fin.last m) = c₂.toOrderHom 0) :
    subinterval (n := m + l) 0 m (by omega) ≫ glueToOne c₁ c₂ h = c₁ := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext (v : Fin (m + 1))
  show (if hv : v.1 ≤ m then c₁.toOrderHom (⟨v.1, by omega⟩ : Fin (m + 1))
    else c₂.toOrderHom (⟨v.1 - m, by omega⟩ : Fin (l + 1))) = c₁.toOrderHom v
  rw [dif_pos (by omega)]

/-- The restriction of a glued map to the back face is its second part. -/
theorem subinterval_comp_glueToOne {m l : ℕ} (c₁ : ⦋m⦌ ⟶ ⦋1⦌) (c₂ : ⦋l⦌ ⟶ ⦋1⦌)
    (h : c₁.toOrderHom (Fin.last m) = c₂.toOrderHom 0) :
    subinterval (n := m + l) m l le_rfl ≫ glueToOne c₁ c₂ h = c₂ := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext (v : Fin (l + 1))
  show (if hv : v.1 + m ≤ m then c₁.toOrderHom (⟨v.1 + m, by omega⟩ : Fin (m + 1))
    else c₂.toOrderHom (⟨v.1 + m - m, by omega⟩ : Fin (l + 1))) = c₂.toOrderHom v
  by_cases hv : v.1 + m ≤ m
  · rw [dif_pos hv]
    have e₁ : (⟨v.1 + m, by omega⟩ : Fin (m + 1)) = Fin.last m :=
      Fin.ext (show v.1 + m = m by omega)
    have e₂ : v = 0 := Fin.ext (show v.1 = ((0 : Fin (l + 1)) : ℕ) by rw [Fin.val_zero]; omega)
    rw [e₁, h, e₂]
  · rw [dif_neg hv]
    exact congrArg c₂.toOrderHom (Fin.ext (by simp))

/-- A glued map is constant exactly when both its parts are. -/
theorem isConstantMap_glueToOne_iff {m l : ℕ} (c₁ : ⦋m⦌ ⟶ ⦋1⦌) (c₂ : ⦋l⦌ ⟶ ⦋1⦌)
    (h : c₁.toOrderHom (Fin.last m) = c₂.toOrderHom 0) :
    IsConstantMap (glueToOne c₁ c₂ h) ↔ IsConstantMap c₁ ∧ IsConstantMap c₂ := by
  constructor
  · intro hc
    have h₁ := hc.comp (subinterval (n := m + l) 0 m (by omega))
    have h₂ := hc.comp (subinterval (n := m + l) m l le_rfl)
    rw [subinterval_zero_comp_glueToOne] at h₁
    rw [subinterval_comp_glueToOne] at h₂
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    refine isConstantMap_of_subinterval ?_ ?_
    · rwa [subinterval_zero_comp_glueToOne]
    · rwa [subinterval_comp_glueToOne]

/-- Of two monotone maps to `⦋1⦌`, the first ending where the second begins, the first is
constant when the second is not: the second begins at `0`. -/
theorem isConstantMap_of_not_isConstantMap {m l : ℕ} {c₁ : ⦋m⦌ ⟶ ⦋1⦌} {c₂ : ⦋l⦌ ⟶ ⦋1⦌}
    (h : c₁.toOrderHom (Fin.last m) = c₂.toOrderHom 0) (h₂ : ¬ IsConstantMap c₂) :
    IsConstantMap c₁ := by
  have key : ∀ a b : Fin 2, a ≤ b → a ≠ b → a = 0 := by decide
  have h0 : c₂.toOrderHom 0 = 0 := key _ _ (c₂.toOrderHom.monotone (Fin.zero_le _)) h₂
  have h1 : c₁.toOrderHom (Fin.last m) = 0 := h.trans h0
  have h2 : c₁.toOrderHom 0 ≤ c₁.toOrderHom (Fin.last m) :=
    c₁.toOrderHom.monotone (Fin.zero_le _)
  show c₁.toOrderHom 0 = c₁.toOrderHom (Fin.last _)
  rw [h1] at h2 ⊢
  exact le_antisymm h2 (Fin.zero_le _)

variable (k : (Fin n → SimplexCategory)ᵒᵖ)

/-- The Segal squares of the levels of a suspension are pullback squares: a simplex of the level
`m + l` is a pair of simplices of the levels `m` and `l` with the same image in the level
`0`. -/
theorem isPullback_suspension_curry_map (m l : ℕ) :
    IsPullback
      (((suspension.obj Z).curry.map (subinterval (n := m + l) 0 m (by omega)).op).app k)
      (((suspension.obj Z).curry.map (subinterval (n := m + l) m l le_rfl).op).app k)
      (((suspension.obj Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op).app k)
      (((suspension.obj Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op).app k) := by
  refine isPullback_of_forall_app
    (congrArg (fun t => t.app k) (map_subinterval_comp_map_const (suspension.obj Z).curry m l))
    (fun j s t h₁ h₂ => ?_) (fun j x y h => ?_)
  · have hc : s.1.1.down = t.1.1.down :=
      hom_ext_of_subinterval (congrArg (fun p => p.1.1.down) h₁)
        (congrArg (fun p => p.1.1.down) h₂)
    refine SuspensionSimplex.ext hc ?_
    by_cases hs : IsConstantMap s.1.1.down
    · exact (s.2.2 hs).trans (t.2.2 (hc ▸ hs)).symm
    · have z₁ := congrArg (fun p => p.1.2) h₁
      have z₂ := congrArg (fun p => p.1.2) h₂
      simp only [suspension_curry_map_snd] at z₁ z₂
      rw [← hc] at z₁ z₂
      by_cases hf : IsConstantMap (subinterval (n := m + l) 0 m (by omega) ≫ s.1.1.down)
      · have hb : ¬ IsConstantMap (subinterval (n := m + l) m l le_rfl ≫ s.1.1.down) :=
          fun hb => hs (isConstantMap_of_subinterval hf hb)
        rwa [if_neg hb, if_neg hb] at z₂
      · rwa [if_neg hf, if_neg hf] at z₁
  · have hxy : x.1.1.down.toOrderHom (Fin.last m) = y.1.1.down.toOrderHom 0 :=
      congrArg (fun p => p.1.1.down.toOrderHom 0) h
    have hz : (if IsConstantMap x.1.1.down then y.1.2 else x.1.2) = none ↔
        IsConstantMap (glueToOne x.1.1.down y.1.1.down hxy) := by
      refine Iff.trans ?_ (isConstantMap_glueToOne_iff _ _ hxy).symm
      by_cases hx : IsConstantMap x.1.1.down
      · exact (iff_of_eq (congrArg (fun o => o = none) (if_pos hx))).trans
          (y.2.trans ⟨fun h' => ⟨hx, h'⟩, fun h' => h'.2⟩)
      · exact (iff_of_eq (congrArg (fun o => o = none) (if_neg hx))).trans
          ⟨fun h' => absurd (x.2.1 h') hx, fun h' => absurd h'.1 hx⟩
    have e₁ := congrArg IsConstantMap (subinterval_zero_comp_glueToOne _ _ hxy)
    have e₂ := congrArg IsConstantMap (subinterval_comp_glueToOne _ _ hxy)
    let t : (((suspension.obj Z).curry.obj (op ⦋m + l⦌)).obj k).obj j :=
      ⟨(⟨glueToOne x.1.1.down y.1.1.down hxy⟩,
        if IsConstantMap x.1.1.down then y.1.2 else x.1.2), hz⟩
    refine ⟨t, ?_, ?_⟩
    · refine SuspensionSimplex.ext (subinterval_zero_comp_glueToOne _ _ hxy) ?_
      refine (suspension_curry_map_snd Z (subinterval (n := m + l) 0 m (by omega)) k j t).trans ?_
      show (if IsConstantMap (subinterval (n := m + l) 0 m (by omega) ≫
        glueToOne x.1.1.down y.1.1.down hxy) then none
          else if IsConstantMap x.1.1.down then y.1.2 else x.1.2) = x.1.2
      by_cases hx : IsConstantMap x.1.1.down
      · exact (if_pos (e₁.mpr hx)).trans (x.2.2 hx).symm
      · exact (if_neg fun h' => hx (e₁.mp h')).trans (if_neg hx)
    · refine SuspensionSimplex.ext (subinterval_comp_glueToOne _ _ hxy) ?_
      refine (suspension_curry_map_snd Z (subinterval (n := m + l) m l le_rfl) k j t).trans ?_
      show (if IsConstantMap (subinterval (n := m + l) m l le_rfl ≫
        glueToOne x.1.1.down y.1.1.down hxy) then none
          else if IsConstantMap x.1.1.down then y.1.2 else x.1.2) = y.1.2
      by_cases hy : IsConstantMap y.1.1.down
      · exact (if_pos (e₂.mpr hy)).trans (y.2.2 hy).symm
      · exact (if_neg fun h' => hy (e₂.mp h')).trans
          (if_pos (isConstantMap_of_not_isConstantMap hxy hy))

/-- The levels `(m, k)` of the suspension of `Z`, for a fixed multi-index `k`, form a Segal
space when the level `k` of `Z` is a Kan complex: they are Kan complexes, the level `0` has
only constant paths, and the Segal squares are pullback squares. -/
theorem isSegalSpace_suspension_curry_comp_evaluation [SSet.KanComplex (Z.obj k)] :
    IsSegalSpace ((suspension.obj Z).curry ⋙ (evaluation _ _).obj k) := by
  have hK : ∀ a : ℕ,
      SSet.KanComplex (((suspension.obj Z).curry ⋙ (evaluation _ _).obj k) _⦋a⦌) := fun a =>
    @kanComplex_suspensionLevel _ Z ((consFunctor n).obj (⦋a⦌, k.unop))
      ‹SSet.KanComplex (Z.obj k)›
  refine ⟨hK, fun m l => ?_⟩
  have := hK m
  have := hK l
  have := hK 0
  have sq := isPullback_suspension_curry_map Z k m l
  have := isIso_hoPullback_lift_of_isPullback (hasConstantPaths_suspension_zero Z k) sq
  exact .of_isWeakEquivalence_lift sq.w (isWeakEquivalence_of_isIso _)

end Segal

/-- The suspension of a Kan complex, the simplicial space with two objects `0` and `1` whose
arrows from `0` to `1` form the Kan complex, is a 1-fold Segal space. -/
theorem isNFoldSegal_suspension (Z : NUpleSimplicialSpace.{u} 0)
    [SSet.KanComplex (Z.obj (op (zeroIndex 0)))] : IsNFoldSegal (suspension.obj Z) := by
  have h := isSegalSpace_suspension_curry_comp_evaluation Z (op (zeroIndex 0))
  rw [curry_comp_evaluation (suspension.obj Z) (zeroIndex 0) ⦋0⦌] at h
  exact ((isNFoldSegal_ofSimplicial_iff _).2 h).of_iso (ofSimplicialSliceIso _ _)

end NUpleSimplicialSpace

end HigherCat
