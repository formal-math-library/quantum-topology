import Canon.Lemmas.LatticeConjectures.Skein.Reflection.NetPoints
import Canon.Lemmas.LatticeConjectures.Skein.Reflection.WordRenaming

/-!
# The families of the vertices of reflected curves

The open vertex of a root of the reflected curves has the words, labels, cups and caps of that of
the root, with fusion and splitting exchanged where `σ` holds, so it is the same family.

## Main results

* `LatticeConjectures.Reflection.netBundle_curves`: the bundles of the edges are the same.
* `LatticeConjectures.Reflection.netFamily_curves`: so are the families of the roots.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB LatticeConjectures.Modular

namespace LatticeConjectures.Reflection

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- Open vertices of equal words and equal caps. -/
theorem openFamily_heq (B : T.Braiding) {Zr Zr' : T.Obj}
    {R R' K₀ K₀' A A' K₁ K₁' Bl Bl' K₂ K₂' : T.Obj × T.Obj}
    (hZ : Zr' = Zr) (hR : R' = R) (h₀ : K₀' = K₀) (hA : A' = A) (h₁ : K₁' = K₁) (hB : Bl' = Bl)
    (h₂ : K₂' = K₂)
    {e : letI := B.braidedCategory; Zr ⊗ (tensor T.Obj).obj R ⟶ 𝟙_ T.Obj}
    {e' : letI := B.braidedCategory; Zr' ⊗ (tensor T.Obj).obj R' ⟶ 𝟙_ T.Obj}
    {n : 𝟙_ (T.Obj × T.Obj) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (Bl ⊗ K₂))))}
    {n' : 𝟙_ (T.Obj × T.Obj) ⟶ R' ⊗ (K₀' ⊗ (A' ⊗ (K₁' ⊗ (Bl' ⊗ K₂'))))}
    {κ₀ : letI := B.braidedCategory; (tensor T.Obj).obj K₀ ⟶ 𝟙_ T.Obj}
    {κ₀' : letI := B.braidedCategory; (tensor T.Obj).obj K₀' ⟶ 𝟙_ T.Obj}
    {κ₁ : letI := B.braidedCategory; (tensor T.Obj).obj K₁ ⟶ 𝟙_ T.Obj}
    {κ₁' : letI := B.braidedCategory; (tensor T.Obj).obj K₁' ⟶ 𝟙_ T.Obj}
    {κ₂ : letI := B.braidedCategory; (tensor T.Obj).obj K₂ ⟶ 𝟙_ T.Obj}
    {κ₂' : letI := B.braidedCategory; (tensor T.Obj).obj K₂' ⟶ 𝟙_ T.Obj}
    (he : HEq e' e) (hn : HEq n' n) (k₀ : HEq κ₀' κ₀) (k₁ : HEq κ₁' κ₁) (k₂ : HEq κ₂' κ₂) :
    HEq (openFamily B Zr' e' n' κ₀' κ₁' κ₂') (openFamily B Zr e n κ₀ κ₁ κ₂) := by
  subst hZ hR h₀ hA h₁ hB h₂
  cases he
  cases hn
  cases k₀
  cases k₁
  cases k₂
  rfl

/-- Morphisms of sheeted objects agree sheet by sheet. -/
theorem sheeted_heq {x y x' y' z w z' w' : T.Obj} (hx : x' = x) (hy : y' = y) (hz : z' = z)
    (hw : w' = w) {f : x ⟶ z} {g : y ⟶ w} {f' : x' ⟶ z'} {g' : y' ⟶ w'} (hf : HEq f' f)
    (hg : HEq g' g) :
    HEq ((f', g') : ((x', y') : T.Obj × T.Obj) ⟶ (z', w'))
      ((f, g) : ((x, y) : T.Obj × T.Obj) ⟶ (z, w)) := by
  subst hx hy hz hw
  cases hf
  cases hg
  rfl

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} (σ : V → Bool) {P : Type*} (L : PlaquetteCurves Γ P)
  (hσ : ∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d)) (act : P → Bool) (lab : P → M)
include hσ

/-- A renamed word has the same object for the labels of the reflected curves. -/
theorem pointsObj_turnPoint (l : List (Γ.SidePoint L.mid L.corner)) :
    pointsObj T (pointLabel (curves σ L hσ) lab) (l.map (turnPoint σ L)) =
      pointsObj T (pointLabel L lab) l := by
  rw [pointsObj, pointsObj, wordObj_map, ← pointLabel_turnPoint σ L hσ lab]

/-- The word of the bundle of an edge, reflected. -/
theorem bundleWord_turnPoint (dir : E → D) (e : E) :
    bundleWord (curves σ L hσ) act (branch Γ σ dir) e =
      fun t => (bundleWord L act dir e t).map (turnPoint σ L) := by
  funext t
  rw [bundleWord, bundleWord, edgeWord_turnPoint σ L hσ, selectPoints_map_turnPoint σ L hσ]

/-- The word of a corner in one sheet, reflected. -/
theorem cornerSheet_turnPoint (r : D) (out : Bool) (i : Fin 3) :
    cornerSheet (curves σ L hσ) act r (xor out (σ (Γ.vert r))) i =
      fun t => (cornerSheet L act r out i t).map (turnPoint σ L) := by
  funext t
  cases t <;>
    simp [cornerSheet, cornerWord_turnPoint hσ, Function.comp_def, turnPoint_joinPoint σ L hσ]

variable (T) in
/-- The sheeted object of renamed words is that of the words. -/
theorem sheetPair_turnPoint {w : Bool → List (Γ.SidePoint L.mid L.corner)}
    {w' : Bool → List ((map Γ σ).SidePoint L.mid (corner Γ σ L.corner))}
    (h : w' = fun t => (w t).map (turnPoint σ L)) :
    sheetPair (curves σ L hσ) T lab w' = sheetPair L T lab w := by
  subst h
  exact congrArg₂ Prod.mk (pointsObj_turnPoint σ L hσ lab _) (pointsObj_turnPoint σ L hσ lab _)

variable (T) in
/-- Reflection keeps the bundle of an edge. -/
theorem netBundle_curves (dir : E → D) (e : E) :
    netBundle (curves σ L hσ) act (branch Γ σ dir) T lab e = netBundle L act dir T lab e :=
  congrArg (tensor T.Obj).obj
    (sheetPair_turnPoint T σ L hσ lab (bundleWord_turnPoint σ L hσ act dir e))

/-- The cups of six words are those of the turned words. -/
theorem heq_wordCups_sixSplit_turnPoint {r : D} {out : Bool}
    (pt₀ : Γ.SidePoint L.mid L.corner → M × Bool)
    (hpt : (fun a => pointLabel (curves σ L hσ) lab (turnPoint σ L a)) = pt₀)
    (hσ₀ : ∀ a, pt₀ (vertexChord L out a) = opposite (pt₀ a))
    (l₁ l₂ l₃ l₄ l₅ l₆ : List (Γ.SidePoint L.mid L.corner))
    {m₁ m₂ m₃ m₄ m₅ m₆ : List ((map Γ σ).SidePoint L.mid (corner Γ σ L.corner))}
    (h₁ : m₁ = l₁.map (turnPoint σ L)) (h₂ : m₂ = l₂.map (turnPoint σ L))
    (h₃ : m₃ = l₃.map (turnPoint σ L)) (h₄ : m₄ = l₄.map (turnPoint σ L))
    (h₅ : m₅ = l₅.map (turnPoint σ L)) (h₆ : m₆ = l₆.map (turnPoint σ L))
    (hnd : (l₁ ++ (l₂ ++ (l₃ ++ (l₄ ++ (l₅ ++ l₆))))).Nodup)
    (hql : ∀ a ∈ l₁ ++ (l₂ ++ (l₃ ++ (l₄ ++ (l₅ ++ l₆)))),
      vertexChord (curves σ L hσ) (xor out (σ (Γ.vert r))) (turnPoint σ L a) =
        turnPoint σ L (vertexChord L out a))
    (hex : ∃ f, IsCups (obj := fun a => pointObj T (pt₀ a)) (vertexChord L out) (cupAt hσ₀)
      (l₁ ++ (l₂ ++ (l₃ ++ (l₄ ++ (l₅ ++ l₆))))) f) :
    HEq (wordCups (T := T)
        (pointLabel_vertexChord (L := curves σ L hσ) lab (xor out (σ (Γ.vert r))))
        (m₁ ++ (m₂ ++ (m₃ ++ (m₄ ++ (m₅ ++ m₆))))) ≫ sixSplit _ m₁ m₂ m₃ m₄ m₅ m₆)
      (wordCups (T := T) (pt := pt₀) hσ₀ (l₁ ++ (l₂ ++ (l₃ ++ (l₄ ++ (l₅ ++ l₆))))) ≫
        sixSplit _ l₁ l₂ l₃ l₄ l₅ l₆) := by
  subst hpt h₁ h₂ h₃ h₄ h₅ h₆
  have hm : l₁.map (turnPoint σ L) ++ (l₂.map (turnPoint σ L) ++ (l₃.map (turnPoint σ L) ++
      (l₄.map (turnPoint σ L) ++ (l₅.map (turnPoint σ L) ++ l₆.map (turnPoint σ L))))) =
      (l₁ ++ (l₂ ++ (l₃ ++ (l₄ ++ (l₅ ++ l₆))))).map (turnPoint σ L) := by simp
  have hwc : ∀ m, m = (l₁ ++ (l₂ ++ (l₃ ++ (l₄ ++ (l₅ ++ l₆))))).map (turnPoint σ L) →
      HEq (wordCups (T := T)
          (pointLabel_vertexChord (L := curves σ L hσ) lab (xor out (σ (Γ.vert r)))) m)
        (wordCups (T := T)
          (pt := fun a => pointLabel (curves σ L hσ) lab (turnPoint σ L a)) hσ₀
          (l₁ ++ (l₂ ++ (l₃ ++ (l₄ ++ (l₅ ++ l₆)))))) := by
    rintro m rfl
    exact wordCups_map (turnPoint σ L) hσ₀ _ (turnPoint_injective σ L hσ) hnd hex hql
  refine heq_comp rfl ?_ ?_ (hwc _ hm) (sixSplit_map (turnPoint σ L) _ _ _ _ _ _ _)
  · rw [pointsObj, pointsObj, hm, wordObj_map]
  · simp only [wordObj_map]

/-- Reflection keeps the family of a root, with fusion and splitting exchanged where `σ` holds. -/
theorem netFamily_curves (B : T.Braiding) {dir : E → D} (hdir : Γ.IsBranching dir) {r : D}
    (hr : Γ.IsRoot dir r) {out : Bool} (hout : dir (Γ.edge r) = r ↔ out = true) :
    HEq (netFamily (curves σ L hσ) act (branch Γ σ dir) lab B r (xor out (σ (Γ.vert r))))
      (netFamily L act dir lab B r out) := by
  have hl := legs_branch hdir L.trivalent hσ r
  have hq := fun a => (turnPoint_joinPoint σ L hσ a).symm
  have hbw := bundleWord_turnPoint σ L hσ act dir
  have hcw := cornerSheet_turnPoint σ L hσ act r out
  have hpl := pointLabel_turnPoint σ L hσ lab
  have hrim : ∀ i, HEq
      (rimCap (pointLabel_joinPoint (L := curves σ L hσ) lab) B
        (cornerWord (curves σ L hσ) act r (xor out (σ (Γ.vert r))) i))
      (rimCap (pointLabel_joinPoint (L := L) lab) B (cornerWord L act r out i)) := by
    intro i
    rw [cornerWord_turnPoint hσ]
    have key : ∀ (pt₀ : Γ.SidePoint L.mid L.corner → M × Bool)
        (_ : (fun a => pointLabel (curves σ L hσ) lab (turnPoint σ L a)) = pt₀)
        (hσ₀ : ∀ a, pt₀ (joinPoint a) = opposite (pt₀ a)),
        HEq (rimCap (pointLabel_joinPoint (L := curves σ L hσ) lab) B
            ((cornerWord L act r out i).map (turnPoint σ L)))
          (rimCap (pt := pt₀) hσ₀ B (cornerWord L act r out i)) := by
      rintro _ rfl hσ₀
      exact rimCap_map (turnPoint σ L) hq hσ₀ _ B _
    exact key _ hpl _
  have hbundle : HEq
      (bundleCap (pointLabel_joinPoint (L := curves σ L hσ) lab) B
        (bundleWord (curves σ L hσ) act (branch Γ σ dir) (Γ.edge r)))
      (bundleCap (pointLabel_joinPoint (L := L) lab) B (bundleWord L act dir (Γ.edge r))) := by
    rw [hbw]
    have key : ∀ (pt₀ : Γ.SidePoint L.mid L.corner → M × Bool)
        (_ : (fun a => pointLabel (curves σ L hσ) lab (turnPoint σ L a)) = pt₀)
        (hσ₀ : ∀ a, pt₀ (joinPoint a) = opposite (pt₀ a)),
        HEq (bundleCap (pointLabel_joinPoint (L := curves σ L hσ) lab) B
            fun t => (bundleWord L act dir (Γ.edge r) t).map (turnPoint σ L))
          (bundleCap (pt := pt₀) hσ₀ B (bundleWord L act dir (Γ.edge r))) := by
      rintro _ rfl hσ₀
      exact bundleCap_map (turnPoint σ L) hq hσ₀ _ B _
    exact key _ hpl _
  have hroot : (fun t => ((bundleWord (curves σ L hσ) act (branch Γ σ dir)
      ((map Γ σ).edge r) t).map joinPoint).reverse) =
      fun t =>
        (((bundleWord L act dir (Γ.edge r) t).map joinPoint).reverse).map (turnPoint σ L) := by
    funext t
    rw [show (map Γ σ).edge r = Γ.edge r from rfl, hbw]
    simp [List.map_reverse, Function.comp_def, turnPoint_joinPoint σ L hσ]
  have hleg : ∀ d, bundleWord (curves σ L hσ) act (branch Γ σ dir) ((map Γ σ).edge d) =
      fun t => (bundleWord L act dir (Γ.edge d) t).map (turnPoint σ L) := fun d => hbw _
  have hfirst : bundleWord (curves σ L hσ) act (branch Γ σ dir)
        ((map Γ σ).edge ((map Γ σ).firstLeg (branch Γ σ dir) r)) =
      fun t => (bundleWord L act dir (Γ.edge (Γ.firstLeg dir r)) t).map (turnPoint σ L) := by
    rw [hl.1]
    exact hleg _
  have hsecond : bundleWord (curves σ L hσ) act (branch Γ σ dir)
        ((map Γ σ).edge ((map Γ σ).secondLeg (branch Γ σ dir) r)) =
      fun t => (bundleWord L act dir (Γ.edge (Γ.secondLeg dir r)) t).map (turnPoint σ L) := by
    rw [hl.2]
    exact hleg _
  have hsheet : ∀ {w : Bool → List (Γ.SidePoint L.mid L.corner)}
      {w' : Bool → List ((map Γ σ).SidePoint L.mid (corner Γ σ L.corner))},
      w' = (fun t => (w t).map (turnPoint σ L)) →
      sheetPair (curves σ L hσ) T lab w' = sheetPair L T lab w :=
    sheetPair_turnPoint T σ L hσ lab
  refine openFamily_heq B (netBundle_curves T σ L hσ act lab dir _) (hsheet hroot) (hsheet (hcw 0))
    (hsheet hfirst) (hsheet (hcw 1))
    (hsheet hsecond) (hsheet (hcw 2)) hbundle ?_ (hrim 0) (hrim 1) (hrim 2)
  -- the cups of the two sheets
  have hone : ∀ t, HEq
      (wordCups (T := T) (pointLabel_vertexChord (L := curves σ L hσ) lab (xor out (σ (Γ.vert r))))
          (vertexWord (curves σ L hσ) act (branch Γ σ dir) r (xor out (σ (Γ.vert r))) t) ≫
        sixSplit _ _ _ _ _ _ _)
      (wordCups (T := T) (pointLabel_vertexChord (L := L) lab out)
          (vertexWord L act dir r out t) ≫ sixSplit _ _ _ _ _ _ _) := by
    intro t
    obtain ⟨hnd, hcups⟩ :=
      isCups_vertexCups (L := L) (act := act) (T := T) (lab := lab) hdir hr hout t
    have hql : ∀ a ∈ vertexWord L act dir r out t,
        vertexChord (curves σ L hσ) (xor out (σ (Γ.vert r))) (turnPoint σ L a) =
          turnPoint σ L (vertexChord L out a) := by
      intro a ha
      have hv : σ (Γ.vert a.1) = σ (Γ.vert r) := by
        rw [vertexWord_eq hdir hr hout] at ha
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
        have hy' : Γ.vert y.1 = Γ.vert r := (mem_hexagonWord.1 (List.mem_filter.1 hy).1).1
        cases out
        · exact congrArg σ hy'
        · exact (vert_joinPoint σ L hσ y).trans (congrArg σ hy')
      rw [← hv]
      exact vertexChord_turnPoint σ L hσ out a
    exact heq_wordCups_sixSplit_turnPoint σ L hσ lab _ hpl _ _ _ _ _ _ _ (congrFun hroot t)
      (congrFun (hcw 0) t) (congrFun hfirst t) (congrFun (hcw 1) t)
      (congrFun hsecond t) (congrFun (hcw 2) t) hnd hql ⟨_, hcups⟩
  refine sheeted_heq rfl rfl ?_ ?_ (hone false) (hone true)
  all_goals
    rw [hsheet hroot, hsheet (hcw 0), hsheet hfirst, hsheet (hcw 1), hsheet hsecond,
      hsheet (hcw 2)]

end LatticeConjectures.Reflection
