import Canon.Lemmas.LatticeConjectures.Skein.Reflection.NetKernel
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetCongr

/-!
# The families of a part of the graph see the curves of that part alone

When `σ` is constant along edges every curve lies where `σ` has one value. So the bundles and
families of that part depend only on the labels of its curves.

## Main results

* `LatticeConjectures.Reflection.curveSide_pointCurve`: a curve stays in one part.
* `LatticeConjectures.Reflection.netBundle_congr_side`,
  `LatticeConjectures.Reflection.netFamily_congr_side`: labels elsewhere do not matter.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB LatticeConjectures.Modular

namespace LatticeConjectures.Reflection

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} (σ : V → Bool) {P : Type*} (L : PlaquetteCurves Γ P)

/-- The part in which a curve runs. -/
def curveSide (p : P) : Bool :=
  σ (Γ.vert (L.start p).1)

variable (hσ : ∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d))
include hσ

/-- A point lies in the part of its curve. -/
theorem curveSide_pointCurve (x : Γ.SidePoint L.mid L.corner) :
    curveSide σ L (pointCurve L x) = σ (Γ.vert x.1) := by
  rcases entersAt_pointCurve x with h | h
  · exact (vert_of_entersAt σ L hσ h).symm
  · rw [curveSide, ← vert_of_entersAt σ L hσ h, L.chord_vert]

variable {σ L}

omit [DecidableEq D] in
/-- An edge lies in the part of each of its darts. -/
theorem vert_dir {dir : E → D} (hdir : Γ.IsBranching dir) (d : D) :
    σ (Γ.vert (dir (Γ.edge d))) = σ (Γ.vert d) := by
  rcases (Γ.edge_eq_iff d (dir (Γ.edge d))).1 (hdir.1 _).symm with h | h
  · rw [h]
  · rw [h, hσ]

/-- The selected points of a word in one part see the selection of that part alone. -/
theorem selectPoints_eq_of_side {act act' : P → Bool} {i : Bool}
    (h : ∀ p, curveSide σ L p = i → act p = act' p) {l : List (Γ.SidePoint L.mid L.corner)}
    (hl : ∀ x ∈ l, σ (Γ.vert x.1) = i) :
    selectPoints L act l = selectPoints L act' l :=
  List.filter_congr fun x hx => h _ ((curveSide_pointCurve σ L hσ x).trans (hl x hx))

/-- The word of a bundle sees the selection of its part alone. -/
theorem bundleWord_eq_of_side {act act' : P → Bool} {i : Bool}
    (h : ∀ p, curveSide σ L p = i → act p = act' p) {dir : E → D} {e : E}
    (he : σ (Γ.vert (dir e)) = i) : bundleWord L act dir e = bundleWord L act' dir e :=
  funext fun t => selectPoints_eq_of_side hσ h (l := edgeWord L dir e t) fun x hx => by
    rw [(mem_sideWord.1 hx).1, he]

/-- The word of a corner sees the selection of its part alone. -/
theorem cornerWord_eq_of_side {act act' : P → Bool} {i : Bool}
    (h : ∀ p, curveSide σ L p = i → act p = act' p) {r : D} (hr : σ (Γ.vert r) = i)
    (out : Bool) (k : Fin 3) : cornerWord L act r out k = cornerWord L act' r out k :=
  selectPoints_eq_of_side hσ h fun x hx => by
    rw [(mem_sideWord.1 hx).1, ← hr]
    congr 1
    fin_cases k <;> cases out <;> simp [wordCorner, Γ.vert_rot_apply]

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

omit hσ in
/-- A family of six words, read in equal words. -/
theorem netFamily_heq_of_words {act act' : P → Bool} {dir : E → D} (lab : P → M) (B : T.Braiding)
    {r : D} {out : Bool}
    (h₀ : bundleWord L act dir (Γ.edge r) = bundleWord L act' dir (Γ.edge r))
    (h₁ : bundleWord L act dir (Γ.edge (Γ.firstLeg dir r)) =
      bundleWord L act' dir (Γ.edge (Γ.firstLeg dir r)))
    (h₂ : bundleWord L act dir (Γ.edge (Γ.secondLeg dir r)) =
      bundleWord L act' dir (Γ.edge (Γ.secondLeg dir r)))
    (hc : ∀ k, cornerWord L act r out k = cornerWord L act' r out k) :
    netFamily L act dir lab B r out ≍ netFamily L act' dir lab B r out := by
  have hs : ∀ k, cornerSheet L act r out k = cornerSheet L act' r out k := fun k => by
    funext t
    cases t <;> simp [cornerSheet, hc]
  have hR : (fun t => ((bundleWord L act dir (Γ.edge r) t).map joinPoint).reverse) =
      fun t => ((bundleWord L act' dir (Γ.edge r) t).map joinPoint).reverse := by rw [h₀]
  have cups : ∀ {l₁ l₂ l₃ l₄ l₅ l₆ m₁ m₂ m₃ m₄ m₅ m₆ : List (Γ.SidePoint L.mid L.corner)},
      l₁ = m₁ → l₂ = m₂ → l₃ = m₃ → l₄ = m₄ → l₅ = m₅ → l₆ = m₆ →
      wordCups (T := T) (pointLabel_vertexChord (L := L) lab out)
          (l₁ ++ (l₂ ++ (l₃ ++ (l₄ ++ (l₅ ++ l₆))))) ≫ sixSplit _ l₁ l₂ l₃ l₄ l₅ l₆ ≍
        wordCups (T := T) (pointLabel_vertexChord (L := L) lab out)
          (m₁ ++ (m₂ ++ (m₃ ++ (m₄ ++ (m₅ ++ m₆))))) ≫ sixSplit _ m₁ m₂ m₃ m₄ m₅ m₆ := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
    rfl
  refine openFamily_heq B
    (congrArg (fun w => (tensor T.Obj).obj (sheetPair L T lab w)) h₀)
    (congrArg (sheetPair L T lab) hR)
    (congrArg (sheetPair L T lab) (hs 0)) (congrArg (sheetPair L T lab) h₁)
    (congrArg (sheetPair L T lab) (hs 1)) (congrArg (sheetPair L T lab) h₂)
    (congrArg (sheetPair L T lab) (hs 2)) ?_ ?_
    (congr_arg_heq (fun w => rimCap (T := T) (pointLabel_joinPoint (L := L) lab) B w) (hc 0))
    (congr_arg_heq (fun w => rimCap (T := T) (pointLabel_joinPoint (L := L) lab) B w) (hc 1))
    (congr_arg_heq (fun w => rimCap (T := T) (pointLabel_joinPoint (L := L) lab) B w) (hc 2))
  · exact congr_arg_heq (fun w => bundleCap (T := T) (pointLabel_joinPoint (L := L) lab) B w) h₀
  · refine sheeted_heq ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first
        | rfl
        | (simp only [h₀, h₁, h₂, hs])
        | exact cups (congrFun hR _) (congrFun (hs 0) _) (congrFun h₁ _) (congrFun (hs 1) _)
            (congrFun h₂ _) (congrFun (hs 2) _)

variable {lab lab' : P → M} {i : Bool} (h : ∀ p, curveSide σ L p = i → lab p = lab' p)
  (act : P → Bool) {dir : E → D}
include h

omit [Fintype M] [DecidableEq M] hσ in
/-- The selection cut down to a part sees the labels of that part alone. -/
theorem eq_of_selected_side (p : P) (hp : (act p && curveSide σ L p == i) = true) :
    lab p = lab' p := by
  rw [Bool.and_eq_true, beq_iff_eq] at hp
  exact h p hp.2

variable (T) in
/-- **The bundle on an edge sees the labels of its part alone.** -/
theorem netBundle_congr_side {e : E} (he : σ (Γ.vert (dir e)) = i) :
    netBundle L act dir T lab e = netBundle L act dir T lab' e := by
  have hw := bundleWord_eq_of_side hσ (i := i) (act := act)
    (act' := fun p => act p && curveSide σ L p == i)
    (fun p (hp : curveSide σ L p = i) => by simp [hp]) he
  have := netBundle_congr (T := T) (dir := dir) L (eq_of_selected_side h act) e
  simp only [netBundle, hw] at this ⊢
  exact this

/-- **The family of a root sees the labels of its part alone.** -/
theorem netFamily_congr_side (B : T.Braiding) (hdir : Γ.IsBranching dir) {r : D}
    (hr : σ (Γ.vert r) = i) (out : Bool) :
    netFamily L act dir lab B r out ≍ netFamily L act dir lab' B r out := by
  have hs : ∀ p, curveSide σ L p = i → act p = (act p && curveSide σ L p == i) :=
    fun p hp => by simp [hp]
  have he : ∀ d, σ (Γ.vert d) = i → bundleWord L act dir (Γ.edge d) =
      bundleWord L (fun p => act p && curveSide σ L p == i) dir (Γ.edge d) := fun d hd =>
    bundleWord_eq_of_side hσ hs ((vert_dir hσ hdir d).trans hd)
  have hc := fun k => cornerWord_eq_of_side hσ hs hr out k
  have h₁ := he _ ((congrArg σ (vert_legs (dir := dir) r).1).trans hr)
  have h₂ := he _ ((congrArg σ (vert_legs (dir := dir) r).2).trans hr)
  exact ((netFamily_heq_of_words lab B (he r hr) h₁ h₂ hc).trans
    (netFamily_heq L (eq_of_selected_side h act) B r out)).trans
    (netFamily_heq_of_words lab' B (he r hr) h₁ h₂ hc).symm

end LatticeConjectures.Reflection
