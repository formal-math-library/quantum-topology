import Canon.Lemmas.InfinityCat.CoreflectionFibre
import Canon.Lemmas.InfinityCat.RightFibrationSpheres
import Canon.Lemmas.InfinityCat.Stable.ArrowFillers
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Lifting families of arrows to arms

Let `h` be a final cone with apex `w` over a cospan of edges `z ⟶ y ⟵ z'` of a quasicategory with
`z` and `z'` final, and `v` an object with at most one homotopy class of arrows to `y`.  Families
of arrows from `v` to `y` lift to arms over `z ⟶ y`: on a point by composing through `z`, on a
simplex by contracting it to its first vertex, filling the sphere of cones there with spheres of
arrows to `w`, and moving back.

## Main results

* `InfinityCat.hasArmLift_zero`, `InfinityCat.hasArmLift_succ`: the lifting.
* `InfinityCat.arrowsFill_zero`, `InfinityCat.arrowsFill_one`: spheres of dimension at most `0`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {C X : SSet.{u}} {v : C _⦋0⦌}

/-- Families of arrows from `v` to the target of `e` lift to arms over `e` relative to the
boundary of `Δ[n]`. -/
def HasArmLift (v : C _⦋0⦌) (e : Δ[1] ⟶ C) (n : ℕ) : Prop :=
  ∀ H : Δ[n] ⊗ Δ[1] ⟶ C, ι₀ ≫ H = SSet.const v →
    ι₁ ≫ H = SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) →
    ∀ G : ((∂Δ[n] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, IsArm v e G →
      ι₁ ≫ G = ∂Δ[n].ι ▷ Δ[1] ≫ H →
      ∃ W, IsArm v e W ∧ ι₁ ≫ W = H ∧ (∂Δ[n].ι ▷ Δ[1]) ▷ Δ[1] ≫ W = G

/-- The edge of a map out of the interval, between given ends. -/
def edgeOfMap (r : Δ[1] ⟶ C) {a b : C _⦋0⦌} (h₀ : r.app _ (stdSimplex.obj₀Equiv.symm 0) = a)
    (h₁ : r.app _ (stdSimplex.obj₀Equiv.symm 1) = b) : Edge a b :=
  Edge.mk (SSet.yonedaEquiv r) ((δ_yonedaEquiv_eq_app r 1).trans h₀)
    ((δ_yonedaEquiv_eq_app r 0).trans h₁)

/-- The map out of the interval of the edge of such a map. -/
theorem symm_edgeOfMap (r : Δ[1] ⟶ C) {a b : C _⦋0⦌}
    (h₀ : r.app _ (stdSimplex.obj₀Equiv.symm 0) = a)
    (h₁ : r.app _ (stdSimplex.obj₀Equiv.symm 1) = b) :
    SSet.yonedaEquiv.symm (edgeOfMap r h₀ h₁).edge = r :=
  Equiv.symm_apply_apply _ _

/-- The ends of the map out of the interval of an edge. -/
theorem yonedaEquiv_symm_edge_app {a b : C _⦋0⦌} (f : Edge a b) :
    (SSet.yonedaEquiv.symm f.edge).app _ (stdSimplex.obj₀Equiv.symm 0) = a ∧
      (SSet.yonedaEquiv.symm f.edge).app _ (stdSimplex.obj₀Equiv.symm 1) = b := by
  refine ⟨?_, ?_⟩
  · refine (δ_yonedaEquiv_eq_app (SSet.yonedaEquiv.symm f.edge) 1).symm.trans ?_
    rw [Equiv.apply_symm_apply, f.src_eq]
  · refine (δ_yonedaEquiv_eq_app (SSet.yonedaEquiv.symm f.edge) 0).symm.trans ?_
    rw [Equiv.apply_symm_apply, f.tgt_eq]

/-- The square with a degenerate first side on two composable edges. -/
noncomputable def armCollapse : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  mapOfPair ⟨fun x => if x.1 = 0 then 0 else if x.2 = 0 then 1 else 2, by
    have : ∀ a b a' b' : Fin 2, a ≤ a' → b ≤ b' →
        (if a = 0 then (0 : Fin 3) else if b = 0 then 1 else 2) ≤
          (if a' = 0 then (0 : Fin 3) else if b' = 0 then 1 else 2) := by decide
    exact fun x y h => this _ _ _ _ h.1 h.2⟩

/-- The square with a degenerate first side, in the other order of coordinates. -/
noncomputable def endCollapse : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  mapOfPair ⟨fun x => if x.2 = 0 then (if x.1 = 0 then 0 else 1) else 2, by
    have : ∀ a b a' b' : Fin 2, a ≤ a' → b ≤ b' →
        (if b = 0 then (if a = 0 then (0 : Fin 3) else 1) else 2) ≤
          (if b' = 0 then (if a' = 0 then (0 : Fin 3) else 1) else 2) := by decide
    exact fun x y h => this _ _ _ _ h.1 h.2⟩

variable [Quasicategory C] {e : Δ[1] ⟶ C}

/-- An arrow to the target of `e` lifts to an arm over a point, if the source of `e` is final
and arrows from `v` to the target are homotopic. -/
theorem exists_arm_point
    (hz : IsStronglyFinal (e.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hsub : ∀ a b : Edge v (e.app _ (stdSimplex.obj₀Equiv.symm 1)),
      HomotopyCategory.homMk a.toTruncated = HomotopyCategory.homMk b.toTruncated)
    (r : Δ[1] ⟶ C) (hr₀ : r.app _ (stdSimplex.obj₀Equiv.symm 0) = v)
    (hr₁ : r.app _ (stdSimplex.obj₀Equiv.symm 1) = e.app _ (stdSimplex.obj₀Equiv.symm 1)) :
    ∃ W : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, IsArm v e W ∧ ι₁ ≫ W = snd _ _ ≫ r := by
  obtain ⟨b⟩ := hz.nonempty_edge v
  let eE := edgeOfMap e rfl rfl
  let rE := edgeOfMap r hr₀ hr₁
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk b.toTruncated ≫ HomotopyCategory.homMk eE.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff b eE rE).2 (hc.symm.trans (hsub c rE))
  let τ : Δ[2] ⟶ C := SSet.yonedaEquiv.symm s.simplex
  have h₂ : SSet.stdSimplex.δ (2 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm b.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂]
  have h₀ : SSet.stdSimplex.δ (0 : Fin 3) ≫ τ = e := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₀, symm_edgeOfMap]
  have h₁ : SSet.stdSimplex.δ (1 : Fin 3) ≫ τ = r := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₁, symm_edgeOfMap]
  have hv : τ.app _ (stdSimplex.obj₀Equiv.symm 0) = v := by
    refine Eq.trans ?_ (yonedaEquiv_symm_edge_app b).1
    rw [← h₂]
    exact congrArg (τ.app _) (stdSimplex.ext _ _ fun _ => rfl)
  refine ⟨lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ armCollapse ≫ τ, ⟨?_, ?_⟩, ?_⟩
  · rw [comp_lift_assoc, whiskerRight_fst_assoc, whiskerRight_snd, ι₀_snd, comp_const,
      ← Category.assoc, ← hv, ← const_comp _ τ]
    exact congrArg (· ≫ τ) (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
      stdSimplex.ext _ _ fun l => rfl)
  · rw [comp_lift_assoc, whiskerRight_fst_assoc, whiskerRight_snd, ι₁_snd, comp_const, ← h₀,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ τ) (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
      stdSimplex.ext _ _ fun l => (by decide : ∀ c : Fin 2,
        (if (1 : Fin 2) = 0 then (0 : Fin 3) else if c = 0 then 1 else 2) =
          (0 : Fin 3).succAbove c) _)
  · rw [comp_lift_assoc, ι₁_fst_assoc, ι₁_snd, ← h₁, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ τ) (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
      stdSimplex.ext _ _ fun l => (by decide : ∀ c : Fin 2,
        (if c = 0 then (0 : Fin 3) else if (1 : Fin 2) = 0 then 1 else 2) =
          (1 : Fin 3).succAbove c) _)

omit [Quasicategory C] in
/-- A family of arrows on a point is constant. -/
theorem point_family_eq (H : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    H = snd _ _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ H := by
  ext d ⟨p, t⟩
  exact congrArg (fun p => H.app d (p, t))
    (stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)

/-- Arrows to the target of `e` lift to arms. -/
theorem hasArmLift_zero (hz : IsStronglyFinal (e.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hsub : ∀ a b : Edge v (e.app _ (stdSimplex.obj₀Equiv.symm 1)),
      HomotopyCategory.homMk a.toTruncated = HomotopyCategory.homMk b.toTruncated) :
    HasArmLift v e 0 := by
  intro H H₀ H₁ G _ _
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let r : Δ[1] ⟶ C := lift (SSet.const pt) (𝟙 Δ[1]) ≫ H
  have hr : ∀ i : Fin 2, r.app _ (stdSimplex.obj₀Equiv.symm i) =
      H.app _ (pt, stdSimplex.obj₀Equiv.symm i) := fun i =>
    congrArg (fun z => H.app _ (z, stdSimplex.obj₀Equiv.symm i))
      (InitialVertex.const_app_zero pt (stdSimplex.obj₀Equiv.symm i))
  obtain ⟨W, hW, hW₁⟩ := exists_arm_point hz hsub r
    ((hr 0).trans (((congrArg (fun z => H.app _ (pt, z))
      (stdSimplex.ext _ _ fun _ => rfl)).trans
        (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ C => φ.app _ pt) H₀)).trans
          (SSet.const_app_vertex _ _)))
    ((hr 1).trans (((congrArg (fun z => H.app _ (pt, z))
      (stdSimplex.ext _ _ fun _ => rfl)).trans
        (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ C => φ.app _ pt) H₁)).trans
          (SSet.const_app_vertex _ _)))
  refine ⟨W, hW, hW₁.trans (point_family_eq H).symm, ?_⟩
  ext d ⟨⟨a, t⟩, l⟩
  exact absurd a.2 (by simp [boundary_zero])

/-- A point has an arrow to the target of `e`. -/
theorem arrowsFill_zero (hz : IsStronglyFinal (e.app _ (stdSimplex.obj₀Equiv.symm 0))) :
    ArrowsFill v (e.app _ (stdSimplex.obj₀Equiv.symm 1)) 0 := by
  intro R _ _
  obtain ⟨b⟩ := hz.nonempty_edge v
  obtain ⟨c, -⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk b.toTruncated ≫
      HomotopyCategory.homMk (edgeOfMap e rfl rfl).toTruncated)
  refine ⟨snd _ _ ≫ SSet.yonedaEquiv.symm c.edge, ?_, ?_, ?_⟩
  · rw [ι₀_snd_assoc, const_comp, (yonedaEquiv_symm_edge_app c).1]
  · rw [ι₁_snd_assoc, const_comp, (yonedaEquiv_symm_edge_app c).2]
  · ext d ⟨a, t⟩
    exact absurd a.2 (by simp [boundary_zero])

/-- Two arrows fill when arrows are homotopic. -/
theorem arrowsFill_one {y : C _⦋0⦌}
    (hsub : ∀ a b : Edge v y,
      HomotopyCategory.homMk a.toTruncated = HomotopyCategory.homMk b.toTruncated) :
    ArrowsFill v y 1 := by
  intro R R₀ R₁
  let ε : Fin 2 → (Δ[1] ⟶ C) := fun i =>
    lift (SSet.const (boundaryVertex.{u} 0 i)) (𝟙 Δ[1]) ≫ R
  have hε : ∀ i, ((ε i).app _ (stdSimplex.obj₀Equiv.symm 0) = v) ∧
      (ε i).app _ (stdSimplex.obj₀Equiv.symm 1) = y := fun i => by
    have h := fun j : Fin 2 => (congrArg ((ε i).app (op ⦋0⦌))
      (stdSimplex.ext (stdSimplex.obj₀Equiv.symm j) (endSimplex (op ⦋0⦌) j) fun _ => rfl)).trans
        (app_endSimplex_of_component (boundaryVertex.{u} 0 i) R j)
    exact ⟨((h 0).trans (congrArg (fun φ : (∂Δ[1] : SSet.{u}) ⟶ C =>
        φ.app _ (boundaryVertex 0 i)) R₀)).trans (SSet.const_app_vertex _ _),
      ((h 1).trans (congrArg (fun φ : (∂Δ[1] : SSet.{u}) ⟶ C =>
        φ.app _ (boundaryVertex 0 i)) R₁)).trans (SSet.const_app_vertex _ _)⟩
  let E (i : Fin 2) : Edge v y := edgeOfMap (ε i) (hε i).1 (hε i).2
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (Edge.id v) (E 1) (E 0)).2
    ((congrArg (_ ≫ ·) (hsub (E 1) (E 0))).trans
      ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _)))
  let τ : Δ[2] ⟶ C := SSet.yonedaEquiv.symm s.simplex
  have h₂ : SSet.stdSimplex.δ (2 : Fin 3) ≫ τ = SSet.const v := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂, Edge.id_edge,
      ← SSet.stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, comp_const]
  have hε' : ∀ i : Fin 2, SSet.stdSimplex.δ (i.rev.castSucc.rev.rev) ≫ τ = ε i.rev.rev := by
    intro i
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
    fin_cases i
    · exact (congrArg SSet.yonedaEquiv.symm s.d₁).trans (symm_edgeOfMap _ _ _)
    · exact (congrArg SSet.yonedaEquiv.symm s.d₀).trans (symm_edgeOfMap _ _ _)
  refine ⟨endCollapse ≫ τ, ?_, ?_, ?_⟩
  · rw [← h₂, ← Category.assoc]
    exact congrArg (· ≫ τ) (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
      stdSimplex.ext _ _ fun l => (by decide : ∀ c : Fin 2,
        (if (0 : Fin 2) = 0 then (if c = 0 then (0 : Fin 3) else 1) else 2) =
          (2 : Fin 3).succAbove c) _)
  · have hy : τ.app _ (stdSimplex.obj₀Equiv.symm 2) = y := by
      refine Eq.trans ?_ ((congrArg (fun φ : Δ[1] ⟶ C =>
        φ.app _ (stdSimplex.obj₀Equiv.symm 1)) (hε' 1)).trans (hε 1).2)
      exact congrArg (τ.app _) (stdSimplex.ext _ _ fun _ => rfl)
    rw [← hy, ← const_comp _ τ, ← Category.assoc]
    exact congrArg (· ≫ τ) (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
      stdSimplex.ext _ _ fun l => rfl)
  · ext d ⟨a, t⟩
    obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary a.2
    have hR : R.app d (a, t) = (ε i).app d t := congrArg (fun a => R.app d (a, t))
      (Subtype.ext (hi.trans (stdSimplex.ext _ _ fun _ => rfl)))
    refine Eq.trans ?_ ((congrArg (fun φ : Δ[1] ⟶ C => φ.app d t) (hε' i)).trans
      ((congrArg (fun j => (ε j).app d t) i.rev_rev).trans hR.symm))
    refine congrArg (τ.app d) (stdSimplex.ext _ _ fun l => ?_)
    change (if stdSimplex.asOrderHom t l = 0 then
      (if stdSimplex.asOrderHom a.1 l = 0 then (0 : Fin 3) else 1) else 2) =
        (i.rev.castSucc.rev.rev).succAbove (stdSimplex.asOrderHom t l)
    rw [hi]
    exact (by decide : ∀ i c : Fin 2, (if c = 0 then (if i = 0 then (0 : Fin 3) else 1) else 2) =
      (i.rev.castSucc.rev.rev).succAbove c) i _

/-- A family of cones over the interval, read as an arm. -/
noncomputable def coneToArm (F : (Δ[1] ⊗ X) ⊗ Δ[1] ⟶ C) : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
  lift (lift (snd _ _) (fst _ _ ≫ fst _ _)) (fst _ _ ≫ snd _ _) ≫ F

/-- An arm, read as a family of cones over the interval. -/
noncomputable def armToCone (W : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) : (Δ[1] ⊗ X) ⊗ Δ[1] ⟶ C :=
  lift (lift (fst _ _ ≫ snd _ _) (snd _ _)) (fst _ _ ≫ fst _ _) ≫ W

variable (h : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ C)

/-- The first arm of a cone on a cospan. -/
noncomputable abbrev cospanFirst : Δ[1] ⟶ C := horn₂₂.ι₀₂ ≫ ι₁ ≫ h

/-- The second arm of a cone on a cospan. -/
noncomputable abbrev cospanSecond : Δ[1] ⟶ C := horn₂₂.ι₁₂ ≫ ι₁ ≫ h

omit [Quasicategory C] in
/-- The two arms of a cone on a cospan have the same target. -/
theorem cospanSecond_app_one :
    (cospanSecond h).app _ (stdSimplex.obj₀Equiv.symm 1) =
      (cospanFirst h).app _ (stdSimplex.obj₀Equiv.symm 1) := by
  have hδ : (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app _
      (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 1 :=
    stdSimplex.ext _ _ fun _ => rfl
  rw [← hδ]
  exact congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ _ => (ι₁ ≫ h).app _
    (φ.app _ (stdSimplex.obj₀Equiv.symm 0))) horn₂₂.isPushout.w.symm

/-- **Arms over a final cone fill relative to a constant image**: a sphere of arms over the
first edge whose image is constant extends to an arm with constant image. -/
theorem exists_arm_constant {w : C _⦋0⦌} (h₀ : ι₀ ≫ h = SSet.const w) (hh : IsFinalCone h w)
    (hz' : IsStronglyFinal ((cospanSecond h).app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hsub : ∀ a b : Edge v ((cospanFirst h).app _ (stdSimplex.obj₀Equiv.symm 1)),
      HomotopyCategory.homMk a.toTruncated = HomotopyCategory.homMk b.toTruncated)
    {n : ℕ} (hfill : ArrowsFill v w n)
    (G : ((∂Δ[n] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (hG : IsArm v (cospanFirst h) G)
    (r : Δ[1] ⟶ C) (hr₀ : r.app _ (stdSimplex.obj₀Equiv.symm 0) = v)
    (hr₁ : r.app _ (stdSimplex.obj₀Equiv.symm 1) =
      (cospanFirst h).app _ (stdSimplex.obj₀Equiv.symm 1))
    (hGr : ι₁ ≫ G = snd _ _ ≫ r) :
    ∃ W, IsArm v (cospanFirst h) W ∧ ι₁ ≫ W = snd _ _ ≫ r ∧
      (∂Δ[n].ι ▷ Δ[1]) ▷ Δ[1] ≫ W = G := by
  obtain ⟨W₀, hW₀, hW₀r⟩ := exists_arm_point hz' (v := v)
    (by rw [cospanSecond_app_one]; exact hsub) r hr₀ (by rw [cospanSecond_app_one]; exact hr₁)
  let toPt (Y : SSet.{u}) : (Y ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
    (stdSimplex.isTerminalObj₀.from Y ▷ Δ[1]) ▷ Δ[1] ≫ W₀
  have hpt : ∀ Y : SSet.{u}, IsArm v (cospanSecond h) (toPt Y) ∧
      ι₁ ≫ toPt Y = snd _ _ ≫ r := fun Y =>
    ⟨hW₀.comp _, by rw [ι₁_comp_assoc, hW₀r, whiskerRight_snd_assoc]⟩
  let G' := toPt (∂Δ[n] : SSet.{u})
  let sq (Y : SSet.{u}) := ((horn₂₂.isPushout.{u}.map (tensorRight Y)).map
    (tensorRight (Δ[1] : SSet.{u})))
  have hδ : ∀ (d : SimplexCategoryᵒᵖ) (p : (Δ[0] : SSet.{u}).obj d),
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app d p = endSimplex d 1 :=
    fun d p => stdSimplex.ext _ _ fun _ =>
      congrArg (0 : Fin 2).succAbove (Subsingleton.elim (α := Fin 1) _ 0)
  obtain ⟨Gc, hGc₁, hGc₂⟩ : ∃ Gc : ((Λ[2, 2] : SSet.{u}) ⊗ (∂Δ[n] : SSet.{u})) ⊗ Δ[1] ⟶ C,
      (horn₂₂.ι₀₂ ▷ _) ▷ Δ[1] ≫ Gc = armToCone G ∧
        (horn₂₂.ι₁₂ ▷ _) ▷ Δ[1] ≫ Gc = armToCone G' := by
    refine ⟨(sq (∂Δ[n] : SSet.{u})).desc (armToCone G) (armToCone G') ?_,
      (sq _).inl_desc _ _ _, (sq _).inr_desc _ _ _⟩
    ext d ⟨⟨p, x⟩, t⟩
    refine (congrArg (fun q => G.app d ((x, t), q)) (hδ d p)).trans (Eq.trans ?_
      (congrArg (fun q => G'.app d ((x, t), q)) (hδ d p)).symm)
    exact (congrArg (fun φ : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d (x, t)) hGr).trans
      (congrArg (fun φ : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d (x, t)) (hpt _).2).symm
  obtain ⟨F, F₀, F₁, hF⟩ := exists_cone_filler h h₀ hh hfill Gc
    ((horn₂₂.isPushout.map (tensorRight (∂Δ[n] : SSet.{u}))).hom_ext
      (by
        change (horn₂₂.ι₀₂ ▷ _) ≫ ι₀ ≫ Gc = (horn₂₂.ι₀₂ ▷ _) ≫ SSet.const v
        rw [← ι₀_comp_assoc, hGc₁, comp_const]
        ext d ⟨l, x⟩
        exact congrArg (fun φ : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d (x, l)) hG.1)
      (by
        change (horn₂₂.ι₁₂ ▷ _) ≫ ι₀ ≫ Gc = (horn₂₂.ι₁₂ ▷ _) ≫ SSet.const v
        rw [← ι₀_comp_assoc, hGc₂, comp_const]
        ext d ⟨l, x⟩
        exact congrArg (fun φ : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d (x, l)) (hpt _).1.1))
    ((horn₂₂.isPushout.map (tensorRight (∂Δ[n] : SSet.{u}))).hom_ext
      (by
        change (horn₂₂.ι₀₂ ▷ _) ≫ ι₁ ≫ Gc = (horn₂₂.ι₀₂ ▷ _) ≫ fst _ _ ≫ ι₁ ≫ h
        rw [← ι₁_comp_assoc, hGc₁, whiskerRight_fst_assoc]
        ext d ⟨l, x⟩
        exact congrArg (fun φ : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d (x, l)) hG.2)
      (by
        change (horn₂₂.ι₁₂ ▷ _) ≫ ι₁ ≫ Gc = (horn₂₂.ι₁₂ ▷ _) ≫ fst _ _ ≫ ι₁ ≫ h
        rw [← ι₁_comp_assoc, hGc₂, whiskerRight_fst_assoc]
        ext d ⟨l, x⟩
        exact congrArg (fun φ : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d (x, l)) (hpt _).1.2))
  let W₁ := coneToArm ((horn₂₂.ι₀₂ ▷ (Δ[n] : SSet.{u})) ▷ Δ[1] ≫ F)
  let W₂ := coneToArm ((horn₂₂.ι₁₂ ▷ (Δ[n] : SSet.{u})) ▷ Δ[1] ≫ F)
  have hW₁ : IsArm v (cospanFirst h) W₁ := by
    refine ⟨?_, ?_⟩
    · ext d ⟨b, l⟩
      exact congrArg (fun φ : (Λ[2, 2] : SSet.{u}) ⊗ Δ[n] ⟶ C =>
        φ.app d (horn₂₂.ι₀₂.app d l, b)) F₀
    · ext d ⟨b, l⟩
      exact congrArg (fun φ : (Λ[2, 2] : SSet.{u}) ⊗ Δ[n] ⟶ C =>
        φ.app d (horn₂₂.ι₀₂.app d l, b)) F₁
  have hW₂ : IsArm v (cospanSecond h) W₂ := by
    refine ⟨?_, ?_⟩
    · ext d ⟨b, l⟩
      exact congrArg (fun φ : (Λ[2, 2] : SSet.{u}) ⊗ Δ[n] ⟶ C =>
        φ.app d (horn₂₂.ι₁₂.app d l, b)) F₀
    · ext d ⟨b, l⟩
      exact congrArg (fun φ : (Λ[2, 2] : SSet.{u}) ⊗ Δ[n] ⟶ C =>
        φ.app d (horn₂₂.ι₁₂.app d l, b)) F₁
  have hW₁₂ : ι₁ ≫ W₁ = ι₁ ≫ W₂ := by
    ext d ⟨b, t⟩
    let p : (Δ[0] : SSet.{u}).obj d :=
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[n] : SSet.{u}) ⟶ Δ[0]).app d b
    have hp := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ _ => φ.app d p) horn₂₂.isPushout.w
    have h1 : horn₂₂.ι₀₂.app d (endSimplex.{u} d 1) = horn₂₂.ι₁₂.app d (endSimplex.{u} d 1) := by
      rw [← hδ d p]
      exact hp
    exact congrArg (fun q => F.app d ((q, b), t)) h1
  have hW₁A : (∂Δ[n].ι ▷ Δ[1]) ▷ Δ[1] ≫ W₁ = G := by
    ext d ⟨⟨x, t⟩, l⟩
    exact (congrArg (fun φ : ((Λ[2, 2] : SSet.{u}) ⊗ (∂Δ[n] : SSet.{u})) ⊗ Δ[1] ⟶ C =>
      φ.app d ((horn₂₂.ι₀₂.app d l, x), t)) hF).trans
      (congrArg (fun φ : (Δ[1] ⊗ (∂Δ[n] : SSet.{u})) ⊗ Δ[1] ⟶ C => φ.app d ((l, x), t)) hGc₁)
  have hW₂A : (∂Δ[n].ι ▷ Δ[1]) ▷ Δ[1] ≫ W₂ = G' := by
    ext d ⟨⟨x, t⟩, l⟩
    exact (congrArg (fun φ : ((Λ[2, 2] : SSet.{u}) ⊗ (∂Δ[n] : SSet.{u})) ⊗ Δ[1] ⟶ C =>
      φ.app d ((horn₂₂.ι₁₂.app d l, x), t)) hF).trans
      (congrArg (fun φ : (Δ[1] ⊗ (∂Δ[n] : SSet.{u})) ⊗ Δ[1] ⟶ C => φ.app d ((l, x), t)) hGc₂)
  -- the image of the filler is homotopic to the constant family relative to the boundary
  let S : (Δ[n] : SSet.{u}).Subcomplex := ∂Δ[n]
  obtain ⟨GA, hGAS, hGA₀, hGA₁⟩ := exists_sideAndEnds_square
    ((fst (S : SSet.{u}) Δ[1] ▷ Δ[1]) ▷ Δ[1] ≫ G') W₂ (toPt Δ[n])
    (by
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight, ι₀_fst, id_whiskerRight, id_whiskerRight,
        Category.id_comp, hW₂A])
    (by
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight, ι₁_fst, id_whiskerRight, id_whiskerRight,
        Category.id_comp]
      simp only [toPt, G', ← comp_whiskerRight_assoc, ← comp_whiskerRight]
      rw [show S.ι ≫ stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) =
        stdSimplex.isTerminalObj₀.from _ from stdSimplex.isTerminalObj₀.hom_ext _ _])
  have hGA : IsArm v (cospanSecond h) GA := by
    refine ⟨sideAndEnds_cylinder_ext ?_ ?_ ?_, sideAndEnds_cylinder_ext ?_ ?_ ?_⟩
    · rw [← comp_whiskerRight_assoc, ← ι₀_comp, comp_whiskerRight_assoc, hGAS, comp_const]
      exact ((hpt _).1.comp (fst (S : SSet.{u}) Δ[1])).1
    · rw [← comp_whiskerRight_assoc, ← ι₀_comp, comp_whiskerRight_assoc, hGA₀, hW₂.1, comp_const]
    · rw [← comp_whiskerRight_assoc, ← ι₀_comp, comp_whiskerRight_assoc, hGA₁, (hpt _).1.1,
        comp_const]
    · rw [← comp_whiskerRight_assoc, ← ι₁_comp, comp_whiskerRight_assoc, hGAS,
        whiskerRight_snd_assoc]
      exact ((hpt _).1.comp (fst (S : SSet.{u}) Δ[1])).2
    · rw [← comp_whiskerRight_assoc, ← ι₁_comp, comp_whiskerRight_assoc, hGA₀, hW₂.2,
        whiskerRight_snd_assoc]
    · rw [← comp_whiskerRight_assoc, ← ι₁_comp, comp_whiskerRight_assoc, hGA₁, (hpt _).1.2,
        whiskerRight_snd_assoc]
  obtain ⟨W', hW', hW'A⟩ := exists_arm_filler hz' (sideAndEnds S) GA hGA
  let rot : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[n] ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  let K := rot ≫ ι₁ ≫ W'
  have hW'e : ∀ (d : SimplexCategoryᵒᵖ) (q : (sideAndEnds S : SSet.{u}).obj d) t l,
      W'.app d ((q.1, t), l) = GA.app d ((q, t), l) := fun d q t l =>
    congrArg (fun φ => φ.app d ((q, t), l)) hW'A
  have hK₀ : ι₀ ▷ Δ[1] ≫ K = SSet.const v := by
    ext d ⟨b, s⟩
    exact congrArg (fun φ => φ.app d ((b, s), endSimplex d 1)) hW'.1
  have hK₁ : ι₁ ▷ Δ[1] ≫ K =
      SSet.const ((cospanFirst h).app _ (stdSimplex.obj₀Equiv.symm 1)) := by
    rw [← cospanSecond_app_one]
    ext d ⟨b, s⟩
    refine (congrArg (fun φ => φ.app d ((b, s), endSimplex d 1)) hW'.2).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (cospanSecond h)
      (SimplexCategory.const d.unop ⦋0⦌ 0).op _)
    exact congrArg ((cospanSecond h).app d) (stdSimplex.ext _ _ fun _ => rfl)
  have hKW : ι₀ ≫ K = ι₁ ≫ W₁ := by
    rw [hW₁₂]
    ext d ⟨b, t⟩
    refine (hW'e d ((toEnd S 0).app d b) t (endSimplex d 1)).trans ?_
    exact congrArg (fun φ : ((Δ[n] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C =>
      φ.app d ((b, t), endSimplex d 1)) hGA₀
  have hK₂ : ι₁ ≫ K = snd _ _ ≫ r := by
    ext d ⟨b, t⟩
    refine (hW'e d ((toEnd S 1).app d b) t (endSimplex d 1)).trans ?_
    exact (congrArg (fun φ : ((Δ[n] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C =>
      φ.app d ((b, t), endSimplex d 1)) hGA₁).trans
      (congrArg (fun φ : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d (b, t)) (hpt _).2)
  have hGK : ι₁ ▷ Δ[1] ≫ fst _ _ ≫ G = (S.ι ▷ Δ[1]) ▷ Δ[1] ≫ K := by
    rw [whiskerRight_fst_assoc, hGr]
    ext d ⟨⟨x, t⟩, s⟩
    refine Eq.trans ?_ (hW'e d ((toSide S).app d (x, s)) t (endSimplex d 1)).symm
    refine Eq.trans ?_ (congrArg (fun φ => φ.app d (((x, s), t), endSimplex d 1)) hGAS).symm
    exact (congrArg (fun φ : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d (x, t)) (hpt _).2).symm
  obtain ⟨Q, hQ, hQ₁, hQ₀, hQA⟩ := exists_arm_transport_zero S (fst _ _ ≫ G) W₁ K hW₁ hK₀ hK₁
    ⟨by rw [whiskerRight_fst_assoc, hG.1, comp_const],
      by rw [whiskerRight_fst_assoc, hG.2],
      by rw [whiskerRight_fst_assoc, ← hW₁A, ι₀_comp_assoc]⟩
    hGK hKW (by rw [ι₀_fst_assoc, hW₁A])
  refine ⟨ι₁ ≫ Q, hQ.isArm_one, ?_, ?_⟩
  · rw [← ι₁_comp_assoc, hQ₁, hK₂]
  · rw [← ι₁_comp_assoc, hQA, ι₁_fst_assoc]

/-- The empty family of homotopies of arms. -/
def emptyArmHomotopy (Y : SSet.{u}) :
    ((((⊥ : Y.Subcomplex) : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C where
  app d := ↾fun x => x.1.1.1.2.elim
  naturality d d' φ := by
    ext x
    exact x.1.1.1.2.elim

/-- **Families of arrows on simplices lift to arms** over a final cone whose arms start at final
objects, if spheres of arrows to the apex fill in the same dimension. -/
theorem hasArmLift_succ {w : C _⦋0⦌} (h₀ : ι₀ ≫ h = SSet.const w) (hh : IsFinalCone h w)
    (hz' : IsStronglyFinal ((cospanSecond h).app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hsub : ∀ a b : Edge v ((cospanFirst h).app _ (stdSimplex.obj₀Equiv.symm 1)),
      HomotopyCategory.homMk a.toTruncated = HomotopyCategory.homMk b.toTruncated)
    {n : ℕ} (hfill : ArrowsFill v w (n + 1)) : HasArmLift v (cospanFirst h) (n + 1) := by
  intro H H₀ H₁ G hG hGH
  let S : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let first : (Δ[n + 1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let r : Δ[1] ⟶ C := lift (SSet.const first) (𝟙 Δ[1]) ≫ H
  let K : ((Δ[n + 1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ contractToFirst (n + 1)) (fst _ _ ≫ snd _ _) ≫ H
  have hK₀ : ι₀ ▷ Δ[1] ≫ K = SSet.const v := by
    ext d ⟨b, s⟩
    exact congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ C =>
      φ.app d ((contractToFirst (n + 1)).app d (b, s))) H₀
  have hK₁ : ι₁ ▷ Δ[1] ≫ K =
      SSet.const ((cospanFirst h).app _ (stdSimplex.obj₀Equiv.symm 1)) := by
    ext d ⟨b, s⟩
    exact congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ C =>
      φ.app d ((contractToFirst (n + 1)).app d (b, s))) H₁
  have hKs : ι₁ ≫ K = H := by
    ext d ⟨b, t⟩
    exact congrArg (fun z => H.app d (z, t))
      (congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ _ => φ.app d b) (ι₁_contractToFirst (n + 1)))
  have hKr : ι₀ ≫ K = snd _ _ ≫ r := by
    ext d ⟨b, t⟩
    refine congrArg (fun z => H.app d (z, t))
      ((congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ _ => φ.app d b)
        (ι₀_contractToFirst (n + 1))).trans ?_)
    rfl
  have hr : ∀ i : Fin 2, r.app _ (stdSimplex.obj₀Equiv.symm i) =
      H.app _ (first, stdSimplex.obj₀Equiv.symm i) := fun i =>
    congrArg (fun z => H.app _ (z, stdSimplex.obj₀Equiv.symm i))
      (InitialVertex.const_app_zero first (stdSimplex.obj₀Equiv.symm i))
  -- over the boundary, to the first vertex
  obtain ⟨Qb, hQb, hQb₁, hQbG, -⟩ := exists_arm_transport_one (⊥ : (S : SSet.{u}).Subcomplex)
    (emptyArmHomotopy _) G ((S.ι ▷ Δ[1]) ▷ Δ[1] ≫ K) hG
    (by rw [← comp_whiskerRight_assoc, ι₀_comp, comp_whiskerRight_assoc, hK₀, comp_const])
    (by rw [← comp_whiskerRight_assoc, ι₁_comp, comp_whiskerRight_assoc, hK₁, comp_const])
    ⟨by ext d x; exact x.1.1.2.elim, by ext d x; exact x.1.1.2.elim,
      by ext d x; exact x.1.1.2.elim⟩
    (by ext d x; exact x.1.1.2.elim)
    (by rw [ι₁_comp_assoc, hKs, hGH])
    (by ext d x; exact x.1.1.2.elim)
  -- filling there
  have hQb₀ : ι₁ ≫ ι₀ ≫ Qb = snd _ _ ≫ r := by
    rw [← ι₀_comp_assoc, hQb₁, ι₀_comp_assoc, hKr, whiskerRight_snd_assoc]
  obtain ⟨W, hW, hWr, hWA⟩ := exists_arm_constant h h₀ hh hz' hsub hfill (ι₀ ≫ Qb)
    hQb.isArm_zero r
    ((hr 0).trans (((congrArg (fun z => H.app _ (first, z))
      (stdSimplex.ext _ _ fun _ => rfl)).trans
        (congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ C => φ.app _ first) H₀)).trans
          (SSet.const_app_vertex _ _)))
    ((hr 1).trans (((congrArg (fun z => H.app _ (first, z))
      (stdSimplex.ext _ _ fun _ => rfl)).trans
        (congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ C => φ.app _ first) H₁)).trans
          (SSet.const_app_vertex _ _)))
    hQb₀
  have hR : S.ι ▷ Δ[1] ≫ ι₀ ≫ W = ι₀ ≫ G := by
    rw [← ι₀_comp_assoc, hWA, ← ι₀_comp_assoc, hQb.2.2, ι₀_fst_assoc]
  -- and back
  obtain ⟨Q, hQ, hQK, -, hQA⟩ := exists_arm_transport_zero S Qb W K hW hK₀ hK₁
    ⟨hQb.1, hQb.2.1, by rw [hQb.2.2, hR]⟩ hQb₁ (hKr.trans hWr.symm) hWA.symm
  refine ⟨ι₁ ≫ Q, hQ.isArm_one, ?_, ?_⟩
  · rw [← ι₁_comp_assoc, hQK, hKs]
  · rw [← ι₁_comp_assoc, hQA, hQbG]

end InfinityCat
