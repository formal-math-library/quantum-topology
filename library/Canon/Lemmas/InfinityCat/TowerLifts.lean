import Canon.Lemmas.InfinityCat.LeftFibrationTransport
import Canon.Lemmas.InfinityCat.TowerSections

/-!
# Lifting a tower along a left fibration one step at a time

A left fibration lifts edges forwards only. A map from the tower index to its base lifts as soon as
the first value lifts and every point over the value `m` is the target of an edge over the arrow
from `m + 1` to `m`: the source of that edge extends over the stage `m + 1`, the extension agrees
with the lift on the stage `m` up to a vertical path at the initial vertex, hence everywhere, and
is moved along that path to agree with it exactly.

## Main results

* `InfinityCat.TowerSections.exists_succ_lift`: one step.
* `InfinityCat.TowerSections.exists_lift`: the lift of the tower.
* `InfinityCat.TowerSections.exists_lift_of_mem`: the lift with values in given sets.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

noncomputable section

namespace InfinityCat.TowerSections

/-- The vertex `m` of the index. -/
abbrev vertex (m : ℕ) : index.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (AsSmall.up.obj (op m))

/-- The arrow from `m + 1` to `m` of the index. -/
abbrev edge (m : ℕ) : index.{u} _⦋1⦌ :=
  ComposableArrows.mk₁ (AsSmall.up.map (homOfLE (Nat.le_succ m)).op :
    AsSmall.up.obj (op (m + 1)) ⟶ (AsSmall.up.obj (op m) : AsSmall.{u, 0, 0} ℕᵒᵖ))

/-- The arrow from `m + 1` to `m` starts at `m + 1`. -/
theorem δ₁_edge (m : ℕ) : index.{u}.δ 1 (edge m) = vertex (m + 1) :=
  ComposableArrows.ext₀ rfl

/-- The arrow from `m + 1` to `m` ends at `m`. -/
theorem δ₀_edge (m : ℕ) : index.{u}.δ 0 (edge m) = vertex m :=
  ComposableArrows.ext₀ rfl

variable {E W : SSet.{u}} {p : E ⟶ W} {y : index.{u} ⟶ W}

/-- The start of the segment of an edge is its source. -/
theorem ι₀_segment (d : E _⦋1⦌) :
    ι₀ ≫ snd Δ[0] Δ[1] ≫ yonedaEquiv.symm d = yonedaEquiv.symm (E.δ 1 d) := by
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← Category.assoc]
  refine congrArg (· ≫ _) (yonedaEquiv.injective ?_)
  ext i; fin_cases i; rfl

/-- The end of the segment of an edge is its target. -/
theorem ι₁_segment (d : E _⦋1⦌) :
    ι₁ ≫ snd Δ[0] Δ[1] ≫ yonedaEquiv.symm d = yonedaEquiv.symm (E.δ 0 d) := by
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← Category.assoc]
  refine congrArg (· ≫ _) (yonedaEquiv.injective ?_)
  ext i; fin_cases i; rfl

/-- A lift on the stage `m` extends to the stage `m + 1` if its value at `m` is the target of an
edge over the arrow from `m + 1` to `m`. -/
theorem exists_succ_lift (hp : leftFibrations p) (m : ℕ) (s : (stage m : SSet.{u}) ⟶ E)
    (hs : s ≫ p = (stage m).ι ≫ y) (d : E _⦋1⦌) (hd : E.δ 0 d = s.app _ (top m))
    (hdp : p.app _ d = y.app _ (edge m)) :
    ∃ s' : (stage (m + 1) : SSet.{u}) ⟶ E, s' ≫ p = (stage (m + 1)).ι ≫ y ∧
      Subcomplex.homOfLE (stage_mono (Nat.le_succ m)) ≫ s' = s := by
  set j := Subcomplex.homOfLE (stage_mono.{u} (Nat.le_succ m))
  -- the extension with value the source of the edge
  have hsource : p.app _ (E.δ 1 d) = y.app _ (vertex (m + 1)) := by
    rw [SSet.δ_naturality_apply, hdp, ← SSet.δ_naturality_apply, δ₁_edge]
  have sqE : CommSq (yonedaEquiv.symm (E.δ 1 d)) (yonedaEquiv.symm (top.{u} (m + 1))) p
      ((stage (m + 1)).ι ≫ y) := ⟨by
    rw [SSet.yonedaEquiv_symm_comp, hsource, SSet.yonedaEquiv_symm_comp]
    rfl⟩
  have := leftAnodyne_top.{u} (m + 1) p hp
  let s₀ := sqE.lift
  have hs₀ : s₀ ≫ p = (stage (m + 1)).ι ≫ y := sqE.fac_right
  have hs₀t : s₀.app _ (top (m + 1)) = E.δ 1 d :=
    yonedaEquiv.symm.injective (by rw [← SSet.yonedaEquiv_symm_comp]; exact sqE.fac_left)
  -- its edge from `m + 1` to `m` and the given one
  let f : (stage.{u} (m + 1) : SSet.{u}) _⦋1⦌ := ⟨edge m, (mem_stage_iff _ _).2 le_rfl⟩
  have hf₁ : (stage.{u} (m + 1) : SSet.{u}).δ 1 f = top (m + 1) := Subtype.ext (δ₁_edge m)
  have hf₀ : (stage.{u} (m + 1) : SSet.{u}).δ 0 f = j.app _ (top m) := Subtype.ext (δ₀_edge m)
  obtain ⟨γ, hγ₀, hγ₁⟩ := hp.exists_verticalPath_of_start
    (snd Δ[0] Δ[1] ≫ yonedaEquiv.symm (s₀.app _ f)) (snd Δ[0] Δ[1] ≫ yonedaEquiv.symm d)
    (by
      rw [Category.assoc, Category.assoc, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp,
        hdp]
      exact congrArg (fun g : (stage.{u} (m + 1) : SSet.{u}) ⟶ W =>
        snd Δ[0] Δ[1] ≫ yonedaEquiv.symm (g.app _ f)) hs₀)
    (by rw [ι₀_segment, ι₀_segment, ← SSet.δ_naturality_apply, hf₁, hs₀t])
  -- the vertical path spreads over the stage `m`
  have := mono_top.{u} m
  have sqP : CommSq γ (yonedaEquiv.symm (top.{u} m)) (VerticalPath.ends p)
      (pullback.lift (j ≫ s₀) s (by rw [Category.assoc, hs₀, hs]; rfl)) := ⟨by
    apply pullback.hom_ext
    · rw [Category.assoc, VerticalPath.ends_fst, hγ₀, Category.assoc, pullback.lift_fst,
        SSet.yonedaEquiv_symm_comp, ι₁_segment, ← SSet.δ_naturality_apply, hf₀]
      rfl
    · rw [Category.assoc, VerticalPath.ends_snd, hγ₁, Category.assoc, pullback.lift_snd,
        SSet.yonedaEquiv_symm_comp, ι₁_segment, hd]⟩
  have := leftAnodyne_top.{u} m _ hp.leftFibrations_ends
  let Γ := sqP.lift
  have hΓ₀ : Γ ≫ VerticalPath.source p = j ≫ s₀ := by
    rw [← VerticalPath.ends_fst, ← Category.assoc, sqP.fac_right, pullback.lift_fst]
  have hΓ₁ : Γ ≫ VerticalPath.target p = s := by
    rw [← VerticalPath.ends_snd, ← Category.assoc, sqP.fac_right, pullback.lift_snd]
  -- moving the extension along it
  obtain ⟨L, hL, hLu, hL₀⟩ := hp.exists_homotopy_lift j (fst _ _ ≫ (stage (m + 1)).ι ≫ y)
    (Γ ▷ Δ[1] ≫ VerticalPath.ev p) s₀
    (by
      rw [Category.assoc, VerticalPath.ev_comp, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
        ← VerticalPath.source_comp, ← Category.assoc Γ, hΓ₀, Category.assoc, hs₀])
    (by rw [ι₀_fst_assoc, hs₀])
    (by rw [← VerticalPath.comp_source, hΓ₀])
  refine ⟨ι₁ ≫ L, by rw [Category.assoc, hL, ι₁_fst_assoc], ?_⟩
  calc j ≫ ι₁ ≫ L = ι₁ ≫ (j ▷ Δ[1]) ≫ L := rfl
    _ = s := by rw [hLu, ← VerticalPath.comp_target, hΓ₁]

/-- A map from the tower index lifts along a left fibration, with values in given sets, if one of
the set lifts the value at `0`, the sets pass back along edges over the arrows and every point of
the set over a value is the target of an edge over the arrow into it. -/
theorem exists_lift_of_mem (hp : leftFibrations p) (y : index.{u} ⟶ W) (P : ℕ → Set (E _⦋0⦌))
    (h0 : ∃ e₀ ∈ P 0, p.app _ e₀ = y.app _ (vertex 0))
    (hP : ∀ (m : ℕ) (d : E _⦋1⦌), p.app _ d = y.app _ (edge m) → E.δ 0 d ∈ P m →
      E.δ 1 d ∈ P (m + 1))
    (hback : ∀ (m : ℕ) (e : E _⦋0⦌), e ∈ P m → p.app _ e = y.app _ (vertex m) →
      ∃ d : E _⦋1⦌, E.δ 0 d = e ∧ p.app _ d = y.app _ (edge m)) :
    ∃ e : index ⟶ E, e ≫ p = y ∧ ∀ m, e.app _ (vertex m) ∈ P m := by
  obtain ⟨e₀, he₀P, he₀⟩ := h0
  have sq₀ : CommSq (yonedaEquiv.symm e₀) (yonedaEquiv.symm (top.{u} 0)) p
      ((stage 0).ι ≫ y) := ⟨by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, he₀]
    rfl⟩
  have := leftAnodyne_top.{u} 0 p hp
  have step : ∀ (m : ℕ) (s : {f : (stage.{u} m : SSet.{u}) ⟶ E //
        f ≫ p = (stage m).ι ≫ y ∧ f.app _ (top m) ∈ P m}),
      ∃ s' : {f : (stage.{u} (m + 1) : SSet.{u}) ⟶ E //
          f ≫ p = (stage (m + 1)).ι ≫ y ∧ f.app _ (top (m + 1)) ∈ P (m + 1)},
        Subcomplex.homOfLE (stage_mono (Nat.le_succ m)) ≫ s'.1 = s.1 := fun m s => by
    obtain ⟨d, hd, hdp⟩ := hback m (s.1.app _ (top m)) s.2.2
      (congrArg (fun g : (stage.{u} m : SSet.{u}) ⟶ W => g.app _ (top m)) s.2.1)
    obtain ⟨s', hs', hr⟩ := exists_succ_lift hp m s.1 s.2.1 d hd hdp
    refine ⟨⟨s', hs', ?_⟩, hr⟩
    let f : (stage.{u} (m + 1) : SSet.{u}) _⦋1⦌ := ⟨edge m, (mem_stage_iff _ _).2 le_rfl⟩
    have hf₁ : (stage.{u} (m + 1) : SSet.{u}).δ 1 f = top (m + 1) := Subtype.ext (δ₁_edge m)
    have hf₀ : (stage.{u} (m + 1) : SSet.{u}).δ 0 f =
        (Subcomplex.homOfLE (stage_mono.{u} (Nat.le_succ m))).app _ (top m) :=
      Subtype.ext (δ₀_edge m)
    rw [← hf₁, SSet.δ_naturality_apply]
    refine hP m _ (congrArg
      (fun g : (stage.{u} (m + 1) : SSet.{u}) ⟶ W => g.app _ f) hs') ?_
    rw [← SSet.δ_naturality_apply, hf₀]
    exact Set.mem_of_eq_of_mem
      (congrArg (fun g : (stage.{u} m : SSet.{u}) ⟶ E => g.app _ (top m)) hr) s.2.2
  choose next hnext using step
  have hlift₀ : sq₀.lift.app _ (top 0) = e₀ :=
    yonedaEquiv.symm.injective (by rw [← SSet.yonedaEquiv_symm_comp]; exact sq₀.fac_left)
  let s : ∀ m, {f : (stage.{u} m : SSet.{u}) ⟶ E //
      f ≫ p = (stage m).ι ≫ y ∧ f.app _ (top m) ∈ P m} := fun m =>
    Nat.rec ⟨sq₀.lift, sq₀.fac_right, Set.mem_of_eq_of_mem hlift₀ he₀P⟩ (fun m f => next m f) m
  have hs : ∀ {m n : ℕ} (h : m ≤ n), Subcomplex.homOfLE (stage_mono h) ≫ (s n).1 = (s m).1 :=
    fun {m n} h => by
      induction h with
      | refl => exact Category.id_comp _
      | step h ih =>
        exact Eq.trans (congrArg (Subcomplex.homOfLE (stage_mono h) ≫ ·)
          (hnext _ (s _))) ih
  refine ⟨{ app := fun d => ↾fun x => (s (degree x)).1.app d
              ⟨x, (mem_stage_iff x _).2 le_rfl⟩
            naturality := fun d d' f => ConcreteCategory.hom_ext _ _ fun x => ?_ }, ?_, fun m => ?_⟩
  · refine (congrArg (fun g : (stage.{u} (degree (index.map f x)) : SSet.{u}) ⟶ E =>
      g.app d' ⟨index.map f x, (mem_stage_iff _ _).2 le_rfl⟩)
      (hs (degree_map_le f x)).symm).trans ?_
    exact NatTrans.naturality_apply (s (degree x)).1 f ⟨x, (mem_stage_iff x _).2 le_rfl⟩
  · exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
      congrArg (fun g : (stage.{u} (degree x) : SSet.{u}) ⟶ W =>
        g.app d ⟨x, (mem_stage_iff x _).2 le_rfl⟩) (s (degree x)).2.1
  · exact (s m).2.2

/-- A map from the tower index lifts along a left fibration if its value at `0` lifts and every
point over a value is the target of an edge over the arrow into it. -/
theorem exists_lift (hp : leftFibrations p) (y : index.{u} ⟶ W)
    (h0 : y.app _ (vertex 0) ∈ Set.range (p.app (op ⦋0⦌)))
    (hback : ∀ (m : ℕ) (e : E _⦋0⦌), p.app _ e = y.app _ (vertex m) →
      ∃ d : E _⦋1⦌, E.δ 0 d = e ∧ p.app _ d = y.app _ (edge m)) :
    ∃ e : index ⟶ E, e ≫ p = y := by
  obtain ⟨e₀, he₀⟩ := h0
  obtain ⟨e, he, -⟩ := exists_lift_of_mem hp y (fun _ => Set.univ) ⟨e₀, trivial, he₀⟩
    (fun _ _ _ _ => trivial) fun m e _ => hback m e
  exact ⟨e, he⟩

end InfinityCat.TowerSections

end
