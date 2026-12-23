/-
The loops of the rotation group of the plane die with one of them.
-/
import Canon.HigherCat.SingularGroup
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FixedVertexFibre
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Group
import Canon.Lemmas.FusionFieldTheory.FixedPoints.OrbitLoops
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Turn
import Canon.Lemmas.HigherCat.ExtendedSingularFiller
import Canon.Lemmas.HomotopyGroup.Contractible

/-!
# The loops of the rotation group of the plane along an orbit

Let the singular simplicial group of `SO(2)` act on a Kan complex and let `y` be a vertex. Every
boundary of a triangle of the group is the boundary of a triangle times a power of the loop of
one full turn, as one sees by lifting its edges to the real line. So all of them bound along the
orbit of `y` as soon as that one loop does.

* `FusionFieldTheory.rotationLoop`: the loop of one full turn.
* `FusionFieldTheory.exists_orbit_filler_of_rotationLoop`: the reduction to this loop.
* `FusionFieldTheory.exists_fixedPoint_fixedVertexFibre_of_rotationLoop`: a fixed point of the
  fibre over a fixed vertex, when the one loop dies after a weak equivalence.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Matrix

open scoped MonObj

namespace FusionFieldTheory

/-- The loop of one full turn, as an edge of the singular simplicial group of the rotation
group. -/
def rotationLoop : ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) _⦋1⦌ :=
  ⟨fun s : ExtSimplex 1 => turn (s.1 1),
    turn.continuous.comp ((continuous_apply 1).comp continuous_subtype_val)⟩

/-- The loop of `n` turns, as a boundary of a triangle: it turns along the edge `02` alone. -/
def turnBoundary (n : ℤ) : (∂Δ[2] : SSet.{0}) ⟶ (ContinuousMap.yonedaPresheaf extSimplexTop
    (rotationGroup 2)) where
  app c := ↾fun z => (⟨fun s : ExtSimplex c.unop.len =>
      turn (n * if ∃ a, SSet.stdSimplex.asOrderHom z.1 a = 1 then 0
        else (ExtSimplex.map (SSet.stdSimplex.asOrderHom z.1) s).1 2), by
    refine turn.continuous.comp (continuous_const.mul ?_)
    split_ifs
    · exact continuous_const
    · exact ((continuous_apply 2).comp continuous_subtype_val).comp
        (ExtSimplex.continuous_map _)⟩ : C(ExtSimplex c.unop.len, rotationGroup 2))
  naturality c d θ := by
    ext z
    refine ContinuousMap.ext fun (s : ExtSimplex d.unop.len) => ?_
    let f : Fin (c.unop.len + 1) →o Fin 3 := SSet.stdSimplex.asOrderHom z.1
    let g : Fin (d.unop.len + 1) →o Fin (c.unop.len + 1) := θ.unop.toOrderHom
    change turn (n * if ∃ b, f (g b) = 1 then 0 else (ExtSimplex.map (f ∘ g) s).1 2) =
      turn (n * if ∃ a, f a = 1 then 0 else (ExtSimplex.map f (ExtSimplex.map g s)).1 2)
    rw [ExtSimplex.map_comp]
    by_cases hf : ∃ a, f a = 1
    · rw [if_pos hf, mul_zero, turn_zero]
      split_ifs with hfg
      · rw [mul_zero, turn_zero]
      obtain ⟨a, ha⟩ := hf
      obtain ⟨j, hj⟩ : ∃ j : Fin 3, ∀ b, f b ≠ j := by
        by_contra hsurj
        push Not at hsurj
        exact z.2 hsurj
      have h0 : ∀ i : Fin 3, (∀ b, f b ≠ i) →
          (ExtSimplex.map f (ExtSimplex.map g s)).1 i = 0 := fun i hi => by
        rw [ExtSimplex.map_val]
        exact ExtSimplex.pushforward_apply_of_forall_ne _ hi
      have h1 : (ExtSimplex.map f (ExtSimplex.map g s)).1 1 = 0 := by
        rw [← ExtSimplex.map_comp, ExtSimplex.map_val]
        exact ExtSimplex.pushforward_apply_of_forall_ne _ fun b hb => hfg ⟨b, hb⟩
      have hsum := (ExtSimplex.map f (ExtSimplex.map g s)).2
      rw [Fin.sum_univ_three, h1] at hsum
      fin_cases j
      · rw [h0 0 hj, zero_add, zero_add] at hsum
        rw [hsum, mul_one, turn_intCast]
      · exact absurd ha (hj a)
      · rw [h0 2 hj, mul_zero, turn_zero]
    · rw [if_neg hf, if_neg fun ⟨b, hb⟩ => hf ⟨g b, hb⟩]

/-- The edges of the loop of `n` turns. -/
theorem yonedaEquiv_turnBoundary (n : ℤ) (k : Fin 3) :
    SSet.yonedaEquiv (SSet.boundary.ι k ≫ turnBoundary n) =
      (⟨fun s : ExtSimplex 1 => turn (if k = 1 then n * s.1 1 else 0), by
        split_ifs
        · exact turn.continuous.comp
            (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))
        · exact continuous_const⟩ : C(ExtSimplex 1, rotationGroup 2)) := by
  refine ContinuousMap.ext fun (s : ExtSimplex 1) => ?_
  change turn (n * if ∃ a, Fin.succAbove k a = 1 then 0
    else (ExtSimplex.map k.succAbove s).1 2) = turn (if k = 1 then n * s.1 1 else 0)
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · rw [if_pos ⟨0, rfl⟩, if_neg (by decide), mul_zero]
  · rw [if_neg (by decide), if_pos rfl]
    exact congrArg (fun x => turn (n * x)) (ExtSimplex.map_succAbove_val_succAbove 1 s 1)
  · rw [if_pos ⟨1, rfl⟩, if_neg (by decide), mul_zero]

/-- An edge of a boundary of a triangle at an end is the vertex there. -/
theorem yonedaEquiv_boundary_vertex {X : Type} [TopologicalSpace X]
    (F : (∂Δ[2] : SSet.{0}) ⟶ ContinuousMap.yonedaPresheaf extSimplexTop X) (k : Fin 3)
    (i : Fin 2) :
    (show C(ExtSimplex 1, X) from SSet.yonedaEquiv (SSet.boundary.ι k ≫ F)) (ExtSimplex.vertex i) =
      extSing.vertexEquiv X (F.app _
        ((SSet.boundary.ι k).app _ (SSet.stdSimplex.obj₀Equiv.symm i))) := by
  obtain ⟨σ, hσ⟩ := SSet.yonedaEquiv.symm.surjective (SSet.boundary.ι k ≫ F)
  change _ = extSing.vertexEquiv X ((SSet.boundary.ι k ≫ F).app _ _)
  rw [← hσ, Equiv.apply_symm_apply]
  change _ = (show C(ExtSimplex 1, X) from σ) (ExtSimplex.map _ (ExtSimplex.vertex 0))
  rw [ExtSimplex.map_vertex]
  rfl

/-- The loop of `n` turns is based at the unit. -/
theorem turnBoundary_base (n : ℤ) : (turnBoundary n).app _ triangleBase = oneApp
    ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) _ := by
  refine ContinuousMap.ext fun (s : ExtSimplex 0) => ?_
  change turn (n * if ∃ a : Fin 1, (fun _ => (0 : Fin 3)) a = 1 then 0
    else (ExtSimplex.map (fun _ : Fin 1 => (0 : Fin 3)) s).1 2) = 1
  rw [if_neg (by simp), ExtSimplex.map_val,
    ExtSimplex.pushforward_apply_of_forall_ne _ (by simp), mul_zero, turn_zero]

/-- The loops of turns add as they multiply. -/
theorem turnBoundary_add (m m' : ℤ) :
    lift (turnBoundary m) (turnBoundary m') ≫ μ[(ContinuousMap.yonedaPresheaf extSimplexTop
        (rotationGroup 2))] = turnBoundary (m + m') := by
  refine NatTrans.ext (funext fun c => ?_)
  ext z
  refine ContinuousMap.ext fun (s : ExtSimplex c.unop.len) => ?_
  change turn (m * _) * turn (m' * _) = turn _
  rw [← turn_add, ← add_mul, ← Int.cast_add]
  rfl

/-- The loops of `n` turns bound along the orbit as soon as the loop of one turn does. -/
theorem exists_orbit_filler_turnBoundary {Y : SSet.{0}} [ModObj ((ContinuousMap.yonedaPresheaf
    extSimplexTop (rotationGroup 2))) Y] [SSet.KanComplex Y]
    (y : Y _⦋0⦌) (h : ∃ s : Y _⦋2⦌, Y.δ 0 s = Y.σ 0 y ∧
      Y.δ 1 s = smulApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) Y
          rotationLoop (Y.σ 0 y) ∧ Y.δ 2 s = Y.σ 0 y)
    (n : ℤ) : ∃ s : Δ[2] ⟶ Y, ∂Δ[2].ι ≫ s = turnBoundary n ≫ orbitAt ((ContinuousMap.yonedaPresheaf
        extSimplexTop (rotationGroup 2))) y := by
  obtain ⟨s, h₀, h₁, h₂⟩ := h
  have hone : ∃ t : Δ[2] ⟶ Y, ∂Δ[2].ι ≫ t = turnBoundary 1 ≫ orbitAt ((ContinuousMap.yonedaPresheaf
      extSimplexTop (rotationGroup 2))) y := by
    refine ⟨SSet.yonedaEquiv.symm s, SSet.boundary.hom_ext fun k => ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_turnBoundary]
    change Y.δ k s = smulApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) Y _
        (Y.map (⦋1⦌.const ⦋0⦌ 0).op y)
    have hc : Y.map (⦋1⦌.const ⦋0⦌ 0).op y = Y.σ 0 y :=
      congrArg (fun b => Y.map b y) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
    rw [hc]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · refine h₀.trans ((oneApp_smulApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup
        2))) Y _).symm.trans ?_)
      exact congrArg (fun g => smulApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup
          2))) Y g _) (ContinuousMap.ext fun t => turn_zero.symm)
    · refine h₁.trans (congrArg (fun g => smulApp ((ContinuousMap.yonedaPresheaf extSimplexTop
        (rotationGroup 2))) Y g _)
        (ContinuousMap.ext fun t : ExtSimplex 1 => ?_))
      change turn (t.1 1) = turn _
      rw [if_pos rfl, Int.cast_one, one_mul]
    · refine h₂.trans ((oneApp_smulApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup
        2))) Y _).symm.trans ?_)
      exact congrArg (fun g => smulApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup
          2))) Y g _) (ContinuousMap.ext fun t => turn_zero.symm)
  induction n with
  | zero =>
    refine ⟨SSet.const y, ?_⟩
    ext c z
    refine (oneApp_smulApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) Y
        _).symm.trans ?_
    refine congrArg (fun g => smulApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup
        2))) Y g _) (ContinuousMap.ext fun t => ?_)
    change 1 = turn _
    rw [Int.cast_zero, zero_mul, turn_zero]
  | succ m ih =>
    rw [← turnBoundary_add]
    exact (exists_orbit_filler_mul_iff y _ _ (turnBoundary_base 1) hone).2 ih
  | pred m ih =>
    refine (exists_orbit_filler_mul_iff y _ _ (turnBoundary_base 1) hone).1 ?_
    rw [turnBoundary_add, sub_add_cancel]
    exact ih

/-- **The loops of the circle along an orbit**: if the loop of one turn bounds along the orbit
of a vertex of a Kan complex with an action of the singular simplicial group of the rotation
group of the plane, every boundary of a triangle of the group does. -/
theorem exists_orbit_filler_of_rotationLoop {Y : SSet.{0}} [ModObj ((ContinuousMap.yonedaPresheaf
    extSimplexTop (rotationGroup 2))) Y] [SSet.KanComplex Y]
    (y : Y _⦋0⦌) (h : ∃ s : Y _⦋2⦌, Y.δ 0 s = Y.σ 0 y ∧
      Y.δ 1 s = smulApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) Y
          rotationLoop (Y.σ 0 y) ∧ Y.δ 2 s = Y.σ 0 y)
    (F : (∂Δ[2] : SSet.{0}) ⟶ (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) :
    ∃ s : Δ[2] ⟶ Y, ∂Δ[2].ι ≫ s = F ≫ orbitAt ((ContinuousMap.yonedaPresheaf extSimplexTop
        (rotationGroup 2))) y := by
  -- lifts of the edges through the turns
  let e : Fin 3 → C(ExtSimplex 1, rotationGroup 2) := fun k =>
    show C(ExtSimplex 1, rotationGroup 2) from SSet.yonedaEquiv (SSet.boundary.ι k ≫ F)
  have hlift : ∀ k x, turn x = e k (ExtSimplex.vertex 0) → ∃ θ : C(ExtSimplex 1, ℝ),
      θ (ExtSimplex.vertex 0) = x ∧ ∀ t, turn (θ t) = e k t := by
    intro k x hx
    have hseg : Continuous ExtSimplex.segment := by
      exact Continuous.subtype_mk ExtSimplex.contDiff_segment.continuous _
    have hv : ExtSimplex.segment 0 = ExtSimplex.vertex 0 := by
      rw [← ExtSimplex.segment_coord (ExtSimplex.vertex 0)]
      simp [ExtSimplex.vertex]
    obtain ⟨Θ, hΘ₀, hΘ⟩ := exists_turn_lift ((e k).comp ⟨_, hseg⟩) x
      (hx.trans (congrArg (e k) hv.symm))
    refine ⟨Θ.comp ⟨fun t : ExtSimplex 1 => t.1 1,
      (continuous_apply 1).comp continuous_subtype_val⟩, ?_, fun t => (hΘ _).trans ?_⟩
    · refine Eq.trans (congrArg Θ ?_) hΘ₀
      simp [ExtSimplex.vertex]
    · exact congrArg (e k) (ExtSimplex.segment_coord t)
  have hvert : ∀ (k k' : Fin 3) (i i' : Fin 2), k.succAbove i = k'.succAbove i' →
      e k (ExtSimplex.vertex i) = e k' (ExtSimplex.vertex i') := by
    intro k k' i i' hi
    rw [yonedaEquiv_boundary_vertex, yonedaEquiv_boundary_vertex]
    refine congrArg (fun v => extSing.vertexEquiv _ (F.app _ v)) (Subtype.ext ?_)
    exact SSet.stdSimplex.ext _ _ fun _ => hi
  obtain ⟨x₀, hx₀⟩ := turn_surjective (e 2 (ExtSimplex.vertex 0))
  obtain ⟨θ₂, hθ₂, hθ₂'⟩ := hlift 2 x₀ hx₀
  obtain ⟨θ₀, hθ₀, hθ₀'⟩ := hlift 0 (θ₂ (ExtSimplex.vertex 1))
    ((hθ₂' _).trans (hvert 2 0 1 0 rfl))
  obtain ⟨θ₁, hθ₁, hθ₁'⟩ := hlift 1 x₀ (hx₀.trans (hvert 2 1 0 0 rfl))
  obtain ⟨n, hn⟩ := (turn_eq_turn_iff _ _).1
    ((hθ₁' (ExtSimplex.vertex 1)).trans ((hvert 1 0 1 1 rfl).trans (hθ₀' _).symm))
  -- a triangle of the real line with the lifted edges, the turns taken off
  let θ₁' : C(ExtSimplex 1, ℝ) := ⟨fun t => θ₁ t - n * t.1 1,
    θ₁.continuous.sub (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩
  have hcompat : ∀ (j k : Fin 3) (w : ExtSimplex 2), w.1 j = 0 → w.1 k = 0 →
      ![θ₀, θ₁', θ₂] j (ExtSimplex.faceProj j w) = ![θ₀, θ₁', θ₂] k (ExtSimplex.faceProj k w) := by
    have hp : ∀ (j : Fin 3) (i : Fin 2) (a : Fin 3), j.succAbove i = a →
        ExtSimplex.faceProj j (ExtSimplex.vertex a) = ExtSimplex.vertex i := fun j i a ha => by
      rw [← ha, ← ExtSimplex.map_vertex, ExtSimplex.faceProj_map]
    have hc : ∀ (j k : Fin 3) (w : ExtSimplex 2), j < k → w.1 j = 0 → w.1 k = 0 →
        ![θ₀, θ₁', θ₂] j (ExtSimplex.faceProj j w) =
          ![θ₀, θ₁', θ₂] k (ExtSimplex.faceProj k w) := by
      intro j k w hjk hj hk
      have hs : w.1 0 + w.1 1 + w.1 2 = 1 := (Fin.sum_univ_three _).symm.trans w.2
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
          j = 0 ∧ k = 1 ∨ j = 0 ∧ k = 2 ∨ j = 1 ∧ k = 2 := by
        simp only [Fin.lt_def] at hjk
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
        omega
      · obtain rfl : w = ExtSimplex.vertex 2 := ExtSimplex.ext (funext fun b => by
          fin_cases b <;> simp_all [ExtSimplex.vertex])
        rw [hp 0 1 2 rfl, hp 1 1 2 rfl]
        change θ₀ _ = θ₁ _ - n * _
        rw [hn]
        simp [ExtSimplex.vertex]
      · obtain rfl : w = ExtSimplex.vertex 1 := ExtSimplex.ext (funext fun b => by
          fin_cases b <;> simp_all [ExtSimplex.vertex])
        rw [hp 0 0 1 rfl, hp 2 1 1 rfl]
        exact hθ₀
      · obtain rfl : w = ExtSimplex.vertex 0 := ExtSimplex.ext (funext fun b => by
          fin_cases b <;> simp_all [ExtSimplex.vertex])
        rw [hp 1 0 0 rfl, hp 2 0 0 rfl]
        change θ₁ _ - n * _ = θ₂ _
        rw [hθ₁, hθ₂]
        simp [ExtSimplex.vertex]
    intro j k w hj hk
    rcases lt_trichotomy j k with h | h | h
    · exact hc j k w h hj hk
    · rw [h]
    · exact (hc k j w h hk hj).symm
  obtain ⟨τ, hτ⟩ := ExtSimplex.exists_boundary_filler (fun k x => by
      rcases k with _ | k
      · exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
      · exact HomotopyGroup.subsingleton_of_contractibleSpace x) ![θ₀, θ₁', θ₂] hcompat
  let T : (∂Δ[2] : SSet.{0}) ⟶ (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2)) :=
      ∂Δ[2].ι ≫
    SSet.yonedaEquiv.symm (turn.comp τ : C(ExtSimplex 2, rotationGroup 2))
  have hF : lift T (turnBoundary n) ≫ μ[(ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup
      2))] = F := by
    refine SSet.boundary.hom_ext fun k => SSet.yonedaEquiv.injective ?_
    refine ContinuousMap.ext fun t : ExtSimplex 1 => ?_
    change turn (τ (ExtSimplex.map k.succAbove t)) *
      (show C(ExtSimplex 1, rotationGroup 2) from
        SSet.yonedaEquiv (SSet.boundary.ι k ≫ turnBoundary n)) t = e k t
    rw [hτ, yonedaEquiv_turnBoundary]
    change turn _ * turn _ = _
    rw [← turn_add]
    fin_cases k
    · exact (congrArg turn (add_zero _)).trans (hθ₀' t)
    · exact (congrArg turn (sub_add_cancel _ _)).trans (hθ₁' t)
    · exact (congrArg turn (add_zero _)).trans (hθ₂' t)
  rw [← hF]
  exact (exists_orbit_filler_mul_iff y T (turnBoundary n) (turnBoundary_base n)
    (exists_orbit_filler_turnBoundary y h n)).2
    ⟨SSet.yonedaEquiv.symm _ ≫ orbitAt ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup
        2))) y, (Category.assoc _ _ _).symm⟩

/-- **Null loops reflected**: a map that reflects extensions over a triangle reflects the nullity
of the translate of a vertex along the loop of one turn. -/
theorem exists_triangle_rotationLoop_of_comp {W K : SSet.{0}} [ModObj
    ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) W] (w : W _⦋0⦌)
    (Φ : W ⟶ K)
    (hrefl : ∀ a : (∂Δ[2] : SSet.{0}) ⟶ W,
      (∃ b, ∂Δ[2].ι ≫ b = a ≫ Φ) → ∃ b, ∂Δ[2].ι ≫ b = a)
    (hθ : ∃ s : K _⦋2⦌, K.δ 0 s = K.σ 0 (Φ.app _ w) ∧
      K.δ 1 s = Φ.app _ (smulApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) W
          rotationLoop (W.σ 0 w)) ∧
      K.δ 2 s = K.σ 0 (Φ.app _ w)) :
    ∃ s : W _⦋2⦌, W.δ 0 s = W.σ 0 w ∧ W.δ 1 s = smulApp ((ContinuousMap.yonedaPresheaf
        extSimplexTop (rotationGroup 2))) W rotationLoop (W.σ 0 w) ∧
      W.δ 2 s = W.σ 0 w := by
  obtain ⟨s, h₀, h₁, h₂⟩ := hθ
  let e : Fin 3 → W _⦋1⦌ :=
    ![W.σ 0 w, smulApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) W
        rotationLoop (W.σ 0 w), W.σ 0 w]
  have he : ∀ k, SSet.yonedaEquiv (SSet.boundary.ι k ≫ turnBoundary 1 ≫ orbitAt
      ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) w) = e k := by
    intro k
    rw [← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_turnBoundary]
    change smulApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) W _ (W.map
        (⦋1⦌.const ⦋0⦌ 0).op w) = e k
    rw [show W.map (⦋1⦌.const ⦋0⦌ 0).op w = W.σ 0 w from
      congrArg (fun b => W.map b w) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · refine Eq.trans ?_ (oneApp_smulApp ((ContinuousMap.yonedaPresheaf extSimplexTop
        (rotationGroup 2))) W _)
      exact congrArg (fun g => smulApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup
          2))) W g _) (ContinuousMap.ext fun t => turn_zero)
    · refine congrArg (fun g => smulApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup
        2))) W g _) (ContinuousMap.ext fun t : ExtSimplex 1 => ?_)
      change turn _ = turn (t.1 1)
      rw [if_pos rfl, Int.cast_one, one_mul]
    · refine Eq.trans ?_ (oneApp_smulApp ((ContinuousMap.yonedaPresheaf extSimplexTop
        (rotationGroup 2))) W _)
      exact congrArg (fun g => smulApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup
          2))) W g _) (ContinuousMap.ext fun t => turn_zero)
  obtain ⟨t, ht⟩ := hrefl (turnBoundary 1 ≫ orbitAt ((ContinuousMap.yonedaPresheaf extSimplexTop
      (rotationGroup 2))) w) ⟨SSet.yonedaEquiv.symm s, SSet.boundary.hom_ext fun k => by
      apply SSet.yonedaEquiv.injective
      rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, ← Category.assoc (SSet.boundary.ι k), SSet.yonedaEquiv_comp, he]
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      · exact h₀.trans (NatTrans.naturality_apply Φ _ _).symm
      · exact h₁
      · exact h₂.trans (NatTrans.naturality_apply Φ _ _).symm⟩
  have hedge : ∀ k, W.δ k (SSet.yonedaEquiv t) = e k := fun k => by
    rw [← he, ← ht, ← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp]
  exact ⟨SSet.yonedaEquiv t, hedge 0, hedge 1, hedge 2⟩

/-- **A fixed point of the fibre from one loop**: along an equivariant map of Kan complexes with
an action of the rotations of the plane, a vertex `w` of the homotopy fibre over a fixed vertex
underlies a homotopy fixed point of the fibre, if boundaries of dimension at least three
fill in the component of `w` and, after some weak equivalence `Φ` out of the fibre, the translate
of `w` along the loop of one full turn is null. -/
theorem exists_fixedPoint_fixedVertexFibre_of_rotationLoop {Y R : SSet.{0}} [ModObj
    ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) Y]
    [ModObj ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) R] [SSet.KanComplex Y]
        [SSet.KanComplex R] (f : Y ⟶ R) [IsModHom ((ContinuousMap.yonedaPresheaf extSimplexTop
            (rotationGroup 2))) f]
    (r₀ : R _⦋0⦌)
    (hfix : ∀ (c : SimplexCategoryᵒᵖ) (g : ((ContinuousMap.yonedaPresheaf extSimplexTop
        (rotationGroup 2))).obj c),
      smulApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) R g (R.map
          (c.unop.const ⦋0⦌ 0).op r₀) = R.map (c.unop.const ⦋0⦌ 0).op r₀)
    (w : (hoPullback f (SSet.const r₀ : Δ[0] ⟶ R)) _⦋0⦌)
    (hF : ∀ n, 3 ≤ n → ∀ F : (∂Δ[n] : SSet.{0}) ⟶ hoPullback f (SSet.const r₀ : Δ[0] ⟶ R),
      (∀ v : (∂Δ[n] : SSet.{0}) _⦋0⦌, SSet.π₀.mk (F.app _ v) = SSet.π₀.mk w) →
        ∃ s : Δ[n] ⟶ hoPullback f (SSet.const r₀ : Δ[0] ⟶ R), ∂Δ[n].ι ≫ s = F)
    {K : SSet.{0}} [SSet.KanComplex K] (Φ : hoPullback f (SSet.const r₀ : Δ[0] ⟶ R) ⟶ K)
    (hΦ : HigherCat.IsWeakEquivalence Φ)
    (hθ : letI := fixedVertexFibreModObj f r₀ hfix
      ∃ s : K _⦋2⦌, K.δ 0 s = K.σ 0 (Φ.app _ w) ∧
        K.δ 1 s = Φ.app _ (smulApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2)))
            _ rotationLoop
          ((hoPullback f (SSet.const r₀ : Δ[0] ⟶ R)).σ 0 w)) ∧
        K.δ 2 s = K.σ 0 (Φ.app _ w)) :
    letI := fixedVertexFibreModObj f r₀ hfix
    ∃ h : (homotopyFixedPoints ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2)))
        (hoPullback f (SSet.const r₀ : Δ[0] ⟶ R))) _⦋0⦌,
      (homotopyFixedPoints.forget ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2)))
          _).app (op ⦋0⦌) h = w := by

  have := HigherCat.kanComplex_stdSimplex_zero.{0}
  let W := hoPullback f (SSet.const r₀ : Δ[0] ⟶ R)
  have hKan : SSet.KanComplex W := kanComplex_hoPullback f (SSet.const r₀ : Δ[0] ⟶ R)
  let _ := fixedVertexFibreModObj f r₀ hfix
  -- the null loop in `K` gives one in the fibre
  have hnull := exists_triangle_rotationLoop_of_comp w Φ
    (exists_filler_of_comp (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).ι hΦ) hθ
  exact exists_fixedPoint_of_orbit_null_component w
    (exists_edge_from_one_rotationGroup 2)
    (exists_orbit_filler_of_rotationLoop w hnull) hF

end FusionFieldTheory
