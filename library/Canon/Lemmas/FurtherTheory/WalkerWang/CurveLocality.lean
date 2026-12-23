/-
Plaquette operators only see the neighbourhood of their curve.
-/
import Canon.LatticeConjectures.WalkerWang
import Canon.Lemmas.CombinatorialMap.Trivalent
import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig
import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits

/-!
# Plaquette operators only see the neighbourhood of their curve

Let a curve on one ribbon graph and a curve on another have the same neighbourhood: a map of darts
carries the vertices of the first to those of the second with their cyclic orders and directions,
and the moving end takes the same steps. Then the string operators and the plaquette operator of
the two curves have the same entry between configurations that agree there.

## Main definitions

* `LatticeConjectures.PlaquetteCurves.CurveMap`: the same neighbourhood of two curves.
* `LatticeConjectures.PlaquetteCurves.KeepsOff`: two configurations agree off a curve.

## Main results

* `LatticeConjectures.PlaquetteCurves.CurveMap.loopOp_entry`: equal entries of the strings.
* `LatticeConjectures.PlaquetteCurves.CurveMap.plaquetteOp_entry`: equal entries of the plaquette
  operators.
-/

-- the steps act on states and pairs of junctions, whose types need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory

namespace LatticeConjectures.PlaquetteCurves

universe u

variable {M D D' : Type u} [Fintype M] [DecidableEq M]
  {V E F V' E' F' : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype D'] [DecidableEq D'] [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
  {Γ : CombinatorialMapB D V E F} {Γ' : CombinatorialMapB D' V' E' F'} {P P' : Type*}
  {T : FusionTheory M}

/-- A step with its darts moved by a map. -/
def mapStep (f : D → D') : LoopStep D → LoopStep D'
  | Sum.inl (Sum.inl d) => Sum.inl (Sum.inl (f d))
  | Sum.inl (Sum.inr (d, r)) => Sum.inl (Sum.inr (f d, r))
  | Sum.inr x => Sum.inr x

/-- The dart of a step, if it has one. -/
def stepDart : LoopStep D → Option D
  | Sum.inl (Sum.inl d) => some d
  | Sum.inl (Sum.inr (d, _)) => some d
  | Sum.inr _ => none

omit [Fintype V] [Fintype E] in
/-- The steps of a curve are at the vertices that it passes. -/
theorem vert_mem_of_mem_loopSteps (L : PlaquetteCurves Γ P)
    (b : {dir : E → D // Γ.IsBranching dir}) (p : P) {st : LoopStep D}
    (hst : st ∈ L.loopSteps b p) {d : D} (hd : stepDart st = some d) :
    Γ.vert d ∈ L.plaquetteVertices p := by
  simp only [loopSteps, List.mem_flatMap] at hst
  obtain ⟨x, hx, hst⟩ := hst
  have hxv : Γ.vert x.1 ∈ L.plaquetteVertices p :=
    List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
  have hrot : ∀ j : ℕ, Γ.vert ((Γ.rot ^ j) x.1) = Γ.vert x.1 := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, vert_rot_apply, ih]
  have hyv : Γ.vert (L.chord x).1 ∈ L.plaquetteVertices p := by rw [L.chord_vert]; exact hxv
  rcases List.mem_append.1 hst with hst | hst
  · split_ifs at hst <;> simp only [List.mem_singleton, List.not_mem_nil] at hst
    subst hst
    simp [stepDart] at hd
  · unfold chordSteps at hst
    split at hst
    · split at hst <;> simp only [List.mem_singleton, List.not_mem_nil] at hst
      subst hst
      simp [stepDart] at hd
    rcases List.mem_append.1 hst with hst | hst
    · split at hst <;> simp only [List.mem_singleton, List.not_mem_nil] at hst
      subst hst
      simp only [stepDart, Option.some.injEq] at hd
      exact hd ▸ hxv
    obtain ⟨j, -, hst⟩ := List.mem_flatMap.1 hst
    rcases List.mem_cons.1 hst with rfl | hst
    · simp only [stepDart, Option.some.injEq] at hd
      exact hd ▸ hrot j ▸ hxv
    split at hst
    · split at hst <;> simp only [List.mem_singleton, List.not_mem_nil] at hst
      subst hst
      simp only [stepDart, Option.some.injEq] at hd
      exact hd ▸ hyv
    · simp only [List.mem_singleton] at hst
      subst hst
      simp only [stepDart, Option.some.injEq] at hd
      exact hd ▸ hrot (j + 1) ▸ hxv

/-- Two configurations agree at the edges that a curve does not run along and at the vertices
that it does not pass. -/
def KeepsOff (L : PlaquetteCurves Γ P) (b : {dir : E → D // Γ.IsBranching dir}) (p : P)
    (c' c : (x : E ⊕ V) → T.SiteBasis Γ x) : Prop :=
  (∀ e, (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) →
      T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e)) ∧
    ∀ v, v ∉ L.plaquetteVertices p → c' (Sum.inr v) = c (Sum.inr v)

/-- The same neighbourhood of a curve on `Γ` and of a curve on `Γ'`: a map of the darts at the
vertices of the first onto those at the vertices of the second that keeps the cyclic orders, the
directions of the edges and the steps of the moving end. -/
structure CurveMap (L : PlaquetteCurves Γ P) (b : {dir : E → D // Γ.IsBranching dir}) (p : P)
    (L' : PlaquetteCurves Γ' P') (b' : {dir : E' → D' // Γ'.IsBranching dir}) (p' : P') where
  /-- The map of darts. -/
  dart : D → D'
  /-- The vertices of the two curves. -/
  vert : L.plaquetteVertices p ≃ L'.plaquetteVertices p'
  vert_dart : ∀ d (h : Γ.vert d ∈ L.plaquetteVertices p), Γ'.vert (dart d) = vert ⟨Γ.vert d, h⟩
  dart_surj : ∀ d', Γ'.vert d' ∈ L'.plaquetteVertices p' →
    ∃ d, Γ.vert d ∈ L.plaquetteVertices p ∧ dart d = d'
  rot_dart : ∀ d, Γ.vert d ∈ L.plaquetteVertices p → Γ'.rot (dart d) = dart (Γ.rot d)
  out_dart : ∀ d, Γ.vert d ∈ L.plaquetteVertices p →
    (b'.1 (Γ'.edge (dart d)) = dart d ↔ b.1 (Γ.edge d) = d)
  loopSteps_eq : L'.loopSteps b' p' = (L.loopSteps b p).map (mapStep dart)
  start_dart : (L'.start p').1 = dart (L.start p).1

namespace CurveMap

variable {L : PlaquetteCurves Γ P} {b : {dir : E → D // Γ.IsBranching dir}} {p : P}
  {L' : PlaquetteCurves Γ' P'} {b' : {dir : E' → D' // Γ'.IsBranching dir}} {p' : P'}
  (φ : CurveMap L b p L' b' p')
include φ

omit [Fintype V] [Fintype E] [Fintype V'] [Fintype E'] in
/-- Roots go to roots. -/
theorem isRoot_iff {d : D} (hd : Γ.vert d ∈ L.plaquetteVertices p) :
    Γ'.IsRoot b'.1 (φ.dart d) ↔ Γ.IsRoot b.1 d := by
  have h₁ : Γ.vert (Γ.rot d) ∈ L.plaquetteVertices p := by rwa [vert_rot_apply]
  have h₂ : Γ.vert (Γ.rot (Γ.rot d)) ∈ L.plaquetteVertices p := by rwa [vert_rot_apply]
  simp only [IsRoot, ne_eq, φ.rot_dart d hd, φ.rot_dart _ h₁, φ.out_dart d hd, φ.out_dart _ h₁,
    φ.out_dart _ h₂]

omit [Fintype V] [Fintype E] [Fintype V'] [Fintype E'] in
/-- Slides go to slides. -/
theorem slideMatrix_dart {s : M} {d : D} (hd : Γ.vert d ∈ L.plaquetteVertices p) :
    T.slideMatrix Γ' b' s (φ.dart d) = T.slideMatrix Γ b s d := by
  have h₁ : Γ.vert (Γ.rot d) ∈ L.plaquetteVertices p := by rwa [vert_rot_apply]
  simp only [slideMatrix, φ.rot_dart d hd, φ.isRoot_iff hd, φ.isRoot_iff h₁, φ.out_dart d hd]

omit [Fintype V] [Fintype E] [Fintype V'] [Fintype E'] in
/-- Swings go to swings. -/
theorem crossMatrix_dart (B : T.Braiding) {s : M} {d : D} {top back : Bool}
    (hd : Γ.vert d ∈ L.plaquetteVertices p) :
    T.crossMatrix B Γ' b' s (φ.dart d) top back = T.crossMatrix B Γ b s d top back := by
  simp only [crossMatrix, φ.out_dart d hd]

variable (T) in
/-- The states at the vertices of the two curves with the two junctions. -/
def statesEquiv :
    ((L.plaquetteVertices p → Σ a b c, T.V a b c) ×
        ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))) ≃
      ((L'.plaquetteVertices p' → Σ a b c, T.V a b c) ×
        ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))) :=
  (φ.vert.arrowCongr (Equiv.refl _)).prodCongr (Equiv.refl _)

omit [Fintype V] [Fintype E] [Fintype V'] [Fintype E'] in
/-- A step of the second curve is the step of the first. -/
theorem stepMatrix_dart (B : T.Braiding) (s : M) {st : LoopStep D}
    (hst : ∀ d, stepDart st = some d → Γ.vert d ∈ L.plaquetteVertices p) :
    L'.stepMatrix T B b' p' s (mapStep φ.dart st) =
      Matrix.reindex (φ.statesEquiv T) (φ.statesEquiv T) (L.stepMatrix T B b p s st) := by
  ext Y' Y
  obtain ⟨X', rfl⟩ := (φ.statesEquiv T).surjective Y'
  obtain ⟨X, rfl⟩ := (φ.statesEquiv T).surjective Y
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  have harr : ∀ f g : L.plaquetteVertices p → Σ a b c, T.V a b c,
      φ.vert.arrowCongr (Equiv.refl _) f = φ.vert.arrowCongr (Equiv.refl _) g ↔ f = g :=
    fun f g => (φ.vert.arrowCongr (Equiv.refl _)).injective.eq_iff
  rcases st with (d | ⟨d, top, back⟩) | (top | ⟨down, above⟩)
  · have hd := hst d rfl
    have hd' : Γ'.vert (φ.dart d) ∈ L'.plaquetteVertices p' := by
      rw [φ.vert_dart d hd]; exact (φ.vert _).2
    have hsub : (⟨_, hd'⟩ : L'.plaquetteVertices p') = φ.vert ⟨_, hd⟩ :=
      Subtype.ext (φ.vert_dart d hd)
    simp only [mapStep, stepMatrix, Matrix.of_apply, dif_pos hd', dif_pos hd, hsub,
      φ.slideMatrix_dart hd, statesEquiv, Equiv.prodCongr_apply, Prod.map, Equiv.coe_refl, id,
      Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_apply_apply]
    refine if_congr (and_congr ⟨fun h w hw => ?_, fun h w hw => ?_⟩ Iff.rfl) rfl rfl
    · simpa using h (φ.vert w) fun e => hw (φ.vert.injective e)
    · obtain ⟨w, rfl⟩ := φ.vert.surjective w
      simpa using h w fun e => hw (congrArg φ.vert e)
  · simp only [mapStep, stepMatrix, Matrix.of_apply, φ.crossMatrix_dart B (hst d rfl)]
    exact if_congr (and_congr (harr _ _) Iff.rfl) rfl rfl
  · simp only [mapStep, stepMatrix, Matrix.smul_apply, Matrix.one_apply,
      (φ.statesEquiv T).injective.eq_iff]
  · simp only [mapStep, stepMatrix, Matrix.of_apply]
    exact if_congr (harr _ _) rfl rfl

omit [Fintype E] [Fintype V] [Fintype V'] [Fintype E'] in
/-- The products of the steps agree. -/
theorem transferMatrix_eq (B : T.Braiding) (s : M) :
    L'.transferMatrix T B b' p' s =
      Matrix.reindex (φ.statesEquiv T) (φ.statesEquiv T) (L.transferMatrix T B b p s) := by
  simp only [transferMatrix, φ.loopSteps_eq, List.map_map, ← List.map_reverse]
  rw [← Matrix.coe_reindexAlgEquiv ℂ ℂ, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun st hst => ?_)
  exact φ.stepMatrix_dart B s fun d hd =>
    vert_mem_of_mem_loopSteps L b p (List.mem_reverse.1 hst) hd

/-- **Equal entries of the strings** on two pairs of configurations that agree near the curves. -/
theorem loopOp_entry (B : T.Braiding) (s : M)
    {c' c : (x : E ⊕ V) → T.SiteBasis Γ x} {z' z : (x : E' ⊕ V') → T.SiteBasis Γ' x}
    (hoff : KeepsOff L' b' p' z' z ↔ KeepsOff L b p c' c)
    (hlab' : ∀ d, Γ.vert d ∈ L.plaquetteVertices p →
      T.dartLabel Γ' z' (φ.dart d) = T.dartLabel Γ c' d)
    (hlab : ∀ d, Γ.vert d ∈ L.plaquetteVertices p →
      T.dartLabel Γ' z (φ.dart d) = T.dartLabel Γ c d)
    (hsite' : ∀ v, z' (Sum.inr (φ.vert v).1) = c' (Sum.inr v.1))
    (hsite : ∀ v, z (Sum.inr (φ.vert v).1) = c (Sum.inr v.1)) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (L'.loopOp T B b' p' s) z' z =
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (L.loopOp T B b p s) c' c := by
  simp only [loopOp, StarAlgEquiv.symm_apply_apply, Matrix.of_apply]
  refine if_congr hoff ?_ rfl
  set x₀ := (L.start p).1 with hx₀
  have hx₀v : Γ.vert x₀ ∈ L.plaquetteVertices p :=
    List.mem_toFinset.2 (List.mem_map.2
      ⟨_, L.mem_loop_iff_iterate.2 ⟨0, rfl⟩, rfl⟩)
  -- the label of the first edge along the branching
  have hfirst : ∀ (c : (x : E ⊕ V) → T.SiteBasis Γ x) (z : (x : E' ⊕ V') → T.SiteBasis Γ' x),
      T.dartLabel Γ' z (φ.dart x₀) = T.dartLabel Γ c x₀ →
      T.dartLabel Γ' z (b'.1 (Γ'.edge (φ.dart x₀))) = T.dartLabel Γ c (b.1 (Γ.edge x₀)) := by
    intro c z h
    by_cases ho : b.1 (Γ.edge x₀) = x₀
    · rw [(φ.out_dart x₀ hx₀v).2 ho, ho, h]
    · have h₁ : b.1 (Γ.edge x₀) = Γ.flip x₀ :=
        ((Γ.edge_eq_iff x₀ _).1 (b.2.1 _).symm).resolve_left ho
      have h₂ : b'.1 (Γ'.edge (φ.dart x₀)) = Γ'.flip (φ.dart x₀) :=
        ((Γ'.edge_eq_iff _ _).1 (b'.2.1 _).symm).resolve_left
          (mt (φ.out_dart x₀ hx₀v).1 ho)
      rw [h₁, h₂, FusionTheory.dartLabel_flip, FusionTheory.dartLabel_flip, h]
  have hstate : ∀ {c : (x : E ⊕ V) → T.SiteBasis Γ x} {z : (x : E' ⊕ V') → T.SiteBasis Γ' x},
      (∀ d, Γ.vert d ∈ L.plaquetteVertices p →
        T.dartLabel Γ' z (φ.dart d) = T.dartLabel Γ c d) →
      (∀ v, z (Sum.inr (φ.vert v).1) = c (Sum.inr v.1)) →
      ∀ {r : D}, Γ.vert r ∈ L.plaquetteVertices p → ∀ y,
        (T.IsStateAt Γ' b'.1 z (φ.dart r) y ↔ T.IsStateAt Γ b.1 c r y) := by
    intro c z hl hs r hr y
    have h₁ : Γ.vert (Γ.rot r) ∈ L.plaquetteVertices p := by rwa [vert_rot_apply]
    have h₂ : Γ.vert (Γ.rot (Γ.rot r)) ∈ L.plaquetteVertices p := by rwa [vert_rot_apply]
    have hsl : T.stateLabels Γ' b'.1 z (φ.dart r) = T.stateLabels Γ b.1 c r := by
      simp only [stateLabels, φ.rot_dart r hr, φ.rot_dart _ h₁, φ.isRoot_iff hr,
        φ.out_dart r hr, hl r hr, hl _ h₁, hl _ h₂]
    have hsi : z (Sum.inr (Γ'.vert (φ.dart r))) = c (Sum.inr (Γ.vert r)) := by
      rw [φ.vert_dart r hr]; exact hs ⟨_, hr⟩
    unfold IsStateAt
    rw [hsl, hsi]
  simp only [φ.start_dart, ← hx₀, hfirst c' z' (hlab' _ hx₀v), hfirst c z (hlab _ hx₀v),
    φ.out_dart x₀ hx₀v]
  refine (Fintype.sum_equiv (φ.vert.arrowCongr (Equiv.refl _)) _ _ fun X' => ?_).symm
  refine Fintype.sum_equiv (φ.vert.arrowCongr (Equiv.refl _)) _ _ fun X => ?_
  refine if_congr ⟨fun h w r hr hroot => ?_, fun h w r hr hroot => ?_⟩
    (Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun ψ' _ => ?_) rfl
  · obtain ⟨d, hd, rfl⟩ := φ.dart_surj r (hr ▸ w.2)
    obtain ⟨v, rfl⟩ := φ.vert.surjective w
    have hv : Γ.vert d = v.1 :=
      congrArg Subtype.val (φ.vert.injective
        (Subtype.ext ((φ.vert_dart d hd).symm.trans hr) : φ.vert ⟨_, hd⟩ = φ.vert v))
    rw [hstate hlab' hsite' hd, hstate hlab hsite hd]
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply,
      Equiv.symm_apply_apply, id]
    exact h v d hv ((φ.isRoot_iff hd).1 hroot)
  · have hd : Γ.vert r ∈ L.plaquetteVertices p := hr ▸ w.2
    have hw : w = ⟨Γ.vert r, hd⟩ := Subtype.ext hr.symm
    have h' := h (φ.vert w) (φ.dart r) ((φ.vert_dart r hd).trans (by rw [← hw]))
      ((φ.isRoot_iff hd).2 hroot)
    rw [hstate hlab' hsite' hd, hstate hlab hsite hd] at h'
    simpa only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply,
      Equiv.symm_apply_apply, id] using h'
  · rw [φ.transferMatrix_eq, Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [statesEquiv, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
      Equiv.symm_apply_apply, Equiv.refl_symm, Equiv.coe_refl, id]

/-- **Equal entries of the plaquette operators.** -/
theorem plaquetteOp_entry (B : T.Braiding)
    {c' c : (x : E ⊕ V) → T.SiteBasis Γ x} {z' z : (x : E' ⊕ V') → T.SiteBasis Γ' x}
    (hoff : KeepsOff L' b' p' z' z ↔ KeepsOff L b p c' c)
    (hlab' : ∀ d, Γ.vert d ∈ L.plaquetteVertices p →
      T.dartLabel Γ' z' (φ.dart d) = T.dartLabel Γ c' d)
    (hlab : ∀ d, Γ.vert d ∈ L.plaquetteVertices p →
      T.dartLabel Γ' z (φ.dart d) = T.dartLabel Γ c d)
    (hsite' : ∀ v, z' (Sum.inr (φ.vert v).1) = c' (Sum.inr v.1))
    (hsite : ∀ v, z (Sum.inr (φ.vert v).1) = c (Sum.inr v.1)) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (L'.plaquetteOp T B b' p') z' z =
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (L.plaquetteOp T B b p) c' c := by
  simp only [plaquetteOp, map_smul, map_sum, Matrix.smul_apply, Matrix.sum_apply]
  exact congrArg _ (Finset.sum_congr rfl fun s _ =>
    congrArg _ (φ.loopOp_entry B s hoff hlab' hlab hsite' hsite))

end CurveMap

end LatticeConjectures.PlaquetteCurves
