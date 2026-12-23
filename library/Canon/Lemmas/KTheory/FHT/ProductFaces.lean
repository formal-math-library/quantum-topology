/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.SplitFaces
import Canon.Lemmas.KTheory.FHT.ProductAlgebra
import Canon.Lemmas.KTheory.PairingSections
import Canon.Lemmas.KTheory.SectionAction

/-!
# Values of products on the faces of pairs and triples of frames

An element of the algebra of products of a pairing has values on pairs of frames, on frames of
each factor and at the point: on pairs of frames completed by a point at infinity.  The families
of operators on triples of such frames, with a scalar, have face maps that put one entry at
infinity.

## Main definitions

* `KTheory.CompactOperatorBundle.faceEval`: values of sections with a unit.
* `KTheory.CompactOperatorBundle.Pairing.evalPair`: values of products.
* `KTheory.FrameFaces`: families on triples with a scalar.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exists_targetMap_eq_of_evalPair`: the elements that are
  scalar on both faces come from the target.
-/

noncomputable section

namespace KTheory

section Faces

variable {G P₁ P₂ P₃ : Type*} (W : Type*) [Ring W] [Algebra ℂ W]

/-- Families on triples of points with a point at infinity adjoined, together with a scalar. -/
abbrev FrameFaces (P₁ P₂ P₃ : Type*) : Type _ :=
  ℂ × (Option P₁ → Option P₂ → Option P₃ → W)

/-- The families composed with three maps of the index sets. -/
def FrameFaces.reindex (φ₁ : Option P₁ → Option P₁) (φ₂ : Option P₂ → Option P₂)
    (φ₃ : Option P₃ → Option P₃) :
    FrameFaces W P₁ P₂ P₃ →ₐ[ℂ] FrameFaces W P₁ P₂ P₃ where
  toFun x := (x.1, fun a b d => x.2 (φ₁ a) (φ₂ b) (φ₃ d))
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The first face. -/
def FrameFaces.face₁ : FrameFaces W P₁ P₂ P₃ →ₐ[ℂ] FrameFaces W P₁ P₂ P₃ :=
  FrameFaces.reindex W (fun _ => none) id id

/-- The second face. -/
def FrameFaces.face₂ : FrameFaces W P₁ P₂ P₃ →ₐ[ℂ] FrameFaces W P₁ P₂ P₃ :=
  FrameFaces.reindex W id (fun _ => none) id

/-- The third face. -/
def FrameFaces.face₃ : FrameFaces W P₁ P₂ P₃ →ₐ[ℂ] FrameFaces W P₁ P₂ P₃ :=
  FrameFaces.reindex W id id (fun _ => none)

variable [Group G] [MulAction G P₁] [MulAction G P₂] [MulAction G P₃]

/-- The translations of the families. -/
def FrameFaces.translate :
    G →* (FrameFaces W P₁ P₂ P₃ →ₐ[ℂ] FrameFaces W P₁ P₂ P₃) where
  toFun g := FrameFaces.reindex W (Option.map (g⁻¹ • ·)) (Option.map (g⁻¹ • ·))
    (Option.map (g⁻¹ • ·))
  map_one' := AlgHom.ext fun x => Prod.ext rfl (funext fun a => funext fun b => funext fun d => by
    change x.2 _ _ _ = x.2 a b d
    simp)
  map_mul' g h := AlgHom.ext fun x => Prod.ext rfl <| funext fun a => funext fun b =>
      funext fun d => by
    change x.2 _ _ _ = x.2 _ _ _
    simp [Option.map_map, Function.comp_def, mul_smul]

/-- The three faces are face maps. -/
theorem FrameFaces.isFaceMap :
    ∀ e ∈ [FrameFaces.face₁ W, FrameFaces.face₂ W, FrameFaces.face₃ W],
      IsFaceMap (FrameFaces.translate (G := G) (P₁ := P₁) (P₂ := P₂) (P₃ := P₃) W)
        (AlgHom.fst ℂ ℂ (Option P₁ → Option P₂ → Option P₃ → W)) e := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro e (rfl | rfl | rfl) <;> exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

omit [Group G] [MulAction G P₁] [MulAction G P₂] [MulAction G P₃] in
/-- The three faces commute. -/
theorem FrameFaces.commute :
    ∀ e ∈ [FrameFaces.face₁ W, FrameFaces.face₂ W, FrameFaces.face₃ W],
      ∀ e' ∈ [FrameFaces.face₁ W, FrameFaces.face₂ W, FrameFaces.face₃ W],
        ∀ x : FrameFaces W P₁ P₂ P₃, e (e' x) = e' (e x) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro e (rfl | rfl | rfl) e' (rfl | rfl | rfl) x <;> rfl

variable {W}

/-- An algebra map to the families from its scalar and its values. -/
def FrameFaces.lift {D : Type*} [Semiring D] [Algebra ℂ D] (c : D →ₐ[ℂ] ℂ)
    (F : Option P₁ → Option P₂ → Option P₃ → D →ₐ[ℂ] W) : D →ₐ[ℂ] FrameFaces W P₁ P₂ P₃ :=
  c.prod (AlgHom.pi fun a => AlgHom.pi fun b => AlgHom.pi fun d => F a b d)

omit [Group G] [MulAction G P₁] [MulAction G P₂] [MulAction G P₃] in
/-- The value of a lift. -/
@[simp]
theorem FrameFaces.lift_apply {D : Type*} [Semiring D] [Algebra ℂ D] (c : D →ₐ[ℂ] ℂ)
    (F : Option P₁ → Option P₂ → Option P₃ → D →ₐ[ℂ] W) (x : D) :
    FrameFaces.lift c F x = (c x, fun a b d => F a b d x) := rfl

end Faces

namespace CompactOperatorBundle

section Eval

variable {G X H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- The value of a section at a frame. -/
def sectionEval (p : P) : τ.sectionAlgebra →ₙₐ[ℂ] (H →L[ℂ] H) where
  toFun s := s.1 p
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The value of a section with a unit at a frame or at infinity. -/
def faceEval : Option P → (Unitization ℂ τ.sectionAlgebra →ₐ[ℂ] (H →L[ℂ] H))
  | none => (Algebra.ofId ℂ _).comp (Unitization.fstHom ℂ _)
  | some p => Unitization.lift (τ.sectionEval p)

/-- The value at infinity. -/
theorem faceEval_none (x : Unitization ℂ τ.sectionAlgebra) :
    τ.faceEval none x = algebraMap ℂ (H →L[ℂ] H) x.fst := rfl

/-- The value at a frame. -/
theorem faceEval_some (p : P) (x : Unitization ℂ τ.sectionAlgebra) :
    τ.faceEval (some p) x = algebraMap ℂ (H →L[ℂ] H) x.fst + x.snd.1 p := rfl

/-- Values commute with translations. -/
theorem faceEval_action (g : G) (a : Option P) (x : Unitization ℂ τ.sectionAlgebra) :
    τ.faceEval a (τ.action g x) = τ.faceEval (a.map (g⁻¹ • ·)) x := by
  cases a with
  | none => exact congrArg (algebraMap ℂ (H →L[ℂ] H)) (τ.fst_action g x)
  | some p =>
    rw [faceEval_some, fst_action, snd_action]
    rfl

/-- A section with a unit that has scalar values is scalar, if sections are determined on the
frames. -/
theorem eq_algebraMap_of_faceEval {κ : Type*} (α : κ → P)
    (hα : ∀ s : τ.sectionAlgebra, (∀ i, s.1 (α i) = 0) → s = 0)
    {x : Unitization ℂ τ.sectionAlgebra} {c : ℂ} (h₀ : x.fst = c)
    (h : ∀ i, τ.faceEval (some (α i)) x = algebraMap ℂ (H →L[ℂ] H) c) :
    x = algebraMap ℂ _ c := by
  refine Unitization.ext (by simp [h₀, Unitization.algebraMap_eq_inl]) ?_
  rw [show (algebraMap ℂ (Unitization ℂ τ.sectionAlgebra) c).snd = 0 by
    simp [Unitization.algebraMap_eq_inl]]
  exact hα _ fun i => by simpa [faceEval_some, h₀] using h i

end Eval

namespace Pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  (μ : Pairing τ₁ τ₂ τ f)

/-- `T ↦ T ⊗ 1` is injective. -/
theorem left_injective : Function.Injective μ.left := by
  refine (injective_iff_map_eq_zero μ.left).2 fun T hT => ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, hw⟩ := exists_ne (0 : H₂)
  have h : μ.tensor (T v) w = 0 := by rw [← μ.left_tensor, hT]; rfl
  have h' := μ.inner_tensor (T v) (T v) w w
  rw [h, inner_zero_left, eq_comm, mul_eq_zero, inner_self_eq_zero, inner_self_eq_zero] at h'
  exact h'.resolve_right hw

/-- `T ↦ 1 ⊗ T` is injective. -/
theorem right_injective : Function.Injective μ.right := by
  refine (injective_iff_map_eq_zero μ.right).2 fun T hT => ContinuousLinearMap.ext fun w => ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : H₁)
  have h : μ.tensor v (T w) = 0 := by rw [← μ.right_tensor, hT]; rfl
  have h' := μ.inner_tensor v v (T w) (T w)
  rw [h, inner_zero_left, eq_comm, mul_eq_zero, inner_self_eq_zero, inner_self_eq_zero] at h'
  exact h'.resolve_left hv

/-- The value of an element of the ambient algebra on a pair of frames or points at infinity. -/
def evalPair : Option P₁ → Option P₂ → (Ambient H τ₁ τ₂ →ₐ[ℂ] (H →L[ℂ] H))
  | some p, some q =>
    ((Pi.evalAlgHom ℂ (fun _ : P₂ => H →L[ℂ] H) q).comp
      (Pi.evalAlgHom ℂ (fun _ : P₁ => P₂ → H →L[ℂ] H) p)).comp
      ((AlgHom.snd ℂ _ _).comp (AlgHom.snd ℂ _ _))
  | some p, none => μ.left.comp ((τ₁.faceEval (some p)).comp (AlgHom.fst ℂ _ _))
  | none, some q =>
    μ.right.comp ((τ₂.faceEval (some q)).comp ((AlgHom.fst ℂ _ _).comp (AlgHom.snd ℂ _ _)))
  | none, none =>
    (Algebra.ofId ℂ _).comp ((Unitization.fstHom ℂ _).comp (AlgHom.fst ℂ _ _))

/-- The values of `x ⊗ 1`. -/
theorem evalPair_left (a : Option P₁) (b : Option P₂) (x : Unitization ℂ τ₁.sectionAlgebra) :
    μ.evalPair a b (μ.commutingMaps.left x).1 = μ.left (τ₁.faceEval a x) := by
  cases a with
  | none =>
    refine Eq.trans ?_ (μ.left.commutes x.fst).symm
    cases b with
    | none =>
      exact congrArg (fun u : Unitization ℂ _ => algebraMap ℂ (H →L[ℂ] H) u.fst)
        (μ.commutingMaps_left_fst x)
    | some q =>
      exact (congrArg (fun u => μ.right (τ₂.faceEval (some q) u))
        (μ.commutingMaps_left_snd x)).trans (by rw [AlgHom.commutes, AlgHom.commutes])
  | some p =>
    cases b with
    | none => exact congrArg (fun u => μ.left (τ₁.faceEval (some p) u)) (μ.commutingMaps_left_fst x)
    | some q =>
      refine (μ.commutingMaps_left_value x p q).trans ?_
      rw [faceEval_some, map_add, AlgHom.commutes]

/-- The values of `1 ⊗ y`. -/
theorem evalPair_right (a : Option P₁) (b : Option P₂) (y : Unitization ℂ τ₂.sectionAlgebra) :
    μ.evalPair a b (μ.commutingMaps.right y).1 = μ.right (τ₂.faceEval b y) := by
  cases b with
  | none =>
    refine Eq.trans ?_ (μ.right.commutes y.fst).symm
    cases a with
    | none =>
      exact (congrArg (fun u : Unitization ℂ _ => algebraMap ℂ (H →L[ℂ] H) u.fst)
        (μ.commutingMaps_right_fst y))
    | some p =>
      exact (congrArg (fun u => μ.left (τ₁.faceEval (some p) u))
        (μ.commutingMaps_right_fst y)).trans (by rw [AlgHom.commutes, AlgHom.commutes])
  | some q =>
    cases a with
    | none =>
      exact congrArg (fun u => μ.right (τ₂.faceEval (some q) u)) (μ.commutingMaps_right_snd y)
    | some p =>
      refine (μ.commutingMaps_right_value y p q).trans ?_
      rw [faceEval_some, map_add, AlgHom.commutes]

/-- The values of a section of the target with a unit. -/
theorem evalPair_target (a : Option P₁) (b : Option P₂) (x : Unitization ℂ τ.sectionAlgebra) :
    μ.evalPair a b (μ.targetMap x).1 = τ.faceEval (Option.map₂ μ.frame a b) x := by
  cases a with
  | none =>
    cases b with
    | none =>
      exact congrArg (fun u : Unitization ℂ _ => algebraMap ℂ (H →L[ℂ] H) u.fst)
        (μ.targetMap_fst x)
    | some q =>
      exact (congrArg (fun u => μ.right (τ₂.faceEval (some q) u)) (μ.targetMap_snd x)).trans
        (by rw [AlgHom.commutes, AlgHom.commutes]; rfl)
  | some p =>
    cases b with
    | none =>
      exact (congrArg (fun u => μ.left (τ₁.faceEval (some p) u)) (μ.targetMap_fst x)).trans
        (by rw [AlgHom.commutes, AlgHom.commutes]; rfl)
    | some q => exact μ.targetMap_value x p q

/-- Values commute with translations. -/
theorem evalPair_action (g : G) (a : Option P₁) (b : Option P₂) (r : μ.productAlgebra) :
    μ.evalPair a b (μ.productAction g r).1 =
      μ.evalPair (a.map (g⁻¹ • ·)) (b.map (g⁻¹ • ·)) r.1 := by
  cases a <;> cases b
  · exact congrArg (algebraMap ℂ (H →L[ℂ] H)) (τ₁.fst_action g r.1.1)
  · rename_i q
    exact congrArg μ.right ((τ₂.faceEval_action g (some q) r.1.2.1 :))
  · rename_i p
    exact congrArg μ.left ((τ₁.faceEval_action g (some p) r.1.1 :))
  · rfl

/-- **The elements that are scalar on both faces come from the target**, if the sections of the
factors are determined on the chosen frames. -/
theorem exists_targetMap_eq_of_evalPair (hf : IsHomeomorph f.1) {κ₁ κ₂ : Type*} (α : κ₁ → P₁)
    (β : κ₂ → P₂) (hα : ∀ s : τ₁.sectionAlgebra, (∀ i, s.1 (α i) = 0) → s = 0)
    (hβ : ∀ s : τ₂.sectionAlgebra, (∀ i, s.1 (β i) = 0) → s = 0) {r : μ.productAlgebra} {c : ℂ}
    (h₀ : r.1.1.fst = c)
    (hl : ∀ i, μ.evalPair (some (α i)) none r.1 = algebraMap ℂ (H →L[ℂ] H) c)
    (hr : ∀ i, μ.evalPair none (some (β i)) r.1 = algebraMap ℂ (H →L[ℂ] H) c) :
    ∃ x, μ.targetMap x = r := by
  have h₂ : r.1.2.1.fst = c := ((μ.isSplitPair hf).aug_comm r).symm.trans h₀
  refine (μ.isSplitPair hf).exists_incl_eq r c ?_ ?_
  · refine τ₁.eq_algebraMap_of_faceEval α hα h₀ fun i => μ.left_injective ?_
    exact (hl i).trans (μ.left.commutes c).symm
  · refine τ₂.eq_algebraMap_of_faceEval β hβ h₂ fun i => μ.right_injective ?_
    exact (hr i).trans (μ.right.commutes c).symm

/-- **An element with all values zero is zero**, if the sections are determined on the chosen
frames. -/
theorem eq_zero_of_evalPair (hf : IsHomeomorph f.1) {κ₁ κ₂ : Type*} (α : κ₁ → P₁) (β : κ₂ → P₂)
    (hα : ∀ s : τ₁.sectionAlgebra, (∀ i, s.1 (α i) = 0) → s = 0)
    (hβ : ∀ s : τ₂.sectionAlgebra, (∀ i, s.1 (β i) = 0) → s = 0)
    (hγ : ∀ s : τ.sectionAlgebra, (∀ i j, s.1 (μ.frame (α i) (β j)) = 0) → s = 0)
    {r : μ.productAlgebra} (h₀ : r.1.1.fst = 0)
    (hl : ∀ i, μ.evalPair (some (α i)) none r.1 = 0)
    (hr : ∀ i, μ.evalPair none (some (β i)) r.1 = 0)
    (ht : ∀ i j, μ.evalPair (some (α i)) (some (β j)) r.1 = 0) : r.1 = 0 := by
  obtain ⟨x, rfl⟩ := μ.exists_targetMap_eq_of_evalPair hf α β hα hβ h₀
    (fun i => (hl i).trans (map_zero _).symm) (fun i => (hr i).trans (map_zero _).symm)
  have hx : x.fst = 0 := by
    rwa [μ.targetMap_fst, Unitization.algebraMap_eq_inl, Unitization.fst_inl] at h₀
  have hs : x.snd = 0 := hγ _ fun i j => by
    have h := ht i j
    rwa [evalPair_target, Option.map₂_some_some, faceEval_some, hx, map_zero, zero_add] at h
  refine Prod.ext ((μ.targetMap_fst x).trans ?_) (Prod.ext ((μ.targetMap_snd x).trans ?_)
    (funext fun p => funext fun q => (μ.targetMap_value x p q).trans ?_))
  · rw [hx, map_zero]; rfl
  · rw [hx, map_zero]; rfl
  · rw [hx, hs, map_zero, zero_add]; rfl

end Pairing

section Embeddings

variable {G X H P Q₁ Q₂ Q₃ V : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [Ring V] [Algebra ℂ V]

/-- Sections with a unit as families on triples, through a map of operators and a map of index
sets. -/
def secFaces (τ : CompactOperatorBundle G X H P) (L : (H →L[ℂ] H) →ₐ[ℂ] V)
    (k : Option Q₁ → Option Q₂ → Option Q₃ → Option P) :
    Unitization ℂ τ.sectionAlgebra →ₐ[ℂ] FrameFaces V Q₁ Q₂ Q₃ :=
  FrameFaces.lift (Unitization.fstHom ℂ _) fun a b d => L.comp (τ.faceEval (k a b d))

variable {τ : CompactOperatorBundle G X H P} {L : (H →L[ℂ] H) →ₐ[ℂ] V}
  {k : Option Q₁ → Option Q₂ → Option Q₃ → Option P}

/-- The values of a section without scalar part. -/
theorem secFaces_sub (x : Unitization ℂ τ.sectionAlgebra) (a : Option Q₁) (b : Option Q₂)
    (d : Option Q₃) :
    (secFaces τ L k x - algebraMap ℂ (FrameFaces V Q₁ Q₂ Q₃) x.fst).2 a b d =
      (k a b d).elim 0 fun p => L (x.snd.1 p) := by
  change L (τ.faceEval (k a b d) x) - algebraMap ℂ V x.fst = _
  cases k a b d <;> simp [faceEval_none, faceEval_some]

/-- Reindexing composes the index map. -/
theorem reindex_secFaces (φ₁ : Option Q₁ → Option Q₁) (φ₂ : Option Q₂ → Option Q₂)
    (φ₃ : Option Q₃ → Option Q₃) (x : Unitization ℂ τ.sectionAlgebra) :
    FrameFaces.reindex V φ₁ φ₂ φ₃ (secFaces τ L k x) =
      secFaces τ L (fun a b d => k (φ₁ a) (φ₂ b) (φ₃ d)) x :=
  rfl

/-- Families with an entry at infinity in every value are scalar. -/
theorem secFaces_none (x : Unitization ℂ τ.sectionAlgebra) :
    secFaces (Q₁ := Q₁) (Q₂ := Q₂) (Q₃ := Q₃) τ L (fun _ _ _ => none) x =
      algebraMap ℂ (FrameFaces V Q₁ Q₂ Q₃) x.fst :=
  Prod.ext rfl (funext fun _ => funext fun _ => funext fun _ => L.commutes _)

variable [MulAction G Q₁] [MulAction G Q₂] [MulAction G Q₃]

/-- Sections as families commute with translations, if the index map does. -/
theorem secFaces_action (hk : ∀ (g : G) a b d,
      (k a b d).map (g • ·) = k (a.map (g • ·)) (b.map (g • ·)) (d.map (g • ·))) (g : G)
    (x : Unitization ℂ τ.sectionAlgebra) :
    secFaces τ L k (τ.action g x) = FrameFaces.translate V g (secFaces τ L k x) := by
  refine Prod.ext ?_ (funext fun a => funext fun b => funext fun d => ?_)
  · exact τ.fst_action g x
  · exact congrArg L ((τ.faceEval_action g (k a b d) x).trans (by rw [hk]; rfl))

end Embeddings

namespace Pairing

section Embeddings

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P Q₁ Q₂ Q₃ V : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [Ring V] [Algebra ℂ V]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}

/-- The algebra of products as families on triples, through a map of operators and two maps of
index sets. -/
def pairFaces (μ : Pairing τ₁ τ₂ τ f) (L : (H →L[ℂ] H) →ₐ[ℂ] V)
    (i : Option Q₁ → Option Q₂ → Option Q₃ → Option P₁)
    (j : Option Q₁ → Option Q₂ → Option Q₃ → Option P₂) :
    μ.productAlgebra →ₐ[ℂ] FrameFaces V Q₁ Q₂ Q₃ :=
  FrameFaces.lift ((Unitization.fstHom ℂ _).comp μ.toLeft)
    fun a b d => L.comp ((μ.evalPair (i a b d) (j a b d)).comp μ.productAlgebra.val)

variable {μ : Pairing τ₁ τ₂ τ f} {L : (H →L[ℂ] H) →ₐ[ℂ] V}
  {i : Option Q₁ → Option Q₂ → Option Q₃ → Option P₁}
  {j : Option Q₁ → Option Q₂ → Option Q₃ → Option P₂}

/-- The first factor in the families. -/
theorem pairFaces_left (x : Unitization ℂ τ₁.sectionAlgebra) :
    μ.pairFaces L i j (μ.commutingMaps.left x) = secFaces τ₁ (L.comp μ.left) i x :=
  Prod.ext ((congrArg (Unitization.fstHom ℂ τ₁.sectionAlgebra)
      (μ.toLeft_commutingMaps x 0).1 :))
    (funext fun _ => funext fun _ => funext fun _ => congrArg L (μ.evalPair_left _ _ x))

/-- The second factor in the families. -/
theorem pairFaces_right (y : Unitization ℂ τ₂.sectionAlgebra) :
    μ.pairFaces L i j (μ.commutingMaps.right y) = secFaces τ₂ (L.comp μ.right) j y :=
  Prod.ext ((congrArg (Unitization.fstHom ℂ τ₁.sectionAlgebra)
      (μ.toLeft_commutingMaps 0 y).2 :).trans (AlgHom.commutes _ _))
    (funext fun _ => funext fun _ => funext fun _ => congrArg L (μ.evalPair_right _ _ y))

/-- The target in the families. -/
theorem pairFaces_target (x : Unitization ℂ τ.sectionAlgebra) :
    μ.pairFaces L i j (μ.targetMap x) =
      secFaces τ L (fun a b d => Option.map₂ μ.frame (i a b d) (j a b d)) x :=
  Prod.ext ((congrArg (Unitization.fstHom ℂ τ₁.sectionAlgebra)
      (μ.quotients_targetMap x).1 :).trans (AlgHom.commutes _ _))
    (funext fun _ => funext fun _ => funext fun _ => congrArg L (μ.evalPair_target _ _ x))

/-- Products as families are determined by their values, if the sections are determined on the
chosen frames and each of these, or pair of these, is a value of the index maps. -/
theorem pairFaces_injective (hf : IsHomeomorph f.1) (hL : Function.Injective L) {κ₁ κ₂ : Type*}
    (α : κ₁ → P₁) (β : κ₂ → P₂) (hα : ∀ s : τ₁.sectionAlgebra, (∀ i, s.1 (α i) = 0) → s = 0)
    (hβ : ∀ s : τ₂.sectionAlgebra, (∀ i, s.1 (β i) = 0) → s = 0)
    (hγ : ∀ s : τ.sectionAlgebra, (∀ i j, s.1 (μ.frame (α i) (β j)) = 0) → s = 0)
    (h₁ : ∀ m, ∃ a b d, i a b d = some (α m) ∧ j a b d = none)
    (h₂ : ∀ n, ∃ a b d, i a b d = none ∧ j a b d = some (β n))
    (h₁₂ : ∀ m n, ∃ a b d, i a b d = some (α m) ∧ j a b d = some (β n)) :
    Function.Injective (μ.pairFaces L i j) := by
  refine (injective_iff_map_eq_zero _).2 fun r hr => ?_
  have hz : ∀ a b d, μ.evalPair (i a b d) (j a b d) r.1 = 0 := fun a b d =>
    hL ((congrFun (congrFun (congrFun (congrArg Prod.snd hr) a) b) d).trans (map_zero L).symm)
  refine Subtype.ext (μ.eq_zero_of_evalPair hf α β hα hβ hγ (congrArg Prod.fst hr) (fun m => ?_)
    (fun n => ?_) fun m n => ?_)
  · obtain ⟨a, b, d, ha, hb⟩ := h₁ m
    exact ha ▸ hb ▸ hz a b d
  · obtain ⟨a, b, d, ha, hb⟩ := h₂ n
    exact ha ▸ hb ▸ hz a b d
  · obtain ⟨a, b, d, ha, hb⟩ := h₁₂ m n
    exact ha ▸ hb ▸ hz a b d

variable [MulAction G Q₁] [MulAction G Q₂] [MulAction G Q₃]

/-- Products as families commute with translations, if the index maps do. -/
theorem pairFaces_action
    (hi : ∀ (g : G) a b d,
      (i a b d).map (g • ·) = i (a.map (g • ·)) (b.map (g • ·)) (d.map (g • ·)))
    (hj : ∀ (g : G) a b d,
      (j a b d).map (g • ·) = j (a.map (g • ·)) (b.map (g • ·)) (d.map (g • ·)))
    (g : G) (r : μ.productAlgebra) :
    μ.pairFaces L i j (μ.productAction g r) = FrameFaces.translate V g (μ.pairFaces L i j r) := by
  refine Prod.ext ?_ (funext fun a => funext fun b => funext fun d => ?_)
  · exact τ₁.fst_action g r.1.1
  · exact congrArg L ((μ.evalPair_action g _ _ r).trans (by rw [hi, hj]; rfl))

end Embeddings

end Pairing

end CompactOperatorBundle

end KTheory
