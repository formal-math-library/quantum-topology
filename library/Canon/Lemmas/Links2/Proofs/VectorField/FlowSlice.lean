import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Slices
import Canon.Published2.VectorField.TransversalSection
import Mathlib.LinearAlgebra.Alternating.Curry

/-!
# Slices of a flow and positive transversal sections

The proofs speak of a slice `κ` of a vector field `v` on an oriented four-manifold: a smooth map of
an oriented three-manifold whose positive frames, followed by the reversed field `-v`, are positive
frames of the four-manifold. The official notion is that of a positive transversal section: an
immersion complementary to the field, such that the field followed by a positive frame of the
section is a positive frame of the manifold. In dimension four both rules orient the section in the
same way, and a frame can only be positive if it is linearly independent; so the two notions agree
for every map, every field and all orientations.

## Main results

* `Published2.Links.FlowSlice.isFlowSlice_iff`.
-/

open Module Canon
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FlowSlice

section Linear

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  (h : finrank ℝ E + 1 = finrank ℝ F) (A : E →ₗ[ℝ] F) (w : F)

/-- The images of a frame under a linear map, after a further vector. -/
def complete (u : Fin (finrank ℝ E) → E) (i : Fin (finrank ℝ F)) : F :=
  (Fin.cons w fun j => A (u j) : Fin (finrank ℝ E + 1) → F) (Fin.cast h.symm i)

/-- A form on completed frames is a form on frames. -/
theorem exists_form (f : F [⋀^Fin (finrank ℝ F)]→ₗ[ℝ] ℝ) :
    ∃ g : E [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ, ∀ u, g u = f (complete h A w u) :=
  ⟨((f.domDomCongr (finCongr h.symm)).curryLeft w).compLinearMap A, fun u => by
    simp only [AlternatingMap.compLinearMap_apply, AlternatingMap.curryLeft_apply_apply,
      AlternatingMap.domDomCongr_apply]
    rfl⟩

/-- The completed frame is linearly independent exactly when the images of the frame are and do not
span the vector. -/
theorem linearIndependent_complete_iff (u : Fin (finrank ℝ E) → E) :
    LinearIndependent ℝ (complete h A w u) ↔
      LinearIndependent ℝ (A ∘ u) ∧ w ∉ Submodule.span ℝ (Set.range (A ∘ u)) := by
  rw [← linearIndependent_finCons]
  exact linearIndependent_equiv' (finCongr h.symm) rfl

/-- In dimension four a frame of three vectors followed by the negative of a vector is positive
exactly when the vector followed by the frame is. -/
theorem alternating_snoc_neg (f : F [⋀^Fin 4]→ₗ[ℝ] ℝ) (u : Fin 3 → F) (w : F) :
    f (Fin.snoc u (-w) : Fin 4 → F) = f (Fin.cons w u : Fin 4 → F) := by
  have h1 := f.map_perm (Fin.cons (-w) u : Fin 4 → F) (finRotate 4)
  have h2 := f.map_update_neg (Fin.cons w u : Fin 4 → F) 0 w
  rw [Fin.update_cons_zero, Fin.update_cons_zero] at h2
  rw [Fin.snoc_eq_cons_rotate]
  refine h1.trans ?_
  rw [h2, sign_finRotate]
  simp [Units.smul_def]

/-- In dimension four, three vectors followed by the negative of a vector are a positive frame
exactly when the vector followed by their images is. -/
theorem isPositiveFrame_snoc_neg_iff (hE : finrank ℝ E = 3) (hF : finrank ℝ F = 4)
    (o : Orientation ℝ F (Fin (finrank ℝ F))) (u : Fin 3 → E) :
    (IsPositiveFrame o fun i => (Fin.snoc (fun j => A (u j)) (-w) : Fin 4 → F) (Fin.cast hF i)) ↔
      IsPositiveFrame o (complete h A w fun i => u (Fin.cast hE i)) := by
  induction o using Module.Ray.ind with | h f hf =>
  rw [isPositiveFrame_rayOfNeZero, isPositiveFrame_rayOfNeZero]
  have key := alternating_snoc_neg (f.domDomCongr (finCongr hF)) (fun j => A (u j)) w
  rw [AlternatingMap.domDomCongr_apply, AlternatingMap.domDomCongr_apply] at key
  have hc : (complete h A w fun i => u (Fin.cast hE i)) =
      (Fin.cons w fun j => A (u j) : Fin 4 → F) ∘ finCongr hF := by
    funext i
    obtain ⟨i, rfl⟩ := (finCongr h).surjective i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · rfl
  rw [hc, ← key]
  rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A linear map sends positive frames, completed by a vector in front, to positive frames exactly
when it is injective, its image and the vector span complementary subspaces, and the completed
frames decide the orientation. -/
theorem forall_isPositiveFrame_complete_iff (hE : finrank ℝ E ≠ 0)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) (o' : Orientation ℝ F (Fin (finrank ℝ F))) :
    (∀ u, IsPositiveFrame o u → IsPositiveFrame o' (complete h A w u)) ↔
      Function.Injective A ∧ w ≠ 0 ∧ IsCompl (LinearMap.range A) (Submodule.span ℝ {w}) ∧
        ∀ (b : Basis (Fin (finrank ℝ E)) ℝ E) (c : Basis (Fin (finrank ℝ F)) ℝ F),
          c (Fin.cast h 0) = w → (∀ i, c (Fin.cast h i.succ) = A (b i)) →
            (b.orientation = o ↔ c.orientation = o') := by
  have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, Nat.pos_of_ne_zero hE⟩⟩
  obtain ⟨b₀, rfl⟩ : ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, b.orientation = o :=
    ⟨_, Basis.orientation_adjustToOrientation (finBasis ℝ E) o⟩
  induction o' using Module.Ray.ind with | h f hf =>
  obtain ⟨g, hg⟩ := exists_form h A w f
  have hgb : ∀ u, f (complete h A w u) = g b₀ * b₀.det u := fun u => by
    rw [← hg]
    conv_lhs => rw [g.eq_smul_basis_det b₀]
    rfl
  have hspan : Submodule.span ℝ (Set.range (A ∘ b₀)) = LinearMap.range A := by
    rw [Set.range_comp, Submodule.span_image, b₀.span_eq, Submodule.map_top]
  simp only [Basis.isPositiveFrame_orientation, isPositiveFrame_rayOfNeZero, hgb]
  constructor
  · intro hA
    have h1 : 0 < g b₀ := by
      have := hA b₀ (by rw [b₀.det_self]; exact one_pos)
      rwa [b₀.det_self, mul_one] at this
    have hli : LinearIndependent ℝ (complete h A w b₀) := by
      by_contra h'
      exact h1.ne' ((hg b₀).trans (f.map_linearDependent _ h'))
    obtain ⟨hli', hw⟩ := (linearIndependent_complete_iff h A w b₀).1 hli
    have hinj : Function.Injective A := LinearMap.injective_of_linearIndependent b₀.span_eq hli'
    rw [hspan] at hw
    have hw0 : w ≠ 0 := fun h0 => hw (h0 ▸ Submodule.zero_mem _)
    have hd : Disjoint (LinearMap.range A) (Submodule.span ℝ {w}) :=
      (Submodule.disjoint_span_singleton' hw0).2 hw
    refine ⟨hinj, hw0, ⟨hd, codisjoint_iff.2 (Submodule.eq_top_of_disjoint _ _ ?_ hd)⟩,
      fun b c hc0 hc => ?_⟩
    · rw [finrank_span_singleton hw0, LinearMap.finrank_range_of_inj hinj, h]
    · have hcb : ⇑c = complete h A w b := by
        funext i
        obtain ⟨i, rfl⟩ := (finCongr h).surjective i
        refine Fin.cases hc0 (fun i => ?_) i
        exact hc i
      rw [eq_comm, ← isPositiveFrame_basis_iff, Basis.isPositiveFrame_orientation, eq_comm,
        ← isPositiveFrame_basis_iff, isPositiveFrame_rayOfNeZero, hcb, hgb,
        mul_pos_iff_of_pos_left h1]
  · rintro ⟨hA, hw, hc, ho⟩ u hu
    have hli : LinearIndependent ℝ (complete h A w b₀) :=
      (linearIndependent_complete_iff h A w b₀).2
        ⟨b₀.linearIndependent.map' A (LinearMap.ker_eq_bot.2 hA),
          fun h' => (Submodule.disjoint_span_singleton' hw).1 hc.disjoint (hspan ▸ h')⟩
    have : Nonempty (Fin (finrank ℝ F)) := ⟨Fin.cast h 0⟩
    let c := basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin _)
    have hcb : ⇑c = complete h A w b₀ := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    have h1 := (ho b₀ c (by rw [hcb]; rfl) fun i => by rw [hcb]; rfl).1 rfl
    rw [eq_comm, ← isPositiveFrame_basis_iff, isPositiveFrame_rayOfNeZero, hcb, hgb, b₀.det_self,
      mul_one] at h1
    exact mul_pos h1 hu

end Linear

section Frames

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable (I) in
/-- A tangent vector at a point. -/
def vec (x : M) (w : E) : TangentBundle I M := ⟨x, w⟩

/-- Positive frames at a point are the positive frames of the tangent space. -/
theorem isPositiveTangentFrame_mk_iff {n : ℕ} [NeZero n] (o : Manifold.Orientation I M)
    (h : finrank ℝ E = n) (x : M) (u : Fin n → E) :
    IsPositiveTangentFrame o.toOther (fun i => vec I x (u i)) ↔
      IsPositiveFrame (E := E) (o.toFun x) fun i => u (Fin.cast h i) := by
  constructor
  · rintro ⟨y, h', hy, hu⟩
    obtain rfl : x = y := hy 0
    exact hu
  · exact fun hu => ⟨x, h, fun _ => rfl, hu⟩

/-- A positive frame is a frame at one point. -/
theorem exists_eq_mk {n : ℕ} {o : Canon.ManifoldOrientation I M} {e : Fin n → TangentBundle I M}
    (he : IsPositiveTangentFrame o e) : ∃ (x : M) (u : Fin n → E), e = fun i => vec I x (u i) := by
  obtain ⟨x, -, hx, -⟩ := he
  refine ⟨x, fun i => (e i).2, funext fun i => ?_⟩
  have h := hx i
  show e i = vec I x (e i).2
  generalize e i = p at h ⊢
  obtain ⟨y, w⟩ := p
  obtain rfl : y = x := h
  rfl

end Frames

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oX : Manifold.Orientation (𝓡 4) X} {oY : Manifold.Orientation (𝓡 3) Y}
  {v : X → EuclideanSpace ℝ (Fin 4)} {κ : Y → X}

omit [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 3) ∞ Y] in
/-- The completed frame of the proofs at one point. -/
theorem sliceTuple_mk (x : Y) (u : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    sliceTuple v κ (fun i => vec (𝓡 3) x (u i)) = fun i => vec (𝓡 4) (κ x) ((Fin.snoc
      (fun j => (mfderiv (𝓡 3) (𝓡 4) κ x (u j) : EuclideanSpace ℝ (Fin 4))) (-v (κ x)) :
        Fin 4 → EuclideanSpace ℝ (Fin 4)) i) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact (sliceTuple_last _).trans (congrArg (vec (𝓡 4) (κ x))
      (Fin.snoc_last (α := fun _ => EuclideanSpace ℝ (Fin 4)) _ _).symm)
  · exact (sliceTuple_castSucc _ j).trans (congrArg (vec (𝓡 4) (κ x))
      (Fin.snoc_castSucc (α := fun _ => EuclideanSpace ℝ (Fin 4)) _
        (fun j => (mfderiv (𝓡 3) (𝓡 4) κ x (u j) : EuclideanSpace ℝ (Fin 4))) j).symm)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The completed frames of the proofs are positive exactly when the official ones are. -/
theorem isPositiveTangentFrame_sliceTuple_iff (h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 =
    finrank ℝ (EuclideanSpace ℝ (Fin 4))) (x : Y) (u : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    IsPositiveTangentFrame oX.toOther (sliceTuple v κ fun i => vec (𝓡 3) x (u i)) ↔
      IsPositiveFrame (E := EuclideanSpace ℝ (Fin 4)) (oX.toFun (κ x))
        (complete h (mfderiv (𝓡 3) (𝓡 4) κ x).toLinearMap (v (κ x)) fun i =>
          u (Fin.cast finrank_euclideanSpace_fin i)) := by
  rw [sliceTuple_mk, isPositiveTangentFrame_mk_iff oX finrank_euclideanSpace_fin]
  exact isPositiveFrame_snoc_neg_iff h _ _ _ _ _ _

/-- At a point the two notions agree. -/
theorem forall_isPositiveTangentFrame_iff (h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 =
    finrank ℝ (EuclideanSpace ℝ (Fin 4))) (x : Y) :
    (∀ u : Fin 3 → EuclideanSpace ℝ (Fin 3),
      IsPositiveTangentFrame oY.toOther (fun i => vec (𝓡 3) x (u i)) →
        IsPositiveTangentFrame oX.toOther (sliceTuple v κ fun i => vec (𝓡 3) x (u i))) ↔
      ∀ u : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3),
        IsPositiveFrame (E := EuclideanSpace ℝ (Fin 3)) (oY.toFun x) u →
          IsPositiveFrame (E := EuclideanSpace ℝ (Fin 4)) (oX.toFun (κ x))
            (complete h (mfderiv (𝓡 3) (𝓡 4) κ x).toLinearMap (v (κ x)) u) := by
  constructor
  · intro H u hu
    exact (isPositiveTangentFrame_sliceTuple_iff h x fun i =>
      u (Fin.cast finrank_euclideanSpace_fin.symm i)).1 (H _
        ((isPositiveTangentFrame_mk_iff oY finrank_euclideanSpace_fin x _).2 hu))
  · intro H u hu
    exact (isPositiveTangentFrame_sliceTuple_iff h x u).2 (H _
      ((isPositiveTangentFrame_mk_iff oY finrank_euclideanSpace_fin x u).1 hu))

/-- Slices of a flow are positive transversal sections, for official orientations. -/
theorem isFlowSlice_toOther_iff :
    IsFlowSlice oX.toOther v oY.toOther κ ↔ VectorField.IsPositiveSection oY κ v oX := by
  have h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp
  have key : ∀ x : Y, _ := fun x => (forall_isPositiveTangentFrame_iff (oX := oX) (oY := oY)
    (v := v) (κ := κ) h x).trans (forall_isPositiveFrame_complete_iff h _ _ (by simp) _ _)
  constructor
  · intro H
    have H' := fun x => (key x).1 fun u hu => H.oriented _ hu
    exact
      { contMDiff := H.contMDiff
        injective_mfderiv := fun x => (H' x).1
        ne_zero := fun x => (H' x).2.1
        isCompl := fun x => (H' x).2.2.1
        orientation_eq_iff := ⟨h, fun x => (H' x).2.2.2⟩ }
  · intro H
    refine ⟨H.contMDiff, fun e he => ?_⟩
    obtain ⟨x, u, rfl⟩ := exists_eq_mk he
    obtain ⟨_, H'⟩ := H.orientation_eq_iff
    exact (key x).2 ⟨H.injective_mfderiv x, H.ne_zero x, H.isCompl x, H' x⟩ u he

/-- **Slices of a flow.** A map is a slice of a field, for orientations of the three-manifold and of
the four-manifold, exactly when it is a positive transversal section of the field for the same
orientations. -/
theorem isFlowSlice_iff (oX : Canon.ManifoldOrientation (𝓡 4) X)
    (oY : Canon.ManifoldOrientation (𝓡 3) Y) : IsFlowSlice oX v oY κ ↔
      VectorField.IsPositiveSection (Manifold.Orientation.ofOther oY) κ v (.ofOther oX) :=
  isFlowSlice_toOther_iff (oX := .ofOther oX) (oY := .ofOther oY)

end Published2.Links.FlowSlice
