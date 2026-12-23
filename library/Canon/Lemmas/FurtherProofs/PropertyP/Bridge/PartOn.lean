/-
Open embeddings of parts of framed four-manifolds with a twisted symmetry.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Place
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Restrict

/-!
# Embeddings of open subsets

A map between pieces may be an open embedding on an open subset only.  Such maps are composed,
inverted and put together.

## Main definitions

* `FurtherProofs.PropertyP.Piece.IsPartOn f U`: the map `f` is an embedding on `U`.

## Main results

* `FurtherProofs.PropertyP.Piece.IsPartOn.union`: maps on two subsets are put together.
* `FurtherProofs.PropertyP.Piece.IsPartOn.exists_inverse`: the inverse.
* `FurtherProofs.PropertyP.Piece.IsPart.exists_union`: a map on a part and a map off it.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y Z : Piece G q}

/-- On the open set `U` the map `f` is an open embedding which commutes with the group and
preserves the orientation. -/
structure IsPartOn (f : X → Y) (U : Set X) : Prop where
  isOpen : IsOpen U
  smul_mem (g : G) {x : X} : x ∈ U → g • x ∈ U
  injOn : InjOn f U
  contMDiffOn : ContMDiffOn (𝓡 4) (𝓡 4) ∞ f U
  map_smul (g : G) {x : X} : x ∈ U → f (g • x) = g • f x
  exists_matrix {x : X} : x ∈ U → ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧
    ∀ i, mfderiv (𝓡 4) (𝓡 4) f x (X.frame i x) = ∑ j, A i j • Y.frame j (f x)

theorem isPartOn_univ {f : X → Y} : IsPartOn f univ ↔ IsPart f :=
  ⟨fun h => ⟨injOn_univ.1 h.injOn, contMDiffOn_univ.1 h.contMDiffOn, fun g _ =>
    h.map_smul g trivial, fun _ => h.exists_matrix trivial⟩, fun h => ⟨isOpen_univ, fun _ _ _ =>
      trivial, h.injective.injOn, h.contMDiff.contMDiffOn, fun g x _ => h.map_smul g x, fun {x} _ =>
        h.exists_matrix x⟩⟩

namespace IsPartOn

variable {g : Y → Z} {f f' : X → Y} {U V : Set X} {W : Set Y}

theorem contMDiffAt (hf : IsPartOn f U) {x : X} (hx : x ∈ U) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x :=
  (hf.contMDiffOn x hx).contMDiffAt (hf.isOpen.mem_nhds hx)

theorem comp (hg : IsPartOn g W) (hf : IsPartOn f U) (h : MapsTo f U W) :
    IsPartOn (g ∘ f) U where
  isOpen := hf.isOpen
  smul_mem := hf.smul_mem
  injOn := hg.injOn.comp hf.injOn h
  contMDiffOn := hg.contMDiffOn.comp hf.contMDiffOn h
  map_smul k {x} hx := by
    simp only [Function.comp_apply, hf.map_smul k hx, hg.map_smul k (h hx)]
  exists_matrix {x} hx := by
    obtain ⟨A, hA, hA'⟩ := hf.exists_matrix hx
    obtain ⟨B, hB, hB'⟩ := hg.exists_matrix (h hx)
    refine ⟨A * B, by rw [Matrix.det_mul]; exact mul_pos hA hB, fun i => ?_⟩
    rw [mfderiv_comp_apply x ((hg.contMDiffAt (h hx)).mdifferentiableAt (by simp))
      ((hf.contMDiffAt hx).mdifferentiableAt (by simp)), hA', map_sum]
    simp only [_root_.map_smul, hB', Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm

theorem mono (hf : IsPartOn f U) (hV : IsOpen V) (hVg : ∀ (g : G), ∀ x ∈ V, g • x ∈ V)
    (h : V ⊆ U) : IsPartOn f V where
  isOpen := hV
  smul_mem g x := hVg g x
  injOn := hf.injOn.mono h
  contMDiffOn := hf.contMDiffOn.mono h
  map_smul g _ hx := hf.map_smul g (h hx)
  exists_matrix hx := hf.exists_matrix (h hx)

theorem congr (hf : IsPartOn f U) (h : EqOn f' f U) : IsPartOn f' U where
  isOpen := hf.isOpen
  smul_mem := hf.smul_mem
  injOn := hf.injOn.congr h.symm
  contMDiffOn := hf.contMDiffOn.congr h
  map_smul g x hx := by rw [h (hf.smul_mem g hx), h hx, hf.map_smul g hx]
  exists_matrix {x} hx := by
    rw [(h.eventuallyEq_of_mem (hf.isOpen.mem_nhds hx)).mfderiv_eq, h hx]
    exact hf.exists_matrix hx

/-- A map which is an embedding on two subsets is one on the union if it is injective there. -/
theorem union (hU : IsPartOn f U) (hV : IsPartOn f V) (h : InjOn f (U ∪ V)) :
    IsPartOn f (U ∪ V) where
  isOpen := hU.isOpen.union hV.isOpen
  smul_mem g _ := Or.imp (hU.smul_mem g) (hV.smul_mem g)
  injOn := h
  contMDiffOn := by
    rintro x (hx | hx)
    · exact (hU.contMDiffAt hx).contMDiffWithinAt
    · exact (hV.contMDiffAt hx).contMDiffWithinAt
  map_smul g _ hx := hx.elim (hU.map_smul g) (hV.map_smul g)
  exists_matrix hx := hx.elim hU.exists_matrix hV.exists_matrix

end IsPartOn

/-- The derivative of a map on an open subset as a piece. -/
theorem mfderiv_restrict {U : Opens X} {f : X → Y} {x : U}
    (hf : MDifferentiableAt (𝓡 4) (𝓡 4) f x) :
    mfderiv (𝓡 4) (𝓡 4) (fun x : U => f x) x = mfderiv (𝓡 4) (𝓡 4) f x := by
  have h := mfderiv_comp x hf
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (I := 𝓡 4) (by simp))
  rw [mfderiv_opens_subtype_val] at h
  exact h

/-- A map is an embedding on an open subset if it embeds the subset as a piece. -/
theorem isPartOn_iff_isPart_restrict {f : X → Y} {U : Opens X}
    {hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U} :
    IsPartOn f U ↔ IsPart (X := X.restrict U hU) (Y := Y) fun x : U => f x := by
  refine ⟨fun hf => ⟨fun x y h => Subtype.ext (hf.injOn x.2 y.2 h), fun x =>
    (hf.contMDiffAt x.2).comp x (contMDiff_subtype_val x), fun g x => hf.map_smul g x.2,
      fun x => ?_⟩, fun hf => ?_⟩
  · obtain ⟨A, hA, hA'⟩ := hf.exists_matrix x.2
    exact ⟨A, hA, fun i => (congrArg (fun B => B (X.frame i (Subtype.val (p := (· ∈ U)) x)))
      (mfderiv_restrict ((hf.contMDiffAt x.2).mdifferentiableAt (by simp)))).trans (hA' i)⟩
  · have h : ∀ x ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x := fun x hx =>
      (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U))).1 (hf.contMDiff ⟨x, hx⟩)
    refine ⟨U.2, fun g x => hU g x, fun x hx y hy h => congrArg Subtype.val
      (hf.injective (a₁ := (⟨x, hx⟩ : U)) (a₂ := (⟨y, hy⟩ : U)) h), fun x hx =>
        (h x hx).contMDiffWithinAt, fun g x hx => hf.map_smul g (⟨x, hx⟩ : U), fun {x} hx => ?_⟩
    obtain ⟨A, hA, hA'⟩ := hf.exists_matrix (⟨x, hx⟩ : U)
    exact ⟨A, hA, fun i => (congrArg (fun B => B (X.frame i x)) (mfderiv_restrict (x := ⟨x, hx⟩)
      ((h x hx).mdifferentiableAt (by simp)))).symm.trans (hA' i)⟩

namespace IsPartOn

variable {f : X → Y} {U : Set X} (hf : IsPartOn f U)

include hf

theorem isPart_restrict :
    IsPart (X := X.restrict ⟨U, hf.isOpen⟩ fun g _ => hf.smul_mem g) (Y := Y)
      fun x : (⟨U, hf.isOpen⟩ : Opens X) => f x :=
  isPartOn_iff_isPart_restrict.1 hf

theorem isLocalDiffeomorphAt {x : X} (hx : x ∈ U) : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f x := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hf.isOpen.mem_nhds hx) fun y hy => hf.contMDiffAt hy) ?_
  have h := mfderiv_restrict (U := ⟨U, hf.isOpen⟩) (x := ⟨x, hx⟩)
    ((hf.contMDiffAt hx).mdifferentiableAt (by simp))
  exact h ▸ hf.isPart_restrict.bijective_mfderiv (⟨x, hx⟩ : U)

theorem isOpen_image : IsOpen (f '' U) := by
  rw [image_eq_range]
  exact hf.isPart_restrict.isOpenEmbedding.isOpen_range

/-- The inverse of an embedding of an open subset. -/
theorem exists_inverse [Nonempty X] : ∃ h : Y → X, IsPartOn h (f '' U) ∧ ∀ x ∈ U, h (f x) = x := by
  have h1 : ∀ x ∈ U, Function.invFunOn f U (f x) = x := fun x hx =>
    hf.injOn.leftInvOn_invFunOn hx
  have h2 : ∀ x ∈ U, Function.invFunOn f U ∘ f =ᶠ[𝓝 x] id := fun x hx =>
    eventually_of_mem (hf.isOpen.mem_nhds hx) h1
  have h3 : ∀ x ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ (Function.invFunOn f U) (f x) := fun x hx =>
    (hf.isLocalDiffeomorphAt hx).contMDiffAt_comp_iff.1 (contMDiffAt_id.congr_of_eventuallyEq
      (h2 x hx))
  refine ⟨Function.invFunOn f U, ⟨hf.isOpen_image, ?_, ?_, ?_, ?_, ?_⟩, h1⟩
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨g • x, hf.smul_mem g hx, hf.map_smul g hx⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [h1 x hx, h1 y hy] at h
    rw [h]
  · rintro _ ⟨x, hx, rfl⟩
    exact (h3 x hx).contMDiffWithinAt
  · rintro g _ ⟨x, hx, rfl⟩
    rw [← hf.map_smul g hx, h1 _ (hf.smul_mem g hx), h1 x hx]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨A, hA, hA'⟩ := hf.exists_matrix hx
    have h4 : ∀ k, ∑ j, A k j • mfderiv (𝓡 4) (𝓡 4) (Function.invFunOn f U) (f x)
        (Y.frame j (f x)) = (X.frame k x : EuclideanSpace ℝ (Fin 4)) := fun k => by
      simp only [← _root_.map_smul, ← map_sum, ← hA' k]
      rw [← mfderiv_comp_apply x ((h3 x hx).mdifferentiableAt (by simp))
        ((hf.contMDiffAt hx).mdifferentiableAt (by simp)), (h2 x hx).mfderiv_eq, mfderiv_id]
      rfl
    have h5 : ∀ k, (X.frame k (Function.invFunOn f U (f x)) : EuclideanSpace ℝ (Fin 4)) =
        X.frame k x := fun k => by rw [h1 x hx]
    refine ⟨A⁻¹, by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_pos.2 hA,
      fun i => ?_⟩
    refine Eq.trans ?_ (Finset.sum_congr rfl fun k _ => congrArg (A⁻¹ i k • ·) ((h4 k).trans
      (h5 k).symm))
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul A hA.ne'.isUnit]
    simp [Matrix.one_apply]

end IsPartOn

/-- **A map on a part and a map off it** are put together. -/
theorem IsPart.exists_union [Nonempty Z] {j : Z → X} (hj : IsPart j) {C U : Set Z} (hCU : C ⊆ U)
    {h : Z → Y} (hh : IsPartOn h U) {f : X → Y} (hf : IsPartOn f (j '' C)ᶜ)
    (hfh : ∀ z ∈ U, z ∉ C → f (j z) = h z) (hd : MapsTo f (j '' C)ᶜ (h '' C)ᶜ) :
    ∃ F : X → Y, IsPart F ∧ (∀ z ∈ U, F (j z) = h z) ∧ ∀ x ∉ j '' C, F x = f x := by
  classical
  have hjU : IsPartOn j U := (isPartOn_univ.2 hj).mono hh.isOpen (fun g _ => hh.smul_mem g)
    (subset_univ _)
  obtain ⟨r, hr, hr1⟩ := hjU.exists_inverse
  let F : X → Y := fun x => if x ∈ j '' C then h (r x) else f x
  have h1 : ∀ x ∉ j '' C, F x = f x := fun x hx => if_neg hx
  have h2 : ∀ z ∈ U, F (j z) = h z := fun z hz => by
    by_cases hC : z ∈ C
    · exact (if_pos (mem_image_of_mem j hC)).trans (congrArg h (hr1 z hz))
    · exact (h1 _ ((hj.injective.mem_set_image).not.2 hC)).trans (hfh z hz hC)
  have h3 : IsPartOn F (j '' U) := by
    refine (hh.comp hr ?_).congr ?_
    · rintro _ ⟨z, hz, rfl⟩
      rwa [hr1 z hz]
    · rintro _ ⟨z, hz, rfl⟩
      exact (h2 z hz).trans (congrArg h (hr1 z hz)).symm
  have h4 : j '' U ∪ (j '' C)ᶜ = univ :=
    eq_univ_of_forall fun x => (em (x ∈ j '' C)).imp_left fun hx => image_mono hCU hx
  refine ⟨F, isPartOn_univ.1 (h4 ▸ h3.union (hf.congr h1) ?_), h2, h1⟩
  rw [h4]
  have h5 : ∀ z ∈ C, ∀ y ∉ j '' C, F (j z) ≠ F y := fun z hz y hy hzy => by
    rw [h2 z (hCU hz), h1 y hy] at hzy
    exact hd hy ⟨z, hz, hzy⟩
  intro x _ y _ hxy
  by_cases hx : x ∈ j '' C <;> by_cases hy : y ∈ j '' C
  · exact h3.injOn (image_mono hCU hx) (image_mono hCU hy) hxy
  · obtain ⟨z, hz, rfl⟩ := hx
    exact (h5 z hz y hy hxy).elim
  · obtain ⟨z, hz, rfl⟩ := hy
    exact (h5 z hz x hx hxy.symm).elim
  · rw [h1 x hx, h1 y hy] at hxy
    exact hf.injOn hx hy hxy

end FurtherProofs.PropertyP.Piece
