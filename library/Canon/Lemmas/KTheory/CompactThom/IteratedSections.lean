/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Collapse
import Canon.Lemmas.KTheory.Banach.Periodicity
import Canon.Lemmas.KTheory.Banach.SplitFaces
import Canon.Lemmas.FurtherProofs.PushForward.ThomHom

/-!
# Functions on a product inside the functions on the two compactifications

The functions on `X × Y` that vanish at infinity, with values in an algebra, are those functions
on the product of the two one-point compactifications whose values at infinity in each variable and
whose scalar part are constant.  These conditions are given by commuting idempotent endomorphisms,
so the inclusion is injective on equivariant `K_0`.

## Main results

* `KTheory.AlgAction.iteratedSections`: functions of two variables, one after the other.
* `KTheory.AlgAction.map_pairSections_injective`: the injectivity.
-/

noncomputable section

open Filter Topology
open scoped OnePoint ZeroAtInfty

namespace KTheory.AlgAction

/-- A function on the product of the compactifications that vanishes at infinity in each variable
vanishes at infinity on the product. -/
theorem exists_zeroAtInfty_of_faces {X Y A : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup A] (H : C(OnePoint X × OnePoint Y, A))
    (hX : ∀ y, H (∞, y) = 0) (hY : ∀ x, H (x, ∞) = 0) :
    ∃ f : C₀(X × Y, A), ∀ x y, f (x, y) = H ((x : OnePoint X), (y : OnePoint Y)) := by
  set e : X × Y → OnePoint X × OnePoint Y := Prod.map (↑) (↑)
  have he : IsOpenEmbedding e := OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe
  refine ⟨⟨⟨fun p => H (e p), H.continuous.comp he.continuous⟩, ?_⟩, fun _ _ => rfl⟩
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
  have hK : IsCompact {p | ε ≤ ‖H p‖} :=
    (isClosed_le continuous_const H.continuous.norm).isCompact
  have hr : {p | ε ≤ ‖H p‖} ⊆ Set.range e := by
    rintro ⟨a, b⟩ h
    induction a using OnePoint.rec with
    | infty => exact absurd h (by simp [hX, hε])
    | coe x =>
      induction b using OnePoint.rec with
      | infty => exact absurd h (by simp [hY, hε])
      | coe y => exact ⟨(x, y), rfl⟩
  refine mem_cocompact.2 ⟨_, he.isInducing.isCompact_preimage' hK hr, fun p hp => ?_⟩
  exact not_le.1 (show ¬ε ≤ ‖H (e p)‖ from hp)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  (α : AlgAction G A) (X Y : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [MulAction G Y] [ContinuousSMul G Y]

/-- The action on the functions of two variables. -/
abbrev pairAction : G →* (C(OnePoint X, C(OnePoint Y, WithLp 1 (Unitization ℂ A))) →ₐ[ℂ]
    C(OnePoint X, C(OnePoint Y, WithLp 1 (Unitization ℂ A)))) :=
  onePointAction X (onePointAction Y α.l1Action α.continuous_l1Action)
    (continuous_onePointAction Y α.l1Action α.continuous_l1Action)

variable (A) in
omit [T2Space Y] [LocallyCompactSpace Y] in
/-- The value at infinity depends continuously on the function. -/
theorem continuous_inftyEmb : Continuous (inftyEmb A Y) :=
  ContinuousMap.continuous_precomp (ContinuousMap.const (OnePoint Y) (∞ : OnePoint Y))

variable (A) in
omit [T2Space Y] [LocallyCompactSpace Y] in
/-- The scalar part depends continuously on the function. -/
theorem continuous_scalarEmb : Continuous (scalarEmb A Y) :=
  ContinuousMap.continuous_postcomp
    ⟨_, (continuous_algebraMap ℂ _).comp (continuous_fst_ofLp (A := A))⟩

variable (A) in
/-- The values at infinity in the first variable, the values at infinity in the second, and the
scalar parts, as endomorphisms of the functions of two variables. -/
def faces : List (C(OnePoint X, C(OnePoint Y, WithLp 1 (Unitization ℂ A))) →ₐ[ℂ]
    C(OnePoint X, C(OnePoint Y, WithLp 1 (Unitization ℂ A)))) :=
  [(constAlgHom (X := X)).comp (evalHom (∞ : OnePoint X)),
    (inftyEmb A Y).compLeftContinuous ℂ (continuous_inftyEmb A Y),
    (scalarEmb A Y).compLeftContinuous ℂ (continuous_scalarEmb A Y)]

variable (A) in
/-- The scalar part of the value at infinity in both variables. -/
def faceAug : C(OnePoint X, C(OnePoint Y, WithLp 1 (Unitization ℂ A))) →ₐ[ℂ] ℂ :=
  (l1Scalar.comp (evalHom (∞ : OnePoint Y))).comp (evalHom (∞ : OnePoint X))

omit [IsTopologicalGroup G] [T2Space X] [LocallyCompactSpace X] in
/-- The three endomorphisms are face maps. -/
theorem isFaceMap_faces : ∀ e ∈ faces A X Y, IsFaceMap (α.pairAction X Y) (faceAug A X Y) e := by
  simp only [faces, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨⟨fun g F => ?_, fun F => rfl, fun F => rfl⟩,
    ⟨compLeft_onePointAction _ _ (α.inftyEmb_equivariant Y), fun F => rfl, fun F => rfl⟩,
    ⟨compLeft_onePointAction _ _ (α.scalarEmb_equivariant Y),
      fun F => ContinuousMap.ext fun a => scalarEmb_scalarEmb Y (F a), fun F => ?_⟩⟩
  · ext a b
    simp
  · change l1Scalar (algebraMap ℂ (WithLp 1 (Unitization ℂ A)) (l1Scalar (F ∞ ∞))) = _
    rw [AlgHom.commutes]
    rfl

omit [IsTopologicalGroup G] [T2Space X] [LocallyCompactSpace X] in
/-- The augmentation is invariant. -/
theorem faceAug_pairAction (g : G)
    (F : C(OnePoint X, C(OnePoint Y, WithLp 1 (Unitization ℂ A)))) :
    faceAug A X Y (α.pairAction X Y g F) = faceAug A X Y F :=
  α.l1Scalar_l1Action g _

omit [T2Space X] [LocallyCompactSpace X] in
/-- The three endomorphisms commute. -/
theorem faces_comm : ∀ e ∈ faces A X Y, ∀ e' ∈ faces A X Y, ∀ F, e (e' F) = e' (e F) := by
  intro e he e' he' F
  simp only [faces, List.mem_cons, List.not_mem_nil, or_false] at he he'
  rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;> rfl

variable (A) in
/-- The functions on the product that vanish at infinity, with a unit adjoined, inside the functions
of two variables. -/
def pairSections : Unitization ℂ C₀(X × Y, A) →ₐ[ℂ]
    C(OnePoint X, C(OnePoint Y, WithLp 1 (Unitization ℂ A))) :=
  (collapseCurry X Y).comp (onePointHom (X × Y))

/-- The inclusion is equivariant. -/
theorem pairSections_equivariant (g : G) (F : Unitization ℂ C₀(X × Y, A)) :
    pairSections A X Y ((α.zeroAtInftySpace (X × Y)).unitAction g F) =
      α.pairAction X Y g (pairSections A X Y F) :=
  (congrArg (collapseCurry X Y) (α.onePointHom_equivariant (X × Y) g F)).trans
    (collapseCurry_onePointAction X Y α.l1Action α.continuous_l1Action g _)

/-- The image of the inclusion consists of the functions on which the face maps are scalar. -/
theorem mem_faceKernel_iff {H : C(OnePoint X, C(OnePoint Y, WithLp 1 (Unitization ℂ A)))} :
    H ∈ faceKernel (faces A X Y) ↔ ∃ F, pairSections A X Y F = H := by
  have hc : ∀ c : ℂ, WithLp.ofLp (algebraMap ℂ (WithLp 1 (Unitization ℂ A)) c) =
      Unitization.inl c := fun c => by
    rw [WithLp.unitization_algebraMap, Unitization.algebraMap_eq_inl]
  rw [mem_faceKernel]
  simp only [faces, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    mem_scalarFace]
  constructor
  · rintro ⟨⟨c, h₁⟩, ⟨c₂, h₂⟩, c₃, h₃⟩
    have e₁ : ∀ b, WithLp.ofLp (H ∞ b) = Unitization.inl c := fun b =>
      (congrArg (fun F => WithLp.ofLp (F ∞ b)) h₁).trans (hc c)
    have e₂ : ∀ a, WithLp.ofLp (H a ∞) = Unitization.inl c₂ := fun a =>
      (congrArg (fun F => WithLp.ofLp (F a ∞)) h₂).trans (hc c₂)
    have e₃ : ∀ a b, (WithLp.ofLp (H a b)).fst = c₃ := fun a b => by
      have h : l1Scalar (algebraMap ℂ (WithLp 1 (Unitization ℂ A)) (l1Scalar (H a b))) =
          l1Scalar (algebraMap ℂ (WithLp 1 (Unitization ℂ A)) c₃) :=
        congrArg (fun F => l1Scalar (F a b)) h₃
      rwa [AlgHom.commutes, AlgHom.commutes] at h
    have hc₁ : c = c₃ := by rw [← e₃ ∞ ∞, e₁, Unitization.fst_inl]
    obtain ⟨f, hf⟩ := exists_zeroAtInfty_of_faces
      (⟨fun p => (WithLp.ofLp (H p.1 p.2)).snd, (continuous_snd_ofLp (A := A)).comp
        H.uncurry.continuous⟩ : C(OnePoint X × OnePoint Y, A))
      (fun b => by simp [e₁]) fun a => by simp [e₂]
    refine ⟨Unitization.inl c₃ + Unitization.inr f, ContinuousMap.ext fun a => ContinuousMap.ext
      fun b => WithLp.ofLp_injective 1 ?_⟩
    rw [pairSections, AlgHom.comp_apply, collapseCurry_apply]
    induction a using OnePoint.rec with
    | infty => rw [onePointCollapse_infty_left, ofLp_onePointHom_infty, e₁, hc₁]; simp
    | coe x =>
      induction b using OnePoint.rec with
      | infty =>
        rw [onePointCollapse_infty_right, ofLp_onePointHom_infty, e₂,
          show c₂ = c₃ by rw [← e₃ x ∞, e₂, Unitization.fst_inl]]
        simp
      | coe y =>
        rw [onePointCollapse_coe, ofLp_onePointHom_coe]
        refine Unitization.ext ?_ ?_
        · simp [e₃]
        · simp [hf]
  · rintro ⟨F, rfl⟩
    have e₁ : ∀ p, (WithLp.ofLp (onePointHom (X × Y) F p)).fst = F.fst := fun p => by
      induction p using OnePoint.rec <;> simp [ofLp_onePointHom_infty, ofLp_onePointHom_coe]
    refine ⟨⟨F.fst, ContinuousMap.ext fun a => ContinuousMap.ext fun b =>
      WithLp.ofLp_injective 1 ?_⟩, ⟨F.fst, ContinuousMap.ext fun a => ContinuousMap.ext fun b =>
      WithLp.ofLp_injective 1 ?_⟩, F.fst, ContinuousMap.ext fun a => ContinuousMap.ext fun b => ?_⟩
    · refine Eq.trans ?_ (hc F.fst).symm
      exact (congrArg (fun p => WithLp.ofLp (onePointHom (X × Y) F p))
        (onePointCollapse_infty_left X Y ∞)).trans (ofLp_onePointHom_infty _ F)
    · refine Eq.trans ?_ (hc F.fst).symm
      exact (congrArg (fun p => WithLp.ofLp (onePointHom (X × Y) F p))
        (onePointCollapse_infty_right X Y a)).trans (ofLp_onePointHom_infty _ F)
    · exact congrArg (algebraMap ℂ (WithLp 1 (Unitization ℂ A))) (e₁ _)

/-- **Functions on a product that vanish at infinity map injectively** on equivariant `K_0` to the
functions of two variables on the compactifications. -/
theorem map_pairSections_injective (w : (α.zeroAtInftySpace (X × Y)).k0)
    (hw : equivariantK0.map (pairSections A X Y) (α.pairSections_equivariant X Y)
      (w : equivariantK0 (α.zeroAtInftySpace (X × Y)).unitAction) = 0) : w = 0 := by
  set W := C(OnePoint X, C(OnePoint Y, WithLp 1 (Unitization ℂ A)))
  set σ := α.pairAction X Y
  have hR : ∀ g, ∀ x ∈ (⊤ : Subalgebra ℂ W), σ g x ∈ (⊤ : Subalgebra ℂ W) :=
    fun _ _ _ => Algebra.mem_top
  have hl := α.isFaceMap_faces X Y
  have hε : ∀ g x, faceAug A X Y (σ g x) = faceAug A X Y x := α.faceAug_pairAction X Y
  let J : Unitization ℂ C₀(X × Y, A) →ₐ[ℂ] ↥(⊤ ⊓ faceKernel (faces A X Y)) :=
    (pairSections A X Y).codRestrict _ fun F =>
      ⟨Algebra.mem_top, (mem_faceKernel_iff X Y).2 ⟨F, rfl⟩⟩
  have hJ : Function.Bijective J := by
    refine ⟨fun F F' h => onePointHom_injective (X × Y) (ContinuousMap.ext fun p => ?_),
      fun H => ?_⟩
    · have h' : pairSections A X Y F = pairSections A X Y F' := congrArg Subtype.val h
      induction p using OnePoint.rec with
      | infty => exact congrArg (fun H : W => H ∞ ∞) h'
      | coe p => exact congrArg (fun H : W => H (p.1 : OnePoint X) (p.2 : OnePoint Y)) h'
    · obtain ⟨F, hF⟩ := (mem_faceKernel_iff X Y).1 H.2.2
      exact ⟨F, Subtype.ext hF⟩
  have hJσ : ∀ g F, J ((α.zeroAtInftySpace (X × Y)).unitAction g F) =
      subalgebraAction σ _ (inf_faceKernel_mem hR hl) g (J F) := fun g F =>
    Subtype.ext (α.pairSections_equivariant X Y g F)
  have hz : equivariantK0.map J hJσ (w : equivariantK0 (α.zeroAtInftySpace (X × Y)).unitAction) =
      0 := by
    refine eq_zero_of_map_faceKernel hε hl (faces_comm X Y) hR (fun _ _ _ _ => Algebra.mem_top)
      ?_ ?_
    · rw [k0_map_map_eq J hJσ _ _ (Unitization.fstHom ℂ C₀(X × Y, A))
        (α.zeroAtInftySpace (X × Y)).fstHom_unitAction]
      · exact w.2
      · intro F
        exact congrArg (Unitization.fstHom ℂ A) (ofLp_onePointHom_infty (X × Y) F)
    · have ht : ∀ g x, (Algebra.toTop : W →ₐ[ℂ] (⊤ : Subalgebra ℂ W)) (σ g x) =
          subalgebraAction σ ⊤ hR g (Algebra.toTop x) := fun _ _ => rfl
      refine (k0_map_square J hJσ _ (inclusion_action (inf_faceKernel_mem hR hl) hR inf_le_left)
        (pairSections A X Y) (α.pairSections_equivariant X Y) Algebra.toTop ht (fun _ => rfl)
        _).trans ?_
      rw [hw, map_zero]
  let e := AlgEquiv.ofBijective J hJ
  have he : ∀ g x, e.symm.toAlgHom (subalgebraAction σ _ (inf_faceKernel_mem hR hl) g x) =
      (α.zeroAtInftySpace (X × Y)).unitAction g (e.symm.toAlgHom x) := fun g x => by
    refine hJ.1 ((e.apply_symm_apply _).trans ?_)
    rw [hJσ]
    exact congrArg _ (e.apply_symm_apply x).symm
  refine Subtype.ext ?_
  rw [← k0_map_id (fun _ _ => rfl) (w : equivariantK0 (α.zeroAtInftySpace (X × Y)).unitAction),
    ← k0_map_map_eq J hJσ e.symm.toAlgHom he (AlgHom.id ℂ _) (fun _ _ => rfl)
      (fun F => e.symm_apply_apply F), hz, map_zero]
  rfl

end KTheory.AlgAction
