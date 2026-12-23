/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Continuity
import Canon.Lemmas.KTheory.Banach.Corner
import Canon.Lemmas.KTheory.Banach.Extension

/-!
# Equivariant `K_0` of the compact operators with a projective action

Let a compact group `H` act on the compact operators of a Hilbert space by conjugation with a
representation of a compact extension `E`, whose kernel acts by scalars.  The algebra is the
limit of its corners at finite-dimensional invariant subspaces, so its equivariant `K_0` is the
twisted part of the representation ring of `E`.  No assumption on the Hilbert space is needed
beyond being nonzero.

## Main results

* `KTheory.IsCompactOperatorModel.isLimitCone`: the algebra is the limit of the corners.
* `KTheory.IsCompactOperatorModel.exists_addEquiv`: `K_0` is the twisted part of `R(E)`, by
  flattening an idempotent at any invariant subspace.
-/

open InnerProductSpace Matrix

namespace KTheory

/-- The norm of a subalgebra is compatible with the scalars. -/
local instance subalgebraNormedSpaceModels {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    (S : NonUnitalSubalgebra ℂ A) : NormedSpace ℂ S where
  norm_smul_le c a := norm_smul_le c (a : A)

namespace AlgAction

section Subalgebras

variable {H : Type*} [Group H] [TopologicalSpace H] {A : Type*} [NonUnitalNormedRing A]
  [NormedSpace ℂ A] {α : AlgAction H A}

/-- The inclusion of invariant subalgebras is equivariant. -/
theorem isEquivariant_inclusion {S S' : NonUnitalSubalgebra ℂ A} {β : AlgAction H S}
    {β' : AlgAction H S'} (hβ : ∀ g a, ((β.toFun g a : S) : A) = α.toFun g a)
    (hβ' : ∀ g a, ((β'.toFun g a : S') : A) = α.toFun g a) (h : S ≤ S') :
    β.IsEquivariant β' (NonUnitalSubalgebra.inclusion h) := fun g a =>
  Subtype.ext ((hβ g a).trans (hβ' g (NonUnitalSubalgebra.inclusion h a)).symm)

/-- A directed family of invariant subalgebras with dense union has the algebra as limit. -/
theorem isLimitCone_subalgebra {ι : Type*} [Preorder ι] (S : ι → NonUnitalSubalgebra ℂ A)
    (hS : ∀ {i j}, i ≤ j → S i ≤ S j) (hdir : ∀ i j : ι, ∃ k, i ≤ k ∧ j ≤ k)
    (βs : ∀ i, AlgAction H (S i))
    (hβ : ∀ i g a, (((βs i).toFun g a : S i) : A) = α.toFun g a)
    (hdense : ∀ a : A, ∀ ε : ℝ, 0 < ε → ∃ i, ∃ b ∈ S i, ‖b - a‖ < ε) :
    IsLimitCone (fun i => S i) α βs (fun {_ _} h => NonUnitalSubalgebra.inclusion (hS h))
      (fun _ => NonUnitalSubalgebraClass.subtype _) where
  directed := hdir
  equivariant_map h := isEquivariant_inclusion (hβ _) (hβ _) (hS h)
  equivariant_cone i g a := hβ i g a
  continuous_cone _ := continuous_subtype_val
  map_map _ _ _ := rfl
  cone_map _ _ := rfl
  norm_map_le _ _ := le_rfl
  dense a ε hε := by
    obtain ⟨i, b, hb, hba⟩ := hdense a ε hε
    exact ⟨i, ⟨b, hb⟩, hba⟩
  exists_norm_map_lt i b ε h := ⟨i, le_rfl, h⟩

end Subalgebras

section Limit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {A B B' : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [CompleteSpace A] [NonUnitalNormedRing B] [NormedSpace ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [NonUnitalNormedRing B'] [NormedSpace ℂ B']
  [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B']
  {α : AlgAction G A} {β : AlgAction G B} {β' : AlgAction G B'}

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- An algebra map after the homomorphism of an equivariant map is the map of the composite. -/
theorem map_unitK0Map {R : Type*} [Ring R] [Algebra ℂ R] {σ : G →* (R →ₐ[ℂ] R)}
    (f : B →ₙₐ[ℂ] B') (hf : β.IsEquivariant β' f) (π : Unitization ℂ B' →ₐ[ℂ] R)
    (hπ : ∀ g r, π (β'.unitAction g r) = σ g (π r))
    (hc : ∀ g r, π.comp (unitMap f) (β.unitAction g r) = σ g (π.comp (unitMap f) r))
    (x : equivariantK0 β.unitAction) :
    equivariantK0.map π hπ (unitK0Map f hf x) = equivariantK0.map (π.comp (unitMap f)) hc x := by
  refine DFunLike.congr_fun (k0_hom_ext (φ := (equivariantK0.map π hπ).comp (unitK0Map f hf))
    (ψ := equivariantK0.map _ hc) fun P => ?_) x
  simp only [AddMonoidHom.comp_apply, unitK0Map_of, equivariantK0.map, equivariantK0.lift_of]
  congr 1

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- An equivariant algebra map after the extension of an equivariant map is equivariant. -/
theorem comp_unitMap_unitAction {R : Type*} [Ring R] [Algebra ℂ R] {σ : G →* (R →ₐ[ℂ] R)}
    (f : B →ₙₐ[ℂ] B') (hf : β.IsEquivariant β' f) (π : Unitization ℂ B' →ₐ[ℂ] R)
    (hπ : ∀ g r, π (β'.unitAction g r) = σ g (π r)) (g : G) (r : Unitization ℂ B) :
    π.comp (unitMap f) (β.unitAction g r) = σ g (π.comp (unitMap f) r) := by
  rw [AlgHom.comp_apply, hf.unitMap, hπ, AlgHom.comp_apply]

/-- Compatible injective homomorphisms on the groups of a directed system with one image give
an isomorphism of the group of the limit onto that image. -/
theorem IsLimitCone.exists_addEquiv {ι : Type*} [Preorder ι] [Nonempty ι] {Bs : ι → Type*}
    [∀ i, NonUnitalNormedRing (Bs i)] [∀ i, NormedSpace ℂ (Bs i)]
    [∀ i, IsScalarTower ℂ (Bs i) (Bs i)] [∀ i, SMulCommClass ℂ (Bs i) (Bs i)]
    [∀ i, CompleteSpace (Bs i)] {βs : ∀ i, AlgAction G (Bs i)}
    {t : ∀ {i j}, i ≤ j → Bs i →ₙₐ[ℂ] Bs j} {s : ∀ i, Bs i →ₙₐ[ℂ] A}
    (hL : IsLimitCone Bs α βs t s) {M : Type*} [AddCommGroup M] (T : AddSubgroup M)
    (φ : ∀ i, (βs i).k0 →+ M) (hinj : ∀ i, Function.Injective (φ i))
    (hrange : ∀ i, (φ i).range = T)
    (hcompat : ∀ {i j} (h : i ≤ j) (y : (βs i).k0),
      φ j (k0Map (t h) (hL.equivariant_map h) y) = φ i y) :
    ∃ Φ : α.k0 ≃+ T, ∀ i (y : (βs i).k0),
      (Φ (k0Map (s i) (hL.equivariant_cone i) y) : M) = φ i y := by
  have hcomp : ∀ {i j} (h : i ≤ j) (y : (βs i).k0),
      k0Map (s j) (hL.equivariant_cone j) (k0Map (t h) (hL.equivariant_map h) y) =
        k0Map (s i) (hL.equivariant_cone i) y := fun h y =>
    (k0Map_k0Map (hL.equivariant_map h) (hL.equivariant_cone _) y).trans
      (k0Map_congr ((hL.equivariant_cone _).comp (hL.equivariant_map h))
        (hL.equivariant_cone _) (hL.cone_map h) y)
  have hzero : ∀ i (y : (βs i).k0),
      k0Map (s i) (hL.equivariant_cone i) y = 0 → φ i y = 0 := fun i y hy => by
    obtain ⟨j, h, hj⟩ := hL.exists_k0Map_eq_zero y hy
    rw [← hcompat h y, hj, map_zero]
  have hwd : ∀ i (y : (βs i).k0) j (y' : (βs j).k0),
      k0Map (s i) (hL.equivariant_cone i) y = k0Map (s j) (hL.equivariant_cone j) y' →
        φ i y = φ j y' := fun i y j y' hyy => by
    obtain ⟨k, hi, hj⟩ := hL.directed i j
    rw [← hcompat hi y, ← hcompat hj y', ← sub_eq_zero, ← map_sub]
    refine hzero k _ ?_
    rw [map_sub, hcomp hi, hcomp hj, hyy, sub_self]
  choose f g hfg using fun x => hL.exists_k0Map_eq x
  have hval : ∀ i (y : (βs i).k0) x, k0Map (s i) (hL.equivariant_cone i) y = x →
      φ (f x) (g x) = φ i y := fun i y x hy => hwd _ _ _ _ ((hfg x).trans hy.symm)
  have hadd : ∀ x x' : α.k0, φ (f (x + x')) (g (x + x')) = φ (f x) (g x) + φ (f x') (g x') :=
    fun x x' => by
      refine (hL.directed (f x) (f x')).elim fun k hk => ?_
      refine Eq.trans ?_ ((map_add (φ k) _ _).trans
        (congrArg₂ (· + ·) (hcompat hk.1 (g x)) (hcompat hk.2 (g x'))))
      refine hval k _ (x + x') ?_
      rw [map_add, hcomp hk.1, hcomp hk.2, hfg, hfg]
  let Φ₀ : α.k0 →+ M := AddMonoidHom.mk' (fun x => φ (f x) (g x)) hadd
  have hr : Φ₀.range = T := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact (hrange (f x)).le ⟨_, rfl⟩
    · rw [← hrange (Classical.arbitrary ι)]
      rintro _ ⟨y, rfl⟩
      exact ⟨k0Map (s _) (hL.equivariant_cone _) y,
        hval _ y (k0Map (s _) (hL.equivariant_cone _) y) rfl⟩
  have hi : Function.Injective Φ₀ := (injective_iff_map_eq_zero Φ₀).2 fun x hx => by
    have h0 : g x = 0 := hinj (f x) (hx.trans (map_zero _).symm)
    rw [← hfg x, h0, map_zero]
  exact ⟨(AddMonoidHom.ofInjective hi).trans (AddEquiv.addSubgroupCongr hr),
    fun i y => hval i y (k0Map (s i) (hL.equivariant_cone i) y) rfl⟩

end Limit

end AlgAction

variable {E : Type*} [Group E] {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
  {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  {ev : A →ₙₐ[ℂ] (𝓗 →L[ℂ] 𝓗)} {W : E →* (𝓗 →L[ℂ] 𝓗)}

/-- Corners of larger subspaces are larger. -/
theorem corner_mono {V V' : FiniteInvariant W} (h : V ≤ V') :
    corner ev V ≤ corner ev V' := fun a ha => by
  have hl : V'.1.starProjection * V.1.starProjection = V.1.starProjection :=
    ContinuousLinearMap.ext fun x =>
      Submodule.starProjection_eq_self_iff.2 (h (Submodule.starProjection_apply_mem _ x))
  have hr : V.1.starProjection * V'.1.starProjection = V.1.starProjection :=
    Submodule.starProjection_comp_starProjection_of_le h
  refine mem_corner.2 ⟨?_, ?_⟩
  · rw [← ha.1, ← mul_assoc, hl]
  · rw [← ha.2, mul_assoc, hr]

/-- The nonzero finite-dimensional invariant subspaces. -/
abbrev NonzeroInvariant (W : E →* (𝓗 →L[ℂ] 𝓗)) : Type _ :=
  {V : FiniteInvariant W // V.1 ≠ ⊥}

/-- An orthonormal basis of a nonzero subspace is nonempty. -/
instance (V : NonzeroInvariant W) : Nonempty (Fin V.1.dim) :=
  Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero fun h => V.2 (Submodule.finrank_eq_zero.1 h))

/-- A matrix expressing the vectors of a smaller invariant subspace in a larger one. -/
noncomputable def FiniteInvariant.overlap (V V' : FiniteInvariant W) :
    Matrix (Fin V'.dim) (Fin V.dim) ℂ :=
  Matrix.of fun i j => inner ℂ (V'.vec i) (V.vec j)

/-- The overlap with a larger subspace is isometric. -/
theorem FiniteInvariant.overlap_mul_overlap {V V' : FiniteInvariant W} (h : V ≤ V') :
    V'.overlap V * V.overlap V' = 1 := by
  ext i j
  simp only [overlap, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [← V.inner_vec i j, ← V'.sum_inner_smul (h (V.vec_mem j)), inner_sum]
  simp only [V'.sum_inner_smul (h (V.vec_mem j))]
  exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right, mul_comm]

/-- The overlap intertwines the representations. -/
theorem FiniteInvariant.matrixRep_mul_overlap {V V' : FiniteInvariant W} (h : V ≤ V') (e : E) :
    V'.matrixRep e * V.overlap V' = V.overlap V' * V.matrixRep e := by
  ext i j
  simp only [Matrix.mul_apply, overlap, Matrix.of_apply, matrixRep_apply, coeff_apply]
  trans inner ℂ (V'.vec i) (W e (V.vec j))
  · rw [← V'.sum_inner_smul (h (V.vec_mem j)), map_sum, inner_sum]
    simp only [V'.sum_inner_smul (h (V.vec_mem j))]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, inner_smul_right, mul_comm]
  · rw [← V.sum_inner_smul (V.2.2 e _ (V.vec_mem j)), inner_sum]
    simp only [V.sum_inner_smul (V.2.2 e _ (V.vec_mem j))]
    exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right, mul_comm]

/-- The overlap in the other direction intertwines the representations. -/
theorem FiniteInvariant.overlap_mul_matrixRep (hiso : ∀ e v, ‖W e v‖ = ‖v‖)
    {V V' : FiniteInvariant W} (h : V ≤ V') (e : E) :
    V.matrixRep e * V'.overlap V = V'.overlap V * V'.matrixRep e := by
  have key := congrArg Matrix.conjTranspose (matrixRep_mul_overlap h e⁻¹)
  have hc : ∀ (U : FiniteInvariant W) (f : E), (U.matrixRep f⁻¹)ᴴ = U.matrixRep f := fun U f => by
    ext i j
    simp [inner_apply_left hiso]
  have ho : ∀ U U' : FiniteInvariant W, (U.overlap U')ᴴ = U'.overlap U := fun U U' => by
    ext i j
    simp [overlap]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hc, hc, ho] at key
  exact key.symm

/-- The matrix at a larger subspace of an element of a corner is that at the smaller one in the
corner of the overlap. -/
theorem FiniteInvariant.coeff_of_mem_corner {V V' : FiniteInvariant W} {a : A}
    (ha : a ∈ corner ev V) :
    V'.coeff (ev a) = V.overlap V' * V.coeff (ev a) * V'.overlap V := by
  ext i j
  have hz : ev a (V'.vec j) = ∑ l, inner ℂ (V.vec l) (V'.vec j) • ev a (V.vec l) := by
    conv_lhs => rw [← ha.2, mul_apply_eq_comp, V.starProjection_apply, map_sum]
    simp
  have hmem : ∀ x, ev a x ∈ V.1 := fun x => by
    rw [← ha.1, mul_apply_eq_comp]
    exact Submodule.starProjection_apply_mem _ _
  simp only [coeff_apply, overlap, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [hz, inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_right]
  conv_lhs => rw [← V.sum_inner_smul (hmem (V.vec l)), inner_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right]; ring

namespace IsCompactOperatorModel

variable {H : Type*} [Group H] [TopologicalSpace H] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [CompleteSpace 𝓗] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] {α : AlgAction H A} {q : E →* H} {χ : E → ℂ}
  (hM : IsCompactOperatorModel α q χ W ev)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
include hM in
/-- Some invariant subspace is nonzero. -/
theorem nonempty_nonzeroInvariant [Nontrivial 𝓗] : Nonempty (NonzeroInvariant W) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have htop := topologicalClosure_iSup_finiteInvariant hM.continuous_rep hM.isometry_rep
  rw [iSup_eq_bot.2 fun V => by_contra fun hV => h.false ⟨V, hV⟩] at htop
  rw [IsClosed.submodule_topologicalClosure_eq (by simp)] at htop
  exact bot_ne_top htop

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The algebra is the limit of its corners at the nonzero invariant subspaces. -/
theorem isLimitCone [Nontrivial 𝓗] :
    AlgAction.IsLimitCone (fun V : NonzeroInvariant W => corner ev V.1) α
      (fun V => hM.cornerAction V.1)
      (fun {_ _} h => NonUnitalSubalgebra.inclusion (corner_mono h))
      (fun _ => NonUnitalSubalgebraClass.subtype _) := by
  refine AlgAction.isLimitCone_subalgebra
    (fun V : NonzeroInvariant W => corner ev V.1) (fun h => corner_mono h)
    (fun V V' => ?_) _ (fun V => hM.coe_cornerAction V.1) fun a ε hε => ?_
  · obtain ⟨U, hU, hU'⟩ := FiniteInvariant.directed V.1 V'.1
    exact ⟨⟨U, ne_bot_of_le_ne_bot V.2 hU⟩, hU, hU'⟩
  obtain ⟨V₀, hV₀⟩ := exists_forall_norm_compress_lt hM.continuous_rep hM.isometry_rep
    (hM.isCompactOperator a) hε
  obtain ⟨V₁⟩ := hM.nonempty_nonzeroInvariant
  obtain ⟨U, hU, hU'⟩ := FiniteInvariant.directed V₀ V₁.1
  have hPP : U.1.starProjection * U.1.starProjection = U.1.starProjection :=
    (Submodule.isIdempotentElem_starProjection U.1).eq
  obtain ⟨b, hb⟩ := hM.exists_eq (U.1.starProjection * ev a * U.1.starProjection)
    (((hM.isCompactOperator a).clm_comp U.1.starProjection).comp_clm U.1.starProjection)
  refine ⟨⟨U, ne_bot_of_le_ne_bot V₁.2 hU'⟩, b, mem_corner.2 ⟨?_, ?_⟩, ?_⟩
  · rw [hb, ← mul_assoc, ← mul_assoc, hPP]
  · rw [hb, mul_assoc, hPP]
  · rw [← hM.norm_map, map_sub, hb]
    exact hV₀ U hU

/-- The homomorphism that flattens idempotents over the corner of an invariant subspace. -/
noncomputable def cornerHom (V : NonzeroInvariant W) :
    (hM.cornerAction V.1).k0 →+ equivariantK0 (1 : E →* (ℂ →ₐ[ℂ] ℂ)) :=
  ((collapseHom (hM.matrixAction_proj V.1) hM.surjective_proj
      (hM.isTwistedExtension_matrixRep V.1)).comp
    (equivariantK0.map (Unitization.lift (compressHom ev V.1))
      ((hM.cornerAction V.1).lift_unitAction _ (hM.compressHom_equivariant V.1)))).comp
    (hM.cornerAction V.1).k0.subtype

variable [T2Space H]

omit [CompleteSpace 𝓗] in
/-- Flattening at an invariant subspace is injective. -/
theorem cornerHom_injective (V : NonzeroInvariant W) : Function.Injective (hM.cornerHom V) :=
  (collapseHom_injective (hM.matrixAction_proj V.1) hM.surjective_proj
    (hM.isTwistedExtension_matrixRep V.1)).comp
    (AlgAction.bijective_map_k0 _ (hM.compressHom_equivariant V.1)
      (hM.compressHom_bijective V.1)).1

omit [CompleteSpace 𝓗] in
/-- Flattening at an invariant subspace takes exactly the twisted classes. -/
theorem range_cornerHom (V : NonzeroInvariant W) :
    (hM.cornerHom V).range = twistedClasses q χ := by
  rw [← range_collapseHom (hM.matrixAction_proj V.1) hM.surjective_proj
    (hM.isTwistedExtension_matrixRep V.1)]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := (AlgAction.bijective_map_k0 _ (hM.compressHom_equivariant V.1)
      (hM.compressHom_bijective V.1)).2 y
    exact ⟨x, congrArg (collapseHom (hM.matrixAction_proj V.1) hM.surjective_proj
      (hM.isTwistedExtension_matrixRep V.1)) hx⟩

omit [T2Space H] [IsTopologicalGroup E] [CompactSpace E] [CompleteSpace 𝓗] in
/-- Flattening commutes with the inclusion of a corner in a larger one. -/
theorem cornerHom_k0Map {V V' : NonzeroInvariant W} (h : V ≤ V')
    (hi : (hM.cornerAction V.1).IsEquivariant (hM.cornerAction V'.1)
      (NonUnitalSubalgebra.inclusion (corner_mono h)))
    (x : (hM.cornerAction V.1).k0) :
    hM.cornerHom V' (AlgAction.k0Map (NonUnitalSubalgebra.inclusion (corner_mono h)) hi x) =
      hM.cornerHom V x := by
  have hf := (hM.cornerAction V'.1).lift_unitAction _ (hM.compressHom_equivariant V'.1)
  have hc := AlgAction.comp_unitMap_unitAction _ hi (Unitization.lift (compressHom ev V'.1)) hf
  refine (congrArg (collapseHom (hM.matrixAction_proj V'.1) hM.surjective_proj
    (hM.isTwistedExtension_matrixRep V'.1)) (AlgAction.map_unitK0Map _ hi
      (Unitization.lift (compressHom ev V'.1)) hf hc
      (x : equivariantK0 (hM.cornerAction V.1).unitAction))).trans ?_
  refine collapseHom_map_eq_of_compress (hM.matrixAction_proj V.1) (hM.matrixAction_proj V'.1)
    hM.surjective_proj (hM.isTwistedExtension_matrixRep V.1)
    (hM.isTwistedExtension_matrixRep V'.1) _ _ _ hc (FiniteInvariant.overlap_mul_overlap h)
    (FiniteInvariant.matrixRep_mul_overlap h)
    (FiniteInvariant.overlap_mul_matrixRep hM.isometry_rep h) (fun r => ?_) x
  have key₂ := FiniteInvariant.coeff_of_mem_corner (V' := V'.1) r.snd.2
  simp [compressHom_apply, key₂, Algebra.algebraMap_eq_smul_one, Matrix.mul_add,
    Matrix.add_mul, smul_sub]
  abel

include hM in
/-- The equivariant `K_0` of the compact operators is the twisted part of the representation
ring of the extension, by flattening idempotents over the corner of any invariant subspace. -/
theorem exists_addEquiv [Nontrivial 𝓗] [IsTopologicalGroup H] [CompactSpace H]
    [CompleteSpace A] :
    ∃ Φ : α.k0 ≃+ twistedClasses q χ, ∀ (V : NonzeroInvariant W) (y : (hM.cornerAction V.1).k0),
      (Φ (AlgAction.k0Map (NonUnitalSubalgebraClass.subtype _)
        (hM.isLimitCone.equivariant_cone V) y) : equivariantK0 (1 : E →* (ℂ →ₐ[ℂ] ℂ))) =
        hM.cornerHom V y := by
  have hcomplete := fun V : NonzeroInvariant W =>
    hM.completeSpace_corner V.1
  have hne := hM.nonempty_nonzeroInvariant
  exact hM.isLimitCone.exists_addEquiv (twistedClasses q χ) hM.cornerHom hM.cornerHom_injective
    hM.range_cornerHom fun h y => hM.cornerHom_k0Map h _ y

end IsCompactOperatorModel

end KTheory
