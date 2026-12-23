/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.LoopGroup.Correspondence
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicAction
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft

/-!
# Invariant open parts of loop group spaces and of their holonomy manifolds

## Main results

* `FurtherNotions.isIsomorphic_restrict_iff`: a loop group space is isomorphic to an invariant open
  part of another one exactly if it embeds onto this part with all its structure.
* `FurtherNotions.exists_isHolonomyManifoldOf_restrict`: the part of a loop group space over an
  invariant open subset of its holonomy manifold has this subset as its holonomy manifold.
-/

open Set Function TopologicalSpace LieGroup
open scoped Manifold ContDiff

universe v

noncomputable section

namespace FurtherNotions

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {m : OrthogonalStructure 𝓘(ℝ, E) G}

/-- An invariant open subset of a quasi-Hamiltonian space is one. -/
theorem isQuasiHamiltonian_restrict {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : Type v} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [MulAction G M]
    {σ : (x : M) → TangentSpace 𝓘(ℝ, F) x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G}
    (h : IsQuasiHamiltonian 𝓘(ℝ, F) m σ Φ) (U : Opens M) [MulAction G U]
    (hval : ∀ (g : G) (x : U), ((g • x : U) : M) = g • (x : M)) :
    IsQuasiHamiltonian 𝓘(ℝ, F) m
      (Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → M) σ) (fun x : U => Φ x) := by
  have := h.contMDiffSMul
  have hv : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  have hvd : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → M) :=
    hv.mdifferentiable (by simp)
  have hΦd := h.contMDiff_momentMap.mdifferentiable (by simp)
  have hsm : ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ G U := by
    refine ⟨fun p => (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_⟩
    exact ((contMDiff_fst.smul (hv.comp contMDiff_snd)) p).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => hval y.1 y.2)
  have hd : ∀ x : U, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → M) x =
      ContinuousLinearMap.id ℝ F := Manifold.mfderiv_opens_subtype_val U
  have hgen : ∀ (ξ : GroupLieAlgebra 𝓘(ℝ, E) G) (x : U),
      (generatingVectorField 𝓘(ℝ, E) 𝓘(ℝ, F) ξ x : F) =
        generatingVectorField 𝓘(ℝ, E) 𝓘(ℝ, F) ξ (x : M) := fun ξ x => by
    have e := mfderiv_comp_apply_of_eq (I'' := 𝓘(ℝ, F)) (g := (Subtype.val : U → M))
      (f := fun k : G => k • x) 1 (hvd x) (mdifferentiableAt_orbitMap x 1) (one_smul G x) ξ
    rw [show (Subtype.val : U → M) ∘ (fun k : G => k • x) = fun k : G => k • (x : M) from
      funext fun k => hval k x, hd] at e
    exact e.symm
  have hpair : ∀ (x : U) (u w : TangentSpace 𝓘(ℝ, F) x),
      Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → M) σ x ![u, w] =
        σ (x : M) ![u, w] := fun x u w => by
    rw [Manifold.pullback_apply]
    exact congrArg (σ (x : M)) (funext fun i => by
      rw [hd]
      fin_cases i <;> rfl)
  exact
  { contMDiffSMul := hsm
    isSmoothForm := h.isSmoothForm.pullback hv
    contMDiff_momentMap := h.contMDiff_momentMap.comp hv
    momentMap_smul := fun g x => by
      show Φ ((g • x : U) : M) = _
      rw [hval, h.momentMap_smul]
    pullback_smul := fun g => by
      have hg : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, F) fun x : M => g • x :=
        mdifferentiableAt_const_smul 𝓘(ℝ, E) g
      have hgU : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, F) fun x : U => g • x :=
        mdifferentiableAt_const_smul 𝓘(ℝ, E) g
      rw [← Manifold.pullback_comp_form hvd hgU,
        show (Subtype.val : U → M) ∘ (fun x : U => g • x) = (fun x : M => g • x) ∘ Subtype.val from
          funext fun x => hval g x, Manifold.pullback_comp_form hg hvd, h.pullback_smul]
    extDeriv_eq := by
      rw [Manifold.extDeriv_pullback h.isSmoothForm hv, h.extDeriv_eq,
        show (fun x : U => Φ x) = Φ ∘ Subtype.val from rfl, Manifold.pullback_comp_form hΦd hvd,
        ← neg_one_smul ℝ, Manifold.pullback_smul, neg_one_smul]
    apply_generatingVectorField := fun ξ x v => by
      rw [hpair, hgen, show (fun x : U => Φ x) = Φ ∘ Subtype.val from rfl,
        Manifold.pullback_comp_form hΦd hvd, Manifold.pullback_apply Subtype.val _ x ![v],
        show (fun i => mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → M) x (![v] i)) = ![v] from
          funext fun i => by rw [hd]; fin_cases i; rfl]
      exact h.apply_generatingVectorField ξ (x : M) v
    kernel_eq := fun x v => by
      refine (forall_congr' fun w => by rw [hpair]).trans ((h.kernel_eq (x : M) v).trans ?_)
      exact exists_congr fun ξ => and_congr_right fun _ => by rw [← hgen]; exact Iff.rfl }

variable [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- A loop group space is isomorphic to an invariant open part of another one exactly if it has
an open embedding onto this part that respects the action, the two-form and the moment map. -/
theorem isIsomorphic_restrict_iff (N N' : HamiltonianLoopSpace.{v} m s) (V : Opens N.carrier)
    (hV : ∀ (γ : SobolevLoop E G s), ∀ x ∈ V, γ • x ∈ V) :
    N'.IsIsomorphic (N.restrict V hV) ↔
      ∃ j : N'.carrier → N.carrier, IsLocalDiffeomorph 𝓘(ℝ, N'.Model) 𝓘(ℝ, N.Model) ∞ j ∧
        Injective j ∧ range j = V ∧
        (∀ (γ : SobolevLoop E G s) (x : N'.carrier), j (γ • x) = γ • j x) ∧
        Manifold.pullback 𝓘(ℝ, N'.Model) 𝓘(ℝ, N.Model) j N.form = N'.form ∧
        ∀ x, N.momentMap (j x) = N'.momentMap x := by
  have hval : IsLocalDiffeomorph 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) ∞ (Subtype.val : V → N.carrier) :=
    Manifold.isLocalDiffeomorph_subtype_val V
  have hvd : MDifferentiable 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) (Subtype.val : V → N.carrier) :=
    hval.mdifferentiable (by simp)
  constructor
  · rintro ⟨e, he, hform, hΨ⟩
    let f : N'.carrier → V := e
    have hf : IsLocalDiffeomorph 𝓘(ℝ, N'.Model) 𝓘(ℝ, N.Model) ∞ f := e.isLocalDiffeomorph
    refine ⟨Subtype.val ∘ f, fun x => ?_, Subtype.val_injective.comp e.injective, ?_,
      fun γ x => congrArg Subtype.val (he γ x), ?_, hΨ⟩
    · exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, N.Model) N.carrier (hf x) (hval (f x))
    · rw [range_comp, (show Surjective f from e.surjective).range_eq, image_univ,
        Subtype.range_coe]
    · exact (Manifold.pullback_comp_form hvd (hf.mdifferentiable (by simp)) N.form).trans hform
  · rintro ⟨j, hj, hinj, hrange, hsmul, hform, hΨ⟩
    let f : N'.carrier → V := fun x => ⟨j x, hrange.le (mem_range_self x)⟩
    have hf : IsLocalDiffeomorph 𝓘(ℝ, N'.Model) 𝓘(ℝ, N.Model) ∞ f := fun x =>
      IsLocalDiffeomorphAt.of_comp_left
        ((hj.contMDiff.continuous.subtype_mk _).continuousAt) (hval (f x)) (hj x)
    have hbij : Bijective f := ⟨fun x y h => hinj (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := hrange.ge y.2
      exact ⟨x, Subtype.ext hx⟩⟩
    refine ⟨hf.diffeomorphOfBijective hbij, fun γ x => Subtype.ext (hsmul γ x), ?_, hΨ⟩
    exact (Manifold.pullback_comp_form hvd (hf.mdifferentiable (by simp)) N.form).symm.trans hform

/-- The part of a loop group space over an invariant open subset `U` of its holonomy manifold has
`U` as its holonomy manifold. -/
theorem exists_isHolonomyManifoldOf_restrict {d : ℕ} (M : QuasiHamiltonianSpace.{v} m d)
    (N : HamiltonianLoopSpace.{v} m s) (q : N.carrier → M.carrier) (h : M.IsHolonomyManifoldOf N q)
    (V : Opens N.carrier) (hV : ∀ (γ : SobolevLoop E G s), ∀ x ∈ V, γ • x ∈ V)
    (U : Opens M.carrier) (hU : ∀ x, x ∈ V ↔ q x ∈ U) :
    ∃ (P : QuasiHamiltonianSpace.{v} m d) (q' : (N.restrict V hV).carrier → P.carrier)
      (i : P.carrier → M.carrier), P.IsHolonomyManifoldOf (N.restrict V hV) q' ∧
        IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ i ∧ Injective i ∧ range i = U ∧
        ∀ x : V, i (q' x) = q x := by
  have hinv : ∀ (g : G), ∀ p ∈ U, g • p ∈ U := fun g p hp => by
    obtain ⟨x, rfl⟩ := h.1.surjective p
    obtain ⟨c, -, hc⟩ := SobolevLoop.exists_constLoop (E := E) (G := G) (s := s)
    rw [← hc g (0 : AddCircle (1 : ℝ)), ← h.1.map_smul]
    exact (hU _).1 (hV _ x ((hU x).2 hp))
  let act : MulAction G U :=
    { smul := fun g x => ⟨g • (x : M.carrier), hinv g x x.2⟩
      one_smul := fun _ => Subtype.ext (one_smul _ _)
      mul_smul := fun _ _ _ => Subtype.ext (mul_smul _ _ _) }
  let P : QuasiHamiltonianSpace.{v} m d := ⟨U,
    Manifold.pullback (𝓡 d) (𝓡 d) (Subtype.val : U → M.carrier) M.form, fun x => M.momentMap x,
    isQuasiHamiltonian_restrict M.isQuasiHamiltonian U fun _ _ => rfl⟩
  let f : V → U := fun x => ⟨q x, (hU x).1 x.2⟩
  have hU' : IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ (Subtype.val : U → M.carrier) :=
    Manifold.isLocalDiffeomorph_subtype_val U
  have hV' : ContMDiff 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) ∞ (Subtype.val : V → N.carrier) :=
    contMDiff_subtype_val
  have hVd : MDifferentiable 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) (Subtype.val : V → N.carrier) :=
    hV'.mdifferentiable (by simp)
  have hqd : MDifferentiable 𝓘(ℝ, N.Model) (𝓡 d) q := h.1.contMDiff.mdifferentiable (by simp)
  have hf : ContMDiff 𝓘(ℝ, N.Model) (𝓡 d) ∞ f := fun x =>
    (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ((h.1.contMDiff.comp hV') x)
  have hfd : MDifferentiable 𝓘(ℝ, N.Model) (𝓡 d) f := hf.mdifferentiable (by simp)
  have hsurj : ∀ x : V, Surjective (mfderiv 𝓘(ℝ, N.Model) (𝓡 d) f x) := fun x w => by
    obtain ⟨u, hu⟩ := h.1.surjective_mfderiv (x : N.carrier) w
    refine ⟨u, ?_⟩
    have h1 := mfderiv_comp_apply (I'' := 𝓡 d) (g := (Subtype.val : U → M.carrier)) (f := f)
      x (hU'.mdifferentiable (by simp) _) (hfd _) u
    have h2 := mfderiv_comp_apply (I'' := 𝓡 d) (g := q) (f := (Subtype.val : V → N.carrier))
      x (hqd _) (hVd _) u
    rw [Manifold.mfderiv_opens_subtype_val] at h1 h2
    exact h1.symm.trans (h2.trans hu)
  refine ⟨P, f, Subtype.val, ⟨?_, ?_⟩, hU', Subtype.val_injective, Subtype.range_coe,
    fun _ => rfl⟩
  · refine ⟨(N.restrict V hV).isHamiltonian, fun p => ?_, hf, fun x w => ?_, fun x y => ?_,
      fun γ x => Subtype.ext (h.1.map_smul γ _), fun x => h.1.momentMap_eq _⟩
    · obtain ⟨x, hx⟩ := h.1.surjective (p : M.carrier)
      exact ⟨⟨x, (hU x).2 (hx ▸ p.2)⟩, Subtype.ext hx⟩
    · exact hsurj x w
    · refine Subtype.ext_iff.trans ((h.1.eq_iff _ _).trans ?_)
      exact exists_congr fun γ => and_congr_right fun _ =>
        (Subtype.ext_iff (p := (· ∈ V)) (a1 := γ • (show (N.restrict V hV).carrier from x))).symm
  · refine (Manifold.pullback_comp_form (hU'.mdifferentiable (by simp)) hfd M.form).symm.trans ?_
    refine (Manifold.pullback_comp_form hqd hVd M.form).trans ?_
    rw [h.2, Manifold.pullback_add]
    refine congrArg (Manifold.pullback 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) Subtype.val N.form + ·) ?_
    exact (Manifold.pullback_comp_form (N.isHamiltonian.contMDiff_momentMap.mdifferentiable
      (by simp)) hVd _).symm

end FurtherNotions
