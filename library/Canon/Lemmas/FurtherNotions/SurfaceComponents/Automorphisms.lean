/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PushforwardExists
import Canon.Lemmas.KTheory.FHT.PushforwardUnique
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Invariant
import Canon.Lemmas.FurtherNotions.SurfaceComponents.Inner
import Canon.Lemmas.FurtherProofs.PushForward.PointFramesMul
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Universal

/-!
# Automorphisms of twistings over simply connected spaces

Over a compact simply connected space without line bundles an automorphism of a twisting moves the
frames by an invariant family of unitary operators, so it fixes all classes.  Scaling the vectors
extends this to products with vector spaces.

## Main definitions

* `FurtherNotions.SurfaceComponents.IsRigid`: automorphisms of a twisting fix all classes.

## Main results

* `FurtherNotions.SurfaceComponents.isRigid_prodSpace`: twistings over simply connected spaces are
  rigid.
-/

noncomputable section

open AngleCocycle KTheory KTheory.CompactOperatorBundle Set Topology FurtherNotions.MultiplicationIso

namespace FurtherNotions.SurfaceComponents

/-- The **automorphisms of a twisting fix all classes.** -/
def IsRigid {G X H P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
    (τ : CompactOperatorBundle G X H P) : Prop :=
  ∀ (D : P → P) (hD : IsBundleMap τ τ id D), ∀ x ∈ τ.twistedK, hD.push IsOpenEmbedding.id x = x

section inverse

variable {G X X' H P P' : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle G X' H P'} {h : X → X'}
  {F : P → P'}

/-- A map of twistings over a homeomorphism has an inverse. -/
theorem exists_inverse (hF : IsBundleMap τ τ' h F) (hh : IsHomeomorph h) :
    ∃ E : P' → P, IsBundleMap τ' τ (hh.homeomorph h).symm E ∧ ∀ p, F (E p) = p := by
  have ho := hF.isOpenEmbedding hh.isOpenEmbedding
  have hs : Function.Surjective F := fun p => by
    change p ∈ Set.range F
    rw [hF.range_eq]
    exact hh.surjective _
  let e := ho.toHomeomorphOfSurjective hs
  have he : ∀ p, F (e.symm p) = p := e.apply_symm_apply
  refine ⟨e.symm, ⟨e.symm.continuous, fun p => ?_, fun p u => ?_, fun g p => ?_⟩, he⟩
  · refine ((hh.homeomorph h).symm_apply_eq.2 ?_).symm
    exact (congrArg τ'.proj (he p)).symm.trans (hF.proj_map _)
  · exact ho.injective (by rw [he, hF.map_act, he])
  · exact ho.injective (by rw [he, hF.map_smul, he])

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space X] [T2Space X']

/-- Isomorphic twistings are rigid together. -/
theorem IsRigid.of_isBundleMap (hτ : IsRigid τ) (hF : IsBundleMap τ τ' h F)
    (hh : IsHomeomorph h) : IsRigid τ' := by
  intro D hD x hx
  obtain ⟨E, hE, hFE⟩ := exists_inverse hF hh
  have ho := (hh.homeomorph h).symm.isHomeomorph.isOpenEmbedding
  have hc := (hE.comp hD).comp hF
  have hD' : IsBundleMap τ τ id (E ∘ D ∘ F) :=
    { continuous_map := hc.continuous_map
      proj_map := fun p => (hc.proj_map p).trans ((hh.homeomorph h).symm_apply_apply _)
      map_act := hc.map_act
      map_smul := hc.map_smul }
  have h₁ := congrArg (hF.push hh.isOpenEmbedding)
    (hτ _ hD' (hE.push ho x) (hE.push_mem_twistedK ho hx))
  rw [hD'.push_push, hF.push_push, hF.push_push hh.isOpenEmbedding hE ho] at h₁
  have hid : IsBundleMap τ' τ' id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  refine (IsBundleMap.push_congr _ _ _ _ (fun p => ?_) x).symm.trans (h₁.trans
    ((IsBundleMap.push_congr _ _ hid IsOpenEmbedding.id hFE x).trans (push_id _ x)))
  exact (hFE _).trans (congrArg D (hFE p))

end inverse

variable {G Y V H Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] [CompactSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace Q] [MulAction G Q] {σ : CompactOperatorBundle G Y H Q}

/-- Automorphisms over a simply connected space are inner. -/
theorem exists_unitary (hline : HasTrivialLineBundles Y) {D : Q → Q}
    (hD : IsBundleMap σ σ id D) :
    ∃ W : Q → unitary (H →L[ℂ] H), IsStrongOn W univ ∧ (∀ q, σ.act q (W q) = D q) ∧
      (∀ q u, W (σ.act q u) = star u * W q * u) ∧ ∀ (g : G) q, W (g • q) = W q := by
  have : ContinuousSMul G Q := ⟨σ.continuous_smul⟩
  have hF : (FrameSpace.ofTwisting σ).IsCompatible (MonoidHom.id (unitary (H →L[ℂ] H)))
      (MonoidHom.id _) :=
    ⟨fun q k h => by
      obtain ⟨θ, hθ⟩ := σ.exists_phase_of_act_eq (h.trans (σ.act_one q).symm)
      exact ⟨θ, by simpa using hθ, by simpa using hθ⟩, fun h => h, fun h => h⟩
  exact (FrameSpace.ofTwisting σ).exists_invariant_intertwiner (G := G) hline
    (fun g q => σ.proj_smul g q) (fun g q k => σ.smul_act g q k) hF σ continuous_id
    hD.continuous_map (fun q => (hD.proj_map q).symm) (fun _ _ => rfl) hD.map_act (fun _ _ => rfl)
    hD.map_smul

variable [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] [MulAction G V] [ContinuousSMul G V]
  [ContinuousSMul ℝ V] [T2Space Y] [T2Space V]

omit [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] [CompactSpace Y]
  [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] in
/-- Scaling the vectors joins an automorphism to one that does not depend on the vector. -/
theorem exists_push_eq (hlin : ∀ (g : G) (t : ℝ) (v : V), g • (t • v) = t • (g • v))
    {D : Q × V → Q × V} (hD : IsBundleMap (σ.prodSpace V) (σ.prodSpace V) id D) :
    ∃ (c : Q → Q) (_ : IsBundleMap σ σ id c)
      (hP : IsBundleMap (σ.prodSpace V) (σ.prodSpace V) id (Prod.map c id)),
      ∀ w ∈ (σ.prodSpace V).twistedK,
        hD.push IsOpenEmbedding.id w = hP.push IsOpenEmbedding.id w := by
  have hg0 : ∀ g : G, g • (0 : V) = 0 := fun g => by
    rw [← zero_smul ℝ (0 : V), hlin, zero_smul, zero_smul]
  let c : Q → Q := fun p => (D (p, 0)).1
  have hc : IsBundleMap σ σ id c :=
    { continuous_map := continuous_fst.comp (hD.continuous_map.comp
        (continuous_id.prodMk continuous_const))
      proj_map := fun p => (congrArg Prod.fst (hD.proj_map (p, 0)) :)
      map_act := fun p u => (congrArg Prod.fst (hD.map_act (p, 0) u) :)
      map_smul := fun g p => (congrArg (fun v => (D (g • p, v)).1) (hg0 g).symm).trans
        ((congrArg Prod.fst (hD.map_smul g (p, 0)) :)) }
  have hP : IsBundleMap (σ.prodSpace V) (σ.prodSpace V) id (Prod.map c id) :=
    hc.prodMap continuous_id fun _ _ => rfl
  refine ⟨c, hc, hP, fun w hw => ?_⟩
  have hiso := IsBundleMap.push_eq_of_isotopy (fun t : Icc (0 : ℝ) 1 => hD.scale hlin t.1)
    (fun _ => IsOpenEmbedding.id)
    ((continuous_fst.comp (hD.continuous_map.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).smul
        (continuous_snd.comp continuous_fst))))).prodMk (continuous_snd.comp continuous_fst))
    IsOpenEmbedding.id hw ⟨1, right_mem_Icc.2 zero_le_one⟩ ⟨0, left_mem_Icc.2 zero_le_one⟩
  have h1 : D = fun x => ((D (x.1, (1 : ℝ) • x.2)).1, x.2) := funext fun x => by
    rw [one_smul]
    exact Prod.ext rfl (congrArg Prod.snd (hD.proj_map x) :)
  have h0 : (fun x : Q × V => ((D (x.1, (0 : ℝ) • x.2)).1, x.2)) = Prod.map c id :=
    funext fun x => by
      rw [zero_smul]
      rfl
  exact (IsBundleMap.push_congr hD _ (hD.scale hlin 1) IsOpenEmbedding.id (congrFun h1) w).trans
    (hiso.trans (IsBundleMap.push_congr _ _ hP IsOpenEmbedding.id (congrFun h0) w))

/-- **Automorphisms of a twisting fix all classes** over products of compact simply connected
spaces with vector spaces. -/
theorem isRigid_prodSpace (hline : HasTrivialLineBundles Y)
    (hlin : ∀ (g : G) (t : ℝ) (v : V), g • (t • v) = t • (g • v)) : IsRigid (σ.prodSpace V) := by
  intro D hD w hw
  obtain ⟨c, hc, hP, h⟩ := exists_push_eq hlin hD
  obtain ⟨W, hW, hWf, hWa, hWg⟩ := exists_unitary hline hc
  have : Nonempty Q := σ.surjective_proj.nonempty
  have hW' : IsStrongOn (fun x : Q × V => W x.1) univ :=
    hW.comp continuous_fst.continuousOn fun _ _ => trivial
  have hf : ∀ p, (σ.prodSpace V).act p (W p.1) = Prod.map c id p := fun p => Prod.ext (hWf p.1) rfl
  have h₂ := push_inner_eq_self (τ := σ.prodSpace V) hW' (fun p u => hWa p.1 u)
    (fun g p => hWg g p.1) hf hP w
  exact (h w hw).trans h₂

variable {X E K K' A R : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E] [ContinuousSMul ℝ E]
  [MulAction G E] [ContinuousSMul G E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K'] [Nontrivial K']
  [TopologicalSpace A] [MulAction G A] [TopologicalSpace R] [MulAction G R]
  {ρ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K R}
  {α : CompactOperatorBundle G X K' A}

/-- **Multiples of such twistings are rigid.** -/
theorem isRigid_of_pairing (hline : HasTrivialLineBundles Y)
    (hE : ∀ (g : G) (t : ℝ) (v : E), g • (t • v) = t • (g • v))
    (hV : ∀ (g : G) (t : ℝ) (v : V), g • (t • v) = t • (g • v))
    {f : EquivariantMap G ((Y × E) × WithTrivialAction G PUnit.{1}) X} (hf : IsHomeomorph f.1)
    (κ : Pairing (σ.prodSpace E) ρ α f) : IsRigid (α.prodSpace V) := by
  have hpt : ∀ {Z : Type} [TopologicalSpace Z] [MulAction G Z], IsHomeomorph (EquivariantMap.fst :
      EquivariantMap G (Z × WithTrivialAction G PUnit.{1}) Z).1 := fun {Z} _ _ =>
    (Homeomorph.prodUnique Z _).isHomeomorph
  obtain ⟨B, _, _, β, ⟨ν₀⟩⟩ := exists_pairing_of_tensor σ ρ κ.inner_tensor κ.dense_tensor
    EquivariantMap.fst hpt
  obtain ⟨ν, hν⟩ := ν₀.exists_tensor_eq κ.inner_tensor κ.dense_tensor
  obtain ⟨F, hF, -⟩ := (ν.prodLeft E).exists_isBundleMap κ
    (EquivariantMap.isHomeomorph_prodLeft E hpt) hν.symm (h := fun q => f.1 (q, default))
    fun _ => rfl
  have hF' : IsBundleMap (β.prodSpace (E × V)) (α.prodSpace V)
      (fun q => (f.1 ((q.1, q.2.1), default), q.2.2)) fun q => (F (q.1, q.2.1), q.2.2) :=
    { continuous_map := (hF.continuous_map.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)
      proj_map := fun q => Prod.ext (hF.proj_map (q.1, q.2.1)) rfl
      map_act := fun q u => Prod.ext (hF.map_act (q.1, q.2.1) u) rfl
      map_smul := fun g q => Prod.ext (hF.map_smul g (q.1, q.2.1)) rfl }
  refine IsRigid.of_isBundleMap (isRigid_prodSpace hline fun g t v => Prod.ext (hE g t v.1)
    (hV g t v.2)) hF' ?_
  exact ((hf.comp (Homeomorph.prodUnique _ _).symm.isHomeomorph).prodMap IsHomeomorph.id).comp
    (Homeomorph.prodAssoc _ _ _).symm.isHomeomorph

end FurtherNotions.SurfaceComponents
