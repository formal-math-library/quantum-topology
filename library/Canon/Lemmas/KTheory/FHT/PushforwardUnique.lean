/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.EquivariantTrace
import Canon.Lemmas.KTheory.FHT.BundlePush
import Canon.Lemmas.KTheory.FHT.ExpWitness
import Canon.Lemmas.KTheory.FHT.RepresentationClass
import Canon.Lemmas.KTheory.FHT.ThomRank
import Canon.Lemmas.KTheory.NonUnitalMap

/-!
# The push-forward from the identity does not depend on the tube and the trivialisation

A trivialisation of a twisting along an open embedding of `Y × V` gives a map of twistings to it
from the twisting of `Y` on the product, and the push-forward of a class `c` is the image under
it of one class, the product of `c` with the Thom class.  Two such maps over one embedding
differ by an automorphism of the twisting on the product, which scaling the vectors joins to its
restriction to the origin, an automorphism over `Y`, and isotopic embeddings give joined maps.  So
where this automorphism fixes `c` there is one push-forward; in particular a representation has one
push-forward from the identity element.

## Main results

* `KTheory.CompactOperatorBundle.exists_push_eq_pushOpen`: the push-forward as the image of the
  product with the Thom class.
* `KTheory.CompactOperatorBundle.push_eq_push_of_tubes`: uniqueness along isotopic tubes.
* `KTheory.CompactOperatorBundle.IsSplitRepresentationClass.map_extend`: transport of classes.
* `KTheory.ConjugationTwisting.push_eq_push_of_expEmbeddings`: uniqueness at the identity element.
* `KTheory.ConjugationTwisting.IsPushforwardOfSplitClass.unique`: uniqueness of the push-forward.
-/

open Topology Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- A one dimensional space has one frame. -/
theorem subsingleton_frame_complex : Subsingleton (Frame ℂ) := by
  refine ⟨fun ψ ψ' => ?_⟩
  obtain ⟨u, rfl⟩ := ψ.exists_act_eq ψ'
  refine ((Frame.act_eq_self_iff ψ u).2 ⟨(u : ℂ →L[ℂ] ℂ) 1, ?_⟩).symm
  exact ContinuousLinearMap.ext_ring (by simp)

namespace CompactOperatorBundle

section identity

variable {G X H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}

/-- The identity of the sections induces the identity. -/
theorem map_sectionUnitMap_id (h : ∀ g x, sectionUnitMap (NonUnitalAlgHom.id ℂ τ.sectionAlgebra)
    (τ.action g x) = τ.action g (sectionUnitMap (NonUnitalAlgHom.id ℂ τ.sectionAlgebra) x))
    (z : equivariantK0 τ.action) :
    equivariantK0.map (sectionUnitMap (NonUnitalAlgHom.id ℂ τ.sectionAlgebra)) h z = z :=
  (k0_map_congr (AlgHom.ext fun u => Unitization.ext
    (by simp [sectionUnitMap, Unitization.algebraMap_eq_inl])
    (by simp [sectionUnitMap, Unitization.algebraMap_eq_inl])) h (fun _ _ => rfl) z).trans
      (k0_map_id (fun _ _ => rfl) z)

end identity

section product

variable {G Y V H Q : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction G Q] (σ : CompactOperatorBundle G Y H Q)

variable (V) in
/-- The pairing of a twisting with no twisting, into the twisting on the product. -/
def prodPairing : Pairing σ (trivialTwisting G V ℂ) (σ.prodSpace V)
    (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)) :=
  let μ := σ.scalarPairing (V := V) (⟨ContinuousMap.id Y, fun _ _ => rfl⟩ : EquivariantMap G Y Y)
  { tensor := μ.tensor
    inner_tensor := μ.inner_tensor
    dense_tensor := μ.dense_tensor
    left := μ.left
    left_tensor := μ.left_tensor
    right := μ.right
    right_tensor := μ.right_tensor
    frame := fun p r => (p, r.1)
    continuous_frame := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    proj_frame := fun _ _ => rfl
    frame_smul := fun _ _ _ => rfl
    frame_act_left := fun _ _ u => ⟨u, rfl, rfl⟩
    frame_act_right := fun p r v => by
      obtain ⟨w, hw, h⟩ := μ.frame_act_right ⟨(σ.proj p, p), rfl⟩ r v
      exact ⟨w, hw, Prod.ext (congrArg (fun e => e.1.2) h) rfl⟩ }

end product

section tubular

variable {G X Y Z V H P Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [T2Space Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [T2Space V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  (τ : CompactOperatorBundle G X H P) (σ : CompactOperatorBundle G Y H Q) {q : V → ℝ}

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space Y] [T2Space V] [Module ℝ V]
  [AddCommGroup V] in
/-- A pairing with no twisting is, after the identification of the Hilbert spaces, the pairing
into the product followed by a map of twistings. -/
theorem exists_isBundleMap_of_pairing {a : EquivariantMap G (Y × V) X}
    (μ : Pairing σ (trivialTwisting G V ℂ) (τ.pullback a)
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V))) :
    ∃ (F : Q × V → τ.PullbackFrames a) (W : unitary (H →L[ℂ] H)),
      IsBundleMap (σ.prodSpace V) (τ.pullback a) id F ∧
      (∀ p r, μ.frame p r = (τ.pullback a).act (F (p, r.1)) (star W)) ∧
      (∀ T, μ.left T = (W : H →L[ℂ] H) * T * star (W : H →L[ℂ] H)) ∧
      (∀ T, μ.right T = (σ.prodPairing V).right T) ∧ ∀ v, μ.tensor v 1 = (W : H →L[ℂ] H) v := by
  have := subsingleton_frame_complex
  let W₀ : H →ₗᵢ[ℂ] H :=
    { toFun := fun v => μ.tensor v 1
      map_add' := fun v w => by simp
      map_smul' := fun c v => by simp
      norm_map' := fun v => by
        have h : inner ℂ (μ.tensor v 1) (μ.tensor v 1) = inner ℂ v v := by
          rw [μ.inner_tensor, RCLike.inner_apply, map_one, mul_one, mul_one]
        rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, LinearMap.coe_mk, AddHom.coe_mk,
          h] }
  have hW₀ : ∀ v, W₀ v = μ.tensor v 1 := fun _ => rfl
  have hten : ∀ v (w : ℂ), μ.tensor v w = w • W₀ v := fun v w => by
    rw [hW₀, ← map_smul, smul_eq_mul, mul_one]
  have hsur : Function.Surjective W₀ := by
    have hcl : IsClosed (Set.range W₀) := W₀.isometry.isClosedEmbedding.isClosed_range
    have hsub : Submodule.span ℂ (Set.range fun q : H × ℂ => μ.tensor q.1 q.2) ≤
        LinearMap.range W₀.toLinearMap :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun q => ⟨q.2 • q.1, by simp [hten]⟩)
    have h := Submodule.topologicalClosure_minimal _ hsub (by rwa [LinearMap.coe_range])
    rw [μ.dense_tensor] at h
    exact fun v => h (Submodule.mem_top (x := v))
  let W : unitary (H →L[ℂ] H) := Unitary.linearIsometryEquiv.symm
    (LinearIsometryEquiv.ofSurjective W₀ hsur)
  have hW : ∀ v, (W : H →L[ℂ] H) v = μ.tensor v 1 := fun v => rfl
  have hleft : ∀ T, μ.left T = (W : H →L[ℂ] H) * T * star (W : H →L[ℂ] H) := fun T =>
    μ.ext_of_tensor fun v w => by
      rw [μ.left_tensor, mul_apply_eq_comp, mul_apply_eq_comp, hten v w, hten (T v) w, map_smul,
        map_smul, map_smul]
      congr 1
      rw [hW₀, hW₀, ← hW v, ← mul_apply_eq_comp (star (W : H →L[ℂ] H)),
        Unitary.star_mul_self_of_mem W.2, one_apply_eq_self, hW]
  have hright : ∀ T, μ.right T = (σ.prodPairing V).right T := fun T => μ.ext_of_tensor fun v w => by
    have h : T w = (T 1 * w : ℂ) := by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [μ.right_tensor, h]
    simp [prodPairing, scalarPairing, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
      scalarOf, hten, smul_smul, mul_comm]
    rfl
  let r₀ : V → (trivialProjectiveRep G ℂ).Frames V := fun v => (v, Frame.one)
  refine ⟨fun x => (τ.pullback a).act (μ.frame x.1 (r₀ x.2)) W, W,
    ⟨?_, fun x => ?_, fun x u => ?_, fun g x => ?_⟩, fun p r => ?_, hleft, hright,
    fun v => (hW v).symm⟩
  · refine Continuous.subtype_mk ?_ _
    refine (continuous_fst.comp (continuous_subtype_val.comp ?_)).prodMk ?_
    · exact μ.continuous_frame.comp (continuous_fst.prodMk
        (continuous_snd.prodMk continuous_const))
    · exact (τ.continuous_act.comp (continuous_id.prodMk (continuous_const (y := W)))).comp
          (continuous_snd.comp (continuous_subtype_val.comp
        (μ.continuous_frame.comp (continuous_fst.prodMk
          (continuous_snd.prodMk continuous_const)))))
  · exact ((τ.pullback a).proj_act _ _).trans (μ.proj_frame _ _)
  · obtain ⟨w, hw, h⟩ := μ.frame_act_left x.1 (r₀ x.2) u
    have hwu : w * W = W * u := Subtype.ext (by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, hw, hleft, mul_assoc,
        Unitary.star_mul_self_of_mem W.2, mul_one])
    show (τ.pullback a).act (μ.frame (σ.act x.1 u) (r₀ x.2)) W = _
    rw [h, (τ.pullback a).act_mul, (τ.pullback a).act_mul, hwu]
  · show (τ.pullback a).act (μ.frame (g • x.1) (r₀ (g • x.2))) W = _
    rw [show r₀ (g • x.2) = g • r₀ x.2 from Prod.ext rfl (Subsingleton.elim _ _), μ.frame_smul]
    exact ((τ.pullback a).smul_act g _ W).symm
  · rw [(τ.pullback a).act_mul, show W * star W = 1 from
      Subtype.ext (Unitary.mul_star_self_of_mem W.2), (τ.pullback a).act_one,
      show r₀ r.1 = r from Prod.ext rfl (Subsingleton.elim _ _)]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space Y] [T2Space V] [Module ℝ V]
  [AddCommGroup V] in
/-- The pairing into the product followed by a map of twistings takes products to products. -/
theorem isPairingMap_of_conj {a : EquivariantMap G (Y × V) X}
    {μ : Pairing σ (trivialTwisting G V ℂ) (τ.pullback a)
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V))}
    [T2Space (Y × V)] {F : Q × V → τ.PullbackFrames a} {W : unitary (H →L[ℂ] H)}
    (hF : IsBundleMap (σ.prodSpace V) (τ.pullback a) id F)
    (hfr : ∀ p r, μ.frame p r = (τ.pullback a).act (F (p, r.1)) (star W))
    (hl : ∀ T, μ.left T = (W : H →L[ℂ] H) * T * star (W : H →L[ℂ] H))
    (hr : ∀ T, μ.right T = (σ.prodPairing V).right T) :
    Pairing.IsPairingMap (σ.prodPairing V) μ (NonUnitalAlgHom.id ℂ _) (NonUnitalAlgHom.id ℂ _)
      (hF.extendSection IsOpenEmbedding.id) := by
  have hW : star (W : H →L[ℂ] H) * (W : H →L[ℂ] H) = 1 := Unitary.star_mul_self_of_mem W.2
  have hval : ∀ (c : (σ.prodSpace V).sectionAlgebra) p (r : (trivialProjectiveRep G ℂ).Frames V),
      (hF.extendSection IsOpenEmbedding.id c).1 (μ.frame p r) =
        (W : H →L[ℂ] H) * c.1 ((σ.prodPairing V).frame p r) * star (W : H →L[ℂ] H) :=
      fun c p r => by
    rw [hfr, (hF.extendSection IsOpenEmbedding.id c).2.2.2.1, Unitary.coe_star, star_star,
      hF.extendSection_val, (hF.injective Function.injective_id).extend_apply]
    rfl
  have hc : ∀ A B : H →L[ℂ] H, (W : H →L[ℂ] H) * (A * B) * star (W : H →L[ℂ] H) =
      (W : H →L[ℂ] H) * A * star (W : H →L[ℂ] H) *
        ((W : H →L[ℂ] H) * B * star (W : H →L[ℂ] H)) := fun A B => by
    simp only [← mul_assoc]
    rw [mul_assoc ((W : H →L[ℂ] H) * A) _ (W : H →L[ℂ] H), hW, mul_one]
  have hR : ∀ T, (W : H →L[ℂ] H) * (σ.prodPairing V).right T * star (W : H →L[ℂ] H) =
      μ.right T := fun T => by
    rw [hr]
    obtain ⟨z, hz⟩ : ∃ z : ℂ, (σ.prodPairing V).right T = algebraMap ℂ _ z := ⟨_, rfl⟩
    rw [hz, ← Algebra.commutes, mul_assoc, Unitary.mul_star_self_of_mem W.2, mul_one]
  have hL : ∀ T, (W : H →L[ℂ] H) * (σ.prodPairing V).left T * star (W : H →L[ℂ] H) = μ.left T :=
    fun T => (hl T).symm
  constructor <;> intro u v w h p r <;>
    simp only [hval, h, hc, hR, hL, NonUnitalAlgHom.coe_id, id_eq]

variable (S : SpinorModule G V q)

/-- **A push-forward is the image of the product with the Thom class** under a map of twistings over
the embedding, which the pairing determines. -/
theorem exists_push_eq_pushOpen {b : EquivariantMap G Z X} {j : EquivariantMap G (Y × V) Z}
    (hj : IsOpenEmbedding j.1)
    (μ : Pairing σ (trivialTwisting G V ℂ)
      (τ.pullback (⟨b.1.comp j.1, fun g y => (congrArg b.1 (j.2 g y)).trans (b.2 g (j.1 y))⟩ :
        EquivariantMap G (Y × V) X))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)))
    {c : equivariantK0 σ.action} {w : equivariantK0 (σ.prodSpace V).action}
    (hw : (σ.prodPairing V).IsProduct c S.thomClass w) {z} (hz : μ.IsProduct c S.thomClass z) :
    ∃ (E : Q × V → τ.PullbackFrames b) (W : unitary (H →L[ℂ] H))
      (hE : IsBundleMap (σ.prodSpace V) (τ.pullback b) j.1 E),
      (∀ v, μ.tensor v 1 = (W : H →L[ℂ] H) v) ∧
      (∀ p r, (μ.frame p r).1.2 = τ.act (E (p, r.1)).1.2 (star W)) ∧
      hE.push hj w = τ.pushOpen _ b j (fun _ => rfl) hj z := by
  obtain ⟨F, W, hF, hfr, hl, hr, hW⟩ := τ.exists_isBundleMap_of_pairing σ μ
  have hid : IsHomeomorph (id : Y × V → Y × V) := IsHomeomorph.id
  have h := Pairing.IsProduct.map (isPairingMap_of_conj τ σ hF hfr hl hr) hid
    (fun _ _ => rfl) (fun _ _ => rfl) (hF.extendSection_translate _) hw
  have hzF : z = hF.push IsOpenEmbedding.id w := by
    rw [map_sectionUnitMap_id, map_sectionUnitMap_id] at h
    exact hz.unique h
  have hb := τ.isBundleMap_frameMap (⟨b.1.comp j.1, fun g y =>
    (congrArg b.1 (j.2 g y)).trans (b.2 g (j.1 y))⟩ : EquivariantMap G (Y × V) X) b j
    fun _ => rfl
  refine ⟨_, W, hb.comp hF, hW, fun p r => congrArg (fun e => e.1.2) (hfr p r), ?_⟩
  rw [hzF, pushOpen_eq_push, hb.push_push hj hF IsOpenEmbedding.id]

/-- A push-forward is the image of the product with the Thom class under a map of twistings over the
embedding. -/
theorem exists_isBundleMap_of_isTubularPushforward {b : EquivariantMap G Z X}
    {j : EquivariantMap G (Y × V) Z} {hj : IsOpenEmbedding j.1} {c : equivariantK0 σ.action}
    {x : equivariantK0 (τ.pullback b).action}
    (h : ∃ κ, τ.IsTubularPushforward b j hj κ S c x) {w : equivariantK0 (σ.prodSpace V).action}
    (hw : (σ.prodPairing V).IsProduct c S.thomClass w) :
    ∃ (E : Q × V → τ.PullbackFrames b) (hE : IsBundleMap (σ.prodSpace V) (τ.pullback b) j.1 E),
      hE.push hj w = x := by
  obtain ⟨μ, z, hz, rfl⟩ := h
  obtain ⟨E, -, hE, -, -, h⟩ := exists_push_eq_pushOpen τ σ S hj μ hw hz
  exact ⟨E, hE, h⟩

variable {τ σ} [ContinuousSMul ℝ V]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space Y] [T2Space V] [T2Space Z] in
/-- Scaling the vectors joins an automorphism of the twisting on the product to one over `Y`. -/
theorem IsBundleMap.scale {D : Q × V → Q × V}
    (hD : IsBundleMap (σ.prodSpace V) (σ.prodSpace V) id D)
    (hlin : ∀ (g : G) (t : ℝ) (v : V), g • (t • v) = t • (g • v)) (t : ℝ) :
    IsBundleMap (σ.prodSpace V) (σ.prodSpace V) id fun x => ((D (x.1, t • x.2)).1, x.2) where
  continuous_map := (continuous_fst.comp (hD.continuous_map.comp
    (continuous_fst.prodMk ((continuous_const (y := t)).smul continuous_snd)))).prodMk
      continuous_snd
  proj_map x := Prod.ext (by
    have h := congrArg Prod.fst (hD.proj_map (x.1, t • x.2))
    exact h) rfl
  map_act x u := Prod.ext (by
    have h := congrArg Prod.fst (hD.map_act (x.1, t • x.2) u)
    exact h) rfl
  map_smul g x := Prod.ext ((congrArg (fun v => (D (g • x.1, v)).1) (hlin g t x.2).symm).trans (by
    have h := congrArg Prod.fst (hD.map_smul g (x.1, t • x.2))
    exact h)) rfl

/-- An automorphism of the twisting on the product fixes the product with the Thom class if its
restriction to the origin, an automorphism over `Y`, fixes the class. -/
theorem push_prod_eq_self (hlin : ∀ (g : G) (t : ℝ) (v : V), g • (t • v) = t • (g • v))
    {c : equivariantK0 σ.action} {w : equivariantK0 (σ.prodSpace V).action}
    (hw : (σ.prodPairing V).IsProduct c S.thomClass w) {D : Q × V → Q × V}
    (hD : IsBundleMap (σ.prodSpace V) (σ.prodSpace V) id D)
    (hfix : ∀ (F : Q → Q) (hF : IsBundleMap σ σ id F), (∀ p, D (p, 0) = (F p, 0)) →
      hF.push IsOpenEmbedding.id c = c) :
    hD.push IsOpenEmbedding.id w = w := by
  have hid : IsHomeomorph (id : Y × V → Y × V) := IsHomeomorph.id
  have hw0 : (σ.prodSpace V).augmentation w = 0 := hw.augmentation_product
  have hg0 : ∀ g : G, g • (0 : V) = 0 := fun g => by
    rw [← zero_smul ℝ (0 : V), hlin, zero_smul, zero_smul]
  let c₀ : Q → Q := fun p => (D (p, 0)).1
  have hc₀ : IsBundleMap σ σ id c₀ :=
    { continuous_map := continuous_fst.comp (hD.continuous_map.comp
        (continuous_id.prodMk continuous_const))
      proj_map := fun p => (congrArg Prod.fst (hD.proj_map (p, 0) :))
      map_act := fun p u => (congrArg Prod.fst (hD.map_act (p, 0) u) :)
      map_smul := fun g p => (congrArg (fun v => (D (g • p, v)).1) (hg0 g).symm).trans
        ((congrArg Prod.fst (hD.map_smul g (p, 0)) :)) }
  have hP : IsBundleMap (σ.prodSpace V) (σ.prodSpace V) id (Prod.map c₀ id) :=
    hc₀.prodMap continuous_id fun _ _ => rfl
  have hiso := IsBundleMap.push_eq_of_isotopy (fun t : Icc (0 : ℝ) 1 => hD.scale hlin t.1)
    (fun _ => IsOpenEmbedding.id)
    ((continuous_fst.comp (hD.continuous_map.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).smul
        (continuous_snd.comp continuous_fst))))).prodMk (continuous_snd.comp continuous_fst))
    IsOpenEmbedding.id hw0 ⟨1, right_mem_Icc.2 zero_le_one⟩ ⟨0, left_mem_Icc.2 zero_le_one⟩
  have h1 : D = fun x => ((D (x.1, (1 : ℝ) • x.2)).1, x.2) := funext fun x => by
    rw [one_smul]
    exact Prod.ext rfl (congrArg Prod.snd (hD.proj_map x) :)
  have h0 : (fun x : Q × V => ((D (x.1, (0 : ℝ) • x.2)).1, x.2)) = Prod.map c₀ id :=
    funext fun x => by
      rw [zero_smul]
      rfl
  refine (IsBundleMap.push_congr hD _ (hD.scale hlin 1) IsOpenEmbedding.id (congrFun h1) w).trans
    (hiso.trans ((IsBundleMap.push_congr _ _ hP IsOpenEmbedding.id (congrFun h0) w).trans ?_))
  have hm : Pairing.IsPairingMap (σ.prodPairing V) (σ.prodPairing V)
      (hc₀.extendSection IsOpenEmbedding.id) (NonUnitalAlgHom.id ℂ _)
      (hP.extendSection IsOpenEmbedding.id) := by
    refine Pairing.isPairingMap_of_extend (F₁ := c₀) (F₂ := id) (F := Prod.map c₀ id) rfl rfl
      (fun _ _ => rfl) (fun p r h => ?_) (hc₀.injective Function.injective_id) Function.injective_id
      (hP.injective Function.injective_id) (fun _ => rfl) (fun s => ?_) fun _ => rfl
    · obtain ⟨x, hx⟩ := h
      exact ⟨⟨x.1, congrArg Prod.fst hx⟩, r, rfl⟩
    · exact funext fun r => ((Function.injective_id).extend_apply s.1 0 r).symm
  have h := Pairing.IsProduct.map hm hid (hc₀.extendSection_translate _) (fun _ _ => rfl)
    (hP.extendSection_translate _) hw
  refine Pairing.IsProduct.unique ?_ hw
  rw [map_sectionUnitMap_id] at h
  have hcc : equivariantK0.map (sectionUnitMap (hc₀.extendSection IsOpenEmbedding.id))
      (sectionUnitMap_action _ (hc₀.extendSection_translate _)) c = c :=
    hfix c₀ hc₀ fun p => Prod.ext rfl (congrArg Prod.snd (hD.proj_map (p, 0)) :)
  rw [hcc] at h
  exact h

-- The maps of twistings over the composites unfold to compare their push-forwards.
set_option maxHeartbeats 1000000 in
/-- **Push-forwards along isotopic tubes are equal.**  The maps `E`, `E'` of twistings over two
tubes take a product with the Thom class to one class if the automorphism by which they differ over
the origin fixes the other factor.  The isotopies `κ`, `κ'` of `Y × V` start at the identity, stay
over `Y`, end with maps that fix the origin and take the two embeddings to one. -/
theorem push_eq_push_of_tubes (hlin : ∀ (g : G) (t : ℝ) (v : V), g • (t • v) = t • (g • v))
    {c : equivariantK0 σ.action} {w : equivariantK0 (σ.prodSpace V).action}
    (hw : (σ.prodPairing V).IsProduct c S.thomClass w)
    {b : EquivariantMap G Z X} {j j' : EquivariantMap G (Y × V) Z} {hj : IsOpenEmbedding j.1}
    {hj' : IsOpenEmbedding j'.1} {E E' : Q × V → τ.PullbackFrames b}
    (hE : IsBundleMap (σ.prodSpace V) (τ.pullback b) j.1 E)
    (hE' : IsBundleMap (σ.prodSpace V) (τ.pullback b) j'.1 E')
    (hfix : ∀ (F : Q → Q) (hF : IsBundleMap σ σ id F), (∀ p, E (F p, 0) = E' (p, 0)) →
      hF.push IsOpenEmbedding.id c = c)
    (κ κ' : Icc (0 : ℝ) 1 → EquivariantMap G (Y × V) (Y × V))
    (hκ : IsOpenEmbedding fun q : (Y × V) × Icc (0 : ℝ) 1 => ((κ q.2).1 q.1, q.2))
    (hκ' : IsOpenEmbedding fun q : (Y × V) × Icc (0 : ℝ) 1 => ((κ' q.2).1 q.1, q.2))
    (hκo : ∀ t, IsOpenEmbedding (κ t).1) (hκ'o : ∀ t, IsOpenEmbedding (κ' t).1)
    (hκ₀ : ∀ y, (κ ⟨0, left_mem_Icc.2 zero_le_one⟩).1 y = y)
    (hκ'₀ : ∀ y, (κ' ⟨0, left_mem_Icc.2 zero_le_one⟩).1 y = y)
    (hκY : ∀ t y, ((κ t).1 y).1 = y.1) (hκ'Y : ∀ t y, ((κ' t).1 y).1 = y.1)
    (hκV : ∀ y, ((κ ⟨1, right_mem_Icc.2 zero_le_one⟩).1 (y, 0)).2 = 0)
    (hκ'V : ∀ y, ((κ' ⟨1, right_mem_Icc.2 zero_le_one⟩).1 (y, 0)).2 = 0)
    (hjj : ∀ y, j.1 ((κ ⟨1, right_mem_Icc.2 zero_le_one⟩).1 y) =
      j'.1 ((κ' ⟨1, right_mem_Icc.2 zero_le_one⟩).1 y)) : hE.push hj w = hE'.push hj' w := by
  have hw0 : (σ.prodSpace V).augmentation w = 0 := hw.augmentation_product
  -- the lift of a map of `Y × V` over `Y` to the frames
  let L : (Y × V → Y × V) → Q × V → Q × V := fun k x => (x.1, (k (σ.proj x.1, x.2)).2)
  have key : ∀ {j : EquivariantMap G (Y × V) Z} (hj : IsOpenEmbedding j.1) {E}
      (hE : IsBundleMap (σ.prodSpace V) (τ.pullback b) j.1 E)
      (κ : Icc (0 : ℝ) 1 → EquivariantMap G (Y × V) (Y × V))
      (hκ : IsOpenEmbedding fun q : (Y × V) × Icc (0 : ℝ) 1 => ((κ q.2).1 q.1, q.2))
      (hκo : ∀ t, IsOpenEmbedding (κ t).1)
      (hκ₀ : ∀ y, (κ ⟨0, left_mem_Icc.2 zero_le_one⟩).1 y = y)
      (hκY : ∀ t y, ((κ t).1 y).1 = y.1),
      ∃ hE₁ : IsBundleMap (σ.prodSpace V) (τ.pullback b)
          (j.1 ∘ (κ ⟨1, right_mem_Icc.2 zero_le_one⟩).1)
          (E ∘ L (κ ⟨1, right_mem_Icc.2 zero_le_one⟩).1),
        hE.push hj w = hE₁.push (hj.comp (hκo _)) w := by
    intro j hj E hE κ hκ hκo hκ₀ hκY
    have hL : ∀ t, IsBundleMap (σ.prodSpace V) (σ.prodSpace V) (κ t).1 (L (κ t).1) := fun t =>
      { continuous_map := continuous_fst.prodMk (continuous_snd.comp ((κ t).1.continuous.comp
          ((σ.continuous_proj.comp continuous_fst).prodMk continuous_snd)))
        proj_map := fun x => Prod.ext (hκY t (σ.proj x.1, x.2)).symm rfl
        map_act := fun x u => Prod.ext rfl (congrArg (fun y => ((κ t).1 (y, x.2)).2)
          (σ.proj_act x.1 u))
        map_smul := fun g x => Prod.ext rfl ((congrArg (fun y => ((κ t).1 (y, g • x.2)).2)
          (σ.proj_smul g x.1)).trans (congrArg Prod.snd ((κ t).2 g (σ.proj x.1, x.2)))) }
    have hb : ∀ t, IsBundleMap (σ.prodSpace V) (τ.pullback b) (j.1 ∘ (κ t).1)
        (E ∘ L (κ t).1) := fun t => hE.comp (hL t)
    have hcont : Continuous fun q : (Q × V) × Icc (0 : ℝ) 1 => E (L (κ q.2).1 q.1) :=
      hE.continuous_map.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.comp (continuous_fst.comp (hκ.continuous.comp
          (((σ.continuous_proj.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))))
    have hJ : IsOpenEmbedding fun q : (Y × V) × Icc (0 : ℝ) 1 => (j.1 ((κ q.2).1 q.1), q.2) :=
      (hj.prodMap IsOpenEmbedding.id).comp hκ
    refine ⟨hb _, ?_⟩
    have hiso := IsBundleMap.push_eq_of_isotopy (j := fun t => j.1 ∘ (κ t).1)
      (F := fun t => E ∘ L (κ t).1) hb (fun t => hj.comp (hκo t)) hcont hJ hw0
      ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨1, right_mem_Icc.2 zero_le_one⟩
    have hE₀ : E = E ∘ L (κ ⟨0, left_mem_Icc.2 zero_le_one⟩).1 := funext fun x => congrArg E
      (Prod.ext rfl (congrArg Prod.snd (hκ₀ (σ.proj x.1, x.2))).symm)
    exact (IsBundleMap.push_congr hE hj (hb _) (hj.comp (hκo _)) (congrFun hE₀) w).trans hiso
  obtain ⟨hA, hAx⟩ := key hj hE κ hκ hκo hκ₀ hκY
  obtain ⟨hB, hBx⟩ := key hj' hE' κ' hκ' hκ'o hκ'₀ hκ'Y
  rw [hAx, hBx]
  set J := j.1 ∘ (κ ⟨1, right_mem_Icc.2 zero_le_one⟩).1
  set A := E ∘ L (κ ⟨1, right_mem_Icc.2 zero_le_one⟩).1
  set B := E' ∘ L (κ' ⟨1, right_mem_Icc.2 zero_le_one⟩).1
  have hJ : IsOpenEmbedding J := hj.comp (hκo _)
  have hAo := hA.isOpenEmbedding hJ
  have hrange : ∀ p, ∃ p', A p' = B p := fun p => by
    show B p ∈ Set.range A
    rw [hA.range_eq]
    exact ⟨(σ.prodSpace V).proj p, (hjj _).trans (hB.proj_map p).symm⟩
  choose D hD using hrange
  have hDb : IsBundleMap (σ.prodSpace V) (σ.prodSpace V) id D :=
    { continuous_map := hAo.isInducing.continuous_iff.2
        (hB.continuous_map.congr fun p => (hD p).symm)
      proj_map := fun p => hJ.injective (((hA.proj_map (D p)).symm.trans
        ((congrArg (τ.pullback b).proj (hD p)).trans (hB.proj_map p))).trans (hjj _).symm)
      map_act := fun p u => hAo.injective (by rw [hD, hA.map_act, hD, hB.map_act])
      map_smul := fun g p => hAo.injective (by rw [hD, hA.map_smul, hD, hB.map_smul]) }
  have hAD : hA.push hJ (hDb.push IsOpenEmbedding.id w) = hB.push (hj'.comp (hκ'o _)) w := by
    rw [hA.push_push hJ hDb IsOpenEmbedding.id]
    exact IsBundleMap.push_congr _ _ hB _ hD w
  rw [push_prod_eq_self S hlin hw hDb fun F hF h => hfix F hF fun p => ?_] at hAD
  · exact hAD
  · have h' := hD (p, 0)
    rw [h p] at h'
    exact (congrArg (fun v => E (F p, v)) (hκV (σ.proj (F p))).symm).trans
      (h'.trans (congrArg (fun v => E' (p, v)) (hκ'V (σ.proj p))))

end tubular

section representation

variable {G Y H Q : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace Y] [Unique Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction G Q] {σ : CompactOperatorBundle G Y H Q} {k : ℕ}
  {V : G →* Matrix (Fin k) (Fin k) ℂ} {c : equivariantK0 σ.action}

/-- A class of a representation has rank zero. -/
theorem IsSplitRepresentationClass.augmentation_eq_zero (h : σ.IsSplitRepresentationClass V c) :
    σ.augmentation c = 0 := by
  obtain ⟨p, π, e, T, -, -, he, rfl, -⟩ := h
  rw [augmentation, equivariantK0.map_of]
  refine equivariantK0.of_eq_zero_of_matrix_eq_zero _ ?_
  exact Matrix.ext fun i j => he i j

/-- **An automorphism of the twisting takes a class of a representation to one.** -/
theorem IsSplitRepresentationClass.map_extend [IsTopologicalGroup G] [CompactSpace G] [T2Space Y]
    (h : σ.IsSplitRepresentationClass V c) {F : Q → Q} (hF : IsBundleMap σ σ id F) :
    σ.IsSplitRepresentationClass V (hF.push IsOpenEmbedding.id c) := by
  obtain ⟨p, π, e, T, hπc, hπ, he, rfl, hT, hr, hV⟩ := h
  refine ⟨F p, π, e.map _ (sectionUnitMap_action _ (hF.extendSection_translate _)), T, hπc,
    fun g => by rw [← hF.map_smul, hπ, hF.map_act], fun i j => ?_, equivariantK0.map_of _ _ _, hT,
    ?_, hV⟩
  · show (sectionUnitMap _ (e.matrix i j)).fst = 0
    simp [sectionUnitMap, Unitization.algebraMap_eq_inl, he i j]
  · refine hr.trans
      (congrArg Set.range (funext fun x => funext fun i => Finset.sum_congr rfl fun l _ => ?_))
    have hv : ∀ u, (sectionUnitMap (hF.extendSection IsOpenEmbedding.id) u).snd.1 (F p) =
        u.snd.1 p := fun u => by
      simp [sectionUnitMap, Unitization.algebraMap_eq_inl, hF.extendSection_val,
        (hF.injective Function.injective_id).extend_apply]
    exact congrArg (fun A : H →L[ℂ] H => A (x l)) (hv _).symm

end representation

end CompactOperatorBundle

namespace ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {d : ℕ} {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P}

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] in
/-- The end of an isotopy from a tube at the identity element to a standard one fixes the origin. -/
theorem eq_zero_of_expEmbedding
    {j : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d)}
    (hj : IsOpenEmbedding j.1)
    (hf : ∃ f : AdjointSpace G → ℝ, Continuous f ∧ ∀ y, 0 < f y.2.1 ∧ (j.1 y).2 = y.2.2 ∧
      toMatrix G (j.1 y).1.out = NormedSpace.exp (f y.2.1 • y.2.1.out.out))
    {k : FixedPoint G × ThomSpace G d → FixedPoint G × ThomSpace G d} {ε : ℝ}
    (hk : ∀ y, j.1 (k y) = (Conjugation.mk (expGroup (squeeze ε (liePoint y.2.1))), y.2.2))
    (y : FixedPoint G) : (k (y, 0)).2 = 0 := by
  obtain ⟨f, -, hf⟩ := hf
  refine congrArg Prod.snd (hj.injective ((hk (y, 0)).trans (Prod.ext ?_ (hf (y, 0)).2.1.symm)))
  refine injective_toMatrix ((toMatrix_expGroup _).trans (Eq.trans ?_ (hf (y, 0)).2.2.symm))
  show NormedSpace.exp ((ε / (1 + ‖(0 : lieSubmodule G)‖)) • (0 : Matrix n n ℂ)) =
    NormedSpace.exp (f 0 • (0 : Matrix n n ℂ))
  rw [smul_zero, smul_zero]

set_option synthInstance.maxHeartbeats 100000 in
-- the frames of the pull-backs carry their actions through several layers of products
/-- **Push-forwards along two tubes at the identity element are equal**, for maps of twistings over
them whose difference over the origin fixes the class. -/
theorem push_eq_push_of_expEmbeddings {Q : Type*} [TopologicalSpace Q] [MulAction G Q]
    {σ : CompactOperatorBundle G (FixedPoint G) H Q} {S : SpinorModule G (ThomSpace G d) thomForm}
    {c : equivariantK0 σ.action} {w : equivariantK0 (σ.prodSpace (ThomSpace G d)).action}
    (hw : (σ.prodPairing (ThomSpace G d)).IsProduct c S.thomClass w)
    {j j' : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d)}
    {hj : IsOpenEmbedding j.1} {hj' : IsOpenEmbedding j'.1}
    (hf : ∃ f : AdjointSpace G → ℝ, Continuous f ∧ ∀ y, 0 < f y.2.1 ∧ (j.1 y).2 = y.2.2 ∧
      toMatrix G (j.1 y).1.out = NormedSpace.exp (f y.2.1 • y.2.1.out.out))
    (hf' : ∃ f : AdjointSpace G → ℝ, Continuous f ∧ ∀ y, 0 < f y.2.1 ∧ (j'.1 y).2 = y.2.2 ∧
      toMatrix G (j'.1 y).1.out = NormedSpace.exp (f y.2.1 • y.2.1.out.out))
    {E E' : Q × ThomSpace G d → τ.PullbackFrames (EquivariantMap.fst :
      EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G))}
    (hE : CompactOperatorBundle.IsBundleMap (σ.prodSpace (ThomSpace G d)) (τ.suspension d) j.1 E)
    (hE' : CompactOperatorBundle.IsBundleMap (σ.prodSpace (ThomSpace G d)) (τ.suspension d) j'.1 E')
    (hfix : ∀ (F : Q → Q) (hF : CompactOperatorBundle.IsBundleMap σ σ id F),
      (∀ p, E (F p, 0) = E' (p, 0)) → hF.push IsOpenEmbedding.id c = c) :
    hE.push hj w = hE'.push hj' w := by
  have : ContinuousSMul ℝ (MatrixConj G) := inferInstanceAs (ContinuousSMul ℝ (Matrix n n ℂ))
  have : ContinuousSMul ℝ (AdjointSpace G) :=
    inferInstanceAs (ContinuousSMul ℝ (adjointSubspace G))
  have : ContinuousSMul ℝ (WithTrivialAction G (EuclideanSpace ℝ (Fin d))) :=
    inferInstanceAs (ContinuousSMul ℝ (EuclideanSpace ℝ (Fin d)))
  have hκ := exists_isotopy_expEmbedding hj hf
  have hκ' := exists_isotopy_expEmbedding hj' hf'
  have hδ := lt_min hκ.choose_spec.1 hκ'.choose_spec.1
  have h := (hκ.choose_spec.2.2 _ hδ (min_le_left _ _)).choose_spec
  have h' := (hκ'.choose_spec.2.2 _ hδ (min_le_right _ _)).choose_spec
  exact CompactOperatorBundle.push_eq_push_of_tubes S
    (fun g t v => Prod.ext (adjoint_smul_comm t g v.1).symm rfl) hw hE hE' hfix _ _ h.1 h'.1
    h.2.1 h'.2.1 h.2.2.1 h'.2.2.1 (fun _ _ => Subsingleton.elim _ _)
    (fun _ _ => Subsingleton.elim _ _) (eq_zero_of_expEmbedding hj hf h.2.2.2.2)
    (eq_zero_of_expEmbedding hj' hf' h'.2.2.2.2)
    fun y => (h.2.2.2.2 y).trans (h'.2.2.2.2 y).symm

set_option synthInstance.maxHeartbeats 100000 in
-- the frames of the pull-backs carry their actions through several layers of products
/-- **A representation has at most one push-forward from the identity element**, for a group
without non-trivial continuous characters. -/
theorem IsPushforwardOfSplitClass.unique (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1)
    {S : SpinOrientation G d} {k : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ}
    {x x' : τ.TwistedKDegree d} (h : IsPushforwardOfSplitClass τ S V x)
    (h' : IsPushforwardOfSplitClass τ S V x') : x = x' := by
  obtain ⟨-, j, hj, c, hf, hc, hx⟩ := h
  obtain ⟨-, j', hj', c', hf', hc', hx'⟩ := h'
  obtain rfl := CompactOperatorBundle.IsSplitRepresentationClass.unique hchar hc hc'
  obtain ⟨w, hw, -⟩ := ((fibreTwisting τ).prodPairing (ThomSpace G d)).existsUnique_isProduct
    IsHomeomorph.id hc.augmentation_eq_zero S.lie.augmentation_thomClass_eq_zero
  obtain ⟨E, hE, hx⟩ :=
    CompactOperatorBundle.exists_isBundleMap_of_isTubularPushforward τ _ S.lie hx hw
  obtain ⟨E', hE', hx'⟩ :=
    CompactOperatorBundle.exists_isBundleMap_of_isTubularPushforward τ _ S.lie hx' hw
  exact Subtype.ext (hx.symm.trans ((push_eq_push_of_expEmbeddings hw hf hf' hE hE' fun F hF _ =>
    (hc.map_extend hF).unique hchar hc).trans hx'))

end ConjugationTwisting

end KTheory

end
