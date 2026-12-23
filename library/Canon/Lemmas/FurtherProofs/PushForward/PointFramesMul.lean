/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.FibreProduct
import Canon.Lemmas.KTheory.FHT.ProductAssoc
import Canon.Lemmas.KTheory.FHT.ProductComm
import Canon.Lemmas.KTheory.TwistingLifts
import Canon.Lemmas.FurtherProofs.PushForward.PointFrames
import Canon.Lemmas.FurtherProofs.PushPull.ExteriorTwisting

/-!
# Products of frames that come from a point

Frames of a twisting that come from a twisting of a point are multiplied by a twisting of a point
and by the functions on a space, and so are the push-forwards along them.

## Main results

* `KTheory.UnitaryProduct.exists_isBundleMap`: maps out of an exterior product of twistings.
* `KTheory.CompactOperatorBundle.PointFrames.exists_mul`: the multiples by a twisting of a point.
* `KTheory.CompactOperatorBundle.PointFrames.exists_prodSpace`: the products with functions.
-/

noncomputable section

open Topology

namespace KTheory

open CompactOperatorBundle

namespace UnitaryProduct

variable {G X₁ X₂ X X' W H₁ H₂ H P₁ P₂ P' : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P'] [MulAction G P']
  (D : UnitaryProduct H₁ H₂ H) (τ₁ : CompactOperatorBundle G X₁ H₁ P₁)
  (τ₂ : CompactOperatorBundle G X₂ H₂ P₂) (τ' : CompactOperatorBundle G X' H P')

/-- **Maps out of an exterior product**, depending on a parameter, are given by their values on the
products of frames. -/
theorem exists_isBundleMap {e : X₁ × X₂ ≃ₜ X} (he : ∀ (g : G) q, e (g • q) = g • e q)
    {j : X × W → X'} {Φ : P₁ → P₂ → W → P'}
    (hΦ : Continuous fun q : (P₁ × P₂) × W => Φ q.1.1 q.1.2 q.2)
    (hproj : ∀ p q w, τ'.proj (Φ p q w) = j (e (τ₁.proj p, τ₂.proj q), w))
    (hact : ∀ p q w u v, Φ (τ₁.act p u) (τ₂.act q v) w = τ'.act (Φ p q w) (D.hom (u, v)))
    (hsmul : ∀ (g : G) p q w, Φ (g • p) (g • q) (g • w) = g • Φ p q w) :
    ∃ E : D.Frames τ₁ τ₂ × W → P', IsBundleMap ((D.twisting τ₁ τ₂ e he).prodSpace W) τ' j E ∧
      ∀ p q w, E (D.triple τ₁ τ₂ p q Frame.one, w) = Φ p q w := by
  choose u hu using fun ψ : Frame H => Frame.exists_act_eq Frame.one ψ
  -- operators that give one frame move the frames of the target alike
  have hact' : ∀ (r : P') {v w : unitary (H →L[ℂ] H)},
      (Frame.one : Frame H).act v = Frame.one.act w → τ'.act r v = τ'.act r w := fun r v w h => by
    obtain ⟨θ, rfl⟩ := Frame.exists_phase_of_act_eq h
    exact τ'.act_phase_mul r θ w
  let E₀ : W → (P₁ × P₂) × Frame H → P' := fun w r => τ'.act (Φ r.1.1 r.1.2 w) (u r.2)
  have hE₀ : ∀ w q r, (D.setoid τ₁ τ₂) q r → E₀ w q = E₀ w r := by
    rintro w ⟨⟨p, q⟩, ψ⟩ ⟨⟨p', q'⟩, ψ'⟩ ⟨a, b, h₁, h₂⟩
    dsimp only at h₁ h₂
    obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 h₁
    subst h₂
    refine (hact' _ ?_).trans ((τ'.act_mul _ _ _).symm.trans
      (congrArg (fun r => τ'.act r (u ψ')) (hact p q w a b).symm))
    rw [hu, ← Frame.act_mul, ← Frame.one_conj]
    conv_lhs => rw [← hu ψ']
    rfl
  let E : D.Frames τ₁ τ₂ × W → P' := fun x =>
    Quotient.lift (s := D.setoid τ₁ τ₂) (E₀ x.2) (hE₀ x.2) x.1
  have hE : ∀ p q ψ w, E (D.triple τ₁ τ₂ p q ψ, w) = τ'.act (Φ p q w) (u ψ) := fun _ _ _ _ => rfl
  have hc : Continuous E := by
    refine (((D.isOpenQuotientMap_triple τ₁ τ₂).prodMap IsOpenQuotientMap.id).continuous_comp_iff).1
      (continuous_iff_continuousAt.2 fun r => ?_)
    obtain ⟨O, hO, hrO, -, v, hv, hv'⟩ := Frame.exists_lift_near (H := H)
      (f := fun r : ((P₁ × P₂) × Frame H) × W => r.1.2) (x₀ := r) isOpen_univ
      (continuous_snd.comp continuous_fst).continuousOn trivial
    refine ((τ'.continuousOn_act_of_strong hv (f := fun r => Φ r.1.1.1 r.1.1.2 r.2)
      (hΦ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).continuousOn).congr
        fun x hx => ?_).continuousAt (hO.mem_nhds hrO)
    exact hact' _ ((hu _).trans (hv' x hx).symm)
  refine ⟨E, ⟨hc, fun x => ?_, fun x v => ?_, fun g x => ?_⟩, fun p q w => ?_⟩
  · obtain ⟨r, w⟩ := x
    obtain ⟨p, q, ψ, rfl⟩ := D.exists_triple_eq τ₁ τ₂ r
    rw [hE, τ'.proj_act, hproj]
    rfl
  · obtain ⟨r, w⟩ := x
    obtain ⟨p, q, ψ, rfl⟩ := D.exists_triple_eq τ₁ τ₂ r
    show τ'.act (Φ p q w) (u (ψ.act v)) = τ'.act (τ'.act (Φ p q w) (u ψ)) v
    rw [τ'.act_mul]
    exact hact' _ (by rw [hu, ← Frame.act_mul, hu])
  · obtain ⟨r, w⟩ := x
    obtain ⟨p, q, ψ, rfl⟩ := D.exists_triple_eq τ₁ τ₂ r
    show τ'.act (Φ (g • p) (g • q) (g • w)) (u ψ) = g • τ'.act (Φ p q w) (u ψ)
    rw [hsmul, τ'.smul_act]
  · rw [hE]
    exact (hact' _ ((hu _).trans (Frame.act_one _).symm)).trans (τ'.act_one _)

end UnitaryProduct

namespace EquivariantMap

variable {G A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [SMul G A]
  [SMul G B] [SMul G C] (f : EquivariantMap G (A × B) C) (W : Type*) [TopologicalSpace W] [SMul G W]

/-- A map of a product, times a space whose points belong to the first factor. -/
def prodLeft : EquivariantMap G ((A × W) × B) (C × W) :=
  ⟨⟨fun q => (f.1 (q.1.1, q.2), q.1.2), by fun_prop⟩, fun g q => Prod.ext (f.2 g (q.1.1, q.2)) rfl⟩

/-- A map of a product, times a space whose points belong to the second factor. -/
def prodRight : EquivariantMap G (A × (B × W)) (C × W) :=
  ⟨⟨fun q => (f.1 (q.1, q.2.1), q.2.2), by fun_prop⟩, fun g q => Prod.ext (f.2 g (q.1, q.2.1)) rfl⟩

variable {f}

/-- It is a homeomorphism if the map is. -/
theorem isHomeomorph_prodLeft (hf : IsHomeomorph f.1) : IsHomeomorph (f.prodLeft W).1 :=
  (hf.homeomorph.prodCongr (Homeomorph.refl W)).isHomeomorph.comp
    (isHomeomorph_swapRight (G := G) (A := A) (B := W) (C := B))

/-- It is a homeomorphism if the map is. -/
theorem isHomeomorph_prodRight (hf : IsHomeomorph f.1) : IsHomeomorph (f.prodRight W).1 :=
  (hf.homeomorph.prodCongr (Homeomorph.refl W)).isHomeomorph.comp
    (Homeomorph.prodAssoc A B W).symm.isHomeomorph

end EquivariantMap

namespace CompactOperatorBundle.Pairing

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
  (μ : Pairing τ₁ τ₂ τ f) (W : Type*) [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]

/-- A pairing on the product with a space, whose points belong to the first factor. -/
def prodLeft : Pairing (τ₁.prodSpace W) τ₂ (τ.prodSpace W) (f.prodLeft W) where
  tensor := μ.tensor
  inner_tensor := μ.inner_tensor
  dense_tensor := μ.dense_tensor
  left := μ.left
  left_tensor := μ.left_tensor
  right := μ.right
  right_tensor := μ.right_tensor
  frame p q := (μ.frame p.1 q, p.2)
  continuous_frame := (μ.continuous_frame.comp
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst)
  proj_frame p q := Prod.ext (μ.proj_frame p.1 q) rfl
  frame_smul g p q := Prod.ext (μ.frame_smul g p.1 q) rfl
  frame_act_left p q u := by
    obtain ⟨w, hw, e⟩ := μ.frame_act_left p.1 q u
    exact ⟨w, hw, Prod.ext e rfl⟩
  frame_act_right p q v := by
    obtain ⟨w, hw, e⟩ := μ.frame_act_right p.1 q v
    exact ⟨w, hw, Prod.ext e rfl⟩

/-- A pairing on the product with a space, whose points belong to the second factor. -/
def prodRight : Pairing τ₁ (τ₂.prodSpace W) (τ.prodSpace W) (f.prodRight W) where
  tensor := μ.tensor
  inner_tensor := μ.inner_tensor
  dense_tensor := μ.dense_tensor
  left := μ.left
  left_tensor := μ.left_tensor
  right := μ.right
  right_tensor := μ.right_tensor
  frame p q := (μ.frame p q.1, q.2)
  continuous_frame := (μ.continuous_frame.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)
  proj_frame p q := Prod.ext (μ.proj_frame p q.1) rfl
  frame_smul g p q := Prod.ext (μ.frame_smul g p q.1) rfl
  frame_act_left p q u := by
    obtain ⟨w, hw, e⟩ := μ.frame_act_left p q.1 u
    exact ⟨w, hw, Prod.ext e rfl⟩
  frame_act_right p q v := by
    obtain ⟨w, hw, e⟩ := μ.frame_act_right p q.1 v
    exact ⟨w, hw, Prod.ext e rfl⟩

variable {μ W}

/-- **An untwisted factor moves through a product.** -/
theorem IsProduct.prodLeft {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action}
    {z : equivariantK0 τ.action} {u : equivariantK0 (trivialTwisting G W ℂ).action}
    (h : μ.IsProduct x y z)
    {a : equivariantK0 (τ₁.prodSpace W).action} {b : equivariantK0 (τ.prodSpace W).action}
    (ha : (τ₁.prodPairing W).IsProduct x u a) (hb : (τ.prodPairing W).IsProduct z u b) :
    (μ.prodLeft W).IsProduct a y b := by
  have hf₂ := EquivariantMap.isHomeomorph_prodRight W h.isHomeomorph
  obtain ⟨c, hc⟩ := ((τ₂.prodPairing W).existsUnique_isProduct IsHomeomorph.id
    h.augmentation_right ha.augmentation_right).exists
  obtain ⟨b', hb'⟩ := ((μ.prodLeft W).existsUnique_isProduct
    (EquivariantMap.isHomeomorph_prodLeft W h.isHomeomorph) ha.augmentation_product
    h.augmentation_right).exists
  have h₁ : (μ.prodRight W).IsProduct x c b := h.assoc
    ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => (AlgHom.commutes μ.right _).symm⟩
    hf₂ hc hb
  let sw : EquivariantMap G (W × X₂) (X₂ × W) := ⟨⟨Prod.swap, continuous_swap⟩, fun _ _ => rfl⟩
  have hc' : ((τ₂.prodPairing W).exchange (f' := sw) fun _ _ => rfl).IsProduct u y c :=
    hc.comm (fun _ _ => rfl) rfl rfl
  have h₂ : (μ.prodRight W).IsProduct x c b' := ha.assoc
    ⟨fun _ _ _ => rfl, fun _ => rfl,
      fun _ => (AlgHom.commutes μ.left _).trans (AlgHom.commutes μ.right _).symm, fun _ => rfl⟩
    hf₂ hc' hb'
  rwa [h₁.unique h₂]

end CompactOperatorBundle.Pairing

namespace CompactOperatorBundle.PointFrames

section mul

variable {G W Z H H₀ H' P Q₀ Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
  [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀] [Nontrivial H₀]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q₀] [MulAction G Q₀]
  [TopologicalSpace Q] [MulAction G Q] {τ : CompactOperatorBundle G Z H P}
  {σ₀ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H₀ Q₀}
  {σ : CompactOperatorBundle G Z H' Q} {J : EquivariantMap G W Z}

/-- **Frames of a point times a twisting of a point.** -/
theorem exists_mul (D : τ.PointFrames J) (hJ : IsOpenEmbedding J.1) {c₀ : equivariantK0 σ₀.action}
    (hc₀ : σ₀.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c₀)
    (ν : Pairing τ σ₀ σ EquivariantMap.fst) :
    ∃ D' : σ.PointFrames J, ∀ {u x c}, u ∈ (trivialTwisting G W ℂ).twistedK → D.IsPush hJ u x →
      ν.IsProduct x c₀ c → D'.IsPush hJ u c := by
  obtain ⟨θ, hθ, hphase, hstrong⟩ := exists_tensorUnitary ν.inner_tensor ν.dense_tensor
  let U : UnitaryProduct H H₀ H' := ⟨θ, hphase, hstrong⟩
  have hU : ∀ u v, (U.hom (u, v) : H' →L[ℂ] H') =
      ν.left (u : H →L[ℂ] H) * ν.right (v : H₀ →L[ℂ] H₀) := fun u v => ν.ext_of_tensor fun x y => by
    rw [mul_apply_eq_comp, ν.right_tensor, ν.left_tensor]
    exact hθ u v x y
  let e : WithTrivialAction G PUnit.{1} × WithTrivialAction G PUnit.{1} ≃ₜ
      WithTrivialAction G PUnit.{1} := Homeomorph.prodUnique _ _
  let κ := U.twisting D.twisting σ₀ e fun _ _ => rfl
  let μ : Pairing D.twisting σ₀ κ EquivariantMap.fst :=
    { tensor := ν.tensor
      inner_tensor := ν.inner_tensor
      dense_tensor := ν.dense_tensor
      left := ν.left
      left_tensor := ν.left_tensor
      right := ν.right
      right_tensor := ν.right_tensor
      frame := fun p q => U.triple D.twisting σ₀ p q Frame.one
      continuous_frame := continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
      proj_frame := fun p q => rfl
      frame_smul := fun g p q => rfl
      frame_act_left := fun p q u =>
        ⟨U.hom (u, 1), by rw [hU, Submonoid.coe_one, map_one, mul_one], by
          have h := U.triple_act D.twisting σ₀ p q u 1 Frame.one
          rw [σ₀.act_one, Frame.one_conj] at h
          exact h⟩
      frame_act_right := fun p q v =>
        ⟨U.hom (1, v), by rw [hU, Submonoid.coe_one, map_one, one_mul], by
          have h := U.triple_act D.twisting σ₀ p q 1 v Frame.one
          rw [D.twisting.act_one, Frame.one_conj] at h
          exact h⟩ }
  have hf : IsHomeomorph (EquivariantMap.fst : EquivariantMap G (WithTrivialAction G PUnit.{1} ×
      WithTrivialAction G PUnit.{1}) (WithTrivialAction G PUnit.{1})).1 := e.isHomeomorph
  obtain ⟨c₁, hc₁, hr₁⟩ := μ.exists_isProduct_isSplitRepresentationClass hf
    (U := (1 : G →* Matrix (Fin (1 * 1)) (Fin (1 * 1)) ℂ)) (fun g => by
      rw [MonoidHom.one_apply, Matrix.one_kronecker_one, Matrix.reindex_apply,
        Matrix.submatrix_one_equiv])
    D.isSplitRepresentationClass hc₀
  obtain ⟨E, hE, hEv⟩ := U.exists_isBundleMap D.twisting σ₀ σ (e := e) (fun _ _ => rfl)
    (j := fun q : WithTrivialAction G PUnit.{1} × W => J.1 q.2)
    (Φ := fun p q w => ν.frame (D.frame (p, w)) q)
    (ν.continuous_frame.comp ((D.isBundleMap.continuous_map.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst)))
    (fun p q w => (ν.proj_frame _ _).trans (D.isBundleMap.proj_map (p, w)))
    (fun p q w u v => by
      obtain ⟨s, hs, h⟩ := ν.exists_frame_act (D.frame (p, w)) q u v
      exact (congrArg (fun r => ν.frame r (σ₀.act q v)) (D.isBundleMap.map_act (p, w) u)).trans
        (h.trans (congrArg _ (Subtype.ext (hs.trans (hU u v).symm)))))
    fun g p q w => (congrArg (fun r => ν.frame r (g • q)) (D.isBundleMap.map_smul g (p, w))).trans
      (ν.frame_smul g _ q)
  refine ⟨⟨_, κ, c₁, hr₁, E, hE⟩, fun {u x c} hu hx hc => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hx
  obtain ⟨w', hw'⟩ := ((κ.prodPairing W).existsUnique_isProduct IsHomeomorph.id
    hr₁.augmentation_eq_zero hu).exists
  have hid : IsBundleMap σ₀ σ₀ id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h := Pairing.IsProduct.push (μ := μ.prodLeft W) (μ' := ν) D.isBundleMap hid hE
    (hJ.comp (Homeomorph.uniqueProd _ W).isOpenEmbedding) IsOpenEmbedding.id
    (hJ.comp (Homeomorph.uniqueProd _ W).isOpenEmbedding) rfl rfl (fun p q => (hEv p.1 q p.2).symm)
    hc.isHomeomorph (fun _ => rfl) (hc₁.prodLeft hw hw')
  have hc₀' : hid.push IsOpenEmbedding.id c₀ = c₀ := hid.push_eq_self _ (fun _ => rfl) c₀
  rw [hc₀'] at h
  exact ⟨w', hw', h.unique hc⟩

end mul

section prod

variable {G W V Y Z H P Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace W] [T2Space W] [MulAction G W] [ContinuousSMul G W]
  [TopologicalSpace V] [T2Space V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {τ : CompactOperatorBundle G Z H P} {σ : CompactOperatorBundle G Y H Q} {J : EquivariantMap G W Y}
  {j : EquivariantMap G (Y × V) Z} {E : Q × V → P}

/-- **Frames of a point times a space.** -/
theorem exists_prodSpace (D : σ.PointFrames J) (hJ : IsOpenEmbedding J.1)
    (hE : IsBundleMap (σ.prodSpace V) τ j.1 E) (hj : IsOpenEmbedding j.1) :
    ∃ D' : τ.PointFrames (j.compMap (J.prodMap ⟨ContinuousMap.id V, fun _ _ => rfl⟩)),
      ∀ {u t s c w}, D.IsPush hJ u c → (trivialPairing G W V).IsProduct u t s →
        (σ.prodPairing V).IsProduct c t w →
          D'.IsPush (hj.comp (hJ.prodMap IsOpenEmbedding.id)) s (hE.push hj w) := by
  let e : (WithTrivialAction G PUnit.{1} × W) × V → WithTrivialAction G PUnit.{1} × (W × V) :=
    fun q => (q.1.1, (q.1.2, q.2))
  have he : IsHomeomorph e := (Homeomorph.prodAssoc _ _ _).isHomeomorph
  have hb : IsBundleMap ((D.twisting.prodSpace W).prodSpace V) (D.twisting.prodSpace (W × V)) e
      fun q => (q.1.1, (q.1.2, q.2)) :=
    ⟨by fun_prop, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hD : IsBundleMap ((D.twisting.prodSpace W).prodSpace V) (σ.prodSpace V)
      (Prod.map (fun q => J.1 q.2) id) (Prod.map D.frame id) :=
    D.isBundleMap.prodMap continuous_id fun _ _ => rfl
  have hF : IsBundleMap (D.twisting.prodSpace (W × V)) τ (fun q => j.1 (J.1 q.2.1, q.2.2))
      fun q => E (D.frame (q.1, q.2.1), q.2.2) :=
    { continuous_map := hE.continuous_map.comp ((D.isBundleMap.continuous_map.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))
      proj_map := fun q => (hE.proj_map _).trans
        (congrArg (fun y => j.1 (y, q.2.2)) (D.isBundleMap.proj_map (q.1, q.2.1)))
      map_act := fun q u => (congrArg (fun r => E (r, q.2.2))
        (D.isBundleMap.map_act (q.1, q.2.1) u)).trans (hE.map_act (D.frame (q.1, q.2.1), q.2.2) u)
      map_smul := fun g q => (congrArg (fun r => E (r, g • q.2.2))
        (D.isBundleMap.map_smul g (q.1, q.2.1))).trans
          (hE.map_smul g (D.frame (q.1, q.2.1), q.2.2)) }
  refine ⟨⟨_, D.twisting, D.unit, D.isSplitRepresentationClass, _, hF⟩,
    fun {u t s c w} hc hs hw => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hc
  have hJ' := hJ.comp (Homeomorph.uniqueProd (WithTrivialAction G PUnit.{1}) W).isOpenEmbedding
  obtain ⟨z, hz⟩ := (((D.twisting.prodSpace W).prodPairing V).existsUnique_isProduct IsHomeomorph.id
    ha.augmentation_product hw.augmentation_right).exists
  have hz' := hz.mapTarget hb (f' := EquivariantMap.prodAssoc G _ W V) (fun _ => rfl)
    he.isOpenEmbedding he
  refine ⟨hb.push he.isOpenEmbedding z, ha.assoc ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl,
    fun T => (congrArg (algebraMap ℂ (H →L[ℂ] H)) (AlgHom.commutes scalarOf (scalarOf T))).symm⟩
    IsHomeomorph.id hs hz', ?_⟩
  have hid : IsBundleMap (trivialTwisting G V ℂ) (trivialTwisting G V ℂ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h := hz.push (μ' := σ.prodPairing V) D.isBundleMap hid hD hJ' IsOpenEmbedding.id
    (hJ'.prodMap IsOpenEmbedding.id) rfl rfl (fun _ _ => rfl) IsHomeomorph.id fun _ => rfl
  rw [hid.push_eq_self _ fun _ => rfl] at h
  rw [← h.unique hw]
  refine (hF.push_push _ hb he.isOpenEmbedding z).trans (Eq.trans ?_
    (hE.push_push hj hD (hJ'.prodMap IsOpenEmbedding.id) z).symm)
  exact IsBundleMap.push_congr _ _ _ _ (fun _ => rfl) z

end prod

end CompactOperatorBundle.PointFrames

end KTheory
