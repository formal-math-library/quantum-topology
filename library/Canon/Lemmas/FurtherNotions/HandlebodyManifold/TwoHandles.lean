/-
2-handles can be attached to a 4-manifold with boundary.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.OpensExtend
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.OpenHandle
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Stages
import Mathlib.Analysis.Normed.Module.Connected

/-!
# 2-handles can be attached

The manifold without the attaching circles and the open handles are glued along the half tubes
without their cores, which are the open handles without their cocores.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_isTwoHandleAttachment`: 2-handles can be attached to an
  oriented 4-manifold along every family of half tubes, and the result is oriented.
-/

open Set Function Filter Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The open handle without its cocore. -/
def punctured : Opens openHandle :=
  ⟨{p | p.1.1 ≠ 0}, isOpen_ne_fun continuous_subtype_val.fst continuous_const⟩

/-- The open handle without its cocore is connected. -/
theorem isPreconnected_punctured : IsPreconnected (punctured : Set openHandle) := by
  have h : Subtype.val '' (punctured : Set openHandle) =
      ({0}ᶜ : Set ℂ) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext p
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp, mem_closedBall_zero_iff.2 p.2⟩
    · intro hp
      exact ⟨⟨p, mem_closedBall_zero_iff.1 hp.2⟩, hp.1, rfl⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image, h]
  exact (isConnected_compl_singleton_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num) 0).isPreconnected.prod isPreconnected_closedBall

variable {B : Type} [TopologicalSpace B] [T2Space B] [ChartedSpace (EuclideanHalfSpace 4) B]

section One

variable {T : Fin 1 → Circle × EuclideanHalfSpace 3 → B}

/-- The manifold without the attaching circle. -/
def exterior (hT : IsHalfTubeFamily T) : Opens B :=
  ⟨(attachingCircles T)ᶜ, hT.isClosed_attachingCircles.isOpen_compl⟩

/-- The open handle is glued to the manifold without the attaching circle along the half tube. -/
theorem exists_gluing (hT : IsHalfTubeFamily T) :
    ∃ D : Manifold.OpenGluing openHandle (exterior hT), D.U = punctured ∧
      (D.V : Set (exterior hT)) = D.σ '' punctured ∧
      (∀ p ∈ punctured, (D.σ p : B) = T 0 (toTube p)) ∧
      (∀ p ∈ punctured, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ D.σ p) ∧ D.IsSmooth (𝓡∂ 4) ∞ := by
  classical
  let ρ : ℂ → ℝ := fun a => if a = 0 then 1 else ‖a‖
  have hρ : ∀ a, ρ a ≠ 0 := fun a => by
    by_cases h : a = 0
    · simp [ρ, h]
    · simp [ρ, h]
  let σ : openHandle → exterior hT := fun p =>
    ⟨T 0 (Complex.circleArg p.1.1, bowl (ρ p.1.1) p.1.2),
      hT.apply_mem_attachingCircles_iff.not.2 (bowl_ne_zero (hρ _) _)⟩
  have hσ : ∀ p ∈ punctured, (σ p : B) = T 0 (toTube p) := fun p hp => by
    show T 0 (Complex.circleArg p.1.1, bowl (ρ p.1.1) p.1.2) = _
    rw [show ρ p.1.1 = ‖p.1.1‖ from if_neg hp]
    rfl
  have hinj : InjOn σ punctured := fun p hp q hq e => by
    have h1 := congrArg Subtype.val e
    rw [hσ p hp, hσ q hq] at h1
    rw [← ofTube_toTube hp, ← ofTube_toTube hq, (hT.injective _ _ _ _ h1).2]
  have hloc : ∀ p ∈ punctured, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ σ p := fun p hp => by
    have h1 : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (Subtype.val ∘ σ) p :=
      Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((isLocalDiffeomorphAt_toTube hp).comp (𝓡∂ 4) B (hT.isLocalDiffeomorph 0 _))
        (by filter_upwards [punctured.isOpen.mem_nhds hp] with q hq using (hσ q hq).symm)
    exact IsLocalDiffeomorphAt.of_comp_left
      (IsInducing.subtypeVal.continuousAt_iff.2 h1.contMDiffAt.continuousAt)
      (Manifold.isLocalDiffeomorph_subtype_val _ _) h1
  obtain ⟨D, hU, hV, hDσ, hD⟩ :=
    Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt punctured σ hinj hloc
  exact ⟨D, hU, by rw [hDσ, hV], by rwa [hDσ], by rwa [hDσ], hD⟩

variable [IsManifold (𝓡∂ 4) ∞ B] [IsManifold (𝓡∂ 4) 1 B]

/-- One 2-handle can be attached. -/
theorem exists_isTwoHandleAttachment_one (hT : IsHalfTubeFamily T)
    (o : Manifold.Orientation (𝓡∂ 4) B) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 4) X)
      (_ : IsManifold (𝓡∂ 4) ∞ X) (_ : IsManifold (𝓡∂ 4) 1 X) (_ : T2Space X)
      (oX : Manifold.Orientation (𝓡∂ 4) X) (f : B → X)
      (h : Fin 1 → ℂ × Kirby.UnknotZeroTrace.Disc → X),
      IsTwoHandleAttachment T f h ∧ ∀ x ∉ attachingCircles T, o.PreservesAt oX f x := by
  classical
  obtain ⟨D, hU, hV, hσ, hloc, hD⟩ := exists_gluing hT
  have : IsManifold (𝓡∂ 4) ∞ D.Space := Manifold.OpenGluing.isManifold hD
  have : IsManifold (𝓡∂ 4) 1 D.Space := IsManifold.of_le (n := ∞) (by simp)
  have : T2Space D.Space := by
    refine D.t2Space fun p y hp hy => ?_
    let K : Set B := T 0 '' (univ ×ˢ {w | ‖w.1‖ ≤ 1})
    have hK : IsClosed K := by
      refine IsCompact.isClosed (IsCompact.image ?_ (hT.isLocalDiffeomorph 0).contMDiff.continuous)
      refine isCompact_univ.prod ?_
      convert (𝓡∂ 3).isClosedEmbedding.isCompact_preimage
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) using 1
      ext w
      exact mem_closedBall_zero_iff.symm
    have hyT : ∀ q, T 0 q ≠ y := by
      rintro q e
      have hq : q.2.1 ≠ 0 := fun h0 => y.2 (e ▸ hT.apply_mem_attachingCircles_iff.2 h0)
      have hm : ofTube q ∈ punctured :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hq)) q.1.coe_ne_zero
      refine hy (hV.ge ⟨ofTube q, hm, Subtype.ext ?_⟩)
      rw [hσ _ hm, toTube_ofTube hq, e]
    refine ⟨{q | ‖q.1.1‖ < 1}, Subtype.val ⁻¹' Kᶜ,
      isOpen_lt continuous_subtype_val.fst.norm continuous_const,
      hK.isOpen_compl.preimage continuous_subtype_val, ?_, ?_, fun q hq hqU h => ?_⟩
    · have h0 : p.1.1 = 0 := by
        by_contra h
        exact hp (hU ▸ h)
      simp [h0]
    · rintro ⟨q, -, e⟩
      exact hyT q e
    · rw [hU] at hqU
      refine h ⟨toTube q, ⟨mem_univ _, ?_⟩, (hσ q hqU).symm⟩
      show ‖(bowl ‖q.1.1‖ q.1.2).1‖ ≤ 1
      rw [norm_bowl, abs_norm]
      exact (show ‖q.1.1‖ < 1 from hq).le
  have hD1 : D.IsSmooth (𝓡∂ 4) 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
  obtain ⟨oH, hoH⟩ : ∃ oH : Manifold.Orientation (𝓡∂ 4) openHandle,
      ∀ p ∈ D.U, oH.PreservesAt (o.restrictOpens (exterior hT)) D.σ p := by
    let V := ℂ × EuclideanSpace ℝ (Fin 2)
    obtain ⟨oH, -, -⟩ := Manifold.Orientation.existsUnique_preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, V) (Module.finBasis ℝ V).orientation)
      ((Manifold.DomainChart.contMDiff_val (I := 𝓡∂ 4) exists_chart_openHandle).of_le (by simp))
      (Manifold.DomainChart.bijective_mfderiv_val exists_chart_openHandle (by simp))
    rw [hU]
    rcases oH.forall_preservesAt_or_forall_neg (o.restrictOpens (exterior hT)) (n := ∞) (by simp)
      isPreconnected_punctured hloc with h | h
    · exact ⟨oH, h⟩
    · exact ⟨-oH, fun p hp => (h p hp).of_neg_right⟩
  obtain ⟨oX, -, hoX⟩ := Manifold.OpenGluing.exists_orientation hD1 oH _ hoH
  let f : B → D.Space := fun b => if hb : b ∈ exterior hT then D.inr ⟨b, hb⟩ else
    D.inl (Classical.arbitrary _)
  have hf : ∀ b : exterior hT, f b = D.inr b := fun b => dif_pos b.2
  refine ⟨D.Space, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oX, f,
    fun _ p => D.inl (handleDiffeomorph p), ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun i p => ?_,
      fun i u r v hr => ?_, fun i j v w e => ?_, ?_⟩, fun x hx => ?_⟩
  · refine Manifold.isLocalDiffeomorphAt_of_comp_right (w := (⟨x, hx⟩ : exterior hT))
      (Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ 4) _ _) ?_
    rw [show f ∘ Subtype.val = D.inr from funext hf]
    exact Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD _
  · have h1 : D.inr (⟨x, hx⟩ : exterior hT) = D.inr ⟨y, hy⟩ := by rw [← hf, ← hf, e]
    exact congrArg Subtype.val (D.inr_injective h1)
  · exact (handleDiffeomorph.isLocalDiffeomorph p).comp (𝓡∂ 4) D.Space
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD _)
  · have hm : handleDiffeomorph ((r : ℂ) * u, v) ∈ punctured :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') u.coe_ne_zero
    have h1 : toTube (handleDiffeomorph ((r : ℂ) * u, v)) = (u, bowl r v.val) := by
      refine Prod.ext (Complex.circleArg_ofReal_mul_coe hr u) ?_
      show bowl ‖(r : ℂ) * u‖ v.val = _
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    rw [Subsingleton.elim i 0, ← h1, ← hσ _ hm, hf, D.inr_σ (hU ▸ hm)]
  · have h1 := handleDiffeomorph.injective (D.inl_injective e)
    exact ⟨Subsingleton.elim _ _, congrArg Prod.snd h1⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨p | y, rfl⟩ := D.surjective_proj x
      · by_cases hp : p ∈ punctured
        · refine (hx ⟨D.σ p, (D.σ p).2, ?_⟩).elim
          rw [hf, D.inr_σ (hU ▸ hp)]
          rfl
        · obtain ⟨⟨a, v⟩, rfl⟩ := handleDiffeomorph.surjective p
          have ha : a = 0 := by
            by_contra h
            exact hp h
          exact ⟨0, v, by rw [ha]; rfl⟩
      · exact (hx ⟨y, y.2, hf y⟩).elim
    · rintro ⟨i, v, rfl⟩ ⟨y, hy, e⟩
      have h1 : D.inl (handleDiffeomorph (0, v)) = D.inr (⟨y, hy⟩ : exterior hT) := by
        rw [← hf, ← e]
      have h2 := (D.inl_eq_inr_iff.1 h1).1
      rw [hU] at h2
      exact h2 rfl
  · exact Manifold.Orientation.preservesAt_of_eq_on_opens (o.restrictOpens_preserves _) hoX
      (Manifold.OpenGluing.contMDiff_inr hD1) hf ⟨x, hx⟩

end One

/-- **2-handles can be attached** to an oriented 4-manifold along every family of half tubes, and
the result is an oriented 4-manifold. -/
theorem exists_isTwoHandleAttachment [IsManifold (𝓡∂ 4) ∞ B] [IsManifold (𝓡∂ 4) 1 B]
    (o : Manifold.Orientation (𝓡∂ 4) B) {n : ℕ} {T : Fin n → Circle × EuclideanHalfSpace 3 → B}
    (hT : IsHalfTubeFamily T) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 4) X)
      (_ : IsManifold (𝓡∂ 4) ∞ X) (_ : IsManifold (𝓡∂ 4) 1 X) (_ : T2Space X)
      (oX : Manifold.Orientation (𝓡∂ 4) X) (f : B → X)
      (h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X),
      IsTwoHandleAttachment T f h ∧ ∀ x ∉ attachingCircles T, o.PreservesAt oX f x := by
  induction n with
  | zero =>
    have hT : attachingCircles T = ∅ := eq_empty_of_forall_notMem fun x ⟨i, _⟩ => i.elim0
    refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o, id,
      fun i => i.elim0, ⟨fun x _ => (Diffeomorph.refl (𝓡∂ 4) B ∞).isLocalDiffeomorph x,
        injective_id.injOn, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩,
      fun x _ => Manifold.Orientation.preservesAt_id o x⟩
    rw [hT, image_id, compl_compl]
    exact (eq_empty_of_forall_notMem fun x hx => hx.elim fun i _ => i.elim0).symm
  | succ n ih =>
    obtain ⟨T, S, rfl⟩ : ∃ (T₁ : Fin n → _) (S : Fin 1 → _), T = Fin.append T₁ S :=
      ⟨fun i => T i.castSucc, fun _ => T (Fin.last n), funext fun i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · exact (Fin.append_right (fun i : Fin n => T i.castSucc) (fun _ => T (Fin.last n)) 0).symm
        · exact (Fin.append_left (fun i : Fin n => T i.castSucc) (fun _ => T (Fin.last n)) i).symm⟩
    obtain ⟨X, _, _, _, _, _, oX, f, h, hX, hoX⟩ := ih hT.left
    obtain ⟨Y, _, _, _, _, _, oY, g, k, hY, hoY⟩ :=
      exists_isTwoHandleAttachment_one (hX.isHalfTubeFamily_comp hT) oX
    refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oY, g ∘ f,
      _, hX.append hT hY, fun x hx => ?_⟩
    rw [attachingCircles_fin_append, mem_union, not_or] at hx
    have hfx : f x ∉ attachingCircles fun j => f ∘ S j := by
      rintro ⟨j, u, e⟩
      exact hx.2 ⟨j, u, hX.injOn (hT.notMem_attachingCircles j _) hx.1 e⟩
    exact (hoY _ hfx).comp (hoX x hx.1)
      ((hY.isLocalDiffeomorphAt _ hfx).contMDiffAt.mdifferentiableAt (by simp))
      ((hX.isLocalDiffeomorphAt x hx.1).contMDiffAt.mdifferentiableAt (by simp))

end FurtherNotions.RelativeHandlebody

end
