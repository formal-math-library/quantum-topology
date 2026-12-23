import Canon.Lemmas.HigherFusion.Ribbon.Bundles.ChainLifts
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.IsoOperations
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Transport
import Canon.Lemmas.HigherFusion.Ribbon.Framings.MatrixExtension
import Canon.Lemmas.HigherFusion.Ribbon.Framings.PathExtension

/-!
# Frames along chains of isomorphisms

Frames of the first bundle of a chain of isomorphisms give frames of the others, up to paths of
matrices to the identity, which become the homotopies of frames of the isomorphisms.  These paths,
and frames that belong to them, extend from a closed set of parameters.

## Main definitions

* `HigherFusion.WalledBundle.Chain.IsTransport`: the matrices of such frames and paths.

## Main results

* `HigherFusion.WalledBundle.Chain.IsTransport.exists_tangentLift`: they give a lift of the tangent
  functor along the chain.
* `HigherFusion.WalledBundle.Chain.IsTransport.exists_extension`
-/

open CategoryTheory Set
open scoped Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube IsSmooth)
open Region (face lower)

variable {P : ParameterSpace} {n q : ℕ}

/-- The bundle of framed manifolds given by a lift of the tangent functor. -/
abbrev WalledBundle.TangentLift.framed {B : WalledBundle P n} (τ : B.TangentLift) :
    ConstructibleBundle P n :=
  ConstructibleBundle.equivTangentLift.symm ⟨B, τ⟩

namespace WalledBundle.Chain

variable (c : Chain P q n) (A : Set P.Point)
  (J : ∀ (a : Fin (q + 1)) (j : Fin (n + 1)), (P.prod (cube j)).Points ((c.bundle a).unzip j).dim →
    unitInterval → Matrix (Fin 3) (Fin 3) ℝ)
  (M : ∀ (a : Fin (q + 1)) (j : Fin (n + 1)), (P.prod (cube j)).Points ((c.bundle a).unzip j).dim →
    Matrix (Fin 3) (Fin ((c.bundle a).unzip j).dim) ℝ)

/-- Over the set `A` of parameters the matrices `J` are paths to the identity, and the matrices `M`
are those of the first bundle along the isomorphisms to it, changed by the matrices `J` at time
zero. -/
structure IsTransport : Prop where
  continuousOn : ∀ (a : Fin (q + 1)) (j : Fin (n + 1)), ContinuousOn
    (fun z : (P.prod (cube j)).Points ((c.bundle a).unzip j).dim × unitInterval => J a j z.1 z.2)
    ({w ∈ ((c.bundle a).unzip j).space | w.2.1 ∈ A} ×ˢ univ)
  det_pos : ∀ a j, ∀ w ∈ ((c.bundle a).unzip j).space, w.2.1 ∈ A → ∀ t, 0 < (J a j w t).det
  apply_one : ∀ a j, ∀ w ∈ ((c.bundle a).unzip j).space, w.2.1 ∈ A → J a j w 1 = 1
  apply_zero : ∀ j, ∀ w ∈ ((c.bundle 0).unzip j).space, w.2.1 ∈ A → J 0 j w = 1
  continuousOn_frame : ∀ a j, ContinuousOn (M a j) {w ∈ ((c.bundle a).unzip j).space | w.2.1 ∈ A}
  frame_eq : ∀ a j, ∀ x ∈ ((c.bundle a).unzip j).tangents, x.1.2.1 ∈ A →
    ∀ L : (Fin ((c.bundle a).unzip j).dim → ℝ) →L[ℝ] (Fin ((c.bundle 0).unzip j).dim → ℝ),
      HasFDerivWithinAt (fun y => c.iso a 0 j (y, x.1.2)) L
        {y | (y, x.1.2) ∈ ((c.bundle a).unzip j).space} x.1.1 →
          M 0 j (c.iso a 0 j x.1, x.1.2) *ᵥ L x.2 = J a j x.1 0 *ᵥ (M a j x.1 *ᵥ x.2)

variable {c A J M} {τ : (c.bundle 0).TangentLift}

/-- Such frames are frames, and the isomorphisms to the first bundle are framed ones. -/
theorem IsTransport.exists_iso (h : c.IsTransport univ J M)
    (hτ : ∀ j, ∀ w ∈ ((c.bundle 0).unzip j).space, τ.frame j w = M 0 j w) (a : Fin (q + 1))
    (j : Fin (n + 1)) : (((c.bundle a).unzip j).withFrame
        (((c.bundle a).unzip j).space.indicator (M a j))).IsManifold (overCube P j) ∧
    ∃ e : (((c.bundle a).unzip j).withFrame
        (((c.bundle a).unzip j).space.indicator (M a j))).Iso (τ.framed.unzip j) (overCube P j),
      (∀ w ∈ ((c.bundle a).unzip j).space, e.hom w = c.iso a 0 j w ∧ e.homFrame w = J a j w) ∧
        ∀ w ∈ ((c.bundle 0).unzip j).space, e.inv w = c.iso 0 a j w := by
  set W := ((c.bundle a).unzip j).withFrame (((c.bundle a).unzip j).space.indicator (M a j))
  set W' := τ.framed.unzip j
  have hf : W.IsSmoothMap W' (overCube P j) (c.iso a 0 j) :=
    have h := c.isSmoothMap a 0 j
    ⟨fun w hw => h.mapsTo w hw.1 hw.2, h.mapsTo_wall, h.contDiffOn⟩
  have hg : W'.IsSmoothMap W (overCube P j) (c.iso 0 a j) :=
    have h := c.isSmoothMap 0 a j
    ⟨fun w hw => h.mapsTo w hw.1 hw.2, h.mapsTo_wall, h.contDiffOn⟩
  have hgf : ∀ w ∈ W.over (overCube P j), c.iso 0 a j (c.iso a 0 j w, w.2) = w.1 := fun w hw =>
    (c.trans a 0 a j w hw.1).trans (c.refl a j w hw.1)
  have hfg : ∀ w ∈ W'.over (overCube P j), c.iso a 0 j (c.iso 0 a j w, w.2) = w.1 := fun w hw =>
    (c.trans 0 a 0 j w hw.1).trans (c.refl 0 j w hw.1)
  have hM {w : (P.prod (cube j)).Points W.dim} (hw : w ∈ W.space) : W.frame w = M a j w :=
    indicator_of_mem hw _
  have hL {x} (hx : x ∈ ((c.bundle a).unzip j).tangents) {L} (hL : HasFDerivWithinAt
      (fun y => c.iso a 0 j (y, x.1.2)) L {y | (y, x.1.2) ∈ ((c.bundle a).unzip j).space} x.1.1) :
      τ.frame j (c.iso a 0 j x.1, x.1.2) *ᵥ L x.2 = J a j x.1 0 *ᵥ (M a j x.1 *ᵥ x.2) :=
    (congrArg (· *ᵥ L x.2) (hτ j _ (hf.mapsTo x.1 ⟨hx.1, mem_overCube hx.1⟩))).trans
      (h.frame_eq a j x hx trivial L hL)
  have hF : W.IsIsoFrame W' (overCube P j) (c.iso a 0 j) (J a j) := by
    refine ⟨(h.continuousOn a j).mono fun z hz => ⟨⟨hz.1.1, trivial⟩, trivial⟩,
      fun w hw => h.det_pos a j w hw.1 trivial, fun w hw => h.apply_one a j w hw.1 trivial,
      fun w hw => ?_⟩
    obtain ⟨L, hL'⟩ := hf.exists_hasFDerivWithinAt hw
    exact ⟨L, hL', fun v hv => (hL (x := (w, v)) ⟨hw.1, hv⟩ hL').trans
      (congrArg (fun A => J a j w 0 *ᵥ (A *ᵥ v)) (hM hw.1).symm)⟩
  have hs : W.wall ⊆ W.space := ((c.bundle a).isManifold j).subset
  have hs' : W'.wall ⊆ W'.space := ((c.bundle 0).isManifold j).subset
  refine ⟨((c.bundle a).isManifold j).withFrame ⟨((h.continuousOn_frame a j).mono fun w hw =>
    ⟨hw, trivial⟩).congr fun w hw => hM hw, fun w hw => ?_,
      fun w hw => indicator_of_notMem hw _⟩, ?_⟩
  · have hw' : w ∈ W.over (overCube P j) := ⟨hw, mem_overCube hw⟩
    have hz : (c.iso a 0 j w, w.2) ∈ W'.over (overCube P j) := ⟨hf.mapsTo w hw', hw'.2⟩
    obtain ⟨L, hL₁⟩ := hf.exists_hasFDerivWithinAt hw'
    obtain ⟨L', hL'⟩ := hg.exists_hasFDerivWithinAt hz
    intro v hv v' hv' e
    have h₁ := hf.apply_mem_tangent hgf hw' hL₁ hL' hv
    have h₂ := hf.apply_mem_tangent hgf hw' hL₁ hL' hv'
    have e' : M a j w *ᵥ v = M a j w *ᵥ v' := by rwa [← hM hw]
    refine h₁.2.symm.trans ((congrArg L' ((τ.isFraming j).injOn _ hz.1 h₁.1 h₂.1 ?_)).trans h₂.2)
    exact (hL (x := (w, v)) ⟨hw, hv⟩ hL₁).trans ((congrArg (J a j w 0 *ᵥ ·) e').trans
      (hL (x := (w, v')) ⟨hw, hv'⟩ hL₁).symm)
  · obtain ⟨e, he, he'⟩ := hF.exists_iso hf hg hgf hfg hs hs'
    exact ⟨e, fun w hw => he w ⟨hw, mem_overCube hw⟩, fun w hw => he' w ⟨hw, mem_overCube hw⟩⟩

/-- A chain of framed bundles over the chain `c` is given by a lift of the tangent functor. -/
theorem exists_equivTangentLift_symm_eq {y : ConstructibleBundle.Chain P q n} (hy : y.shape = c) :
    ∃ σ : c.TangentLift, ConstructibleBundle.Chain.equivTangentLift.symm ⟨c, σ⟩ = y := by
  subst hy
  exact ⟨(ConstructibleBundle.Chain.equivTangentLift y).2, rfl⟩

/-- The matrices of equal chains are equal. -/
theorem heq_of_framed_eq {x y : ConstructibleBundle.Chain P q n} (h : x = y) :
    (∀ a j, HEq ((x.bundle a).unzip j).frame ((y.bundle a).unzip j).frame) ∧
      (∀ a i j h, HEq ((x.bundle a).frame i j h) ((y.bundle a).frame i j h)) ∧
        ∀ a b j, HEq (x.isoFrame a b j) (y.isoFrame a b j) := by
  subst h
  exact ⟨fun _ _ => .rfl, fun _ _ _ _ => .rfl, fun _ _ _ => .rfl⟩

/-- Such matrices give a lift of the tangent functor along the chain. -/
theorem IsTransport.exists_tangentLift (h : c.IsTransport univ J M)
    (hτ : ∀ j, ∀ w ∈ ((c.bundle 0).unzip j).space, τ.frame j w = M 0 j w) :
    ∃ σ : c.TangentLift, σ.lift 0 = τ ∧ ∀ a j, ∀ w ∈ ((c.bundle a).unzip j).space,
      (σ.lift a).frame j w = M a j w ∧ σ.homotopy a 0 j w = J a j w := by
  choose hV e he he' using h.exists_iso hτ
  let X (a : Fin (q + 1)) : ConstructibleBundle P n :=
    τ.framed.transport (fun j => (e a j).symm) (hV a) (c.bundle a).isFibreBundle
  let E (a : Fin (q + 1)) : τ.framed ≅ X a :=
    τ.framed.transportIso (fun j => (e a j).symm) (hV a) (c.bundle a).isFibreBundle
  let C : HigherCat.IsoChain (ConstructibleBundle P n) q :=
    ⟨X, fun a b => (E a).inv ≫ (E b).hom, fun a => (E a).inv_hom_id, fun a b d => by simp⟩
  let y : ConstructibleBundle.Chain P q n := (ConstructibleBundle.chainEquiv P q n).symm C
  have hm {a b : Fin (q + 1)} {j : Fin (n + 1)}
      {w : (P.prod (cube j)).Points ((c.bundle a).unzip j).dim}
      (hw : w ∈ ((c.bundle a).unzip j).space) :
      (c.iso a b j w, w.2) ∈ ((c.bundle b).unzip j).space :=
    (c.isSmoothMap a b j).mapsTo w hw (mem_overCube hw)
  have hb (a : Fin (q + 1)) : (y.bundle a).shape = c.bundle a := by
    refine WalledBundle.ext rfl (heq_of_eq ?_)
    refine funext fun i => funext fun j => funext fun h =>
      funext fun w : (P.prod (cube j)).Points ((c.bundle a).unzip j).dim => ?_
    by_cases hw : w ∈ ((c.bundle a).unzip j).space ∧ w.2.2 ∈ face i j
    · have hl : ((c.bundle a).link i j h w, w.2.1, lower h w.2.2) ∈ ((c.bundle a).unzip i).space :=
        ((c.bundle a).isLinkMap i j h).mapsTo w hw.1 hw.2
      refine (τ.framed.transportLink_eq (fun j => (e a j).symm) h hw.1 hw.2).1.trans ?_
      change (e a i).inv ((c.bundle 0).link i j h ((e a j).hom w, w.2), w.2.1, lower h w.2.2) = _
      rw [(he a j w hw.1).1, c.link a 0 i j h w hw.1 hw.2]
      exact (he' a i _ (hm hl)).trans ((c.trans a 0 a i _ hl).trans (c.refl a i _ hl))
    · exact (((X a).isFramedMap i j h).eq_zero w hw).1.trans
        (((c.bundle a).isLinkMap i j h).eq_zero w hw).symm
  have hy : y.shape = c := by
    refine Chain.ext (funext hb) (heq_of_eq ?_)
    refine funext fun a => funext fun b => funext fun j =>
      funext fun w : (P.prod (cube j)).Points ((c.bundle a).unzip j).dim => ?_
    by_cases hw : w ∈ ((c.bundle a).unzip j).space
    · refine ((ConstructibleBundle.Hom.comp_eq_iff.1 (Eq.refl
        ((E a).inv ≫ (E b).hom))) j w hw).1.symm.trans ?_
      change (e b j).inv ((e a j).hom w, w.2) = _
      rw [(he a j w hw).1]
      exact (he' b j _ (hm hw)).trans (c.trans a 0 b j w hw)
    · exact ((y.isFramedMap a b j).eq_zero w fun h => hw h.1).1.trans
        ((c.isSmoothMap a b j).eq_zero w fun h => hw h.1).symm
  have h1 {j : Fin (n + 1)} {w : (P.prod (cube j)).Points ((c.bundle 0).unzip j).dim}
      (hw : w ∈ ((c.bundle 0).unzip j).space) (t : unitInterval) : (e 0 j).invFrame w t = 1 := by
    have h' := ((e 0 j).inv_hom w hw (mem_overCube hw)).2 t
    rwa [he' 0 j w hw, (he 0 j _ (hm hw)).2, h.apply_zero j _ (hm hw) trivial, Pi.one_apply,
      one_mul] at h'
  obtain ⟨σ, hσ⟩ := exists_equivTangentLift_symm_eq hy
  obtain ⟨h₁, h₂, h₃⟩ := heq_of_framed_eq hσ
  have hM (a j) {w} (hw : w ∈ ((c.bundle a).unzip j).space) : (σ.lift a).frame j w = M a j w :=
    (congrFun (eq_of_heq (h₁ a j)) w).trans (indicator_of_mem hw _)
  refine ⟨σ, WalledBundle.TangentLift.ext (funext fun j => funext fun w => ?_) (funext fun i =>
    funext fun j => funext fun hij => funext fun w => ?_), fun a j w hw => ⟨hM a j hw, ?_⟩⟩
  · by_cases hw : w ∈ ((c.bundle 0).unzip j).space
    · exact (hM 0 j hw).trans (hτ j w hw).symm
    · exact (((σ.lift 0).isFraming j).eq_zero w hw).trans ((τ.isFraming j).eq_zero w hw).symm
  · by_cases hwi : w ∈ ((c.bundle 0).unzip j).space ∧ w.2.2 ∈ face i j
    swap
    · exact (((σ.lift 0).isFrameHomotopy i j hij).eq_zero w hwi).trans
        ((τ.isFrameHomotopy i j hij).eq_zero w hwi).symm
    obtain ⟨hw, hi⟩ := hwi
    refine (congrFun (eq_of_heq (h₂ 0 i j hij)) w).trans (funext fun t => ?_)
    have hl : ((c.bundle 0).link i j hij w, w.2.1, lower hij w.2.2) ∈
        ((c.bundle 0).unzip i).space := ((c.bundle 0).isLinkMap i j hij).mapsTo w hw hi
    refine ((τ.framed.transportLink_eq (fun j => (e 0 j).symm) hij hw hi).2 t).trans ?_
    change (e 0 i).invFrame ((c.bundle 0).link i j hij ((e 0 j).hom w, w.2), w.2.1,
      lower hij w.2.2) t * (τ.homotopy i j hij ((e 0 j).hom w, w.2) t * (e 0 j).homFrame w t) = _
    rw [(he 0 j w hw).1, (he 0 j w hw).2, h.apply_zero j w hw trivial, c.refl 0 j w hw,
      Pi.one_apply, mul_one]
    exact (congrArg (· * _) (h1 hl t)).trans (one_mul _)
  · refine (congrFun (eq_of_heq (h₃ a 0 j)) w).trans (funext fun t => ?_)
    refine (((ConstructibleBundle.Hom.comp_eq_iff.1 (Eq.refl
      ((E a).inv ≫ (E 0).hom))) j w hw).2 t).symm.trans ?_
    change (e 0 j).invFrame ((e a j).hom w, w.2) t * (e a j).homFrame w t = _
    rw [(he a j w hw).1, (he a j w hw).2]
    exact (congrArg (· * _) (h1 (hm hw) t)).trans (one_mul _)

/-- The matrices of the isomorphisms to the first bundle of a chain extend from a closed set of
parameters, if those of the first bundle do. -/
theorem IsTransport.exists_extension (h : c.IsTransport A J M) (hA : IsClosed A)
    {N : ∀ j : Fin (n + 1), (P.prod (cube j)).Points ((c.bundle 0).unzip j).dim →
      Matrix (Fin 3) (Fin ((c.bundle 0).unzip j).dim) ℝ}
    (hN : ∀ j, ContinuousOn (N j) ((c.bundle 0).unzip j).space)
    (hN' : ∀ j, ∀ w ∈ ((c.bundle 0).unzip j).space, w.2.1 ∈ A → N j w = M 0 j w) :
    ∃ J' M', c.IsTransport univ J' M' ∧ M' 0 = N ∧ ∀ a j, ∀ w ∈ ((c.bundle a).unzip j).space,
      w.2.1 ∈ A → J' a j w = J a j w ∧ M' a j w = M a j w := by
  have hJ (a : Fin (q + 1)) (j : Fin (n + 1)) :
      ∃ J' : (P.prod (cube j)).Points ((c.bundle a).unzip j).dim → unitInterval →
        Matrix (Fin 3) (Fin 3) ℝ, ContinuousOn (fun z : (P.prod (cube j)).Points
          ((c.bundle a).unzip j).dim × unitInterval => J' z.1 z.2)
            (((c.bundle a).unzip j).space ×ˢ univ) ∧
          (∀ w ∈ ((c.bundle a).unzip j).space, (∀ t, 0 < (J' w t).det) ∧ J' w 1 = 1) ∧
            (∀ w ∈ ((c.bundle a).unzip j).space, w.2.1 ∈ A → J' w = J a j w) ∧
              (a = 0 → J' = 1) := by
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨1, continuousOn_const, fun w hw => ⟨by simp, rfl⟩, fun w hw hwA =>
        (h.apply_zero j w hw hwA).symm, fun _ => rfl⟩
    · have : TopologicalSpace.MetrizableSpace (P.prod (cube j)).Point :=
        (Function.LeftInverse.isEmbedding (P.prod (cube j)).retract_vec
          (P.prod (cube j)).continuous_retract (P.prod (cube j)).continuous_vec).metrizableSpace
      let Z := ((c.bundle a).unzip j).space
      let C : Set Z := {w | w.1.2.1 ∈ A}
      have hC : IsClosed C := hA.preimage (by fun_prop)
      obtain ⟨K, hK, hKC, hK1, hKd⟩ := exists_matrixPath_extension hC (K := fun w : Z => J a j w.1)
        ((h.continuousOn a j).comp (f := fun z : Z × unitInterval => (z.1.1, z.2)) (by fun_prop)
          fun z hz => ⟨⟨z.1.2, hz.1⟩, trivial⟩)
        (fun w hw => h.apply_one a j w.1 w.2 hw) fun w hw t _ => h.det_pos a j w.1 w.2 hw t
      classical
      let J' (w : (P.prod (cube j)).Points ((c.bundle a).unzip j).dim) :
        unitInterval → Matrix (Fin 3) (Fin 3) ℝ := if hw : w ∈ Z then K ⟨w, hw⟩ else 0
      have hJ' {w} (hw : w ∈ Z) : J' w = K ⟨w, hw⟩ := dif_pos hw
      refine ⟨J', ?_, fun w hw => ⟨fun t => ?_, ?_⟩, fun w hw hwA => ?_, fun h => absurd h ha⟩
      · rw [continuousOn_iff_continuous_domRestrict]
        refine (hK.comp (f := fun z : (Z ×ˢ univ : Set (_ × unitInterval)) =>
          ((⟨z.1.1, z.2.1⟩ : Z), z.1.2)) (by fun_prop)).congr fun z => ?_
        exact (congrFun (hJ' z.2.1) z.1.2).symm
      · rw [hJ' hw]
        by_cases hwA : w.2.1 ∈ A
        · rw [hKC ⟨w, hw⟩ hwA]
          exact h.det_pos a j w hw hwA t
        · exact hKd ⟨w, hw⟩ t (.inr hwA)
      · rw [hJ' hw]
        exact hK1 _
      · rw [hJ' hw]
        exact hKC ⟨w, hw⟩ hwA
  choose J' hJc hJ1 hJA hJ0 using hJ
  have hM (a : Fin (q + 1)) (j : Fin (n + 1)) :
      ∃ M' : (P.prod (cube j)).Points ((c.bundle a).unzip j).dim →
        Matrix (Fin 3) (Fin ((c.bundle a).unzip j).dim) ℝ,
          ContinuousOn M' ((c.bundle a).unzip j).space ∧
          (∀ w ∈ ((c.bundle a).unzip j).space, w.2.1 ∈ A → M' w = M a j w) ∧
          ∀ x ∈ ((c.bundle a).unzip j).tangents,
            ∀ L : (Fin ((c.bundle a).unzip j).dim → ℝ) →L[ℝ] (Fin ((c.bundle 0).unzip j).dim → ℝ),
              HasFDerivWithinAt (fun y => c.iso a 0 j (y, x.1.2)) L
                {y | (y, x.1.2) ∈ ((c.bundle a).unzip j).space} x.1.1 →
                  N j (c.iso a 0 j x.1, x.1.2) *ᵥ L x.2 = J' a j x.1 0 *ᵥ (M' x.1 *ᵥ x.2) := by
    have hu {w} (hw : w ∈ ((c.bundle a).unzip j).space) : IsUnit (J' a j w 0).det :=
      ((hJ1 a j w hw).1 0).ne'.isUnit
    have hi : ContinuousOn (fun w => (J' a j w 0)⁻¹) ((c.bundle a).unzip j).space := by
      have h : ContinuousOn (fun w => J' a j w 0) ((c.bundle a).unzip j).space :=
        (hJc a j).comp (f := fun w => (w, 0)) (by fun_prop) fun w hw => ⟨hw, trivial⟩
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact ((continuous_id.matrix_det.comp_continuousOn h).inv₀ fun w hw => (hu hw).ne_zero).smul
        (continuous_id.matrix_adjugate.comp_continuousOn h)
    obtain ⟨φ, hφ, hφ'⟩ := (c.isSmoothMap a 0 j).exists_isTangentMap
      (fun w hw => mem_overCube hw) (hN j) hi
    have hA' : ∀ x ∈ ((c.bundle a).unzip j).tangents, x.1.2.1 ∈ A → M a j x.1 *ᵥ x.2 = φ x := by
      intro x hx hxA
      obtain ⟨L, hL, -⟩ := (c.isLinkMap a 0 j).submersion x.1 hx.1 (mem_overCube hx.1)
      have hm : (c.iso a 0 j x.1, x.1.2) ∈ ((c.bundle 0).unzip j).space :=
        (c.isSmoothMap a 0 j).mapsTo x.1 hx.1 (mem_overCube hx.1)
      rw [hφ' x hx L hL, hN' j _ hm hxA, h.frame_eq a j x hx hxA L hL, ← hJA a j x.1 hx.1 hxA,
        Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hu hx.1), Matrix.one_mulVec]
    obtain ⟨M', hM'c, hM'A, hM'φ⟩ := ((c.bundle a).isManifold j).exists_matrix_extension hφ
      (S := {w | w.2.1 ∈ A}) (hA.preimage (by fun_prop)) (h.continuousOn_frame a j) hA'
    refine ⟨M', hM'c, hM'A, fun x hx L hL => ?_⟩
    rw [hM'φ x hx, hφ' x hx L hL, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hu hx.1),
      Matrix.one_mulVec]
  choose M' hMc hMA hM' using hM
  have h0 : Function.update M' 0 N 0 = N := Function.update_self ..
  refine ⟨J', Function.update M' 0 N, ⟨fun a j => (hJc a j).mono fun z hz => ⟨hz.1.1, trivial⟩,
    fun a j w hw _ => (hJ1 a j w hw).1, fun a j w hw _ => (hJ1 a j w hw).2,
    fun j w hw _ => congrFun (hJ0 0 j rfl) w, fun a j => ?_, fun a j x hx _ L hL => ?_⟩, h0,
    fun a j w hw hwA => ⟨hJA a j w hw hwA, ?_⟩⟩
  all_goals rcases eq_or_ne a 0 with rfl | ha
  · exact h0 ▸ (hN j).mono fun w hw => hw.1
  · exact Function.update_of_ne ha N M' ▸ (hMc a j).mono fun w hw => hw.1
  · have hL' := (hasFDerivWithinAt_id (𝕜 := ℝ) x.1.1
      {y | (y, x.1.2) ∈ ((c.bundle 0).unzip j).space}).congr
        (fun y hy => c.refl 0 j (y, x.1.2) hy) (c.refl 0 j x.1 hx.1)
    rw [h0, hJ0 0 j rfl, c.refl 0 j x.1 hx.1, hL.unique_on hL' hx.2]
    exact (Matrix.one_mulVec _).symm
  · rw [h0, Function.update_of_ne ha]
    exact hM' a j x hx L hL
  · rw [h0]
    exact hN' j w hw hwA
  · rw [Function.update_of_ne ha]
    exact hMA a j w hw hwA

end WalledBundle.Chain

end HigherFusion

end
