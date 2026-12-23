/-
The holonomy of a connection whose primitives off a tube change by the values of a representation.
-/
import Canon.Lemmas.Covering.Transport
import Canon.Lemmas.Gauge.Holonomy.Representation
import Canon.Lemmas.Gauge.KirkKlassen.ExteriorGroup
import Canon.Lemmas.Gauge.KirkKlassen.FrameCover

/-!
# The holonomy of a connection glued along a frame cover

Let a flat connection `A` have primitives `F i` on the sets of a frame cover, outside the tube of
radius `4 / 5`, that change by the values of a representation `σ` of the group of the exterior at
the loops of the cover.  On the exterior the transport of `A` is then read off from `σ` and the
paths of the cover, so the holonomy of `A` is conjugate to a representation of the group of the
manifold that restricts to `σ`.

* `Gauge.FrameCover.exists_hasHolonomy_conj`.
-/

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator
open Set FundamentalGroup Matrix

set_option maxSynthPendingDepth 3

namespace Gauge

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {x₀ : T.exterior}

/-- **The holonomy of a glued connection.**  If primitives of `A` on the sets of a frame cover
change by the values of `σ` at the loops, the holonomy of `A` is conjugate to every representation
of the group of the manifold that extends `σ`. -/
theorem FrameCover.exists_hasHolonomy_conj (C : FrameCover T x₀)
    {A : Connection (𝓡 3) Y (specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    (σ : FundamentalGroup T.exterior x₀ →* specialUnitaryGroup (Fin 2) ℂ)
    (F : Fin C.size → Y → specialUnitaryGroup (Fin 2) ℂ)
    (hF : ∀ i, IsPrimitiveOn A {y | C.weight i y ≠ 0 ∧ ∀ s w, T 0 (s, w) = y → 4 / 5 < ‖w‖} (F i))
    (hmul : ∀ i k (y : K.complement), C.weight i y ≠ 0 → C.weight k y ≠ 0 →
      (∀ s w, T 0 (s, w) = (y : Y) → 4 / 5 < ‖w‖) → F k y = σ (C.loop k i y) * F i y)
    (incl : C(T.exterior, Y)) (hincl : ∀ x, incl x = x)
    (σY : FundamentalGroup Y (incl x₀) →* specialUnitaryGroup (Fin 2) ℂ)
    (hσY : σY.comp (FundamentalGroup.map incl x₀) = σ) :
    ∃ g : specialUnitaryGroup (Fin 2) ℂ,
      A.HasHolonomy (incl x₀) ((MulAut.conj g).toMonoidHom.comp σY) := by
  obtain ⟨τ, hτ⟩ := exists_isTransport A hA
  -- the points of the exterior are far from the core and under some weight
  have hfar : ∀ (p : T.exterior) s w, T 0 (s, w) = (p : Y) → 4 / 5 < ‖w‖ := fun p s w h => by
    have h1 : T 0 (s, w) ∈ T.exterior := h ▸ p.2
    rw [T.apply_mem_exterior_iff] at h1
    linarith
  have hex : ∀ p : T.exterior, ∃ i, C.weight i p ≠ 0 := fun p => by
    by_contra h
    push Not at h
    simpa [h] using C.sum_weight p fun s w he => le_of_lt ((by norm_num : (1 / 2 : ℝ) < 4 / 5).trans
      (hfar p s w he))
  choose ch hch using hex
  -- the paths of the cover, ending in the exterior
  let P : Fin C.size → ∀ p : T.exterior, Path x₀ p := fun i p =>
    (C.path i (T.exteriorInclusion p)).cast rfl (T.exteriorRetraction_exteriorInclusion p).symm
  have hloop : ∀ i k (p : T.exterior), C.loop k i (T.exteriorInclusion p) =
      fromPath (Path.Homotopic.Quotient.mk ((P i p).trans (P k p).symm)) := fun i k p => by
    rw [FrameCover.loop]
    congr 2
  have hcoh : ∀ i (p q : T.exterior) (δ : Path p q), (∀ t, (δ t : Y) ∈ C.set i) →
      ((P i p).trans δ).Homotopic (P i q) := fun i p q δ hδ => by
    have h := C.path_coherent i _ _ (δ.map T.exteriorInclusion.continuous) hδ
    refine Path.Homotopic.of_forall_eq
      (p' := (C.path i (T.exteriorInclusion p)).trans
        ((δ.map T.exteriorInclusion.continuous).map T.exteriorRetraction.continuous))
      (q' := C.path i (T.exteriorInclusion q)) (fun t => ?_) (fun t => rfl) h
    simp only [Path.trans_apply, P, Path.cast_coe, Path.map_coe, Function.comp_apply,
      T.exteriorRetraction_exteriorInclusion]
  let G : T.exterior → specialUnitaryGroup (Fin 2) ℂ := fun p => F (ch p) p
  let L : ∀ {p q : T.exterior}, Path p q → FundamentalGroup T.exterior x₀ := fun {p q} δ =>
    fromPath (Path.Homotopic.Quotient.mk (((P (ch p) p).trans δ).trans (P (ch q) q).symm))
  have hL : ∀ {p q r : T.exterior} (δ : Path p q) (δ' : Path q r),
      L (δ.trans δ') = L δ' * L δ := by
    intro p q r δ δ'
    show _ = Path.Homotopic.Quotient.trans _ _
    simp only [L, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (P (ch q) q)).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  -- the transport given by `σ` and the transport of `A` on the exterior
  let τ' : PathTransport T.exterior (specialUnitaryGroup (Fin 2) ℂ) :=
    { toFun := fun {p q} δ => (G p)⁻¹ * (σ (L δ))⁻¹ * G q
      map_trans := fun δ δ' => by
        rw [hL, map_mul]
        group
      map_homotopic := fun {p q δ δ'} h => by
        have e : L δ = L δ' := by
          simp only [L, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 h]
        rw [e] }
  let τX : PathTransport T.exterior (specialUnitaryGroup (Fin 2) ℂ) :=
    { toFun := fun δ => τ.toFun (δ.map incl.continuous)
      map_trans := fun δ δ' => by rw [Path.map_trans, τ.map_trans]
      map_homotopic := fun h => τ.map_homotopic (h.map incl) }
  have heq : ∀ {p q : T.exterior} (δ : Path p q), τX.toFun δ = τ'.toFun δ := by
    refine fun {p q} δ => PathTransport.eq_of_forall_nhds τX τ' (fun x => ?_) δ
    obtain ⟨i, hi⟩ : ∃ i, C.weight i x ≠ 0 := ⟨ch x, hch x⟩
    refine ⟨{z : T.exterior | C.weight i z ≠ 0}, (isOpen_ne_fun
      ((C.contMDiff_weight i).continuous.comp continuous_subtype_val)
        continuous_const).mem_nhds hi, fun a b δ hδ => ?_⟩
    have hU : IsOpen {y | C.weight i y ≠ 0 ∧ ∀ s w, T 0 (s, w) = y → 4 / 5 < ‖w‖} := by
      have e : {y | ∀ s w, T 0 (s, w) = y → 4 / 5 < ‖w‖} =
          (T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) (4 / 5)))ᶜ := Set.ext fun y =>
        ⟨fun h ⟨⟨s, w⟩, ⟨_, hw⟩, he⟩ => not_le.2 (h s w he) (mem_closedBall_zero_iff.1 hw),
          fun h s w he => not_le.1 fun hw =>
            h ⟨(s, w), ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, he⟩⟩
      have hO := (T.isCompact_image_closedBall 0 (4 / 5)).isClosed.isOpen_compl
      rw [← e] at hO
      exact (isOpen_ne_fun (C.contMDiff_weight i).continuous continuous_const).inter hO
    have ha : C.weight i a ≠ 0 := δ.source ▸ hδ 0
    have hb : C.weight i b ≠ 0 := δ.target ▸ hδ 1
    show τ.toFun (δ.map incl.continuous) = (F (ch a) a)⁻¹ * (σ (L δ))⁻¹ * F (ch b) b
    rw [hτ hU (hF i) (δ.map incl.continuous) fun t => by
        rw [Path.map_coe, Function.comp_apply, hincl]
        exact ⟨hδ t, hfar _⟩, hincl, hincl]
    have e1 : F (ch a) a = σ (C.loop (ch a) i (T.exteriorInclusion a)) * F i a :=
      hmul i (ch a) (T.exteriorInclusion a) ha (hch a) (hfar a)
    have e2 : F (ch b) b = σ (C.loop (ch b) i (T.exteriorInclusion b)) * F i b :=
      hmul i (ch b) (T.exteriorInclusion b) hb (hch b) (hfar b)
    have e : L δ * C.loop (ch a) i (T.exteriorInclusion a) =
        C.loop (ch b) i (T.exteriorInclusion b) := by
      have h := Path.Homotopic.Quotient.eq.2 (hcoh i a b δ fun t =>
        C.tsupport_subset i (subset_tsupport _ (hδ t)))
      rw [Path.Homotopic.Quotient.mk_trans] at h
      show Path.Homotopic.Quotient.trans _ _ = _
      simp only [hloop, L, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc, ← h]
      show Path.Homotopic.Quotient.trans _ (Path.Homotopic.Quotient.trans _ _) = _
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (P (ch a) a)).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    rw [e1, e2, ← e, map_mul]
    group
  -- the two homomorphisms agree on the group of the exterior
  set u : FundamentalGroup T.exterior x₀ :=
    fromPath (Path.Homotopic.Quotient.mk (P (ch x₀) x₀)) with hu
  set g := (σ u * G x₀)⁻¹ with hg
  have hLu : ∀ γ : Path x₀ x₀, L γ = u⁻¹ * fromPath (Path.Homotopic.Quotient.mk γ) * u := by
    intro γ
    show _ = Path.Homotopic.Quotient.trans _ (Path.Homotopic.Quotient.trans _ _)
    simp only [L, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rfl
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine ⟨g, ?_⟩
  have hhom : τ.holonomyHom (incl x₀) = (MulAut.conj g).toMonoidHom.comp σY := by
    refine MonoidHom.ext fun z => ?_
    obtain ⟨z, rfl⟩ := T.map_exterior_surjective x₀ incl hincl z
    induction z using Quotient.inductionOn with
    | _ γ =>
      show (τ.toFun (γ.map incl.continuous))⁻¹ = g * (σY.comp (FundamentalGroup.map incl x₀))
        (fromPath (Path.Homotopic.Quotient.mk γ)) * g⁻¹
      rw [hσY]
      refine (congrArg Inv.inv (heq γ)).trans ?_
      show ((G x₀)⁻¹ * (σ (L γ))⁻¹ * G x₀)⁻¹ = _
      rw [hLu, map_mul, map_mul, map_inv, hg]
      group
  rw [← hhom]
  exact hτ.hasHolonomy hA _

end Gauge
