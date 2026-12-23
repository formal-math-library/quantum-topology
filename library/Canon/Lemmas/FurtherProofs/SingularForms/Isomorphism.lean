/-
The bundles over orbifolds which belong to one link with an arc are isomorphic.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Frames
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.SingularFrames
import Canon.Lemmas.FurtherProofs.SingularForms.Conical
import Canon.Lemmas.FurtherProofs.SingularForms.SphereIsomorphism
import Canon.Lemmas.FurtherProofs.SingularForms.Transport

/-!
# The orbifold and the bundle of a link with an arc are unique

A link with an arc determines the orbifold and the bundle which belong to it, up to isomorphism: the
choices of a defining function of the link and of a model connection do not matter.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Presents.exists_isCovered`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot OrbifoldSpace

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {n : ℕ}
  {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The complement of the link and the arc is locally connected in the double cover. -/
theorem exists_isPreconnected_doubleCover {ζ : ℍ[ℝ] → ℂ} (hζ : IsDefiningFunction Γ ζ)
    {y : DoubleCover hζ.simpleFunction} {U : Set (DoubleCover hζ.simpleFunction)} (hU : U ∈ 𝓝 y) :
    ∃ O, IsOpen O ∧ y ∈ O ∧ O ⊆ U ∧ IsPreconnected (O ∩ {z | z.point ∈ Γ.complement}) := by
  have : LocallyConnectedSpace (DoubleCover hζ.simpleFunction) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  obtain ⟨g, -⟩ := (DoubleCover.frames hζ.simpleFunction).exists_metric (A := ∅) (by simp) (K := ∅)
    isClosed_empty (by simp)
  obtain ⟨W, hW, hWo, hyW, hWc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 this y U
    hU
  refine ⟨W, hWo, hyW, hW, ?_⟩
  have h1 := (DoubleCover.isThin hζ ((DoubleCover.frames _).toFrameCover g).toMetricFrame
    ).isPreconnected_diff hWo hWc.isPreconnected
  rwa [sdiff_compl] at h1

/-- The complement of the link and the arc is locally connected. -/
theorem exists_isPreconnected_of_isLift {ζ : SimpleFunction} (hζ : IsDefiningFunction Γ ζ.toFun)
    {j : OpenPartialHomeomorph X (ConeSphere ζ)} {x : X}
    {e : OpenPartialHomeomorph (Cover (𝓡 3) X) (Cover (𝓡 3) (ConeSphere ζ))}
    (he : OrbifoldSpace.IsLift j x e) {U : Set (Cover (𝓡 3) X)} (hU : U ∈ 𝓝 (lift x)) :
    ∃ O, IsOpen O ∧ lift x ∈ O ∧ O ⊆ U ∧
      IsPreconnected (O ∩ {z | (j (proj z)).1 ∈ Γ.complement}) := by
  obtain ⟨W, hWo, hxW, hW, hWc⟩ : ∃ O : Set (Cover (𝓡 3) (ConeSphere ζ)), IsOpen O ∧
      e (lift x) ∈ O ∧ O ⊆ e.target ∩ e.symm ⁻¹' U ∧
        IsPreconnected (O ∩ {z | (proj z).1 ∈ Γ.complement}) :=
    exists_isPreconnected_doubleCover hζ (by
      refine Filter.inter_mem (e.open_target.mem_nhds (e.map_source he.lift_mem_source))
        ((e.continuousAt_symm (e.map_source he.lift_mem_source)).preimage_mem_nhds ?_)
      rwa [e.left_inv he.lift_mem_source])
  have h1 (y) (hy : y ∈ e.source) : (j (proj y)).1 = (proj (e y)).1 :=
    congrArg Subtype.val (he.proj_apply hy).symm
  refine ⟨e.source ∩ e ⁻¹' W, e.isOpen_inter_preimage hWo, ⟨he.lift_mem_source, hxW⟩, ?_, ?_⟩
  · rintro y ⟨hy, hyW⟩
    have h2 : e.symm (e y) ∈ U := (hW hyW).2
    rwa [e.left_inv hy] at h2
  convert hWc.image e.symm (e.continuousOn_symm.mono fun y hy => (hW hy.1).1) using 1
  ext y
  constructor
  · rintro ⟨⟨hy, hyW⟩, hyV⟩
    refine ⟨e y, ⟨hyW, ?_⟩, e.left_inv hy⟩
    rwa [mem_ofPred_eq, ← h1 y hy]
  · rintro ⟨z, ⟨hzW, hzV⟩, rfl⟩
    have hz := (hW hzW).1
    refine ⟨⟨e.map_target hz, by rwa [mem_preimage, e.right_inv hz]⟩, ?_⟩
    rwa [mem_ofPred_eq, h1 _ (e.map_target hz), e.right_inv hz]

variable {T : MetricFrame (𝓡 3) X 3} {X' : Type*} [TopologicalSpace X']
  [OrbifoldSpace (𝓡 3) X'] {T' : MetricFrame (𝓡 3) X' 3} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'}

/-- **Uniqueness**: two orbifolds with bundles which belong to one link with an arc are
isomorphic. -/
theorem QuaternionBundle.Presents.exists_isCovered (h : F.Presents Γ) (h' : F'.Presents Γ) :
    ∃ (j : OpenPartialHomeomorph X X') (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), j.source = univ ∧
      j.target = univ ∧ T.IsPositive T' j ∧ (∀ x p q, U x (p * q) = U x p * U x q) ∧
      F.toMetricBundle.IsCovered F'.toMetricBundle j U := by
  obtain ⟨ζ, j₁, G, A, R, hζ, hs, ht, hj, hA, hF⟩ := h
  obtain ⟨ζ', j₂, G', A', R', hζ', hs', ht', hj', hA', hF'⟩ := h'
  obtain ⟨Φ, hΦ, hΦS, hΦζ⟩ := exists_diffeomorph_isConicalAt hζ hζ'
  have hlink {x} (hx : x ∈ ⋃ i, range (Γ.link i)) : Φ x = x := by
    obtain ⟨i, t, rfl⟩ := by simpa using hx
    exact hΦS _ (.inl ⟨i, t, rfl⟩)
  have hl : Φ '' Γ.link.carrier = Γ.link.carrier :=
    (image_congr fun x hx => hlink hx).trans (image_id' _)
  have ha : Φ '' (Γ.arc '' Icc 0 1) = Γ.arc '' Icc 0 1 := by
    refine (image_congr fun x hx => ?_).trans (image_id' _)
    obtain ⟨t, ht, rfl⟩ := hx
    exact hΦS _ (.inr ⟨t, ht, rfl⟩)
  obtain ⟨Ψ, Θ, hΨ, h1, h2⟩ := exists_isArcLinkEquiv hl ha
  obtain ⟨i, his, hit, hi, hi'⟩ := exists_openPartialHomeomorph_coneSphere (ζ := ζ) (ζ' := ζ') Φ
    (fun x hx => by
      have h3 := (definingFunction_eq_zero_iff hζ' _).1 hx
      exact (definingFunction_eq_zero_iff hζ _).2 (Φ.injective (hlink h3) ▸ h3))
    (fun x hx => by
      obtain ⟨i, t, rfl⟩ := by simpa using (definingFunction_eq_zero_iff hζ _).1 hx
      exact hΦζ i t)
  have hr : (fun x => ((j₁.trans i) x).1) = Ψ ∘ fun x => (j₁ x).1 := funext fun x => by
    obtain ⟨p, hp⟩ := exists_toQuaternion_eq (mem_sphere_zero_iff_norm.1 (j₁ x).2)
    refine (hi p (j₁ x) hp).trans ?_
    rw [← h1, hp, Function.comp_apply]
  have hV (y : ℍ[ℝ]) : y ∈ Γ.complement ↔ ‖y‖ = 1 ∧ Θ y ∈ Γ.complement :=
    ⟨fun hy => ⟨hy.1, hΨ.symm.apply_mem_complement hy⟩, fun hy =>
      hΨ.right_inv hy.1 ▸ hΨ.apply_mem_complement hy.2⟩
  have hF₁ := hF.map hΨ.toIsSphereEquiv hV fun y hy => by
    obtain ⟨p, rfl⟩ := exists_toQuaternion_eq hy
    exact det_frameMatrix_pos hΨ.contDiff h1 (hΦ p)
  rw [← hr] at hF₁
  have hl₁ (x : X) : ∃ e, OrbifoldSpace.IsLift (I := 𝓡 3) (I' := 𝓡 3) (j₁.trans i) x e := by
    obtain ⟨e, he⟩ := hj x
    obtain ⟨e', he'⟩ := hi' (j₁ x)
    exact ⟨_, he.trans he'⟩
  have hl₂ (x : X) : ∃ e, OrbifoldSpace.IsLift (I := 𝓡 3) (I' := 𝓡 3)
      ((j₁.trans i).trans j₂.symm) x e := by
    obtain ⟨e, he⟩ := hl₁ x
    obtain ⟨e', he'⟩ := hj' (j₂.symm ((j₁.trans i) x))
    have h3 := he'.symm
    rw [j₂.right_inv (by simp [ht'])] at h3
    exact ⟨_, he.trans h3⟩
  have hr₂ (x : X) : (j₂ (((j₁.trans i).trans j₂.symm) x)).1 = ((j₁.trans i) x).1 :=
    congrArg Subtype.val (j₂.right_inv (by simp [ht']))
  obtain ⟨U, hU, hU'⟩ := hF₁.exists_isCovered hF' (hΨ.symm.isSingularModel_pullForm hA) hA'
    (fun x _ => hl₂ x) (fun x _ => hr₂ x) fun x U hU => by
      obtain ⟨e, he⟩ := hl₁ x
      exact exists_isPreconnected_of_isLift hζ' he hU
  have hs₂ : ((j₁.trans i).trans j₂.symm).source = univ := by simp [hs, his, ht']
  exact ⟨_, U, hs₂, by simp [ht, hit, hs'], hF₁.isPositive hF' (fun x _ => hl₂ x) fun x _ => hr₂ x,
    fun x => hU x (hs₂ ▸ mem_univ x), hU'⟩

end FurtherProofs.Orbifold
