/-
Small affine motions of a diagram have traces with the carried maps.
-/
import Canon.Lemmas.FloerLinks.Moved.Complex
import Canon.Lemmas.FloerLinks.Moved.Foam
import Canon.Lemmas.FloerLinks.SmallMove.IsotopyMap
import Canon.Lemmas.FloerLinks.TraceMatching.Comparison

/-!
# Renamings and traces of small affine motions

An isotopy that moves the resolution of a diagram as fans onto its image under an oriented affine
map has a trace whose map is the isomorphism of that map.

* `FloerLinks.SmallMove.renameEquiv_refl`: the renaming by the identity.
* `FloerLinks.SmallMove.renameEquiv_comp`: one renaming after another.
* `FloerLinks.OrientedAffine.isRenaming_congr`: bijections that are the affine map on the ends
  and middles of the segments rename as it does.
* `FloerLinks.OrientedAffine.renameEquiv_congr`: and have the same isomorphism.
-/

noncomputable section

open Set GlFoam GlFoam.Triangulation FoamCat

namespace FloerLinks

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- A web is renamed to itself by the identity. -/
theorem SmallMove.isRenaming_refl (Γ : PlaneWeb) : PlaneWeb.IsRenaming (Equiv.refl _) Γ Γ :=
  ⟨fun e => ⟨e, rfl, rfl, rfl⟩, fun e => ⟨e, rfl, rfl, rfl⟩, fun _ => rfl,
    fun _ _ _ _ _ _ _ => Iff.rfl⟩

/-- A foam is itself renamed by the identity. -/
theorem SmallMove.isRenamed_refl (X : DecoratedFoam ((ℝ × ℝ) × ℝ)) :
    IsRenamed (Equiv.refl (ℝ × ℝ)) X X := by
  let e : X.toFoam.Relabelling X.toFoam :=
    { tri := Equiv.refl _, point := planeMap (Equiv.refl _), shift := fun _ => 0
      injOn := (planeMap _).injective.injOn
      vertex_eq := fun t k => by rw [add_zero]; rfl
      next_eq := fun s => by simp only [add_zero]; rfl
      thickness_eq := fun _ => rfl }
  exact ⟨e, rfl, fun N c => e.numerator_colouringEquiv (fun f => by
    induction f using Quot.inductionOn with
    | h t => exact (MvPolynomial.rename_id_apply (X.decoration (X.toFoam.facet t)).1).symm) c⟩

/-- The renaming by the identity is the identity of the state space. -/
theorem SmallMove.renameEquiv_refl {N : ℕ} {Γ : PlaneWeb} (hΓ : IsDualWeb N Γ)
    (h : PlaneWeb.IsRenaming (Equiv.refl _) Γ Γ) :
    (renameEquiv hΓ hΓ h).toLinearMap = LinearMap.id := by
  refine StateSpace.linearMap_ext fun F => ?_
  rw [← sub_eq_zero]
  refine StateSpace.eq_zero_of_pairingWith N ℤ fun G => ?_
  rw [map_sub, sub_eq_zero]
  show StateSpace.pairingWith N ℤ G (renameMap hΓ hΓ h (StateSpace.foamClass N ℤ F)) = _
  rw [pairingWith_renameMap_foamClass, LinearMap.id_apply, StateSpace.pairingWith_foamClass]
  refine Subtype.ext ?_
  have e : IsRenamed (Equiv.refl (ℝ × ℝ)) (F.toSlab.stack G.toSlab).toDecoratedFoam
      ((renameInto h F).stack G.toSlab).toDecoratedFoam := by
    exact SlabFoam.isRenamed_stack (F := F.toSlab) (G := G.toSlab) (F' := renameInto h F)
      (G' := G.toSlab) (isRenamed_mapVertices _) (SmallMove.isRenamed_refl _)
  rw [IsRenamed.integralValue_eq (π := Equiv.refl (ℝ × ℝ)) e N (SlabFoam.isClosed_of_empty _),
    ← SlabFoam.toSlab_stack]
  show _ = MvPolynomial.map (Int.castRingHom ℤ) _
  rw [show Int.castRingHom ℤ = RingHom.id ℤ from RingHom.ext_int _ _, MvPolynomial.map_id]

/-- **One renaming after another** is the renaming by the composite. -/
theorem SmallMove.renameEquiv_comp {N : ℕ} {Γ Γ' Γ'' : PlaneWeb} {π₁ π₂ π : ℝ × ℝ ≃ ℝ × ℝ}
    (hΓ : IsDualWeb N Γ) (hΓ' : IsDualWeb N Γ') (hΓ'' : IsDualWeb N Γ'')
    (h₁ : PlaneWeb.IsRenaming π₁ Γ Γ') (h₂ : PlaneWeb.IsRenaming π₂ Γ' Γ'')
    (h : PlaneWeb.IsRenaming π Γ Γ'') (hπ : ∀ x, π x = π₂ (π₁ x)) :
    (renameEquiv hΓ' hΓ'' h₂).toLinearMap.comp (renameEquiv hΓ hΓ' h₁).toLinearMap =
      (renameEquiv hΓ hΓ'' h).toLinearMap := by
  refine StateSpace.linearMap_ext fun F => ?_
  rw [← sub_eq_zero]
  refine StateSpace.eq_zero_of_pairingWith N ℤ fun G => ?_
  rw [map_sub, sub_eq_zero]
  show StateSpace.pairingWith N ℤ G
      (renameMap hΓ' hΓ'' h₂ (renameMap hΓ hΓ' h₁ (StateSpace.foamClass N ℤ F))) =
    StateSpace.pairingWith N ℤ G (renameMap hΓ hΓ'' h (StateSpace.foamClass N ℤ F))
  have e₁ : algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
      (StateSpace.pairingWith N ℤ G
        (renameMap hΓ' hΓ'' h₂ (renameMap hΓ hΓ' h₁ (StateSpace.foamClass N ℤ F)))) =
      algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
        (((renameInto h₁ F).stack (renameOut h₂ G)).toDecoratedFoam.integralValue N) := by
    rw [renameMap_foamClass, pairingWith_renameMap, hΓ'.algebraMap_integralValue_stack]
  have e₂ : IsRenamed π₁ (renameOut h G).toDecoratedFoam (renameOut h₂ G).toDecoratedFoam := by
    let e : (renameOut h G).toFoam.Relabelling (renameOut h₂ G).toFoam :=
      { tri := Equiv.refl _, point := planeMap π₁, shift := fun _ => 0
        injOn := (planeMap π₁).injective.injOn
        vertex_eq := fun t k => by
          rw [add_zero]
          refine Prod.ext ?_ rfl
          show π₂.symm _ = π₁ (π.symm _)
          rw [Equiv.symm_apply_eq, ← hπ, Equiv.apply_symm_apply]
          rfl
        next_eq := fun s => by simp only [add_zero]; rfl
        thickness_eq := fun _ => rfl }
    exact ⟨e, rfl, fun N c => e.numerator_colouringEquiv (fun f => by
      induction f using Quot.inductionOn with
      | h t => exact (MvPolynomial.rename_id_apply
          ((renameOut h G).decoration ((renameOut h G).toFoam.facet t)).1).symm) c⟩
  refine Subtype.ext (IsFractionRing.injective (MvPolynomial (Fin N) ℤ)
    (FractionRing (MvPolynomial (Fin N) ℤ)) (e₁.trans ?_))
  rw [pairingWith_renameMap_foamClass, integralValue_renameInto h]
  refine congrArg _ ?_
  exact IsRenamed.integralValue_eq (π := π₁) (SlabFoam.isRenamed_stack (F := F.toSlab)
    (G := renameOut h G) (F' := renameInto h₁ F) (G' := renameOut h₂ G)
    (isRenamed_mapVertices _) e₂) N (SlabFoam.isClosed_of_empty _)

namespace OrientedAffine

variable (A : OrientedAffine) {Γ Δ : PlaneWeb} {π : ℝ × ℝ ≃ ℝ × ℝ}

/-- A bijection that is the affine map on the ends and middles renames as it does. -/
theorem isRenaming_congr (h : PlaneWeb.IsRenaming A.perm Γ Δ)
    (hπ : ∀ e, π (Γ.tail e) = A.map (Γ.tail e) ∧ π (Γ.head e) = A.map (Γ.head e) ∧
      π (Γ.segmentMiddle e) = A.map (Γ.segmentMiddle e)) :
    PlaneWeb.IsRenaming π Γ Δ := by
  refine ⟨fun e => ?_, fun e' => ?_, fun e => ?_, fun p a b c hab hbc hca => ?_⟩
  · rw [(hπ e).1, (hπ e).2.1]; exact h.exists_image e
  · obtain ⟨e, he⟩ := h.exists_preimage e'
    exact ⟨e, by rw [(hπ e).1, (hπ e).2.1]; exact he⟩
  · rw [(hπ e).1, (hπ e).2.1, (hπ e).2.2]; exact h.middle e
  · have hv : ∀ (q : ℝ × ℝ) (e : Fin Γ.numEdges), q = Γ.tail e ∨ q = Γ.head e →
        π q = A.map q := fun q e hq => by
      rcases hq with rfl | rfl
      exacts [(hπ e).1, (hπ e).2.1]
    have hf : ∀ x : Γ.SegmentsAt p, π (Γ.farEnd x) = A.map (Γ.farEnd x) := fun x =>
      hv _ x.1 (by
        unfold PlaneWeb.farEnd
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl)
    rw [hf, hf, hf, hv p a.1 (a.2.imp Eq.symm Eq.symm)]
    exact h.order p a b c hab hbc hca

/-- **One isomorphism.**  A renaming by a bijection that is the affine map on the ends and middles
has the isomorphism of the affine map. -/
theorem renameEquiv_congr {N : ℕ} (hΓ : IsDualWeb N Γ) (hΔ : IsDualWeb N Δ)
    (h : PlaneWeb.IsRenaming A.perm Γ Δ) (h' : PlaneWeb.IsRenaming π Γ Δ)
    (hπ : ∀ e, π (Γ.tail e) = A.map (Γ.tail e) ∧ π (Γ.head e) = A.map (Γ.head e) ∧
      π (Γ.segmentMiddle e) = A.map (Γ.segmentMiddle e)) :
    (renameEquiv hΓ hΔ h').toLinearMap = (renameEquiv hΓ hΔ h).toLinearMap := by
  classical
  obtain ⟨W₀, -, hid⟩ := exists_traceFoam_refl Γ
  let W := A.foam h h W₀
  have e₁ := foamMap_comp_renameEquiv hΓ hΓ hΔ hΔ h h W₀ W (isRenamed_mapVertices _)
  rw [hid N ℤ, LinearMap.comp_id] at e₁
  have hW : StateSpace.foamMap N ℤ W = LinearMap.id := LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := (renameEquiv hΓ hΔ h).surjective y
    exact LinearMap.congr_fun e₁ x
  obtain ⟨ε, hε, fan, hfan, hcov⟩ := W₀.lower_collar
  have hbottom : ∀ t k, (W₀.vertex t k).2 = 0 →
      π (W₀.vertex t k).1 = A.map (W₀.vertex t k).1 := fun t k hk => by
    obtain ⟨⟨e, j⟩, rfl⟩ := hcov t k hk
    obtain ⟨-, r, hr⟩ := hfan e j
    obtain ⟨l, rfl⟩ : ∃ l, k = l + r := ⟨k - r, (sub_add_cancel k r).symm⟩
    rw [hr] at hk ⊢
    have hne : ε ≠ 0 := hε.1.ne'
    fin_cases j <;> fin_cases l <;> simp [collarFan, hne] at hk ⊢ <;>
      first
        | exact (hπ e).1
        | exact (hπ e).2.1
  set Q : ℝ → ℝ × ℝ ≃ ℝ × ℝ := fun z => if z ≤ 0 then π else A.perm with hQ
  have hpoint : ∀ t k,
      planeMap A.perm (W₀.vertex t k) = SmallMove.heightMap Q (W₀.vertex t k) := fun t k => by
    refine Prod.ext ?_ rfl
    show A.map _ = (if _ then π else A.perm) _
    split_ifs with hz
    · exact (hbottom t k (le_antisymm hz (W₀.mem_slab (W₀.vertex t k)
        (Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩)).1)).symm
    · rfl
  have e₂ := SmallMove.foamMap_comp_renameEquiv_of_moving (π₀ := π) (π₁ := A.perm) Q
    (fun z hz x => by rw [hQ]; simp only [if_pos hz])
    (fun z hz x => by rw [hQ]; simp only [if_neg (by linarith : ¬ z ≤ 0)])
    hΓ hΔ hΓ hΔ h' h W₀ W (SmallMove.moveRelabelling W₀.toDecoratedFoam (planeMap A.perm))
    hpoint (SmallMove.numerator_moveRelabelling _ _)
  rwa [hW, hid N ℤ, LinearMap.id_comp, LinearMap.comp_id] at e₂

end OrientedAffine

end FloerLinks

end
