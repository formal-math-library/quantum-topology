/-
Level diagrams, read on a based surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.EquivalentReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.IsReference
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Proofs.NearStabilisation

/-!
# Level diagrams on a based surface

The surface of a diagram with one basepoint is read on a based surface. Then the surface of a level
diagram is read there, too, so that its circles are complete systems of the same handlebodies.

## Main results

* `FurtherProofs.FloerNaturality.exists_isReadOn_of_image`: another surface, read there, too;
* `FurtherProofs.FloerNaturality.exists_isReadBy_of_areLevel`: level diagrams.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FurtherProofs.RibbonDiagrams
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- A complete system with other names for the indices. -/
theorem Body.IsReadBy.of_cast {F : BasedSurface} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {V : Body F} {n n' : ℕ} (h : n = n') {γ : Fin n' → Circle → S}
    (hV : V.IsReadBy d fun i => γ (Fin.cast h i)) : V.IsReadBy d γ := by
  subst h
  exact hV

variable {F : BasedSurface} {D D' : PointedDiagram}

/-- A diffeomorphism of the surfaces of two diagrams reads the second one where the first one is
read, so that joined systems have the same handlebodies. -/
theorem exists_isReadOn_of_image (hk : D.k = 1) {φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface}
    (hφ : IsOrientationPreservingOn φ univ) (hw : φ '' range D.w = range D'.w) {m : Fin D.k}
    {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hd : F.IsReadOn (D.w m) d) :
    D'.k = 1 ∧ ∃ m' : Fin D'.k, range D'.w = {D'.w m'} ∧ F.IsReadOn (D'.w m') (φ.symm.trans d) ∧
      ∀ {V : Body F} {n : ℕ} {γ : Fin n → Circle → D.Surface} {γ' : Fin n → Circle → D'.Surface},
        MOV.IsSystem (range D'.w) γ' → MOV.SystemsJoined (range D'.w) (fun i => φ ∘ γ i) γ' →
        V.IsReadBy d γ → V.IsReadBy (φ.symm.trans d) γ' := by
  have hk' : D'.k = 1 := (k_eq_of_image φ.injective.injOn hw).symm.trans hk
  obtain ⟨m', hm'⟩ : φ (D.w m) ∈ range D'.w := hw ▸ mem_image_of_mem _ (mem_range_self m)
  have hr : range D'.w = {D'.w m'} := range_w_eq_singleton hk' D'.w m'
  have hd' : F.IsReadOn (D'.w m') (φ.symm.trans d) := by
    refine BasedSurface.IsReadOn.comp ?_ (MOV.isOrientationPreservingOn_symm hφ)
    rwa [hm', φ.symm_apply_apply]
  refine ⟨hk', m', hr, hd', fun {V n γ γ'} hγ' hj ⟨a, ha, hra⟩ => ?_⟩
  have h1 : V.IsReadBy (φ.symm.trans d) fun i => φ ∘ γ i := ⟨a, ha, fun i => by
    rw [hra, ← range_comp, ← range_comp]
    exact congrArg range (funext fun t => congrArg d (φ.symm_apply_apply _).symm)⟩
  exact h1.of_systemsJoined hd'.map_point (hr ▸ hγ') (hr ▸ hj)

/-- The circles of a diagram with one basepoint and other names for the indices are systems. -/
theorem isSystem_cast (hk : D.k = 1) {n : ℕ} (h : n = D.d) :
    MOV.IsSystem (range D.w) (fun i => D.lower (Fin.cast h i)) ∧
      MOV.IsSystem (range D.w) fun i => D.upper (Fin.cast h i) := by
  subst h
  exact ⟨union_empty (range D.w) ▸ MOV.isSystem_lower hk fun _ => disjoint_empty _,
    union_empty (range D.w) ▸ MOV.isSystem_upper hk fun _ => disjoint_empty _⟩

/-- **Level diagrams** are read on one based surface, with the same handlebodies. -/
theorem exists_isReadBy_of_areLevel (hk : D.k = 1) (h : AreLevel D D') {m : Fin D.k}
    {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hd : F.IsReadOn (D.w m) d) :
    ∃ (m' : Fin D'.k) (d' : D'.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F), F.IsReadOn (D'.w m') d' ∧
      (∀ {V : Body F}, V.IsReadBy d D.lower → V.IsReadBy d' D'.lower) ∧
      ∀ {X : Body F}, X.IsReadBy d D.upper → X.IsReadBy d' D'.upper := by
  obtain ⟨hdd, φ, hφ, hw, hl, hu⟩ := h
  obtain ⟨hk', m', -, hd', key⟩ := exists_isReadOn_of_image hk hφ hw hd
  exact ⟨m', _, hd', fun h => .of_cast hdd (key (isSystem_cast hk' hdd).1 hl h),
    fun h => .of_cast hdd (key (isSystem_cast hk' hdd).2 hu h)⟩

end FurtherProofs.FloerNaturality

end
