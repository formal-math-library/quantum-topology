/-
Diagrams modulo degenerate ones do not change when regions are squeezed.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.Proofs.BoxSqueezes
import Canon.Lemmas.FurtherProofs.BlobAction.SqueezedDiagrams

/-!
# Diagrams in small regions

The diagrams in a region, modulo degenerate ones, do not change when the region is squeezed.
Therefore they are the homotopy colimit of the diagrams in small regions.

## Main results

* `FurtherProofs.BlobAction.isSqueezeInvariant_regionClasses`: squeezing a region.
* `FurtherProofs.BlobAction.contractsBelow_regionClasses`: small regions.
-/

open MeasureTheory PLBlob PLTopology FurtherProofs.BlobGluing

universe w

namespace FurtherProofs.BlobAction

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]
  (U : LocalRelations S K) (C : Set (S.Field X.boundary)) {f : Region S X →o WithTop (Region S X)}
  (hf : ∀ v, f v = v)
include hf

/-- Squeezing a region does not change the diagrams in it, modulo degenerate ones. -/
theorem isSqueezeInvariant_regionClasses : IsSqueezeInvariant ((regionClasses U C).comp f) := by
  classical
  intro r r' h b b' H e hb he hbb hr
  obtain rfl : f = ⟨WithTop.some, fun _ _ h => WithTop.coe_le_coe.2 h⟩ :=
    OrderHom.ext _ _ (funext hf)
  have hx := r.isCut.mono (Finset.singleton_subset_iff.2 hb)
  have hbs := Finset.mem_singleton_self b
  have hres := SystemOfFields.restrict_eq
    (hr.restricts (t := id) isPL_id rfl he (hx.restricts hbs))
  refine bijective_res_regionClasses h hb ⟨H.push ∘ e, (isPart_push H).comp (isPart_homeo e), he⟩
    (by convert hbb) e.symm ?_ fun d hd => ?_
  · rw [hres, S.bd_map]
  · have hd' : S.map e (S.map e.symm d) = d :=
      S.restricts_homeo_iff.1 (S.restricts_map_symm e.symm d)
    have h1 := hr.replace_self hx he (c := S.map e.symm d)
      (by rw [hres, S.bd_map, S.bd_map, hd])
    rw [hd'] at h1
    obtain ⟨hxx, c, c', hc, hc', hcc⟩ := h1
    have h2 := hxx.bd_eq_restrict hc hc'
    rw [SystemOfFields.restrict_eq hc']
    obtain rfl := (SystemOfFields.restrict_eq hc).symm.trans
      (hx.restrict_replace_self (minimal_singleton b) hd.symm)
    exact ⟨h2, hcc.sub_mem U b.isBall_ball⟩

/-- **Diagrams in small regions.**  The diagrams in a region, modulo degenerate ones, are the
homotopy colimit of the diagrams in small regions. -/
theorem contractsBelow_regionClasses {μ : OuterMeasure X} (hμ : IsDiffuse μ) (v : Region S X) :
    ContractsBelow (((regionClasses U C).comp f).resolution (smallRegions μ)) v ⊤ :=
  contractsBelow_smallRegions
    (hasBoxSqueezes n.lt_succ_self (isSqueezeInvariant_regionClasses U C hf)) hμ v

end FurtherProofs.BlobAction
