import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Published2.AmbientIsotopy.Operations
import Canon.Published2.AmbientIsotopy.Supported

/-!
# Ambient isotopies with a compact set of moving points

The proofs on claspers use families of diffeomorphisms of a manifold that start at the identity,
together with a compact set of interior points outside of which they are stationary. Such a family
is an official ambient isotopy `Published2.AmbientIsotopy` with such a set, and the operations on
the two agree.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Published2.Links.SupportedIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The official ambient isotopy of a supported isotopy `ψ`: its track is `(t, x) ↦ (t, ψ t x)`. -/
def toAmbient (ψ : Clasper.SupportedIsotopy I M) : AmbientIsotopy I M where
  track :=
    { toFun := fun p => (p.1, ψ.toFun p.1 p.2)
      invFun := fun p => (p.1, ψ.invFun p.1 p.2)
      left_inv := fun p => by simp [ψ.left_inv]
      right_inv := fun p => by simp [ψ.right_inv]
      contMDiff_toFun := contMDiff_fst.prodMk ψ.contMDiff_toFun
      contMDiff_invFun := contMDiff_fst.prodMk ψ.contMDiff_invFun }
  fst_track _ := rfl
  track_zero x := Prod.ext rfl (ψ.map_zero x)

/-- The two isotopies have the same diffeomorphism at each time. -/
theorem stage_toAmbient (ψ : Clasper.SupportedIsotopy I M) (t : ℝ) :
    (toAmbient ψ).stage t = ψ.diffeo t :=
  rfl

/-- **A supported isotopy is an ambient isotopy with a compact set of interior points outside of
which no point moves.** -/
def equiv : Clasper.SupportedIsotopy I M ≃ {p : AmbientIsotopy I M × Set M // IsCompact p.2 ∧
    p.2 ⊆ I.interior M ∧ ∀ t, ∀ x ∉ p.2, p.1.stage t x = x} where
  toFun ψ := ⟨(toAmbient ψ, ψ.support), ψ.isCompact_support, ψ.support_subset_interior, ψ.fixed⟩
  invFun p :=
    { toFun := fun t => p.1.1.stage t
      invFun := fun t => (p.1.1.stage t).symm
      support := p.1.2
      left_inv := fun t => (p.1.1.stage t).symm_apply_apply
      right_inv := fun t => (p.1.1.stage t).apply_symm_apply
      contMDiff_toFun := p.1.1.contMDiff_stage
      contMDiff_invFun := p.1.1.contMDiff_stage_symm
      map_zero := fun x => by rw [p.1.1.stage_zero]; rfl
      isCompact_support := p.2.1
      support_subset_interior := p.2.2.1
      fixed := p.2.2.2 }
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext (AmbientIsotopy.ext_stage fun _ _ => rfl) rfl)

/-- **The ambient isotopies of supported isotopies are those with compact support in the interior of
the manifold.** -/
theorem exists_toAmbient_eq_iff {F : AmbientIsotopy I M} :
    (∃ ψ, toAmbient ψ = F) ↔ F.IsCompactlySupportedIn (I.interior M) :=
  ⟨by rintro ⟨ψ, rfl⟩; exact ⟨_, ψ.support_subset_interior, ψ.isCompact_support, ψ.fixed⟩,
    fun ⟨K, hK, hc, h⟩ => ⟨equiv.symm ⟨(F, K), hc, hK, h⟩, AmbientIsotopy.ext_stage fun _ _ => rfl⟩⟩

/-- The constant isotopies agree. -/
theorem toAmbient_refl : toAmbient (.refl : Clasper.SupportedIsotopy I M) = .refl I M :=
  AmbientIsotopy.ext_stage fun _ _ => rfl

/-- The inverse isotopies agree. -/
theorem toAmbient_symm (ψ : Clasper.SupportedIsotopy I M) :
    toAmbient ψ.symm = (toAmbient ψ).symm :=
  AmbientIsotopy.ext_stage fun _ _ => rfl

/-- The composites of two isotopies agree. -/
theorem toAmbient_trans (ψ φ : Clasper.SupportedIsotopy I M) :
    toAmbient (ψ.trans φ) = (toAmbient ψ).trans (toAmbient φ) :=
  AmbientIsotopy.ext_stage fun _ _ => rfl

/-- The isotopies in a new time agree. -/
theorem toAmbient_reparam (ψ : Clasper.SupportedIsotopy I M) {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s)
    (h0 : s 0 = 0) : toAmbient (ψ.reparam hs h0) = (toAmbient ψ).reparam s hs h0 :=
  AmbientIsotopy.ext_stage fun _ _ => rfl

end Published2.Links.SupportedIsotopy
