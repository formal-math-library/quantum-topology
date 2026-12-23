/-
Sections of line bundles on the moduli space of semistable bundles.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.AmpleGenerator
import Canon.Lemmas.FurtherProofs.BundleQuotient.Projective

/-!
# Sections of line bundles on the moduli space of semistable bundles

Let a reductive group have a representation with irreducible blocks whose trace form is a multiple
of an invariant form. A line bundle on the moduli space of semistable bundles that comes from a
power of a root of determinant bundles for this form has the same sections as this power over the
stack of all bundles.

## Main results

* `BundleQuotient.identifiesSections_of_isDeterminantRoot`
-/

noncomputable section

universe u v v' w w'

open CategoryTheory MonoidalCategory Limits CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands HopfAlgebra Polynomial StatementNotions
open AlgebraicGeometry.Scheme.Modules (pullbackSec)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCover)

/-- If one colimit of a stack is glued from the quotients of charts, so is every other. -/
theorem AlgebraicGeometry.QuotientCharts.Quotient.exists_eq_of_isColimit {k : Type u} [Field k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] {Y : Type w} [Category.{v} Y]
    {π : Y ⥤ Over (Spec (CommRingCat.of k))} {ι : Type u} {A : QuotientCharts H π ι}
    (Q : A.Quotient) {c : Cocone π} (hQ : IsColimit (⟨Q.pt, Q.q⟩ : Cocone π)) (hc : IsColimit c) :
    ∃ Q' : A.Quotient, (⟨Q'.pt, Q'.q⟩ : Cocone π) = c := by
  let u := hQ.coconePointUniqueUpToIso hc
  have : IsIso u.hom.left := inferInstanceAs (IsIso ((Over.forget _).map u.hom))
  refine ⟨⟨c.pt, c.ι, fun i ↦ Q.chart i ≫ u.hom, fun i ↦ ?_, fun i ↦ ?_, fun m ↦ ?_,
    fun i j s ↦ ?_⟩, rfl⟩
  · have := Q.isOpenImmersion i
    exact inferInstanceAs (IsOpenImmersion ((Q.chart i).left ≫ u.hom.left))
  · rw [← hQ.comp_coconePointUniqueUpToIso_hom hc, Q.q_obj]
    simp [u]
  · obtain ⟨m, rfl⟩ := u.hom.left.surjective m
    obtain ⟨i, x, rfl⟩ := Q.exists_mem_range m
    exact ⟨i, x, rfl⟩
  · exact Iff.trans ⟨fun ⟨x, hx⟩ ↦ ⟨x, u.hom.left.injective hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, congrArg u.hom.left hx⟩⟩ (Q.mem_range_iff i j s)

section Identified

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {L : StackModule π}
  {Z : Type w'} [Category.{v'} Z] {F : Z ⥤ Y} {X : Over B} {q : ∀ z, (F ⋙ π).obj z ⟶ X}
  {hq : ∀ {a b} (f : a ⟶ b), (F ⋙ π).map f ≫ q b = q a} {M : X.left.Modules} [M.IsQuasicoherent]
  {i : StackModule.ofQuasicoherent q hq M ≅ L.pullback F}

/-- If the sections of two modules are identified, their spaces are isomorphic, and corresponding
sections have the same zeros. -/
theorem AlgebraicGeometry.StackModule.IdentifiesQuasicoherent.exists_addEquiv
    (h : L.IdentifiesQuasicoherent F q hq M i) :
    ∃ e : Γ(M, ⊤) ≃+ L.sections, (∀ (r : Γ(B, ⊤)) s, e (X.hom.appTop.hom r • s) = r • e s) ∧
      ∀ s z, (e s).1 (F.obj z) = 0 ↔ pullbackSec (q z).left M ⊤ s = 0 := by
  let f (s : Γ(M, ⊤)) (z : Z) := (i.hom.app z).app ⊤ (pullbackSec (q z).left M ⊤ s)
  choose e he using fun s ↦ (h.2 s).exists
  have key (s) (σ : L.sections) (hσ : ∀ z, f s z = σ.1 (F.obj z)) : ⟨e s, (he s).1⟩ = σ :=
    Subtype.ext ((h.2 s).unique (he s) ⟨σ.2, hσ⟩)
  have hadd (s t) : (⟨e (s + t), (he (s + t)).1⟩ : L.sections) =
      ⟨e s, (he s).1⟩ + ⟨e t, (he t).1⟩ := key _ _ fun z ↦
    (congrArg ((i.hom.app z).app ⊤) (map_add (pullbackSec (q z).left M ⊤) _ _)).trans
      ((map_add ((i.hom.app z).app ⊤).hom _ _).trans
        (congrArg₂ (· + ·) ((he s).2 z) ((he t).2 z)))
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' (fun s ↦ ⟨e s, (he s).1⟩) hadd)
    ⟨fun s t hst ↦ ?_, fun σ ↦ ?_⟩, fun r s ↦ ?_, fun s z ↦ ?_⟩
  · exact (h.1 _ (he s).1).unique (he s).2 fun z ↦
      ((he t).2 z).trans (congrArg (fun σ : L.sections ↦ σ.1 (F.obj z)) hst.symm)
  · obtain ⟨s, hs, -⟩ := h.1 σ.1 σ.2
    exact ⟨s, key s σ hs⟩
  · refine key _ (r • ⟨e s, (he s).1⟩) fun z ↦ ?_
    refine (congrArg ((i.hom.app z).app ⊤) (Scheme.Modules.pullbackSec_smul _ _ _ _ _)).trans ?_
    refine (Scheme.Modules.Hom.app_smul (i.hom.app z) _ _).trans ?_
    rw [(he s).2 z]
    exact congrArg (fun f : (π.obj (F.obj z)).left ⟶ B ↦ f.appTop.hom r • e s (F.obj z))
      (Over.w (q z))
  · refine Iff.trans (Eq.congr_left ((he s).2 z).symm) ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · exact (congr((($(i.hom_inv_id)).app z).app ⊤ (pullbackSec (q z).left M ⊤ s))).symm.trans
        ((congrArg ((i.inv.app z).app ⊤) h0).trans (map_zero ((i.inv.app z).app ⊤).hom))
    · exact (congrArg ((i.hom.app z).app ⊤) h0).trans (map_zero ((i.hom.app z).app ⊤).hom)

end Identified

/-- **Sections on the moduli space of semistable bundles**: a line bundle on it whose inverse image
is that of a power of a root of determinant bundles has the same sections as this power. -/
theorem BundleQuotient.identifiesSections_of_isDeterminantRoot {H : Type} [CommRing H]
    [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H] [ConnectedSpace (PrimeSpectrum H)]
    {X : Over (Spec (.of ℂ))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
    (hG : IsReductive ℂ H) (hline : ∀ T T' : TwoChartTorsor H C.toTwoChartCurve ℂ,
      ∃ F : TwoChartTorsor H C.toTwoChartCurve ℂ[X],
        Nonempty (TwoChartTorsor.Hom (aeval (0 : ℂ)) F T) ∧
          Nonempty (TwoChartTorsor.Hom (aeval (1 : ℂ)) F T'))
    {V : BlockRepresentation ℂ H} (hV : V.IsIrreducible) {I : Type}
    {x : I → Bun X ((Spec (.of H)).asOver (Spec (.of ℂ)))} (hx : IsSmoothCover Bun.toBase x)
    {β : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
    {L : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of ℂ))))}
    (hL : FurtherNotions.IsDeterminantRoot X β L) {m : ℕ} (hm : 0 < m)
    (htr : (FDComod.ofMatrix V.c V.isComatrix).traceForm = m • β)
    {P : ObjectProperty (Bun X ((Spec (.of H)).asOver (Spec (.of ℂ))))}
    (hP : P = Bun.HasSemistableAdjoint) {c : Cocone (P.ι ⋙ Bun.toBase)} (hc : IsModuliSpace c)
    [CompactSpace (analyticPoints c.pt)] {N : c.pt.left.Modules} (hN : N.IsInvertible) (n : ℕ)
    (i : StackModule.ofScheme c.ι.app c.w N ≅ (L.tensorPow n).pullback P.ι) :
    (L.tensorPow n).IdentifiesSections P.ι c.ι.app c.w N i := by
  subst hP
  have : Algebra.Smooth ℂ H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨T, M, hM⟩ := exists_model_hasSemistableAdjoint H C hG
  obtain ⟨D, rfl, -, hD⟩ := exists_detectsSemistable C hG hV 0
  obtain ⟨l, w, h⟩ := (hD.2 T M).1 hM
  obtain ⟨L', _, _, g, ν, ι, _, l, A, Q, -, hν, -, -, hA, hatlas, -, hfp, hQ, -⟩ :=
    D.exists_quotient hD hμ hline h
  obtain ⟨Q', rfl⟩ := Q.exists_eq_of_isColimit hQ.nonempty_isColimit.some hc.nonempty_isColimit.some
  have := hN.isQuasicoherent
  have (j : ι) : Algebra.FiniteType ℂ (A.B j) := have := (hfp j).1; inferInstance
  have := Q'.locallyOfFiniteType hν
  have : QuasiCompact Q'.pt.hom := (quasiCompact_iff_compactSpace _).2 Q'.compactSpace
  have : UniversallyClosed Q'.pt.hom := universallyClosed_of_compactSpace
  exact Q'.identifiesQuasicoherent hatlas hν (N.orZero_eq.symm ▸ hN) (fun σ hσ ↦
    existsUnique_extension_of_isDeterminantRoot hG hline hV M hM hx hL hm htr hc n hσ) i
