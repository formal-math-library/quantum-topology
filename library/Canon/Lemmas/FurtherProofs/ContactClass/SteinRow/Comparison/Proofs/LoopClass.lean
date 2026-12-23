/-
Thin ribbons about loops which an isotopy brings into a page lead to a contact diagram.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SmallUnknotSingly
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.LoopIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.ColumnDisc
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.LoopDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.ContactVertex
import Canon.Lemmas.FurtherProofs.ContactClass.SurfacePage.Proofs.DiagramPage

/-!
# Thin ribbons about loops

An isotopy brings loops on a Heegaard surface into a page of an open book, where they cross the
strips of the book once each, and the surface to one that has a common bend with the surface of the
book off the loops.  Then the vertices on the first surface with a thin ribbon about the loops as a
free page lead to a contact diagram.

## Main results

* `FurtherProofs.ContactClass.IsStripBook.exists_contactDiagram_of_loopSystem`: a contact diagram
  whose circles cross the loops.
* `FurtherProofs.ContactClass.eventually_leadsToContact`: the thin ribbons.

Route: the thin ribbons are free pages of the contact diagram, too.
-/

open Set Function Filter Topology FloerAnalysis HeegaardFloer Manifold3
open Isotopy (bandDeriv)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {n d m : ℕ} [NeZero d] {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {T' : Knot.Tube L} {δ : ℝ}
  {F : Fin d → ℝ × ℝ → M} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : Fin d → ℝ → S} {w : S} {χ : ℂ → S} {a : Fin d × Bool → ℂ} {T : Fin d → ℝ × ℝ → S}
  {W : Set S} {s₀ u₀ : Fin d → ℝ}

omit [CompactSpace M] [ConnectedSpace M] in
/-- Generators with a common point on every lower circle are equal. -/
theorem eq_of_mem_lower {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}
    {x y : D.Generator} {q : Fin (D.genus + 1 - 1) → D.Surface} (hq : ∀ i, q i ∈ range (D.lower i))
    (hx : ∀ i, q i ∈ SymmetricProductSpace.points x.1)
    (hy : ∀ i, q i ∈ SymmetricProductSpace.points y.1) : x = y := by
  obtain ⟨hl, -, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have key : ∀ z : D.Generator, (∀ i, q i ∈ SymmetricProductSpace.points z.1) →
      SymmetricProductSpace.mk q = z.1 := fun z hz => by
    obtain ⟨p, hp, hpz⟩ := z.2.1
    rw [← hpz]
    refine congrArg _ (funext fun i => ?_)
    have h := hz i
    rw [← hpz, SymmetricProductSpace.mem_points_mk] at h
    obtain ⟨k, hk⟩ := h
    obtain rfl : k = i := by_contra fun hne =>
      disjoint_left.1 (hl.disjoint hne) (hp k) (hk ▸ hq i)
    exact hk.symm
  exact Subtype.ext ((key x hx).symm.trans (key y hy))

/-- **A contact diagram for loops on a surface** which a map `φ` takes to a page. -/
theorem IsStripBook.exists_contactDiagram_of_loopSystem (hF : IsStripBook o T' ρ δ F)
    (hK : IsSupportingOpenBook o α L ρ) (hg : IsLoopSystem (E := ℂ) g w χ a T)
    (hT : ∀ k, 0 < signedArea (bandDeriv (T k) (1 / 2, 0) ((1 : ℝ), (0 : ℝ)))
      (bandDeriv (T k) (1 / 2, 0) ((0 : ℝ), (1 : ℝ))))
    {φ : S → M} (hφ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ φ) (hφi : Injective φ)
    (hφ' : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) φ p))
    -- near the loops the surface is in the page
    (hW : IsOpen W) (hgW : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, g k u ∈ W)
    (hWρ : ∀ p ∈ W, ρ (φ p) = -1 ∧ φ p ∉ (⋃ i, range (L i)) ∧
      ∀ (a b : ℂ) (v : TangentSpace (𝓡 3) (φ p)), 0 < (conj a * b).im →
        (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (φ p) v) = -Complex.I →
        IsPositiveTriple o (φ p) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) φ p a) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) φ p b) v)
    -- the loops cross the strips
    (h0 : ∀ k, s₀ k ∈ Ioo (0 : ℝ) 1 ∧ u₀ k ∈ Ioo (0 : ℝ) 1 ∧ F k (s₀ k, 0) = φ (g k (u₀ k)))
    (huniq : ∀ j k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, F j (s, 0) = φ (g k u) →
      j = k ∧ u = u₀ k)
    (htr : ∀ k (a : ℝ), (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => φ (g k u)) (u₀ k) (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3)) ≠ a • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F k) (s₀ k, 0) ((1 : ℝ), (0 : ℝ)))
    {c : Fin d → ℝ} (hc : ∀ k, 0 < c k) :
    ∃ (D : AnalyticDiagram (-o)) (x : D.Generator) (a : Fin d ≃ Fin (D.genus + 1 - 1)),
      IsContactDiagram o α D x ∧ D.inclusion D.basepoint = φ w ∧
      D.upperBody = {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im} ∧
      (∀ (v : ∀ q : M, TangentSpace (𝓡 3) q)
        (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v), (∀ q, 0 < α q fun _ => v q) →
          x ∈ D.spinGenerators (Manifold.VectorFieldClass.mk v hv)) ∧
      (∀ i k, ∀ u ∈ Icc (0 : ℝ) 1,
        (φ (g k u) ∈ range (D.inclusion ∘ D.lower (a i)) ↔ i = k ∧ u = 1 / 2) ∧
        (φ (g k u) ∈ range (D.inclusion ∘ D.upper (a i)) ↔ i = k ∧ u = 1 / 2)) ∧
      (∀ k, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)),
        (φ (T k p) ∈ range (D.inclusion ∘ D.upper (a k)) ↔ p.2 = 0) ∧
        (φ (T k p) ∈ range (D.inclusion ∘ D.lower (a k)) ↔ p.2 = c k * (p.1 - 1 / 2))) ∧
      ∀ k, ∃ q ∈ SymmetricProductSpace.points x.1, D.inclusion q = φ (T k (1 / 2, 0)) := by
  have hφd : ∀ p, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) φ p := fun p => hφ.mdifferentiableAt (by simp)
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  -- the loops in the page for all times
  obtain ⟨g', hg', hgW', hgg⟩ := hg.exists_forall_mem hW (iUnion_subset fun k => by
    rintro _ ⟨u, hu, rfl⟩
    exact hgW k u hu)
  have hw : w ∈ W := hg'.apply_zero 0 ▸ hgW' 0 0
  choose e he heT using hg'.exists_apply_half
  have hE : ∀ k, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (φ ∘ T k) p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (φ ∘ T k) p) ∧ ρ ((φ ∘ T k) p) = -1 ∧
        (φ ∘ T k) p ∉ ⋃ i, range (L i) := fun k => by
    obtain ⟨Φ, hΦ, hΦT⟩ := hg.isLocalDiffeomorphAt_strip k
    filter_upwards [Φ.open_source.mem_nhds hΦ, (hg.isLocalDiffeomorphAt_strip
      k).contMDiffAt.continuousAt.eventually_mem (hW.mem_nhds (hg'.apply_half k ▸ hgW' k _))]
      with p hp hpW
    have hTp : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (T k) p := ⟨Φ, hp, hΦT⟩
    refine ⟨(hφ _).comp p hTp.contMDiffAt, ?_, (hWρ _ hpW).1, (hWρ _ hpW).2.1⟩
    rw [mfderiv_comp p (hφd _) (hTp.mdifferentiableAt (by simp))]
    exact (hφ' _).comp (hTp.mfderivToContinuousLinearEquiv (by simp)).injective
  obtain ⟨D, x, j, hx, hDw, -, hup, hspin, hcross, hlines, hpts⟩ :=
    hF.exists_contactDiagram (γ := fun k u => φ (g' k u)) hK ⟨(hWρ w hw).1, (hWρ w hw).2.1⟩
      (fun k => hφ.comp (hg'.contMDiff k)) (fun k u h => hg'.mfderiv_ne_zero k u (hφ' _
        (((mfderiv_comp_apply u (hφd _) ((hg'.contMDiff k).mdifferentiableAt (by simp))
          (1 : ℝ)).symm.trans h).trans (map_zero _).symm)))
      (fun k u => ⟨(hWρ _ (hgW' k u)).1, (hWρ _ (hgW' k u)).2.1⟩)
      (fun k => congrArg φ (hg'.apply_zero k))
      (fun i k u hu v hv h => hg'.eq_of_eq i k u hu v hv (hφi h))
      (fun k => (h0 k).1) (fun k => (h0 k).2.1)
      (fun k => (h0 k).2.2.trans (congrArg φ (hgg k (Ioo_subset_Icc_self (h0 k).2.1)).symm))
      (fun j k s hs u hu h => huniq j k s hs u hu (h.trans (congrArg φ (hgg k hu))))
      (fun k a => by
        have h1 : (fun u => φ (g' k u)) =ᶠ[𝓝 (u₀ k)] fun u => φ (g k u) :=
          eventually_of_mem (Icc_mem_nhds (h0 k).2.1.1 (h0 k).2.1.2) fun u hu =>
            congrArg φ (hgg k hu)
        rw [h1.mfderiv_eq]
        exact htr k a)
      hE (fun k v hv => by
        have hTd := (hg.isLocalDiffeomorphAt_strip k).mdifferentiableAt (by simp)
        refine (congrArg₂ (fun a b => IsPositiveTriple o _ a b v)
          (mfderiv_comp_apply _ (hφd _) hTd ((1 : ℝ), (0 : ℝ)))
          (mfderiv_comp_apply _ (hφd _) hTd ((0 : ℝ), (1 : ℝ)))).mpr
            ((hWρ _ (hg'.apply_half k ▸ hgW' k _)).2.2 _ _ v ?_ hv)
        exact (hT k).trans_eq (FloerAnalysis.Surgery.im_conj_mul_eq_signedArea _ _).symm)
      he (fun k => (heT k).mono fun u hu => congrArg φ hu) hc
  refine ⟨D, x, j, hx, hDw, hup, hspin, fun i k u hu => ?_, hlines, fun k => ?_⟩
  · have h1 := hcross i k u hu
    rwa [hgg k hu] at h1
  · obtain ⟨q, hq, h1⟩ := hpts k
    exact ⟨q, hq, h1.trans (congrArg φ (hg'.apply_half k))⟩

variable [RiemannSurface S]

/-- **Thin ribbons about loops** which an isotopy `ψ` brings into a page of an open book lead to a
contact diagram of the structure that the book supports. -/
theorem eventually_leadsToContact
    (hK : IsSupportingOpenBook o α L ρ) {b : ∀ q : M, TangentSpace (𝓡 3) q}
    (hb : IsBookField L ρ b) (hbr : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b)
    {ι : S → M} {H₁ H₂ : Set M} (hι : IsSurfaceComplexStructure (-o) m H₁ H₂ ι)
    (hg : IsLoopSystem (E := ℂ) g w χ a T)
    (hT : ∀ k, 0 < signedArea (bandDeriv (T k) (1 / 2, 0) ((1 : ℝ), (0 : ℝ)))
      (bandDeriv (T k) (1 / 2, 0) ((0 : ℝ), (1 : ℝ))))
    {U : Set S} {ε r : ℝ} {f : S → ℝ}
    (hf : IsSurfaceRibbon (E := ℂ) T (⋃ k, g k '' Icc 0 1) U ε r f) (hr : 0 < r) (hε : 0 < ε)
    -- near the loops the surface goes to the page
    {ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ)
    (hW : IsOpen W) (hgW : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, g k u ∈ W)
    (hWρ : ∀ p ∈ W, ρ (ψ 1 (ι p)) = -1 ∧ ψ 1 (ι p) ∉ (⋃ i, range (L i)) ∧
      ∀ (a b : ℂ) (v : TangentSpace (𝓡 3) (ψ 1 (ι p))), 0 < (conj a * b).im →
        (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (ψ 1 (ι p)) v) = -Complex.I →
        IsPositiveTriple o (ψ 1 (ι p)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun q => ψ 1 (ι q)) p a)
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun q => ψ 1 (ι q)) p b) v)
    -- the loops cross the strips
    (hF : IsStripBook o T' ρ δ F)
    (h0 : ∀ k, s₀ k ∈ Ioo (0 : ℝ) 1 ∧ u₀ k ∈ Ioo (0 : ℝ) 1 ∧ F k (s₀ k, 0) = ψ 1 (ι (g k (u₀ k))))
    (huniq : ∀ j k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      F j (s, 0) = ψ 1 (ι (g k u)) → j = k ∧ u = u₀ k)
    (htr : ∀ k (a : ℝ), (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => ψ 1 (ι (g k u))) (u₀ k) (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3)) ≠ a • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F k) (s₀ k, 0) ((1 : ℝ), (0 : ℝ)))
    -- the surfaces have a common bend off the loops
    {O : Set M} (hO : IsOpen O) (hgO : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ψ 1 (ι (g k u)) ∈ O)
    (hOC : ∀ C ⊆ O, IsClosed C → ∃ V, HandleCalculus.IsBendOff C
      {x | x ∉ (⋃ i, range (L i)) ∧ (ρ x).im < 0} V ∧ IsMovedFixing C V (ψ 1 '' H₂ᶜ)) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ v : FloerVertex (reversedBased o (ι w)) Flavour.hat
        (Manifold.VectorFieldClass.mk b hbr), v.diagram.upperBody = H₂ →
      HasFreePage v.diagram (ι '' {x ∈ U | f x < τ}) (fun k => ι ∘ ribbonStrip (T k) 2 τ) →
      LeadsToContact α (ι '' {x ∈ U | f x < τ}) (fun k => ι ∘ ribbonStrip (T k) 2 τ) v := by
  have hφ : IsSurfaceComplexStructure (-o) m (ψ 1 '' H₁) (ψ 1 '' H₂) fun q => ψ 1 (ι q) :=
    isSurfaceComplexStructure_map hι (ψ 1) ((-o).preserves_of_diffeomorph_family ψ hψ.1 hψ.2.1 1)
  obtain ⟨D, x, j, hx, hDw, hup, hspin, hcross, hlines, hpts⟩ :=
    hF.exists_contactDiagram_of_loopSystem hK hg hT hφ.contMDiff hφ.isEmbedding.injective
      hφ.injective_mfderiv hW hgW hWρ h0 huniq htr (c := fun _ => 2) fun _ => two_pos
  set φ : S → M := fun q => ψ 1 (ι q)
  -- a neighbourhood of the loops and the isotopy back to the bend
  have hφc : Continuous φ := hφ.contMDiff.continuous
  have hΓ : IsCompact (φ '' ⋃ k, g k '' Icc 0 1) := (isCompact_iUnion fun k =>
    isCompact_Icc.image (hg.contMDiff k).continuous).image hφc
  have hΓO : φ '' (⋃ k, g k '' Icc 0 1) ⊆ O := by
    rintro _ ⟨_, hp, rfl⟩
    obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hp
    exact hgO k u hu
  obtain ⟨C, hC, hΓC, hCO⟩ := exists_compact_between hΓ hO hΓO
  obtain ⟨V, hV, hVm⟩ := hOC C hCO hC.isClosed
  obtain ⟨η, hη, hηC, hηV⟩ := hVm.symm
  let Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := fun t => (ψ t).trans (η t)
  have hΘ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) Θ := isotopy_trans hψ hη
  have hΘφ : ∀ q, φ q ∈ C → Θ 1 (ι q) = φ q := fun q hq => hηC 1 _ hq
  have hΘV : Θ 1 '' H₂ᶜ = V := (image_comp (η 1) (ψ 1) H₂ᶜ).trans hηV
  have hup' : D.upperBody = {y | y ∉ (⋃ i, range (L i)) ∧ (ρ y).im < 0}ᶜ := by
    rw [hup]
    ext y
    simp only [mem_ofPred_eq, mem_compl_iff, not_and, not_lt, or_iff_not_imp_left]
  have hD : ∀ᶠ y in 𝓝ˢ (φ '' ⋃ k, g k '' Icc 0 1), y ∈ D.upperBody ↔ y ∈ ψ 1 '' H₂ := by
    refine eventually_of_mem (isOpen_interior.mem_nhdsSet.2 hΓC) fun y hy => ?_
    have hyC := interior_subset hy
    obtain ⟨c, -, hcC, -, -, hc⟩ := hV
    have h1 : y ∈ ψ 1 '' H₂ᶜ ↔ y ∈ V := by
      rw [← hηV, ← Injective.mem_set_image (f := η 1) (η 1).injective, hηC 1 y hyC]
    rw [hup', ← compl_compl (ψ 1 '' H₂), mem_compl_iff, mem_compl_iff,
      ← image_compl_eq (f := ψ 1) (ψ 1).bijective, h1, hc y (disjoint_right.1 hcC hyC)]
  -- the vertex of the contact diagram
  have hwC : φ w ∈ C := interior_subset (hΓC (mem_image_of_mem φ
    (mem_iUnion.2 ⟨0, 0, by simp, hg.apply_zero 0⟩)))
  obtain ⟨J, hJ⟩ := FloerTheory.GenericPaths.nonempty_genericPaths (D := D)
  let n : FloerVertex (reversedBased o (Θ 1 (ι w))) Flavour.hat
      (Manifold.VectorFieldClass.mk b hbr) :=
    ⟨D, J, hDw.trans (hΘφ w hwC).symm, ⟨fun h => absurd h (by simp [Flavour.hat]), fun _ =>
      AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible
        (isAdmissible_of_isContactDiagram hx) _⟩, hJ⟩
  have hs : x ∈ D.spinGenerators (Manifold.VectorFieldClass.mk b hbr) := by
    obtain ⟨v, hv, hαv⟩ := exists_field_pos (o := o) (α := α) (by
      obtain ⟨-, -, α', ⟨-, -, A, -, hA, rfl, -⟩, -⟩ := hK
      exact hA 0)
    exact mk_eq_mk_of_isSupportingOpenBook hK hv hbr hαv hb ▸ hspin v hv hαv
  -- thin ribbons
  have hTC : ∀ k, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), φ (T k p) ∈ C := fun k => by
    have h1 : φ (T k (1 / 2, 0)) ∈ interior C := hΓC (mem_image_of_mem φ
      (mem_iUnion.2 ⟨k, 1 / 2, by norm_num, hg.apply_half k⟩))
    exact ((hφc.continuousAt.comp (hg.isLocalDiffeomorphAt_strip k).contMDiffAt.continuousAt
      ).eventually_mem (isOpen_interior.mem_nhds h1)).mono fun p hp => interior_subset hp
  filter_upwards [hg.eventually_hasFreePage hf hr hε (fun _ => two_pos)
      (fun k => hasLocalDegree_of_signedArea_pos (hg.isLocalDiffeomorphAt_strip k) (hT k)) hφ hD hDw
      (fun i k u hu => (hcross i k u hu).1) (fun i k u hu => (hcross i k u hu).2)
      (fun k => (hlines k).mono fun p hp => hp.2) fun k => (hlines k).mono fun p hp => hp.1,
    eventually_all.2 fun k => eventually_ribbonStrip_mem two_pos (hTC k),
    hf.eventually_mem hε isClosed_univ (isOpen_interior.preimage hφc) (by
      rw [univ_inter]
      exact image_subset_iff.1 hΓC)] with τ h1 h2 h3 v hv hvp
  have hQ : Θ 1 '' (ι '' {x ∈ U | f x < τ}) = φ '' {x ∈ U | f x < τ} := by
    rw [image_image]
    exact image_congr fun q hq => hΘφ q (interior_subset (h3 q ⟨hq.1, mem_univ q⟩ hq.2.le))
  refine leadsToContact_of_isotopy hΘ hvp (n := n) hx hs ?_ ?_ (K := C) ?_
    hup' (U' := H₂ᶜ) (hv.trans (compl_compl _).symm) (hΘV.symm ▸ hV)
  · have h5 : ∀ k, Θ 1 (ι (ribbonStrip (T k) 2 τ (1 / 2))) = φ (g k (1 / 2)) := fun k =>
      (hΘφ _ (h2 k _ (by norm_num [Contact.closedStrip]))).trans <| congrArg φ <| by
        rw [hg.apply_half k]
        simp
    choose q hq h4 using hpts
    have h6 : ∀ k, D.inclusion (q k) = φ (g k (1 / 2)) := fun k =>
      (h4 k).trans (congrArg φ (hg.apply_half k).symm)
    have hD' : Injective D.inclusion := D.isDiagram.complexStructure.isEmbedding.injective
    refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 fun k =>
      ⟨q k, hq k, (h6 k).trans (h5 k).symm⟩)
    refine eq_of_mem_lower (q := q ∘ j.symm) (fun i => ?_) (fun i => ?_) fun i => hq _
    · obtain ⟨t, ht⟩ := ((hcross (j.symm i) (j.symm i) (1 / 2) (by norm_num)).1).2 ⟨rfl, rfl⟩
      rw [j.apply_symm_apply] at ht
      exact ⟨t, hD' (ht.trans (h6 _).symm)⟩
    · obtain ⟨p, hp, hpk⟩ := hy (j.symm i)
      obtain rfl : p = q (j.symm i) := hD' (hpk.trans ((h5 _).trans (h6 _).symm))
      exact hp
  · rw [hQ]
    exact h1.congr fun k z hz => hΘφ _ (h2 k z hz)
  · rw [hQ]
    refine hC.isClosed.closure_subset_iff.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    exact interior_subset (h3 q ⟨hq.1, mem_univ q⟩ hq.2.le)

end FurtherProofs.ContactClass
