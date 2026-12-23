/-
The parity of the signature of a surgery presentation of a 3-manifold with a framed link in it.
-/
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Diagram.MarkingLinking
import Canon.Lemmas.Kirby.TraceUnique
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.FurtherProofs.LaszloTransport.SurgeryNullity
import Canon.WRT.Pair

/-!
# The parity of the signature of a surgery presentation

Surgery on a framed link with `k` components whose linking matrix has the signature `σ` gives a
3-manifold whose first Betti number has the parity of `σ + k`.

## Main results

* `FurtherTheorems.IntegralForm.even_signature_add_of_isSurgery`: the parity of the signature.
* `FurtherTheorems.IntegralForm.exists_isSurgery_of_isPairDiagram`: the surgery link of a diagram of a
  3-manifold with a link in it.
-/

open scoped Manifold ContDiff
open Metric WRT

noncomputable section

namespace FurtherTheorems.IntegralForm

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- **The parity of the signature** of a framed link plus the number of its components is that of
the first Betti number of the result of surgery. -/
theorem even_signature_add_of_isSurgery
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : Kirby.IsSurgery L M o) (x : M) :
    Even (((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature + (n : ℤ) +
      (Module.finrank ℝ (Additive (FundamentalGroup M x) →+ ℝ) : ℤ)) := by
  obtain ⟨-, T', hT', e, -⟩ := h
  obtain ⟨T, hT, hf⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
  obtain ⟨r, s, hdet⟩ := Manifold3.exists_det_eq_one_of_isCoprime
    (p := fun _ : Fin n => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨oN, hs⟩ :=
    Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) T hT hdet
  obtain ⟨eN, -⟩ := Kirby.Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery hs
  obtain ⟨φ, hφ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ T 0 1 oN).1 hs
  obtain ⟨e'⟩ := Kirby.Trace.nonempty_homeomorph_boundary_of_sphereLinkingNumber_eq T' T
    fun i => (hT' i).trans (hf i).symm
  let Φ : M ≃ₜ (Manifold3.surgeryRegluing T _ _ r s hdet).Space := (e.trans e').trans eN.symm
  obtain ⟨k⟩ := hφ.nonempty_linearEquiv_ker (Φ x)
  let m : FundamentalGroup M x ≃* FundamentalGroup _ (Φ x) :=
    MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective Φ x)
  let c : (Additive (FundamentalGroup M x) →+ ℝ) ≃ₗ[ℝ]
      (Additive (FundamentalGroup _ (Φ x)) →+ ℝ) :=
    { toFun := fun f => f.comp (MulEquiv.toAdditive m.symm).toAddMonoidHom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => f.comp (MulEquiv.toAdditive m).toAddMonoidHom
      left_inv := fun f => AddMonoidHom.ext fun a => congrArg f (m.symm_apply_apply a.toMul)
      right_inv := fun f => AddMonoidHom.ext fun a => congrArg f (m.apply_symm_apply a.toMul) }
  rw [show L.framing = fun i => (T.corePair i).sphereLinkingNumber 0 1 from
    funext fun i => (hf i).symm]
  set B := (L.toLink.linkingMatrix fun i => (T.corePair i).sphereLinkingNumber 0 1).map
    (Int.cast : ℤ → ℝ)
  have hB : B.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [B, Matrix.map_apply, star_trivial]
    exact congrArg _ ((L.toLink.linkingMatrix_isSymm _).apply i j)
  have h1 := hB.posInertia_add_negInertia
  have h2 := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun, ← (c.trans k).finrank_eq] at h2
  refine ⟨B.posInertia + Module.finrank ℝ (Additive (FundamentalGroup M x) →+ ℝ), ?_⟩
  have h3 : Module.finrank ℝ (LinearMap.range B.mulVecLin) = B.rank := rfl
  simp only [Matrix.signature]
  omega

open Classical in
/-- A pair diagram presents the manifold as the result of surgery on a framed link, and the linking
matrix of its surgery components is that of the link. -/
theorem exists_isSurgery_of_isPairDiagram [IsManifold I ∞ M] {D : Diagram.PD} {oD : D.Orientation}
    {f : D.Component → ℤ} {c : D.Component → Bool} {Λ : Skein.FramedLink I M}
    (h : IsPairDiagram D oD f c M o Λ) :
    ∃ (k : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
      (ε : {a // c a = true} ≃ Fin k), Kirby.IsSurgery L M o ∧
        ∀ a b : {a // c a = true}, framedLinkingMatrix D oD f a b =
          L.toLink.linkingMatrix L.framing (ε a) (ε b) := by
  obtain ⟨k, l, L, T, e, g, hf, ⟨he, K, P, comp, par, hiso, hP, hm, hc, hfr⟩, hcol,
    ⟨φ, hφ, hg, hgo⟩, -⟩ := h
  choose ε hε using fun a : {a // c a = true} => (hcol a).1 a.2
  have hεb : Function.Bijective ε := by
    refine ⟨fun a b hab => Subtype.ext (he.1 ?_), fun i => ?_⟩
    · rw [hε, hε, hab]
    · obtain ⟨a, ha⟩ := he.2 (Fin.castAdd l i)
      refine ⟨⟨a, (hcol a).2 ⟨i, ha⟩⟩, Fin.castAdd_injective k l ?_⟩
      rw [← hε, ha]
  refine ⟨k, ⟨L.toLink.sublink (Fin.castAddEmb l), fun i => L.framing (Fin.castAdd l i)⟩,
    Equiv.ofBijective ε hεb, ⟨inferInstance, T.sublink (Fin.castAddEmb l), fun i => ?_, φ, g, hφ,
      hg, hgo⟩, fun a b => ?_⟩
  · rw [Knot.Tube.corePair_sublink]
    exact hf _
  · simp only [framedLinkingMatrix, Knot.Link.linkingMatrix, Matrix.of_apply,
      Equiv.ofBijective_apply]
    by_cases hab : a = b
    · rw [if_pos (congrArg _ hab), if_pos (congrArg ε hab), hfr, hε]
    · rw [if_neg fun h => hab (Subtype.ext h), if_neg (hεb.1.ne hab),
        Knot.Link.sphereLinkingNumber_sublink,
        hm.linking_eq hP (Equiv.ofBijective e he) hc fun h => hab (Subtype.ext h),
        ← Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso, Equiv.ofBijective_apply,
        Equiv.ofBijective_apply, hε, hε]
      rfl

end FurtherTheorems.IntegralForm

end
