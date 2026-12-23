/-
A closure of a sutured manifold whose seam is the identity on a handle.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.HandleMaps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.MarkedSum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.SeamReglue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.StandardHandle

/-!
# Closures with a handle

The auxiliary surface of a closure of a balanced sutured manifold may have any positive genus.  Its
handle lies in both of the closed surfaces that are identified, and the diffeomorphism between them
may be chosen to be the identity there.  So the closure contains the product of the handle and the
circle.

## Main results

* `MonopoleKnot.Sides.exists_seam_eqOn`: seams that are the identity on a given part of a
  torus.
* `MonopoleKnot.Sides.exists_seam_isHandle`: the closure.
-/

open Set Function
open scoped Manifold ContDiff
open Sutured (SuturedManifold)

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open AlgebraicTopology GaugeAnalysis.Closure InstantonKnot

attribute [local instance] finrank_real_complex_fact'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {K : BoundaryCollar M} {γ : SuturedManifold o} {h : ℕ} {d : Discs (h + 1) γ.numAnnuli}

/-- Disjoint discs exist in every open part of the standard surface. -/
theorem exists_discs_subset (g n : ℕ) {U : Set (Surface.standard g)} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ d : Discs g n, ∀ i w, d.disc i w ∈ U := by
  have := (isOfType_standard g).t2Space
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, -, hai, -, haU⟩ := exists_disc_subset (hU.mem_nhds hx)
  let p : Fin n → Surface.standard g := fun i => a (EuclideanSpace.single 0 (i : ℝ))
  have hp : Injective p := fun i i' h => Fin.ext (by simpa using congrArg (fun v => v 0) (hai h))
  obtain ⟨V, hV, hVd⟩ := (finite_range p).t2_separation
  choose b hbd hbi _ hbV using fun i => exists_disc_subset (A := Surface.standard g)
    (Filter.inter_mem (hU.mem_nhds (haU ⟨_, rfl⟩ : p i ∈ U)) ((hV (p i)).2.mem_nhds (hV (p i)).1))
  let c := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toDiffeomorph
  have hd : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (b i ∘ c) := fun i w =>
    (c.isLocalDiffeomorph w).comp _ _ (hbd i _)
  refine ⟨⟨fun i => b i ∘ c, fun i => (hd i).isLocalHomeomorph.isOpenEmbedding_of_injective
    ((hbi i).comp c.injective), hd, fun i i' h => ?_⟩, fun i w => (hbV i ⟨_, rfl⟩).1⟩
  exact (hVd ⟨i, rfl⟩ ⟨i', rfl⟩ (hp.ne h)).mono (range_subset_iff.2 fun w => (hbV i ⟨_, rfl⟩).2)
    (range_subset_iff.2 fun w => (hbV i' ⟨_, rfl⟩).2)

/-- **A seam that is the identity on a handle.**  If the standard surface is a torus with handles
put in for the point `p`, away from the discs, the diffeomorphism of the two surfaces may be the
identity on a given closed part of the torus. -/
theorem exists_seam_eqOn {p : Circle × Circle}
    {J : Circle × Circle → Surface.standard (h + 1)} (hJ : IsHandledTorus h {p} J)
    (hJd : ∀ x ≠ p, J x ∈ d.punctured) (B : Bulk K γ d) (E : EndSurface γ 1 γ.rPlus d)
    (E' : EndSurface γ (-1) γ.rMinus d)
    (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    (hχ : eulerCharacteristic γ.rPlus = eulerCharacteristic γ.rMinus)
    {C : Set (Circle × Circle)} (hC : IsClosed C) (hpC : p ∉ C) :
    ∃ φ : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S, (∀ x ∈ C, φ (E.kB (J x)) = E'.kB (J x)) ∧
      Nonempty (Seam B E E' φ) := by
  obtain ⟨T, _, _, _, ⟨e⟩⟩ := exists_euclideanCopy (I := (𝓡 1).prod (𝓡 1)) (n := 2) (by simp)
    (Circle × Circle)
  have hT := Surface.isOfType_torus.of_homeomorph e.toHomeomorph
  have := hT.t2Space
  have hp : ((1, 1) : Circle × Circle) ≠ p := fun h => by
    have := (hJ.neg p rfl).1.1
    rw [← h] at this
    exact this.not_ge zero_le_one
  -- the torus in both surfaces
  obtain ⟨b, hbd, hbi, hb0, hbC⟩ := exists_disc_subset (p := e p)
    ((e.toHomeomorph.isClosedMap _ (hC.union isClosed_singleton)).isOpen_compl.mem_nhds
      (show e p ∉ e '' (C ∪ {(1, 1)}) from fun ⟨x, hx, h⟩ => by
        obtain rfl := e.injective h
        exact hx.elim hpC fun h => hp h.symm))
  have hbx : ∀ x ∈ C ∪ {(1, 1)}, e x ∉ range b := fun x hx h => hbC h ⟨x, hx, rfl⟩
  have hne : ∀ {x}, x ≠ b 0 → e.symm x ≠ p := fun {x} hx h => hx (by
    rw [hb0, ← h]
    exact (e.apply_symm_apply x).symm)
  have hl : ∀ x ≠ b 0, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (J ∘ e.symm) x := fun x hx =>
    (e.symm.isLocalDiffeomorph x).comp _ _ (hJ.isLocalDiffeomorphAt _ (hne hx))
  obtain ⟨h, -, ⟨S⟩⟩ := GaugeAnalysis.Closure.exists_seam B E E' hb hχ (J (1, 1))
  have hj : IsPunctured b (E.kB ∘ J ∘ e.symm) := ⟨hbd, hbi, fun x hx y hy h => e.symm.injective
    (hJ.injOn (hne hx) (hne hy) (E.injOn_kB (hJd _ (hne hx)) (hJd _ (hne hy)) h)), fun x hx =>
      (hl x hx).comp _ _ (E.isLocalDiffeomorphAt_kB _ (hJd _ (hne hx)))⟩
  have hj' : IsPunctured b ((h.symm ∘ E'.kB) ∘ J ∘ e.symm) := ⟨hbd, hbi, fun x hx y hy h' =>
    e.symm.injective (hJ.injOn (hne hx) (hne hy) (E'.injOn_kB (hJd _ (hne hx)) (hJd _ (hne hy))
      (h.symm.injective h'))), fun x hx => (hl x hx).comp _ _
        ((E'.isLocalDiffeomorphAt_kB _ (hJd _ (hne hx))).comp _ _ (h.symm.isLocalDiffeomorph _))⟩
  -- the orientations
  have := E.connectedSpace γ.isSide_rPlus hb
  have := E.compactSpace γ.isSide_rPlus
  obtain ⟨o₀⟩ := nonempty_orientation_endSurface E B γ.isSide_rPlus
  obtain ⟨o₁, ho⟩ := exists_orientation_preservesAt o₀ S.orientation isPreconnected_Ioo
    S.isLocalDiffeomorphAt_jS
  have hx₀ : e (1, 1) ∉ range b := hbx _ (Or.inr rfl)
  have hl₀ := hl (e (1, 1)) fun h => hx₀ ⟨0, h.symm⟩
  have he₀ : e.symm (e (1, 1)) = (1, 1) := e.symm_apply_apply _
  have hk := E.isLocalDiffeomorphAt_kB _ (hJd _ hp)
  have hk' := (E'.isLocalDiffeomorphAt_kB _ (hJd _ hp)).comp _ _ (h.symm.isLocalDiffeomorph _)
  obtain ⟨oS, hoS⟩ : ∃ oS : Manifold.Orientation (𝓡 2) (Surface.standard _),
      oS.PreservesAt o₁ E.kB (J (1, 1)) := by
    rcases Manifold.Orientation.preservesAt_or_neg (Surface.standardOrientation _) o₁
      (hk.bijective_mfderiv (by simp)) with h | h
    exacts [⟨_, h⟩, ⟨_, h.of_neg_right⟩]
  obtain ⟨oT, hoT⟩ : ∃ oT : Manifold.Orientation (𝓡 2) T,
      oT.PreservesAt oS (J ∘ e.symm) (e (1, 1)) := by
    obtain ⟨oT, -⟩ := (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
      Surface.torusOrientation e).exists
    rcases Manifold.Orientation.preservesAt_or_neg oT oS (hl₀.bijective_mfderiv (by simp))
      with h | h
    exacts [⟨_, h⟩, ⟨_, h.of_neg_right⟩]
  obtain ⟨g₁, h₁, -⟩ := E.exists_isOfType B γ.isSide_rPlus hb
  obtain ⟨ψ, hψo, hψ⟩ := hj.exists_diffeomorph hj' hT h₁ h₁ (x₀ := e (1, 1)) (o := o₁) (o' := o₁)
    (oB := oT) (fun ⟨v, _, h⟩ => hx₀ ⟨v, h⟩)
    (Manifold.Orientation.PreservesAt.comp (f := J ∘ e.symm) (by simpa [he₀] using hoS) hoT
      (by simpa [he₀] using hk.contMDiffAt.mdifferentiableAt (by simp))
      (hl₀.contMDiffAt.mdifferentiableAt (by simp)))
    (Manifold.Orientation.PreservesAt.comp (f := J ∘ e.symm)
      (by simpa [he₀] using S.preservesAt_kB ho (hJd _ hp) hoS) hoT
      (by simpa [he₀] using hk'.contMDiffAt.mdifferentiableAt (by simp))
      (hl₀.contMDiffAt.mdifferentiableAt (by simp)))
  refine ⟨ψ.trans h, fun x hx => ?_, S.nonempty_trans (tori_eq_empty_of_meets_annuli hb) hψo⟩
  have := hψ (e x) fun ⟨v, _, h⟩ => hbx x (Or.inl hx) ⟨v, h⟩
  simp only [comp_apply, e.symm_apply_apply] at this
  exact (congrArg h this).trans (h.apply_symm_apply _)

/-- **A closure with a handle.**  A balanced sutured manifold has a closure whose auxiliary surface,
of any positive genus, has a handle on which the seam is the identity. -/
theorem exists_seam_isHandle (K : BoundaryCollar M) (hγ : γ.IsBalanced) (h : ℕ) :
    ∃ (d : Discs (h + 1) γ.numAnnuli) (B : Bulk K γ d) (E : EndSurface γ 1 γ.rPlus d)
      (E' : EndSurface γ (-1) γ.rMinus d) (φ : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S) (_ : Seam B E E' φ)
      (Q : Set (Surface.standard (h + 1))) (a b : Surface.standard (h + 1) → ℂ)
      (c : ℝ → Surface.standard (h + 1)),
      IsHandlePair Q a b c ∧ (∀ i w, d.disc i w ∉ Q) ∧ ∀ x ∈ Q, φ (E.kB x) = E'.kB x := by
  obtain ⟨p, J, hJ, O, hO, hOn, hOJ⟩ := exists_isHandledTorus_standard h
  obtain ⟨d₀, hd₀⟩ := exists_discs_subset (h + 1) γ.numAnnuli hO hOn
  obtain ⟨f, hf⟩ := exists_flip_preservesAt K γ d₀
  obtain ⟨B⟩ := exists_bulk_aux K γ d₀ f hf
  obtain ⟨E⟩ := exists_endSurface γ γ.isSide_rPlus (d₀.flip f)
  obtain ⟨E'⟩ := exists_endSurface γ γ.isSide_rMinus (d₀.flip f)
  have hd : ∀ x ≠ p, ∀ i w, (d₀.flip f).disc i w ≠ J x := fun x hx i w e =>
    disjoint_left.1 hOJ (hd₀ i _) ⟨x, hx, e.symm⟩
  obtain ⟨V, W, hV, hW, hCV, hpW, hVW⟩ := normal_separation
    (s := {x : Circle × Circle | 0 ≤ (x.1 : ℂ).re ∨ 0 ≤ (x.2 : ℂ).re}) (t := {p})
    ((isClosed_le (g := fun x : Circle × Circle => (x.1 : ℂ).re) continuous_const
      (by fun_prop)).union (isClosed_le (g := fun x : Circle × Circle => (x.2 : ℂ).re)
        continuous_const (by fun_prop))) isClosed_singleton (disjoint_singleton_right.2 fun hp =>
          hp.elim (hJ.neg p rfl).1.1.not_ge (hJ.neg p rfl).2.1.not_ge)
  rw [singleton_subset_iff] at hpW
  obtain ⟨φ, hφ, ⟨S⟩⟩ := exists_seam_eqOn hJ
    (fun x hx => (d₀.flip f).mem_punctured.2 fun i => hd x hx i 0) B E E' hγ.2.2 hγ.2.1
    hW.isClosed_compl (not_not.2 hpW)
  have hVp : Disjoint V {p} := hVW.mono_right (singleton_subset_iff.2 hpW)
  obtain ⟨a, b, c, habc⟩ := exists_isHandle hJ hV hVp hCV
  refine ⟨_, B, E, E', φ, S, J '' V, a, b, c, habc, ?_, ?_⟩
  · rintro i w ⟨x, hx, e⟩
    exact hd x (fun h => disjoint_left.1 hVp hx h) i w e.symm
  · rintro _ ⟨x, hx, rfl⟩
    exact hφ x fun h => disjoint_left.1 hVW hx h

end FurtherProofs.MonopoleKnot.Sides
