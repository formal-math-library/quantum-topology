/-
The spheres carried to the sphere of a handle step by what extends.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Replacement
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Shell
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Step.Data

/-!
# The orbit of the sphere of a handle step

If every non-separating sphere disjoint from the sphere `S` of a handle step is the image of `S`
under a diffeomorphism which extends, then so is every non-separating sphere.  It follows that
non-separating spheres are carried to one another preserving orientations, and, if every
diffeomorphism extends over `W'`, that every diffeomorphism extends over `W`.

## Main definitions

* `HandleCalculus.HandleStep.orbit`: the images of the sphere under what extends.

## Main results

* `HandleCalculus.HandleStep.mem_orbit`
* `HandleCalculus.HandleStep.isSphereTransitive`
* `HandleCalculus.HandleStep.extends_all`
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]
  {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
  [IsManifold (𝓡∂ 4) ∞ W']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E3 M'] [IsManifold (𝓡 3) ∞ M']
  {j : M → W} {j' : M' → W'}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The image of a non-separating set under a diffeomorphism does not separate. -/
theorem isPreconnected_compl_image (g : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) {X : Set M} (hX : IsPreconnected Xᶜ) :
    IsPreconnected (g '' X)ᶜ := by
  rw [← image_compl_eq (f := ⇑g) g.bijective]
  exact hX.image _ g.continuous.continuousOn

omit [IsManifold (𝓡 3) ∞ M] in
/-- The middle of an image collar. -/
theorem core_comp (g : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (c : S2 × ℝ → M) : core (g ∘ c) = g '' core c := by
  rw [core, core, ← range_comp]
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The inverse takes an image back. -/
theorem symm_image_image_diffeomorph (g : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (X : Set M) :
    g.symm '' (g '' X) = X := by
  simp [image_image]

namespace HandleStep

variable (D : HandleStep j j')

/-- The images of the sphere under the diffeomorphisms which extend. -/
def orbit : Set (Set M) := {X | ∃ g : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Extends j g ∧ g '' core D.c = X}

omit [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡∂ 4) ∞ W']
  [IsManifold (𝓡 3) ∞ M'] in
/-- An image of a member under what extends is a member. -/
theorem image_mem_orbit {g : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hg : Extends j g) {X : Set M}
    (hX : X ∈ D.orbit) : g '' X ∈ D.orbit := by
  obtain ⟨g', hg', rfl⟩ := hX
  exact ⟨g'.trans g, hg'.trans hg, by rw [image_image]; rfl⟩

omit [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡∂ 4) ∞ W']
  [IsManifold (𝓡 3) ∞ M'] in
/-- A preimage of a member under what extends is a member. -/
theorem mem_orbit_of_image_mem {g : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hg : Extends j g) {X : Set M}
    (hX : g '' X ∈ D.orbit) : X ∈ D.orbit := by
  have h := D.image_mem_orbit hg.symm hX
  rwa [symm_image_image_diffeomorph] at h

omit [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡∂ 4) ∞ W']
  [IsManifold (𝓡 3) ∞ M'] in
/-- The sphere itself is a member. -/
theorem core_mem_orbit : core D.c ∈ D.orbit := ⟨_, Extends.refl j, image_id _⟩

variable [T2Space W] [CompactSpace W] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

omit [IsManifold (𝓡∂ 4) ∞ W'] [IsManifold (𝓡 3) ∞ M'] in
/-- If the non-separating spheres disjoint from the sphere are members, so are all. -/
theorem mem_orbit (hj : IsBoundaryMap j) (oM : Canon.ManifoldOrientation (𝓡 3) M)
    (hkey : ∀ c : S2 × ℝ → M, IsSphereChart c → Disjoint (core c) (core D.c) →
      IsPreconnected (core c)ᶜ → core c ∈ D.orbit)
    {cX : S2 × ℝ → M} (hX : IsSphereChart cX) (hXc : IsPreconnected (core cX)ᶜ) :
    core cX ∈ D.orbit := by
  have hnonsep : ∀ c : S2 × ℝ → M, IsSphereChart c → core c ∈ D.orbit →
      IsPreconnected (core c)ᶜ := fun c _ ⟨g, _, hg⟩ =>
    hg ▸ isPreconnected_compl_image g D.isPreconnected_compl
  have hclosed : ∀ c c' : S2 × ℝ → M, IsSphereChart c → IsSphereChart c' → core c ∈ D.orbit →
      Disjoint (core c) (core c') → IsPreconnected (core c')ᶜ → core c' ∈ D.orbit := by
    rintro c c' - hc' ⟨g, hg, hgc⟩ hd hns
    refine D.mem_orbit_of_image_mem hg.symm ?_
    rw [← core_comp]
    refine hkey _ (hc'.comp_diffeomorph g.symm) ?_
      ((core_comp g.symm c').symm ▸ isPreconnected_compl_image g.symm hns)
    rw [core_comp, ← symm_image_image_diffeomorph g (core D.c)]
    exact disjoint_image_of_injective g.symm.injective (hgc.symm ▸ hd.symm)
  obtain ⟨t, c, -, hc, hc𝒪, hmiss⟩ := exists_replacement oM hclosed hnonsep D.isSphereChart
    D.core_mem_orbit hX
  obtain ⟨c', hc', h0, -, -⟩ := hX.exists_squeeze t one_pos
  have hcore : core c' = range fun v => cX (v, t) := congrArg range (funext h0)
  obtain ⟨h, hh, hhe⟩ := hX.exists_isIsotopicToIdIn_level t
  obtain ⟨Φ, rfl⟩ := hh.exists_diffeomorph
  have himg : core c' = Φ '' core cX := by
    rw [hcore, core, ← range_comp]
    exact congrArg range (funext fun v => (hhe v).symm)
  refine D.mem_orbit_of_image_mem (hj.extends_of_isotopic hh) (himg ▸ hclosed c c' hc hc' hc𝒪
    (disjoint_left.2 fun x hx hx' => ?_) (himg.symm ▸ isPreconnected_compl_image Φ hXc))
  obtain ⟨v, rfl⟩ := hcore.subset hx'
  exact hmiss v hx

omit [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡∂ 4) ∞ W'] [IsManifold (𝓡 3) ∞ M'] [T2Space W]
  [CompactSpace W] [T2Space M] [CompactSpace M] in
/-- Non-separating spheres are carried to one another preserving orientations. -/
theorem isSphereTransitive (oM : Canon.ManifoldOrientation (𝓡 3) M)
    (horbit : ∀ c : S2 × ℝ → M, IsSphereChart c → IsPreconnected (core c)ᶜ → core c ∈ D.orbit) :
    IsSphereTransitive oM := by
  have hM : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hτS : D.τ '' core D.c = core D.c := by
    rw [core, ← range_comp]
    exact congrArg range (funext fun v => by simp [D.τ_apply])
  have key : ∀ c : S2 × ℝ → M, IsSphereChart c → IsPreconnected (core c)ᶜ →
      ∃ g : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Canon.IsOrientationPreserving oM oM g ∧
        g '' core D.c = core c := by
    intro c hc hns
    obtain ⟨g, -, hg⟩ := horbit c hc hns
    by_cases ho : Canon.IsOrientationPreserving oM oM g
    · exact ⟨g, ho, hg⟩
    have hrev : ∀ y, Canon.PreservesOrientationAt oM (-oM) g y := by
      obtain ⟨y, hy⟩ := not_forall.1 ho
      have hb : ∀ z, Bijective (Canon.differential (𝓡 3) (𝓡 3) g z) := fun z =>
        Canon.bijective_differential (g.isLocalDiffeomorph z) (by simp)
      exact fun z => Canon.PreservesOrientationAt.of_isPreconnected isPreconnected_univ
        (fun w _ => g.contMDiff.contMDiffAt.of_le (by simp)) (fun w _ => hb w) (mem_univ y)
        ((Canon.preservesOrientationAt_or_neg (hb y)).resolve_left hy) (mem_univ z)
    refine ⟨D.τ.trans g, ?_, ?_⟩
    · have h1 : Canon.IsOrientationPreserving (-oM) oM g := fun y => by
        have := Canon.preservesOrientationAt_neg_neg_iff.2 (hrev y)
        rwa [neg_neg] at this
      exact h1.comp (D.isOrientationReversing_τ oM) (g.contMDiff.mdifferentiable (by simp))
        (D.τ.contMDiff.mdifferentiable (by simp))
    · rw [show ⇑(D.τ.trans g) = g ∘ D.τ from rfl, image_comp, hτS, hg]
  intro c c' hc hc' hns hns'
  obtain ⟨g, hgo, hg⟩ := key c hc hns
  obtain ⟨g', hgo', hg'⟩ := key c' hc' hns'
  refine ⟨g.symm.trans g', ?_, ?_⟩
  · have hsymm : Canon.IsOrientationPreserving oM oM g.symm := fun y => by
      refine Canon.PreservesOrientationAt.of_comp_left
        (g := g) (o'' := oM) (hgo (g.symm y)) ?_ (g.contMDiff.mdifferentiable (by simp) _)
        (g.symm.contMDiff.mdifferentiable (by simp) _)
      rw [show ⇑g ∘ ⇑g.symm = id from funext g.apply_symm_apply]
      exact Canon.preservesOrientationAt_id y
    exact hgo'.comp hsymm (g'.contMDiff.mdifferentiable (by simp))
      (g.symm.contMDiff.mdifferentiable (by simp))
  · rw [show ⇑(g.symm.trans g') = g' ∘ g.symm from rfl, image_comp, ← hg,
      show ⇑g.symm '' (⇑g '' core D.c) = core D.c from symm_image_image_diffeomorph g _, hg']

omit [PreconnectedSpace M] in
/-- If every sphere is a member and everything extends over `W'`, everything extends over `W`. -/
theorem extends_all [T2Space W'] [CompactSpace W'] [CompactSpace M'] (hj : IsBoundaryMap j)
    (hj' : IsBoundaryMap j') (hext : ∀ φ : M' ≃ₘ⟮𝓡 3, 𝓡 3⟯ M', Extends j' φ)
    (horbit : ∀ c : S2 × ℝ → M, IsSphereChart c → IsPreconnected (core c)ᶜ → core c ∈ D.orbit)
    (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : Extends j φ := by
  have : T2Space M' := hj'.t2Space
  obtain ⟨g, hg, hgS⟩ := horbit _ (D.isSphereChart.comp_diffeomorph φ)
    ((core_comp φ D.c).symm ▸ isPreconnected_compl_image φ D.isPreconnected_compl)
  rw [core_comp] at hgS
  suffices h : ∀ ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, ψ '' core D.c = core D.c → Extends j ψ by
    refine (h (φ.trans g.symm) ?_).of_trans_right hg.symm
    rw [show ⇑(φ.trans g.symm) = g.symm ∘ φ from rfl, image_comp, ← hgS]
    exact symm_image_image_diffeomorph g _
  intro ψ hψ
  -- make it the identity near the sphere
  obtain ⟨h, e, σ, δ, hh, he, hσ, hδ, hhe⟩ := D.isSphereChart.exists_isIsotopicToIdIn_shell ψ hψ
  obtain ⟨H, rfl⟩ := hh.exists_diffeomorph
  suffices h : ∀ ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, (∀ v t, |t| ≤ δ → ψ (D.c (v, t)) = D.c (v, t)) →
      Extends j ψ by
    refine Extends.of_trans_right ?_ (hj.extends_of_isotopic hh)
    obtain ⟨R, hR, hRe⟩ : ∃ R : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Extends j R ∧
        ∀ v t, R (D.c (e v, t)) = D.c (v, t) := by
      rcases he with rfl | rfl
      · exact ⟨_, Extends.refl j, fun v t => rfl⟩
      · refine ⟨D.ρ, D.extends_ρ, fun v t => ?_⟩
        rw [show flipSphereDiffeomorph v = flipSphere v from rfl, D.ρ_apply, flipSphere_flipSphere]
    obtain ⟨T, hT, hTe⟩ : ∃ T : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Extends j T ∧
        ∀ v t, T (D.c (v, σ * t)) = D.c (v, t) := by
      rcases hσ with rfl | rfl
      · exact ⟨_, Extends.refl j, fun v t => by simp⟩
      · exact ⟨D.τ, D.extends_τ, fun v t => by simp [D.τ_apply]⟩
    refine ((h (((ψ.trans H).trans R).trans T)
      fun v t ht => ?_).of_trans_right hT).of_trans_right hR
    show T (R (H (ψ (D.c (v, t))))) = D.c (v, t)
    rw [hhe v t ht, hRe, hTe]
  intro ψ hψδ
  -- widen the band
  obtain ⟨A, hA, hAe⟩ :=
    D.isSphereChart.exists_isIsotopicToIdIn_affine (a := 3 / δ) (b := 0) (by positivity) δ
  obtain ⟨A, rfl⟩ := hA.exists_diffeomorph
  have hAext := hj.extends_of_isotopic hA
  suffices h : ∀ ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      (∀ v t, |t| ≤ 3 → ψ (D.c (v, t)) = D.c (v, t)) → Extends j ψ by
    refine (((h ((A.symm.trans ψ).trans A) fun v t ht => ?_).of_trans_right hAext)).of_trans_left
      hAext.symm
    have ht' : |t * δ / 3| ≤ δ := by
      rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos (three_pos (α := ℝ)), div_le_iff₀ three_pos]
      nlinarith
    have h1 : A (D.c (v, t * δ / 3)) = D.c (v, t) := by
      rw [hAe v _ ht']
      congr 2
      field_simp
      ring
    show A (ψ (A.symm (D.c (v, t)))) = D.c (v, t)
    rw [← h1, A.symm_apply_apply, hψδ v _ ht']
  intro ψ hψ3
  -- pull it back
  set L : Set M := (D.c '' univ ×ˢ Ioo (-3) 3)ᶜ
  have hL : IsCompact L := ((D.isSphereChart.isOpenEmbedding.isOpenMap _
    (isOpen_univ.prod isOpen_Ioo)).isClosed_compl).isCompact
  have hψL : ∀ x, x ∉ L → ψ x = x := fun x hx => by
    obtain ⟨⟨v, t⟩, ⟨-, ht⟩, rfl⟩ := not_not.1 hx
    exact hψ3 v t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
  have hLU : L ⊆ D.a '' stepDomain D.e := fun x hx => D.compl_band_subset fun ⟨p, hp, hpx⟩ =>
    hx ⟨p, ⟨mem_univ _, by linarith [hp.2.1], by linarith [hp.2.2]⟩, hpx⟩
  obtain ⟨ψ', K, hK, hKU, -, hψ'K, hψa⟩ := exists_transplant_symm D.isOpen_stepDomain D.injOn_a
    D.isLocalDiffeomorphAt_a hL hLU ψ hψL
  obtain ⟨φ', hφ', hφ'a, hφ'K⟩ := D.exists_extends_of_support hj hj' hK hKU hψ'K (hext ψ')
  refine hφ'.congr fun x => ?_
  by_cases hx : x ∈ D.a '' stepDomain D.e
  · obtain ⟨y, hy, rfl⟩ := hx
    rw [hφ'a y hy, hψa y hy]
  · rw [hφ'K x hx, hψL x fun h => hx (hLU h)]

end HandleStep

end HandleCalculus
