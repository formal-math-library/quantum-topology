/-
Diffeomorphisms of a glued manifold which change the diagrams read by moves only.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Isotopy
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Defs
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Avoidance

/-!
# Invisible diffeomorphisms

With a gluing fixed, tubes draw diagrams with dots.  A diffeomorphism is invisible when carrying
tubes by it changes these diagrams by moves only.  After an isotopy finitely many systems of
tubes draw diagrams at once, so the invisible ones form a group holding all that are isotopic to
the identity.

## Main definitions

* `HandleCalculus.Calculus.IsInvisibleMap`

## Main results

* `HandleCalculus.Calculus.exists_isIsotopicToIdIn_avoid`
* `HandleCalculus.Calculus.exists_isotopic_isReadable`
* `HandleCalculus.Calculus.areReadRelated_comp_of_isotopic`
* `HandleCalculus.Calculus.isMoveGroup_invisible`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)
open HandleCalculus.Cerf (IsTubes)

namespace HandleCalculus.Calculus

/-- Closed curves are moved off closed curves by an isotopy supported in any open set in which
they meet. -/
theorem exists_isIsotopicToIdIn_avoid {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) F] [IsManifold (𝓡 3) ∞ F] [T2Space F] {ι κ : Type*}
    [Finite ι] [Finite κ] {U : Set F} (hU : IsOpen U) {γ : ι → ℝ → F} {δ : κ → ℝ → F}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ i)) (hδ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (δ a))
    (hγp : ∀ i, ∃ L > 0, Periodic (γ i) L) (hδp : ∀ a, ∃ L > 0, Periodic (δ a) L)
    (hbad : ∀ i s a t, γ i s = δ a t → γ i s ∈ U) :
    ∃ h : F → F, Canon.IsIsotopicToIdIn (𝓡 3) U h ∧ ∀ i s a t, h (γ i s) ≠ δ a t := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) F
  have hK : IsCompact (⋃ a, range (δ a)) := isCompact_iUnion fun a =>
    let ⟨_, hL, hp⟩ := hδp a; hp.compact_of_continuous hL.ne' (hδ a).continuous
  have hΓ : IsCompact (⋃ i, range (γ i)) := isCompact_iUnion fun i =>
    let ⟨_, hL, hp⟩ := hγp i; hp.compact_of_continuous hL.ne' (hγ i).continuous
  have hX : (⋃ i, range (γ i)) ∩ (⋃ a, range (δ a)) ⊆ U := by
    rintro y ⟨hy, hy'⟩
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨a, t, e⟩ := mem_iUnion.1 hy'
    exact hbad i s a t e.symm
  obtain ⟨C, hC, hXC, hCU⟩ := exists_compact_between (hΓ.inter_right hK.isClosed) hU hX
  obtain ⟨h, hh, hd⟩ := Canon.exists_isIsotopicToIdIn_disjoint_of_subset_curves hδ hK.isClosed
    subset_rfl (γ := γ) (S := fun _ => univ) (fun _ => convex_univ)
    (fun i => (hγ i).contMDiffOn) (hΓ.inter_right hC.isClosed)
    (inter_subset_left.trans (iUnion_mono fun i => image_univ.ge))
    (hΓ.diff isOpen_interior) (disjoint_left.2 fun y hy hy' => hy.2 (hXC ⟨hy.1, hy'⟩)) hU
    (inter_subset_right.trans hCU)
  refine ⟨h, hh, fun i s a t e => disjoint_left.1 hd (mem_image_of_mem h ?_)
    (mem_iUnion.2 ⟨a, t, e.symm⟩)⟩
  by_cases hc : γ i s ∈ interior C
  · exact Or.inr ⟨mem_iUnion.2 ⟨i, mem_range_self s⟩, interior_subset hc⟩
  · exact Or.inl ⟨mem_iUnion.2 ⟨i, mem_range_self s⟩, hc⟩

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Y : ClosedOrientedManifold 3} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → Y.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier}

/-- Carrying any tubes by the diffeomorphism changes the diagram read by moves only. -/
def IsInvisibleMap (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier) : Prop :=
  ∀ ⦃d : ℕ⦄ (T : Fin d → ℝ × ℂ → Y.carrier), IsTubes T →
    AreReadRelated g T fun i => φ ∘ T i

/-- A diffeomorphism carries tubes to tubes. -/
theorem isTubes_comp_diffeomorph {Y' : ClosedOrientedManifold 3} {m : ℕ}
    {T : Fin m → ℝ × ℂ → Y.carrier} (hT : IsTubes T)
    (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.carrier) : IsTubes fun i => φ ∘ T i where
  contMDiff i := φ.contMDiff.comp (hT.contMDiff i)
  periodic i t w := congrArg φ (hT.periodic i t w)
  mfderiv_bijective i p := by
    rw [mfderiv_comp p (φ.contMDiff.mdifferentiableAt (by simp))
      ((hT.contMDiff i).mdifferentiableAt (by simp))]
    exact ((φ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (hT.mfderiv_bijective i p)
  injective i l s t w w' e := hT.injective i l s t w w' (φ.injective e)

/-- **General position.**  An isotopy supported in `U` makes finitely many systems of tubes draw
diagrams at once, each after its own diffeomorphism, if what has to move lies in `U`. -/
theorem exists_isotopic_isReadable (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    {ι : Type} [Finite ι] {U : Set Y.carrier} (hU : IsOpen U) {m : ι → ℕ}
    (φ : ι → Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier) {T : (a : ι) → Fin (m a) → ℝ × ℂ → Y.carrier}
    (hT : ∀ a, IsTubes (T a))
    (hbad : ∀ a i b s, φ b (T a i (s, 0)) ∉ exteriorImage F ψ → T a i (s, 0) ∈ U) :
    ∃ h : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier, Canon.IsIsotopicToIdIn (𝓡 3) U h ∧
      ∀ a, IsReadable F ψ fun i => (h.trans (φ a)) ∘ T a i := by
  let γ : (a : ι) × Fin (m a) → ℝ → Y.carrier := fun x s => T x.1 x.2 (s, 0)
  let δ : ι × Option (Fin F.numComponents) → ℝ → Y.carrier := fun x t =>
    (φ x.1).symm (x.2.elim (ψ SphereThree.northPole) fun b => σ b (t, 0))
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) ∞ fun t : ℝ => (t, (0 : ℂ)) :=
    ((contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ fun t : ℝ => (t, (0 : ℂ)))).contMDiff
  have hσ : ∀ b, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ => σ b (t, 0) := fun b t =>
    (g.solid_localDiffeomorph b (t, 0)).contMDiffAt.comp t (hline t)
  have hδ : ∀ x, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (δ x) := fun x => by
    obtain ⟨a, _ | b⟩ := x
    exacts [(contMDiff_const (c := (φ a).symm (ψ SphereThree.northPole))),
      (φ a).symm.contMDiff.comp (hσ b)]
  have key : ∀ (a : ι) (y : Y.carrier), φ a y ∈ exteriorImage F ψ ↔
      ∀ b t, y ≠ δ (a, b) t := fun a y => by
    refine ⟨fun hy b t e => ?_, fun hy => mem_exteriorImage_of g (fun e => ?_) fun b t e => ?_⟩
    · rw [e] at hy
      cases b with
      | none => exact northPole_notMem_exteriorImage g (by simpa [δ] using hy)
      | some b => exact core_notMem_exteriorImage g b t (by simpa [δ] using hy)
    · exact hy none 0 ((φ a).injective (by simpa [δ] using e))
    · exact hy (some b) t ((φ a).injective (by simpa [δ] using e))
  have hperT : ∀ x, ∃ L > 0, Periodic (γ x) L := fun x =>
    ⟨2 * π, two_pi_pos, fun s => (hT x.1).periodic x.2 s 0⟩
  have hperδ : ∀ x, ∃ L > 0, Periodic (δ x) L := fun x => ⟨1, one_pos, fun t => by
    obtain ⟨a, _ | b⟩ := x
    exacts [rfl, congrArg (φ a).symm (g.solid_periodic b t 0)]⟩
  obtain ⟨h, hh, hne⟩ := exists_isIsotopicToIdIn_avoid hU
    (fun x : (a : ι) × Fin (m a) => ((hT x.1).contMDiff x.2).comp
      (contMDiff_id.prodMk contMDiff_const : ContMDiff 𝓘(ℝ, ℝ) _ ∞ fun s : ℝ => (s, (0 : ℂ))))
    (hδ ·) hperT hperδ fun x s y t e =>
      hbad x.1 x.2 y.1 s fun hy => (key y.1 _).1 hy y.2 t e
  obtain ⟨h', rfl⟩ := hh.exists_diffeomorph
  refine ⟨h', hh, fun a => ⟨(isTubes_comp_diffeomorph (hT a) _).isCores, fun i s => ?_⟩⟩
  exact (key a _).2 fun b t e => hne ⟨a, i⟩ s (a, b) t e

variable (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
  (hτ : F.toLink.HasTubeFramings τ F.framingNumber)

include hτ

/-- **A diffeomorphism isotopic to the identity changes the diagrams by moves only**, also after
any other diffeomorphism. -/
theorem areReadRelated_comp_of_isotopic {h : Y.carrier → Y.carrier} {U : Set Y.carrier}
    (hh : Canon.IsIsotopicToIdIn (𝓡 3) U h) {d : ℕ} {T : Fin d → ℝ × ℂ → Y.carrier}
    (hT : IsTubes T) (f : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier) :
    AreReadRelated g (fun i => f ∘ T i) fun i => f ∘ h ∘ T i := by
  obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, -⟩ := hh
  have h0 : (fun i => ((Φ 0).trans f) ∘ T i) = fun i => f ∘ T i :=
    funext fun i => funext fun p => congrArg f (hΦ0 _)
  have h1 : (fun i => ((Φ 1).trans f) ∘ T i) = fun i => f ∘ h ∘ T i := by rw [← hΦ1]; rfl
  have := areReadRelated_of_isotopy g hτ (H := fun u i => ((Φ u).trans f) ∘ T i)
    (fun i => f.contMDiff.comp
      (hΦ.comp (contMDiff_fst.prodMk ((hT.contMDiff i).comp contMDiff_snd))))
    fun u => isTubes_comp_diffeomorph hT ((Φ u).trans f)
  rwa [h0, h1] at this

/-- **The invisible diffeomorphisms preserving the orientation form a group of moves.** -/
theorem isMoveGroup_invisible :
    IsMoveGroup Y.orientation {φ | Canon.IsOrientationPreserving Y.orientation Y.orientation φ ∧
      IsInvisibleMap g φ} where
  of_isotopic h hh := ⟨hh.isOrientationPreserving _, fun _ _ hT =>
    areReadRelated_comp_of_isotopic g hτ hh hT (Diffeomorph.refl (𝓡 3) Y.carrier ∞)⟩
  trans φ hφ φ' hφ' := ⟨hφ'.1.comp hφ.1 (φ'.contMDiff.mdifferentiable (by simp))
      (φ.contMDiff.mdifferentiable (by simp)), fun d T hT hr hr' => by
    obtain ⟨h, hh, hread⟩ := exists_isotopic_isReadable g isOpen_univ
      ![Diffeomorph.refl (𝓡 3) Y.carrier ∞, φ, φ.trans φ'] (T := fun _ => T) (fun _ => hT)
      fun _ _ _ _ _ => mem_univ _
    have hTh := isTubes_comp_diffeomorph hT h
    have e₀ := areReadRelated_comp_of_isotopic g hτ hh hT (Diffeomorph.refl (𝓡 3) Y.carrier ∞)
    have e₁ := hφ.2 _ hTh
    have e₂ := hφ'.2 _ (isTubes_comp_diffeomorph hTh φ)
    have e₃ := (areReadRelated_comp_of_isotopic g hτ hh hT (φ.trans φ')).symm g
    exact e₀.trans g (hread 0) (e₁.trans g (hread 1) (e₂.trans g (hread 2) e₃)) hr hr'⟩
  symm φ hφ := ⟨hφ.1.symm_diffeomorph, fun d T hT hr hr' => by
    have := hφ.2 _ (isTubes_comp_diffeomorph hT φ.symm)
    rw [show (fun i => φ ∘ φ.symm ∘ T i) = T from
      funext fun i => funext fun p => φ.apply_symm_apply _] at this
    exact (this hr' hr).symm⟩
  preserves _ hφ := hφ.1

end HandleCalculus.Calculus

end
