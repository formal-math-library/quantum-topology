/-
Hopf maps of disjoint unions and of excisions along tori.
-/
import Canon.Lemmas.TopologicalTheories.Excision.StandardPieces
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.SingularDetection.ExcisionCut
import Canon.Lemmas.FurtherProofs.SingularDetection.HopfMap

/-!
# Hopf maps and excision

A map to pairs of complex numbers describes a link with a marked curve if it does so near every
point.  This does not change under local diffeomorphisms, so such maps exist on disjoint unions, and
an excision along tori carries them over if they are the two angles on the collars.

## Main results

* `FarTopology.Excision.TwistedLink.IsHopfMap.sum`: disjoint unions.
* `FarTopology.Excision.TorusExcision.exists_isHopfMap`: excisions.
-/

open scoped Manifold ContDiff ComplexOrder
open Set Topology

noncomputable section

namespace FarTopology.Excision

section Local

variable {E H A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace A] [ChartedSpace H A]
  {E' H' B : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace B] [ChartedSpace H' B]

variable (I) in
/-- Near the point `y` the map `ψ` describes a link and a curve.  The propositions `K` and `C` say
that `y` is on the link and on the curve. -/
structure IsHopfAt (ψ : A → ℂ × ℂ) (K C : Prop) (y : A) : Prop where
  contMDiffAt : ContMDiffAt I 𝓘(ℝ, ℂ × ℂ) ∞ ψ y
  ne_zero : ψ y ≠ 0
  link_iff : K ↔ (ψ y).1 = 0 ∨ (ψ y).2 = 0
  curve_iff : C ↔ 0 ≤ (ψ y).1 ∧ 0 ≤ (ψ y).2
  surjective_fst : (ψ y).1 = 0 → Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun z => (ψ z).1) y)
  surjective_snd : (ψ y).2 = 0 → Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun z => (ψ z).2) y)
  surjective_im : C → ¬K →
    Function.Surjective (mfderiv I 𝓘(ℝ, ℝ × ℝ) (fun z => ((ψ z).1.im, (ψ z).2.im)) y)

private theorem surjective_comp_iff {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : A → B} {x : A} (hf : IsLocalDiffeomorphAt I J ∞ f x) {ψ : B → ℂ × ℂ}
    (hψ : ContMDiffAt J 𝓘(ℝ, ℂ × ℂ) ∞ ψ (f x)) {g : ℂ × ℂ → W} (hg : ContDiff ℝ ∞ g) :
    Function.Surjective (mfderiv I 𝓘(ℝ, W) (fun z => g (ψ (f z))) x) ↔
      Function.Surjective (mfderiv J 𝓘(ℝ, W) (fun z => g (ψ z)) (f x)) := by
  have h1 := (hg.comp_contMDiffAt hψ).mdifferentiableAt (by simp)
  rw [show (fun z => g (ψ (f z))) = (g ∘ ψ) ∘ f from rfl,
    mfderiv_comp x h1 (hf.mdifferentiableAt (by simp)), ContinuousLinearMap.coe_comp]
  exact (hf.mfderivToContinuousLinearEquiv (by simp)).surjective.of_comp_iff _

/-- Local diffeomorphisms do not matter. -/
theorem isHopfAt_comp_iff {f : A → B} {x : A} (hf : IsLocalDiffeomorphAt I J ∞ f x)
    {ψ : B → ℂ × ℂ} {K C : Prop} : IsHopfAt I (ψ ∘ f) K C x ↔ IsHopfAt J ψ K C (f x) := by
  have h0 {h : ContMDiffAt J 𝓘(ℝ, ℂ × ℂ) ∞ ψ (f x)} := surjective_comp_iff hf h
    (g := fun z => (z.1.im, z.2.im)) ((Complex.imCLM.contDiff.comp contDiff_fst).prodMk
      (Complex.imCLM.contDiff.comp contDiff_snd))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := hf.contMDiffAt_comp_iff.1 h.contMDiffAt
    exact ⟨h1, h.ne_zero, h.link_iff, h.curve_iff,
      fun h2 => (surjective_comp_iff hf h1 contDiff_fst).1 (h.surjective_fst h2),
      fun h2 => (surjective_comp_iff hf h1 contDiff_snd).1 (h.surjective_snd h2),
      fun h2 h3 => (h0 (h := h1)).1 (h.surjective_im h2 h3)⟩
  · have h1 := h.contMDiffAt
    exact ⟨hf.contMDiffAt_comp_iff.2 h1, h.ne_zero, h.link_iff, h.curve_iff,
      fun h2 => (surjective_comp_iff hf h1 contDiff_fst).2 (h.surjective_fst h2),
      fun h2 => (surjective_comp_iff hf h1 contDiff_snd).2 (h.surjective_snd h2),
      fun h2 h3 => (h0 (h := h1)).2 (h.surjective_im h2 h3)⟩

theorem IsHopfAt.congr {ψ φ : A → ℂ × ℂ} {K C : Prop} {x : A} (h : IsHopfAt I ψ K C x)
    (e : φ =ᶠ[𝓝 x] ψ) : IsHopfAt I φ K C x := by
  have h0 := e.eq_of_nhds
  have h1 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ℂ × ℂ → W}
      (hg : Function.Surjective (mfderiv I 𝓘(ℝ, W) (fun z => g (ψ z)) x)) :
      Function.Surjective (mfderiv I 𝓘(ℝ, W) (fun z => g (φ z)) x) :=
    (congrArg (fun L : TangentSpace I x →L[ℝ] W => Function.Surjective L)
      (e.fun_comp g).mfderiv_eq).mpr hg
  exact ⟨h.contMDiffAt.congr_of_eventuallyEq e, h0 ▸ h.ne_zero, h0 ▸ h.link_iff, h0 ▸ h.curve_iff,
    fun h2 => h1 (g := Prod.fst) (h.surjective_fst (h0 ▸ h2)),
    fun h2 => h1 (g := Prod.snd) (h.surjective_snd (h0 ▸ h2)),
    fun h2 h3 => h1 (g := fun z => (z.1.im, z.2.im)) (h.surjective_im h2 h3)⟩

theorem IsHopfAt.of_iff {ψ : A → ℂ × ℂ} {K C K' C' : Prop} {x : A} (h : IsHopfAt I ψ K C x)
    (hK : K' ↔ K) (hC : C' ↔ C) : IsHopfAt I ψ K' C' x := by
  rwa [hK, hC]

end Local

theorem TwistedLink.isHopfMap_iff {X : TwistedLink} {ψ : X.Y → ℂ × ℂ} : X.IsHopfMap ψ ↔
    ∀ y, IsHopfAt (𝓡 3) ψ (y ∈ X.link) (y ∈ X.curve) y :=
  ⟨fun h y => ⟨h.contMDiff y, h.ne_zero y, h.mem_link_iff y, h.mem_curve_iff y, h.surjective_fst y,
    h.surjective_snd y, h.surjective_im y⟩,
  fun h => ⟨fun y => (h y).contMDiffAt, fun y => (h y).ne_zero, fun y => (h y).link_iff,
    fun y => (h y).curve_iff, fun y => (h y).surjective_fst, fun y => (h y).surjective_snd,
    fun y => (h y).surjective_im⟩⟩

/-- **Hopf maps of disjoint unions.** -/
theorem TwistedLink.IsHopfMap.sum {X X' : TwistedLink} {ψ : X.Y → ℂ × ℂ} {ψ' : X'.Y → ℂ × ℂ}
    (h : X.IsHopfMap ψ) (h' : X'.IsHopfMap ψ') : (X.sum X').IsHopfMap (Sum.elim ψ ψ') := by
  have h1 (S : Set X.Y) (S' : Set X'.Y) (x : X.Y) :
      Sum.inl x ∈ Sum.inl '' S ∪ Sum.inr '' S' ↔ x ∈ S := by simp
  have h2 (S : Set X.Y) (S' : Set X'.Y) (x : X'.Y) :
      Sum.inr x ∈ Sum.inl '' S ∪ Sum.inr '' S' ↔ x ∈ S' := by simp
  refine isHopfMap_iff.2 ?_
  rintro (x | x)
  · exact ((isHopfAt_comp_iff (isLocalDiffeomorphAt_inl (M' := X'.Y) (I := 𝓡 3) (n := ∞) x)
      (ψ := Sum.elim ψ ψ')).1 (isHopfMap_iff.1 h x)).of_iff (h1 _ _ x) (h1 _ _ x)
  · exact ((isHopfAt_comp_iff (isLocalDiffeomorphAt_inr (M := X.Y) (I := 𝓡 3) (n := ∞) x)
      (ψ := Sum.elim ψ ψ')).1 (isHopfMap_iff.1 h' x)).of_iff (h2 _ _ x) (h2 _ _ x)

/-- **Hopf maps of excisions.**  On the collars the map is given by the two angles. -/
theorem TorusExcision.exists_isHopfMap {X X' : TwistedLink} (E : TorusExcision X X')
    {ψ : X'.Y → ℂ × ℂ} (h : X'.IsHopfMap ψ)
    (hE : ∀ i q, ψ (E.collar' i q) = (↑q.1.1, ↑q.1.2)) :
    ∃ φ, X.IsHopfMap φ ∧ (∀ i q, φ (E.collar i q) = (↑q.1.1, ↑q.1.2)) ∧
      ∀ y ∉ coreTori E.collar, φ y = ψ (E.cut y) := by
  classical
  have hinj {i j : Fin 2} {p q : TorusLine} (h : E.collar i p = E.collar j q) : i = j ∧ p = q := by
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, (E.isCollarPair.1 i).1.injective h⟩
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact absurd ⟨q, h.symm⟩ (disjoint_left.1 E.isCollarPair.2 ⟨p, rfl⟩)
      · exact absurd ⟨p, h⟩ (disjoint_left.1 E.isCollarPair.2 ⟨q, rfl⟩)
      · exact absurd rfl hij
  let φ (y : X.Y) : ℂ × ℂ := if h : ∃ p : Fin 2 × TorusLine, E.collar p.1 p.2 = y then
    (↑h.choose.2.1.1, ↑h.choose.2.1.2) else ψ (E.cut y)
  have h1 (i : Fin 2) (q : TorusLine) : φ (E.collar i q) = (↑q.1.1, ↑q.1.2) := by
    have h2 : ∃ p : Fin 2 × TorusLine, E.collar p.1 p.2 = E.collar i q := ⟨(i, q), rfl⟩
    exact (dif_pos h2).trans (by rw [(hinj h2.choose_spec).2])
  have h2 (y : X.Y) (hy : y ∉ coreTori E.collar) : φ y = ψ (E.cut y) := by
    by_cases h3 : ∃ p : Fin 2 × TorusLine, E.collar p.1 p.2 = y
    · obtain ⟨⟨i, p, s⟩, rfl⟩ := h3
      rw [h1]
      obtain hs | rfl | hs := lt_trichotomy s 0
      · rw [E.cut_neg i p s hs, hE]
      · exact absurd (mem_iUnion.2 ⟨i, mem_range_self p⟩) hy
      · rw [E.cut_pos i p s hs, hE]
    · exact dif_neg h3
  refine ⟨φ, TwistedLink.isHopfMap_iff.2 fun y => ?_, h1, h2⟩
  by_cases hy : y ∈ coreTori E.collar
  · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hy
    have h3 := (isHopfAt_comp_iff (E.isCollarPair'.isLocalDiffeomorph i (p, 0))).2
      (TwistedLink.isHopfMap_iff.1 h _)
    rw [show ψ ∘ E.collar' i = φ ∘ E.collar i from funext fun q => (hE i q).trans (h1 i q).symm,
      isHopfAt_comp_iff (E.isCollarPair.isLocalDiffeomorph i (p, 0))] at h3
    refine h3.of_iff (iff_of_false (disjoint_left.1 (E.isCollarPair.1 i).2.2.2.1 ⟨_, rfl⟩)
      (disjoint_left.1 (E.isCollarPair'.1 i).2.2.2.1 ⟨_, rfl⟩)) ?_
    exact (Set.ext_iff.1 ((E.isCollarPair.1 i).2.2.2.2.trans (E.isCollarPair'.1 i).2.2.2.2.symm)
      (p, 0))
  · let Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) X.Y X'.Y ∞ :=
      { toFun := E.cut
        invFun := E.uncut
        source := (coreTori E.collar)ᶜ
        target := (coreTori E.collar')ᶜ
        map_source' := E.mapsTo_cut
        map_target' := E.mapsTo_uncut
        left_inv' := E.uncut_cut
        right_inv' := E.cut_uncut
        open_source := E.isCollarPair.isClosed_coreTori.isOpen_compl
        open_target := E.isCollarPair'.isClosed_coreTori.isOpen_compl
        contMDiffOn_toFun := E.contMDiffOn_cut
        contMDiffOn_invFun := E.contMDiffOn_uncut }
    refine (((isHopfAt_comp_iff (Φ.isLocalDiffeomorphAt _ _ _ hy)).2
      (TwistedLink.isHopfMap_iff.1 h (E.cut y))).congr ?_).of_iff ?_ (E.cut_mem_curve_iff y hy).symm
    · filter_upwards [Φ.open_source.mem_nhds hy] with z hz using h2 z hz
    · rw [← E.image_link]
      refine ⟨mem_image_of_mem _, fun ⟨z, hz, e⟩ => ?_⟩
      rwa [← E.uncut_cut y hy, ← e, E.uncut_cut z (E.isCollarPair.notMem_coreTori_of_mem_link hz)]

end FarTopology.Excision
