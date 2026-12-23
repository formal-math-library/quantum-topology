/-
Isotopic pairs of links give one pair of a manifold and framed loops.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Other.Proofs.Lemmas.Knot.BlowUpDiagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.JoinTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationUnique
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.Coordinates

/-!
# Isotopic pairs of links

When the union of a surgery link and framed loops is isotopic to another such union, part by
part, a diffeomorphism of the two surgered manifolds carries the loops to the loops with fields of
the same framing numbers in space.

## Main results

* `HandleCalculus.exists_equiv_parts`: a bijection which respects two parts.
* `HandleCalculus.exists_thin_join`: thin tubes of both parts together.
* `HandleCalculus.exists_diffeomorph_of_isIsotopicVia_join`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A bijection which carries the first part onto the first part is a pair of bijections. -/
theorem exists_equiv_parts {a b a' b' : ℕ} (p : Fin (a + b) ≃ Fin (a' + b'))
    (hp : ∀ i, (p i).val < a' ↔ i.val < a) :
    ∃ (eF : Fin a ≃ Fin a') (eG : Fin b ≃ Fin b'),
      (∀ i, p (Fin.castAdd b i) = Fin.castAdd b' (eF i)) ∧
        ∀ i, p (Fin.natAdd a i) = Fin.natAdd a' (eG i) := by
  have hl : ∀ i : Fin a, ∃ j : Fin a', p (Fin.castAdd b i) = Fin.castAdd b' j := fun i =>
    ⟨⟨_, (hp _).2 i.isLt⟩, Fin.ext rfl⟩
  have hr : ∀ i : Fin b, ∃ j : Fin b', p (Fin.natAdd a i) = Fin.natAdd a' j := fun i => by
    generalize hj : p (Fin.natAdd a i) = j
    induction j using Fin.addCases with
    | left l =>
      have h := (hp (Fin.natAdd a i)).1 (hj ▸ l.isLt)
      simp at h
    | right l => exact ⟨l, rfl⟩
  choose f hf using hl
  choose g hg using hr
  refine ⟨Equiv.ofBijective f ⟨fun x y e => ?_, fun j => ?_⟩,
    Equiv.ofBijective g ⟨fun x y e => ?_, fun j => ?_⟩, hf, hg⟩
  · exact Fin.castAdd_injective a b (p.injective ((hf x).trans (e ▸ (hf y).symm)))
  · generalize hj : p.symm (Fin.castAdd b' j) = i
    induction i using Fin.addCases with
    | left x =>
      exact ⟨x, Fin.castAdd_injective a' b' ((hf x).symm.trans (p.eq_symm_apply.1 hj.symm))⟩
    | right x =>
      have := (hg x).symm.trans (p.eq_symm_apply.1 hj.symm)
      exact absurd (congrArg Fin.val this) (by simp; omega)
  · exact Fin.natAdd_injective b a (p.injective ((hg x).trans (e ▸ (hg y).symm)))
  · generalize hj : p.symm (Fin.natAdd a' j) = i
    induction i using Fin.addCases with
    | left x =>
      have := (hf x).symm.trans (p.eq_symm_apply.1 hj.symm)
      exact absurd (congrArg Fin.val this) (by simp; omega)
    | right x =>
      exact ⟨x, Fin.natAdd_injective b' a' ((hg x).symm.trans (p.eq_symm_apply.1 hj.symm))⟩

/-- Thin tubes of two framed links apart, inside given ones of the first, are tubes of the union. -/
theorem exists_thin_join {F G : SpatialFramedLink} (hFG : F.IsApart G)
    {τ : Fin F.numComponents → ℝ × ℂ → E3}
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) :
    ∃ (δ : Fin F.numComponents → ℝ) (τG : Fin G.numComponents → ℝ × ℂ → E3),
      (∀ i, 0 < δ i) ∧ (F.join G hFG).toLink.HasTubeFramings
        (Fin.append (fun i p => τ i (p.1, Canon.squeeze (δ i) p.2)) τG)
          (F.join G hFG).framingNumber := by
  obtain ⟨ν, hν⟩ := G.exists_hasTubeFramings
  choose ε hε hεd using fun j => hν.1.exists_thin j F.toLink.isCompact_image.isClosed
    fun t hm => by
      obtain ⟨i, s, e⟩ := mem_iUnion.1 hm
      exact hFG i j s t e
  set C : Set E3 := ⋃ j, ν j '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) (ε j / 2))
  have hC : IsClosed C := (isCompact_iUnion fun j =>
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image (hν.1.smooth j).continuous).isClosed
  choose δ hδ hδd using fun i => hτ.1.exists_thin i hC fun t hm => by
    obtain ⟨j, p, ⟨-, hp⟩, e⟩ := mem_iUnion.1 hm
    refine hεd j p.1 p.2 ?_ (mem_iUnion.2 ⟨i, t, e.symm⟩)
    linarith [mem_closedBall_zero_iff.1 hp, hε j]
  refine ⟨δ, fun j p => ν j (p.1, Canon.squeeze (ε j / 2) p.2), hδ,
    SpatialFramedLink.hasTubeFramings_join hFG (hτ.shrink hδ)
      (hν.shrink fun j => half_pos (hε j)) fun i j p q e => ?_⟩
  refine hδd i p.1 _ (Canon.norm_squeeze_lt (hδ i) p.2) ?_
  show τ i (p.1, Canon.squeeze (δ i) p.2) ∈ C
  have hper : Periodic (fun s => ν j (s, Canon.squeeze (ε j / 2) q.2)) 1 := fun s =>
    hν.1.periodic j s _
  obtain ⟨s, hs, es⟩ := hper.exists_mem_Ico₀ one_pos q.1
  exact mem_iUnion.2 ⟨j, (s, Canon.squeeze (ε j / 2) q.2), ⟨⟨hs.1, hs.2.le⟩,
    mem_closedBall_zero_iff.2 (Canon.norm_squeeze_lt (half_pos (hε j)) q.2).le⟩,
      es.symm.trans e.symm⟩

variable {Y Y' : ClosedOrientedManifold 3} {F G F' G' : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → Y.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier}
  {τ' : Fin F'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → Y'.carrier}
  {σ' : Fin F'.numComponents → ℝ × ℂ → Y'.carrier}

/-- **Isotopic pairs of links** give diffeomorphic manifolds with loops that correspond, their
fields having equal framing numbers in space. -/
theorem exists_diffeomorph_of_isIsotopicVia_join (hFG : F.IsApart G) (hFG' : F'.IsApart G')
    {p : Fin (F.numComponents + G.numComponents) ≃ Fin (F'.numComponents + G'.numComponents)}
    (h : (F.join G hFG).IsIsotopicVia (F'.join G' hFG') p)
    (hp : ∀ i, (p i).val < F'.numComponents ↔ i.val < F.numComponents)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (hτ' : F'.toLink.HasTubeFramings τ' F'.framingNumber)
    (g' : F'.toLink.IsSurgeryGluing Y'.orientation τ' ψ' σ') :
    ∃ (eG : Fin G.numComponents ≃ Fin G'.numComponents)
      (f : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.carrier) (V : Fin G'.numComponents → ℝ → E3)
      (hV : ∀ l, Canon.IsFraming (G'.curve l) (V l)),
      (Manifold.Orientation.ofOther Y.orientation).Preserves
          (Manifold.Orientation.ofOther Y'.orientation) f ∧
        (∀ l, (⟨G'.toLink, V, hV⟩ : SpatialFramedLink).framingNumber l = G'.framingNumber l) ∧
        ∀ i t, tangentMap (𝓡 3) (𝓡 3) f (tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
            (⟨G.curve i t, G.framing i t⟩ : TangentBundle (𝓡 3) E3)) =
          tangentMap (𝓡 3) (𝓡 3) (ψ' ∘ toSphereThree)
            (⟨G'.curve (eG i) t, V (eG i) t⟩ : TangentBundle (𝓡 3) E3) := by
  obtain ⟨eF, eG, hpF, hpG⟩ := exists_equiv_parts p hp
  have hnum : ((F'.join G' hFG').framingNumber ∘ p :
      Fin (F.numComponents + G.numComponents) → ℤ) = (F.join G hFG).framingNumber :=
    funext fun i => h.framingNumber_eq i
  obtain ⟨ψ₀, h₀, H, -⟩ := h
  obtain ⟨θ, hθ⟩ := Canon.Link.exists_ambientIsotopy_curve_eq (L := (F.join G hFG).toLink)
    (L' := (F'.join G' hFG').toLink) p ψ₀ h₀ H
  obtain ⟨φ₀, hφ₀c, hφ₀⟩ := θ.exists_compactEnd_eqOn (F.join G hFG).toLink.isCompact_image
  have H₀ : ∀ i t, φ₀.toFun 1 ((F.join G hFG).curve i t) =
      (F'.join G' hFG').curve (p i) (Canon.CircleReparam.id.toFun t) := fun i t =>
    (hφ₀.self_of_nhdsSet (mem_iUnion.2 ⟨i, t, rfl⟩)).trans (hθ i t)
  obtain ⟨δ, τG, hδ, hA⟩ := exists_thin_join hFG hτ
  obtain ⟨δ', τG', hδ', hB⟩ := exists_thin_join hFG' hτ'
  have hpull := Canon.Link.HasTubeFramings.pulledTube (L := (F.join G hFG).toLink)
    (L' := (F'.join G' hFG').toLink) (e := p) (g := fun _ => Canon.CircleReparam.id) hB H₀
  obtain ⟨b, φ₁, hφ₁c, hφ₁⟩ :=
    hA.exists_hasTubeGerm (by convert hpull using 1; exact hnum.symm)
  set φ := φ₁.trans φ₀
  have hgerm : ∀ i, ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t : ℝ,
      φ.toFun 1 (Fin.append (fun i q => τ i (q.1, Canon.squeeze (δ i) q.2)) τG i (t, z)) =
        Fin.append (fun i q => τ' i (q.1, Canon.squeeze (δ' i) q.2)) τG' (p i)
          (t, Canon.Link.discFlip (b i) z) := fun i => by
    filter_upwards [hφ₁ i] with z hz t
    show φ₀.toFun 1 (φ₁.toFun 1 _) = _
    rw [hz t, Canon.Link.discFlip_apply]
    show φ₀.toFun 1 (φ₀.invFun 1 _) = _
    rw [φ₀.right_inv]
    rfl
  have hcurve : ∀ i t, φ.toFun 1 (G.curve i t) = G'.curve (eG i) t := fun i t => by
    have h1 := (hgerm (Fin.natAdd F.numComponents i)).self_of_nhds t
    have a : τG i (t, 0) = G.curve i t := by
      simpa using hA.1.core (Fin.natAdd F.numComponents i) t
    have a' : τG' (eG i) (t, 0) = G'.curve (eG i) t := by
      simpa using hB.1.core (Fin.natAdd F'.numComponents (eG i)) t
    simp only [hpG, Fin.append_right, map_zero] at h1
    rw [← a, h1, a']
  have hc := Canon.AmbientIsotopy.compactEnd_trans hφ₁c hφ₀c
  obtain ⟨f, Φ, hf, hΦ, -, hfψ⟩ :=
    (g.shrink hδ).exists_diffeomorph_eqOn_of_germ (g'.shrink hδ') hc (e := eF)
      (b := fun i => b (Fin.castAdd G.numComponents i)) fun i => by
        filter_upwards [hgerm (Fin.castAdd G.numComponents i)] with z hz t
        simpa only [hpF, Fin.append_left] using hz t
  have hs : ∀ u, ContDiff ℝ ∞ (φ.toFun u) ∧ ContDiff ℝ ∞ (φ.invFun u) := fun u =>
    ⟨φ.smooth.comp (contDiff_prodMk_right u), φ.smooth_inv.comp (contDiff_prodMk_right u)⟩
  have hV : ∀ l, Canon.IsFraming (G'.curve l) fun t =>
      fderiv ℝ (φ.toFun 1) (G.curve (eG.symm l) t) (G.framing (eG.symm l) t) := fun l => by
    have := (G.isFraming (eG.symm l)).map (hs 1).1 (hs 1).2 (φ.left_inv 1) (G.smooth _)
      (G.periodic _)
    rwa [show (fun t => φ.toFun 1 (G.curve (eG.symm l) t)) = G'.curve l from funext fun t => by
      rw [hcurve, eG.apply_symm_apply]] at this
  refine ⟨eG, f, _, hV,
    (Manifold.Orientation.preserves_ofOther_iff Y.orientation Y'.orientation f).2 hf,
    fun l => ?_, fun i t => ?_⟩
  · obtain ⟨i, rfl⟩ := eG.surjective l
    refine (Canon.SpatialFramedLink.framingNumber_eq_of_isotopy (F := G) (G := ⟨G'.toLink, _, hV⟩)
      eG φ (fun _ => .id) (fun i t => hcurve i t) (fun i => ?_) i).trans ?_
    · have := (hV (eG i)).homotopic_refl
      simpa [Canon.CircleReparam.id] using this
    · have h1 : (F'.join G' hFG').framingNumber (p (Fin.natAdd F.numComponents i)) =
          (F.join G hFG).framingNumber (Fin.natAdd F.numComponents i) := congrFun hnum _
      rw [hpG, SpatialFramedLink.framingNumber_join_right,
        SpatialFramedLink.framingNumber_join_right] at h1
      exact h1.symm
  · set x := G.curve i t
    have hx : x ∉ F.toLink.image := fun hm => by
      obtain ⟨a, s, e⟩ := mem_iUnion.1 hm
      exact hFG a i s t e
    have hx' : φ.toFun 1 x ∉ F'.toLink.image := fun hm => by
      obtain ⟨a, s, e⟩ := mem_iUnion.1 hm
      exact hFG' a (eG i) s t (e.trans (hcurve i t))
    have hev : (f ∘ (ψ ∘ toSphereThree)) =ᶠ[𝓝 x] ((ψ' ∘ toSphereThree) ∘ φ.toFun 1) := by
      filter_upwards [F.toLink.isCompact_image.isClosed.isOpen_compl.mem_nhds hx] with y hy
      show f (ψ (toSphereThree y)) = _
      rw [hfψ _ (fun hm => hy (Canon.toSphereThree_injective.mem_set_image.1 hm)), hΦ]
      rfl
    have hχ := (isLocalDiffeomorphAt_gluing g hx).mdifferentiableAt (by simp)
    have hχ' := (isLocalDiffeomorphAt_gluing g' hx').mdifferentiableAt (by simp)
    have hφd : MDifferentiableAt (𝓡 3) (𝓡 3) (φ.toFun 1) x :=
      ((hs 1).1.differentiable (by simp) x).mdifferentiableAt
    rw [← tangentMap_comp_at (f := ψ ∘ toSphereThree) (g := f)
      (⟨x, G.framing i t⟩ : TangentBundle (𝓡 3) E3)
      (f.contMDiff.mdifferentiableAt (by simp)) hχ]
    have he : (⟨φ.toFun 1 x, fderiv ℝ (φ.toFun 1) x (G.framing i t)⟩ : TangentBundle (𝓡 3) E3) =
        tangentMap (𝓡 3) (𝓡 3) (φ.toFun 1) (⟨x, G.framing i t⟩ : TangentBundle (𝓡 3) E3) := by
      rw [tangentMap, mfderiv_eq_fderiv]
      rfl
    have he' : (⟨G'.curve (eG i) t, fderiv ℝ (φ.toFun 1) (G.curve (eG.symm (eG i)) t)
        (G.framing (eG.symm (eG i)) t)⟩ : TangentBundle (𝓡 3) E3) =
        ⟨φ.toFun 1 x, fderiv ℝ (φ.toFun 1) x (G.framing i t)⟩ := by
      rw [eG.symm_apply_apply, hcurve i t]
    rw [he', he, ← tangentMap_comp_at (f := φ.toFun 1) (g := ψ' ∘ toSphereThree)
      (⟨x, G.framing i t⟩ : TangentBundle (𝓡 3) E3) hχ' hφd]
    exact Bundle.TotalSpace.ext hev.self_of_nhds (heq_of_eq (by
      show mfderiv (𝓡 3) (𝓡 3) (f ∘ (ψ ∘ toSphereThree)) x _ = _
      rw [hev.mfderiv_eq]
      rfl))

end HandleCalculus

end
