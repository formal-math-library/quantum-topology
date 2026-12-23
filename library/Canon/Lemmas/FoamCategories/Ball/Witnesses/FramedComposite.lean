/-
Composites of framed cobordisms of linked balls.
-/
import Canon.Lemmas.FloerLinks.Ball.CompositeExists
import Canon.Lemmas.FloerLinks.Ball.Coordinate
import Canon.Lemmas.FoamCategories.Ball.Framing
import Canon.Lemmas.FoamCategories.Ball.ShellTwist
import Canon.Lemmas.FoamCategories.Ball.Witnesses.StraightFraming
import Canon.Lemmas.Manifold.TangentPullback
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.FramingField

/-!
# Composites of framed cobordisms

Two framed cobordisms of linked balls whose framings of the middle link agree have a composite.  The
surfaces are joined as without framings.  Near the middle sphere the two framings are then fields
along one surface that agree on the link, and an isotopy that fixes the surface and the sphere turns
one into the other, so that together they are smooth.

## Main results

* `FoamCat.exists_surface_of_locally`: framings from local fields.
* `FoamCat.BallCobordism.exists_isComposite_framed`: the composite.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Metric Set Function Manifold FloerLinks.LinkedBall

noncomputable section

namespace FoamCat

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Vectors over a surface, one at each point and off the tangent planes, are a framing if near each
point an embedding in `ℝ⁴` carries them to the restriction of a smooth field. -/
theorem exists_surface_of_locally {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] {κ : M → E4}
    (hκ : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ κ) (hd : ∀ x, Bijective (mfderiv (𝓡∂ 4) (𝓡 4) κ x))
    {S : OrientedSurface (𝓡∂ 4) M} {N : Set (TangentBundle (𝓡∂ 4) M)}
    (hu : ∀ p ∈ N, ∀ p' ∈ N, p.proj = p'.proj → p = p')
    (ht : ∀ p ∈ N, ∃ u v : TangentSpace (𝓡∂ 4) p.proj,
      ((⟨p.proj, u⟩, ⟨p.proj, v⟩) : TangentBundle (𝓡∂ 4) M × TangentBundle (𝓡∂ 4) M) ∈ S.frames ∧
        ∀ a b : ℝ, p.2 ≠ a • u + b • v)
    (h : ∀ x₀ ∈ S.carrier, ∃ n : E4 → E4, ContDiff ℝ ∞ n ∧ ∀ᶠ x in 𝓝 x₀, x ∈ S.carrier →
      ∃ p ∈ N, p.proj = x ∧ ((tangentMap (𝓡∂ 4) (𝓡 4) κ p).2 : E4) = n (κ x)) :
    ∃ F : Lasagna.Surface (𝓡∂ 4) M, F.carrier = S.carrier ∧ F.frames = S.frames ∧ F.normal = N := by
  obtain ⟨F, h1, -, h2, h3⟩ := FurtherTheorems.LinksInSpheres.exists_surface_of_forall_along hu ht
    fun {T} _ _ _ ι hι hιS s₀ => by
      obtain ⟨n, hn, hev⟩ := h (ι s₀) (hιS s₀)
      have hinv : ∀ x, (mfderiv (𝓡∂ 4) (𝓡 4) κ x).IsInvertible := fun x =>
        isInvertible_mfderiv_of_bijective (hd x)
      let V : ∀ x : M, TangentSpace (𝓡∂ 4) x :=
        VectorField.mpullback (𝓡∂ 4) (𝓡 4) κ fun y : E4 => (n y : TangentSpace (𝓡 4) y)
      have hV : ContMDiff (𝓡∂ 4) (𝓡∂ 4).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ 4) M) :=
        (contMDiff_vectorSpace_iff_contDiff.2 hn).mpullback_vectorField hκ hinv (by simp)
      refine ⟨fun s => ⟨ι s, V (ι s)⟩, (hV.comp hι) s₀, ?_⟩
      filter_upwards [hι.continuous.continuousAt.eventually hev] with s hs
      obtain ⟨p, hp, hps, hpn⟩ := hs (hιS s)
      refine ⟨?_, rfl⟩
      obtain ⟨x, v⟩ := p
      obtain rfl : x = ι s := hps
      obtain rfl : v = V (ι s) := (hd _).1 (hpn.trans ((hinv (ι s)).self_apply_inverse _).symm)
      exact hp
  exact ⟨F, h1, h2, h3⟩

section Surfaces

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 4) N]
  [IsManifold (𝓡∂ 4) ∞ N]

omit [IsManifold (𝓡∂ 4) ∞ M] [IsManifold (𝓡∂ 4) ∞ N] in
/-- An immersion that carries frames to frames carries a vector off their planes to such a
vector. -/
theorem exists_frame_tangentMap {F : M → N} (hF : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) F x))
    {A : Set (TangentBundle (𝓡∂ 4) M × TangentBundle (𝓡∂ 4) M)}
    {B : Set (TangentBundle (𝓡∂ 4) N × TangentBundle (𝓡∂ 4) N)}
    (hAB : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) F) (tangentMap (𝓡∂ 4) (𝓡∂ 4) F) '' A ⊆ B)
    {p : TangentBundle (𝓡∂ 4) M} (hp : ∃ u v : TangentSpace (𝓡∂ 4) p.proj,
      ((⟨p.proj, u⟩, ⟨p.proj, v⟩) : TangentBundle (𝓡∂ 4) M × TangentBundle (𝓡∂ 4) M) ∈ A ∧
        ∀ a b : ℝ, p.2 ≠ a • u + b • v) :
    ∃ u v : TangentSpace (𝓡∂ 4) (tangentMap (𝓡∂ 4) (𝓡∂ 4) F p).proj,
      ((⟨(tangentMap (𝓡∂ 4) (𝓡∂ 4) F p).proj, u⟩, ⟨(tangentMap (𝓡∂ 4) (𝓡∂ 4) F p).proj, v⟩) :
        TangentBundle (𝓡∂ 4) N × TangentBundle (𝓡∂ 4) N) ∈ B ∧
        ∀ a b : ℝ, (tangentMap (𝓡∂ 4) (𝓡∂ 4) F p).2 ≠ a • u + b • v := by
  obtain ⟨u, v, huv, hne⟩ := hp
  exact ⟨mfderiv (𝓡∂ 4) (𝓡∂ 4) F p.proj u, mfderiv (𝓡∂ 4) (𝓡∂ 4) F p.proj v,
    hAB (mem_image_of_mem _ huv), fun a b h => hne a b (hF _ (h.trans ((map_add _ _ _).trans
      (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))).symm))⟩

/-- A map that fixes the points of a surface fixes its frames. -/
theorem map_frames_eq_of_eqOn {S : OrientedSurface (𝓡∂ 4) M} {ψ : M → M}
    (hψ : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ ψ) (h : ∀ x ∈ S.carrier, ψ x = x)
    {p : TangentBundle (𝓡∂ 4) M × TangentBundle (𝓡∂ 4) M} (hp : p ∈ S.frames) :
    Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) ψ) (tangentMap (𝓡∂ 4) (𝓡∂ 4) ψ) p = p := by
  obtain ⟨T, _, _, _, _, _, oT, ι, hι, -, -, h1, -, h3⟩ := S.exists_parametrization'
  rw [h3] at hp
  obtain ⟨s, b, -, rfl⟩ := hp
  have e : ψ ∘ ι = ι := funext fun s => h _ (h1.ge (mem_range_self s))
  have key : ∀ v : TangentBundle (𝓡∂ 2) T, tangentMap (𝓡∂ 4) (𝓡∂ 4) ψ
      (tangentMap (𝓡∂ 2) (𝓡∂ 4) ι v) = tangentMap (𝓡∂ 2) (𝓡∂ 4) ι v := fun v => by
    conv_rhs => rw [← e, tangentMap_comp (hψ.mdifferentiable (by simp))
      (hι.mdifferentiable (by simp))]
    rfl
  exact Prod.ext (key ⟨s, b 0⟩) (key ⟨s, b 1⟩)

end Surfaces

namespace BallCobordism

variable {X Y Z : BallLink}

/-- **Framed cobordisms of linked balls have composites** if the framings of the middle link
agree. -/
theorem exists_isComposite_framed (f : BallCobordism X Y true) (g : BallCobordism Y Z true)
    (hfg : f.outer = g.inner) : ∃ c : BallCobordism X Z true, c.IsComposite f g := by
  obtain ⟨h, U, V, φ, χ, hU, hrU, hφ, hV, hbV, hχ, he, hc, hfr, -⟩ :=
    exists_isComposite f.unframe g.unframe
  replace hc : h.surface.carrier =
    χ 1 '' g.surface.carrier ∪ (fun y => g.embedding (φ 1 y)) '' f.surface.carrier := hc
  replace he : ∀ x, h.embedding x = g.embedding (f.embedding x) := he
  replace hfr : h.surface.frames =
    Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ 1)) ''
      g.surface.frames ∪
    Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) fun y => g.embedding (φ 1 y))
      (tangentMap (𝓡∂ 4) (𝓡∂ 4) fun y => g.embedding (φ 1 y)) '' f.surface.frames := hfr
  obtain ⟨Ff, hFfc, hFff, hFfn⟩ := f.isFraming'.2.2.1
  obtain ⟨Fg, hFgc, hFgf, hFgn⟩ := g.isFraming'.2.2.1
  -- coordinates in which the middle sphere is the unit sphere
  obtain ⟨cY, rY, hY⟩ := exists_isCoordinate Y.exists_parametrization'
  obtain ⟨cZ, rZ, hZ⟩ := exists_isCoordinate Z.exists_parametrization'
  obtain ⟨J, J', hJ, hJ', hJi, hJi', hJg⟩ := exists_diffeomorph_extending hY hZ
    g.contMDiff_embedding' g.injective_embedding' (bijective_mfderiv_embedding g.unframe)
  have hback : ∀ y, J' (cZ (g.embedding y)) = cY y := fun y => by rw [← hJg, hJi]
  set K : Z.space → E4 := fun z => J' (cZ z) with hK
  have hKg : ∀ y, K (g.embedding y) = cY y := hback
  have hKs : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ K := hJ'.contMDiff.comp hZ.contMDiff
  have hKd : ∀ z, Bijective (mfderiv (𝓡∂ 4) (𝓡 4) K z) := fun z => by
    rw [show K = J' ∘ cZ from rfl, mfderiv_comp z (hJ'.contMDiff.mdifferentiableAt (by simp))
      ((hZ.contMDiff z).mdifferentiableAt (by simp))]
    exact (bijective_mfderiv_of_inverse hJ' hJ hJi' _).comp (hZ.bijective_mfderiv z)
  have hKi : Injective K := (LeftInverse.injective hJi').comp hZ.injective
  have hmid : ∀ z, ‖K z‖ = 1 → ∃ y ∈ (𝓡∂ 4).boundary Y.space, g.embedding y = z := fun z hz => by
    have hz' := hY.right_inv (K z) (mem_closedBall_zero_iff.2 hz.le)
    exact ⟨rY (K z), (hY.norm_eq_one_iff _).1 (hz'.symm ▸ hz), hKi ((hKg _).trans hz')⟩
  have hbd : ∀ y ∈ (𝓡∂ 4).boundary Y.space, ‖cY y‖ = 1 := fun y hy => (hY.norm_eq_one_iff y).2 hy
  have hχm : ∀ t, ∀ y ∈ (𝓡∂ 4).boundary Y.space, χ t (g.embedding y) = g.embedding y :=
    fun t y hy => hχ.2.2 t _ (Or.inr (mem_image_of_mem _ hy))
  have hφm : ∀ t, ∀ y ∈ (𝓡∂ 4).boundary Y.space, φ t y = y := fun t y hy => hφ.2.2 t y (Or.inr hy)
  -- the two parts of the surface
  have hout : ∀ w ∈ g.surface.carrier, 1 ≤ ‖K (χ 1 w)‖ ∧
      (‖K (χ 1 w)‖ = 1 → ∃ y ∈ Y.link.carrier, g.embedding y = w) := fun w hw => by
    have hcross : ∀ t, ‖K (χ t w)‖ = 1 → ∃ y ∈ (𝓡∂ 4).boundary Y.space, g.embedding y = w :=
      fun t ht => by
        obtain ⟨y, hy, hyz⟩ := hmid _ ht
        exact ⟨y, hy, (χ t).injective ((hχm t y hy).trans hyz)⟩
    refine ⟨not_lt.1 fun hlt => ?_, fun h1 => ?_⟩
    · have h0 : 1 ≤ ‖K (χ 0 w)‖ := not_lt.1 fun h0 => by
        rw [hχ.2.1] at h0
        exact g.surface_subset' hw ⟨rY (K w), hY.isInteriorPoint h0,
          hKi ((hKg _).trans (hY.right_inv _ (mem_closedBall_zero_iff.2 h0.le)))⟩
      obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge
        (hKs.continuous.comp (hχ.1.continuous.comp (continuous_id.prodMk continuous_const))).norm
        ⟨1, hlt.le⟩ ⟨0, h0⟩
      obtain ⟨y, hy, rfl⟩ := hcross t ht
      rw [hχm 1 y hy, hKg, hbd y hy] at hlt
      exact lt_irrefl _ hlt
    · obtain ⟨y, hy, rfl⟩ := hcross 1 h1
      exact ⟨y, g.mem_link_of_embedding_mem hw, rfl⟩
  have hin : ∀ y ∈ f.surface.carrier, ‖K (g.embedding (φ 1 y))‖ ≤ 1 ∧
      (‖K (g.embedding (φ 1 y))‖ = 1 → y ∈ Y.link.carrier) := fun y hy => by
    rw [hKg]
    refine ⟨hY.norm_le _, fun h1 => ?_⟩
    have hb := (hY.norm_eq_one_iff _).1 h1
    have e : φ 1 y = y := (φ 1).injective (hφm 1 _ hb)
    exact f.mem_link_of_mem_boundary (e ▸ hb) hy
  have hχd : ∀ z, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (χ 1) z) := fun z =>
    ((χ 1).mfderivToContinuousLinearEquiv (by simp) z).injective
  have hgφ : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ fun y => g.embedding (φ 1 y) :=
    g.contMDiff_embedding'.comp (φ 1).contMDiff
  have hgφd : ∀ y, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (fun y => g.embedding (φ 1 y)) y) := fun y => by
    rw [show (fun y => g.embedding (φ 1 y)) = g.embedding ∘ φ 1 from rfl,
      mfderiv_comp y ((g.contMDiff_embedding' _).mdifferentiableAt (by simp))
        ((φ 1).contMDiff.mdifferentiableAt (by simp))]
    exact (bijective_mfderiv_embedding g.unframe _).1.comp
      ((φ 1).mfderivToContinuousLinearEquiv (by simp) y).injective
  -- the framings of the two parts are restrictions of fields, which agree along the link
  have hcomp : ∀ {W : BallLink} {F : W.space → Z.space}, ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ F →
      tangentMap (𝓡∂ 4) (𝓡 4) (K ∘ F) = tangentMap (𝓡∂ 4) (𝓡 4) K ∘ tangentMap (𝓡∂ 4) (𝓡∂ 4) F :=
    fun hF => tangentMap_comp (hKs.mdifferentiable (by simp)) (hF.mdifferentiable (by simp))
  have hfield : ∀ {W : BallLink} {F : W.space → Z.space}, ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ F →
      Injective F → (∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) F x)) →
      ∀ A : Lasagna.Surface (𝓡∂ 4) W.space, ∃ n : E4 → E4, ContDiff ℝ ∞ n ∧ ∀ v ∈ A.normal,
        ((tangentMap (𝓡∂ 4) (𝓡 4) K (tangentMap (𝓡∂ 4) (𝓡∂ 4) F v)).2 : E4) = n (K (F v.proj)) :=
    fun hF hFi hFd A => by
      obtain ⟨n, hn, hnv⟩ := exists_field_of_normal A (hKs.comp hF) (hKi.comp hFi) fun x => by
        rw [mfderiv_comp x ((hKs _).mdifferentiableAt (by simp))
          ((hF x).mdifferentiableAt (by simp))]
        exact (hKd _).1.comp (hFd x)
      rw [hcomp hF] at hnv
      exact ⟨n, hn, hnv⟩
  obtain ⟨n, hn, hnv⟩ := hfield (χ 1).contMDiff (χ 1).injective hχd Fg
  obtain ⟨m, hm, hmv⟩ := hfield hgφ (g.injective_embedding'.comp (φ 1).injective) hgφd Ff
  rw [hFgn] at hnv
  rw [hFfn] at hmv
  have hplane : ∀ {W : BallLink} {A : Lasagna.Surface (𝓡∂ 4) W.space}, ∀ w ∈ A.normal,
      ∃ u v : TangentSpace (𝓡∂ 4) w.proj, ((⟨w.proj, u⟩, ⟨w.proj, v⟩) :
        TangentBundle (𝓡∂ 4) W.space × TangentBundle (𝓡∂ 4) W.space) ∈ A.frames ∧
        ∀ a b : ℝ, w.2 ≠ a • u + b • v := fun w hw =>
    (FurtherTheorems.LinksInSpheres.eq_and_exists_of_mem_normal hw).2
  have hvec : ∀ y ∈ Y.link.carrier, ∃ w ∈ g.framing, w.proj = g.embedding y ∧
      y ∈ f.surface.carrier ∧ g.embedding y ∈ g.surface.carrier ∧
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ 1) w = w ∧ n (cY y) = m (cY y) := fun y hy => by
    obtain ⟨v, hv, rfl⟩ := f.isFraming'.2.1.bijOn.surjOn hy
    obtain ⟨h1, h2⟩ := f.mem_boundaryTangentSpace_of_mem_outer hv
    have hvf : v ∈ f.framing := f.isFraming'.2.2.2 (Or.inr hv)
    have hvg : tangentMap (𝓡∂ 4) (𝓡∂ 4) g.embedding v ∈ g.framing :=
      g.isFraming'.2.2.2 (Or.inl (mem_image_of_mem _ (hfg ▸ hv)))
    have e1 := tangentMap_eq_of_eqOn_boundary hgφ g.contMDiff_embedding'
      (fun y hy => congrArg g.embedding (hφm 1 y hy)) h1 h2
    have e2 := tangentMap_eq_of_eqOn_boundary ((χ 1).contMDiff.comp g.contMDiff_embedding')
      g.contMDiff_embedding' (hχm 1) h1 h2
    rw [tangentMap_comp ((χ 1).mdifferentiable (by simp))
      (g.contMDiff_embedding'.mdifferentiable (by simp))] at e2
    refine ⟨_, hvg, rfl, f.bijOn_framing.mapsTo hvf, g.bijOn_framing.mapsTo hvg, e2, ?_⟩
    have h3 := hnv _ hvg
    have h4 := hmv _ hvf
    rw [show tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ 1) (tangentMap (𝓡∂ 4) (𝓡∂ 4) g.embedding v) = _ from e2,
      show χ 1 (tangentMap (𝓡∂ 4) (𝓡∂ 4) g.embedding v).proj = g.embedding v.proj from
        hχm 1 _ h2, hKg] at h3
    rw [e1, hφm 1 _ h2, hKg] at h4
    exact h3.symm.trans h4
  -- the surface in the coordinates, and its trace on the sphere
  let S := h.surface.mapImmersion K hKs hKi fun z => (hKd z).1
  set cc : Fin Y.numComponents → ℝ → E4 := fun i t => cY (Y.link i t)
  have hLmem : ∀ x, x ∈ ⋃ i, range (cc i) ↔ ∃ y ∈ Y.link.carrier, cY y = x := fun x => by
    constructor
    · intro hx
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨i, t, rfl⟩
  have hSL : S.carrier ∩ sphere 0 1 = ⋃ i, range (cc i) := by
    ext x
    rw [hLmem]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      rw [mem_sphere_zero_iff_norm] at hx
      rw [hc] at hz
      rcases hz with ⟨w, hw, rfl⟩ | ⟨y, hy, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := (hout w hw).2 hx
        exact ⟨y, hy, by rw [hχm 1 y (Y.link_subset_boundary' hy), hKg]⟩
      · have hyl := (hin y hy).2 hx
        exact ⟨y, hyl, by simp only [hφm 1 y (Y.link_subset_boundary' hyl), hKg]⟩
    · rintro ⟨y, hy, rfl⟩
      have hyb := Y.link_subset_boundary' hy
      obtain ⟨w, hw, -, -, hyg, -⟩ := hvec y hy
      refine ⟨⟨g.embedding y, hc.ge (Or.inl ⟨_, hyg, hχm 1 y hyb⟩), hKg y⟩,
        mem_sphere_zero_iff_norm.2 (hbd y hyb)⟩
  have hgint : ∀ y, ‖cZ (g.embedding y)‖ < 1 := fun y => (hZ.norm_le _).lt_of_ne fun h1 =>
    ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (g.range_subset_interior' (mem_range_self y)) ((hZ.norm_eq_one_iff _).1 h1)
  have hfint : ∀ x, ‖cY (f.embedding x)‖ < 1 := fun x => (hY.norm_le _).lt_of_ne fun h1 =>
    ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (f.range_subset_interior' (mem_range_self x)) ((hY.norm_eq_one_iff _).1 h1)
  have hSb : Disjoint S.boundary (sphere 0 1) := disjoint_left.2 fun x hx hs => by
    obtain ⟨z, hz, rfl⟩ := hx
    rw [mem_sphere_zero_iff_norm] at hs
    rw [h.boundary_eq'] at hz
    obtain hz | ⟨v, -, rfl⟩ := hz
    · obtain ⟨y, -, rfl⟩ := hmid z hs
      exact (hgint y).ne ((hZ.norm_eq_one_iff _).2 (Z.link_subset_boundary' hz))
    · rw [he, hKg] at hs
      exact (hfint v).ne hs
  have htr : ∀ x ∈ ⋃ i, range (cc i), ∃ p ∈ S.frames, p.1.proj = x ∧ ⟪x, (p.1.2 : E4)⟫ ≠ 0 :=
    fun x hx => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      have hb : Y.link i t ∈ (𝓡∂ 4).boundary Y.space :=
        Y.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩)
      obtain ⟨q, hq, hqx, hqv⟩ := exists_frame_transverse g.collar_inner'
        (fun i t => mem_image_of_mem _ (Y.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩)))
        (hKs.comp (χ 1).contMDiff) (fun z => by
          rw [mfderiv_comp z ((hKs _).mdifferentiableAt (by simp))
            ((χ 1).contMDiff.mdifferentiableAt (by simp))]
          exact (hKd _).comp ((χ 1).mfderivToContinuousLinearEquiv (by simp) z).bijective)
        (by
          rintro _ ⟨y, hy, rfl⟩
          rw [comp_apply, hχm 1 y hy, hKg, hbd y hy]) i t
      rw [hcomp (χ 1).contMDiff, comp_apply, comp_apply, hχm 1 _ hb, hKg] at hqv
      refine ⟨_, mem_image_of_mem _ (hfr.ge (Or.inl (mem_image_of_mem _ hq))), ?_, hqv⟩
      show K (χ 1 q.1.proj) = cY (Y.link i t)
      rw [hqx, hχm 1 _ hb, hKg]
  obtain ⟨W, P, hW, hLW, hP, hPS, hPf, hPL⟩ := exists_retraction_of_transverse (c := cc)
    (fun i => (hY.contMDiff.comp (Y.link.contMDiff i)).contDiff)
    (fun i => (Y.link.periodic i).comp cY)
    (fun i t hd0 => by
      refine Y.link.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring
        ((hY.bijective_mfderiv _).1 ?_))
      have e := mfderiv_comp t ((hY.contMDiff _).mdifferentiableAt (by simp))
        ((Y.link.contMDiff i t).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at e
      exact (DFunLike.congr_fun e (1 : ℝ)).symm.trans (hd0.trans (map_zero _).symm))
    (fun i j s t hst => Y.link.injective (hY.injective hst)) hSL hSb htr
  have hLS : ∀ x ∈ ⋃ i, range (cc i), x ∈ S.carrier ∧ x ∈ sphere (0 : E4) 1 := fun x hx => hSL.ge hx
  have hoff : ∀ x ∈ ⋃ i, range (cc i), fderiv ℝ P x (n x) ≠ n x := fun x hx hPx => by
    obtain ⟨y, hy, rfl⟩ := (hLmem x).1 hx
    obtain ⟨w, hw, hwy, -, -, hχw, -⟩ := hvec y hy
    have hxw : cY y = K (χ 1 w.proj) := by
      rw [hwy, hχm 1 y (Y.link_subset_boundary' hy), hKg]
    rw [hxw] at hx hPx
    obtain ⟨u, v, huv, hne⟩ := hplane w (hFgn.ge hw)
    obtain ⟨a, b, hab⟩ := exists_fderiv_eq_of_mapsTo hW hP hPS (hLW hx)
      (hPf _ ⟨(hLS _ hx).1, hLW hx⟩)
      (mem_image_of_mem _ (hfr.ge (Or.inl (mem_image_of_mem _ (hFgf.le huv)))))
      (n (K (χ 1 w.proj)))
    refine hne a b (hχd _ ((hKd _).1 ((hnv w hw).trans (hPx.symm.trans (hab.trans ?_)))))
    simp only [map_add, map_smul]
    rfl
  have hSc : IsCompact S.carrier := by
    obtain ⟨T, _, _, _, _, _, -, ι, hι, -, -, h1, -⟩ := S.exists_parametrization'
    exact h1 ▸ isCompact_range hι.continuous
  obtain ⟨Θ, hΘ, hΘf, hΘm⟩ := exists_supportedFamily_turning_of_retraction (O := J ⁻¹' ball 0 1)
    (hSL ▸ hSc.inter_right isClosed_sphere) hW hLW (isOpen_ball.preimage hJ.continuous)
    (fun x hx => by
      obtain ⟨y, -, rfl⟩ := (hLmem x).1 hx
      rw [mem_preimage, hJg]
      exact mem_ball_zero_iff.2 (hgint y)) hP hn.contDiffOn hm.contDiffOn hSc.isClosed
    isClosed_sphere (fun x hx => (hLS x hx).1) hPf hPL (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := (hLmem x).1 hx
      obtain ⟨-, -, -, -, -, -, e⟩ := hvec y hy
      exact e) hoff
  obtain ⟨V', ψ, hV', hbV', hψ, hψe⟩ := hZ.exists_isotopy
    (Θ := fun t z => J (Θ t (J' z))) ((show J' ⁻¹' (J ⁻¹' ball 0 1) = ball (0 : E4) 1 from
      ext fun z => by simp only [mem_preimage, hJi']) ▸
        isSupportedFamily_pullback hΘ hJ' hJ hJi' hJi)
  have hKψ : ∀ t z, K (ψ t z) = Θ t (K z) := fun t z => by simp only [hK, hψe, hJi]
  have hψS : ∀ t, ∀ z ∈ h.surface.carrier, ψ t z = z := fun t z hz =>
    hKi ((hKψ t z).trans (hΘf t _ (Or.inl (mem_image_of_mem K hz))))
  have hψm : ∀ t, ∀ y ∈ (𝓡∂ 4).boundary Y.space, ψ t (g.embedding y) = g.embedding y :=
    fun t y hy => hKi ((hKψ t _).trans (hΘf t _ (Or.inr (mem_sphere_zero_iff_norm.2
      ((congrArg norm (hKg y)).trans (hbd y hy))))))
  -- the isotopy of the outer ball, changed so that the framings agree near the middle sphere
  let χ' : ℝ → Z.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.space := fun t => (χ t).trans (ψ t)
  have hχ' : IsIsotopyFixing (V ∩ V' ∪ g.embedding '' (𝓡∂ 4).boundary Y.space) χ' := by
    refine ⟨hψ.1.comp (contMDiff_fst.prodMk hχ.1), fun x => ?_, fun t x hx => ?_⟩
    · exact (congrArg (ψ 0) (hχ.2.1 x)).trans (hψ.2.1 x)
    · rcases hx with hx | ⟨y, hy, rfl⟩
      · exact (congrArg (ψ t) (hχ.2.2 t x (Or.inl hx.1))).trans (hψ.2.2 t x hx.2)
      · exact (congrArg (ψ t) (hχm t y hy)).trans (hψm t y hy)
  have hχS : ∀ w ∈ g.surface.carrier, χ' 1 w = χ 1 w := fun w hw =>
    hψS 1 _ (hc.ge (Or.inl (mem_image_of_mem _ hw)))
  have hT : tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ' 1) =
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) ∘ tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ 1) :=
    tangentMap_comp ((ψ 1).mdifferentiable (by simp)) ((χ 1).mdifferentiable (by simp))
  have hc' : h.surface.carrier =
      χ' 1 '' g.surface.carrier ∪ (fun y => g.embedding (φ 1 y)) '' f.surface.carrier := by
    rw [image_congr hχS]
    exact hc
  have hfr' : h.surface.frames =
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ' 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ' 1)) ''
        g.surface.frames ∪
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) fun y => g.embedding (φ 1 y))
        (tangentMap (𝓡∂ 4) (𝓡∂ 4) fun y => g.embedding (φ 1 y)) '' f.surface.frames := by
    rw [hT, ← Prod.map_comp_map, image_comp, image_congr (s := Prod.map _ _ '' g.surface.frames)
      fun q hq => map_frames_eq_of_eqOn (ψ 1).contMDiff (hψS 1) (hfr.ge (Or.inl hq)), image_id']
    exact hfr
  -- the framing
  set N : Set (TangentBundle (𝓡∂ 4) Z.space) := tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ' 1) '' g.framing ∪
    tangentMap (𝓡∂ 4) (𝓡∂ 4) (fun y => g.embedding (φ 1 y)) '' f.framing
  let n' : E4 → E4 := fun x => fderiv ℝ (Θ 1) x (n x)
  have hn' : ContDiff ℝ ∞ n' := ((hΘ.contDiff 1).fderiv_right (m := ∞) (by simp)).clm_apply hn
  have hnm : ∀ z ∈ h.surface.carrier, ‖K z‖ = 1 → n' (K z) = m (K z) := fun z hz h1 =>
    hΘm.self_of_nhdsSet _ (hSL.le ⟨mem_image_of_mem K hz, mem_sphere_zero_iff_norm.2 h1⟩)
      (mem_image_of_mem K hz)
  have hNv : ∀ p ∈ N, p.proj ∈ h.surface.carrier ∧ ((tangentMap (𝓡∂ 4) (𝓡 4) K p).2 : E4) =
      if 1 ≤ ‖K p.proj‖ then n' (K p.proj) else m (K p.proj) := by
    rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · have hvS := g.bijOn_framing.mapsTo hv
      have hp : (tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ' 1) v).proj = χ 1 v.proj := hχS _ hvS
      refine ⟨hc'.ge (Or.inl (mem_image_of_mem _ hvS)), ?_⟩
      rw [if_pos (hp ▸ (hout _ hvS).1), hp, hT, comp_apply]
      have e : K ∘ ψ 1 = Θ 1 ∘ K := funext (hKψ 1)
      have e' : tangentMap (𝓡∂ 4) (𝓡 4) K ∘ tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) =
          tangentMap (𝓡 4) (𝓡 4) (Θ 1) ∘ tangentMap (𝓡∂ 4) (𝓡 4) K := by
        rw [← hcomp (ψ 1).contMDiff, e]
        exact tangentMap_comp ((hΘ.contDiff 1).contMDiff.mdifferentiable (by simp))
          (hKs.mdifferentiable (by simp))
      have e'' := congrArg (fun q => (q.2 : E4))
        (congrFun e' (tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ 1) v))
      refine e''.trans ?_
      show mfderiv (𝓡 4) (𝓡 4) (Θ 1) (K (χ 1 v.proj))
        (tangentMap (𝓡∂ 4) (𝓡 4) K (tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ 1) v)).2 = _
      rw [mfderiv_eq_fderiv]
      exact congrArg (fderiv ℝ (Θ 1) (K (χ 1 v.proj))) (hnv v hv)
    · have hvS := f.bijOn_framing.mapsTo hv
      have hz := hc'.ge (Or.inr (mem_image_of_mem _ hvS))
      refine ⟨hz, (hmv v hv).trans ?_⟩
      split_ifs with h1
      · exact (hnm _ hz ((hin _ hvS).1.antisymm h1)).symm
      · rfl
  have hNs : ∀ z ∈ h.surface.carrier, ∃ p ∈ N, p.proj = z := fun z hz => by
    rcases hc'.le hz with ⟨w, hw, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := g.bijOn_framing.surjOn hw
      exact ⟨_, Or.inl (mem_image_of_mem _ hv), rfl⟩
    · obtain ⟨v, hv, rfl⟩ := f.bijOn_framing.surjOn hy
      exact ⟨_, Or.inr (mem_image_of_mem _ hv), rfl⟩
  obtain ⟨F, hF⟩ := exists_surface_of_locally (S := h.surface) (N := N) hKs hKd
    (fun p hp p' hp' e => by
      have h1 := (hNv p hp).2
      rw [e, ← (hNv p' hp').2] at h1
      obtain ⟨x, v⟩ := p
      obtain ⟨x', v'⟩ := p'
      obtain rfl : x = x' := e
      exact congrArg _ ((hKd x).1 h1))
    (by
      rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact exists_frame_tangentMap (fun z => ((χ' 1).mfderivToContinuousLinearEquiv (by simp)
          z).injective) (subset_union_left.trans hfr'.ge) (hFgf ▸ hplane v (hFgn.ge hv))
      · exact exists_frame_tangentMap hgφd (subset_union_right.trans hfr'.ge)
          (hFff ▸ hplane v (hFfn.ge hv)))
    (fun z₀ hz₀ => by
      rcases lt_or_ge 1 ‖K z₀‖ with h1 | h1
      · refine ⟨n', hn', ?_⟩
        filter_upwards [hKs.continuous.norm.continuousAt.eventually_const_lt h1] with z hz hzS
        obtain ⟨p, hp, rfl⟩ := hNs z hzS
        exact ⟨p, hp, rfl, (hNv p hp).2.trans (if_pos hz.le)⟩
      · have key : ∀ᶠ z in 𝓝 z₀, z ∈ h.surface.carrier → 1 ≤ ‖K z‖ → n' (K z) = m (K z) := by
          rcases h1.lt_or_eq with h1 | h1
          · filter_upwards [hKs.continuous.norm.continuousAt.eventually_lt_const h1] with z hz _ h2
            exact (hz.not_ge h2).elim
          · filter_upwards [hKs.continuous.continuousAt.eventually (hΘm.filter_mono (nhds_le_nhdsSet
              (hSL.le ⟨mem_image_of_mem K hz₀, mem_sphere_zero_iff_norm.2 h1⟩)))] with z hz hzS _
            exact hz (mem_image_of_mem K hzS)
        refine ⟨m, hm, ?_⟩
        filter_upwards [key] with z hz hzS
        obtain ⟨p, hp, rfl⟩ := hNs z hzS
        refine ⟨p, hp, rfl, (hNv p hp).2.trans ?_⟩
        split_ifs with h2
        exacts [hz hzS h2, rfl])
  have hsub : tangentMap (𝓡∂ 4) (𝓡∂ 4) h.embedding '' f.inner ∪ g.outer ⊆ N := by
    rintro v (⟨v, hv, rfl⟩ | hv)
    · have e : (fun y => g.embedding (φ 1 y)) ∘ f.embedding = h.embedding := funext fun x =>
        (congrArg g.embedding (hφ.2.2 1 _ (Or.inl (hrU (mem_range_self x))))).trans (he x).symm
      rw [← e, tangentMap_comp (hgφ.mdifferentiable (by simp))
        (f.contMDiff_embedding'.mdifferentiable (by simp))]
      exact Or.inr (mem_image_of_mem _ (f.isFraming'.2.2.2 (Or.inl (mem_image_of_mem _ hv))))
    · obtain ⟨h1, h2⟩ := g.mem_boundaryTangentSpace_of_mem_outer hv
      have e := tangentMap_eq_of_eqOn_boundary (χ' 1).contMDiff contMDiff_id
        (fun y hy => hχ'.2.2 1 y (Or.inl ⟨hbV hy, hbV' hy⟩)) h1 h2
      rw [tangentMap_id] at e
      exact Or.inl ⟨v, g.isFraming'.2.2.2 (Or.inr hv), e⟩
  exact ⟨{ h with
      inner := f.inner
      outer := g.outer
      framing := N
      isFraming' := ⟨f.isFraming'.1, g.isFraming'.2.1, ⟨F, hF⟩, hsub⟩ },
    U, V ∩ V', φ, χ', hU, hrU, hφ, hV.inter hV', subset_inter hbV hbV', hχ', he, hc', hfr', rfl⟩

end BallCobordism

end FoamCat

end
