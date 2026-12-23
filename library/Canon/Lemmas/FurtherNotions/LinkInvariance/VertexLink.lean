/-
The link of a vertex is invariant under piecewise linear homeomorphisms.
-/
import Canon.Lemmas.FurtherNotions.LinkInvariance.ConeWeights
import Canon.Lemmas.SimplicialComplex.PLEquivComposition

/-!
# Piecewise linear homeomorphisms keep the links of vertices

* `FurtherNotions.LinkInvariance.nonempty_plEquiv_link`: if a piecewise linear homeomorphism takes a
  vertex `x` of a complex `K` to a vertex `y` of a complex `L`, the link of `x` in `K` and the link
  of `y` in `L` are piecewise linearly homeomorphic.
* `FurtherNotions.LinkInvariance.nonempty_plEquiv_link_of_space_eq`: the links of a common vertex of
  two finite complexes with the same polyhedron are piecewise linearly homeomorphic.
-/

open Finsupp Set Geometry Geometry.SimplicialComplex

noncomputable section

namespace FurtherNotions.LinkInvariance

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- An affine map takes the point with given weights of sum `1` to the combination of the images. -/
theorem affineMap_linearCombination (g : E →ᵃ[ℝ] F) {l : E →₀ ℝ} (h1 : coordSum E l = 1) :
    g (linearCombination ℝ id l) = linearCombination ℝ g l := by
  have hg : linearCombination ℝ g =
      g.linear ∘ₗ linearCombination ℝ id + (coordSum E).smulRight (g 0) := by
    ext a
    simpa using congrFun g.decomp a
  rw [hg, LinearMap.add_apply, LinearMap.smulRight_apply, h1, one_smul]
  exact congrFun g.decomp _

/-- **The link of a vertex in a fine subdivision.**  Let `T` be a finite complex with the polyhedron
of `K` and with the vertex `x`, on whose simplices the piecewise linear homeomorphism `e` from `K`
to `L` is affine, with images in simplices of `L`. If `e x` is a vertex of `L`, its link in `L` is
piecewise linearly homeomorphic to the standard realisation of the link of `x` in `T`. -/
theorem nonempty_plEquiv_onFinsupp_link [DecidableEq E] [DecidableEq F]
    {K T : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} (e : PLEquiv K L)
    (hT : T.faces.Finite) (hTK : T.space = K.space)
    (he : ∀ σ ∈ T.faces, ∃ g : E →ᵃ[ℝ] F, (∀ y : K.space, (y : E) ∈ convexHull ℝ (σ : Set E) →
      (e.toFun y : F) = g y) ∧
        ∃ u ∈ L.faces, g '' convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (u : Set F))
    (x : K.space) (hx : {(x : E)} ∈ T.faces) (hy : {(e.toFun x : F)} ∈ L.faces) :
    Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) (T.link {(x : E)}).toPreAbstractSimplicialComplex)
      (L.link {(e.toFun x : F)})) := by
  classical
  set w : F := ((e.toFun x : L.space) : F) with hw
  -- the images of the vertices
  let φ : E → F := fun a => if h : a ∈ K.space then (e.toFun ⟨a, h⟩ : L.space) else (0 : F)
  have hφ : ∀ y : K.space, φ y = (e.toFun y : L.space) := fun y => dif_pos y.2
  -- on each cone `e` is linear
  have hval : ∀ c ∈ coneWeights (T.link {(x : E)}).toPreAbstractSimplicialComplex, ∀ r : ℝ,
      0 ≤ r → r * coordSum E c ≤ 1 → ∃ y : K.space, (y : E) = x + r • offset (x : E) id c ∧
        ((e.toFun y : L.space) : F) = w + r • offset w φ c := by
    intro c hc r hr hrc
    obtain ⟨⟨σ, hσ, hxσ, hcσ⟩, -⟩ := exists_face_of_mem_coneWeights hx hc
    have hW := smul_add_single_mem_weights hx hc hr hrc
    obtain ⟨g, hg, -⟩ := he σ hσ
    have hWσ : (r • c + Finsupp.single (x : E) (1 - r * coordSum E c)).support ⊆ σ :=
      support_add.trans (Finset.union_subset (support_smul.trans hcσ)
        (support_single_subset.trans (Finset.singleton_subset_iff.2 hxσ)))
    have hmem : (x : E) + r • offset (x : E) id c ∈ convexHull ℝ (σ : Set E) :=
      mem_convexHull_iff_exists_finsupp.2
        ⟨_, hWσ, hW.2.1, hW.2.2, linearCombination_smul_add_single _ _ _⟩
    have hmemK : (x : E) + r • offset (x : E) id c ∈ K.space :=
      hTK.subset (T.convexHull_subset_space hσ hmem)
    have hgφ : ∀ a ∈ σ, g a = φ a := fun a ha => by
      have haσ : a ∈ convexHull ℝ (σ : Set E) := subset_convexHull ℝ _ ha
      have haK : a ∈ K.space := hTK.subset (T.convexHull_subset_space hσ haσ)
      rw [← hg ⟨a, haK⟩ haσ, ← hφ ⟨a, haK⟩]
    refine ⟨⟨_, hmemK⟩, rfl, (hg ⟨_, hmemK⟩ hmem).trans ?_⟩
    change g ((x : E) + r • offset (x : E) id c) = _
    rw [← linearCombination_smul_add_single, affineMap_linearCombination g hW.2.2]
    have hgφ' : ∀ W : E →₀ ℝ, W.support ⊆ σ → linearCombination ℝ g W = linearCombination ℝ φ W :=
      fun W hW => by
        rw [linearCombination_apply, linearCombination_apply]
        exact Finsupp.sum_congr fun a ha => by rw [hgφ a (hW ha)]
    rw [hgφ' _ hWσ, map_add, map_smul, linearCombination_single, hφ x, offset_eq, ← hw]
    module
  have hinj : InjOn (offset w φ) (coneWeights (T.link {(x : E)}).toPreAbstractSimplicialComplex) := by
    intro c hc d hd h
    obtain ⟨r, hr, hrc, hrd⟩ := exists_pos_mul_le_one (coordSum E c) (coordSum E d)
    obtain ⟨y, hy, hey⟩ := hval c hc r hr.le hrc
    obtain ⟨z, hz, hez⟩ := hval d hd r hr.le hrd
    have hyz : y = z := e.toEquiv.injective (Subtype.ext (by
      rw [h] at hey
      exact hey.trans hez.symm))
    refine injOn_offset hx hc hd (smul_right_injective E hr.ne' (add_left_cancel (a := (x : E)) ?_))
    exact hy.symm.trans ((congrArg Subtype.val hyz).trans hz)
  have hsurj : ∀ c ∈ coneWeights (L.link {w}).toPreAbstractSimplicialComplex,
      ∃ μ ∈ coneWeights (T.link {(x : E)}).toPreAbstractSimplicialComplex,
        offset w φ μ = offset w id c := by
    intro c hc
    obtain ⟨r, hr, hrc, -⟩ := exists_pos_mul_le_one (coordSum F c) 0
    have hray : ∀ t ∈ Ioc 0 r, w + t • offset w id c ∈ L.space := by
      intro t ht
      have hc0 : 0 ≤ coordSum F c := by
        rcases eq_or_ne c 0 with rfl | h
        · rw [map_zero]
        · exact (coordSum_pos hc.1 h).le
      exact mem_space_iff_exists_weights.2 ⟨_, smul_add_single_mem_weights hy hc ht.1.le
        ((mul_le_mul_of_nonneg_right ht.2 hc0).trans hrc), linearCombination_smul_add_single _ _ _⟩
    -- the inverse of `e` is affine on an initial segment of the ray
    obtain ⟨-, S, hS, hSL, hinv⟩ := e.isPLMap_invFun
    obtain ⟨s, hs, hws, t₀, ht₀, hts⟩ := exists_face_of_ray hS hr fun t ht =>
      hSL.symm.subset (hray t ht)
    obtain ⟨g, hg⟩ := hinv s hs
    have hgw : g w = x := (hg (e.toFun x) hws).symm.trans
      (congrArg Subtype.val (e.toEquiv.symm_apply_apply x))
    have hback : ∀ t ∈ Ioc 0 t₀, ∃ y : K.space, (y : E) = x + t • g.linear (offset w id c) ∧
        ((e.toFun y : L.space) : F) = w + t • offset w id c := by
      intro t ht
      have hmem : w + t • offset w id c ∈ convexHull ℝ (s : Set F) := by
        have := (convex_convexHull ℝ (s : Set F)).add_smul_mem hws hts
          (t := t / t₀) ⟨(div_pos ht.1 ht₀.1).le, (div_le_one ht₀.1).2 ht.2⟩
        rwa [smul_smul, div_mul_cancel₀ _ ht₀.1.ne'] at this
      have hL : w + t • offset w id c ∈ L.space := hray t ⟨ht.1, ht.2.trans ht₀.2⟩
      refine ⟨e.invFun ⟨_, hL⟩, (hg ⟨_, hL⟩ hmem).trans ?_,
        congrArg Subtype.val (e.toEquiv.apply_symm_apply ⟨_, hL⟩)⟩
      change g (w + t • offset w id c) = _
      rw [add_comm w, ← vadd_eq_add, g.map_vadd, hgw, vadd_eq_add, map_smul, add_comm]
    obtain ⟨μ, hμ, hμu⟩ := exists_coneWeights_of_ray hT hx ht₀.1 fun t ht => by
      obtain ⟨y, hy, -⟩ := hback t ht
      exact hTK.symm.subset (hy ▸ y.2)
    refine ⟨μ, hμ, ?_⟩
    obtain ⟨r', hr', hrμ, hrt⟩ := exists_pos_mul_le_one (coordSum E μ) t₀⁻¹
    have hr't : r' ∈ Ioc 0 t₀ := ⟨hr', (mul_inv_le_iff₀ ht₀.1).1 hrt |>.trans_eq (one_mul _)⟩
    obtain ⟨y, hy, hey⟩ := hval μ hμ r' hr'.le hrμ
    obtain ⟨z, hz, hez⟩ := hback r' hr't
    have hyz : y = z := Subtype.ext (by rw [hy, hz, hμu])
    refine smul_right_injective F hr'.ne' (add_left_cancel (a := w) ?_)
    exact hey.symm.trans ((congrArg (fun y => ((e.toFun y : L.space) : F)) hyz).trans hez)
  obtain ⟨ψ, hψ⟩ := exists_bijOn_link _ L hy φ hinj hsurj fun t ht => by
    obtain ⟨g, hg, u, hu, hgu⟩ := he _ ht.2.2
    have hmem : ∀ a ∈ ({(x : E)} ∪ t : Finset E), φ a ∈ convexHull ℝ (u : Set F) := fun a ha => by
      have haσ : a ∈ convexHull ℝ (({(x : E)} ∪ t : Finset E) : Set E) :=
        subset_convexHull ℝ _ ha
      have haK : a ∈ K.space := hTK.subset (T.convexHull_subset_space ht.2.2 haσ)
      rw [hφ ⟨a, haK⟩, hg ⟨a, haK⟩ haσ]
      exact hgu (mem_image_of_mem g haσ)
    refine ⟨u, hu, (L.vertex_mem_convexHull_iff hy hu).1 ?_, fun i hi =>
      hmem i (Finset.mem_union_right _ hi)⟩
    rw [hw, ← hφ x]
    exact hmem _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  exact ⟨PLEquiv.ofLinearBijOn ((hT.subset fun t ht => ht.1).image _)
    (e.isPLMap_invFun.1.subset fun t ht => ht.1) _ hψ⟩

/-- **Piecewise linear homeomorphisms keep links.**  If a piecewise linear homeomorphism takes a
vertex to a vertex, the links of the two vertices are piecewise linearly homeomorphic. -/
theorem nonempty_plEquiv_link [DecidableEq E] [DecidableEq F] {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} (e : PLEquiv K L) (x : K.space) (hx : {(x : E)} ∈ K.faces)
    (hy : {((e.toFun x : L.space) : F)} ∈ L.faces) :
    Nonempty (PLEquiv (K.link {(x : E)}) (L.link {((e.toFun x : L.space) : F)})) := by
  classical
  -- a subdivision of `K` on whose simplices `e` is affine, with images in simplices of `L`
  obtain ⟨hK, T₀, hT₀, hT₀K, he⟩ := e.isPLMap_toFun
  choose! a ha using he
  obtain ⟨T₁, hT₁, hT₁₀, href₁, hid⟩ := exists_subdivision_image_subset T₀ hT₀ K hK
    (fun _ => AffineMap.id ℝ E) fun s hs => by
      rw [AffineMap.coe_id, image_id]
      exact (T₀.convexHull_subset_space hs).trans hT₀K.subset
  choose! s hs hσs using href₁
  obtain ⟨T₂, hT₂, hT₂₁, href₂, himg⟩ := exists_subdivision_image_subset T₁ hT₁ L
    e.isPLMap_invFun.1 (fun σ => a (s σ)) fun σ hσ => by
      rintro _ ⟨y, hy, rfl⟩
      have hyK : y ∈ K.space := (hT₁₀.trans hT₀K).subset (T₁.convexHull_subset_space hσ hy)
      rw [← ha _ (hs σ hσ) ⟨y, hyK⟩ (hσs σ hσ hy)]
      exact (e.toFun ⟨y, hyK⟩).2
  have hT₂K : T₂.space = K.space := hT₂₁.trans (hT₁₀.trans hT₀K)
  -- with the vertex `x`
  obtain ⟨l, hl, hlx⟩ := mem_space_iff_exists_weights.1 (hT₂K.symm.subset x.2)
  have hx' : {(x : E)} ∈ (T₂.starring hl).faces := by
    refine Or.inr ⟨∅, ⟨fun h => ?_, ?_⟩, by rw [hlx]; rfl⟩
    · exact (support_nonempty_of_weight_sum hl.2.2).ne_empty (Finset.subset_empty.1 h)
    · rw [Finset.empty_union]
      exact hl.1
  have hfin := T₂.finite_faces_starring hT₂ hl
  have hspace : (T₂.starring hl).space = K.space := (T₂.space_starring hl).trans hT₂K
  have href : ∀ ρ ∈ (T₂.starring hl).faces, ∃ τ ∈ T₂.faces, ∃ σ ∈ T₁.faces,
      convexHull ℝ (ρ : Set E) ⊆ convexHull ℝ (τ : Set E) ∧
        convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (σ : Set E) := fun ρ hρ => by
    obtain ⟨τ, hτ, hρτ⟩ := T₂.exists_convexHull_subset_of_mem_starring hl hρ
    obtain ⟨σ, hσ, hτσ⟩ := href₂ τ hτ
    exact ⟨τ, hτ, σ, hσ, hρτ, hτσ⟩
  obtain ⟨e₁⟩ := nonempty_plEquiv_onFinsupp_link (T := T₂.starring hl)
    (PLEquiv.ofLinearBijOn hK hK LinearMap.id (bijOn_id _)) hfin hspace (fun ρ hρ => by
      obtain ⟨τ, hτ, σ, hσ, hρτ, hτσ⟩ := href ρ hρ
      obtain ⟨u, hu, hσu⟩ := hid σ hσ _ (hs σ hσ) (hσs σ hσ)
      exact ⟨AffineMap.id ℝ E, fun _ _ => rfl, u, hu,
        (image_mono (hρτ.trans hτσ)).trans hσu⟩) x hx' hx
  obtain ⟨e₂⟩ := nonempty_plEquiv_onFinsupp_link (T := T₂.starring hl) e hfin hspace
    (fun ρ hρ => by
      obtain ⟨τ, hτ, σ, hσ, hρτ, hτσ⟩ := href ρ hρ
      obtain ⟨u, hu, hτu⟩ := himg τ hτ σ hσ hτσ
      exact ⟨a (s σ), fun y hy => ha _ (hs σ hσ) y (hσs σ hσ (hτσ (hρτ hy))), u, hu,
        (image_mono hρτ).trans hτu⟩) x hx' hy
  exact ⟨e₁.symm.trans e₂⟩

/-- The links of a common vertex of two finite complexes with the same polyhedron are piecewise
linearly homeomorphic. -/
theorem nonempty_plEquiv_link_of_space_eq [DecidableEq E] {K L : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (h : K.space = L.space) {v : E}
    (hv : {v} ∈ K.faces) (hv' : {v} ∈ L.faces) :
    Nonempty (PLEquiv (K.link {v}) (L.link {v})) :=
  nonempty_plEquiv_link (PLEquiv.ofLinearBijOn hK hL LinearMap.id (h ▸ bijOn_id _))
    ⟨v, K.vertices_subset_space hv⟩ hv hv'

end FurtherNotions.LinkInvariance
