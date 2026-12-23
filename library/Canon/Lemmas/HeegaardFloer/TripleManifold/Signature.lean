/-
The signature of the four-manifold of a Heegaard triple.
-/
import Canon.Lemmas.FurtherTheory.RhoInvariant.OrdinarySignature
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Identification
import Canon.Lemmas.HeegaardFloer.TripleManifold.Seam
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.FurtherNotions.PantsBundle.Formula

/-!
# The signature of the four-manifold of a Heegaard triple

We cut the four-manifold of a Heegaard triple along the part over a median of the triangle.  All
classes of its relative cohomology are exact on each half, so the signature of the manifold is the
correction term of the cut: minus the Maslov index of the classes of the surface that extend over
the three handlebodies.

## Main results

* `FloerAnalysis.TripleManifold.isSignature_of_preserves`.
-/

open Set Topology Function AlgebraicTopology
open BordismPresentation.SignatureLayer
open PlanarDomain (planeOrientation)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FloerAnalysis.TripleManifold

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {d : ℕ} {ι : Fin 3 → S → Manifold3.handlebody d} {X : Type} [TopologicalSpace X]
  [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] {h : Space ι ≃ₜ X}
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {o : Manifold.Orientation (𝓡∂ 4) X}

/-- **The signature of the four-manifold of a Heegaard triple** is minus the Maslov index, for the
cup product on the surface, of the classes that extend over the three handlebodies. -/
theorem isSignature_of_preserves (hι : ∀ i, IsEmbedding (ι i))
    (hY : ∀ i u, u ∈ range (ι i) ↔ (u : ℂ × ℝ) ∈ frontier (Manifold3.handlebody d))
    (hb : ∀ x, x ∈ (𝓡∂ 4).boundary X ↔ shadow h x ∈ vertices)
    (ho : ((planeOrientation.restrictOpens openTriangle).prod oS).Preserves o (inner h))
    {w : singularChain S (1 + 1)} (hw : Manifold.IsFundamentalCycle oS w)
    (hw0 : singularChainBoundary S (1 + 1) w = 0) :
    Manifold.IsSignature 1 o (-(cupOn hw0).maslovIndexB
      (LinearMap.range (singularCohomologyB.map ℝ ℝ 1
        (⟨ι 0, (hι 0).continuous⟩ : C(S, Manifold3.handlebody d))))
      (LinearMap.range (singularCohomologyB.map ℝ ℝ 1
        (⟨ι 1, (hι 1).continuous⟩ : C(S, Manifold3.handlebody d))))
      (LinearMap.range (singularCohomologyB.map ℝ ℝ 1
        (⟨ι 2, (hι 2).continuous⟩ : C(S, Manifold3.handlebody d))))) := by
  have : CompactSpace (Manifold3.handlebody d) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody d)
  have : CompactSpace (Space ι) := compactSpace_space ι
  have : CompactSpace X := h.compactSpace
  have : Nonempty X := ⟨edge h (Classical.arbitrary S)⟩
  have hinj : ∀ i, Injective (ι i) := fun i => (hι i).injective
  -- the wall
  obtain ⟨ρ, G, hρ⟩ := TopManifold.exists_isCollarSqueeze (n := 3)
    (TopManifold.isTopologicalManifold_of_compactSpace fun x =>
      Manifold3.exists_handlebody_halfSpaceChart d x)
  have hYι : ∀ i, TopManifold.boundary 3 (Manifold3.handlebody d) = range (ι i) := fun i => by
    rw [Manifold3.boundary_handlebody]
    exact Set.ext fun u => (hY i u).symm
  have hY' : ∀ i, TopManifold.boundary 3 (Manifold3.handlebody d) ⊆ range (ι i) := fun i =>
    (hYι i).subset
  obtain ⟨W, H, hW⟩ := exists_isWall (h := h) hinj hρ fun i p => (hYι i).symm ▸ mem_range_self p
  obtain ⟨z, a, b, s, c, v, hz, hv, hv0, hab, ha, hb', hs, hc, hsc, hΦ⟩ :=
    hW.exists_seam (oS := oS) hρ hinj hY' hb ho
  set T := (𝓡∂ 4).boundary X with hT
  set A : Set X := {x | W x < 1 / 4} with hA
  set B : Set X := {x | 0 < W x} with hB
  have hAo : IsOpen A := isOpen_lt W.continuous continuous_const
  have hBo : IsOpen B := isOpen_lt continuous_const W.continuous
  have hAB : A ∪ B = univ := eq_univ_of_forall fun x => (lt_or_ge 0 (W x)).elim Or.inr fun h1 =>
    Or.inl (h1.trans_lt (by norm_num : (0 : ℝ) < 1 / 4))
  -- the three handlebodies
  have hTv : ∀ x, x ∈ T ↔ ∃ j, shadow h x = vertex j := fun x =>
    (hb x).trans mem_vertices_iff_exists
  have hv2 : ∀ x, shadow h x = vertex 2 → coord 2 (shadow h x) ≠ 0 := fun x hx => by
    rw [hx, coord_vertex, if_pos rfl]
    exact one_ne_zero
  have hcA : IsCarriedBy (T ∩ A) (edge h) ⟨ι 0, (hι 0).continuous⟩ :=
    hW.isCarriedBy_wing hι (by decide) hTv (fun u => by
      show W _ < 1 / 4
      rw [hW.wall_wing]
      have h1 := hρ.nonneg u
      simp
      linarith) fun x hx hx2 =>
      hW.push_mem_part hρ hY' (Or.inl rfl) (Or.inr hx) (Or.inr (hv2 x hx2))
  have hcB : IsCarriedBy (T ∩ B) (edge h) ⟨ι 1, (hι 1).continuous⟩ :=
    hW.isCarriedBy_wing hι (by decide) hTv (fun u => by
      show 0 < W _
      rw [hW.wall_wing]
      have h1 := hρ.nonneg u
      simp
      linarith) fun x hx hx2 =>
      hW.push_mem_part hρ hY' (Or.inr hx) (Or.inl rfl) (Or.inr (hv2 x hx2))
  let k : C(S, ↥(A ∩ B)) := ⟨fun p => ⟨edge h p, (hcA.mem p).2, (hcB.mem p).2⟩, by fun_prop⟩
  have hcF : IsCarriedBy (A ∩ B) (edge h) k :=
    ⟨⟨⟨Subtype.val, continuous_subtype_val⟩, fun x => x.2, rfl⟩, ContinuousMap.id _, fun _ _ => rfl⟩
  -- the correction term
  have hfin : FiniteDimensional ℝ (relativeCohomology ℝ X ℝ T (1 + 1)) := by
    have : SecondCountableTopology (EuclideanHalfSpace 4) :=
      inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
    have : SecondCountableTopology X :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) X
    rw [hT, ← TopManifold.boundary_eq_modelBoundary]
    exact FurtherTheory.Rho.finiteDimensional_relativeCohomology_boundary
      TopManifold.IsTopologicalManifold.of_chartedSpace 1
  have hfinS : FiniteDimensional ℝ (singularCohomologyB ℝ S ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ 𝓘(ℝ, ℂ) _
  obtain ⟨R, -, hR⟩ := exists_fibreCoord h hinj
  have hη : IsEmbedding (edge h) := ((edge h).continuous.isClosedEmbedding fun p q hpq =>
    (hR _).symm.trans ((congrArg R hpq).trans (hR _))).isEmbedding
  have hmid := sigPos_sub_sigNeg_exactClasses_eq_neg_maslovIndexB hz.2.1 hs hc hsc hAo hBo hAB hab
    ha hb' hcA hcB hcF (fun e he he0 => ?_) hv0 hΦ
  · have htop : exactClasses T A 1 ⊓ exactClasses T B 1 = ⊤ := eq_top_iff.2 fun a _ =>
      ⟨mem_exactClasses hinj (hW.push_zero hρ) (j := 1) (fun x hx =>
        hW.push_mem_part hρ hY' (Or.inl (by simp)) (Or.inr hx) (Or.inl (by simp)))
          (fun x hx => (hTv x).2 ⟨1, hx⟩) a,
        mem_exactClasses hinj (hW.push_zero hρ) (j := 0) (fun x hx =>
        hW.push_mem_part hρ hY' (Or.inr hx) (Or.inl (by simp)) (Or.inl (by simp)))
          (fun x hx => (hTv x).2 ⟨0, hx⟩) a⟩
    have hres : ∀ U : Submodule ℝ (relativeCohomology ℝ X ℝ T (1 + 1)), U = ⊤ →
        (sigPos ((cupForm hz.2.1).toQuadraticMap.restrict U) : ℤ) -
          sigNeg ((cupForm hz.2.1).toQuadraticMap.restrict U) =
        (sigPos (cupForm hz.2.1).toQuadraticMap : ℤ) - sigNeg (cupForm hz.2.1).toQuadraticMap := by
      rintro _ rfl
      have hs : Surjective (Submodule.subtype (⊤ : Submodule ℝ
          (relativeCohomology ℝ X ℝ T (1 + 1)))) := fun x => ⟨⟨x, trivial⟩, rfl⟩
      have hk : ((cupForm hz.2.1).toQuadraticMap.restrict ⊤).comp LinearMap.id =
          (cupForm hz.2.1).toQuadraticMap.comp (Submodule.subtype ⊤) := rfl
      rw [QuadraticForm.sigPos_eq_of_comp_eq surjective_id hs hk,
        QuadraticForm.sigNeg_eq_of_comp_eq surjective_id hs hk]
    have hm : ∀ {x}, W x = 1 / 8 → x ∈ A ∩ B := fun {x} hx => by
      constructor
      · show W x < 1 / 4
        rw [hx]
        norm_num
      · show 0 < W x
        rw [hx]
        norm_num
    rw [hres _ htop, cupOn_eq_of_homologous hv0 hw0 (hv.exists_boundary_eq_sub hw),
      hW.range_map_wall hι (fun s p => hm (by
        rw [hW.wall_base, coord_median]
        ring)) (fun u => hm (by
        rw [hW.wall_handle, coord_median]
        simp)) (fun x hx =>
        hW.push_mem_part hρ hY' (Or.inr hx.2) (Or.inr hx.1) (Or.inl rfl)) (fun p => rfl)] at hmid
    exact isSignature_of_cupForm (m := 1 + 1) rfl hz hmid
  · let F : C(I × ↥(T ∩ A ∩ B), X) :=
      H.comp ((ContinuousMap.id I).prodMap ((ContinuousMap.id X).restrict (T ∩ A ∩ B)))
    have hFD : ∀ z, F z ∈ T ∩ A ∩ B := fun z => by
      obtain ⟨h1, h2⟩ := hW.push_mem_Ioo hρ z.2.2.2 z.2.2.1.2 z.1
      exact ⟨⟨(hb _).2 ((hW.shadow_push _ _).symm ▸ (hb _).1 z.2.2.1.1), h2⟩, h1⟩
    obtain ⟨e', he', hval⟩ := exists_cycle_of_deformation hη F
      (F.comp ⟨fun z => (1, z.2), by fun_prop⟩) hFD (fun z => hFD _) (fun x => hW.push_zero hρ x)
      (fun x => rfl) (fun x => hW.push_mem_range_edge hρ hY' x.2.2 x.2.1.2
        (hW.shadow_eq_vertex_two hρ x.2.2 x.2.1.2 ((hb x).1 x.2.1.1))) he he0
    exact ⟨e', he', hval⟩

end FloerAnalysis.TripleManifold
