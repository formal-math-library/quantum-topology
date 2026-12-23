/-
Maps that carry one ribbon graph onto another, for graphs by curves and squares and by figures.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.CarriedFraming
import Canon.Lemmas.Links2.Proofs.RibbonGraph.Image
import Canon.Lemmas.Port.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Image
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.PicturePushed

/-!
# Ribbon graphs carried onto each other by a map

A map that embeds a neighbourhood of a ribbon graph carries it onto another one when its image is
that graph up to a deformation of the framing along the cores.  This is
`Published2.GraphsIn.IsCarriedBy` for ribbon graphs of oriented 3-manifolds and
`Canon.EmbeddedRibbonGraph.IsCarriedBy` for graphs by curves and squares.  The two agree.

## Main results

* `Published2.Links.RibbonGraph.hasPicture_map`: the image of a picture of a graph is a picture of
  its image.
* `Published2.Links.RibbonGraph.isCarriedBy_iff`: maps that carry one graph onto another up to a
  deformation of the framing.
-/

universe v u

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (ClosedEmbeddedRibbonGraph CouponColour EmbeddedRibbonGraph IsPositiveFrame)
open Canon.Skein (RibbonPicture)
open RibbonGraphB (InManifold)
open RibbonSkein.OtherBridge
open GraphsIn (IsFramingHomotopic EmbedsNear)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o' : Manifold.Orientation (𝓡 3) N}
  {T : InManifold V o} {T' : InManifold V o'} {f : M → N}
  {G : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
  {G' : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) N}

/-- The image of a picture of a graph is a picture of its image. -/
theorem hasPicture_map (h : EmbedsNear o o' f T.support) (hG : IsPictureOf G T) :
    HasPicture (GraphsIn.map T f h) ((RibbonPicture.ofGraph G.1).map f) := by
  have hP : ∀ d ∈ (RibbonPicture.ofGraph G.1).ribbons, d.framed.1 = d.direction.1 := by
    rintro _ ⟨i | i, t, ht, r, hr, rfl⟩ <;> rfl
  obtain ⟨hc, hr, hs⟩ := hasPicture_ofGraph_iff.2 hG
  obtain ⟨U, -, hT, -, -, ho⟩ := id h
  refine ⟨(congrArg (fun S => (fun w : (RibbonGraphB.unitSquare → M) × Arrow V =>
    (f ∘ w.1, w.2)) '' S) hc).trans (Set.ext fun w => ⟨?_, ?_⟩), ?_, ?_⟩
  · rintro ⟨w, ⟨c, hc, hw, hs⟩, rfl⟩
    exact ⟨_, ⟨c, hc, rfl⟩, hw, hs.comp_left f⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, hw, ρ, hρ, hs⟩
    exact ⟨(fun q => c.1 ⟨ρ q, unitSquare_eq ▸ (ρ q).2⟩, w.2), ⟨c, hc, hw, ρ, fun _ => rfl, hs⟩,
      Prod.ext (funext fun q => (hρ q).symm) rfl⟩
  · rintro _ ⟨⟨x, v, n, k⟩, hz, rfl⟩
    obtain ⟨⟨⟨y, b⟩, e, k'⟩, hd, he, hk, h3⟩ := hr _ hz
    obtain rfl : e = ⟨x, v⟩ := he
    obtain rfl : k' = k := hk
    obtain rfl : y = x := hP _ hd
    refine ⟨_, ⟨_, hd, rfl⟩, rfl, rfl, ?_⟩
    obtain ⟨hdim, hp⟩ := (o.preservesAt_iff_other o' f y).1
      (ho _ (hT (RibbonGraphB.InManifold.fst_mem_support_of_mem_strands T hz)))
    refine (iff_of_eq (congrArg (IsPositiveFrame _) (funext fun i => ?_))).1 ((hp _).1 h3)
    simp only [Canon.frameMap, frame3]
    rw [show Fin.cast finrank_euclideanSpace_fin (Fin.cast hdim i) =
      Fin.cast finrank_euclideanSpace_fin i from Fin.ext rfl]
    generalize Fin.cast finrank_euclideanSpace_fin i = j
    fin_cases j <;> rfl
  · rintro _ ⟨d, hd, rfl⟩
    obtain ⟨n, hn⟩ := hs d hd
    exact ⟨_, _, hn, rfl⟩

/-- **Graphs carried onto each other.**  Let `T` and `T'` be pictures of the closed graphs `G` and
`G'`, and let `f` embed a neighbourhood of `T` with its orientation.  Then `f` carries `G` onto
`G'`, up to a deformation of the framing along the cores, exactly when the image of `T` deforms
into `T'` in this way. -/
theorem isCarriedBy_iff [Nonempty M] [T2Space N] [SigmaCompactSpace N]
    (h : EmbedsNear o o' f T.support) (hG : IsPictureOf G T) (hG' : IsPictureOf G' T') :
    EmbeddedRibbonGraph.IsCarriedBy f G.1 G'.1 ↔ GraphsIn.IsCarriedBy f T T' := by
  obtain ⟨U, hU, hTU, hf, hinj, ho⟩ := id h
  have hGU : G.1.image ⊆ U := support_eq_image hG ▸ hTU
  have hbij : ∀ x ∈ U, Bijective (mfderiv (𝓡 3) (𝓡 3) f x) := fun x hx =>
    ((o.preservesAt_iff_other o' f x).1 (ho x hx)).bijective
  have hloc : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x := fun x hx =>
    Port.isLocalDiffeomorphAt_of_injOn hU hf hinj hbij hx
  have : Nonempty N := ⟨f (Classical.arbitrary M)⟩
  obtain ⟨G₁, hG₁, him, hc₁, hcp, hst⟩ := EmbeddedRibbonGraph.exists_image_of_injOn hU hinj hf
    (fun x hx => (hbij x hx).1) G.1 hGU
  have hpic : IsPictureOf ⟨G₁, hG₁.trans G.2⟩ (GraphsIn.map T f h) :=
    hasPicture_ofGraph_iff.1 (EmbeddedRibbonGraph.map_ofGraph_eq_of_strandsAlong_eq hst.symm
      hcp.symm ▸ hasPicture_map h hG)
  have key : EmbeddedRibbonGraph.IsCarriedBy f G.1 G'.1 ↔
      EmbeddedRibbonGraph.IsCarriedBy id G₁ G'.1 := by
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · have hinv := fun x hx => Port.map_nhds_and_contMDiffAt_invFunOn hU hf hinj hx (hbij x hx)
      have hq : ∀ x ∈ G₁.image, MDifferentiableAt (𝓡 3) (𝓡 3) (invFunOn f U) x ∧
          ∀ᶠ z in 𝓝 x, invFunOn f U z ∈ U ∧ f (invFunOn f U z) = z := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := him ▸ hy
        refine ⟨(hinv x (hGU hx)).2.mdifferentiableAt (by simp), ?_⟩
        rw [← (hinv x (hGU hx)).1]
        exact Filter.eventually_of_mem (Filter.image_mem_map (hU.mem_nhds (hGU hx)))
          fun z hz => ⟨invFunOn_mem hz, invFunOn_eq hz⟩
      exact ((EmbeddedRibbonGraph.IsCarriedBy.of_comp hU hinj hloc hGU (g := id) hq
        (isCarriedBy_of_isPictureOf hpic hpic) hc₁).trans_of_contMDiffOn (fun x hx => (hq x hx).1)
          hU hGU hf (fun y hy => (hbij y (hGU hy)).1) hc).congr
            fun x hx => (hq x hx).2.mono fun z hz => hz.2.symm
    · exact EmbeddedRibbonGraph.IsCarriedBy.trans_of_contMDiffOn (g := id)
        (fun x hx => (hloc x (hGU hx)).mdifferentiableAt (by simp)) isOpen_univ (subset_univ _)
        contMDiff_id.contMDiffOn (fun y _ => by
          rw [Canon.differential, mfderiv_id]
          exact injective_id) hc₁ hc
  rw [key]
  exact ⟨fun hc => ⟨h, isFramingHomotopic_of_isCarriedBy hc hpic hG'⟩,
    fun ⟨_, hc⟩ => isCarriedBy_of_isFramingHomotopic hc hpic hG'⟩

end Published2.Links.RibbonGraph

end
