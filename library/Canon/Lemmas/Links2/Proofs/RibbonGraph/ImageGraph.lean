/-
Images of ribbon graphs under embeddings, for graphs by curves and squares and for official graphs.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.Picture
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Published2.GraphsIn.Map

/-!
# Images of ribbon graphs

`Published2.GraphsIn.map` moves a ribbon graph of an oriented 3-manifold by a map that embeds a
neighbourhood of it and keeps the orientation.  `Canon.EmbeddedRibbonGraph.map` moves a graph given
by curves and squares by an injective immersion.  The two images agree.

## Main results

* `Published2.Links.RibbonGraph.hasPicture_map_iff`: graphs by curves and squares.
* `Published2.Links.RibbonGraph.isPictureOf_map_iff`: those without free ends.
-/

universe v u

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (ClosedEmbeddedRibbonGraph CouponColour EmbeddedRibbonGraph IsPositiveFrame)
open Canon.Skein (RibbonPicture)
open Published2.GraphsIn (EmbedsNear)
open RibbonSkein.OtherBridge

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o' : Manifold.Orientation (𝓡 3) N}
  {T : RibbonGraphB.InManifold V o} {f : M → N}

/-- A map that keeps the orientation at a point takes positive frames there to positive frames, and
no others. -/
private theorem isPositiveFrame_image {x : M} (h : o.PreservesAt o' f x)
    (a c : TangentSpace (𝓡 3) x) {b : TangentBundle (𝓡 3) M} (hb : b.1 = x) :
    IsPositiveFrame (o'.toFun (f x)) (frame3 (x := f x) (mfderiv (𝓡 3) (𝓡 3) f x a)
      (tangentMap (𝓡 3) (𝓡 3) f b).2 (mfderiv (𝓡 3) (𝓡 3) f x c)) ↔
      IsPositiveFrame (o.toFun x) (frame3 (x := x) a b.2 c) := by
  obtain ⟨x, b⟩ := b
  obtain rfl : x = _ := hb
  obtain ⟨hdim, hp⟩ := (o.preservesAt_iff_other o' f x).1 h
  refine (iff_of_eq (congrArg (IsPositiveFrame _) (funext fun i => ?_))).trans (hp _).symm
  simp only [Canon.frameMap, frame3]
  rw [show Fin.cast finrank_euclideanSpace_fin (Fin.cast hdim i) =
    Fin.cast finrank_euclideanSpace_fin i from Fin.ext rfl]
  generalize Fin.cast finrank_euclideanSpace_fin i = k
  fin_cases k <;> rfl

/-- **Images of graphs by curves and squares.**  Let an injective immersion `f` embed a
neighbourhood of the ribbon graph `T` with its orientation.  The image of `T` has the picture of the
image of the graph `G` exactly when `T` has the picture of `G`. -/
theorem hasPicture_map_iff (h : EmbedsNear o o' f T.support)
    {G : EmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Injective f) (himm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    HasPicture (GraphsIn.map T f h) (RibbonPicture.ofGraph (G.map hf hinj himm)) ↔
      HasPicture T (RibbonPicture.ofGraph G) := by
  rw [EmbeddedRibbonGraph.ofGraph_map]
  have hP : ∀ d ∈ (RibbonPicture.ofGraph G).ribbons, d.framed.1 = d.direction.1 := by
    rintro _ ⟨i | i, t, ht, r, hr, rfl⟩ <;> rfl
  generalize RibbonPicture.ofGraph G = P at hP
  obtain ⟨U, -, hT, -, -, ho⟩ := id h
  have ho' : ∀ z ∈ T.strands, o.PreservesAt o' f z.1 := fun z hz =>
    ho _ (hT (RibbonGraphB.InManifold.fst_mem_support_of_mem_strands T hz))
  have hcoupons : (fun w : (RibbonGraphB.unitSquare → M) × Arrow V => (f ∘ w.1, w.2)) ''
      {w | ∃ c ∈ P.coupons, w.2 = labelArrow c.2 ∧
        RibbonGraphB.IsSameCoupon (fun q => c.1 ⟨q, unitSquare_eq ▸ q.2⟩) w.1} =
      {w | ∃ c ∈ (P.map (I := 𝓡 3) (J := 𝓡 3) f).coupons, w.2 = labelArrow c.2 ∧
        RibbonGraphB.IsSameCoupon (fun q => c.1 ⟨q, unitSquare_eq ▸ q.2⟩) w.1} := by
    refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨w, ⟨c, hc, hw, hs⟩, rfl⟩
      exact ⟨_, ⟨c, hc, rfl⟩, hw, hs.comp_left f⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, hw, ρ, hρ, hs⟩
      exact ⟨(fun q => c.1 ⟨ρ q, unitSquare_eq ▸ (ρ q).2⟩, w.2), ⟨c, hc, hw, ρ, fun _ => rfl, hs⟩,
        Prod.ext (funext fun q => (hρ q).symm) rfl⟩
  have hmap : Injective (fun w : (RibbonGraphB.unitSquare → M) × Arrow V => (f ∘ w.1, w.2)) :=
    fun w w' hw => Prod.ext (hinj.comp_left (congrArg Prod.fst hw)) (congrArg Prod.snd hw :)
  have hframe : ∀ z ∈ T.strands, ∀ d ∈ P.ribbons, d.direction = ⟨z.1, z.2.1⟩ →
      (IsPositiveFrame (o'.toFun (f z.1)) (frame3 (x := f z.1) (mfderiv (𝓡 3) (𝓡 3) f z.1 z.2.1)
        (tangentMap (𝓡 3) (𝓡 3) f d.framed).2 (mfderiv (𝓡 3) (𝓡 3) f z.1 z.2.2.1)) ↔
        IsPositiveFrame (o.toFun z.1) (frame3 (x := z.1) z.2.1 d.framed.2 z.2.2.1)) :=
    fun z hz d hd hdz => isPositiveFrame_image (ho' z hz) _ _
      ((hP d hd).trans (congrArg Bundle.TotalSpace.proj hdz))
  have htan : Injective (tangentMap (𝓡 3) (𝓡 3) f) := by
    rintro ⟨x, a⟩ ⟨y, b⟩ hab
    obtain rfl : x = y := hinj (congrArg Bundle.TotalSpace.proj hab)
    exact congrArg _ (himm x (Bundle.TotalSpace.mk_injective _ hab))
  constructor
  · intro hm
    refine ⟨hmap.image_injective (hm.coupons_eq.trans hcoupons.symm), fun z hz => ?_,
      fun d hd => ?_⟩
    · obtain ⟨_, ⟨d, hd, rfl⟩, h1, h2, h3⟩ := hm.exists_ribbon _ ⟨z, hz, rfl⟩
      have h4 : d.direction = ⟨z.1, z.2.1⟩ := htan h1
      exact ⟨d, hd, h4, h2, (hframe z hz d hd h4).1 h3⟩
    · obtain ⟨n, z, hz, hn⟩ := hm.exists_strand _ ⟨d, hd, rfl⟩
      obtain ⟨b, v, k⟩ := d
      obtain rfl : v = ⟨z.1, z.2.1⟩ := (@htan ⟨z.1, z.2.1⟩ v (congrArg
        (fun w : Σ y : N, TangentSpace (𝓡 3) y × TangentSpace (𝓡 3) y × V =>
          (⟨w.1, w.2.1⟩ : TangentBundle (𝓡 3) N)) hn)).symm
      obtain rfl : k = z.2.2.2 := (congrArg (fun w : Σ y : N, TangentSpace (𝓡 3) y ×
        TangentSpace (𝓡 3) y × V => w.2.2.2) hn).symm
      exact ⟨z.2.2.1, hz⟩
  · intro hm
    refine ⟨?_, ?_, fun d hd => ?_⟩
    · exact (congrArg _ hm.coupons_eq).trans hcoupons
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨d, hd, h1, h2, h3⟩ := hm.exists_ribbon z hz
      exact ⟨_, ⟨d, hd, rfl⟩, congrArg (tangentMap (𝓡 3) (𝓡 3) f) h1, h2,
        (hframe z hz d hd h1).2 h3⟩
    · obtain ⟨d, hd, rfl⟩ := hd
      obtain ⟨n, hn⟩ := hm.exists_strand d hd
      exact ⟨_, _, hn, rfl⟩

/-- **Images of closed graphs.**  The image of `T` is a picture of the image of the closed graph `G`
exactly when `T` is a picture of `G`. -/
theorem isPictureOf_map_iff (h : EmbedsNear o o' f T.support)
    {G : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Injective f) (himm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    IsPictureOf (G.map hf hinj himm) (GraphsIn.map T f h) ↔ IsPictureOf G T :=
  hasPicture_ofGraph_iff.symm.trans
    ((hasPicture_map_iff h hf hinj himm).trans hasPicture_ofGraph_iff)

end Published2.Links.RibbonGraph

end
