/-
The isotopy of a cylinder that an isotopy of its 3-manifold traces.
-/
import Canon.Lemmas.Bordism.CircleIsotopy
import Canon.Lemmas.Bordism.CylinderRecognition
import Canon.Lemmas.FoamCategories.Ball.ShellTwist
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.CollarChange
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.ProductFraming
import Canon.Published2.AmbientIsotopy.Basic

/-!
# Isotopies of cylinders by levels

An isotopy of a closed 3-manifold moves the levels of the cylinder over it: not at all near the
incoming end, and by the end of the isotopy near the outgoing end.

## Main results

* `FurtherTheorems.LinksInSpheres.exists_levelIsotopy`: the isotopy of the cylinder.
* `FurtherTheorems.LinksInSpheres.IsProductInCollar.mapImmersion`, `IsFramedInCollar.image`: surfaces
  and framings that are products near an end after a motion by levels.
-/

open scoped Manifold ContDiff Topology
open Set Manifold FoamCat Lasagna BordismB Published2

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- An isotopy of a 3-manifold gives an isotopy of the cylinder over it that moves nothing near the
incoming end, and moves each level near the outgoing end by the end of the given isotopy. -/
theorem exists_levelIsotopy (M : ClosedOrientedManifold 3) (A : AmbientIsotopy (𝓡 3) M.carrier) :
    ∃ G : AmbientIsotopy (𝓡∂ (3 + 1)) (cylinder M).carrier, ∃ ε : ℝ, 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        G.stage 1 ((cylinder M).inCollar p) = (cylinder M).inCollar p) ∧
      ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        G.stage 1 ((cylinder M).outCollar p) = (cylinder M).outCollar (p.1, A.stage 1 p.2) := by
  let e := cylinderDiffeomorph M
  let τ : ℝ × (cylinder M).carrier → ℝ := fun p =>
    p.1 * Real.smoothTransition (2 * height e p.2 - 1 / 2)
  have hτ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (3 + 1))) 𝓘(ℝ, ℝ) ∞ τ := by
    have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 * Real.smoothTransition (2 * q.2 - 1 / 2) :=
      contDiff_fst.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
    exact h.contMDiff.comp (contMDiff_fst.prodMk_space ((contMDiff_height e).comp contMDiff_snd))
  have h0 : ∀ x, A.stage 0 x = x := fun x => congrArg Prod.snd (A.track_zero x)
  have hfst : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (3 + 1))) (𝓡∂ 1) ∞
      fun p : ℝ × (cylinder M).carrier => (e p.2).1 :=
    contMDiff_fst.comp (e.contMDiff.comp contMDiff_snd)
  have hfoot : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (3 + 1))) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × (cylinder M).carrier => (τ p, foot e p.2) :=
    hτ.prodMk ((contMDiff_foot e).comp contMDiff_snd)
  let G : AmbientIsotopy (𝓡∂ (3 + 1)) (cylinder M).carrier :=
    { track :=
        { toFun := fun p => (p.1, e.symm ((e p.2).1, A.stage (τ p) (foot e p.2)))
          invFun := fun p => (p.1, e.symm ((e p.2).1, (A.stage (τ p)).symm (foot e p.2)))
          left_inv := fun p => by simp [τ, height, foot]
          right_inv := fun p => by simp [τ, height, foot]
          contMDiff_toFun := contMDiff_fst.prodMk (e.symm.contMDiff.comp
            (hfst.prodMk (contMDiff_snd.comp (A.track.contMDiff.comp hfoot))))
          contMDiff_invFun := contMDiff_fst.prodMk (e.symm.contMDiff.comp
            (hfst.prodMk (contMDiff_snd.comp (A.track.symm.contMDiff.comp hfoot)))) }
      fst_track := fun _ => rfl
      track_zero := fun x => Prod.ext rfl (by
        change e.symm ((e x).1, A.stage (0 * _) (foot e x)) = x
        rw [zero_mul, h0]
        exact e.symm_apply_apply x) }
  have hG : ∀ w, G.stage 1 w =
      e.symm ((e w).1, A.stage (Real.smoothTransition (2 * height e w - 1 / 2)) (foot e w)) :=
    fun w => congrArg (fun t => e.symm ((e w).1, A.stage t (foot e w))) (one_mul _)
  refine ⟨G, 1 / 4, by norm_num, fun p hp => ?_, fun p hp => ?_⟩
  · have h : height e ((cylinder M).inCollar p) ≤ 1 / 4 :=
      (cylinderInCollar_fst p).trans_le
        ((collarProfile_le_self (halfLineCoord_nonneg _)).trans hp.le)
    rw [hG, Real.smoothTransition.zero_of_nonpos (by linarith), h0]
    exact e.symm_apply_apply _
  · have h : 3 / 4 ≤ height e ((cylinder M).outCollar p) := by
      have h1 := collarProfile_le_self (halfLineCoord_nonneg p.1)
      have h2 : height e ((cylinder M).outCollar p) = 1 - collarProfile (halfLineCoord p.1) :=
        cylinderOutCollar_fst p
      linarith [show halfLineCoord p.1 < 1 / 4 from hp]
    rw [hG, Real.smoothTransition.one_of_one_le (by linarith)]
    rfl

section Motion

variable {W N : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {K : OrientedFramedLink (𝓡 3) N} {c : EuclideanHalfSpace 1 × N → W}

/-- The vectors at an end that a motion by levels carries along. -/
theorem image_collarFrame (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c)
    (g : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) (f : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) {ε : ℝ}
    (hgf : ∀ p : EuclideanHalfSpace 1 × N, p.1.1 0 < ε → g (c p) = c (p.1, f p.2))
    (t : EuclideanHalfSpace 1) (ht : t.1 0 < ε) (s : ℝ) (v : TangentBundle (𝓡 3) N) :
    Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) g) (tangentMap (𝓡∂ 4) (𝓡∂ 4) g) (collarFrame c t s v) =
      collarFrame c t s (tangentMap (𝓡 3) (𝓡 3) f v) := by
  have he : g ∘ c =ᶠ[𝓝 (t, v.proj)] c ∘ Prod.map id f := by
    filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds (show (t, v.proj) ∈ {p : EuclideanHalfSpace 1 × N | p.1.1 0 < ε}
        from ht)] with p hp using hgf p hp
  have key : ∀ u : TangentSpace ((𝓡∂ 1).prod (𝓡 3)) (t, v.proj),
      tangentMap (𝓡∂ 4) (𝓡∂ 4) g (tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c ⟨(t, v.proj), u⟩) =
        tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (c ∘ Prod.map id f) ⟨(t, v.proj), u⟩ := fun u =>
    (tangentMap_comp_at _ (g.mdifferentiable (by simp) _) (hc _)).symm.trans
      (Bundle.TotalSpace.ext he.eq_of_nhds (heq_of_eq (DFunLike.congr_fun he.mfderiv_eq u)))
  exact (Prod.ext (key _) (key _)).trans (collarFrame_comp_prodMap hc f t s v)

/-- A surface that is a product in a collar is a product near the end also after a motion by levels
that carries the link to itself. -/
theorem IsProductInCollar.mapImmersion {s : ℝ} {F : OrientedSurface (𝓡∂ 4) W}
    (h : IsProductInCollar K c s F) (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c)
    (g : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) (hg : ∀ w, Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) g w))
    (f : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hf : tangentMap (𝓡 3) (𝓡 3) f '' K.tangents = K.tangents) {ε : ℝ}
    (hgf : ∀ p : EuclideanHalfSpace 1 × N, p.1.1 0 < ε → g (c p) = c (p.1, f p.2))
    (t : EuclideanHalfSpace 1) (ht : t.1 0 < ε) :
    (∀ x, c (t, x) ∈ (F.mapImmersion g g.contMDiff g.injective hg).carrier ↔ x ∈ K.carrier) ∧
      ∀ v ∈ K.tangents,
        collarFrame c t s v ∈ (F.mapImmersion g g.contMDiff g.injective hg).frames := by
  constructor
  · intro x
    obtain ⟨y, rfl⟩ := f.surjective x
    refine Iff.trans ?_ ((h.1 (t, y)).trans (mem_carrier_iff_of_tangents f hf y).symm)
    exact ⟨fun hw => g.injective.mem_set_image.1 (mem_of_eq_of_mem (hgf (t, y) ht) hw),
      fun hw => ⟨_, hw, hgf (t, y) ht⟩⟩
  · intro v hv
    obtain ⟨v, hv', rfl⟩ := hf.ge hv
    exact ⟨_, h.2 t v hv', image_collarFrame hc g f hgf t ht s v⟩

/-- A framing that is a product in a collar is a product near the end also after a motion by levels
that carries the framing of the link to itself. -/
theorem IsFramedInCollar.image {F : Set (TangentBundle (𝓡∂ 4) W)} (h : IsFramedInCollar K c F)
    (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c) (g : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W)
    (f : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hf : tangentMap (𝓡 3) (𝓡 3) f '' K.framing = K.framing) {ε : ℝ}
    (hgf : ∀ p : EuclideanHalfSpace 1 × N, p.1.1 0 < ε → g (c p) = c (p.1, f p.2))
    (t : EuclideanHalfSpace 1) (ht : t.1 0 < ε) :
    ∀ v ∈ K.framing, tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c
      ⟨(t, v.proj), ((0 : EuclideanSpace ℝ (Fin 1)), v.2)⟩ ∈ tangentMap (𝓡∂ 4) (𝓡∂ 4) g '' F := by
  intro v hv
  obtain ⟨v, hv', rfl⟩ := hf.ge hv
  exact ⟨_, h t v hv', congrArg Prod.snd (image_collarFrame hc g f hgf t ht 0 v)⟩

end Motion

end FurtherTheorems.LinksInSpheres

end
