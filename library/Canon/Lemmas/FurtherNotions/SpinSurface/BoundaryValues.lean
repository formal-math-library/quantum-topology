/-
Spin structures near the boundary of a 2-handlebody are determined by the meridians.
-/
import Canon.Kirby.SurgeryMeridian
import Canon.Lemmas.FurtherNotions.SpinSurface.OpenSpin
import Canon.Lemmas.FurtherNotions.SpinSurface.OutwardFrames

/-!
# The values of a spin structure on the frames of the boundary

Let the 3-manifold `M` be the boundary of `W` and the result of surgery on a link.  A spin structure
`s` of an open subset `A` of `W` has values on the loops of frames of `M` over the part of `M` in
`A`, which are completed to frames of `W` by an outward vector.  If the characters of this part of
`M` are determined by the meridians of the link, then `s` has the values of a spin structure `σ` of
`M` on all these loops as soon as it has them on the meridians.

## Main results

* `FurtherNotions.SpinSurface.apply_eq_of_isMeridianValue`: the comparison.
-/

open scoped Manifold ContDiff
open Metric Set Topology Module Manifold TopologicalSpace FundamentalGroup

noncomputable section

namespace FurtherNotions.SpinSurface

open OrientedFrameBundle

section Lift

universe v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M}

/-- The frames of an open subset are determined by the frames of the manifold. -/
theorem injective_openFrames (V : Opens M) : Function.Injective (openFrames o V) :=
  (isEmbedding_push (o.restrictOpens_preserves V) contMDiff_subtype_val
    IsEmbedding.subtypeVal).injective

end Lift

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) 1 W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {j : M → W}
  {hd : finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 4))}
  {F : C(OrientedFrameBundle o, OrientedFrameBundle oW)} {V : Opens M} {A : Opens W}

/-- The frames of `M` over `V`, completed to frames of `W` over `A`: the rotation of a frame in a
plane becomes such a rotation. -/
theorem homotopic_comp_rotationLoop_restrict (hj : ContMDiff (𝓡 3) (𝓡∂ 4) 1 j)
    (hF : ∀ p, (F p).1.1 = j p.1.1 ∧ ∀ i, (F p).1.2 (Fin.cast hd i.succ) =
      ⟨j p.1.1, mfderiv (𝓡 3) (𝓡∂ 4) j p.1.1 (vec p i)⟩)
    {F' : C(OrientedFrameBundle (o.restrictOpens V), OrientedFrameBundle (oW.restrictOpens A))}
    (hF' : ∀ p, openFrames oW A (F' p) = F (openFrames o V p)) (hVA : ∀ x ∈ V, j x ∈ A)
    (p : OrientedFrameBundle (o.restrictOpens V)) {i k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))}
    (hik : i ≠ k) (hik' : Fin.cast hd i.succ ≠ Fin.cast hd k.succ) :
    (F'.comp (rotationLoop p i k hik)).Homotopic (rotationLoop (F' p) _ _ hik') := by
  let ι : V → A := fun x => ⟨j x, hVA x x.2⟩
  have hι : ContMDiff (𝓡 3) (𝓡∂ 4) 1 ι := contMDiff_opens_iff.2 (hj.comp contMDiff_subtype_val)
  have hder : ∀ x, (mfderiv (𝓡 3) (𝓡∂ 4) ι x : EuclideanSpace ℝ (Fin 3) →L[ℝ] _) =
      mfderiv (𝓡 3) (𝓡∂ 4) j x := fun x => by
    have h1 := mfderiv_comp x ((contMDiff_subtype_val (n := 1) (I := 𝓡∂ 4)
      (U := A)).mdifferentiableAt (x := ι x) one_ne_zero)
      (hι.mdifferentiableAt (x := x) one_ne_zero)
    have h2 := mfderiv_comp x (hj.mdifferentiableAt (x := (x : M)) one_ne_zero)
      ((contMDiff_subtype_val (n := 1) (I := 𝓡 3) (U := V)).mdifferentiableAt (x := x) one_ne_zero)
    rw [mfderiv_opens_subtype_val] at h1 h2
    exact h1.symm.trans h2
  refine homotopic_comp_rotationLoop (j := ι) (hd := hd) (fun q => ?_) p hik hik'
  have h1 := hF (openFrames o V q)
  rw [← hF'] at h1
  have h0 : (F' q).1.1 = ι q.1.1 := Subtype.ext h1.1
  refine ⟨h0, fun l => Bundle.TotalSpace.ext
    ((congrArg Bundle.TotalSpace.proj (totalSpaceMk_vec (F' q) _)).symm.trans h0) (heq_of_eq ?_)⟩
  have h3 := congrArg (fun t : TangentBundle (𝓡∂ 4) W => (t.2 : EuclideanSpace ℝ (Fin 4))) (h1.2 l)
  have h4 : ∀ k, (((openFrames oW A (F' q)).1.2 k).2 : EuclideanSpace ℝ (Fin 4)) =
      ((F' q).1.2 k).2 := fun k => by
    show (mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : A → W) _ ((F' q).1.2 k).2 : _) = _
    rw [mfderiv_opens_subtype_val]
    rfl
  have h5 : (vec (openFrames o V q) l : EuclideanSpace ℝ (Fin 3)) = vec q l := by
    show (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → M) _ (q.1.2 l).2 : _) = _
    rw [mfderiv_opens_subtype_val]
    rfl
  refine (h4 _).symm.trans (h3.trans ?_)
  show (mfderiv (𝓡 3) (𝓡∂ 4) j q.1.1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (vec (openFrames o V q) l) = _
  rw [h5, ← hder]
  rfl

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- **The meridians determine the values on the boundary.**  Let the characters of the part `V` of
the boundary `M` be determined by the meridians of the link.  If a spin structure `s` of the part
`A` of `W` has on the meridians the values of a spin structure `σ` of `M`, then it has the values of
`σ` on all loops of frames of `M` over `V`. -/
theorem apply_eq_of_isMeridianValue [ConnectedSpace M] [ConnectedSpace V] [ConnectedSpace A]
    (hj : ContMDiff (𝓡 3) (𝓡∂ 4) 1 j)
    (hF : ∀ p, (F p).1.1 = j p.1.1 ∧ ∀ i, (F p).1.2 (Fin.cast hd i.succ) =
      ⟨j p.1.1, mfderiv (𝓡 3) (𝓡∂ 4) j p.1.1 (vec p i)⟩)
    (hVA : ∀ x, x ∈ V ↔ j x ∈ A)
    (hV : ∀ (x₀ : V) (f : FundamentalGroup V x₀ →* ℤˣ),
      (∀ k (δ : C(Circle, V)), (∀ z, (δ z : M) = g (T.positiveMeridian k z)) →
        ∀ a, RepresentsLoop a δ → f a = 1) → f = 1)
    {p : OrientedFrameBundle o} {σ : SpinStructureB o p}
    {q : OrientedFrameBundle (oW.restrictOpens A)} {s : SpinStructureB (oW.restrictOpens A) q}
    {d : Fin m → ℤˣ}
    (hσ : ∀ k, GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ g T k (d k))
    (hs : ∀ k (c : C(Circle, OrientedFrameBundle (sphereOrientation 3)))
      (c' : C(Circle, OrientedFrameBundle o))
      (e : C(Circle, OrientedFrameBundle (oW.restrictOpens A))),
      (∀ z, (c z).1.1 = T.positiveMeridian k z) → IsImageLoop g c c' →
      (∀ z, openFrames oW A (e z) = F (c' z)) → ∀ a, RepresentsLoop a e →
      ∀ (q₀ : OrientedFrameBundle (sphereOrientation 3))
        (σ₀ : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) q₀ →* ℤˣ),
        IsGeneralisedSpinClass (-1) σ₀ → ∀ u, RepresentsLoop u c → s.1 a = d k * σ₀ u)
    {γ : C(Circle, OrientedFrameBundle o)}
    {γ' : C(Circle, OrientedFrameBundle (oW.restrictOpens A))}
    (hγ : ∀ z, openFrames oW A (γ' z) = F (γ z)) {a : FundamentalGroup (OrientedFrameBundle o) p}
    (ha : RepresentsLoop a γ)
    {b : FundamentalGroup (OrientedFrameBundle (oW.restrictOpens A)) q} (hb : RepresentsLoop b γ') :
    s.1 b = σ.1 a := by
  have := pathConnectedSpace_frames p
  have := pathConnectedSpace_frames q
  -- the frames over `V`, as frames of `W`
  obtain ⟨F', hF'⟩ := exists_openFrames_eq (V := A) (F.comp (openFrames o V)) fun x => by
    have h1 := (hF (openFrames o V x)).1
    show (F (openFrames o V x)).1.1 ∈ A
    rw [h1]
    exact (hVA _).1 x.1.1.2
  have hmem : ∀ (c : C(Circle, OrientedFrameBundle o))
      (e : C(Circle, OrientedFrameBundle (oW.restrictOpens A))),
      (∀ z, openFrames oW A (e z) = F (c z)) → ∀ z, (c z).1.1 ∈ V := fun c e h z => by
    rw [hVA, ← (hF (c z)).1, ← h z]
    exact (e z).1.1.2
  obtain ⟨γV, hγV⟩ := exists_openFrames_eq (V := V) γ (hmem γ γ' hγ)
  have := pathConnectedSpace_frames (γV 1)
  -- the two spin structures of `V`
  obtain ⟨f₁, hf₁⟩ := exists_isLoopPullback F' s.1 (γV 1)
  obtain ⟨f₂, hf₂⟩ := exists_isLoopPullback (openFrames o V) σ.1 (γV 1)
  let s₁ : SpinStructureB (o.restrictOpens V) (γV 1) := ⟨f₁, fun x i k hik u hu => by
    have hik' : Fin.cast hd i.succ ≠ Fin.cast hd k.succ := by simpa using hik
    obtain ⟨v, hv⟩ := exists_representsLoop q (F'.comp (rotationLoop x i k hik))
    rw [hf₁ _ u v hu hv]
    exact s.2 _ _ _ hik' v (hv.of_homotopic
      (homotopic_comp_rotationLoop_restrict hj hF hF' (fun x => (hVA x).1) x hik hik'))⟩
  let s₂ : SpinStructureB (o.restrictOpens V) (γV 1) := ⟨f₂, fun x i k hik u hu => by
    obtain ⟨v, hv⟩ := exists_representsLoop p ((openFrames o V).comp (rotationLoop x i k hik))
    rw [hf₂ _ u v hu hv]
    rw [pushMap_comp_rotationLoop] at hv
    exact σ.2 _ _ _ _ v hv⟩
  obtain ⟨α, hα⟩ := SpinStructureB.exists_twist_eq s₁ s₂
  have hα' : ∀ u, f₂ u = f₁ u * α (map proj (γV 1) u) := fun u => by
    rw [show f₂ = s₂.1 from rfl, ← hα]
    rfl
  have hα1 : α = 1 := hV _ α fun k δ hδ u hu => by
    obtain ⟨q₀, σ₀, hσ₀, c, c', hc, hcc', ⟨u₀, hu₀⟩, ⟨u', hu'⟩⟩ := (hσ k).1
    have hδc : ∀ z, (c' z).1.1 = δ z := fun z => by rw [(hcc' z).1, hc, hδ]
    obtain ⟨cV, hcV⟩ := exists_openFrames_eq (V := V) c' fun z => hδc z ▸ (δ z).2
    obtain ⟨w, hw⟩ := exists_representsLoop (γV 1) cV
    obtain ⟨v, hv⟩ := exists_representsLoop q (F'.comp cV)
    have e1 : (openFrames o V).comp cV = c' := ContinuousMap.ext hcV
    have e2 : proj.comp cV = δ := ContinuousMap.ext fun z => Subtype.ext (by
      rw [← hδc, ← hcV]
      rfl)
    have h1 := hα' w
    rw [hf₂ cV w u' hw (e1 ▸ hu'), hf₁ cV w v hw hv, (hσ k).2 q₀ σ₀ hσ₀ c c' hc hcc' u₀ u' hu₀ hu',
      hs k c c' (F'.comp cV) hc hcc' (fun z => by
        rw [← hcV]
        exact hF' (cV z)) v hv q₀ σ₀ hσ₀ u₀ hu₀] at h1
    exact (hu.map_eq α (e2 ▸ hw.map proj)).trans (left_eq_mul.1 h1)
  obtain ⟨u, hu⟩ := exists_representsLoop (γV 1) γV
  have h1 := hα' u
  rw [hα1, MonoidHom.one_apply, mul_one] at h1
  have e1 : F'.comp γV = γ' := ContinuousMap.ext fun z => injective_openFrames A (by
    rw [ContinuousMap.comp_apply, hF', hγ z, ← hγV z]
    rfl)
  have e2 : (openFrames o V).comp γV = γ := ContinuousMap.ext hγV
  exact (hf₁ γV u b hu (e1 ▸ hb)).symm.trans (h1.symm.trans (hf₂ γV u a hu (e2 ▸ ha)))

end FurtherNotions.SpinSurface
