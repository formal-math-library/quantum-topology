/-
One skein and the links beside it span the skeins modulo the radical.
-/
import Canon.Lemmas.Bordism.CylinderUnitProduct
import Canon.Lemmas.CGP.RightUnit
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Proofs.Kernel
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.SurfaceAction

/-!
# One skein and the links beside it

Let an open 3-manifold `P` be the inside of a 3-manifold with connected boundary `T`.  Modulo the
radical the skeins of `P` are vectors of `V_p(T)`, and the skeins of the thickened surface `T × ℝ`
act on these as all the endomorphisms, by links beside the given ones.  So one skein that does not
lie in the radical gives all the others when links beside it are added.

## Main results

* `FurtherNotions.ColouredCylinder.exists_isGluing_outCollar`: the cylinder over the boundary in a thin
  collar.
* `FurtherNotions.ColouredCylinder.radical_sup_span_union_eq_top`: the skeins beside a given one.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT FurtherNotions.QuantumAction

noncomputable section

namespace FurtherNotions.ColouredCylinder

/-- **The cylinder in a thin collar.**  A 3-manifold is the gluing of itself with the cylinder over
its outgoing end, where the cylinder misses a given closed set off the boundary, and the points of
this set do not move. -/
theorem exists_isGluing_outCollar {E T : ExtendedSurface} (H : ExtendedBordismB E T)
    {C : Set H.toBordismB.carrier} (hC : IsClosed C)
    (h0 : ∀ y, H.toBordismB.outCollar (Manifold.halfLineMk 0, y) ∉ C) :
    ∃ (j₁ : H.toBordismB.carrier → H.toBordismB.carrier)
      (j₂ : (BordismB.cylinder T.surface).carrier → H.toBordismB.carrier),
      H.IsGluing (QuantumAction.cylinder T) H j₁ j₂ ∧ (∀ w ∈ C, j₁ w = w) ∧ ∀ w, j₂ w ∉ C := by
  obtain ⟨ε, hε, hεC⟩ := CylinderAction.exists_forall_collar_notMem
    H.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous hC h0
  have hoff : ∀ q, (H.toBordismB.shrinkOutCollar hε).outCollar q ∉ C := fun q =>
    hεC (Manifold.halfLineMap (SmoothReparam.shrink ε) q.1, q.2)
      (Manifold.halfLineCoord_halfLineMap_shrink_lt hε q.1)
  obtain ⟨σ, β, -, -, hg⟩ := exists_isGluing_cylinder_shrink H.toBordismB hε
  obtain ⟨B, hB, hT⟩ := T.isLagrangian
  refine ⟨_, _, ⟨hg, B, hB, ?_⟩, fun w hw => Manifold.collarTwist_of_notMem_range ?_ _,
    fun w => hoff _⟩
  · have hpull : (BordismB.cylinder T.surface).pullLagrangian T.lagrangian = T.lagrangian :=
      map_comap_map_outEnd_cylinder _ _
    show H.weight = H.weight + 0 - B.maslovIndexB _ _
      ((BordismB.cylinder T.surface).pullLagrangian T.lagrangian)
    rw [hpull, LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right B _ hT.1]
    ring
  · rintro ⟨q, rfl⟩
    exact hoff q hw

/-- **The skeins beside a given one.**  Let `P` be the inside of a 3-manifold with connected
boundary.  If a combination of framed links in a compact subset `C` of `P` does not lie in the
radical, then every skein of `P` is, modulo the radical, a combination of this one with framed links
off `C`. -/
theorem radical_sup_span_union_eq_top {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Type*}
    [TopologicalSpace K] {I : ModelWithCorners ℝ E K} {P : Type*} [TopologicalSpace P]
    [ChartedSpace K P] [IsManifold I ∞ P] [T2Space P] [Nonempty P] {o : Manifold.Orientation I P}
    {T : ExtendedSurface} [ConnectedSpace T.surface.carrier]
    {H : ExtendedBordismB ExtendedSurface.empty T} {ι : P → H.toBordismB.carrier}
    (h : IsInside o H.toBordismB ι) {C : Set P} (hC : IsCompact C) {σ : Type*} {s : Finset σ}
    (a : σ → ℂ) {L : σ → FramedLink I P} (hLC : ∀ k ∈ s, (L k : Set P) ⊆ C)
    (hL : ∑ k ∈ s, a k • SkeinModule.mk o ℂ A (L k) ∉ QuantumRep.radical o A) :
    QuantumRep.radical o A ⊔ Submodule.span ℂ
      {x | ∃ J : FramedLink I P, Disjoint C (J : Set P) ∧
        ∑ k ∈ s, a k • SkeinModule.mk o ℂ A ((L k).union J) = x} = ⊤ := by
  obtain ⟨r, hr⟩ := Export.exists_skeinModule_toStateSpace hp
    (IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)) H
  let Φ := r.comp (SkeinModule.map o H.toBordismB.orientation ℂ A ι)
  have hΦ : ∀ L, Φ (SkeinModule.mk o ℂ A L) = StateSpace.mk p A H (L.map ι) := fun L => by
    rw [LinearMap.comp_apply, SkeinModule.map_mk h.isLocalDiffeomorph.contMDiff h.injective
      h.preserves, hr]
  have hmap : ∀ L : FramedLink I P, ((L.map ι : FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier) :
      Set H.toBordismB.carrier) = ι '' L :=
    FramedLink.coe_map h.isLocalDiffeomorph.contMDiff h.injective h.preserves
  obtain ⟨j₁, j₂, hg, h₁, h₂⟩ := exists_isGluing_outCollar H
    (hC.image h.isLocalDiffeomorph.contMDiff.continuous).isClosed (by
      rintro y ⟨z, -, hz⟩
      exact (isInteriorPoint_iff_notMem_outCollar H.toBordismB _).1 (h.isInteriorPoint z)
        ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, hz.symm⟩)
  set S := Submodule.span ℂ {x | ∃ J : FramedLink I P, Disjoint C (J : Set P) ∧
    ∑ k ∈ s, a k • SkeinModule.mk o ℂ A ((L k).union J) = x}
  -- the skeins of the thickened boundary act by links beside the given ones
  have hx : ∀ x, ∃ z ∈ S, surfaceMap hp hA T x
      (Φ (∑ k ∈ s, a k • SkeinModule.mk o ℂ A (L k))) = Φ z := fun x => by
    induction x using SkeinModule.induction_on with
    | hmk M =>
      obtain ⟨M', hM⟩ : ∃ M' : FramedLink (𝓡∂ (2 + 1)) (BordismB.cylinder T.surface).carrier,
          (M' : Set (BordismB.cylinder T.surface).carrier) = squeeze T.surface '' M :=
        ⟨_, FramedLink.coe_map (contMDiff_squeeze _) (injective_squeeze _) (preserves_squeeze _) M⟩
      have hM₂ := FramedLink.coe_map hg.1.contMDiff_right hg.1.injective_right
        hg.1.preserves_right M'
      obtain ⟨n, b, -, hb, hi⟩ := H.toBordismB.exists_bands_interior (M'.map j₂)
      obtain ⟨J, -, hJ⟩ := exists_image_eq (f := ι) isOpen_univ
        (fun x _ => h.isLocalDiffeomorph x) h.injective.injOn (M'.map j₂) (by
          rw [image_univ, h.range_eq, hb]
          rintro _ ⟨i, s, t, -, rfl⟩
          exact hi i (s, t))
      have hCJ : Disjoint C (J : Set P) := disjoint_left.2 fun y hy hyJ => by
        obtain ⟨w, -, hw⟩ := (hJ.trans hM₂).le (mem_image_of_mem _ hyJ)
        exact h₂ w (hw ▸ mem_image_of_mem _ hy)
      refine ⟨_, Submodule.subset_span ⟨J, hCJ, rfl⟩, ?_⟩
      rw [surfaceMap_mk hp hA hM]
      simp only [map_sum, map_smul, hΦ]
      refine Finset.sum_congr rfl fun k hk => congrArg (a k • ·) (theory_linkMap_mk hp hA hg ?_)
      rw [hmap, hmap, FramedLink.coe_union (hCJ.mono_left (hLC k hk)), image_union]
      exact congrArg₂ (· ∪ ·) ((image_congr fun w hw => h₁ w (image_mono (hLC k hk) hw)).trans
        (image_id _)).symm (hJ.trans hM₂)
    | hadd x y hx hy =>
      obtain ⟨z, hz, hxz⟩ := hx
      obtain ⟨z', hz', hyz⟩ := hy
      exact ⟨z + z', S.add_mem hz hz', by rw [map_add, LinearMap.add_apply, map_add, hxz, hyz]⟩
    | hsmul c x hx =>
      obtain ⟨z, hz, hxz⟩ := hx
      exact ⟨c • z, S.smul_mem c hz, by rw [map_smul, LinearMap.smul_apply, map_smul, hxz]⟩
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ
    fun h0 => hL (mem_radical_of_eq_zero hp hA h hΦ h0)
  obtain ⟨x, hxf⟩ := surjective_surfaceMap hp hA T (f.smulRight ((f (Φ (∑ k ∈ s, a k •
    SkeinModule.mk o ℂ A (L k))))⁻¹ • Φ y))
  obtain ⟨z, hz, hxz⟩ := hx x
  rw [hxf, LinearMap.smulRight_apply, smul_inv_smul₀ hf] at hxz
  rw [← sub_add_cancel y z]
  exact Submodule.add_mem_sup (mem_radical_of_eq_zero hp hA h hΦ
    (by rw [map_sub, hxz, sub_self])) hz

end FurtherNotions.ColouredCylinder
