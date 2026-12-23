/-
The space of a Heegaard splitting as the vector space of its surface.
-/
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Proofs.ZeroVector
import Canon.Lemmas.FurtherNotions.QuantumAction.CollarAction
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.SurfaceAction
import Canon.Lemmas.WRT.CollarKernel
import Canon.Lemmas.WRT.EmptyVector
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Proofs.Kernel
import Canon.Lemmas.FurtherNotions.QuantumAction.HandlebodyBordism
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.MappingCylinder

/-!
# The space of a splitting and the vector space of its surface

Let `s` be a Heegaard splitting of the 3-sphere along a surface `F`, `S` an extended surface with an
orientation-preserving diffeomorphism `e` from `F`, and `H` the first handlebody of `s` as a
3-manifold with boundary `S`.  Sending a framed link `L` of the handlebody to the vector of `(H, L)`
in `V_p(S)` identifies `WRT.BHMVSpace` with `V_p(S)`, and the operator of a skein of `F × ℝ` with
that of its image under `e × id`.

## Main results

* `FurtherNotions.QuantumAction.surfaceMap_apply`: skeins of the collar act by gluing cylinders.
* `FurtherNotions.QuantumAction.exists_linearEquiv_of_collar`: the identification.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT FurtherNotions.ColouredCylinder

noncomputable section

namespace FurtherNotions.QuantumAction

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g)

/-- **The radical pairs to zero.**  A skein of the first handlebody that vanishes in every embedding
into `ℝ³` pairs to zero with every skein of the second handlebody. -/
theorem radical_le_kernel (A : ℂˣ) :
    QuantumRep.radical s.lowerOrientation A ≤ BHMVSpace.kernel s ℂ A := by
  intro x hx
  obtain ⟨-, hS, -⟩ := compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph
    s.injective s.image_zero
  obtain ⟨a⟩ := hS.toNonempty
  refine LinearMap.mem_ker.2 (SkeinModule.hom_ext _ ℂ A fun L => ?_)
  have hK := FramedLink.coe_map contMDiff_subtype_val Subtype.val_injective s.preserves_upper L
  set K : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    L.map (Subtype.val : s.upper → _)
  have hd : Disjoint
      (range (Subtype.val : s.lower → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rw [hK, Set.disjoint_left]
    rintro _ ⟨y, rfl⟩ ⟨z, -, hz⟩
    exact Set.disjoint_left.1 s.isSplittingCollar.disjoint y.2 (hz ▸ z.2)
  have key : (BHMVSpace.hopfPairing s ℂ A).flip (SkeinModule.mk s.upperOrientation ℂ A L) =
      SkeinModule.unionRight s.lowerOrientation s.orientation ℂ A Subtype.val K := by
    refine SkeinModule.hom_ext _ ℂ A fun L₁ => ?_
    rw [SkeinModule.unionRight_mk contMDiff_subtype_val Subtype.val_injective s.preserves_lower hd]
    refine s.isUnionPairing_hopfPairing ℂ A L₁ L _ ?_
    rw [FramedLink.coe_map_union contMDiff_subtype_val Subtype.val_injective s.preserves_lower L₁
      hd, hK]
  refine (LinearMap.congr_fun key x).trans (SkeinModule.unionRight_sphere_eq_zero
    contMDiff_subtype_val Subtype.val_injective s.preserves_lower hd ?_
    (QuantumRep.mem_radical_iff.1 hx))
  -- a point of the second handlebody off the link
  obtain ⟨y, hy⟩ : ∃ y : s.upper, y ∉ (L : Set s.upper) := by
    by_contra hall
    have huniv : (L : Set s.upper) = univ :=
      eq_univ_of_forall fun y => not_not.1 fun hy => hall ⟨y, hy⟩
    have hint := FramedLink.interior_coe (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) L
    rw [huniv, interior_univ] at hint
    exact (hint ▸ mem_univ (⟨s.bicollar (a, 1), s.mem_upper a 1 one_pos⟩ : s.upper) :
      (⟨s.bicollar (a, 1), s.mem_upper a 1 one_pos⟩ : s.upper) ∈ (∅ : Set s.upper))
  intro hcov
  rcases (hcov ▸ mem_univ (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ closure (range Subtype.val) ∪ _)
    with h | h
  · refine closure_minimal ?_ s.upper.2.isClosed_compl h y.2
    rintro _ ⟨z, rfl⟩
    exact Set.disjoint_left.1 s.isSplittingCollar.disjoint z.2
  · rw [hK] at h
    obtain ⟨z, hz, hzy⟩ := h
    exact hy (Subtype.val_injective hzy ▸ hz)

variable {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p) {S : ExtendedSurface}
  {e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.surface.carrier} (he : oF.Preserves S.surface.orientation e)
  {ε : ℝ} (hε : 0 < ε)

section

variable {E : ExtendedSurface} [IsEmpty E.surface.carrier] {H : ExtendedBordismB E S}
  {ι : s.lower → H.toBordismB.carrier} (hι : IsInside s.lowerOrientation H.toBordismB ι)
  (hcol : ∀ (x : F) (t : ℝ) (ht : t < 0), -ε < t →
    ι ⟨s.bicollar (x, t), s.mem_lower x t ht⟩ =
      H.toBordismB.outCollar (Manifold.halfLineMk (-t), e x))
  {Φ : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ] StateSpace p A S}
  (hΦ : ∀ L, Φ (SkeinModule.mk s.lowerOrientation ℂ A L) = StateSpace.mk p A H (L.map ι))

include hp hA hι he hε hcol hΦ in
/-- **Skeins of the collar act by gluing cylinders.**  Let `H` be the first handlebody as a
3-manifold with boundary `S`, its collar being the two-sided collar of the splitting.  Gluing the
cylinder with the image of a skein of `F × ℝ` to `H` adds the skein in the collar. -/
theorem surfaceMap_apply (x : SkeinAlgebra oF ℂ A) (u : SkeinModule s.lowerOrientation ℂ A) :
    surfaceMap hp hA S (SkeinModule.map (thickenedOrientation oF)
      (thickenedOrientation S.surface.orientation) ℂ A (Prod.map e id) x) (Φ u) =
        Φ (BHMVSpace.collarAction s ℂ A x u) := by
  have := s.compactSpace
  have : T2Space F := T2Space.of_injective_continuous e.injective e.continuous
  have hF : ContMDiff (J.prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map e (id : ℝ → ℝ)) := e.contMDiff.prodMap contMDiff_id
  have hFi : Injective (Prod.map e (id : ℝ → ℝ)) := e.injective.prodMap injective_id
  -- it is enough to compare the two sides on framed links
  suffices key : ((surfaceMap hp hA S).comp (SkeinModule.map (thickenedOrientation oF)
      (thickenedOrientation S.surface.orientation) ℂ A (Prod.map e id))).compl₂ Φ =
      (BHMVSpace.collarAction s ℂ A).compr₂ Φ from LinearMap.congr_fun₂ key x u
  refine SkeinModule.hom_ext _ ℂ A fun K => SkeinModule.hom_ext _ ℂ A fun L' => ?_
  obtain ⟨L, W, j₁, j₂, hg, hset, hL, hW⟩ := exists_isGluing_collarAction s hε hι hcol A K L'
  -- the link of the cylinder
  have hKe := FramedLink.coe_map hF hFi (preserves_prodMap_id he) K
  have hLc := FramedLink.coe_map (contMDiff_squeeze S.surface) (injective_squeeze S.surface)
    (preserves_squeeze S.surface) (K.map (Prod.map e id))
  have hmap := FramedLink.coe_map hι.isLocalDiffeomorph.contMDiff hι.injective hι.preserves
  rw [LinearMap.compl₂_apply, LinearMap.compr₂_apply, LinearMap.comp_apply,
    SkeinModule.map_mk hF hFi (preserves_prodMap_id he), hW, hL, hΦ, hΦ, surfaceMap_mk hp hA hLc]
  refine theory_linkMap_mk hp hA hg ?_
  rw [hmap, hmap, hset, ← hKe]
  exact congrArg (fun C => j₁ '' (ι '' (L : Set s.lower)) ∪ j₂ '' C) hLc.symm

end

section

variable {H : ExtendedBordismB ExtendedSurface.empty S} {ι : s.lower → H.toBordismB.carrier}
  (hι : IsInside s.lowerOrientation H.toBordismB ι)
  (hcol : ∀ (x : F) (t : ℝ) (ht : t < 0), -ε < t →
    ι ⟨s.bicollar (x, t), s.mem_lower x t ht⟩ =
      H.toBordismB.outCollar (Manifold.halfLineMk (-t), e x))

include hp hA hι he hε hcol

/-- The skeins of the first handlebody give all vectors of its boundary surface, and those with the
vector zero are the kernel of the Hopf pairing. -/
theorem ker_eq_kernel_and_surjective
    {Φ : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ] StateSpace p A S}
    (hΦ : ∀ L, Φ (SkeinModule.mk s.lowerOrientation ℂ A L) = StateSpace.mk p A H (L.map ι)) :
    LinearMap.ker Φ = BHMVSpace.kernel s ℂ A ∧ Surjective Φ := by
  have := s.compactSpace
  obtain ⟨-, hS, -⟩ := compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph
    s.injective s.image_zero
  have : ConnectedSpace F := hS
  have : ConnectedSpace S.surface.carrier := e.surjective.connectedSpace e.continuous
  have : Nonempty s.lower := ⟨s.collar (Classical.arbitrary F, 0)⟩
  have : T2Space F := T2Space.of_injective_continuous e.injective e.continuous
  have hle : LinearMap.ker Φ ≤ BHMVSpace.kernel s ℂ A := fun u hu =>
    radical_le_kernel s A (mem_radical_of_eq_zero hp hA (H := H) hι hΦ hu)
  have hne : SkeinModule.mk s.lowerOrientation ℂ A ∅ ∉ BHMVSpace.kernel s ℂ A := fun h =>
    s.mk_mk_empty_ne_zero ℂ A ((Submodule.Quotient.mk_eq_zero _).2 h)
  -- a vector that is not zero is carried to every vector by the operator of a skein
  have key : ∀ u, Φ u ≠ 0 → ∀ w, ∃ x : SkeinAlgebra oF ℂ A,
      Φ (BHMVSpace.collarAction s ℂ A x u) = w := fun u hu w => by
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hu
    obtain ⟨y, hy⟩ := surjective_surfaceMap hp hA S ((f (Φ u))⁻¹ • f.smulRight w)
    obtain ⟨x, rfl⟩ : ∃ x, SkeinModule.map (thickenedOrientation oF)
        (thickenedOrientation S.surface.orientation) ℂ A (Prod.map e id) x = y :=
      (SkeinModule.mapEquiv (R := ℂ) (A := A) (e.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞))
        (preserves_prodMap_id he)).surjective y
    refine ⟨x, (surfaceMap_apply s hp hA he hε hι hcol hΦ x u).symm.trans ?_⟩
    rw [hy, LinearMap.smul_apply, LinearMap.smulRight_apply, inv_smul_smul₀ hf]
  refine ⟨le_antisymm hle fun u hu => ?_, fun w => ?_⟩
  · by_contra h
    obtain ⟨x, hx⟩ := key u h (Φ (SkeinModule.mk s.lowerOrientation ℂ A ∅))
    have h1 := hle (LinearMap.mem_ker.2 ((map_sub Φ _ _).trans (sub_eq_zero.2 hx)))
    have h2 := BHMVSpace.kernel_le_comap_collarAction s ℂ A x hu
    exact hne ((Submodule.sub_mem_iff_right _ (Submodule.mem_comap.1 h2)).1 h1)
  · obtain ⟨x, hx⟩ := key (SkeinModule.mk s.lowerOrientation ℂ A ∅) (fun h => hne (hle h)) w
    exact ⟨_, hx⟩

/-- **The space of a splitting is the vector space of its surface.**  Let `H` be the first
handlebody as a 3-manifold with boundary `S`, its collar being the two-sided collar of the
splitting.  Sending every framed link of the first handlebody to the vector of `H` with this link
identifies the space of the splitting with `V_p(S)`, and the operator of every skein of `F × ℝ` with
that of its image. -/
theorem exists_linearEquiv_of_collar : ∃ Θ : BHMVSpace s ℂ A ≃ₗ[ℂ] StateSpace p A S,
    (∀ L, Θ (BHMVSpace.ofLink s ℂ A L) = StateSpace.mk p A H (L.map ι)) ∧
    ∀ x : SkeinAlgebra oF ℂ A, surfaceMap hp hA S (SkeinModule.map (thickenedOrientation oF)
      (thickenedOrientation S.surface.orientation) ℂ A (Prod.map e id) x) ∘ₗ Θ.toLinearMap =
        Θ.toLinearMap ∘ₗ skeinOperator s ℂ A x := by
  obtain ⟨r, hr⟩ := Export.exists_skeinModule_toStateSpace hp
    (IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)) H
  let Φ := r.comp (SkeinModule.map s.lowerOrientation H.toBordismB.orientation ℂ A ι)
  have := s.compactSpace
  have hΦ : ∀ L, Φ (SkeinModule.mk s.lowerOrientation ℂ A L) = StateSpace.mk p A H (L.map ι) :=
    fun L => by
      rw [LinearMap.comp_apply, SkeinModule.map_mk hι.isLocalDiffeomorph.contMDiff hι.injective
        hι.preserves, hr]
  obtain ⟨hker, hsurj⟩ := ker_eq_kernel_and_surjective s hp hA he hε hι hcol hΦ
  refine ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (Φ.quotKerEquivOfSurjective hsurj), hΦ,
    fun x => LinearMap.ext fun v => ?_⟩
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ v
  exact surfaceMap_apply s hp hA he hε hι hcol hΦ x u

end

end FurtherNotions.QuantumAction
