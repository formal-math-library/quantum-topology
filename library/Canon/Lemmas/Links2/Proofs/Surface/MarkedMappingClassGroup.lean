/-
The mapping class group with marked points and free boundary in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Teichmuller.Penner.IsotopyEnds
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Surface.MappingClassFamily
import Canon.Surface.MarkedMappingClassGroup

/-!
# Two mapping class groups with marked points and free boundary

`Surface.MarkedMod o P` divides the orientation preserving diffeomorphisms that map the set `P` of
marked points onto itself by those joined to the identity through such diffeomorphisms.
`Canon.MappingClassGroup` divides the same group by those joined to the identity by an isotopy that
fixes every marked point and has smooth inverses.  On a Hausdorff manifold of finite dimension,
with or without boundary, the inverses of a smooth isotopy are smooth, and an isotopy that
preserves a totally disconnected set fixes its points.  So for finitely many marked points, and for
every totally disconnected set of them, the two groups are isomorphic.

For other sets `P` the official group is a quotient of `Canon.MappingClassGroup`, in general a
proper one: on the line with all points marked a translation is isotopic to the identity through
translations, but not by an isotopy that fixes all points.

## Main results

* `mem_markedDiffeoGroup_iff`: the two groups of diffeomorphisms have the same members.
* `mem_markedIsotopicToOne_iff`: the two isotopies to the identity.
* `markedModEquiv`, `markedModEquiv_mk`: the isomorphism of the mapping class groups.
* `toMarkedMod`, `toMarkedMod_surjective`: the quotient map for any set of marked points.
* `not_injective_toMarkedMod_line`: it need not be injective.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.MarkedMappingClassGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A manifold is locally connected, also at its boundary, because the range of the model is
convex. -/
theorem locallyConnectedSpace (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S]
    [ChartedSpace H S] : LocallyConnectedSpace S := by
  have : LocallyConnectedSpace H := by
    refine locallyConnectedSpace_of_connected_bases
      (fun (x : H) (r : ℝ) => I ⁻¹' Metric.ball (I x) r) (fun _ r => 0 < r) (fun x => ?_)
      fun x r _ => ?_
    · rw [I.isClosedEmbedding.isInducing.nhds_eq_comap]
      exact Metric.nhds_basis_ball.comap I
    · refine I.isClosedEmbedding.isInducing.isPreconnected_image.1 ?_
      rw [image_preimage_eq_inter_range]
      exact ((convex_ball _ _).inter I.convex_range).isPreconnected
  exact ChartedSpace.locallyConnectedSpace H S

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- The inverses of a smooth family of diffeomorphisms of a Hausdorff manifold form a smooth
family, also at the boundary. -/
theorem contMDiff_symm_family [T2Space S] (Φ : ℝ → (S ≃ₘ⟮I, I⟯ S))
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × S => Φ p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × S => (Φ p.1).symm p.2 := by
  have := locallyConnectedSpace I S
  have := Manifold.locallyCompact_of_finiteDimensional (M := S) I
  have hc : Continuous fun p : ℝ × S => (Φ p.1).symm p.2 :=
    Teichmuller.continuous_symm_family (fun t => (Φ t).toHomeomorph) hΦ.continuous
  let e : ℝ × S ≃ₜ ℝ × S :=
    { toFun := fun p => (p.1, Φ p.1 p.2)
      invFun := fun p => (p.1, (Φ p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := continuous_fst.prodMk hΦ.continuous
      continuous_invFun := continuous_fst.prodMk hc }
  exact contMDiff_snd.comp (Canon.contMDiff_symm_of_bijective_mfderiv
    (I := 𝓘(ℝ, ℝ).prod I) (J := 𝓘(ℝ, ℝ).prod I) e (contMDiff_fst.prodMk hΦ)
    (Manifold.bijective_mfderiv_prodMk_fst hΦ))

variable (o : Manifold.Orientation I S) (P : Set S)

/-- The orientation preserving diffeomorphisms that map the set of marked points onto itself are
the same in both parts of the library. -/
theorem mem_markedDiffeoGroup_iff {f : S ≃ₜ S} :
    f ∈ Surface.markedDiffeoGroup o P ↔ f ∈ Canon.markedDiffeomorphismGroup o.toOther P :=
  ⟨fun h => ⟨⟨h.1.1, h.1.2.1⟩, (o.preserves_toOther_iff o f).2 h.1.2.2, h.2⟩,
    fun h => ⟨⟨h.1.1, h.1.2, (o.preserves_toOther_iff o f).1 h.2.1⟩, h.2.2⟩⟩

/-- The two groups of marked diffeomorphisms, identified by their members. -/
def markedDiffeoGroupEquiv :
    Surface.markedDiffeoGroup o P ≃* Canon.markedDiffeomorphismGroup o.toOther P :=
  MulEquiv.subgroupCongr (SetLike.ext fun _ => mem_markedDiffeoGroup_iff o P)

/-- The identification keeps the underlying homeomorphism. -/
@[simp] theorem coe_markedDiffeoGroupEquiv (f : Surface.markedDiffeoGroup o P) :
    ((markedDiffeoGroupEquiv o P f : Canon.markedDiffeomorphismGroup o.toOther P) : S ≃ₜ S) = f :=
  rfl

variable {o P}

/-- An isotopy that fixes the marked points runs through the group of marked diffeomorphisms. -/
theorem mem_markedIsotopicToOne_of_isSmoothlyIsotopicToId {f : Surface.markedDiffeoGroup o P}
    (hf : Canon.IsSmoothlyIsotopicToId I P (f : S ≃ₜ S)) :
    f ∈ Surface.markedIsotopicToOne o P := by
  obtain ⟨F, G, hF, hG, hGF, hFG, hP, h0, h1⟩ := hf
  have hFt : ∀ t, ContMDiff I I ∞ fun x => F (t, x) :=
    fun t => hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hGt : ∀ t, ContMDiff I I ∞ fun x => G (t, x) :=
    fun t => hG.comp (contMDiff_const.prodMk contMDiff_id)
  let Φ : ℝ → S ≃ₜ S := fun t =>
    { toFun := fun x => F (t, x)
      invFun := fun x => G (t, x)
      left_inv := hGF t
      right_inv := hFG t
      continuous_toFun := (hFt t).continuous
      continuous_invFun := (hGt t).continuous }
  have hτ : ∀ c : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × S => (c * p.1, p.2)) := fun c =>
    (((contDiff_const.mul contDiff_id).contMDiff).comp contMDiff_fst).prodMk contMDiff_snd
  have hΦ : ∀ t, Φ t ∈ Surface.markedDiffeoGroup o P := fun t => by
    refine (mem_markedDiffeoGroup_iff o P).2 ⟨⟨hFt t, hGt t⟩, ?_, ?_⟩
    · refine Canon.IsSmoothlyIsotopicToId.isOrientationPreserving (P := P) o.toOther
        ⟨fun p => F (t * p.1, p.2), fun p => G (t * p.1, p.2), hF.comp (hτ t), hG.comp (hτ t),
          fun _ x => hGF _ x, fun _ x => hFG _ x, fun _ p hp => hP _ p hp, fun x => ?_,
          fun x => ?_⟩
      · simp only [mul_zero, h0]
      · simp only [mul_one]
        rfl
    · exact (image_congr fun p hp => hP t p hp).trans (image_id P)
  refine Surface.SmoothIsotopicThrough.symm ⟨Φ, hΦ, hF, ?_, ?_⟩
  · exact Homeomorph.ext h0
  · exact Homeomorph.ext h1

/-- An isotopy through diffeomorphisms that preserve a totally disconnected set of marked points
fixes each of them. -/
theorem isSmoothlyIsotopicToId_of_mem_markedIsotopicToOne [T2Space S]
    (hP : IsTotallyDisconnected P) {f : Surface.markedDiffeoGroup o P}
    (hf : f ∈ Surface.markedIsotopicToOne o P) :
    Canon.IsSmoothlyIsotopicToId I P (f : S ≃ₜ S) := by
  obtain ⟨F, hF, hs, h0, h1⟩ := Surface.SmoothIsotopicThrough.symm hf
  let Φ : ℝ → (S ≃ₘ⟮I, I⟯ S) := fun t =>
    { toEquiv := (F t).toEquiv
      contMDiff_toFun := Surface.contMDiff_of_mem_markedDiffeoGroup (hF t)
      contMDiff_invFun := Surface.contMDiff_symm_of_mem_markedDiffeoGroup (hF t) }
  refine ⟨fun p => Φ p.1 p.2, fun p => (Φ p.1).symm p.2, hs, contMDiff_symm_family Φ hs,
    fun t x => (Φ t).symm_apply_apply x, fun t x => (Φ t).apply_symm_apply x, fun t p hp => ?_,
    DFunLike.congr_fun h0, DFunLike.congr_fun h1⟩
  have hc : Continuous fun t : ℝ => F t p :=
    hs.continuous.comp (continuous_id.prodMk continuous_const)
  have hsub : range (fun t : ℝ => F t p) ⊆ P := by
    rintro _ ⟨t, rfl⟩
    exact (hF t).2.subset (mem_image_of_mem _ hp)
  exact (hP _ hsub (isPreconnected_range hc) (mem_range_self t) (mem_range_self 0)).trans
    (DFunLike.congr_fun h0 p)

/-- For a totally disconnected set of marked points the two notions of a diffeomorphism isotopic to
the identity agree. -/
theorem mem_markedIsotopicToOne_iff [T2Space S] (hP : IsTotallyDisconnected P)
    {f : Surface.markedDiffeoGroup o P} :
    f ∈ Surface.markedIsotopicToOne o P ↔ Canon.IsSmoothlyIsotopicToId I P (f : S ≃ₜ S) :=
  ⟨isSmoothlyIsotopicToId_of_mem_markedIsotopicToOne hP,
    mem_markedIsotopicToOne_of_isSmoothlyIsotopicToId⟩

variable (o P)

/-- The official mapping class group is a quotient of the other one, for any set of marked points:
the class of a diffeomorphism goes to its class. -/
def toMarkedMod : Canon.MappingClassGroup o.toOther P →* Surface.MarkedMod o P :=
  QuotientGroup.map _ (Surface.markedIsotopicToOne o P)
    (markedDiffeoGroupEquiv o P).symm.toMonoidHom fun f hf =>
      mem_markedIsotopicToOne_of_isSmoothlyIsotopicToId (o := o)
        (f := (markedDiffeoGroupEquiv o P).symm f) hf

/-- The quotient map on representatives. -/
@[simp] theorem toMarkedMod_mk (f : Surface.markedDiffeoGroup o P) :
    toMarkedMod o P (Canon.MappingClassGroup.mk o.toOther P (markedDiffeoGroupEquiv o P f)) =
      QuotientGroup.mk f :=
  rfl

/-- The quotient map is surjective. -/
theorem toMarkedMod_surjective : Surjective (toMarkedMod o P) := fun c => by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective c
  exact ⟨_, toMarkedMod_mk o P f⟩

variable {P} in
/-- **The two mapping class groups agree** for a totally disconnected set of marked points, for
instance for finitely many: the class of a diffeomorphism corresponds to its class. -/
def markedModEquiv [T2Space S] (hP : IsTotallyDisconnected P) :
    Surface.MarkedMod o P ≃* Canon.MappingClassGroup o.toOther P :=
  QuotientGroup.congr (Surface.markedIsotopicToOne o P) (Canon.isotopicToIdSubgroup o.toOther P)
    (markedDiffeoGroupEquiv o P) (by
      ext g
      obtain ⟨f, rfl⟩ := (markedDiffeoGroupEquiv o P).surjective g
      refine ⟨fun ⟨f', hf', hff'⟩ => ?_, fun h => ⟨f, ?_, rfl⟩⟩
      · obtain rfl : f' = f := (markedDiffeoGroupEquiv o P).injective hff'
        exact (mem_markedIsotopicToOne_iff hP).1 hf'
      · exact (mem_markedIsotopicToOne_iff hP).2 h)

/-- The isomorphism on representatives. -/
@[simp] theorem markedModEquiv_mk [T2Space S] (hP : IsTotallyDisconnected P)
    (f : Surface.markedDiffeoGroup o P) :
    markedModEquiv o hP (QuotientGroup.mk f) =
      Canon.MappingClassGroup.mk o.toOther P (markedDiffeoGroupEquiv o P f) :=
  rfl

/-- The translations of the line preserve each of its orientations and the set of all points. -/
theorem addRight_mem_markedDiffeoGroup (o : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ) (c : ℝ) :
    Homeomorph.addRight c ∈ Surface.markedDiffeoGroup o (univ : Set ℝ) := by
  have h : ∀ c : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × ℝ => p.2 + p.1 * c := fun c =>
    contMDiff_snd.add (contMDiff_fst.mul contMDiff_const)
  have h' : ∀ c : ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun x : ℝ => x + c := fun c =>
    (contDiff_id.add contDiff_const).contMDiff
  refine (mem_markedDiffeoGroup_iff o univ).2 ⟨⟨h' c, h' (-c)⟩, ?_,
    image_univ_of_surjective (Homeomorph.addRight c).surjective⟩
  exact Canon.IsSmoothlyIsotopicToId.isOrientationPreserving (P := (∅ : Set ℝ)) o.toOther
    ⟨fun p => p.2 + p.1 * c, fun p => p.2 + p.1 * -c, h c, h (-c), fun t x => by simp,
      fun t x => by simp, fun t x hx => absurd hx (notMem_empty x), fun x => by simp,
      fun x => by simp⟩

/-- On the line with all points marked the two groups differ: a translation is isotopic to the
identity through translations, but only the identity is isotopic to the identity by an isotopy
that fixes every point. -/
theorem not_injective_toMarkedMod_line (o : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ) :
    ¬ Injective (toMarkedMod o (univ : Set ℝ)) := by
  intro hinj
  let f : Surface.markedDiffeoGroup o (univ : Set ℝ) := ⟨_, addRight_mem_markedDiffeoGroup o 1⟩
  have hf : (QuotientGroup.mk f : Surface.MarkedMod o (univ : Set ℝ)) = 1 := by
    refine (QuotientGroup.eq_one_iff f).2 ⟨fun t => Homeomorph.addRight (1 - t),
      fun t => addRight_mem_markedDiffeoGroup o _, ?_, by simp [f], by ext x; simp⟩
    exact contMDiff_snd.add (contMDiff_const.sub contMDiff_fst)
  have h := hinj (((toMarkedMod_mk o univ f).trans hf).trans (map_one _).symm)
  obtain ⟨F, -, -, -, -, -, hP, -, h1⟩ := Canon.MappingClassGroup.mk_eq_one_iff.1 h
  have h2 : (0 : ℝ) = 0 + 1 := (hP 1 0 (mem_univ _)).symm.trans (h1 0)
  simp at h2

end Published2.Links.MarkedMappingClassGroup
