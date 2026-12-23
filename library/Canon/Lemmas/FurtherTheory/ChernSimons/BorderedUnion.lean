/-
Disjoint unions of bordered fields: maps out of them, isomorphisms, order and grouping.
-/
import Canon.ChernSimons.Classical.DisjointUnion
import Canon.Lemmas.ChernSimons.BorderedMaps
import Canon.Lemmas.ChernSimons.FieldGroupoid
import Canon.Lemmas.ChernSimons.SurfaceModel
import Canon.Lemmas.FurtherTheory.ChernSimons.BundleMapOverOpen
import Canon.Lemmas.FurtherTheory.ChernSimons.ClopenImage
import Canon.Lemmas.Manifold.UnionDiffeomorph

/-!
# Disjoint unions of bordered fields

The maps of the two parts of a disjoint union are maps of fields with complementary images, and two
such maps make their target the disjoint union of their sources. Maps of the parts with disjoint
images make up one map of the union. So a disjoint union is determined by its parts up to exactly
one isomorphism, and three fields can be grouped in either way.

## Main definitions and results

* `FurtherTheory.BorderedField.DisjointUnion.homLeft`,
  `FurtherTheory.BorderedField.DisjointUnion.homRight`: the maps of the parts.
* `FurtherTheory.BorderedField.DisjointUnion.isUnion`,
  `FurtherTheory.BorderedField.DisjointUnion.ofIsUnion`
* `FurtherTheory.BorderedField.DisjointUnion.exists_hom`
* `FurtherTheory.BorderedField.DisjointUnion.existsUnique_iso`
* `FurtherTheory.BorderedField.DisjointUnion.swap`,
  `FurtherTheory.BorderedField.DisjointUnion.exists_assoc`
-/

open MulOpposite Set Function TopologicalSpace ChernSimons
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

section Glue

variable {E₁ H₁ E₂ H₂ E H E' H' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [TopologicalSpace H₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M₁ M₂ M N : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]

/-- Smooth maps on two manifolds make up a smooth map on a third into which the two are mapped
bijectively by local diffeomorphisms. -/
theorem exists_contMDiff_comp_eq {f₁ : M₁ → M} {f₂ : M₂ → M} (h₁ : IsLocalDiffeomorph I₁ I ∞ f₁)
    (h₂ : IsLocalDiffeomorph I₂ I ∞ f₂) (h : Bijective (Sum.elim f₁ f₂)) {a₁ : M₁ → N}
    {a₂ : M₂ → N} (ha₁ : ContMDiff I₁ J ∞ a₁) (ha₂ : ContMDiff I₂ J ∞ a₂) :
    ∃ F : M → N, ContMDiff I J ∞ F ∧ F ∘ f₁ = a₁ ∧ F ∘ f₂ = a₂ := by
  let e := Equiv.ofBijective _ h
  let F : M → N := Sum.elim a₁ a₂ ∘ e.symm
  have e₁ : F ∘ f₁ = a₁ := funext fun x => congrArg (Sum.elim a₁ a₂) (e.symm_apply_apply (.inl x))
  have e₂ : F ∘ f₂ = a₂ := funext fun x => congrArg (Sum.elim a₁ a₂) (e.symm_apply_apply (.inr x))
  refine ⟨F, fun y => ?_, e₁, e₂⟩
  obtain ⟨x | x, rfl⟩ := h.2 y
  · refine (ContMDiffAt.comp (f₁ x) (ha₁ _)
      (h₁ x).localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(h₁ x).localInverse_eventuallyEq_right] with z hz
    rw [← e₁]
    exact congrArg F hz.symm
  · refine (ContMDiffAt.comp (f₂ x) (ha₂ _)
      (h₂ x).localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(h₂ x).localInverse_eventuallyEq_right] with z hz
    rw [← e₂]
    exact congrArg F hz.symm

end Glue

namespace BorderedField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {W₁ W₂ W₃ V V' W W₁' W₂' W' : BorderedField I G}

/-- An isomorphism of bordered fields is determined by its map of bundles. -/
theorem iso_ext {g g' : W.Iso W'} (h : g.map = g'.map) : g = g' := by
  have hb : g.base = g'.base := Diffeomorph.ext fun y => by
    obtain ⟨q, rfl⟩ := W.bundle.surjective_proj y
    rw [← g.proj_map, h, g'.proj_map]
  cases g
  cases g'
  cases h
  cases hb
  rfl

/-- The map of fields of an isomorphism. -/
def isoHom (g : W'.Iso W) : W'.Hom W where
  base := g.base
  contMDiff_base := g.base.contMDiff
  injective_base := g.base.injective
  preserves := g.preserves
  map := g.map
  mem_connectionMaps := g.mem_connectionMaps
  proj_map := g.proj_map
  map_boundarySection x := by
    obtain ⟨y, hy⟩ := g.image_boundarySection.subset (mem_image_of_mem _ (mem_range_self x))
    exact ⟨y, by rw [← W.proj_boundarySection, hy, g.proj_map, W'.proj_boundarySection], hy⟩

/-- The composite of two maps of fields. -/
def homTrans (h : W₁.Hom W') (k : W'.Hom W) : W₁.Hom W where
  base := k.base ∘ h.base
  contMDiff_base := k.contMDiff_base.comp h.contMDiff_base
  injective_base := k.injective_base.comp h.injective_base
  preserves x := Manifold.Orientation.PreservesAt.comp (k.preserves (h.base x)) (h.preserves x)
    (k.contMDiff_base.mdifferentiable (by simp) _) (h.contMDiff_base.mdifferentiable (by simp) _)
  map := k.map ∘ h.map
  mem_connectionMaps :=
    PrincipalBundle.comp_mem_connectionMaps k.mem_connectionMaps h.mem_connectionMaps
  proj_map q := (k.proj_map _).trans (congrArg k.base (h.proj_map q))
  map_boundarySection x := by
    obtain ⟨y, hy, hy'⟩ := h.map_boundarySection x
    obtain ⟨z, hz, hz'⟩ := k.map_boundarySection y
    exact ⟨z, hz.trans (congrArg k.base hy), hz'.trans (congrArg k.map hy')⟩

/-- The map of surfaces of a map of fields is a local diffeomorphism. -/
theorem isLocalDiffeomorph_base (h : W'.Hom W) : IsLocalDiffeomorph W'.IY W.IY ∞ h.base := by
  obtain ⟨cs', hcs'⟩ := W'.isBoundary.exists_halfSpaceModel W'.contMDiff_incl
  obtain ⟨cs, hcs⟩ := W.isBoundary.exists_halfSpaceModel W.contMDiff_incl
  let _ := cs'
  let _ := cs
  obtain ⟨_, o', i₁', i₂', p', -, -, -, b'⟩ := hcs'
  obtain ⟨_, o, i₁, i₂, -, p, -, -, b⟩ := hcs
  have hb := h.contMDiff_base
  have hl : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ h.base := by
    refine Manifold.Orientation.Preserves.isLocalDiffeomorph_halfSpace (o := o') (oN := o)
      (fun x => ?_) (i₂.comp (hb.comp i₁')) fun x hx => ?_
    · exact (p (h.base x)).comp ((h.preserves x).comp (p' x) (hb.mdifferentiable (by simp) _)
        (i₁'.mdifferentiable (by simp) _)) (i₂.mdifferentiable (by simp) _)
        ((hb.comp i₁').mdifferentiable (by simp) _)
    · rw [b', ← W'.range_incl] at hx
      rw [b, ← W.range_incl]
      obtain ⟨z, rfl⟩ := hx
      exact (h.map_boundarySection z).imp fun _ hz => hz.1
  let Ψ' : W'.carrier ≃ₘ^∞⟮W'.IY, 𝓡∂ 2⟯ W'.carrier :=
    { toEquiv := Equiv.refl _, contMDiff_toFun := i₂', contMDiff_invFun := i₁' }
  let Ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 2, W.IY⟯ W.carrier :=
    { toEquiv := Equiv.refl _, contMDiff_toFun := i₁, contMDiff_invFun := i₂ }
  exact fun x => ((Ψ'.isLocalDiffeomorph x).comp _ _ (hl x)).comp _ _ (Ψ.isLocalDiffeomorph _)

/-- The map of total spaces of a map of fields is a local diffeomorphism. -/
theorem isLocalDiffeomorph_map (h : W'.Hom W) : IsLocalDiffeomorph W'.IQ W.IQ ∞ h.map := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_over_opens W.isSmooth W'.isSmooth h.mem_connectionMaps.1
    h.mem_connectionMaps.2.1 (diffeomorphClopenImage (isLocalDiffeomorph_base h) h.injective_base)
    h.proj_map
  rw [show h.map = Subtype.val ∘ Φ from funext fun q => (hΦ q).symm]
  exact fun q => (Φ.isLocalDiffeomorph q).comp _ _ (Manifold.isLocalDiffeomorph_subtype_val _ _)

/-- A map of fields onto the whole surface is an isomorphism. -/
theorem exists_iso_of_surjective (h : W'.Hom W) (hs : Surjective h.base) :
    ∃ g : W'.Iso W, ⇑g.base = h.base ∧ g.map = h.map := by
  refine ⟨{ base := (isLocalDiffeomorph_base h).diffeomorphOfBijective ⟨h.injective_base, hs⟩
            preserves := h.preserves
            map := h.map
            mem_connectionMaps := h.mem_connectionMaps
            proj_map := h.proj_map
            image_boundarySection := ?_ }, rfl, rfl⟩
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact (h.map_boundarySection x).imp fun _ hy => hy.2
  · rintro _ ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hs (W.incl y)
    obtain ⟨x, rfl⟩ := h.mem_range_incl (z := z) ⟨y, hz.symm⟩
    obtain ⟨y', hy, hy'⟩ := h.map_boundarySection x
    exact ⟨_, mem_range_self x, by rw [← hy', W.injective_incl (hy.trans hz)]⟩

namespace DisjointUnion

/-- The first field as a part of the union. -/
def homLeft (u : DisjointUnion W₁ W₂ W) : W₁.Hom W where
  base x := u.left x
  contMDiff_base := contMDiff_subtype_val.comp u.left.contMDiff
  injective_base := Subtype.val_injective.comp u.left.injective
  preserves := u.preserves_left
  map := u.mapLeft
  mem_connectionMaps := u.mapLeft_mem
  proj_map := u.proj_mapLeft
  map_boundarySection x := by
    obtain ⟨y, hy⟩ := u.image_boundarySection.subset
      (Or.inl (mem_image_of_mem _ (mem_range_self x)))
    exact ⟨y, by rw [← W.proj_boundarySection, hy, u.proj_mapLeft, W₁.proj_boundarySection], hy⟩

/-- The disjoint union of two fields is that of the second and the first. -/
def swap (u : DisjointUnion W₁ W₂ W) : DisjointUnion W₂ W₁ W where
  leftPart := u.rightPart
  rightPart := u.leftPart
  isCompl := u.isCompl.symm
  left := u.right
  right := u.left
  preserves_left := u.preserves_right
  preserves_right := u.preserves_left
  mapLeft := u.mapRight
  mapRight := u.mapLeft
  mapLeft_mem := u.mapRight_mem
  mapRight_mem := u.mapLeft_mem
  proj_mapLeft := u.proj_mapRight
  proj_mapRight := u.proj_mapLeft
  image_boundarySection := (union_comm _ _).trans u.image_boundarySection

/-- The second field as a part of the union. -/
def homRight (u : DisjointUnion W₁ W₂ W) : W₂.Hom W :=
  u.swap.homLeft

/-- The points of the first part are those of the first surface. -/
theorem range_left (u : DisjointUnion W₁ W₂ W) : range u.homLeft.base = u.leftPart :=
  ext fun y => ⟨by rintro ⟨x, rfl⟩; exact (u.left x).2, fun hy =>
    ⟨u.left.symm ⟨y, hy⟩, congrArg Subtype.val (u.left.apply_symm_apply ⟨y, hy⟩)⟩⟩

/-- A disjoint union is determined by its two maps of bundles. -/
theorem eq_of_map_eq {u u' : DisjointUnion W₁ W₂ W} (hl : u.mapLeft = u'.mapLeft)
    (hr : u.mapRight = u'.mapRight) : u = u' := by
  have bl : ∀ x, (u.left x : W.carrier) = u'.left x := fun x => by
    obtain ⟨q, rfl⟩ := W₁.bundle.surjective_proj x
    rw [← u.proj_mapLeft, ← u'.proj_mapLeft, hl]
  have br : ∀ x, (u.right x : W.carrier) = u'.right x := fun x => by
    obtain ⟨q, rfl⟩ := W₂.bundle.surjective_proj x
    rw [← u.proj_mapRight, ← u'.proj_mapRight, hr]
  have pl : u.leftPart = u'.leftPart := SetLike.coe_injective <| by
    rw [← u.range_left, ← u'.range_left]
    exact congrArg range (funext bl)
  have pr : u.rightPart = u'.rightPart := SetLike.coe_injective <| by
    rw [← show range u.homRight.base = u.rightPart from u.swap.range_left,
      ← show range u'.homRight.base = u'.rightPart from u'.swap.range_left]
    exact congrArg range (funext br)
  cases u
  cases u'
  cases hl
  cases hr
  cases pl
  cases pr
  congr 1
  · exact Diffeomorph.ext fun x => Subtype.ext (bl x)
  · exact Diffeomorph.ext fun x => Subtype.ext (br x)

/-- The maps of the two parts make their target the disjoint union of the fields. -/
theorem isUnion (u : DisjointUnion W₁ W₂ W) :
    ChernSimons.BorderedField.IsUnion u.homLeft u.homRight := by
  refine ⟨?_, u.image_boundarySection⟩
  rw [u.range_left, show range u.homRight.base = u.rightPart from u.swap.range_left]
  exact ⟨disjoint_iff.2 (congrArg (SetLike.coe (A := Clopens W.carrier)) u.isCompl.inf_eq_bot),
    codisjoint_iff.2 (congrArg (SetLike.coe (A := Clopens W.carrier)) u.isCompl.sup_eq_top)⟩

/-- Two maps of fields with complementary images make their target the disjoint union of their
sources. -/
def ofIsUnion {h₁ : W₁.Hom W} {h₂ : W₂.Hom W} (h : ChernSimons.BorderedField.IsUnion h₁ h₂) :
    DisjointUnion W₁ W₂ W where
  leftPart := clopenImage (isLocalDiffeomorph_base h₁)
  rightPart := clopenImage (isLocalDiffeomorph_base h₂)
  isCompl := isCompl_clopenImage _ _ h.1
  left := diffeomorphClopenImage (isLocalDiffeomorph_base h₁) h₁.injective_base
  right := diffeomorphClopenImage (isLocalDiffeomorph_base h₂) h₂.injective_base
  preserves_left := h₁.preserves
  preserves_right := h₂.preserves
  mapLeft := h₁.map
  mapRight := h₂.map
  mapLeft_mem := h₁.mem_connectionMaps
  mapRight_mem := h₂.mem_connectionMaps
  proj_mapLeft := h₁.proj_map
  proj_mapRight := h₂.proj_map
  image_boundarySection := h.2

/-- The points of the total space of a disjoint union are those of the two total spaces. -/
theorem bijective_sumElim (u : DisjointUnion W₁ W₂ W) :
    Bijective (Sum.elim u.mapLeft u.mapRight) :=
  PrincipalBundle.bijective_sumElim_of_proj u.mapLeft_mem.2.1 u.proj_mapLeft
    u.homLeft.injective_base u.mapRight_mem.2.1 u.proj_mapRight u.homRight.injective_base
    u.isUnion.1

/-- The points of the surface of a disjoint union are those of the two surfaces. -/
theorem bijective_sumElim_base (u : DisjointUnion W₁ W₂ W) :
    Bijective (Sum.elim u.homLeft.base u.homRight.base) := by
  refine ⟨u.homLeft.injective_base.sumElim u.homRight.injective_base fun x y h =>
    disjoint_left.1 u.isUnion.1.disjoint ⟨x, rfl⟩ ⟨y, h.symm⟩, fun y => ?_⟩
  rcases u.isUnion.1.codisjoint.top_le (mem_univ y) with ⟨x, hx⟩ | ⟨x, hx⟩
  exacts [⟨.inl x, hx⟩, ⟨.inr x, hx⟩]

/-- Maps of the parts of a disjoint union with disjoint images make up a map of the union. -/
theorem exists_hom (u : DisjointUnion W₁ W₂ W) (f₁ : W₁.Hom W') (f₂ : W₂.Hom W')
    (h : Disjoint (range f₁.base) (range f₂.base)) :
    ∃ f : W.Hom W', f.base ∘ u.homLeft.base = f₁.base ∧ f.base ∘ u.homRight.base = f₂.base ∧
      f.map ∘ u.mapLeft = f₁.map ∧ f.map ∘ u.mapRight = f₂.map := by
  obtain ⟨b, hb, hb₁, hb₂⟩ := exists_contMDiff_comp_eq (isLocalDiffeomorph_base u.homLeft)
    (isLocalDiffeomorph_base u.homRight) u.bijective_sumElim_base f₁.contMDiff_base
    f₂.contMDiff_base
  obtain ⟨F, hF, hF₁, hF₂⟩ := exists_contMDiff_comp_eq (isLocalDiffeomorph_map u.homLeft)
    (isLocalDiffeomorph_map u.homRight) u.bijective_sumElim f₁.mem_connectionMaps.1
    f₂.mem_connectionMaps.1
  have key : ∀ {V : BorderedField I G} (k : V.Hom W) (f : V.Hom W'), b ∘ k.base = f.base →
      F ∘ k.map = f.map → (∀ x, W.orientation.PreservesAt W'.orientation b (k.base x)) ∧
      (∀ q, (∀ g : G, F (op g • k.map q) = op g • F (k.map q)) ∧
        W'.connection (F (k.map q)) ∘L mfderiv W.IQ W'.IQ F (k.map q) = W.connection (k.map q) ∧
        W'.bundle.proj (F (k.map q)) = b (W.bundle.proj (k.map q))) ∧
      ∀ x y, W.boundarySection y = k.map (V.boundarySection x) →
        ∃ z, W'.incl z = b (W.incl y) ∧ W'.boundarySection z = F (W.boundarySection y) := by
    intro V k f hkb hkF
    refine ⟨fun x => (k.preserves x).of_comp_right (by rw [hkb]; exact f.preserves x)
      (hb.mdifferentiable (by simp) _) (k.contMDiff_base.mdifferentiable (by simp) _),
      fun q => ⟨fun g => ?_, ContinuousLinearMap.ext fun v => ?_, ?_⟩, fun x y hxy => ?_⟩
    · rw [← k.mem_connectionMaps.2.1]
      exact (congrFun hkF _).trans ((f.mem_connectionMaps.2.1 g q).trans
        (congrArg (op g • ·) (congrFun hkF q).symm))
    · obtain ⟨w, rfl⟩ :=
        ((isLocalDiffeomorph_map k q).mfderivToContinuousLinearEquiv (by simp)).surjective v
      have hm : F ∘ k.map ∈ PrincipalBundle.connectionMaps W'.connection V.connection :=
        hkF ▸ f.mem_connectionMaps
      have hc : mfderiv V.IQ W'.IQ (F ∘ k.map) q = (mfderiv W.IQ W'.IQ F (k.map q)).comp
          (mfderiv V.IQ W.IQ k.map q) :=
        mfderiv_comp q (hF.mdifferentiableAt (by simp))
          (k.mem_connectionMaps.1.mdifferentiableAt (by simp))
      have e1 := congrArg (fun L => L w) (hm.2.2 q)
      simp only [hc] at e1
      exact e1.trans (congrArg (fun L => L w) (k.mem_connectionMaps.2.2 q)).symm
    · rw [k.proj_map]
      exact (congrArg _ (congrFun hkF q)).trans ((f.proj_map q).trans (congrFun hkb _).symm)
    · obtain ⟨z, hz, hz'⟩ := f.map_boundarySection x
      refine ⟨z, ?_, ?_⟩
      · rw [hz, ← W.proj_boundarySection, hxy, k.proj_map, V.proj_boundarySection]
        exact (congrFun hkb _).symm
      · rw [hz', hxy]
        exact (congrFun hkF _).symm
  refine ⟨{ base := b
            contMDiff_base := hb
            injective_base := ?_
            preserves := fun y => ?_
            map := F
            mem_connectionMaps := ⟨hF, fun g q => ?_, fun q => ?_⟩
            proj_map := fun q => ?_
            map_boundarySection := fun y => ?_ }, hb₁, hb₂, hF₁, hF₂⟩
  · refine Injective.of_comp_right (f := b) (g := Sum.elim u.homLeft.base u.homRight.base) ?_
      u.bijective_sumElim_base.2
    rw [Sum.comp_elim, hb₁, hb₂]
    exact f₁.injective_base.sumElim f₂.injective_base fun x y hxy =>
      disjoint_left.1 h ⟨x, rfl⟩ ⟨y, hxy.symm⟩
  · obtain ⟨x | x, rfl⟩ := u.bijective_sumElim_base.2 y
    exacts [(key _ f₁ hb₁ hF₁).1 x, (key _ f₂ hb₂ hF₂).1 x]
  · obtain ⟨p | p, rfl⟩ := u.bijective_sumElim.2 q
    exacts [((key _ f₁ hb₁ hF₁).2.1 p).1 g, ((key _ f₂ hb₂ hF₂).2.1 p).1 g]
  · obtain ⟨p | p, rfl⟩ := u.bijective_sumElim.2 q
    exacts [((key _ f₁ hb₁ hF₁).2.1 p).2.1, ((key _ f₂ hb₂ hF₂).2.1 p).2.1]
  · obtain ⟨p | p, rfl⟩ := u.bijective_sumElim.2 q
    exacts [((key _ f₁ hb₁ hF₁).2.1 p).2.2, ((key _ f₂ hb₂ hF₂).2.1 p).2.2]
  · rcases u.image_boundarySection.ge (mem_range_self y) with ⟨_, ⟨x, rfl⟩, hx⟩ | ⟨_, ⟨x, rfl⟩, hx⟩
    exacts [(key _ f₁ hb₁ hF₁).2.2 x y hx.symm, (key _ f₂ hb₂ hF₂).2.2 x y hx.symm]

/-- Isomorphisms of the parts make up exactly one isomorphism of the disjoint unions. -/
theorem existsUnique_iso (u : DisjointUnion W₁ W₂ W) (u' : DisjointUnion W₁' W₂' W')
    (g₁ : W₁.Iso W₁') (g₂ : W₂.Iso W₂') :
    ∃! g : W.Iso W', g.map ∘ u.mapLeft = u'.mapLeft ∘ g₁.map ∧
      g.map ∘ u.mapRight = u'.mapRight ∘ g₂.map := by
  refine existsUnique_of_exists_of_unique ?_ fun g g' h h' => iso_ext <| funext fun q => by
    obtain ⟨p | p, rfl⟩ := u.bijective_sumElim.2 q
    · exact (congrFun h.1 p).trans (congrFun h'.1 p).symm
    · exact (congrFun h.2 p).trans (congrFun h'.2 p).symm
  obtain ⟨f, b₁, b₂, m₁, m₂⟩ := u.exists_hom (homTrans (isoHom g₁) u'.homLeft)
    (homTrans (isoHom g₂) u'.homRight)
    (u'.isUnion.1.disjoint.mono (range_comp_subset_range g₁.base u'.homLeft.base)
      (range_comp_subset_range g₂.base u'.homRight.base))
  obtain ⟨g, -, hg⟩ := exists_iso_of_surjective f fun y => by
    obtain ⟨x | x, rfl⟩ := u'.bijective_sumElim_base.2 y
    · exact ⟨_, (congrFun b₁ (g₁.base.symm x)).trans
        (congrArg u'.homLeft.base (g₁.base.apply_symm_apply x))⟩
    · exact ⟨_, (congrFun b₂ (g₂.base.symm x)).trans
        (congrArg u'.homRight.base (g₂.base.apply_symm_apply x))⟩
  exact ⟨g, hg ▸ m₁, hg ▸ m₂⟩

/-- Three fields can be grouped in either way. -/
theorem exists_assoc (u : DisjointUnion W₁ W₂ V) (v : DisjointUnion V W₃ W)
    (u' : DisjointUnion W₂ W₃ V') :
    ∃ v' : DisjointUnion W₁ V' W, v'.mapLeft = v.mapLeft ∘ u.mapLeft ∧
      v'.mapRight ∘ u'.mapLeft = v.mapLeft ∘ u.mapRight ∧
      v'.mapRight ∘ u'.mapRight = v.mapRight := by
  obtain ⟨f, b₁, b₂, m₁, m₂⟩ := u'.exists_hom (homTrans u.homRight v.homLeft) v.homRight
    (v.isUnion.1.disjoint.mono_left (range_comp_subset_range u.homRight.base v.homLeft.base))
  have h : ChernSimons.BorderedField.IsUnion (homTrans u.homLeft v.homLeft) f := by
    refine ChernSimons.BorderedField.isUnion_of_isCompl _ _
      ⟨disjoint_left.2 ?_, codisjoint_iff_le_sup.2 fun y _ => ?_⟩
    · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      obtain ⟨z | z, rfl⟩ := u'.bijective_sumElim_base.2 y
      · exact disjoint_left.1 u.isUnion.1.disjoint ⟨x, rfl⟩
          ⟨z, v.homLeft.injective_base ((congrFun b₁ z).symm.trans hy)⟩
      · exact disjoint_left.1 v.isUnion.1.disjoint ⟨_, rfl⟩ ⟨z, (congrFun b₂ z).symm.trans hy⟩
    · obtain ⟨y | y, rfl⟩ := v.bijective_sumElim_base.2 y
      · obtain ⟨x | x, rfl⟩ := u.bijective_sumElim_base.2 y
        · exact Or.inl ⟨x, rfl⟩
        · exact Or.inr ⟨_, congrFun b₁ x⟩
      · exact Or.inr ⟨_, congrFun b₂ y⟩
  exact ⟨ofIsUnion h, rfl, m₁, m₂⟩

end DisjointUnion

end BorderedField

end FurtherTheory
