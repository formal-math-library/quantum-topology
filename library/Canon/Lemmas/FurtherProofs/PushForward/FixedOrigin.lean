/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PointScalarClasses
import Canon.Lemmas.QuantisationTheory.SurfaceCorrespondence.OrientationUnique
import Canon.Lemmas.FurtherProofs.PushForward.OpenEmbedding
import Canon.Lemmas.FurtherProofs.PushForward.PointFrames

/-!
# Push-forwards from representations that meet at a fixed point

Two open embeddings of representations of a simply connected compact group that meet at a fixed
point push generators to the same twisted class, up to a sign that does not depend on the twisting
and is the same for isotopic embeddings.

## Main definitions

* `KTheory.HasPushSign`: two maps of representations push their classes to multiples of each other.
* `KTheory.IsIsotopicAtZero`: isotopies that fix the image of the origin.

## Main results

* `KTheory.CompactOperatorBundle.PointFrames.IsPush.of_comp`: the push-forward along a composite.
* `KTheory.CompactOperatorBundle.PointFrames.IsPush.eq_of_frames`: two families of frames over one
  map of a representation have the same push-forward.
* `KTheory.exists_isPush_eq_of_eqvGen`: one sign for all maps joined by isotopies.
-/

noncomputable section

open Topology Set Module

namespace KTheory

open CompactOperatorBundle

namespace CompactOperatorBundle

section product

variable {G Y V H Q Q' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace V] [T2Space V] [AddCommGroup V] [Module ℝ V] [ContinuousSMul ℝ V]
  [MulAction G V] [ContinuousSMul G V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q']
  [MulAction G Q'] {σ : CompactOperatorBundle G Y H Q} {σ' : CompactOperatorBundle G Y H Q'}

/-- **A map of twistings on the products with a representation** takes products of a class with one
class of functions to such products, if those over the identity of the factor take the class to one
class. -/
theorem isProduct_push_prodSpace (hlin : ∀ (g : G) (t : ℝ) (v : V), g • (t • v) = t • (g • v))
    {c : equivariantK0 σ.action} {c' : equivariantK0 σ'.action}
    (hcc : ∀ (F : Q → Q') (hF : IsBundleMap σ σ' id F), hF.push IsOpenEmbedding.id c = c')
    {u : ScalarK G V} {w : equivariantK0 (σ.prodSpace V).action}
    (hw : (σ.prodPairing V).IsProduct c u w)
    {Φ : Q × V → Q' × V} (hΦ : IsBundleMap (σ.prodSpace V) (σ'.prodSpace V) id Φ) :
    (σ'.prodPairing V).IsProduct c' u (hΦ.push IsOpenEmbedding.id w) := by
  have hg0 : ∀ g : G, g • (0 : V) = 0 := fun g => by
    rw [← zero_smul ℝ (0 : V), hlin, zero_smul, zero_smul]
  -- scaling the vectors joins the map to one over the factor
  have hs : ∀ t : ℝ, IsBundleMap (σ.prodSpace V) (σ'.prodSpace V) id
      fun x => ((Φ (x.1, t • x.2)).1, x.2) := fun t =>
    { continuous_map := (continuous_fst.comp (hΦ.continuous_map.comp
        (continuous_fst.prodMk ((continuous_const (y := t)).smul continuous_snd)))).prodMk
          continuous_snd
      proj_map := fun x => Prod.ext ((congrArg Prod.fst (hΦ.proj_map (x.1, t • x.2)) :)) rfl
      map_act := fun x u => Prod.ext ((congrArg Prod.fst (hΦ.map_act (x.1, t • x.2) u) :)) rfl
      map_smul := fun g x => Prod.ext
        ((congrArg (fun v => (Φ (g • x.1, v)).1) (hlin g t x.2).symm).trans
          ((congrArg Prod.fst (hΦ.map_smul g (x.1, t • x.2)) :))) rfl }
  have hF : IsBundleMap σ σ' id fun p => (Φ (p, 0)).1 :=
    { continuous_map := continuous_fst.comp (hΦ.continuous_map.comp
        (continuous_id.prodMk continuous_const))
      proj_map := fun p => (congrArg Prod.fst (hΦ.proj_map (p, 0)) :)
      map_act := fun p u => (congrArg Prod.fst (hΦ.map_act (p, 0) u) :)
      map_smul := fun g p => (congrArg (fun v => (Φ (g • p, v)).1) (hg0 g).symm).trans
        ((congrArg Prod.fst (hΦ.map_smul g (p, 0)) :)) }
  have hP : IsBundleMap (σ.prodSpace V) (σ'.prodSpace V) id
      (Prod.map (fun p => (Φ (p, 0)).1) id) := hF.prodMap continuous_id fun _ _ => rfl
  have hw0 : (σ.prodSpace V).augmentation w = 0 := hw.augmentation_product
  have hiso := IsBundleMap.push_eq_of_isotopy (fun t : Icc (0 : ℝ) 1 => hs t)
    (fun _ => IsOpenEmbedding.id)
    ((continuous_fst.comp (hΦ.continuous_map.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).smul
        (continuous_snd.comp continuous_fst))))).prodMk (continuous_snd.comp continuous_fst))
    IsOpenEmbedding.id hw0 ⟨1, right_mem_Icc.2 zero_le_one⟩ ⟨0, left_mem_Icc.2 zero_le_one⟩
  have h1 : hΦ.push IsOpenEmbedding.id w = hP.push IsOpenEmbedding.id w :=
    (hΦ.push_congr IsOpenEmbedding.id (hs 1) IsOpenEmbedding.id (fun x => Prod.ext
      (congrArg (fun v => (Φ (x.1, v)).1) (one_smul ℝ x.2).symm)
      (congrArg Prod.snd (hΦ.proj_map x) :)) w).trans (hiso.trans
        ((hs 0).push_congr IsOpenEmbedding.id hP IsOpenEmbedding.id (fun x => Prod.ext
          (congrArg (fun v => (Φ (x.1, v)).1) (zero_smul ℝ x.2)) rfl) w))
  have hid : IsBundleMap (trivialTwisting G V ℂ) (trivialTwisting G V ℂ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h := Pairing.IsProduct.push (μ' := σ'.prodPairing V) hF hid hP IsOpenEmbedding.id
    IsOpenEmbedding.id IsOpenEmbedding.id rfl rfl (fun _ _ => rfl) IsHomeomorph.id
    (fun _ => rfl) hw
  rw [h1]
  rwa [hcc, push_id] at h

end product

section point

variable {G Y H Q Q' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace Y] [Unique Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q'] [MulAction G Q']
  {σ : CompactOperatorBundle G Y H Q} {σ' : CompactOperatorBundle G Y H Q'} {k : ℕ}
  {R : G →* Matrix (Fin k) (Fin k) ℂ} {c : equivariantK0 σ.action}

/-- **A map between twistings of a point** takes a class of a representation to one. -/
theorem IsSplitRepresentationClass.push (h : σ.IsSplitRepresentationClass R c) {F : Q → Q'}
    (hF : IsBundleMap σ σ' id F) :
    σ'.IsSplitRepresentationClass R (hF.push IsOpenEmbedding.id c) := by
  obtain ⟨p, π, e, T, hπc, hπ, he, rfl, hT, hr, hR⟩ := h
  refine ⟨F p, π, e.map _ (sectionUnitMap_action _ (hF.extendSection_translate _)), T, hπc,
    fun g => by rw [← hF.map_smul, hπ, hF.map_act], fun i j => ?_, equivariantK0.map_of _ _ _, hT,
    ?_, hR⟩
  · show (sectionUnitMap _ (e.matrix i j)).fst = 0
    simp [sectionUnitMap, Unitization.algebraMap_eq_inl, he i j]
  · refine hr.trans
      (congrArg Set.range (funext fun x => funext fun i => Finset.sum_congr rfl fun l _ => ?_))
    have hv : ∀ u, (sectionUnitMap (hF.extendSection IsOpenEmbedding.id) u).snd.1 (F p) =
        u.snd.1 p := fun u => by
      simp [sectionUnitMap, Unitization.algebraMap_eq_inl, hF.extendSection_val,
        (hF.injective Function.injective_id).extend_apply]
    exact congrArg (fun A : H →L[ℂ] H => A (x l)) (hv _).symm

end point

namespace PointFrames

variable {G W W' Z H P : Type} [Group G] [TopologicalSpace G] [TopologicalSpace W] [MulAction G W]
  [ContinuousSMul G W] [TopologicalSpace W'] [MulAction G W'] [ContinuousSMul G W']
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G Z H P}
  [IsTopologicalGroup G] [CompactSpace G] [T2Space Z] {J : EquivariantMap G W Z}
  {D : τ.PointFrames J} {hJ : IsOpenEmbedding J.1}

/-- There is one push-forward of a class of rank zero. -/
theorem existsUnique_isPush (D : τ.PointFrames J) (hJ : IsOpenEmbedding J.1) {u : ScalarK G W}
    (hu : u ∈ (trivialTwisting G W ℂ).twistedK) : ∃! z, D.IsPush hJ u z := by
  obtain ⟨w, hw, hw'⟩ := (D.twisting.prodPairing W).existsUnique_isProduct IsHomeomorph.id
    D.isSplitRepresentationClass.augmentation_eq_zero hu
  refine ⟨_, ⟨w, hw, rfl⟩, ?_⟩
  rintro _ ⟨w₁, hw₁, rfl⟩
  rw [hw' w₁ hw₁]

/-- **The push-forward along a composite.** -/
theorem IsPush.of_comp [T2Space W] {k : EquivariantMap G W' W} {hk : IsOpenEmbedding k.1}
    {u : ScalarK G W'} {z : equivariantK0 τ.action} (h : (D.comp k).IsPush (hJ.comp hk) u z) :
    D.IsPush hJ (scalarPush k hk u) z := by
  obtain ⟨w, hw, rfl⟩ := h
  have hK : IsBundleMap (D.twisting.prodSpace W') (D.twisting.prodSpace W) (Prod.map id k.1)
      (Prod.map id k.1) :=
    { continuous_map := continuous_id.prodMap k.1.continuous
      proj_map := fun _ => rfl
      map_act := fun _ _ => rfl
      map_smul := fun g q => Prod.ext rfl (k.2 g q.2) }
  have hid : IsBundleMap D.twisting D.twisting id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h := Pairing.IsProduct.push (μ' := D.twisting.prodPairing W) hid (isBundleMap_scalar k) hK
    IsOpenEmbedding.id hk (IsOpenEmbedding.id.prodMap hk) rfl rfl (fun _ _ => rfl) IsHomeomorph.id
    (fun _ => rfl) hw
  refine ⟨_, ?_, D.isBundleMap.push_push _ hK (IsOpenEmbedding.id.prodMap hk) w⟩
  have hunit : hid.push IsOpenEmbedding.id D.unit = D.unit := push_id hid D.unit
  exact hunit ▸ h

/-- The push-forward is additive. -/
theorem IsPush.zsmul {u : ScalarK G W} {z : equivariantK0 τ.action} (h : D.IsPush hJ u z) (m : ℤ) :
    D.IsPush hJ (m • u) (m • z) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨m • w, hw.zsmul_snd m, map_zsmul (D.isBundleMap.push _) m w⟩

/-- **Two families of frames over one map of a representation have the same push-forward**, for a
group without non-trivial characters. -/
theorem IsPush.eq_of_frames {V : Type} [TopologicalSpace V] [T2Space V] [AddCommGroup V]
    [Module ℝ V] [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V]
    (hlin : ∀ (g : G) (t : ℝ) (v : V), g • (t • v) = t • (g • v))
    (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1) {J J' : EquivariantMap G V Z} (hJJ : J = J')
    {hJ : IsOpenEmbedding J.1} {hJ' : IsOpenEmbedding J'.1} {D : τ.PointFrames J}
    {D' : τ.PointFrames J'} {u : ScalarK G V} (hu : u ∈ (trivialTwisting G V ℂ).twistedK)
    {z z' : equivariantK0 τ.action} (h : D.IsPush hJ u z) (h' : D'.IsPush hJ' u z') : z = z' := by
  subst hJJ
  have hJ' := hJ.comp (Homeomorph.uniqueProd (WithTrivialAction G PUnit.{1}) V).isOpenEmbedding
  have ho := D'.isBundleMap.isOpenEmbedding hJ'
  have hr : ∀ p, ∃ p', D'.frame p' = D.frame p := fun p => by
    show D.frame p ∈ Set.range D'.frame
    rw [D'.isBundleMap.range_eq]
    exact ⟨(default, p.2), (D.isBundleMap.proj_map p).symm⟩
  choose Φ hΦ using hr
  have hb : IsBundleMap (D.twisting.prodSpace V) (D'.twisting.prodSpace V) id Φ :=
    { continuous_map := ho.isInducing.continuous_iff.2
        (D.isBundleMap.continuous_map.congr fun p => (hΦ p).symm)
      proj_map := fun p => hJ'.injective ((D'.isBundleMap.proj_map (Φ p)).symm.trans
        ((congrArg τ.proj (hΦ p)).trans (D.isBundleMap.proj_map p)))
      map_act := fun p u => ho.injective (by
        rw [hΦ, D.isBundleMap.map_act, D'.isBundleMap.map_act, hΦ])
      map_smul := fun g p => ho.injective (by
        rw [hΦ, D.isBundleMap.map_smul, D'.isBundleMap.map_smul, hΦ]) }
  obtain ⟨w, hw, rfl⟩ := h
  refine (D'.existsUnique_isPush hJ hu).unique ⟨hb.push IsOpenEmbedding.id w, ?_, ?_⟩ h'
  · exact isProduct_push_prodSpace hlin (fun F hF =>
      (D.isSplitRepresentationClass.push hF).unique hchar D'.isSplitRepresentationClass) hw hb
  · exact (D'.isBundleMap.push_push hJ' hb IsOpenEmbedding.id w).trans
      (IsBundleMap.push_congr _ _ D.isBundleMap hJ' hΦ w)

end PointFrames

end CompactOperatorBundle

/-- The extension by zero depends only on the map. -/
theorem scalarPush_congr {G V V' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
    [TopologicalSpace V'] [T2Space V'] [MulAction G V'] [ContinuousSMul G V']
    {k k' : EquivariantMap G V V'} (hk : IsOpenEmbedding k.1) (hk' : IsOpenEmbedding k'.1)
    (h : ∀ v, k.1 v = k'.1 v) (u : ScalarK G V) : scalarPush k hk u = scalarPush k' hk' u := by
  obtain rfl : k = k' := Subtype.ext (ContinuousMap.ext h)
  rfl

section translation

variable {G V V' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace V'] [T2Space V'] [AddCommGroup V'] [Module ℝ V'] [IsTopologicalAddGroup V']
  [ContinuousSMul ℝ V'] [MulAction G V'] [ContinuousSMul G V']

/-- **Translations by fixed vectors do not change the extension by zero.** -/
theorem scalarPush_eq_of_sub (hlin : ∀ g : G, IsLinearMap ℝ fun v : V' => g • v)
    {k k' : EquivariantMap G V V'} (hk : IsOpenEmbedding k.1) (hk' : IsOpenEmbedding k'.1)
    {v₁ : V'} (hv₁ : ∀ g : G, g • v₁ = v₁)
    (h : ∀ v, k'.1 v = k.1 v - v₁) {u : ScalarK G V} (hu : u ∈ (trivialTwisting G V ℂ).twistedK) :
    scalarPush k hk u = scalarPush k' hk' u := by
  let e : V' × Icc (0 : ℝ) 1 ≃ₜ V' × Icc (0 : ℝ) 1 :=
    { toFun := fun q => (q.1 - (q.2 : ℝ) • v₁, q.2)
      invFun := fun q => (q.1 + (q.2 : ℝ) • v₁, q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let j : ℝ → V → V' := fun t v => k.1 v - t • v₁
  have hj : ∀ t (g : G) v, j t (g • v) = g • j t v := fun t g v =>
    (congrArg₂ (· - ·) (k.2 g v) ((congrArg (t • ·) (hv₁ g).symm).trans
      ((hlin g).map_smul t v₁).symm)).trans ((hlin g).map_sub (k.1 v) (t • v₁)).symm
  have hjt : ∀ t : Icc (0 : ℝ) 1, IsOpenEmbedding (j t) := fun t =>
    (Homeomorph.subRight ((t : ℝ) • v₁)).isOpenEmbedding.comp hk
  have hJ : IsOpenEmbedding fun q : V × Icc (0 : ℝ) 1 => (j q.2 q.1, q.2) :=
    e.isOpenEmbedding.comp (hk.prodMap IsOpenEmbedding.id)
  exact (scalarPush_congr hk _ (fun v => by simp [j]) u).trans ((scalarPush_eq_of_isotopy hj hjt hJ
    hu ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨1, right_mem_Icc.2 zero_le_one⟩).trans
      (scalarPush_congr _ hk' (fun v => by simp [j, h]) u))

end translation

/-- The maps of an isotopy are open embeddings. -/
theorem isOpenEmbedding_of_isotopy {Y Z T : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace T] {f : T → Y → Z} (h : IsOpenEmbedding fun q : Y × T => (f q.2 q.1, q.2))
    (t : T) : IsOpenEmbedding (f t) := by
  refine ⟨IsEmbedding.of_comp (continuous_fst.comp (h.continuous.comp (Continuous.prodMk_left t)))
    (Continuous.prodMk_left t) (h.isEmbedding.comp (isEmbedding_prodMkLeft t)), ?_⟩
  have hr : range (f t) = (fun z => (z, t)) ⁻¹' range fun q : Y × T => (f q.2 q.1, q.2) := by
    ext z
    exact ⟨fun ⟨v, hv⟩ => ⟨(v, t), Prod.ext hv rfl⟩, fun ⟨q, hq⟩ => ⟨q.1,
      (congrArg (fun a => f a q.1) (congrArg Prod.snd hq :)).symm.trans (congrArg Prod.fst hq)⟩⟩
  rw [hr]
  exact h.isOpen_range.preimage (Continuous.prodMk_left t)

section sign

variable {G V V' Z : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace V] [T2Space V] [AddCommGroup V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace V'] [T2Space V'] [MulAction G V'] [ContinuousSMul G V']
  [TopologicalSpace Z] [MulAction G Z] {u : ScalarK G V} {u' : ScalarK G V'} {m : ℤ}

/-- **Two maps of representations push the classes `u` and `m u'` to one class**: after a squeeze of
the source that keeps `u`, the first map factors through the second by an open embedding that takes
`u` to `m u'`. -/
def HasPushSign (J : EquivariantMap G V Z) (J' : EquivariantMap G V' Z) (u : ScalarK G V)
    (u' : ScalarK G V') (m : ℤ) : Prop :=
  ∃ (s : EquivariantMap G V V) (hs : IsOpenEmbedding s.1) (k : EquivariantMap G V V')
    (hk : IsOpenEmbedding k.1), s.1 0 = 0 ∧ scalarPush s hs u = u ∧
      (∀ v, J'.1 (k.1 v) = J.1 (s.1 v)) ∧ scalarPush k hk u = m • u'

variable [Module ℝ V] [ContinuousSMul ℝ V]
  (hlin : ∀ (g : G) (c : ℝ) (v : V), g • c • v = c • g • v)
  (hu : u ∈ (trivialTwisting G V ℂ).twistedK) {J' : EquivariantMap G V' Z}
  (hJ' : IsOpenEmbedding J'.1)

include hlin hu in
/-- **Push-forwards from two representations** agree up to the sign of their maps, for all
twistings. -/
theorem HasPushSign.eq_zsmul (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1) [T2Space Z]
    [ContinuousSMul G Z] {J : EquivariantMap G V Z} (h : HasPushSign J J' u u' m)
    (hu' : u' ∈ (trivialTwisting G V' ℂ).twistedK) (hJ : IsOpenEmbedding J.1)
    {H P : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G Z H P}
    {D : τ.PointFrames J} {D' : τ.PointFrames J'} {z z' : equivariantK0 τ.action}
    (hz : D.IsPush hJ u z) (hz' : D'.IsPush hJ' u' z') : z = m • z' := by
  obtain ⟨s, hs, k, hk, -, hsu, hks, hku⟩ := h
  obtain ⟨z₁, hz₁, -⟩ := (D.comp s).existsUnique_isPush (hJ.comp hs) hu
  obtain ⟨z₂, hz₂, -⟩ := (D'.comp k).existsUnique_isPush (hJ'.comp hk) hu
  have h1 : z = z₁ := (D.existsUnique_isPush hJ hu).unique hz (hsu ▸ hz₁.of_comp)
  have h2 : z₂ = m • z' := (D'.existsUnique_isPush hJ' (zsmul_mem hu' m)).unique
    (hku ▸ hz₂.of_comp) (hz'.zsmul m)
  rw [h1, ← h2]
  exact hz₁.eq_of_frames hlin hchar (Subtype.ext (ContinuousMap.ext fun v => (hks v).symm)) hu hz₂

/-- **Two maps of a representation are isotopic** through maps with one value at the origin. -/
def IsIsotopicAtZero (J J₁ : EquivariantMap G V Z) : Prop :=
  ∃ F : Icc (0 : ℝ) 1 → EquivariantMap G V Z,
    IsOpenEmbedding (fun q : V × Icc (0 : ℝ) 1 => ((F q.2).1 q.1, q.2)) ∧
      (∀ t, (F t).1 0 = (F 0).1 0) ∧ (∀ v, (F 0).1 v = J.1 v) ∧ ∀ v, (F 1).1 v = J₁.1 v

include hlin hu hJ' in
/-- **The sign is the same for the maps of an isotopy.** -/
theorem HasPushSign.of_isotopy [IsTopologicalAddGroup V] [FiniteDimensional ℝ V]
    {J : Icc (0 : ℝ) 1 → EquivariantMap G V Z}
    (hJ : IsOpenEmbedding fun q : V × Icc (0 : ℝ) 1 => ((J q.2).1 q.1, q.2)) {z₀ : Z}
    (h0 : ∀ t, (J t).1 0 = z₀) {a : Icc (0 : ℝ) 1}
    (h : HasPushSign (J a) J' u u' m) (b : Icc (0 : ℝ) 1) : HasPushSign (J b) J' u u' m := by
  obtain ⟨s, hs, k, hk, hs0, hsu, hks, hku⟩ := h
  -- a squeeze takes the whole isotopy into the other range
  have hN : ∀ᶠ v in 𝓝 (0 : V), ∀ t ∈ univ, (J t).1 (s.1 v) ∈ range J'.1 :=
    (isCompact_univ (X := Icc (0 : ℝ) 1)).eventually_forall_of_forall_eventually fun t _ =>
      (hJ'.isOpen_range.preimage ((continuous_fst.comp hJ.continuous).comp
        (s.1.continuous.prodMap continuous_id))).mem_nhds (by
          show (J t).1 (s.1 0) ∈ range J'.1
          rw [hs0, h0, ← h0 a, ← hs0, ← hks]
          exact mem_range_self _)
  obtain ⟨δ, hδ, hball⟩ := exists_orbitNorm_lt_imp_mem (G := G) hN
  obtain ⟨s', hs', hs'0, hs'δ, hs'u⟩ := exists_squeeze hlin hδ
  have hss' : IsOpenEmbedding (s.compMap s').1 := hs.comp hs'
  choose k₀ hk₀ using fun t v => hball _ (hs'δ v) t (mem_univ t)
  have hk₀o : IsOpenEmbedding fun q : V × Icc (0 : ℝ) 1 => (k₀ q.2 q.1, q.2) := by
    refine IsOpenEmbedding.of_comp _ (hJ'.prodMap IsOpenEmbedding.id) ?_
    rw [show (Prod.map J'.1 id ∘ fun q : V × Icc (0 : ℝ) 1 => (k₀ q.2 q.1, q.2)) =
      (fun q : V × Icc (0 : ℝ) 1 => ((J q.2).1 q.1, q.2)) ∘ Prod.map (s.compMap s').1 id from
        funext fun q => Prod.ext (hk₀ q.2 q.1) rfl]
    exact hJ.comp (hss'.prodMap IsOpenEmbedding.id)
  have hko := isOpenEmbedding_of_isotopy hk₀o
  let k' : Icc (0 : ℝ) 1 → EquivariantMap G V V' := fun t =>
    ⟨⟨k₀ t, (hko t).continuous⟩, fun g v => hJ'.injective ((hk₀ t (g • v)).trans
      ((congrArg (J t).1 ((s.compMap s').2 g v)).trans (((J t).2 g _).trans
        ((congrArg (g • ·) (hk₀ t v).symm).trans (J'.2 g (k₀ t v)).symm))))⟩
  refine ⟨s.compMap s', hss', k' b, hko b, (congrArg s.1 hs'0).trans hs0, ?_, hk₀ b, ?_⟩
  · exact (scalarPush_scalarPush hs' hs hss' (fun _ => rfl) u).symm.trans
      ((congrArg (scalarPush s hs) (hs'u u hu)).trans hsu)
  · have h1 : scalarPush (k' a) (hko a) u = m • u' :=
      (scalarPush_scalarPush hs' hk (hko a) (fun v => hJ'.injective
        ((hk₀ a v).trans (hks _).symm)) u).symm.trans
          ((congrArg (scalarPush k hk) (hs'u u hu)).trans hku)
    rw [← h1]
    exact IsBundleMap.push_eq_of_isotopy (fun t => isBundleMap_scalar (k' t)) hko
      ((continuous_fst.comp (hk₀o.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        continuous_snd))).prodMk (continuous_snd.comp continuous_fst)) hk₀o hu b a

include hlin hu hJ' in
/-- **The sign is the same for maps joined by isotopies.** -/
theorem HasPushSign.of_eqvGen [IsTopologicalAddGroup V] [FiniteDimensional ℝ V]
    {J J₁ : EquivariantMap G V Z} (h : Relation.EqvGen IsIsotopicAtZero J J₁)
    (hJ : HasPushSign J J' u u' m) : HasPushSign J₁ J' u u' m := by
  suffices H : HasPushSign J J' u u' m ↔ HasPushSign J₁ J' u u' m from H.1 hJ
  clear hJ
  induction h with
  | rel J J₁ h =>
    obtain ⟨F, hF, h0, hF0, hF1⟩ := h
    obtain rfl : F 0 = J := Subtype.ext (ContinuousMap.ext hF0)
    obtain rfl : F 1 = J₁ := Subtype.ext (ContinuousMap.ext hF1)
    exact ⟨fun h => h.of_isotopy hlin hu hJ' hF h0 1, fun h => h.of_isotopy hlin hu hJ' hF h0 0⟩
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

variable [IsTopologicalAddGroup V] [FiniteDimensional ℝ V] [AddCommGroup V'] [Module ℝ V']
  [IsTopologicalAddGroup V'] [ContinuousSMul ℝ V']
  (hlin' : ∀ g : G, IsLinearMap ℝ fun v : V' => g • v)
  (hpush : ∀ (k : EquivariantMap G V V') (hk : IsOpenEmbedding k.1), k.1 0 = 0 →
    ∃ ε : ℤˣ, scalarPush k hk u = (ε : ℤ) • u')

include hlin hlin' hu hJ' hpush in
/-- **Two open embeddings of representations that meet at a fixed point** push the classes `u` and
`u'` to one class up to sign, if the open embeddings of one representation in the other take `u`
to `u'` up to sign. -/
theorem exists_hasPushSign {J : EquivariantMap G V Z} (hJ : IsOpenEmbedding J.1)
    (h0 : J.1 0 ∈ range J'.1) : ∃ ε : ℤˣ, HasPushSign J J' u u' ε := by
  -- a squeeze of the source into the preimage of the other range
  obtain ⟨δ, hδ, hball⟩ := exists_orbitNorm_lt_imp_mem (G := G)
    ((hJ'.isOpen_range.preimage J.1.continuous).mem_nhds h0)
  obtain ⟨s, hs, hs0, hsδ, hsu⟩ := exists_squeeze hlin hδ
  choose k₀ hk₀ using fun v => hball _ (hsδ v)
  have hk : IsOpenEmbedding k₀ := IsOpenEmbedding.of_comp k₀ hJ' (by
    rw [show J'.1 ∘ k₀ = J.1 ∘ s.1 from funext hk₀]
    exact hJ.comp hs)
  let k : EquivariantMap G V V' := ⟨⟨k₀, hk.continuous⟩, fun g v => hJ'.injective
    ((hk₀ (g • v)).trans ((congrArg J.1 (s.2 g v)).trans ((J.2 g (s.1 v)).trans
      ((congrArg (g • ·) (hk₀ v).symm).trans (J'.2 g (k₀ v)).symm))))⟩
  -- a translation takes the origin to the origin
  have hv₁ : ∀ g : G, g • k.1 0 = k.1 0 := fun g => (k.2 g 0).symm.trans (congrArg k.1 (by
    rw [← zero_smul ℝ (0 : V), hlin, zero_smul, zero_smul]))
  let k' : EquivariantMap G V V' := ⟨⟨fun v => k.1 v - k.1 0, by fun_prop⟩, fun g v =>
    ((congrArg₂ (· - ·) (k.2 g v) (hv₁ g).symm).trans ((hlin' g).map_sub (k.1 v) (k.1 0)).symm :)⟩
  have hk' : IsOpenEmbedding k'.1 := (Homeomorph.subRight (k.1 0)).isOpenEmbedding.comp hk
  obtain ⟨ε, hε⟩ := hpush k' hk' (sub_self (k.1 0))
  exact ⟨ε, s, hs, k, hk, hs0, hsu u hu, hk₀,
    (scalarPush_eq_of_sub hlin' hk hk' hv₁ (fun _ => rfl) hu).trans hε⟩

include hlin hlin' hu hpush in
/-- **Push-forwards from two representations that meet at a fixed point** agree up to a sign that
depends neither on the twisting nor on the map in a family of maps joined by isotopies. -/
theorem exists_isPush_eq_of_eqvGen (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1)
    (hu' : u' ∈ (trivialTwisting G V' ℂ).twistedK) [T2Space Z] [ContinuousSMul G Z]
    {ι : Type*} {J : ι → EquivariantMap G V Z} (hJ : ∀ i, IsOpenEmbedding (J i).1)
    (h0 : ∀ i, (J i).1 0 ∈ range J'.1)
    (hiso : ∀ i i', Relation.EqvGen IsIsotopicAtZero (J i) (J i')) :
    ∃ ε : ℤˣ, ∀ (i : ι) (H P : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
      (τ : CompactOperatorBundle G Z H P) (D : τ.PointFrames (J i)) (D' : τ.PointFrames J')
      (z z' : equivariantK0 τ.action),
      D.IsPush (hJ i) u z → D'.IsPush hJ' u' z' → z = (ε : ℤ) • z' := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨1, fun i => hι.elim i⟩
  obtain ⟨ε, hε⟩ := exists_hasPushSign hlin hu hJ' hlin' hpush (hJ i₀) (h0 i₀)
  exact ⟨ε, fun i H P _ _ _ _ _ _ τ D D' z z' hz hz' =>
    (hε.of_eqvGen hlin hu hJ' (hiso i₀ i)).eq_zsmul hlin hu hJ' hchar hu' (hJ i) hz hz'⟩

end sign

end KTheory
