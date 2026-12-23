/-
Lemmas only: the boundary part of a sheaf on the complement of a knot.
-/
import Canon.Lemmas.Knot.ConormalSheaf.BoundaryPart
import Canon.Lemmas.Knot.ConormalSheaf.KnotRepresentations
import Canon.Lemmas.Knot.ConormalSheaf.OuterGerms
import Canon.Lemmas.Knot.ConormalSheaf.TubeShell

/-!
# The boundary part of a sheaf on the complement of a knot

Let `G` be a locally constant sheaf on the complement of a knot. Its boundary part is locally
constant on the knot. It is the part of the monodromy of `G` that is fixed by the meridian, and the
knot acts on it by the longitude.

## Main results

* `Knot.IsTube.stratumSheaves_boundaryPart`
* `Knot.IsTube.nonempty_boundaryPart_iso`
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite Topology TopCat.Sheaf TopCat.Sheaf.Microlocal
  MicrolocalSheaf

noncomputable section

/-- A linear map that respects an element of a group respects its powers. -/
theorem Representation.apply_zpow_eq_apply_zpow {k G G' V V' : Type*} [CommSemiring k] [Group G]
    [Group G'] [AddCommMonoid V] [Module k V] [AddCommMonoid V'] [Module k V']
    {ρ : Representation k G V} {σ : Representation k G' V'} {E : V →ₗ[k] V'} {g : G} {g' : G'}
    (h : ∀ v, σ g' (E v) = E (ρ g v)) (n : ℤ) (v : V) : σ (g' ^ n) (E v) = E (ρ (g ^ n) v) := by
  have h' (v : V) : σ g'⁻¹ (E v) = E (ρ g⁻¹ v) := by
    have e : v = ρ g (ρ g⁻¹ v) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    conv_lhs => rw [e, ← h]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, map_mul, map_mul, Module.End.mul_apply, h, ih]
    rfl
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, map_mul, map_mul, Module.End.mul_apply, h', ih]
    rfl

/-- Transport along a loop commutes with a change of the name of its base point. -/
theorem TopCat.Sheaf.Transport.map_map_cast {k : Type u} [Field k] {X : TopCat.{u}}
    {H : X.Sheaf (ModuleCat.{u} k)} (T : H.Transport) {b b' : X} (e : b' = b) (γ : Path b b)
    (a : H.presheaf.stalk b') :
    T.map (.mk γ) (T.map (.mk ((Path.refl b).cast e rfl)) a) =
      T.map (.mk ((Path.refl b).cast e rfl)) (T.map (.mk (γ.cast e e)) a) := by
  subst e
  have h (a : H.presheaf.stalk b') : T.map (.mk ((Path.refl b').cast rfl rfl)) a = a :=
    LinearMap.congr_fun (T.map_refl b') a
  rw [h, h]
  rfl

namespace Knot.ConormalSheaf

variable {k : Type} [Field k] {X : TopCat.{0}} {K : Set X}

/-- The sections near `K` of the restriction of a sheaf to the complement of `K` have germs in the
boundary part of the sheaf. -/
def boundaryTrace (G : TopCat.Sheaf (ModuleCat.{0} k) X) :
    (pushforward (ModuleCat.{0} k) (subspaceInclusion Kᶜ)).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (subspaceInclusion Kᶜ)).obj G) ⟶
      (pushforward (ModuleCat.{0} k) (subspaceInclusion K)).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (subspaceInclusion K)).obj
          ((boundaryPart k K).obj G)) :=
  cokernel.π ((pullbackPushforwardAdjunction (ModuleCat.{0} k) (subspaceInclusion Kᶜ)).unit.app G) ≫
    (pullbackPushforwardAdjunction (ModuleCat.{0} k) (subspaceInclusion K)).unit.app _

theorem boundaryTrace_naturality {G G' : TopCat.Sheaf (ModuleCat.{0} k) X} (f : G ⟶ G') :
    boundaryTrace (K := K) G ≫ (pushforward (ModuleCat.{0} k) (subspaceInclusion K)).map
        ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (subspaceInclusion K)).map
          ((boundaryPart k K).map f)) =
      (pushforward (ModuleCat.{0} k) (subspaceInclusion Kᶜ)).map
        ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (subspaceInclusion Kᶜ)).map f) ≫
          boundaryTrace G' := by
  let adj := pullbackPushforwardAdjunction (ModuleCat.{0} k) (subspaceInclusion K)
  let π (G : TopCat.Sheaf (ModuleCat.{0} k) X) : (pushforward _ (subspaceInclusion Kᶜ)).obj
      ((TopCat.Sheaf.pullback _ (subspaceInclusion Kᶜ)).obj G) ⟶ (boundaryPart k K).obj G :=
    cokernel.π _
  have h₁ : π G ≫ (boundaryPart k K).map f =
      (pushforward (ModuleCat.{0} k) (subspaceInclusion Kᶜ)).map
        ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (subspaceInclusion Kᶜ)).map f) ≫ π G' :=
    cokernel.π_desc _ _ _
  exact (Category.assoc (π G) _ _).trans ((congrArg (π G ≫ ·)
    (adj.unit.naturality ((boundaryPart k K).map f)).symm).trans
      ((Category.assoc (π G) _ _).symm.trans ((congrArg (· ≫ adj.unit.app _) h₁).trans
        (Category.assoc _ (π G') _))))

variable {G : TopCat.Sheaf (ModuleCat.{0} k) X} (hG : IsSupportedIn Kᶜ G)
include hG

/-- For a sheaf that is supported off `K` these germs are the whole boundary part. -/
theorem bijective_boundaryTrace (x : K) : Function.Bijective
    (stalkTranspose (subspaceInclusion K) (boundaryTrace (K := K) G).hom x) := by
  have hr : Set.range (subspaceInclusion Kᶜ) = Kᶜ := Subtype.range_coe
  have : Mono ((pullbackPushforwardAdjunction (ModuleCat.{0} k)
    (subspaceInclusion Kᶜ)).unit.app G) := IsSupportedIn.mono_unit (by rwa [hr])
  have h := ((pullbackPushforwardAdjunction (ModuleCat.{0} k)
    (subspaceInclusion Kᶜ)).shortExact_unitSequence G).map_of_exact (moduleStalk k x.1)
  have h₁ := h.isIso_g_iff.2 (hG x.1 (by simp))
  have h₂ := isIso_pullbackStalkHom (subspaceInclusion K) ((boundaryPart k K).obj G) x
  have e := comp_stalkTranspose (g := subspaceInclusion K)
    (cokernel.π ((pullbackPushforwardAdjunction (ModuleCat.{0} k)
      (subspaceInclusion Kᶜ)).unit.app G)).hom
    ((pullbackPushforwardAdjunction (ModuleCat.{0} k) (subspaceInclusion K)).unit.app
      ((boundaryPart k K).obj G)).hom x
  refine (ConcreteCategory.isIso_iff_bijective _).1 ?_
  exact e ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂

/-- The boundary part is supported in `K`. -/
theorem isSupportedIn_boundaryPart (hK : IsClosed K) :
    IsSupportedIn K ((boundaryPart k K).obj G) := by
  intro y hy
  let adj := pullbackPushforwardAdjunction (ModuleCat.{0} k) (subspaceInclusion Kᶜ)
  have hr : Set.range (subspaceInclusion Kᶜ) = Kᶜ := Subtype.range_coe
  have : Mono (adj.unit.app G) := IsSupportedIn.mono_unit (by rwa [hr])
  have h := (adj.shortExact_unitSequence G).map_of_exact (moduleStalk k y)
  have hc : IsIso adj.counit := isIso_openCounit hK.isOpen_compl.isOpenEmbedding_subtypeVal
  have h₁ : IsIso ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (subspaceInclusion Kᶜ)).map
      (adj.unit.app G)) :=
    isIso_of_comp_hom_eq_id (adj.counit.app _) (adj.left_triangle_components G)
  refine h.isIso_f_iff.1 ?_
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (Arrow.isoOfNatIso
    (pullbackStalkIso (subspaceInclusion Kᶜ) ⟨y, hy⟩) (.mk (adj.unit.app G)))).1
      (inferInstanceAs (IsIso ((moduleStalk k (X := TopCat.of ↥Kᶜ) ⟨y, hy⟩).map
        ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (subspaceInclusion Kᶜ)).map (adj.unit.app G)))))

end Knot.ConormalSheaf

namespace Knot.IsTube

open ConormalSheaf

variable {k : Type} [Field k] {M : Type} [TopologicalSpace M] {K : Set M}
  {ν : Circle × Metric.closedBall (0 : ℂ) 1 → M} (h : IsTube K ν)

/-- The circles around the points of a knot. -/
def annuli : C((K × Circle) × Set.Ioc (0 : ℝ) 1, ↥Kᶜ) :=
  h.shell.comp ⟨fun q => ((h.core.symm q.1.1, q.1.2), q.2), by fun_prop⟩

theorem isCollar_annuli : IsCollar (M := TopCat.of M) h.annuli := by
  intro x W hx
  have hc (x : K) : ν (h.core.symm x, 0) = x.1 := congrArg Subtype.val (h.core.apply_symm_apply x)
  obtain ⟨N, r, hNW, hxN, hN, h'⟩ := h.exists_cylinder (h.core.symm x) (W := W)
    (W.isOpen.mem_nhds ((hc x).symm ▸ hx))
  refine ⟨N, r, ⟨hN, fun y hy w s hs => (h' (h.core.symm y, w) ?_ s hs).1,
    fun y hy w s hs γ hγ => ?_⟩, hNW, hc x ▸ hxN⟩
  · exact (hc y).symm ▸ hy
  · exact (h' (h.core.symm y, w) ((hc y).symm ▸ hy) s hs).2 γ hγ

/-- The circles of radius one lie on the boundary torus. -/
theorem annuli_core (p : Circle × Circle) :
    h.annuli ((h.core p.1, p.2), ⟨1, by norm_num⟩) = h.boundaryTorus p := by
  rw [← h.shell_one]
  exact congrArg (fun z => h.shell ((z, p.2), _)) (h.core.symm_apply_apply p.1)

include h in
/-- **The boundary part of a sheaf on the complement of a knot is locally constant on the knot.** -/
theorem stratumSheaves_boundaryPart [LocallyPathConnectedSpace ↥Kᶜ] [T2Space M]
    {G : TopCat.Sheaf (ModuleCat.{0} k) (TopCat.of M)}
    (hG : stratumSheaves k (X := TopCat.of M) Kᶜ G) :
    stratumSheaves k (X := TopCat.of M) K ((boundaryPart k (X := TopCat.of M) K).obj G) :=
  ⟨isSupportedIn_boundaryPart hG.1 (isCompact_iff_compactSpace.2 h.core.compactSpace).isClosed,
    h.isCollar_annuli.isLocallyConstant hG.2 (bijective_boundaryTrace hG.1)⟩

section

variable [LocallyPathConnectedSpace ↥Kᶜ] {G : TopCat.Sheaf (ModuleCat.{0} k) (TopCat.of M)}
  (hG : stratumSheaves k (X := TopCat.of M) Kᶜ G) (p : Circle × Circle)

/-- The germs of the boundary part on the knot, transported to the boundary torus. -/
def boundaryGerm :
    ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (subspaceInclusion (X := TopCat.of M) K)).obj
      ((boundaryPart k (X := TopCat.of M) K).obj G)).presheaf.stalk (h.core p.1) →ₗ[k]
    ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (subspaceInclusion (X := TopCat.of M) Kᶜ)).obj
      G).presheaf.stalk (h.boundaryTorus p) :=
  hG.2.transport.map (.mk ((Path.refl _).cast (h.annuli_core p) rfl)) ∘ₗ
    h.isCollar_annuli.outerGerm hG.2 hG.2.transport (bijective_boundaryTrace hG.1) p.2
      ⟨1, by norm_num⟩ (h.core p.1)

theorem injective_boundaryGerm : Function.Injective (h.boundaryGerm hG p) :=
  (hG.2.transport.injective_map _).comp (h.isCollar_annuli.injective_outerGerm hG.2 _ _ _ _ _)

/-- These germs are the invariants of the meridian. -/
theorem mem_range_boundaryGerm_iff {a} : a ∈ Set.range (h.boundaryGerm hG p) ↔
    hG.2.transport.monodromy (h.boundaryTorus p) (h.meridian p) a = a := by
  let T := hG.2.transport
  let c := (Path.refl (h.boundaryTorus p)).cast (h.annuli_core p) rfl
  have h₂ (b) : T.monodromy (h.boundaryTorus p) (h.meridian p) (T.map (.mk c) b) =
      T.map (.mk c) (T.map (.mk (circleAround h.annuli (h.core p.1) p.2 ⟨1, by norm_num⟩)) b) := by
    refine (T.map_map_cast (h.annuli_core p) _ b).trans ?_
    congr 4
    ext t
    exact congrArg Subtype.val (h.annuli_core (p.1, p.2 * Circle.exp (2 * Real.pi * t))).symm
  obtain ⟨b, rfl⟩ : ∃ b, T.map (.mk c) b = a := ⟨T.map (.symm (.mk c)) a, by
    rw [← LinearMap.comp_apply, ← T.map_trans, Path.Homotopic.Quotient.symm_trans, T.map_refl,
      LinearMap.id_apply]⟩
  have hT := T.injective_map (.mk c)
  rw [h₂, hT.eq_iff, ← h.isCollar_annuli.mem_range_outerGerm_iff hG.2 T
    (bijective_boundaryTrace hG.1) p.2 _ (h.core p.1)]
  exact ⟨fun ⟨d, hd⟩ => ⟨d, hT hd⟩, fun ⟨d, hd⟩ => ⟨d, congrArg (T.map (.mk c)) hd⟩⟩

/-- The knot acts on these germs by the parallel. -/
theorem monodromy_parallel_boundaryGerm (T' : ((TopCat.Sheaf.pullback (ModuleCat.{0} k)
      (subspaceInclusion (X := TopCat.of M) K)).obj
        ((boundaryPart k (X := TopCat.of M) K).obj G)).Transport) (a) :
    hG.2.transport.monodromy (h.boundaryTorus p) (h.parallel p) (h.boundaryGerm hG p a) =
      h.boundaryGerm hG p (T'.monodromy (h.core p.1)
        (FundamentalGroup.fromPath (.mk (h.coreLoop p.1))) a) := by
  let T := hG.2.transport
  let c := (Path.refl (h.boundaryTorus p)).cast (h.annuli_core p) rfl
  have h₁ := h.isCollar_annuli.map_outerGerm_eq (fun x => (bijective_boundaryTrace hG.1 x).2) T T'
    (h.isCollar_annuli.isOuterGerm_outerGerm hG.2 T (bijective_boundaryTrace hG.1) p.2
      ⟨1, by norm_num⟩) (h.coreLoop p.1) a
  refine (T.map_map_cast (h.annuli_core p) _ _).trans (congrArg (T.map (.mk c)) (Eq.trans ?_ h₁))
  congr 3
  ext t
  exact congrArg Subtype.val (h.annuli_core (p.1 * Circle.exp (2 * Real.pi * t), p.2)).symm

theorem boundaryGerm_naturality {G' : TopCat.Sheaf (ModuleCat.{0} k) (TopCat.of M)}
    (hG' : stratumSheaves k (X := TopCat.of M) Kᶜ G') (f : G ⟶ G') (a) :
    h.boundaryGerm hG' p (((TopCat.Presheaf.stalkFunctor _ (h.core p.1)).map
      ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (subspaceInclusion (X := TopCat.of M) K)).map
        ((boundaryPart k (X := TopCat.of M) K).map f)).hom).hom a) =
      ((TopCat.Presheaf.stalkFunctor _ (h.boundaryTorus p)).map
        ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (subspaceInclusion (X := TopCat.of M) Kᶜ)).map
          f).hom).hom (h.boundaryGerm hG p a) := by
  have h₁ := (h.isCollar_annuli.isOuterGerm_outerGerm hG.2 hG.2.transport
    (bijective_boundaryTrace hG.1) p.2 ⟨1, by norm_num⟩ (h.core p.1)).naturality
    (h.isCollar_annuli.isOuterGerm_outerGerm hG'.2 hG'.2.transport
      (bijective_boundaryTrace hG'.1) p.2 ⟨1, by norm_num⟩ (h.core p.1))
    h.isCollar_annuli (bijective_boundaryTrace hG.1 _).2 hG.2 (boundaryTrace_naturality f) a
  exact (congrArg _ h₁).trans (hG.2.transport.map_stalkMap hG'.2.transport hG.2 _ _ _)

end

/-- **The boundary part is the part of the monodromy that the meridian fixes.** The knot acts on it
by each of its parallels, for instance by the longitude. -/
theorem nonempty_boundaryPart_iso [LocallyPathConnectedSpace ↥Kᶜ]
    (hQ : ∀ G : (stratumSheaves k (X := TopCat.of M) Kᶜ).FullSubcategory,
      stratumSheaves k K ((boundaryPart k (X := TopCat.of M) K).obj G.obj)) (p : Circle × Circle)
    {l : FundamentalGroup ↥Kᶜ (h.boundaryTorus p)} (hl : Commute (h.meridian p) l)
    (hl' : ∃ n : ℤ, h.parallel p * h.meridian p ^ n = l) :
    Nonempty (ObjectProperty.lift _ ((stratumSheaves k (X := TopCat.of M) Kᶜ).ι ⋙
        boundaryPart k (X := TopCat.of M) K) hQ ⋙ h.coreMonodromy k p.1 ≅
      stratumMonodromy k (h.boundaryTorus p) ⋙ fixedPart k hl) := by
  obtain ⟨n, hn⟩ := hl'
  refine ⟨NatIso.ofComponents (fun G => Rep.mkIso (.mk (LinearEquiv.ofBijective
    ((h.boundaryGerm G.property p).codRestrict _ fun a =>
      (h.mem_range_boundaryGerm_iff G.property p).1 ⟨a, rfl⟩) ⟨fun a b e =>
        h.injective_boundaryGerm G.property p (congrArg Subtype.val e), fun a => ?_⟩) fun m => ?_))
    fun {G G'} f => Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun a =>
      Subtype.ext ?_))⟩
  · obtain ⟨b, hb⟩ := (h.mem_range_boundaryGerm_iff G.property p).2 a.2
    exact ⟨b, Subtype.ext hb⟩
  · refine LinearMap.ext fun a => Subtype.ext ?_
    let T := G.property.2.transport
    refine (Representation.apply_zpow_eq_apply_zpow
      (ρ := (hQ G).2.transport.monodromy (h.core p.1)) (σ := T.monodromy (h.boundaryTorus p))
      (E := h.boundaryGerm G.property p) (g := FundamentalGroup.fromPath (.mk (h.coreLoop p.1)))
      (g' := l) (fun v => ?_) m.toAdd a).symm
    have hv := (T.monodromy (h.boundaryTorus p)).apply_zpow_eq_self
      ((h.mem_range_boundaryGerm_iff G.property p).1 ⟨v, rfl⟩) n
    rw [← hn, map_mul, Module.End.mul_apply, hv]
    exact h.monodromy_parallel_boundaryGerm G.property p (hQ G).2.transport v
  · exact h.boundaryGerm_naturality G.property p G'.property f.hom a

/-- The longitude is a parallel. -/
theorem exists_parallel_mul_eq_longitude {p : Circle × Circle}
    (hμ : Subgroup.zpowers (h.meridian p) ⊔ commutator _ = ⊤)
    (hμ₀ : ∀ n : ℤ, h.meridian p ^ n ∈ commutator _ → n = 0) :
    ∃ n : ℤ, h.parallel p * h.meridian p ^ n = h.longitude p := by
  obtain ⟨_, ⟨a, rfl⟩, c, hc, e⟩ := Subgroup.mem_sup_of_normal_right.1
    (hμ.symm ▸ Subgroup.mem_top (h.parallel p))
  have hc' : Abelianization.of c = 1 := by rwa [← MonoidHom.mem_ker, Abelianization.ker_of]
  have h₁ (n : ℤ) : Abelianization.of (h.parallel p * h.meridian p ^ n) = 1 ↔ a + n = 0 := by
    have h₂ : Abelianization.of (h.parallel p * h.meridian p ^ n) =
        Abelianization.of (h.meridian p ^ (a + n)) := by
      rw [← e, map_mul, map_mul, hc', mul_one, zpow_add, map_mul]
    rw [h₂, ← MonoidHom.mem_ker, Abelianization.ker_of]
    exact ⟨hμ₀ _, fun h₀ => by rw [h₀, zpow_zero]; exact one_mem _⟩
  have hn : ∃! n : ℤ, Abelianization.of (h.parallel p * h.meridian p ^ n) = 1 :=
    ⟨-a, (h₁ _).2 (by simp), fun n hn => eq_neg_of_add_eq_zero_right ((h₁ n).1 hn)⟩
  exact ⟨Classical.choose hn.exists, by rw [longitude, dif_pos hn]⟩

/-- **Sheaves on the complement of a knot and on the knot.** The boundary part leads from the
representations of the knot group to the representations of `ℤ` on the invariants of the meridian,
on which the generator acts by the longitude. -/
theorem exists_boundaryPart_iso [LocallyPathConnectedSpace ↥Kᶜ] [T2Space M] (p : Circle × Circle)
    {l : FundamentalGroup ↥Kᶜ (h.boundaryTorus p)} (hl : Commute (h.meridian p) l)
    (hl' : ∃ n : ℤ, h.parallel p * h.meridian p ^ n = l) :
    ∃ (hQ : ∀ G : (stratumSheaves k (X := TopCat.of M) Kᶜ).FullSubcategory,
        stratumSheaves k K ((boundaryPart k (X := TopCat.of M) K).obj G.obj))
      (A : (stratumSheaves k (X := TopCat.of M) K).FullSubcategory ≌ Rep.{0} k (Multiplicative ℤ)),
      Nonempty (ObjectProperty.lift _ ((stratumSheaves k (X := TopCat.of M) Kᶜ).ι ⋙
          boundaryPart k (X := TopCat.of M) K) hQ ⋙ A.functor ≅
        stratumMonodromy k (h.boundaryTorus p) ⋙ fixedPart k hl) :=
  have := h.isEquivalence_coreMonodromy k p.1
  ⟨fun G => h.stratumSheaves_boundaryPart G.property, (h.coreMonodromy k p.1).asEquivalence,
    h.nonempty_boundaryPart_iso _ p hl hl'⟩

end Knot.IsTube
