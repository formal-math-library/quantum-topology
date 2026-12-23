import Canon.Lemmas.FurtherTheory.StolzTeichner.BordismOver
import Canon.Lemmas.FurtherTheory.StolzTeichner.CollarPullback
import Canon.Lemmas.FurtherTheory.StolzTeichner.MapGroupoid

/-!
# Pullbacks of bordisms

Bordisms and their maps are fibred over the supermanifolds of parameters: a bordism over `S` has a
pullback along every morphism to `S`.  The fibrewise invertible maps are those that make their
source a pullback of their target.

## Main definitions

* `FurtherTheory.Bordism.IsPullback h₀ h₁ φ`: the isometry `φ` is the projection of a pullback of
  bordisms.

## Main results

* `FurtherTheory.Bordism.exists_pullback`: a bordism over `S` has a pullback along every morphism
  to `S`.
* `FurtherTheory.Collar.Map.isFibrewise_iff_existsUnique`,
  `FurtherTheory.Bordism.Map.isFibrewise_iff_cartesian`: a map of collars or of bordisms is
  fibrewise invertible if and only if it is cartesian.
* `FurtherTheory.Bordism.Over.Map.existsUnique_cartesianFactor`: all maps of bordisms over a
  manifold are cartesian.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

open CSManifold

variable {S S' S'' : CSManifold.{0}} {f : Hom S' S} {g : Hom S'' S'}

namespace Bordism

variable {Y₀'' Y₁'' : Collar S''} {Y₀' Y₁' : Collar S'} {Y₀ Y₁ : Collar S}
  {B'' : Bordism Y₀'' Y₁''} {B' : Bordism Y₀' Y₁'} {B : Bordism Y₀ Y₁}
  {φ₀ : EuclideanFamily.Isometry f Y₀'.toEuclideanFamily Y₀.toEuclideanFamily}
  {φ₁ : EuclideanFamily.Isometry f Y₁'.toEuclideanFamily Y₁.toEuclideanFamily}

/-- The isometry `φ`, with the isometries `φ₀` and `φ₁` of the collars, makes the bordism `B'` a
pullback of `B`: so it does with the surfaces, `φ₀` and `φ₁` do so with the collars, and the core of
`B'` is the preimage of that of `B`. -/
structure IsPullback (h₀ : Collar.IsPullback φ₀) (h₁ : Collar.IsPullback φ₁)
    (φ : EuclideanFamily.Isometry f B'.surface B.surface) : Prop extends φ.IsPullback where
  preimage_core : φ.map ⁻¹' B.core = B'.core
  incoming_comp : B.incoming.comp h₀.toMap.germ =
    (Germ.ofHom φ.map preimage_core.superset).comp B'.incoming
  outgoing_comp : B.outgoing.comp h₁.toMap.germ =
    (Germ.ofHom φ.map preimage_core.superset).comp B'.outgoing

theorem exists_isPullback (h₀ : Collar.IsPullback φ₀) (h₁ : Collar.IsPullback φ₁)
    (B : Bordism Y₀ Y₁) : ∃ (B' : Bordism Y₀' Y₁')
      (φ : EuclideanFamily.Isometry f B'.surface B.surface), IsPullback h₀ h₁ φ := by
  obtain ⟨F, φ, h⟩ := B.surface.exists_pullback f
  obtain ⟨s, hs, hsd, hsi, hsj⟩ := h₀.exists_isometry h B.isIsometry_source
  obtain ⟨t, ht, htd, hti, htj⟩ := h₁.exists_isometry h B.isIsometry_target
  have hsc := h₀.preimage_core.superset.trans (preimage_mono B.core_subset_source)
  have htc := h₁.preimage_core.superset.trans (preimage_mono B.core_subset_target)
  have hsp : s.image Y₀'.plus = φ.map ⁻¹' B.source.image Y₀.plus := h₀.preimage_plus ▸ hsi _
  have htp : t.image Y₁'.plus = φ.map ⁻¹' B.target.image Y₁.plus := h₁.preimage_plus ▸ hti _
  have htm : t.image Y₁'.minus = φ.map ⁻¹' B.target.image Y₁.minus := h₁.preimage_minus ▸ hti _
  have htm' : t.image (Y₁'.minus ∪ range Y₁'.incl) =
      φ.map ⁻¹' B.target.image (Y₁.minus ∪ range Y₁.incl) := by
    rw [← h₁.preimage_minus, ← h₁.preimage_core, ← preimage_union, hti]
  have hr : φ.map ⁻¹' B.core = remainder s t := by
    rw [remainder, hsp, htm, ← preimage_union, ← preimage_compl]
    rfl
  refine ⟨{
    surface := F
    source := s
    target := t
    isIsometry_source := hs
    isIsometry_target := ht
    core_subset_source := (hsd _ hsc).1
    core_subset_target := (htd _ htc).1
    injOn_source := h₀.preimage_plus ▸ hsj _ B.injOn_source
    injOn_target := h₁.preimage_plus ▸ htj _ B.injOn_target
    disjoint_source := by
      rw [hsp, htm']
      exact B.disjoint_source.preimage _
    disjoint_target := by
      rw [htp, htm']
      exact B.disjoint_target.preimage _
    isProperMap_core := hr ▸ h.isProductOn.isProperMap_preimage B.isProperMap_core
    isThickening := fun V₀' V₁' hV₀' hV₁' z hz => ?_ }, φ, h, hr, Quot.sound (hsd _ hsc).2.symm,
      Quot.sound (htd _ htc).2.symm⟩
  obtain ⟨V₀, N₀, hV₀, hN₀, hVN₀⟩ := h₀.isProductOn.exists_opens Y₀.isProperMap_range
    (h₀.preimage_core.subset.trans hV₀') (F.proj z)
  obtain ⟨V₁, N₁, hV₁, hN₁, hVN₁⟩ := h₁.isProductOn.exists_opens Y₁.isProperMap_range
    (h₁.preimage_core.subset.trans hV₁') (F.proj z)
  refine mem_interior.2 ⟨φ.map ⁻¹' interior _ ∩ F.proj ⁻¹' (N₀ ⊓ N₁ : Opens S'.space), ?_,
    (isOpen_interior.preimage φ.map.toContinuousMap.continuous).inter
      ((N₀ ⊓ N₁).2.preimage F.proj.toContinuousMap.continuous),
    B.isThickening V₀ V₁ hV₀ hV₁ (hr.superset hz), hN₀, hN₁⟩
  rintro w ⟨hw, hwN₀, hwN₁⟩
  rcases interior_subset hw with (hw | hw) | hw
  · exact .inl (.inl (hr.subset hw))
  · obtain ⟨x, hx, rfl⟩ := (hsi _).superset hw
    exact .inl (.inr ⟨x, ⟨hVN₀ ⟨hx.1, (hs.proj_apply x ▸ hwN₀ : Y₀'.proj x.1 ∈ N₀)⟩,
      h₀.preimage_plus.subset hx.2⟩, rfl⟩)
  · obtain ⟨x, hx, rfl⟩ := (hti _).superset hw
    exact .inr ⟨x, ⟨hVN₁ ⟨hx.1, (ht.proj_apply x ▸ hwN₁ : Y₁'.proj x.1 ∈ N₁)⟩,
      h₁.preimage_minus.subset hx.2⟩, rfl⟩

namespace IsPullback

variable {h₀ : Collar.IsPullback φ₀} {h₁ : Collar.IsPullback φ₁}
  {φ : EuclideanFamily.Isometry f B'.surface B.surface}

/-- The projection of a pullback, as a map of bordisms. -/
def toMap (h : IsPullback h₀ h₁ φ) : Map f B' B where
  onSurface := .ofHom φ.map h.preimage_core.superset
  isIsometric := ⟨_, rfl, φ.isIsometry⟩
  onSource := h₀.toMap
  onTarget := h₁.toMap
  incoming_comp := h.incoming_comp
  outgoing_comp := h.outgoing_comp

theorem isFibrewise_toMap (h : IsPullback h₀ h₁ φ) : h.toMap.IsFibrewise :=
  ⟨h₀.isFibrewise h₀.preimage_core, h₁.isFibrewise h₁.preimage_core, h.isFibrewise h.preimage_core⟩

/-- A map over a composite of morphisms factors uniquely through the pullback. -/
theorem existsUnique_comp_eq (h : IsPullback h₀ h₁ φ) (ψ : Map (f.comp g) B'' B) :
    ∃! χ : Map g B'' B', h.toMap.comp χ = ψ := by
  obtain ⟨χ, hχ, e⟩ := (h.existsUnique_germ h.preimage_core ψ.isIsometric).exists
  obtain ⟨χ₀, e₀, -⟩ := h₀.existsUnique_comp_eq ψ.onSource
  obtain ⟨χ₁, e₁, -⟩ := h₁.existsUnique_comp_eq ψ.onTarget
  have key {Z'' : Collar S''} {Z' : Collar S'} {Z : Collar S} {p : Collar.Map f Z' Z}
      {c : Collar.Map g Z'' Z'} {q : Collar.Map (f.comp g) Z'' Z} (hc : p.comp c = q)
      {i'' : Germ (range Z''.incl) B''.core} {i' : Germ (range Z'.incl) B'.core}
      {i : Germ (range Z.incl) B.core}
      (h'' : EuclideanFamily.IsIsometricGerm (.id S'') Z''.toEuclideanFamily B''.surface i'')
      (h' : EuclideanFamily.IsIsometricGerm (.id S') Z'.toEuclideanFamily B'.surface i')
      (hp : i.comp p.germ = h.toMap.onSurface.comp i')
      (hq : i.comp q.germ = ψ.onSurface.comp i'') : i'.comp c.germ = χ.comp i'' := by
    refine h.germ_ext h.preimage_core (h'.comp c.isIsometricGerm) (hχ.comp h'') ?_
    subst hc
    exact (Germ.comp_assoc _ _ _).symm.trans ((congrArg (Germ.comp · c.germ) hp.symm).trans
      ((Germ.comp_assoc _ _ _).trans (hq.trans ((congrArg (Germ.comp · i'') e.symm).trans
        (Germ.comp_assoc _ _ _)))))
  exact existsUnique_of_exists_of_unique ⟨⟨χ, hχ, χ₀, χ₁,
    key e₀ ⟨_, rfl, B''.isIsometry_source⟩ ⟨_, rfl, B'.isIsometry_source⟩ h.incoming_comp
      ψ.incoming_comp,
    key e₁ ⟨_, rfl, B''.isIsometry_target⟩ ⟨_, rfl, B'.isIsometry_target⟩ h.outgoing_comp
      ψ.outgoing_comp⟩, Map.ext e e₀ e₁⟩ fun χ χ' e e' => Map.ext_onSurface
        (h.germ_ext h.preimage_core χ.isIsometric χ'.isIsometric
          (congrArg Map.onSurface (e.trans e'.symm)))

end IsPullback

/-- **Bordisms have pullbacks.**  Over each morphism to its parameter space a bordism has a
fibrewise invertible map through which every other one factors uniquely. -/
theorem exists_pullback (f : Hom S' S) (B : Bordism Y₀ Y₁) :
    ∃ (Y₀' Y₁' : Collar S') (B' : Bordism Y₀' Y₁') (φ : Map f B' B), φ.IsFibrewise ∧
      ∀ (S'' : CSManifold.{0}) (g : Hom S'' S') (Y₀'' Y₁'' : Collar S'') (B'' : Bordism Y₀'' Y₁'')
        (ψ : Map (f.comp g) B'' B), ∃! χ : Map g B'' B', φ.comp χ = ψ :=
  let ⟨Y₀', _, h₀⟩ := Y₀.exists_isPullback f
  let ⟨Y₁', _, h₁⟩ := Y₁.exists_isPullback f
  let ⟨B', _, h⟩ := B.exists_isPullback h₀ h₁
  ⟨Y₀', Y₁', B', h.toMap, h.isFibrewise_toMap, fun _ _ _ _ _ ψ => h.existsUnique_comp_eq ψ⟩

end Bordism

/-- If the germ `ψ` and its composite with `φ` are fibrewise invertible on the points, then so is
`φ`. -/
theorem CSManifold.Germ.IsFibrewise.of_comp {L M N : CSManifold.{0}} {A : Set L.space}
    {B : Set M.space} {C : Set N.space} {p'' : Hom L S''} {p' : Hom M S'} {p : Hom N S}
    {f : Hom S' S} {g : Hom S'' S'} {ψ : Germ B C} {φ : Germ A B} (hψ : ψ.IsFibrewise p' p f)
    (h : (ψ.comp φ).IsFibrewise p'' p (f.comp g)) (hφ : ∀ x, p' (φ.toFun x) = g (p'' x)) :
    φ.IsFibrewise p'' p' g := fun s => by
  have e : (ψ.comp φ).toFun = ψ.toFun ∘ φ.toFun := funext (Germ.toFun_comp ψ φ)
  have hm : MapsTo φ.toFun {x | p'' x = s} {y | p' y = g s} := fun x hx =>
    (hφ x).trans (congrArg g hx)
  have h := h s
  rw [e] at h
  refine ⟨hm, h.injOn.of_comp, fun y hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := h.surjOn ((hψ (g s)).mapsTo hy)
  exact ⟨x, hx, (hψ (g s)).injOn (hm hx) hy hxy⟩

namespace Collar

variable {Y' : Collar S'} {Y : Collar S}

theorem Map.comp_assoc {S₁ S₂ : CSManifold.{0}} {g : Hom S₁ S'} {k : Hom S₂ S₁} {Z : Collar S₁}
    {W : Collar S₂} (φ : Map f Y' Y) (ψ : Map g Z Y') (χ : Map k W Z) :
    (φ.comp ψ).comp χ = φ.comp (ψ.comp χ) :=
  Map.ext (Germ.comp_assoc _ _ _)

theorem Map.comp_id (φ : Map f Y' Y) : φ.comp (.id Y') = φ :=
  Map.ext (Germ.comp_id _)

theorem Map.id_comp (φ : Map f Y' Y) : (Map.id Y).comp φ = φ :=
  Map.ext (Germ.id_comp _)

/-- **The fibrewise invertible maps of collars are the cartesian ones**: a map over `f` is fibrewise
invertible if and only if every map over a composite of `f` with another morphism factors through it
by exactly one map over this morphism. -/
theorem Map.isFibrewise_iff_existsUnique (φ : Map f Y' Y) : φ.IsFibrewise ↔
    ∀ (S'' : CSManifold.{0}) (g : Hom S'' S') (Y'' : Collar S'') (ψ : Map (f.comp g) Y'' Y),
      ∃! χ : Map g Y'' Y', φ.comp χ = ψ := by
  obtain ⟨P, π, hπ, h⟩ := Y.exists_pullback f
  obtain ⟨α, hα, -⟩ := h _ (.id S') Y' φ
  refine ⟨fun hφ S'' g Y'' ψ => ?_, fun hφ => ?_⟩
  · have hφ : (π.comp α).IsFibrewise := (congrArg Map.IsFibrewise hα).mpr hφ
    obtain ⟨β, hαβ, hβα⟩ := α.exists_inverse
      ((Germ.isFibrewise_iff α.proj_toFun).1 (hπ.of_comp hφ α.proj_toFun))
    obtain ⟨χ, hχ, hu⟩ := h _ g Y'' ψ
    have e : φ.comp β = π := (congrArg (Map.comp · β) hα.symm).trans
      ((π.comp_assoc α β).trans ((congrArg π.comp hαβ).trans π.comp_id))
    refine ⟨β.comp χ, (φ.comp_assoc β χ).symm.trans ((congrArg (Map.comp · χ) e).trans hχ),
      fun χ' hχ' => ?_⟩
    rw [← hu (α.comp χ') ((π.comp_assoc α χ').symm.trans ((congrArg (Map.comp · χ') hα).trans hχ'))]
    exact (χ'.id_comp.symm.trans (congrArg (Map.comp · χ') hβα.symm)).trans (β.comp_assoc α χ')
  · obtain ⟨β, hβ, -⟩ := hφ _ (.id S') P π
    have hαβ : α.comp β = .id P := (h _ (.id S') P π).unique ((π.comp_assoc α β).symm.trans
      ((congrArg (Map.comp · β) hα).trans hβ)) π.comp_id
    have hβα : β.comp α = .id Y' := (hφ _ (.id S') Y' φ).unique ((φ.comp_assoc β α).symm.trans
      ((congrArg (Map.comp · α) hβ).trans hα)) φ.comp_id
    exact (congrArg Map.IsFibrewise hα).mp (hπ.comp ((Germ.isFibrewise_iff α.proj_toFun).2
      (Germ.bijective_of_comp_eq_id (congrArg Map.germ hαβ) (congrArg Map.germ hβα))))

end Collar

namespace Bordism

variable {Y₀' Y₁' : Collar S'} {Y₀ Y₁ : Collar S} {B' : Bordism Y₀' Y₁'} {B : Bordism Y₀ Y₁}

theorem Map.comp_assoc {S₁ S₂ : CSManifold.{0}} {g : Hom S₁ S'} {k : Hom S₂ S₁} {Z₀ Z₁ : Collar S₁}
    {W₀ W₁ : Collar S₂} {C : Bordism Z₀ Z₁} {D : Bordism W₀ W₁} (φ : Map f B' B) (ψ : Map g C B')
    (χ : Map k D C) : (φ.comp ψ).comp χ = φ.comp (ψ.comp χ) :=
  Map.ext_onSurface (Germ.comp_assoc _ _ _)

theorem Map.comp_id (φ : Map f B' B) : φ.comp (.id B') = φ :=
  Map.ext_onSurface (Germ.comp_id _)

theorem Map.id_comp (φ : Map f B' B) : (Map.id B).comp φ = φ :=
  Map.ext_onSurface (Germ.id_comp _)

/-- **The fibrewise invertible maps of bordisms are the cartesian ones**: a map over `f` is
fibrewise invertible if and only if every map over a composite of `f` with another morphism factors
through it by exactly one map over this morphism. -/
theorem Map.isFibrewise_iff_cartesian (φ : Map f B' B) : φ.IsFibrewise ↔
    ∀ (S'' : CSManifold.{0}) (g : Hom S'' S') (Y₀'' Y₁'' : Collar S'') (B'' : Bordism Y₀'' Y₁'')
      (ψ : Map (f.comp g) B'' B), ∃! χ : Map g B'' B', φ.comp χ = ψ := by
  obtain ⟨_, _, P, π, hπ, h⟩ := B.exists_pullback f
  obtain ⟨α, hα, -⟩ := h _ (.id S') _ _ B' φ
  refine ⟨fun hφ S'' g _ _ B'' ψ => ?_, fun hφ => ?_⟩
  · have hφ : (π.comp α).IsFibrewise := (congrArg Map.IsFibrewise hα).mpr hφ
    obtain ⟨β, -, hαβ, hβα⟩ := α.exists_inverse ⟨hπ.1.of_comp hφ.1 α.onSource.proj_toFun,
      hπ.2.1.of_comp hφ.2.1 α.onTarget.proj_toFun, hπ.2.2.of_comp hφ.2.2 α.isIsometric.proj_toFun⟩
    obtain ⟨χ, hχ, hu⟩ := h _ g _ _ B'' ψ
    have e : φ.comp β = π := (congrArg (Map.comp · β) hα.symm).trans
      ((π.comp_assoc α β).trans ((congrArg π.comp hαβ).trans π.comp_id))
    refine ⟨β.comp χ, (φ.comp_assoc β χ).symm.trans ((congrArg (Map.comp · χ) e).trans hχ),
      fun χ' hχ' => ?_⟩
    rw [← hu (α.comp χ') ((π.comp_assoc α χ').symm.trans ((congrArg (Map.comp · χ') hα).trans hχ'))]
    exact (χ'.id_comp.symm.trans (congrArg (Map.comp · χ') hβα.symm)).trans (β.comp_assoc α χ')
  · obtain ⟨β, hβ, -⟩ := hφ _ (.id S') _ _ P π
    have hαβ : α.comp β = .id P := (h _ (.id S') _ _ P π).unique ((π.comp_assoc α β).symm.trans
      ((congrArg (Map.comp · β) hα).trans hβ)) π.comp_id
    have hβα : β.comp α = .id B' := (hφ _ (.id S') _ _ B' φ).unique ((φ.comp_assoc β α).symm.trans
      ((congrArg (Map.comp · α) hβ).trans hα)) φ.comp_id
    have hb {Z Z' : Collar S'} {a : Collar.Map (.id S') Z Z'} {b : Collar.Map (.id S') Z' Z}
        (h : a.comp b = .id Z') (h' : b.comp a = .id Z) : Function.Bijective a.germ.toFun :=
      Germ.bijective_of_comp_eq_id (congrArg Collar.Map.germ h) (congrArg Collar.Map.germ h')
    have h := α.isFibrewise_iff.2 ⟨hb (congrArg Map.onSource hαβ) (congrArg Map.onSource hβα),
      hb (congrArg Map.onTarget hαβ) (congrArg Map.onTarget hβα),
      Germ.bijective_of_comp_eq_id (congrArg Map.onSurface hαβ) (congrArg Map.onSurface hβα)⟩
    exact (congrArg Map.IsFibrewise hα).mp
      ⟨hπ.1.comp h.1, hπ.2.1.comp h.2.1, hπ.2.2.comp h.2.2⟩

end Bordism

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]

namespace Bordism.Over

variable {A₀'' A₁'' : Collar.Over I X S''} {A₀' A₁' : Collar.Over I X S'}
  {A₀ A₁ : Collar.Over I X S} {B'' : Over A₀'' A₁''} {B' : Over A₀' A₁'} {B : Over A₀ A₁}

/-- Bordisms over a manifold have pullbacks along all morphisms of parameter spaces. -/
theorem exists_map (f : Hom S' S) (B : Over A₀ A₁) :
    ∃ (A₀' A₁' : Collar.Over I X S') (B' : Over A₀' A₁'), Nonempty (Map f B' B) := by
  obtain ⟨Y₀', φ₀, h₀⟩ := A₀.1.exists_isPullback f
  obtain ⟨Y₁', φ₁, h₁⟩ := A₁.1.exists_isPullback f
  obtain ⟨B', φ, h⟩ := B.toBordism.exists_isPullback h₀ h₁
  have hB : h.toMap.onSurface.IsOver (B.toTarget.comp φ.map) B.toTarget := Germ.isOver_ofHom rfl _
  exact ⟨⟨Y₀', A₀.2.comp φ₀.map⟩, ⟨Y₁', A₁.2.comp φ₁.map⟩, ⟨B', B.toTarget.comp φ.map,
    .of_comp (h.incoming_comp ▸ B.isOver_incoming.comp (Germ.isOver_ofHom rfl _)) hB,
    .of_comp (h.outgoing_comp ▸ B.isOver_outgoing.comp (Germ.isOver_ofHom rfl _)) hB⟩,
      ⟨h.toMap, h.isFibrewise_toMap, hB⟩⟩

/-- **A map of bordisms over a manifold makes its source a pullback of its target**: every map over
a composite of morphisms factors uniquely through it. -/
theorem Map.existsUnique_cartesianFactor (φ : Map f B' B) (ψ : Map (f.comp g) B'' B) :
    ∃! χ : Map g B'' B', φ.comp χ = ψ := by
  obtain ⟨χ, e, hχ⟩ := φ.toMap.isFibrewise_iff_cartesian.1 φ.isFibrewise _ g _ _ _ ψ.toMap
  have h : (φ.toMap.comp χ).IsFibrewise := e ▸ ψ.isFibrewise
  have h' : (φ.toMap.comp χ).onSurface.IsOver B''.toTarget B.toTarget := e ▸ ψ.isOver
  exact ⟨⟨χ, ⟨φ.isFibrewise.1.of_comp h.1 χ.onSource.isIsometricGerm.proj_toFun,
    φ.isFibrewise.2.1.of_comp h.2.1 χ.onTarget.isIsometricGerm.proj_toFun,
    φ.isFibrewise.2.2.of_comp h.2.2 χ.isIsometric.proj_toFun⟩, .of_comp h' φ.isOver⟩,
      toMap_injective e, fun χ' e => toMap_injective (hχ _ (congrArg toMap e))⟩

end Bordism.Over

end

end FurtherTheory

end
