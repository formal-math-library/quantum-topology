/-
The bundles of the ends of a bundled cobordism.
-/
import Canon.AlgebraicTopology.InstantonFloer.Functor
import Canon.Lemmas.SymmetryType.OrthogonalGroup
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# The end bundles of a bundled cobordism

For a bundled cobordism `c` from `(Y₁, P₁)` to `(Y₀, P₀)` the map `c.Φ` identifies the bundles
of the two ends with the restriction of the bundle of `c` to the boundary.

* `InstantonFloer.BundledCobordism.injective_Φ`: `c.Φ` is injective.
* `InstantonFloer.BundledCobordism.Φ_inl_ne_Φ_inr`: the two end bundles have disjoint images.
* `InstantonFloer.BundledCobordism.range_Φ`: the image of `c.Φ` is the part of the bundle of `c`
  over the boundary.
* `InstantonFloer.BundledThreeManifold.not_exists_section`,
  `InstantonFloer.BundledCobordism.not_exists_section`: a non-integral bundle, and the bundle of
  a bundled cobordism, have no continuous section.
-/

open MulOpposite Set
open scoped Manifold

noncomputable section

namespace InstantonFloer

/-- **A non-integral bundle is not trivial**: the bundle of an object of the category of
three-manifolds with non-integral bundles has no continuous section, since it has none over
some component of a surface. -/
theorem BundledThreeManifold.not_exists_section (X : BundledThreeManifold) :
    ¬ ∃ σ : X.Y → X.P.E, Continuous σ ∧ ∀ y, X.P.proj (σ y) = y := by
  rintro ⟨σ, hσ, hproj⟩
  obtain ⟨S, -, hodd⟩ := X.isNonIntegral
  have hempty : {c : ConnectedComponents S |
      ¬ ∃ σ : ConnectedComponents.mk ⁻¹' {c} → X.P.E, Continuous σ ∧
        ∀ x, X.P.proj (σ x) = (x.1 : X.Y)} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun c hc => hc ⟨fun x => σ (x.1 : X.Y),
      hσ.comp (continuous_subtype_val.comp continuous_subtype_val), fun x => hproj _⟩
  rw [hempty, ncard_empty] at hodd
  exact Nat.not_odd_zero hodd

variable {X₁ X₀ : BundledThreeManifold}

/-- The identification of the end bundles with the bundle over the boundary is injective: it
covers the injective identification of the ends, and the action is free. -/
theorem BundledCobordism.injective_Φ (c : BundledCobordism X₁ X₀) : Function.Injective c.Φ := by
  intro q q' h
  have hincl : c.incl (Sum.map X₁.P.proj X₀.P.proj q) =
      c.incl (Sum.map X₁.P.proj X₀.P.proj q') := by
    rw [← c.proj_Φ, ← c.proj_Φ, h]
  have hbase := c.isClosedEmbedding.injective hincl
  rcases q with q | q <;> rcases q' with q' | q'
  · obtain ⟨g, rfl⟩ := X₁.P.exists_smul_eq (Sum.inl_injective hbase)
    have hsmul := c.Φ_smul g (Sum.inl q)
    rw [Sum.map_inl] at hsmul
    rw [hsmul] at h
    rw [c.P.eq_one_of_smul_eq h.symm, op_one, one_smul]
  · exact absurd hbase Sum.inl_ne_inr
  · exact absurd hbase Sum.inr_ne_inl
  · obtain ⟨g, rfl⟩ := X₀.P.exists_smul_eq (Sum.inr_injective hbase)
    have hsmul := c.Φ_smul g (Sum.inr q)
    rw [Sum.map_inr] at hsmul
    rw [hsmul] at h
    rw [c.P.eq_one_of_smul_eq h.symm, op_one, one_smul]

/-- The bundles of the incoming and of the outgoing end have disjoint images in the bundle of a
bundled cobordism. -/
theorem BundledCobordism.Φ_inl_ne_Φ_inr (c : BundledCobordism X₁ X₀) (q₁ : X₁.P.E)
    (q₀ : X₀.P.E) : c.Φ (Sum.inl q₁) ≠ c.Φ (Sum.inr q₀) :=
  fun h => Sum.inl_ne_inr (c.injective_Φ h)

/-- Every point of the disjoint union of the ends is the projection of a point of the disjoint
union of the end bundles. -/
theorem BundledCobordism.exists_map_proj_eq (y : X₁.Y ⊕ X₀.Y) :
    ∃ q : X₁.P.E ⊕ X₀.P.E, Sum.map X₁.P.proj X₀.P.proj q = y := by
  rcases y with y | y
  · obtain ⟨q, hq⟩ := X₁.P.surjective_proj y
    exact ⟨Sum.inl q, by rw [Sum.map_inl, hq]⟩
  · obtain ⟨q, hq⟩ := X₀.P.surjective_proj y
    exact ⟨Sum.inr q, by rw [Sum.map_inr, hq]⟩

/-- **The end bundles are the bundle over the boundary.**  The image of `c.Φ` is the part of
the bundle of `c` that lies over the boundary of the cobordism. -/
theorem BundledCobordism.range_Φ (c : BundledCobordism X₁ X₀) :
    range c.Φ = c.P.proj ⁻¹' (𝓡∂ (3 + 1)).boundary c.W := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    rw [mem_preimage, c.proj_Φ, ← c.range_incl]
    exact mem_range_self _
  · intro hp
    rw [mem_preimage, ← c.range_incl] at hp
    obtain ⟨y, hy⟩ := hp
    obtain ⟨q, hq⟩ := BundledCobordism.exists_map_proj_eq y
    have hfib : c.P.proj (c.Φ q) = c.P.proj p := by rw [c.proj_Φ, hq, hy]
    obtain ⟨g, hg⟩ := c.P.exists_smul_eq hfib
    exact ⟨Sum.map (op g • ·) (op g • ·) q, by rw [c.Φ_smul, hg]⟩

/-- A point of the bundle of a bundled cobordism over a point of the incoming end is the image
under `c.Φ` of exactly one point of the bundle of that end, and this point lies over the given
point of the end. -/
theorem BundledCobordism.existsUnique_Φ_inl_eq (c : BundledCobordism X₁ X₀) {y : X₁.Y}
    {p : c.P.E} (hp : c.P.proj p = c.incl (Sum.inl y)) :
    ∃! q : X₁.P.E, X₁.P.proj q = y ∧ c.Φ (Sum.inl q) = p := by
  obtain ⟨q, hq⟩ := X₁.P.surjective_proj y
  have hfib : c.P.proj (c.Φ (Sum.inl q)) = c.P.proj p := by
    rw [c.proj_Φ, Sum.map_inl, hq, hp]
  obtain ⟨g, hg⟩ := c.P.exists_smul_eq hfib
  refine ⟨op g • q, ⟨by rw [X₁.P.proj_smul, hq], ?_⟩, ?_⟩
  · have hsmul := c.Φ_smul g (Sum.inl q)
    rw [Sum.map_inl] at hsmul
    rw [hsmul, hg]
  · rintro q' ⟨-, hq'⟩
    have hsmul := c.Φ_smul g (Sum.inl q)
    rw [Sum.map_inl] at hsmul
    exact Sum.inl_injective (c.injective_Φ (by rw [hq', hsmul, hg]))

/-- **The bundle of a bundled cobordism is not trivial**: it has no continuous section, since
over the incoming end a section would give a section of the non-integral bundle of that end. -/
theorem BundledCobordism.not_exists_section (c : BundledCobordism X₁ X₀) :
    ¬ ∃ τ : c.W → c.P.E, Continuous τ ∧ ∀ w, c.P.proj (τ w) = w := by
  rintro ⟨τ, hτ, hproj⟩
  have : IsTopologicalGroup SO3 := Matrix.isTopologicalGroup_specialOrthogonalGroup 3
  have hex : ∀ y : X₁.Y, ∃! q : X₁.P.E, X₁.P.proj q = y ∧
      c.Φ (Sum.inl q) = τ (c.incl (Sum.inl y)) := fun y =>
    c.existsUnique_Φ_inl_eq (hproj _)
  choose σ hσ hσuniq using hex
  refine X₁.not_exists_section ⟨σ, ?_, fun y => (hσ y).1⟩
  have hi : Continuous fun y : X₁.Y => c.incl (Sum.inl y) :=
    c.isClosedEmbedding.continuous.comp continuous_inl
  rw [continuous_iff_continuousAt]
  intro y₀
  obtain ⟨e, hy₀, he⟩ := X₁.P.exists_trivialization y₀
  obtain ⟨e', hy₀', he'⟩ := c.P.exists_trivialization (c.incl (Sum.inl y₀))
  -- the local section of the bundle of the end and the rotation that corrects it
  set s : X₁.Y → X₁.P.E := fun y => e.toOpenPartialHomeomorph.symm (y, 1)
  set g : X₁.Y → SO3 := fun y =>
    (e' (c.Φ (Sum.inl (s y)))).2⁻¹ * (e' (τ (c.incl (Sum.inl y)))).2 with hg
  set U : Set X₁.Y := e.baseSet ∩ (fun y : X₁.Y => c.incl (Sum.inl y)) ⁻¹' e'.baseSet
  have hUopen : IsOpen U := e.open_baseSet.inter (e'.open_baseSet.preimage hi)
  have hproj_s : ∀ y ∈ e.baseSet, X₁.P.proj (s y) = y := fun y hy => e.proj_symm_apply' hy
  have hsrc : ∀ y ∈ U, c.Φ (Sum.inl (s y)) ∈ e'.source := fun y hy =>
    e'.mem_source.mpr (by rw [c.proj_Φ, Sum.map_inl, hproj_s y hy.1]; exact hy.2)
  have hsrcτ : ∀ y ∈ U, τ (c.incl (Sum.inl y)) ∈ e'.source := fun y hy =>
    e'.mem_source.mpr (by rw [hproj]; exact hy.2)
  have hσeq : ∀ y ∈ U, σ y = op (g y) • s y := by
    intro y hy
    refine (hσuniq y _ ⟨by rw [X₁.P.proj_smul, hproj_s y hy.1], ?_⟩).symm
    have hsmul := c.Φ_smul (g y) (Sum.inl (s y))
    rw [Sum.map_inl] at hsmul
    rw [hsmul]
    have hsrc' : op (g y) • c.Φ (Sum.inl (s y)) ∈ e'.source :=
      e'.mem_source.mpr (by rw [c.P.proj_smul]; exact e'.mem_source.mp (hsrc y hy))
    refine e'.injOn hsrc' (hsrcτ y hy) ?_
    change e' (op (g y) • c.Φ (Sum.inl (s y))) = e' (τ (c.incl (Sum.inl y)))
    refine Prod.ext ?_ ?_
    · rw [e'.coe_fst hsrc', e'.coe_fst (hsrcτ y hy), c.P.proj_smul, c.proj_Φ, Sum.map_inl,
        hproj_s y hy.1, hproj]
    · rw [he' _ (hsrc y hy), hg, mul_inv_cancel_left]
  have hscont : ContinuousOn s U := by
    refine (e.toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn ?_).mono inter_subset_left
    intro y hy
    exact e.mem_target.mpr hy
  have hgcont : ContinuousOn g U := by
    have hΦs : ContinuousOn (fun y => c.Φ (Sum.inl (s y))) U :=
      (c.continuous_Φ.comp continuous_inl).comp_continuousOn hscont
    have he'cont : ContinuousOn (fun p : c.P.E => e' p) e'.source :=
      e'.toOpenPartialHomeomorph.continuousOn
    have h1 : ContinuousOn (fun y => e' (c.Φ (Sum.inl (s y)))) U :=
      he'cont.comp hΦs fun y hy => hsrc y hy
    have h2 : ContinuousOn (fun y => e' (τ (c.incl (Sum.inl y)))) U :=
      he'cont.comp (hτ.comp hi).continuousOn fun y hy => hsrcτ y hy
    exact (continuous_snd.comp_continuousOn h1).inv.mul (continuous_snd.comp_continuousOn h2)
  have hcont : ContinuousOn (fun y => op (g y) • s y) U :=
    (continuous_op.comp_continuousOn hgcont).smul hscont
  have hy₀U : y₀ ∈ U := ⟨hy₀, hy₀'⟩
  exact ((hcont.congr hσeq).continuousAt (hUopen.mem_nhds hy₀U))

end InstantonFloer
