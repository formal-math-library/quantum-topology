import Canon.Lemmas.GroupHomology.LowDegree
import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Elements of a commutative group act trivially on its homology

Let `G` be a commutative group and `A` a representation of `G`. For `z` in `G` the map
`a ↦ z a` is a morphism of representations `A ⟶ A`, and the map that it induces on the homology
`Hₙ(G, A)` is the identity, in every degree (`groupHomology.map_applyAsHom`).

The proof is by dimension shifting. Every representation `A` is a quotient of the representation
induced from the trivial subgroup by `A`, which has no homology in positive degrees by Shapiro's
lemma (`groupHomology.isZero_inducedCover`). So the connecting homomorphism of the short exact
sequence `0 ⟶ K ⟶ inducedCover A ⟶ A ⟶ 0` embeds `Hₙ₊₁(G, A)` into `Hₙ(G, K)`, and it commutes
with the action of `z`. In degree `0` the homology is the module of coinvariants, on which every
element of `G` acts trivially.

The file also records that the map induced on homology by a morphism of representations is
additive and linear in the morphism (`groupHomology.map_id_sub`,
`groupHomology.map_id_smul_apply`).
-/

open CategoryTheory Limits

namespace groupHomology

universe u

section Linear

variable {k G : Type u} [CommRing k] [Group G]

/-- The chain map of a difference of morphisms of representations is the difference of the
chain maps. -/
theorem chainsMap_id_sub {A B : Rep.{u} k G} (f g : A ⟶ B) :
    chainsMap (MonoidHom.id G) (f - g) =
      chainsMap (MonoidHom.id G) f - chainsMap (MonoidHom.id G) g := by
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext ?_
  rw [chainsMap_id_f_hom_eq_mapRange]
  refine Finsupp.lhom_ext fun x a => ?_
  simp [Rep.sub_hom]

/-- The map on homology of a difference of morphisms of representations is the difference of
the maps. -/
theorem map_id_sub {A B : Rep.{u} k G} (f g : A ⟶ B) (n : ℕ) :
    map (MonoidHom.id G) (f - g) n = map (MonoidHom.id G) f n - map (MonoidHom.id G) g n := by
  change HomologicalComplex.homologyMap _ n = _
  rw [chainsMap_id_sub, HomologicalComplex.homologyMap_sub]
  rfl

/-- The map on homology of a scalar multiple of a morphism of representations is the scalar
multiple of the map. -/
theorem map_id_smul_apply {A B : Rep.{u} k G} (c : k) (f : A ⟶ B) (n : ℕ)
    (x : groupHomology A n) :
    (map (MonoidHom.id G) (c • f) n).hom x = c • (map (MonoidHom.id G) f n).hom x := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (π A n)).1
    (inferInstanceAs (Epi (HomologicalComplex.homologyπ _ _))) x
  have h1 := π_map_apply (MonoidHom.id G) (c • f) n y
  have h2 := π_map_apply (MonoidHom.id G) f n y
  erw [h1, h2]
  rw [← map_smul]
  congr 1
  apply (ModuleCat.mono_iff_injective (HomologicalComplex.iCycles _ n)).1 inferInstance
  have e1 := congr($(HomologicalComplex.cyclesMap_i (chainsMap (MonoidHom.id G) (c • f)) n) y)
  have e2 := congr($(HomologicalComplex.cyclesMap_i (chainsMap (MonoidHom.id G) f) n) y)
  rw [map_smul]
  erw [e1, e2]
  have e3 : ((chainsMap (MonoidHom.id G) (c • f)).f n).hom
      = c • ((chainsMap (MonoidHom.id G) f).f n).hom := by
    rw [chainsMap_id_f_hom_eq_mapRange, chainsMap_id_f_hom_eq_mapRange]
    refine Finsupp.lhom_ext fun x a => ?_
    simp [Rep.smul_hom]
  exact congr($e3 (HomologicalComplex.iCycles (inhomogeneousChains A) n y))

end Linear

variable {k G : Type u} [CommRing k] [CommGroup G]

/-- The representation induced from the trivial subgroup by a representation `A`; it maps onto
`A` and has no homology in positive degrees. -/
noncomputable abbrev inducedCover (A : Rep.{u} k G) : Rep k G :=
  Rep.ind (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype A)

/-- The projection of the induced representation onto `A`. -/
noncomputable def inducedCoverπ (A : Rep.{u} k G) : inducedCover A ⟶ A :=
  (Rep.indResHomEquiv (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype A) A).symm (𝟙 _)

/-- The projection sends the class of `1 ⊗ a` to `a`. -/
theorem inducedCoverπ_mk (A : Rep.{u} k G) (a : A) :
    (inducedCoverπ A).hom (Representation.IndV.mk (⊥ : Subgroup G).subtype _ 1 a) = a := by
  simp [inducedCoverπ, Rep.indResHomEquiv]

/-- The projection of the induced representation onto `A` is an epimorphism. -/
instance (A : Rep.{u} k G) : Epi (inducedCoverπ A) := by
  rw [Rep.epi_iff_surjective]
  exact fun a => ⟨_, inducedCoverπ_mk A a⟩

/-- The representation induced from the trivial subgroup has no homology in positive degrees,
by Shapiro's lemma. -/
theorem isZero_inducedCover (A : Rep.{u} k G) (n : ℕ) :
    IsZero (groupHomology (inducedCover A) (n + 1)) := by
  classical
  exact (isZero_groupHomology_succ_of_subsingleton _ n).of_iso (indIso (⊥ : Subgroup G) _ (n + 1))

/-- The short exact sequence `0 ⟶ K ⟶ inducedCover A ⟶ A ⟶ 0`. -/
noncomputable abbrev inducedCoverShortComplex (A : Rep.{u} k G) : ShortComplex (Rep.{u} k G) :=
  ShortComplex.mk (kernel.ι (inducedCoverπ A)) (inducedCoverπ A) (kernel.condition _)

/-- The sequence `0 ⟶ K ⟶ inducedCover A ⟶ A ⟶ 0` is short exact. -/
theorem inducedCoverShortComplex_shortExact (A : Rep.{u} k G) :
    (inducedCoverShortComplex A).ShortExact where
  exact := ShortComplex.exact_kernel _

/-- The action of an element of a commutative group on the homology of the group, with
coefficients in any representation, is the identity. -/
theorem map_applyAsHom (n : ℕ) (A : Rep.{u} k G) (z : G) :
    map (MonoidHom.id G) (A.applyAsHom z) n = 𝟙 _ := by
  induction n generalizing A with
  | zero =>
    rw [← cancel_epi (H0π A), H0π_comp_map]
    ext x
    exact H0π_ρ_apply A z x
  | succ n ih =>
    have hX := inducedCoverShortComplex_shortExact A
    have hmono : Mono (δ hX (n + 1) n rfl) := mono_δ_of_isZero hX n (isZero_inducedCover A n)
    rw [← cancel_mono (δ hX (n + 1) n rfl)]
    let φ : inducedCoverShortComplex A ⟶ inducedCoverShortComplex A :=
      { τ₁ := Rep.applyAsHom _ z
        τ₂ := Rep.applyAsHom _ z
        τ₃ := Rep.applyAsHom _ z
        comm₁₂ := Rep.applyAsHom_comm _ z
        comm₂₃ := Rep.applyAsHom_comm _ z }
    have nat := HomologicalComplex.HomologySequence.δ_naturality
      ((chainsFunctor k G).mapShortComplex.map φ) (map_chainsFunctor_shortExact hX)
      (map_chainsFunctor_shortExact hX) (n + 1) n rfl
    have ih' := ih (inducedCoverShortComplex A).X₁
    rw [Category.id_comp]
    refine Eq.trans nat.symm ?_
    have e : HomologicalComplex.homologyMap ((chainsFunctor k G).mapShortComplex.map φ).τ₁ n
        = 𝟙 _ := ih'
    rw [e, Category.comp_id]
    rfl

end groupHomology
