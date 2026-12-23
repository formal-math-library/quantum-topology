import Canon.Lemmas.FoundationalLemmas.OmegaReplacement.WeakEquivalence
import Canon.Lemmas.StableHomotopy.ActMap

/-!
# The Ω-spectrum replacement of a naive equivariant spectrum

An action of a topological group on a spectrum passes to the replacement, with no hypothesis on
the group, and the map to the replacement is an equivariant Borel weak equivalence.  Since the
replacement is an Ω-spectrum, this is the spectrum `LX` of which Freed–Hopkins take the
pre-homotopy fixed points to form the homotopy fixed points.

## Main definitions and results

* `equivariantReplacement G`: the functor `X ↦ LX` on naive `G`-spectra.
* `equivariantReplacementUnit G`: the natural map `X → LX`.
* `borelWeakEquivalences_toEquivariantReplacement`: it is a Borel weak equivalence.
-/

universe u

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace FoundationalLemmas.OmegaReplacement

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The action of the group on a telescope is continuous. -/
theorem continuous_map_actMap (X : GSpectrum.{u} G) (n : ℕ) :
    Continuous fun q : G × Telescope X.toSequentialSpectrum n =>
      Telescope.map (X.actMap q.1) q.2 := by
  refine Telescope.continuous_iff.2
    ⟨(show Continuous fun q : G × Telescope X.toSequentialSpectrum n => q.2.height from
      Telescope.continuous_height.comp continuous_snd), fun k => ?_⟩
  let U := {q : G × Telescope X.toSequentialSpectrum n // q.2.height < k + 1}
  exact (continuous_iterMap_family X.actMap X.continuous_act k n).comp
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (Telescope.continuous_pt_comp (g := fun q : U => q.1.2)
        (continuous_snd.comp continuous_subtype_val) k fun q => q.2))

/-- The replacement of a naive `G`-spectrum, with the action of `G` on every stage. -/
def equivariantReplacementObj (X : GSpectrum.{u} G) : GSpectrum.{u} G where
  toSequentialSpectrum := replacementObj X.toSequentialSpectrum
  act n g := Telescope.map (X.actMap g) (n := n)
  act_one n p := by
    have h : X.actMap 1 = 𝟙 X.toSequentialSpectrum :=
      SequentialSpectrum.hom_ext fun n x => X.act_one n x
    refine Telescope.ext_of rfl fun k _ _ => ?_
    change iterMap (X.actMap 1) k n _ = _
    rw [h]
    exact iterMap_id k n _
  act_mul n g g' p := by
    have h : X.actMap (g * g') = X.actMap g' ≫ X.actMap g :=
      SequentialSpectrum.hom_ext fun n x => X.act_mul n g g' x
    refine Telescope.ext_of rfl fun k _ _ => ?_
    change iterMap (X.actMap (g * g')) k n _ = _
    rw [h]
    exact iterMap_comp _ _ k n _
  continuous_act := continuous_map_actMap X
  act_base n g := Telescope.map_base (X.actMap g)
  act_structMap n g t p := map_step (X.actMap g) t p

/-- The map to the replacement of a naive `G`-spectrum is equivariant. -/
def toEquivariantReplacement (X : GSpectrum.{u} G) : X ⟶ equivariantReplacementObj X :=
  ⟨toReplacement X.toSequentialSpectrum, fun n g x =>
    Telescope.ext_of rfl fun k _ _ => (iterMap_bondFromZero (X.actMap g) n x k).symm⟩

/-- The map of replacements of an equivariant map is equivariant. -/
def equivariantReplacementMap {X Y : GSpectrum.{u} G} (f : X ⟶ Y) :
    equivariantReplacementObj X ⟶ equivariantReplacementObj Y :=
  ⟨replacementMap f.hom, fun n g p => by
    have h : X.actMap g ≫ f.hom = f.hom ≫ Y.actMap g :=
      SequentialSpectrum.hom_ext fun n x => f.hom_act n g x
    refine Telescope.ext_of rfl fun k _ _ => ?_
    exact ((iterMap_comp _ _ k n _).symm.trans (by rw [h])).trans (iterMap_comp _ _ k n _)⟩

variable (G)

/-- The replacement functor on naive `G`-spectra. -/
def equivariantReplacement : GSpectrum.{u} G ⥤ GSpectrum.{u} G where
  obj := equivariantReplacementObj
  map := equivariantReplacementMap
  map_id _ := GSpectrum.hom_ext (replacement.map_id _)
  map_comp f g := GSpectrum.hom_ext (replacement.map_comp f.hom g.hom)

/-- The natural map `X → LX` of naive `G`-spectra. -/
def equivariantReplacementUnit : 𝟭 (GSpectrum.{u} G) ⟶ equivariantReplacement G where
  app := toEquivariantReplacement
  naturality _ _ f := GSpectrum.hom_ext (replacementUnit.naturality f.hom)

variable {G}

/-- The map to the replacement of a naive `G`-spectrum is a Borel weak equivalence. -/
theorem borelWeakEquivalences_toEquivariantReplacement (X : GSpectrum.{u} G) :
    GSpectrum.borelWeakEquivalences G (toEquivariantReplacement X) :=
  weakEquivalences_toReplacement X.toSequentialSpectrum

/-- The replacement of naive `G`-spectra preserves Borel weak equivalences. -/
theorem borelWeakEquivalences_equivariantReplacementMap {X Y : GSpectrum.{u} G} {f : X ⟶ Y}
    (hf : GSpectrum.borelWeakEquivalences G f) :
    GSpectrum.borelWeakEquivalences G (equivariantReplacementMap f) :=
  weakEquivalences_replacementMap hf

end FoundationalLemmas.OmegaReplacement

end
