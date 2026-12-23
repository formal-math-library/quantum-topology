/-
Maps of shells and of towers on common classes of labelled states.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.MirrorValues
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.Proportional
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TowerClasses

/-!
# Shells and towers on common classes

The homology of a drawn link in a foam theory and the tautological homology of a complex compared
with it both have their classes among those of labelled states.  If a cobordism and a chain map of
the complexes are proportional on labelled states, then on these classes the shells over the
cobordism and the chain map act by multiples of one map.

## Main definitions

* `FoamCat.HasCommonValue`: a cobordism and a chain map are proportional on labelled states.

## Main results

* `FoamCat.HasCommonValue.stack`, `FoamCat.HasCommonValue.of_isotopicB`.
* `FoamCat.HasCommonValue.exists_common_map`: the maps of the classes.
-/

noncomputable section

open CategoryTheory BarNatan
open Canon.LinkHomology KhRTwo
open FoamCat.KirbyColour (IsShellImage)
open Lasagna (IsVerticalLink SphereLink)

namespace FoamCat

variable {k : Type} [Field k] {X Y Z : DrawnLink} {S S' : Knot.LinkCobordism X.link Y.link}
  {L L' L'' : TangleKom k 0} {d d' d'' : ℤ}
  {φ : ∀ i, EmptyChains L i →ₗ[k] Chains k (mirrorDrawn X).diagram}
  {φ' : ∀ i, EmptyChains L' i →ₗ[k] Chains k (mirrorDrawn Y).diagram}
  {φ'' : ∀ i, EmptyChains L'' i →ₗ[k] Chains k (mirrorDrawn Z).diagram}
  (h : IsStateComparison L (mirrorDrawn X).diagram d φ) {G : L.1 ⟶ L'.1}

/-- Complexes are compared with the labelled states of the mirror images of two drawn links.  There
**the cobordism `S` and the chain map `G`** are proportional. -/
def HasCommonValue (S : Knot.LinkCobordism X.link Y.link)
    (h : IsStateComparison L (mirrorDrawn X).diagram d φ)
    (φ' : ∀ i, EmptyChains L' i →ₗ[k] Chains k (mirrorDrawn Y).diagram) (G : L.1 ⟶ L'.1) : Prop :=
  ∃ f, HasMirrorValue S f ∧ AreProportional (extendStates k f) (carryStates h φ' G.f)

variable {h}

/-- So are isotopic cobordisms. -/
theorem HasCommonValue.of_isotopicB (hG : HasCommonValue S h φ' G) (hS : S'.IsotopicB S) :
    HasCommonValue S' h φ' G :=
  hG.imp fun _ hf => ⟨hf.1.of_isotopicB hS, hf.2⟩

/-- **One after the other.** -/
theorem HasCommonValue.stack {h' : IsStateComparison L' (mirrorDrawn Y).diagram d' φ'}
    {T : Knot.LinkCobordism Y.link Z.link} {G' : L'.1 ⟶ L''.1} (hG : HasCommonValue S h φ' G)
    (hG' : HasCommonValue T h' φ'' G')
    (h'' : IsStateComparison L'' (mirrorDrawn Z).diagram d'' φ'') :
    HasCommonValue (S.stack T) h φ'' (G ≫ G') := by
  obtain ⟨f, hf, hp⟩ := hG
  obtain ⟨f', hf', hp'⟩ := hG'
  refine ⟨_, hf.stack hf', ?_⟩
  rw [extendStates_comp, carryStates_comp h h']
  exact hp'.comp hp (comm_extendStates hf'.comm) (khovanovDifferential_comp_carryStates h' h'' G')

variable [CharZero k] {A : Lasagna.Theory.{0} k 2}
  {e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link → ∀ p,
    A.space K p ≃ₗ[k] KhR.part 2 k X.diagram (framedDegree 2 X p)}
  {K K' : SphereLink} {hK : IsVerticalLink K X.link} {hK' : IsVerticalLink K' Y.link}

/-- **Shells over a cobordism and a chain map that are proportional on labelled states** act on the
classes by multiples of one map. -/
theorem HasCommonValue.exists_common_map (he : ActsByMovies e)
    {E : Lasagna.Diagram (fun _ : Unit => K) K'} (hE : E.IsShellOver S)
    (h' : IsStateComparison L' (mirrorDrawn Y).diagram d' φ') (hG : HasCommonValue S h φ' G) :
    ∃ (U : StateClasses k (mirrorDrawn X).diagram →ₗ[k] StateClasses k (mirrorDrawn Y).diagram)
      (x y : k), (∀ p q (a : A.space K p) (b : A.space K' q), IsShellImage E a b →
        linkClass e Y hK' q b = x • U (linkClass e X hK p a)) ∧
      ∀ p v, towerClass h' p ((tautologicalHomology k).map ((tangleClass k 0).map G) p v) =
        y • U (towerClass h p v) := by
  obtain ⟨f, hf, hp⟩ := hG
  obtain ⟨U, x, y, hU⟩ := hp.exists_stateClassMap (comm_extendStates hf.comm)
    (khovanovDifferential_comp_carryStates h h' G)
  obtain ⟨ε, hε⟩ := hf.exists_sign_linkClass (hK := hK) (hK' := hK') he hE
  refine ⟨U, (ε : ℤ) • x, y, fun p q a b hab => ?_, fun p v => ?_⟩
  · rw [hε p q a b hab, (hU _ _ _ (range_linkClass e hK p ▸ LinearMap.mem_range_self _ a)).1,
      smul_assoc]
  · rw [towerClass_comp h h' G p v]
    exact (hU _ _ _ (range_towerClass h p ▸ LinearMap.mem_range_self _ v)).2

end FoamCat

end
