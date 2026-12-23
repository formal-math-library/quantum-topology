/-
The tautological homology of a complex of closed smoothings, on labelled states.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CarriedStates
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.StateClasses
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.Homology

/-!
# Tautological homology on labelled states

A chain map from the empty smoothing to a complex of closed smoothings is a cycle, and it is
homotopic to zero if the cycle is a boundary.  So a comparison of the complex with the labelled
states of a diagram identifies its tautological homology with the Khovanov homology of the diagram,
and chain maps act there as their maps of labelled states.

## Main definitions

* `FoamCat.towerClass`: the class of labelled states of a homotopy class of chain maps.

## Main results

* `FoamCat.towerClass_injective`, `FoamCat.range_towerClass`: these are the homology classes.
* `FoamCat.towerClass_comp`: chain maps act as their maps of labelled states.
-/

open CategoryTheory BarNatan
open Canon.LinkHomology

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {K K' : TangleKom k 0} {D D' : Canon.LinkDiagram} {d d' : ℤ}
  {i j : ℤ}

/-! ### Chain maps from the empty smoothing -/

/-- The chain of a chain map from the empty smoothing. -/
def homChain (f : (summandKom i (ShiftedDotted.emptyShifted k j)).1 ⟶ K.1) : EmptyChains K i :=
  fun y => cobEntry (f.f i) ⟨rfl⟩ y

/-- It has the degree of the shift. -/
theorem hasDegree_homChain (f : (summandKom i (ShiftedDotted.emptyShifted k j)).1 ⟶ K.1) :
    HasDegree (homChain f) j :=
  fun y => cobEntry_mem_homDeg (f.f i) ⟨rfl⟩ y

/-- It is a cycle. -/
theorem emptyMap_homChain (f : (summandKom i (ShiftedDotted.emptyShifted k j)).1 ⟶ K.1) :
    emptyMap (K.1.d i (i + 1)) (homChain f) = 0 := by
  have h : f.f i ≫ K.1.d i (i + 1) = 0 := (f.comm i (i + 1)).trans Limits.zero_comp
  funext y
  refine (cobEntry_comp (f.f i) (K.1.d i (i + 1)) ⟨rfl⟩ y).symm.trans ?_
  rw [h]
  rfl

/-- The chain map of a cycle. -/
def emptyHom (v : EmptyChains K i) (hv : HasDegree v j)
    (h0 : emptyMap (K.1.d i (i + 1)) v = 0) :
    (summandKom i (ShiftedDotted.emptyShifted k j)).1 ⟶ K.1 where
  f _ := fun e y => by
    obtain rfl := e.down
    exact ShiftedDotted.homMk k (v y) ((Cob3Dotl.homogeneous_eq_homDeg _ _ _).ge (hv y))
  comm' l l' hl := by
    obtain rfl : l + 1 = l' := hl
    refine Eq.trans ?_ Limits.zero_comp.symm
    funext e y
    obtain rfl : l = i := e.down
    refine WideSubcategory.hom_ext _ ?_
    exact (cobEntry_comp _ _ _ _).trans (congrFun h0 y)

/-- The chain of a composite. -/
theorem homChain_comp (f : (summandKom i (ShiftedDotted.emptyShifted k j)).1 ⟶ K.1)
    (g : K.1 ⟶ K'.1) : homChain (f ≫ g) = emptyMap (g.f i) (homChain f) :=
  funext fun y => cobEntry_comp (f.f i) (g.f i) ⟨rfl⟩ y

/-- Homotopic chain maps have chains that differ by a boundary. -/
theorem exists_emptyMap_eq_of_homotopy
    {f g : (summandKom i (ShiftedDotted.emptyShifted k j)).1 ⟶ K.1} (H : Homotopy f g) {l : ℤ}
    (hl : l + 1 = i) :
    ∃ u : EmptyChains K l, emptyMap (K.1.d l i) u = homChain f - homChain g := by
  have e := H.comm i
  rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel l i from hl),
    show (summandKom i (ShiftedDotted.emptyShifted k j)).1.d i (i + 1) = 0 from rfl,
    Limits.zero_comp, zero_add] at e
  refine ⟨fun y => cobEntry (H.hom i l) ⟨rfl⟩ y, funext fun y => ?_⟩
  refine (cobEntry_comp (H.hom i l) (K.1.d l i) ⟨rfl⟩ y).symm.trans ?_
  exact eq_sub_of_add_eq (congrArg (fun φ : (summandKom i (ShiftedDotted.emptyShifted k j)).1.X i ⟶
    K.1.X i => cobEntry φ ⟨rfl⟩ y) e).symm

/-- Chain maps whose chains differ by the boundary of a chain of their degree are homotopic. -/
theorem map_eq_of_emptyMap_eq {f g : (summandKom i (ShiftedDotted.emptyShifted k j)).1 ⟶ K.1}
    {l : ℤ} (hl : l + 1 = i) {u : EmptyChains K l} (hu : HasDegree u j)
    (h : emptyMap (K.1.d l i) u = homChain f - homChain g) :
    (tangleClass k 0).map f = (tangleClass k 0).map g := by
  subst hl
  let h' : ∀ i' l', (ComplexShape.up ℤ).Rel l' i' →
      ((summandKom (l + 1) (ShiftedDotted.emptyShifted k j)).1.X i' ⟶ K.1.X l') :=
    fun i' l' r => fun e y => by
      obtain rfl : l' = l := add_right_cancel ((show l' + 1 = i' from r).trans e.down)
      exact ShiftedDotted.homMk k (u y) ((Cob3Dotl.homogeneous_eq_homDeg _ _ _).ge (hu y))
  have e : f - g = Homotopy.nullHomotopicMap' h' := by
    refine HomologicalComplex.hom_ext _ _ fun i' => ?_
    funext e y
    obtain rfl : i' = l + 1 := e.down
    rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.up ℤ).Rel l (l + 1) from rfl)
      (show (ComplexShape.up ℤ).Rel (l + 1) (l + 1 + 1) from rfl),
      show (summandKom (l + 1) (ShiftedDotted.emptyShifted k j)).1.d (l + 1) (l + 1 + 1) = 0
        from rfl, Limits.zero_comp, zero_add]
    refine WideSubcategory.hom_ext _ ?_
    exact (congrFun h y).symm.trans (cobEntry_comp (h' (l + 1) l rfl) (K.1.d l (l + 1)) e y).symm
  exact HomotopyCategory.eq_of_homotopy _ _
    (Homotopy.equivSubZero.symm ((Homotopy.ofEq e).trans (Homotopy.nullHomotopy' h')))

/-! ### Classes of labelled states -/

variable {φ : ∀ i, EmptyChains K i →ₗ[k] Chains k D} {φ' : ∀ i, EmptyChains K' i →ₗ[k] Chains k D'}

/-- The degree of a chain is seen on its labelled states. -/
theorem IsStateComparison.hasDegree (h : IsStateComparison K D d φ) {v : EmptyChains K i}
    (hv : φ i v ∈ khovanovChains k D i (j + d)) : HasDegree v j := by
  have e : emptyPart j v = v := h.injective i <| funext fun g => by
    rw [h.apply_emptyPart]
    split_ifs with hg
    · rfl
    · exact (hv g fun e => hg e.2).symm
  exact e ▸ hasDegree_emptyPart j v

/-- The labelled states of a cycle of one degree are a cycle. -/
theorem IsStateComparison.apply_mem_khovanovCycles (h : IsStateComparison K D d φ)
    {v : EmptyChains K i} (hv : HasDegree v j) (h0 : emptyMap (K.1.d i (i + 1)) v = 0) :
    φ i v ∈ khovanovCycles k D i (j + d) := by
  refine ⟨fun g hg => by_contra fun hne => hg ⟨?_, h.quantumDegree i j v hv g hne⟩, ?_⟩
  · have hm := LinearMap.mem_range_self (φ i) v
    rw [h.range_eq] at hm
    exact by_contra fun e => hne (hm g e)
  · exact (h.comm i v).trans (by rw [h0, map_zero])

/-- Homotopic chain maps from the empty smoothing have one class of labelled states. -/
theorem IsStateComparison.mk_homChain_eq (h : IsStateComparison K D d φ)
    {f g : (summandKom i (ShiftedDotted.emptyShifted k j)).1 ⟶ K.1}
    (e : (tangleClass k 0).map f = (tangleClass k 0).map g) :
    (Submodule.Quotient.mk (φ i (homChain f)) : StateClasses k D) =
      Submodule.Quotient.mk (φ i (homChain g)) := by
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, (sub_add_cancel i 1).symm⟩
  obtain ⟨u, hu⟩ := exists_emptyMap_eq_of_homotopy (HomotopyCategory.homotopyOfEq _ _ e) rfl
  refine (Submodule.Quotient.eq _).2 ⟨φ l u, ?_⟩
  rw [h.comm, hu, map_sub]

/-- **The class of labelled states** of a homotopy class of chain maps from the empty smoothing. -/
def towerClass (h : IsStateComparison K D d φ) (p : ℤ × ℤ) :
    (tautologicalHomology k).obj ((tangleClass k 0).obj K.1) p →ₗ[k] StateClasses k D where
  toFun x := Submodule.Quotient.mk (φ p.1 (homChain ((tangleClass k 0).preimage x)))
  map_add' x y := by
    refine (h.mk_homChain_eq (g := (tangleClass k 0).preimage x + (tangleClass k 0).preimage y)
      ((Functor.map_preimage _ _).trans ((congrArg₂ (· + ·) (Functor.map_preimage _ x)
        (Functor.map_preimage _ y)).symm.trans (Functor.map_add _).symm))).trans ?_
    exact congrArg Submodule.Quotient.mk (map_add (φ p.1) _ _)
  map_smul' r x := by
    refine (h.mk_homChain_eq (g := r • (tangleClass k 0).preimage x)
      ((Functor.map_preimage _ _).trans ((congrArg (r • ·) (Functor.map_preimage _ x)).symm.trans
        (Functor.map_smul _ _ _).symm))).trans ?_
    exact congrArg Submodule.Quotient.mk (map_smul (φ p.1) _ _)

/-- The class of a chain map is that of its chain. -/
theorem towerClass_map (h : IsStateComparison K D d φ) (p : ℤ × ℤ)
    (f : (summandKom p.1 (ShiftedDotted.emptyShifted k (-p.2))).1 ⟶ K.1) :
    towerClass h p ((tangleClass k 0).map f) = Submodule.Quotient.mk (φ p.1 (homChain f)) :=
  h.mk_homChain_eq (Functor.map_preimage _ _)

/-- A homotopy class is known from its labelled states. -/
theorem towerClass_injective (h : IsStateComparison K D d φ) (hD : D.IsPlanar) (p : ℤ × ℤ) :
    Function.Injective (towerClass h p) := by
  obtain ⟨i, q⟩ := p
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, (sub_add_cancel i 1).symm⟩
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨f, rfl⟩ := (tangleClass k 0).map_surjective x
  rw [towerClass_map, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨w, hw, e⟩ := exists_mem_khovanovChains_of_mem_range hD
    (h.apply_mem_khovanovCycles (hasDegree_homChain f) (emptyMap_homChain f)).1 hx
  rw [add_sub_cancel_right] at hw
  obtain ⟨u, rfl⟩ : w ∈ LinearMap.range (φ l) :=
    h.range_eq l ▸ khovanovChains_le_heightChains _ _ hw
  refine (map_eq_of_emptyMap_eq (g := 0) (u := u) rfl (h.hasDegree hw)
    (h.injective _ ?_)).trans (Functor.map_zero _ _ _)
  exact (h.comm l u).symm.trans (e.trans (congrArg _ (sub_zero _).symm))

/-- **The classes of the chain maps are the homology classes** of their bidegree, with the shift of
the comparison. -/
theorem range_towerClass (h : IsStateComparison K D d φ) (p : ℤ × ℤ) :
    LinearMap.range (towerClass h p) = cycleClasses k D p.1 (d - p.2) := by
  rw [show d - p.2 = -p.2 + d by ring]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨f, rfl⟩ := (tangleClass k 0).map_surjective x
    exact ⟨_, h.apply_mem_khovanovCycles (hasDegree_homChain f) (emptyMap_homChain f),
      (towerClass_map h p f).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v, rfl⟩ : z ∈ LinearMap.range (φ p.1) :=
      h.range_eq p.1 ▸ khovanovChains_le_heightChains _ _ hz.1
    have h0 : emptyMap (K.1.d p.1 (p.1 + 1)) v = 0 :=
      h.injective _ ((h.comm p.1 v).symm.trans (hz.2.trans (map_zero _).symm))
    exact ⟨(tangleClass k 0).map (emptyHom v (h.hasDegree hz.1) h0), towerClass_map h p _⟩

/-- **Chain maps act as their maps of labelled states.** -/
theorem towerClass_comp (h : IsStateComparison K D d φ) (h' : IsStateComparison K' D' d' φ')
    (F : K.1 ⟶ K'.1) (p : ℤ × ℤ)
    (x : (tautologicalHomology k).obj ((tangleClass k 0).obj K.1) p) :
    towerClass h' p ((tautologicalHomology k).map ((tangleClass k 0).map F) p x) =
      stateClassMap (carryStates h φ' F.f) (khovanovDifferential_comp_carryStates h h' F)
        (towerClass h p x) := by
  obtain ⟨f, rfl⟩ := (tangleClass k 0).map_surjective x
  rw [towerClass_map, stateClassMap_mk, carryStates_apply, ← homChain_comp, ← towerClass_map h' p]
  exact congrArg (towerClass h' p) ((tangleClass k 0).map_comp f F).symm

end FoamCat

end
