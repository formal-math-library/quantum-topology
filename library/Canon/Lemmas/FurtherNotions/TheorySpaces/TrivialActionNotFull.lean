import Canon.AlgebraicTopology.StableHomotopy.TrivialAction
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Evaluation
import Canon.Lemmas.CobordismProgram.SpectrumMaps.OmegaTarget
import Canon.Lemmas.FoundationalLemmas.EilenbergMacLaneSpectrum.ZModTwo
import Canon.Lemmas.FurtherNotions.TheorySpaces.ClassComponents
import Canon.Lemmas.FurtherNotions.TheorySpaces.EquivariantClasses

/-!
# The trivial action on the homotopy categories is not full

A map between two spectra with the trivial action of `ℤ/2`, in the Borel homotopy category, need not
be the class of a map of spectra. The maps from the desuspended sphere to the Eilenberg–MacLane
spectrum of `ℤ/2` form a space `K(ℤ/2, 1)`. It is connected, so there is one map in the stable
homotopy category. The homotopy fixed points of the trivial action on this space have two
components, the classes of `H¹(Bℤ/2; ℤ/2)`.

## Main results

* `FurtherNotions.TheorySpaces.exists_nontrivial_borelHomotopyClasses`
* `FurtherNotions.TheorySpaces.exists_ne_trivialHomotopyFunctor_map`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismProgram
open HigherCat.homotopyFixedPoints (universalSpace)
open SSet (cocycleSpace)

noncomputable section

namespace FurtherNotions.TheorySpaces

/-- An equivariant weak equivalence of Kan complexes induces one of homotopy fixed points. -/
theorem isWeakEquivalence_fixedPoints_map {G : Type} [Group G] {M N : Action SSet.{0} G}
    (hM : SSet.KanComplex M.V) (hN : SSet.KanComplex N.V) (f : M ⟶ N)
    (hf : IsWeakEquivalence f.hom) : IsWeakEquivalence ((fixedPoints G).map f) :=
  have : SSet.KanComplex (actionSpace M) := hM
  have : SSet.KanComplex (actionSpace N) := hN
  CobordismLow.isWeakEquivalence_equivariantPostcomp (injective_smulApp_universalSpace _)
    (actionSpace.map f) hf

/-- A map out of the space of maps between two spectra, as an equivariant one for the trivial
actions. -/
def ofTrivial {P A : SequentialSpectrum.{0}} {N : SSet.{0}} (f : spectrumMaps P A ⟶ N) :
    conjugationAction ((GSpectrum.singularAction ℤˣ).obj ((GSpectrum.trivial ℤˣ).obj P))
      ((stabilisedAction ℤˣ).obj ((GSpectrum.trivial ℤˣ).obj A)) ⟶ Action.trivial ℤˣ N where
  hom := f
  comm _ := (congrArg (· ≫ f) (bimap_id spectrumMapsFunctor P A)).trans
    ((Category.id_comp f).trans (Category.comp_id f).symm)

section Holonomy

variable {A : Type} [AddCommGroup A]

/-- The homotopy fixed points of the trivial action of `ℤ/2` on the simplicial set of cocycles of
degree one. -/
abbrev FixedCocycles (A : Type) [AddCommGroup A] : SSet.{0} :=
  (fixedPoints ℤˣ).obj (Action.trivial ℤˣ (cocycleSpace A 1))

/-- The edge from `1` to `-1` of the universal space. -/
def signEdge : (universalSpace (discreteSSet ℤˣ)) _⦋1⦌ :=
  fun i => discreteSSet.ofPoint _ (if i = 0 then 1 else -1)

/-- The value of a simplex of homotopy fixed points on an edge of the product of the universal space
with the simplex. -/
def edgeValue {n : ℕ} (h : (FixedCocycles A) _⦋n⦌) (b : ⦋1⦌ ⟶ ⦋n⦌)
    (p : (universalSpace (discreteSSet ℤˣ)) _⦋1⦌) : A :=
  cocycleSpace.gen (h.1.app (op ⦋1⦌) b.op p)

/-- The group does not change the values. -/
theorem edgeValue_smul {n : ℕ} (h : (FixedCocycles A) _⦋n⦌) (b : ⦋1⦌ ⟶ ⦋n⦌)
    (g : ℤˣ) (p : (universalSpace (discreteSSet ℤˣ)) _⦋1⦌) :
    edgeValue h b (smulApp (discreteSSet ℤˣ) _ (discreteSSet.ofPoint _ g) p) = edgeValue h b p :=
  congrArg cocycleSpace.gen (h.2 (op ⦋1⦌) b.op (discreteSSet.ofPoint _ g) p)

/-- The values on the edges of a triangle add up. -/
theorem edgeValue_triangle {n : ℕ} (h : (FixedCocycles A) _⦋n⦌) (b : ⦋2⦌ ⟶ ⦋n⦌)
    (p : (universalSpace (discreteSSet ℤˣ)) _⦋2⦌) :
    edgeValue h (SimplexCategory.δ 0 ≫ b) ((universalSpace _).δ 0 p) +
      edgeValue h (SimplexCategory.δ 2 ≫ b) ((universalSpace _).δ 2 p) =
        edgeValue h (SimplexCategory.δ 1 ≫ b) ((universalSpace _).δ 1 p) := by
  have e := congrFun (cocycleSpace.coboundary_gen (A := A) (n := 1)) (h.1.app (op ⦋2⦌) b.op p)
  change ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • cocycleSpace.gen ((cocycleSpace A 1).δ j _) = 0 at e
  have hj (j : Fin 3) : cocycleSpace.gen ((cocycleSpace A 1).δ j (h.1.app (op ⦋2⦌) b.op p)) =
      edgeValue h (SimplexCategory.δ j ≫ b) ((universalSpace _).δ j p) :=
    congrArg (fun f => cocycleSpace.gen (f p)) (h.1.naturality (SimplexCategory.δ j).op b.op).symm
  rw [Fin.sum_univ_three, hj, hj, hj] at e
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    even_two, Even.neg_pow, one_pow] at e
  rw [← sub_eq_zero, ← e]
  abel

/-- The value of a homotopy fixed point on the edge from `1` to `-1`. -/
def holonomy (x : (FixedCocycles A) _⦋0⦌) : A :=
  edgeValue x (SimplexCategory.σ 0) signEdge

/-- The value on the edge from `1` to `-1` depends on the component only. -/
theorem holonomy_eq_of_π₀_mk_eq {x y : (FixedCocycles A) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) : holonomy x = holonomy y := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel x y e =>
    obtain ⟨e⟩ := e
    let U := universalSpace (discreteSSet ℤˣ)
    have hb {f g : ⦋1⦌ ⟶ ⦋1⦌} (h : ∀ i : Fin 2, f.toOrderHom i = g.toOrderHom i) : f = g :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))
    have hp {p q : U _⦋1⦌} (h₀ : p 0 = q 0) (h₁ : p 1 = q 1) : p = q :=
      funext fun i => by fin_cases i <;> assumption
    have hx : holonomy x = edgeValue e.edge (SimplexCategory.σ 0 ≫ SimplexCategory.δ 1) signEdge :=
      congrArg holonomy e.src_eq.symm
    have hy : holonomy y = edgeValue e.edge (SimplexCategory.σ 0 ≫ SimplexCategory.δ 0) signEdge :=
      congrArg holonomy e.tgt_eq.symm
    have h₁ := edgeValue_triangle e.edge (SimplexCategory.σ 0) (U.σ 1 signEdge)
    have h₂ := edgeValue_triangle e.edge (SimplexCategory.σ 1) (U.σ 0 signEdge)
    rw [hb (f := SimplexCategory.δ 0 ≫ SimplexCategory.σ 0) (g := 𝟙 _) (by decide),
      hb (f := SimplexCategory.δ 1 ≫ SimplexCategory.σ 0) (g := 𝟙 _) (by decide),
      hb (f := SimplexCategory.δ 2 ≫ SimplexCategory.σ 0)
        (g := SimplexCategory.σ 0 ≫ SimplexCategory.δ 1) (by decide),
      hp (p := U.δ 1 (U.σ 1 signEdge)) (q := signEdge) rfl rfl,
      hp (p := U.δ 2 (U.σ 1 signEdge)) (q := signEdge) rfl rfl,
      hp (p := U.δ 0 (U.σ 1 signEdge)) (q := smulApp (discreteSSet ℤˣ) U
        (discreteSSet.ofPoint _ (-1)) (U.δ 2 (U.σ 0 signEdge))) rfl rfl,
      edgeValue_smul, ← hx] at h₁
    rw [hb (f := SimplexCategory.δ 2 ≫ SimplexCategory.σ 1) (g := 𝟙 _) (by decide),
      hb (f := SimplexCategory.δ 1 ≫ SimplexCategory.σ 1) (g := 𝟙 _) (by decide),
      hb (f := SimplexCategory.δ 0 ≫ SimplexCategory.σ 1)
        (g := SimplexCategory.σ 0 ≫ SimplexCategory.δ 0) (by decide),
      hp (p := U.δ 1 (U.σ 0 signEdge)) (q := signEdge) rfl rfl,
      hp (p := U.δ 0 (U.σ 0 signEdge)) (q := signEdge) rfl rfl, ← hy, ← h₁, add_comm] at h₂
    exact (add_left_cancel h₂).symm
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The homotopy fixed point of an invariant cocycle. -/
def ofCocycle (c : (universalSpace (discreteSSet ℤˣ)) _⦋1⦌ → A) (hc : SSet.coboundary c = 0)
    (hg : ∀ g p, c (smulApp (discreteSSet ℤˣ) _ g p) = c p) : (FixedCocycles A) _⦋0⦌ :=
  ⟨Functor.HomObj.ofNatTrans (cocycleSpace.lift c hc), fun k b g p => by
    refine Subtype.ext (funext fun θ => ?_)
    obtain ⟨φ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective θ
    change c ((SSet.yonedaEquiv.symm _).app _ _) = c ((SSet.yonedaEquiv.symm p).app _ _)
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, SSet.yonedaEquiv_symm_app_objEquiv_symm]
    exact hg _ _⟩

theorem holonomy_ofCocycle (c : (universalSpace (discreteSSet ℤˣ)) _⦋1⦌ → A)
    (hc : SSet.coboundary c = 0) (hg : ∀ g p, c (smulApp (discreteSSet ℤˣ) _ g p) = c p) :
    holonomy (ofCocycle c hc hg) = c signEdge :=
  congrFun (cocycleSpace.pullCochain_lift c hc) signEdge

/-- The cocycle that is `1` on the edges that change the sign, and the cocycle `0`. -/
theorem exists_holonomy_ne : ∃ x y : (FixedCocycles (ZMod 2)) _⦋0⦌, holonomy x ≠ holonomy y := by
  let c (p : (universalSpace (discreteSSet ℤˣ)) _⦋1⦌) : ZMod 2 :=
    if discreteSSet.toPoint (p 0) = discreteSSet.toPoint (p 1) then 0 else 1
  have hc : SSet.coboundary c = 0 := funext fun p => by
    have h (x y z : ℤˣ) : (∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • (if ![x, y, z] (j.succAbove 0) =
        ![x, y, z] (j.succAbove 1) then 0 else 1 : ZMod 2)) = 0 := by
      decide +revert
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (h (p 0) (p 1) (p 2))
    fin_cases j <;> rfl
  refine ⟨ofCocycle c hc fun g p => if_congr (mul_right_inj _) rfl rfl,
    ofCocycle 0 SSet.coboundary_zero fun _ _ => rfl, ?_⟩
  rw [holonomy_ofCocycle, holonomy_ofCocycle]
  decide

/-- A cocycle of degree one of a point vanishes. -/
theorem subsingleton_vertex : Subsingleton ((cocycleSpace A 1) _⦋0⦌) := by
  have h (c : (cocycleSpace A 1) _⦋0⦌) : c = 0 := by
    refine Subtype.ext (funext fun s => ?_)
    have e := c.2
    rw [AddMonoidHom.mem_ker, SSet.coboundaryHom_apply] at e
    have e' := congrFun e ((Δ[0] : SSet.{0}).σ 0 s)
    change ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • c.1 ((Δ[0] : SSet.{0}).δ j _) = 0 at e'
    have hj (j : Fin 3) : (Δ[0] : SSet.{0}).δ j ((Δ[0] : SSet.{0}).σ 0 s) = s :=
      SSet.stdSimplex.objEquiv.injective ((SimplexCategory.eq_const_to_zero _).trans
        (SimplexCategory.eq_const_to_zero _).symm)
    simp only [hj] at e'
    exact (by simpa [Fin.sum_univ_three] using e' : c.1 s = 0)
  exact ⟨fun a b => (h a).trans (h b).symm⟩

end Holonomy

/-- Two spectra with one map between them may have several maps for the trivial actions of `ℤ/2`. -/
theorem exists_nontrivial_borelHomotopyClasses : ∃ P A : SequentialSpectrum.{0},
    Subsingleton (SequentialSpectrum.HomotopyClasses P A) ∧
      Nontrivial (GSpectrum.BorelHomotopyClasses ((GSpectrum.trivial ℤˣ).obj P)
        ((GSpectrum.trivial ℤˣ).obj A)) := by
  let K := FoundationalLemmas.EilenbergMacLaneSpectrum.cocycleSpectrum (ZMod 2)
  have hK : SSet.Spectrum.IsOmegaSpectrum K := fun n =>
    ⟨cocycleSpace.kanComplex _ n, cocycleSpace.isWeakEquivalence_adjoint _ n⟩
  let P := spectrumRealisation.obj (FreeSpectrum.obj 1)
  let A := spectrumRealisation.obj K
  let L := simplicialStabilisation.obj A
  have hL := coherentMapsSpace.kanComplex_simplicialStabilisation A
  let e : spectrumMaps P A ⟶ L.X 1 :=
    coherentMapsSpace.restriction (realisationUnit.app (FreeSpectrum.obj 1)) L ≫ evalLevel L 1
  have he : IsWeakEquivalence e :=
    (coherentMapsSpace.isWeakEquivalence_restriction _
      (fun n => isWeakEquivalence_realisationUnit _ n) hL).comp (isWeakEquivalence_evalLevel hL 1)
  let u : cocycleSpace (ZMod 2) 1 ⟶ L.X 1 := (coherentMapsSpace.toStabilised K).app 1
  have hu : IsWeakEquivalence u := coherentMapsSpace.isWeakEquivalence_toStabilised hK 1
  let q : Action.trivial ℤˣ (cocycleSpace (ZMod 2) 1) ⟶ Action.trivial ℤˣ (L.X 1) :=
    { hom := u
      comm := fun _ => (Category.id_comp u).trans (Category.comp_id u).symm }
  have hq := (isWeakEquivalence_fixedPoints_map (cocycleSpace.kanComplex _ 1) (hL 1) q
    hu).bijective_mapπ₀
  have hT := (isWeakEquivalence_fixedPoints_map (kanComplex_spectrumMaps P A) (hL 1) (ofTrivial e)
    he).bijective_mapπ₀
  have h₁ : Subsingleton (SequentialSpectrum.HomotopyClasses P A) := by
    have := subsingleton_vertex (A := ZMod 2)
    have : Subsingleton (SSet.π₀ (cocycleSpace (ZMod 2) 1)) := SSet.π₀.mk_surjective.subsingleton
    have : Subsingleton (SSet.π₀ (L.X 1)) := hu.bijective_mapπ₀.2.subsingleton
    exact (he.bijective_mapπ₀.1.comp bijective_componentOfClass.1).subsingleton
  refine ⟨P, A, h₁, not_subsingleton_iff_nontrivial.1 fun h₂ => ?_⟩
  have h₃ : Subsingleton (SSet.π₀ (equivariantMaps ((GSpectrum.trivial ℤˣ).obj P)
    ((GSpectrum.trivial ℤˣ).obj A))) := (equivariantClassesEquiv _ _).symm.subsingleton
  have h₄ : Subsingleton (SSet.π₀ ((fixedPoints ℤˣ).obj (Action.trivial ℤˣ (L.X 1)))) :=
    @Function.Surjective.subsingleton _ _ _ h₃ hT.2
  have h₅ : Subsingleton (SSet.π₀ (FixedCocycles (ZMod 2))) := hq.1.subsingleton
  obtain ⟨x, y, hxy⟩ := exists_holonomy_ne
  exact hxy (holonomy_eq_of_π₀_mk_eq (Subsingleton.elim _ _))

/-- **The trivial action on the homotopy categories is not full**: some map between two spectra with
the trivial action of `ℤ/2` is not the class of a map of spectra. -/
theorem exists_ne_trivialHomotopyFunctor_map : ∃ (P A : SequentialSpectrum.{0})
    (F : GSpectrum.BorelHomotopyClasses ((GSpectrum.trivial ℤˣ).obj P)
      ((GSpectrum.trivial ℤˣ).obj A)), ∀ f : SequentialSpectrum.HomotopyClasses P A,
        F ≠ (Action.trivialHomotopyFunctor ℤˣ).map f := by
  obtain ⟨P, A, h₁, h₂⟩ := exists_nontrivial_borelHomotopyClasses
  by_contra! h
  refine not_subsingleton (GSpectrum.BorelHomotopyClasses ((GSpectrum.trivial ℤˣ).obj P)
    ((GSpectrum.trivial ℤˣ).obj A)) ⟨fun F F' => ?_⟩
  obtain ⟨f, rfl⟩ := h P A F
  obtain ⟨f', rfl⟩ := h P A F'
  rw [Subsingleton.elim f f']

end FurtherNotions.TheorySpaces
