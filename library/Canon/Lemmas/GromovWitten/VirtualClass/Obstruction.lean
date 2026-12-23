/-
The bundle of the spaces `H¹(C, f^* O(-1))` over the space of stable maps to the sphere.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Operations
import Canon.Lemmas.GromovWitten.FixedMaps.FormNaturality
import Canon.Lemmas.GromovWitten.FixedMaps.PoleBundle
import Canon.Lemmas.GromovWitten.VirtualClass.FibreDivision

/-!
# The bundle of the spaces `H¹(C, f^* O(-1))`

For a stable map `f : C → ℙ¹` the space `H¹(C, f^* O(-1))` is dual to that of the regular
differentials of `C` with values in `f^* O(1)`.  Divided by `z - z₀` they become the differentials
of `C` with simple poles at the points over `z₀`.  So over the maps with `d` points over `z₀` the
spaces form a bundle of the stable curves marked by fibres, which gives the topology of the total
space.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.Obstruction`: the space `H¹(C, f^* O(-1))`.
* `GromovWitten.FixedMaps.StableMap.ObstructionBundle`: the total space of the bundle of families
  of such vectors, with its projection `GromovWitten.FixedMaps.StableMap.ObstructionBundle.proj`.
* `GromovWitten.FixedMaps.StableMap.IsFibreVector`: the vectors, read on a domain marked by fibres.

## Main results

* `GromovWitten.FixedMaps.StableMap.IsFibreIso.exists_isFibreVector`.
-/

open Function Set RiemannSurface StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {ι : Type} {g n d : ℕ} {f : StableMap g n d} {C : StableNodalCurve g (n + 3 * d)}
  {q : Fin 3 → OnePoint ℂ}

/-- The space `H¹(C, f^* O(-1))` of a stable map `f` from a curve `C` to the sphere: by Serre
duality (`GromovWitten.FixedMaps.serreDuality`) the dual of the space of the regular differentials
of `C` with values in `f^* O(1)`. -/
abbrev Obstruction (f : StableMap g n d) : Type :=
  Module.Dual ℂ (lineForms f.curve.node f.toFun 1)

variable (ι g n d) in
/-- Families of vectors of the spaces `H¹(C, f^* O(-1))` are isomorphic when an isomorphism of the
stable maps carries them to each other. -/
instance obstructionSetoid : Setoid (Σ f : StableMap g n d, ι → f.Obstruction) where
  r x y := ∃ (e : _) (he : IsIso x.1 y.1 e), ∀ i θ, x.2 i (he.pullForms 1 θ) = y.2 i θ
  iseqv := by
    refine ⟨fun x => ⟨_, isIso_refl x.1, fun i θ => congrArg (x.2 i) (Subtype.ext (funext fun b =>
      pullForm_id (θ.2.1 b)))⟩, fun {x y} ⟨e, he, h⟩ => ⟨_, he.symm, fun i θ => ?_⟩,
      fun {x y z} ⟨e, he, h⟩ ⟨e', he', h'⟩ => ⟨_, he.trans he', fun i θ => ?_⟩⟩
    · rw [← h]
      refine congrArg (x.2 i) (Subtype.ext (funext fun b => ?_))
      refine (pullForm_comp e.mdifferentiable_toFun e.mdifferentiable_invFun
        (θ.2.1 b)).symm.trans (.trans ?_ (pullForm_id (θ.2.1 b)))
      exact congrArg (pullForm · _) (funext fun x => e.toEquiv.symm_apply_apply x)
    · rw [← h', ← h]
      exact congrArg (x.2 i) (Subtype.ext (funext fun b =>
        pullForm_comp e.mdifferentiable_toFun e'.mdifferentiable_toFun (θ.2.1 b)))

variable (ι g n d) in
/-- The total space of the **bundle with the fibres `H¹(C, f^* O(-1)) ^ ι`** over the space of
stable maps: families of vectors, up to isomorphism. -/
def ObstructionBundle : Type 1 :=
  Quotient (obstructionSetoid ι g n d)

namespace ObstructionBundle

/-- The class of a stable map with a family of vectors. -/
def mk (v : ι → f.Obstruction) : ObstructionBundle ι g n d :=
  Quotient.mk _ ⟨f, v⟩

/-- The projection to the space of stable maps. -/
def proj (x : ObstructionBundle ι g n d) : Moduli g n d :=
  Quotient.liftOn x (fun x => x.1.toModuli) fun _ _ ⟨e, he, _⟩ => toModuli_eq_iff.2 ⟨e, he⟩

@[simp]
theorem proj_mk (v : ι → f.Obstruction) : proj (mk v) = f.toModuli :=
  rfl

end ObstructionBundle

variable (n d) in
/-- The marked points over `q 0`, on a domain marked by the fibres over the points `q i`. -/
def zeroMarks : Finset (Fin (n + 3 * d)) :=
  Finset.univ.image fun j => Fin.natAdd n (finProdFinEquiv ((0 : Fin 3), j))

theorem coe_zeroMarks :
    (zeroMarks n d : Set (Fin (n + 3 * d))) =
      range fun j => Fin.natAdd n (finProdFinEquiv ((0 : Fin 3), j)) := by
  simp [zeroMarks]

theorem card_zeroMarks : (zeroMarks n d).card = d := by
  rw [zeroMarks, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  exact (Fin.natAdd_injective _ _).comp (finProdFinEquiv.injective.comp (Prod.mk_right_injective 0))

variable (f q C) in
/-- The biholomorphism `e` presents the curve `C` as the domain of the stable map `f`, marked by the
fibres over the points `q i`. -/
structure IsFibreIso (e : Biholomorph C.carrier f.curve.carrier) : Prop where
  nodePairs : Sym2.map e.toEquiv '' C.nodePairs = f.curve.nodePairs
  mark : ∀ i, e.toEquiv (C.mark (Fin.castAdd (3 * d) i)) = f.curve.mark i
  fibre : ∀ i, f.toFun ⁻¹' {q i} =
    range fun j => e.toEquiv (C.mark (Fin.natAdd n (finProdFinEquiv (i, j))))

theorem isFibreCurve_iff : f.IsFibreCurve q C ↔ ∃ e, f.IsFibreIso C q e :=
  exists_congr fun _ => ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-- The family `v` of vectors of `H¹(C, f^* O(-1))` **read on the domain `C` of `f`, marked by
fibres**, as a family `μ` of linear forms on the differentials with simple poles at the points over
`q 0 = z₀`: the value of `v i` at a differential is that of `μ i` at its quotient by `z - z₀`. -/
def IsFibreVector (v : ι → f.Obstruction) (q : Fin 3 → OnePoint ℂ) (z₀ : ℂ)
    (μ : ι → Module.Dual ℂ (poleForms C.node (C.mark '' zeroMarks n d))) : Prop :=
  q 0 = z₀ ∧ ∃ e, f.IsFibreIso C q e ∧ ∀ (i : ι) (θ : lineForms f.curve.node f.toFun 1)
    (η : poleForms C.node (C.mark '' zeroMarks n d)),
    (η : atlas ℂ C.carrier → ℂ → ℂ) = pullForm e.toEquiv (divideForm f.toFun z₀ θ) → μ i η = v i θ

namespace IsFibreIso

variable {e : Biholomorph C.carrier f.curve.carrier} {z₀ : ℂ}

/-- The points over `q 0`. -/
theorem fibre_zero (he : f.IsFibreIso C q e) (h0 : q 0 = z₀) :
    f.toFun ⁻¹' {(z₀ : OnePoint ℂ)} = (fun i => e.toEquiv (C.mark i)) '' zeroMarks n d := by
  rw [← h0, he.fibre, coe_zeroMarks, ← range_comp]
  rfl

/-- **Division by `z - q 0`** on the domain marked by fibres. -/
def division (he : f.IsFibreIso C q e) (h0 : q 0 = z₀) :
    lineForms f.curve.node f.toFun 1 ≃ₗ[ℂ] poleForms C.node (C.mark '' zeroMarks n d) :=
  fibreDivision he.nodePairs (he.fibre_zero h0) ((ncard_coe_finset _).trans card_zeroMarks)

/-- Every family of vectors is read on the domain in exactly one way, for a given isomorphism. -/
theorem exists_isFibreVector (he : f.IsFibreIso C q e) (h0 : q 0 = z₀) (v : ι → f.Obstruction) :
    IsFibreVector v q z₀ fun i => v i ∘ₗ (he.division h0).symm.toLinearMap :=
  ⟨h0, e, he, fun i θ η hη => congrArg (v i)
    ((LinearEquiv.symm_apply_eq _).2 (Subtype.ext hη))⟩

end IsFibreIso

variable (ι g n d) in
/-- The bundle over the stable curves marked by fibres. -/
abbrev fibreBundle [Finite ι] :=
  CurveBundle.pi fun _ : ι => (poleBundle g (zeroMarks n d)).dual

/-- The **topology of the total space**.  For three different points `q i` and an open set `O` of
classes of curves with linear forms, the classes of the families of vectors that are read on a
domain marked by the fibres over the points `q i` as an element of `O` are an open set, and these
sets generate the topology. -/
instance ObstructionBundle.topologicalSpace [Finite ι] :
    TopologicalSpace (ObstructionBundle ι g n d) :=
  .generateFrom {S | ∃ (q : Fin 3 → OnePoint ℂ) (z₀ : ℂ) (O : Set (fibreBundle ι g n d).Total),
    Injective q ∧ IsOpen O ∧ S = {x | ∃ (f : StableMap g n d) (v : ι → f.Obstruction)
      (C : StableNodalCurve g (n + 3 * d))
      (μ : ι → Module.Dual ℂ (poleForms C.node (C.mark '' zeroMarks n d))),
      mk v = x ∧ IsFibreVector v q z₀ μ ∧ CurveBundle.Total.mk (V := fibreBundle ι g n d) μ ∈ O}}

end GromovWitten.FixedMaps.StableMap
