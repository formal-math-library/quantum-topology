/-
Stable maps to the toric threefold of a triangulation, and those that the torus fixes.
-/
import Canon.Lemmas.GromovWitten.ToricSpace.MapClass
import Canon.Lemmas.StableMappingClass.Moduli.Basic.Isomorphism
import Canon.Lemmas.StableMappingClass.Moduli.Basic.NodalCurve

/-!
# Stable maps to a toric threefold

A stable map of genus `g` and class `β` with `n` marked points to the toric threefold `X` of a
triangulation.  Its domain is a compact Riemann surface with nodes, given by its normalisation.  The
torus of `X` acts on the stable maps, and the maps that it fixes are those whose isomorphism class
it does not change.

## Main definitions

* `GromovWitten.ToricTriangulation.StableMap`: the stable maps.
* `GromovWitten.ToricTriangulation.StableMap.IsIso`: isomorphisms of stable maps.
* `GromovWitten.ToricTriangulation.StableMap.Moduli`: the isomorphism classes.
* `GromovWitten.ToricTriangulation.fixedLocus`: the classes that the torus fixes.
-/

open Function Set StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace GromovWitten.ToricTriangulation

variable (X : ToricTriangulation)

/-- A **stable map** of genus `g` and class `β` with `n` marked points to the toric threefold `X` of
a triangulation: a compact connected Riemann surface with nodes, given by its normalisation, and a
holomorphic map of the normalisation which has the same value on the two branches of a node and
carries its fundamental class to `β`.  A component on which the map is constant has a positive
number `2 g' - 2 + n'`, where `g'` is its genus and `n'` counts its marked points and branches of
nodes, so that the map has finitely many automorphisms.

See more: fang-zong-topological-recursion-conifold p.9 -/
@[ext]
structure StableMap (g n : ℕ) (β : ℤ × ℤ →₀ ℤ) where
  /-- The domain. -/
  curve : NodalCurve n
  /-- The map on the normalisation. -/
  toFun : curve.carrier → X.ComplexPoints
  connected : ConnectedSpace curve.Glued
  genus_eq : (∑ᶠ K : ConnectedComponents curve.carrier,
    Surface.genus {x // ConnectedComponents.mk x = K}) + curve.nodes + 1 =
      g + Nat.card (ConnectedComponents curve.carrier)
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) toFun
  toFun_node : ∀ k, toFun (curve.node k).1 = toFun (curve.node k).2
  hasClass : X.HasClass toFun β
  stable : ∀ x, (∀ y ∈ connectedComponent x, toFun y = toFun x) →
    2 < 2 * Surface.genus (connectedComponent x) + (curve.specialSet ∩ connectedComponent x).ncard

namespace StableMap

variable {X} {g n : ℕ} {β : ℤ × ℤ →₀ ℤ}

/-- A biholomorphism of the normalisations is an **isomorphism of stable maps**: it respects the
nodes, the marked points and the maps.

See more: fang-zong-topological-recursion-conifold p.9 -/
def IsIso (f f' : X.StableMap g n β)
    (e : RiemannSurface.Biholomorph f.curve.carrier f'.curve.carrier) : Prop :=
  Sym2.map e.toEquiv '' f.curve.nodePairs = f'.curve.nodePairs ∧
    (∀ i, e.toEquiv (f.curve.mark i) = f'.curve.mark i) ∧ ∀ x, f'.toFun (e.toEquiv x) = f.toFun x

theorem isIso_refl (f : X.StableMap g n β) : IsIso f f (biholRefl f.curve.carrier) :=
  ⟨by simp [biholRefl], fun _ => rfl, fun _ => rfl⟩

variable {f f' f'' : X.StableMap g n β}

theorem IsIso.symm {e : RiemannSurface.Biholomorph f.curve.carrier f'.curve.carrier}
    (h : IsIso f f' e) : IsIso f' f (biholSymm e) := by
  refine ⟨?_, fun i => e.toEquiv.symm_apply_eq.2 (h.2.1 i).symm, fun x => ?_⟩
  · rw [← h.1, ← image_comp]
    simp [biholSymm, Sym2.map_map, comp_def]
  · exact (h.2.2 _).symm.trans (congrArg f'.toFun (e.toEquiv.apply_symm_apply x))

theorem IsIso.trans {e : RiemannSurface.Biholomorph f.curve.carrier f'.curve.carrier}
    {e' : RiemannSurface.Biholomorph f'.curve.carrier f''.curve.carrier} (h : IsIso f f' e)
    (h' : IsIso f' f'' e') : IsIso f f'' (biholTrans e e') := by
  refine ⟨?_, fun i => (congrArg e'.toEquiv (h.2.1 i)).trans (h'.2.1 i),
    fun x => (h'.2.2 _).trans (h.2.2 x)⟩
  rw [← h'.1, ← h.1, ← image_comp]
  exact congrArg (· '' _) (funext fun z => by rw [comp_apply, Sym2.map_map]; rfl)

variable (X) in
/-- The isomorphism classes of stable maps. -/
instance setoid (g n : ℕ) (β : ℤ × ℤ →₀ ℤ) : Setoid (X.StableMap g n β) where
  r f f' := ∃ e, IsIso f f' e
  iseqv := ⟨fun f => ⟨_, isIso_refl f⟩, fun ⟨_, h⟩ => ⟨_, h.symm⟩, fun ⟨_, h⟩ ⟨_, h'⟩ =>
    ⟨_, h.trans h'⟩⟩

variable (X) in
/-- The **moduli space of stable maps**, as a set: the isomorphism classes.

See more: fang-zong-topological-recursion-conifold p.9 -/
def Moduli (g n : ℕ) (β : ℤ × ℤ →₀ ℤ) : Type 1 :=
  Quotient (setoid X g n β)

/-- The torus acts on the stable maps by its action on the threefold. -/
instance : MulAction X.volumeTorus (X.StableMap g n β) where
  smul s f :=
    { f with
      toFun := fun x => s • f.toFun x
      mdifferentiable := (mdifferentiable_smul s.1).comp f.mdifferentiable
      toFun_node := fun k => congrArg (s • ·) (f.toFun_node k)
      hasClass := f.hasClass.smul s.1
      stable := fun x hx => f.stable x fun y hy => MulAction.injective s (hx y hy) }
  one_smul _ := StableMap.ext rfl (heq_of_eq (funext fun _ => one_smul _ _))
  mul_smul a b _ := StableMap.ext rfl (heq_of_eq (funext fun _ => mul_smul a b _))

@[simp]
theorem curve_smul (s : X.volumeTorus) (f : X.StableMap g n β) : (s • f).curve = f.curve :=
  rfl

@[simp]
theorem smul_toFun (s : X.volumeTorus) (f : X.StableMap g n β) (x : f.curve.carrier) :
    (s • f).toFun x = s • f.toFun x :=
  rfl

/-- The torus acts on the isomorphism classes. -/
instance : MulAction X.volumeTorus (Moduli X g n β) where
  smul s := Quotient.map (s • ·) fun _ _ ⟨e, h⟩ =>
    ⟨e, h.1, h.2.1, fun x => congrArg (s • ·) (h.2.2 x)⟩
  one_smul := Quotient.ind fun f => congrArg (Quotient.mk _) (one_smul X.volumeTorus f)
  mul_smul a b := Quotient.ind fun f => congrArg (Quotient.mk _) (mul_smul a b f)

/-- The isomorphism class of a stable map. -/
def toModuli (f : X.StableMap g n β) : Moduli X g n β :=
  Quotient.mk _ f

theorem toModuli_eq_iff : f.toModuli = f'.toModuli ↔ ∃ e, IsIso f f' e :=
  Quotient.eq

theorem smul_toModuli (s : X.volumeTorus) (f : X.StableMap g n β) :
    s • f.toModuli = (s • f).toModuli :=
  rfl

end StableMap

/-- The **fixed locus**: the isomorphism classes of the stable maps that the torus does not change.
It is the torus of rank two that keeps the volume form of the threefold.

See more: fang-zong-topological-recursion-conifold p.9 -/
def fixedLocus (g n : ℕ) (β : ℤ × ℤ →₀ ℤ) : Set (StableMap.Moduli X g n β) :=
  MulAction.fixedPoints X.volumeTorus (StableMap.Moduli X g n β)

/-- A stable map is fixed when it has, for every element `s` of the torus, an automorphism of its
domain that moves it by `s`. -/
theorem toModuli_mem_fixedLocus {X : ToricTriangulation} {g n : ℕ} {β : ℤ × ℤ →₀ ℤ}
    {f : X.StableMap g n β} : f.toModuli ∈ X.fixedLocus g n β ↔ ∀ s : X.volumeTorus,
      ∃ e : RiemannSurface.Biholomorph f.curve.carrier f.curve.carrier,
        Sym2.map e.toEquiv '' f.curve.nodePairs = f.curve.nodePairs ∧
          (∀ i, e.toEquiv (f.curve.mark i) = f.curve.mark i) ∧
            ∀ x, f.toFun (e.toEquiv x) = s • f.toFun x :=
  forall_congr' fun s => StableMap.toModuli_eq_iff (f := s • f) (f' := f)

end GromovWitten.ToricTriangulation
