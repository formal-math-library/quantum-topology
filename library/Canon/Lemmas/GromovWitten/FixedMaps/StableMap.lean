/-
Stable maps of nodal Riemann surfaces to the sphere, and those that the circle fixes.
-/
import Canon.Lemmas.ComplementaryLemmas.Plumbing.Sphere
import Canon.Lemmas.StableMappingClass.Moduli.Basic.Isomorphism
import Canon.Lemmas.StableMappingClass.Moduli.Basic.NodalCurve

/-!
# Stable maps to the sphere

A stable map of genus `g` and degree `d` with `n` marked points to the complex projective line, the
sphere `OnePoint ℂ`.  Its domain is a compact Riemann surface with nodes, given by its
normalisation.  The circle acts on the stable maps by turning the sphere, and the maps that it fixes
are those whose isomorphism class it does not change.

## Main definitions

* `GromovWitten.FixedMaps.StableMap`: the stable maps.
* `GromovWitten.FixedMaps.StableMap.IsIso`: isomorphisms of stable maps.
* `GromovWitten.FixedMaps.StableMap.Moduli`: the isomorphism classes.
* `GromovWitten.FixedMaps.fixedLocus`: the classes that the circle fixes.
-/

open Function Set OnePoint StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- The sphere turned by `c`: the map `z ↦ c z`. -/
def turn (c : Circle) : OnePoint ℂ → OnePoint ℂ :=
  OnePoint.map fun z => (c : ℂ) * z

@[simp]
theorem turn_coe (c : Circle) (z : ℂ) : turn c z = ((c * z : ℂ) : OnePoint ℂ) :=
  rfl

@[simp]
theorem turn_infty (c : Circle) : turn c ∞ = ∞ :=
  rfl

@[simp]
theorem turn_one (q : OnePoint ℂ) : turn 1 q = q := by
  induction q using OnePoint.rec <;> simp

theorem turn_mul (a b : Circle) (q : OnePoint ℂ) : turn (a * b) q = turn a (turn b q) := by
  induction q using OnePoint.rec <;> simp [mul_assoc]

@[simp]
theorem turn_turn_inv (c : Circle) (q : OnePoint ℂ) : turn c (turn c⁻¹ q) = q := by
  rw [← turn_mul, mul_inv_cancel, turn_one]

@[simp]
theorem turn_inv_turn (c : Circle) (q : OnePoint ℂ) : turn c⁻¹ (turn c q) = q := by
  rw [← turn_mul, inv_mul_cancel, turn_one]

/-- The rotations of the sphere are bijective. -/
theorem bijective_turn (c : Circle) : Bijective (turn c) :=
  ⟨LeftInverse.injective (turn_inv_turn c), RightInverse.surjective (turn_turn_inv c)⟩

/-- The rotations of the sphere are holomorphic. -/
theorem mdifferentiable_turn (c : Circle) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (turn c) :=
  ComplementaryLemmas.Plumbing.mdifferentiable_of_finite
    (Homeomorph.onePointCongr (Homeomorph.mulLeft₀ (c : ℂ) c.coe_ne_zero)).continuous finite_empty
    fun _ _ => ⟨differentiableAt_id.const_mul (c : ℂ), rfl⟩

/-- A **stable map** of genus `g` and degree `d` with `n` marked points to the sphere: a compact
connected Riemann surface with nodes, given by its normalisation, and a holomorphic map of the
normalisation which has the same value on the two branches of a node.  All but finitely many points
of the sphere have `d` preimages.  A component on which the map is constant has a positive number
`2 g' - 2 + n'`, where `g'` is its genus and `n'` counts its marked points and branches of nodes, so
that the map has finitely many automorphisms. -/
@[ext]
structure StableMap (g n d : ℕ) where
  /-- The domain. -/
  curve : NodalCurve n
  /-- The map on the normalisation. -/
  toFun : curve.carrier → OnePoint ℂ
  connected : ConnectedSpace curve.Glued
  genus_eq : (∑ᶠ K : ConnectedComponents curve.carrier,
    Surface.genus {x // ConnectedComponents.mk x = K}) + curve.nodes + 1 =
      g + Nat.card (ConnectedComponents curve.carrier)
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) toFun
  toFun_node : ∀ k, toFun (curve.node k).1 = toFun (curve.node k).2
  finite_ncard_ne : {q | (toFun ⁻¹' {q}).ncard ≠ d}.Finite
  stable : ∀ x, (∀ y ∈ connectedComponent x, toFun y = toFun x) →
    2 < 2 * Surface.genus (connectedComponent x) + (curve.specialSet ∩ connectedComponent x).ncard

namespace StableMap

variable {g n d : ℕ}

/-- A biholomorphism of the normalisations is an **isomorphism of stable maps**: it respects the
nodes, the marked points and the maps. -/
def IsIso (f f' : StableMap g n d)
    (e : RiemannSurface.Biholomorph f.curve.carrier f'.curve.carrier) : Prop :=
  Sym2.map e.toEquiv '' f.curve.nodePairs = f'.curve.nodePairs ∧
    (∀ i, e.toEquiv (f.curve.mark i) = f'.curve.mark i) ∧ ∀ x, f'.toFun (e.toEquiv x) = f.toFun x

theorem isIso_refl (f : StableMap g n d) : IsIso f f (biholRefl f.curve.carrier) :=
  ⟨by simp [biholRefl], fun _ => rfl, fun _ => rfl⟩

variable {f f' f'' : StableMap g n d}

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

/-- The isomorphism classes of stable maps. -/
instance setoid (g n d : ℕ) : Setoid (StableMap g n d) where
  r f f' := ∃ e, IsIso f f' e
  iseqv := ⟨fun f => ⟨_, isIso_refl f⟩, fun ⟨_, h⟩ => ⟨_, h.symm⟩, fun ⟨_, h⟩ ⟨_, h'⟩ =>
    ⟨_, h.trans h'⟩⟩

/-- The **moduli space of stable maps**, as a set: the isomorphism classes. -/
def Moduli (g n d : ℕ) : Type 1 :=
  Quotient (setoid g n d)

/-- The circle acts on the stable maps by turning the sphere. -/
instance : MulAction Circle (StableMap g n d) where
  smul c f :=
    { f with
      toFun := fun x => turn c (f.toFun x)
      mdifferentiable := (mdifferentiable_turn c).comp f.mdifferentiable
      toFun_node := fun k => congrArg (turn c) (f.toFun_node k)
      finite_ncard_ne := (f.finite_ncard_ne.image (turn c)).subset fun q hq =>
        ⟨turn c⁻¹ q, fun h => hq ((congrArg ncard (ext fun x =>
          (show turn c (f.toFun x) = q ↔ f.toFun x = turn c⁻¹ q from
            ⟨fun hx => by rw [← hx, turn_inv_turn], fun hx => by rw [hx, turn_turn_inv]⟩))).trans
              h),
          turn_turn_inv c q⟩
      stable := fun x hx => f.stable x fun y hy => (bijective_turn c).1 (hx y hy) }
  one_smul _ := StableMap.ext rfl (heq_of_eq (funext fun _ => turn_one _))
  mul_smul a b _ := StableMap.ext rfl (heq_of_eq (funext fun _ => turn_mul a b _))

@[simp]
theorem curve_smul (c : Circle) (f : StableMap g n d) : (c • f).curve = f.curve :=
  rfl

@[simp]
theorem smul_toFun (c : Circle) (f : StableMap g n d) (x : f.curve.carrier) :
    (c • f).toFun x = turn c (f.toFun x) :=
  rfl

/-- The circle acts on the isomorphism classes. -/
instance : MulAction Circle (Moduli g n d) where
  smul c := Quotient.map (c • ·) fun _ _ ⟨e, h⟩ =>
    ⟨e, h.1, h.2.1, fun x => congrArg (turn c) (h.2.2 x)⟩
  one_smul := Quotient.ind fun f => congrArg (Quotient.mk _) (one_smul Circle f)
  mul_smul a b := Quotient.ind fun f => congrArg (Quotient.mk _) (mul_smul a b f)

/-- The isomorphism class of a stable map. -/
def toModuli (f : StableMap g n d) : Moduli g n d :=
  Quotient.mk _ f

theorem toModuli_eq_iff : f.toModuli = f'.toModuli ↔ ∃ e, IsIso f f' e :=
  Quotient.eq

theorem smul_toModuli (c : Circle) (f : StableMap g n d) : c • f.toModuli = (c • f).toModuli :=
  rfl

end StableMap

/-- The **fixed locus**: the isomorphism classes of the stable maps that the circle does not
change. -/
def fixedLocus (g n d : ℕ) : Set (StableMap.Moduli g n d) :=
  MulAction.fixedPoints Circle (StableMap.Moduli g n d)

/-- A stable map is fixed when it has, for every `c` in the circle, an automorphism of its domain
that turns it by `c`. -/
theorem toModuli_mem_fixedLocus {g n d : ℕ} {f : StableMap g n d} :
    f.toModuli ∈ fixedLocus g n d ↔ ∀ c : Circle,
      ∃ e : RiemannSurface.Biholomorph f.curve.carrier f.curve.carrier,
        Sym2.map e.toEquiv '' f.curve.nodePairs = f.curve.nodePairs ∧
          (∀ i, e.toEquiv (f.curve.mark i) = f.curve.mark i) ∧
            ∀ x, f.toFun (e.toEquiv x) = turn c (f.toFun x) :=
  forall_congr' fun c => StableMap.toModuli_eq_iff (f := c • f) (f' := f)

end GromovWitten.FixedMaps
