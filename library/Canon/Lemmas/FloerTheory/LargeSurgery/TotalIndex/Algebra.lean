/-
The index of a locally nilpotent variable in exact triangles, and of modules over polynomials.
-/
import Canon.Lemmas.NegativeDefiniteFilling.TriangleRank
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The number of towers in an exact triangle

For a locally nilpotent endomorphism with finite kernel and cokernel the index is not negative:
on a divisible part of finite codimension it is onto.  So in an exact triangle each index is at
most the sum of the other two.  The variable of a module over `K[X]` is an endomorphism over `K`,
whose index is the same on isomorphic modules.

## Main results

* `FloerTheory.LargeSurgery.index_nonneg`: the index is not negative.
* `FloerTheory.LargeSurgery.index_le_add`: subadditivity in exact triangles.
* `FloerTheory.LargeSurgery.variableEnd`: the variable, `variableIndex`: its index.
-/

open scoped Polynomial
open Function Module Polynomial FloerAnalysis FloerAnalysis.IndexAdditivity
  FloerAnalysis.TriangleRank

noncomputable section

namespace FloerTheory.LargeSurgery

variable {K : Type*} [Field K] {A B Z : Type*} [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [AddCommGroup Z] [Module K Z]
  {u : Module.End K A} {v : Module.End K B} {w : Module.End K Z}

/-- **A locally nilpotent endomorphism of finite index has index at least zero.** -/
theorem index_nonneg (hu : HasFiniteIndex u) (hnil : ∀ a, ∃ n : ℕ, (u ^ n) a = 0) :
    0 ≤ u.index := by
  have := hu.1
  obtain ⟨D, hQ, hinv, hdiv⟩ := exists_divisible hu hnil
  let uD : Module.End K D := u.restrict hinv
  let uQ : Module.End K (A ⧸ D) := Submodule.mapQ _ _ u fun a ha => hinv a ha
  have hsurj : Surjective uD := fun ⟨a, ha⟩ => by
    obtain ⟨z, hz, rfl⟩ := hdiv a ha
    exact ⟨⟨z, hz⟩, rfl⟩
  have hker : FiniteDimensional K (LinearMap.ker uD) := by
    let j : LinearMap.ker uD →ₗ[K] LinearMap.ker u :=
      D.subtype.restrict fun x hx => congrArg Subtype.val (LinearMap.mem_ker.1 hx)
    exact FiniteDimensional.of_injective j fun x y h =>
      Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
  have hfinD : HasFiniteIndex uD :=
    ⟨hker, by rw [LinearMap.range_eq_top.2 hsurj]; infer_instance⟩
  rw [index_eq_add hfinD hu ⟨inferInstance, inferInstance⟩ (i := D.subtype) (p := D.mkQ)
    (u := uD) (v := u) (w := uQ) Subtype.val_injective (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ _) rfl (Submodule.mapQ_mkQ D D u).symm,
    index_eq_zero uQ, add_zero, LinearMap.index_of_surjective hsurj]
  exact Nat.cast_nonneg _

/-- The powers of the endomorphism of a range are those of the target. -/
theorem coe_rangeEnd_pow {f : A →ₗ[K] B} (hf : f ∘ₗ u = v ∘ₗ f) (n : ℕ)
    (b : LinearMap.range f) : ((rangeEnd f hf ^ n) b : B) = (v ^ n) b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
    rfl

/-- **Subadditivity.**  In an exact triangle of locally nilpotent endomorphisms of finite index
the index at a vertex is at most the sum of the other two. -/
theorem index_le_add (hu : HasFiniteIndex u) (hv : HasFiniteIndex v) (hw : HasFiniteIndex w)
    (hnil : ∀ b, ∃ n : ℕ, (v ^ n) b = 0) {f : A →ₗ[K] B} {g : B →ₗ[K] Z} {h : Z →ₗ[K] A}
    (hf : f ∘ₗ u = v ∘ₗ f) (hg : g ∘ₗ v = w ∘ₗ g) (hh : h ∘ₗ w = u ∘ₗ h)
    (hfg : Exact f g) (hgh : Exact g h) (hhf : Exact h f) :
    w.index ≤ u.index + v.index := by
  have e₁ := index_vertex hu hv hw f g hf hg hfg
  have e₂ := index_vertex hv hw hu g h hg hh hgh
  have e₃ := index_vertex hw hu hv h f hh hf hhf
  have h₀ : 0 ≤ (rangeEnd f hf).index :=
    index_nonneg (hasFiniteIndex_rangeEnd hu hv f hf) fun b => by
      obtain ⟨n, hn⟩ := hnil b
      exact ⟨n, Subtype.ext (by rw [coe_rangeEnd_pow, hn, ZeroMemClass.coe_zero])⟩
  omega

/-- The index does not see isomorphisms. -/
theorem index_congr (e : A ≃ₗ[K] B) (h : e.toLinearMap ∘ₗ u = v ∘ₗ e.toLinearMap)
    (hu : HasFiniteIndex u) (hv : HasFiniteIndex v) : u.index = v.index := by
  have h0 : HasFiniteIndex (0 : Module.End K (⊥ : Submodule K B)) :=
    ⟨inferInstance, inferInstance⟩
  have := index_eq_add hu hv h0 (i := e.toLinearMap) (p := (0 : B →ₗ[K] (⊥ : Submodule K B)))
    e.injective (fun x => ⟨0, Subsingleton.elim _ _⟩)
    (fun b => ⟨fun _ => e.surjective b, fun _ => rfl⟩) h (by ext)
  rwa [index_eq_zero (0 : Module.End K (⊥ : Submodule K B)), add_zero, eq_comm] at this

section Variable

variable (K) (V : Type*) [AddCommGroup V] [Module K[X] V]

/-- The variable of a module over `K[X]`, as an endomorphism over `K`. -/
def variableEnd :
    letI : Module K V := Module.compHom V (Polynomial.C : K →+* K[X])
    Module.End K V :=
  letI : Module K V := Module.compHom V (Polynomial.C : K →+* K[X])
  { toFun := fun x => (X : K[X]) • x
    map_add' := fun x y => smul_add _ x y
    map_smul' := fun r x => show (X : K[X]) • (C r • x) = C r • ((X : K[X]) • x) by
      rw [smul_smul, smul_smul, mul_comm] }

/-- The index of the variable: for `HF⁺`, the number of towers. -/
def variableIndex : ℤ :=
  letI : Module K V := Module.compHom V (Polynomial.C : K →+* K[X])
  (variableEnd K V).index

/-- The variable of a module has finite kernel and cokernel over `K`. -/
def VariableHasFiniteIndex : Prop :=
  letI : Module K V := Module.compHom V (Polynomial.C : K →+* K[X])
  HasFiniteIndex (variableEnd K V)

variable {K V}

/-- The powers of the variable. -/
theorem variableEnd_pow_apply (n : ℕ) (x : V) :
    letI : Module K V := Module.compHom V (Polynomial.C : K →+* K[X])
    (variableEnd K V ^ n) x = (X : K[X]) ^ n • x := by
  let : Module K V := Module.compHom V (Polynomial.C : K →+* K[X])
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_smul]; rfl

/-- Isomorphic modules have one index. -/
theorem variableIndex_congr {W : Type*} [AddCommGroup W] [Module K[X] W] (e : V ≃ₗ[K[X]] W)
    (hV : VariableHasFiniteIndex K V) (hW : VariableHasFiniteIndex K W) :
    variableIndex K V = variableIndex K W := by
  let : Module K V := Module.compHom V (Polynomial.C : K →+* K[X])
  let : Module K W := Module.compHom W (Polynomial.C : K →+* K[X])
  let e' : V ≃ₗ[K] W := { e with map_smul' := fun r x => e.map_smul (C r) x }
  exact index_congr e' (LinearMap.ext fun x => e.map_smul X x) hV hW

/-- A map over `K[X]`, over `K`. -/
theorem exists_restrict {W : Type*} [AddCommGroup W] [Module K[X] W] (f : V →ₗ[K[X]] W) :
    letI : Module K V := Module.compHom V (Polynomial.C : K →+* K[X])
    letI : Module K W := Module.compHom W (Polynomial.C : K →+* K[X])
    ∃ f' : V →ₗ[K] W, (∀ x, f' x = f x) ∧
      f' ∘ₗ variableEnd K V = variableEnd K W ∘ₗ f' := by
  let : Module K V := Module.compHom V (Polynomial.C : K →+* K[X])
  let : Module K W := Module.compHom W (Polynomial.C : K →+* K[X])
  exact ⟨{ toFun := f, map_add' := f.map_add, map_smul' := fun r x => f.map_smul (C r) x },
    fun _ => rfl, LinearMap.ext fun x => f.map_smul X x⟩

/-- **Subadditivity for modules.**  In an exact triangle of torsion modules over `K[X]` whose
variable has finite index, one index is at most the sum of the other two. -/
theorem variableIndex_le_add {W U : Type*} [AddCommGroup W] [Module K[X] W] [AddCommGroup U]
    [Module K[X] U] (hV : VariableHasFiniteIndex K V) (hW : VariableHasFiniteIndex K W)
    (hU : VariableHasFiniteIndex K U) (hnil : ∀ x : W, ∃ n : ℕ, (X : K[X]) ^ n • x = 0)
    {f : V →ₗ[K[X]] W} {g : W →ₗ[K[X]] U} {h : U →ₗ[K[X]] V}
    (hfg : Exact f g) (hgh : Exact g h) (hhf : Exact h f) :
    variableIndex K U ≤ variableIndex K V + variableIndex K W := by
  let : Module K V := Module.compHom V (Polynomial.C : K →+* K[X])
  let : Module K W := Module.compHom W (Polynomial.C : K →+* K[X])
  let : Module K U := Module.compHom U (Polynomial.C : K →+* K[X])
  obtain ⟨f', hf', hfu⟩ := exists_restrict f
  obtain ⟨g', hg', hgu⟩ := exists_restrict g
  obtain ⟨h', hh', hhu⟩ := exists_restrict h
  refine index_le_add hV hW hU (fun x => ?_) hfu hgu hhu
    (by rwa [show ⇑f' = f from funext hf', show ⇑g' = g from funext hg'])
    (by rwa [show ⇑g' = g from funext hg', show ⇑h' = h from funext hh'])
    (by rwa [show ⇑h' = h from funext hh', show ⇑f' = f from funext hf'])
  obtain ⟨n, hn⟩ := hnil x
  exact ⟨n, by rw [variableEnd_pow_apply, hn]⟩

end Variable

end FloerTheory.LargeSurgery
