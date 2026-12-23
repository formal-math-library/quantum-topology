/-
Automorphisms of complexes with a variable are residually finite.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.HomotopyCategory
import Mathlib.Combinatorics.Compactness
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Index
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Residual finiteness of automorphisms of complexes

The automorphisms of a complex in the homotopy category are a residually finite group in two cases.
In the first the complex is finite over a commutative Noetherian ring with finite residue fields,
and Krull's intersection theorem separates endomorphisms.  In the second the variable is nilpotent
at every element and its powers have finite kernels; homotopies on these kernels are put together by
compactness.

## Main results

* `FurtherProofs.FloerNaturality.residuallyFinite_aut_of_finite`: complexes finite over a ring.
* `FurtherProofs.FloerNaturality.residuallyFinite_aut_of_nilpotent`: nilpotent variables.
-/

open CategoryTheory FloerAnalysis FurtherTheory.FloerNaturality
open scoped Polynomial

universe u v w

namespace FurtherProofs.FloerNaturality

/-- The automorphisms of an object are residually finite if homomorphisms from its endomorphisms to
finite monoids separate them from the identity. -/
theorem residuallyFinite_aut {𝒞 : Type u} [Category.{v} 𝒞] {C : 𝒞}
    (h : ∀ φ : End C, φ ≠ 1 →
      ∃ (Q : Type w) (_ : Monoid Q) (_ : Finite Q) (F : End C →* Q), F φ ≠ 1) :
    Group.ResiduallyFinite (Aut C) :=
  Group.residuallyFinite_of_forall_exists_finite_monoidHom fun g hg =>
    have ⟨Q, _, _, F, hF⟩ := h (Aut.toEnd C g) fun e => hg (Iso.ext e)
    ⟨Qˣ, inferInstance, inferInstance, (F.comp (Aut.toEnd C)).toHomUnits,
      fun e => hF (congrArg Units.val e)⟩

/-- **Finite algebras are residually finite**, over a Noetherian ring with finite residue fields. -/
theorem exists_ringHom_apply_ne_zero {T : Type w} {E : Type v} [CommRing T] [IsNoetherianRing T]
    [Ring E] [Algebra T E] [Module.Finite T E] (hT : ∀ m : Ideal T, m.IsMaximal → Finite (T ⧸ m))
    {x : E} (hx : x ≠ 0) : ∃ (Q : Type v) (_ : Ring Q) (_ : Finite Q) (F : E →+* Q), F x ≠ 0 := by
  obtain ⟨m, hm, hxm⟩ := Ideal.exists_le_maximal (Ideal.torsionOf T E x)
    (mt (Ideal.torsionOf_eq_top_iff T x).1 hx)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, x ∉ (m ^ n • ⊤ : Submodule T E) := by
    by_contra! h
    obtain ⟨r, hr⟩ := (m.mem_iInf_smul_pow_eq_bot_iff x).1 (Submodule.mem_iInf _ |>.2 h)
    refine hm.ne_top ((Ideal.eq_top_iff_one m).2 ?_)
    have h1 : 1 - (r : T) ∈ m := hxm (by
      rw [Ideal.mem_torsionOf_iff, sub_smul, one_smul, hr, sub_self])
    simpa using m.add_mem h1 r.2
  let N : Submodule T E := m ^ n • ⊤
  have hl : ∀ (f : E →ₗ[T] E), ∀ y ∈ N, f y ∈ N := fun f y hy =>
    (Submodule.map_smul'' (m ^ n) ⊤ f).le.trans (Submodule.smul_mono le_rfl le_top)
      (Submodule.mem_map_of_mem hy)
  let K : Ideal E :=
    { N.toAddSubmonoid with smul_mem' := fun a y hy => hl (LinearMap.mulLeft T a) y hy }
  have hK : K.IsTwoSided := ⟨fun {y} a hy => hl (LinearMap.mulRight T a) y hy⟩
  have := hT m hm
  have := Ideal.finite_quotient_pow (IsNoetherian.noetherian m) n
  have : Finite (E ⧸ N) := Submodule.finite_quotient_smul _ Module.Finite.fg_top
  refine ⟨E ⧸ K, inferInstance, .of_surjective (N.liftQ (Ideal.Quotient.mkₐ T K).toLinearMap
    fun y hy => Ideal.Quotient.eq_zero_iff_mem.2 hy) fun y => ?_, Ideal.Quotient.mk K,
      fun h => hn (Ideal.Quotient.eq_zero_iff_mem.1 h)⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Submodule.Quotient.mk y, rfl⟩

variable {R : Type u} [CommRing R] {C : VariableComplex.{u, v} R}

/-- **Automorphisms of a complex that is finite over a ring** are residually finite, if the ring is
Noetherian with finite residue fields and all equivariant maps are linear over it. -/
theorem residuallyFinite_aut_of_finite (hδ : Commute C.differential C.variableMap) {T : Type w}
    [CommRing T] [IsNoetherianRing T] [Algebra R T] [Module T C.carrier]
    [IsScalarTower R T C.carrier] [Module.Finite T C.carrier]
    (hT : ∀ m : Ideal T, m.IsMaximal → Finite (T ⧸ m))
    (hC : ∀ θ, Commute θ C.variableMap → ∀ (t : T) v, θ (t • v) = t • θ v) :
    Group.ResiduallyFinite (Aut C) := by
  let lift : ∀ θ, Commute θ C.variableMap → Module.End T C.carrier := fun θ hθ =>
    { θ with map_smul' := hC θ hθ }
  let U := lift C.variableMap (Commute.refl _)
  let δ := lift C.differential hδ
  let Z := Subalgebra.centralizer T {U, δ}
  have hZ : ∀ z : Z, z.1 * U = U * z.1 ∧ z.1 * δ = δ * z.1 := fun z =>
    ⟨(Subalgebra.mem_centralizer_iff T |>.1 z.2 U (by simp)).symm,
      (Subalgebra.mem_centralizer_iff T |>.1 z.2 δ (by simp)).symm⟩
  let B : Ideal Z :=
    { carrier := {b | ∃ H : Module.End T C.carrier, H * U = U * H ∧ b.1 = δ * H + H * δ}
      add_mem' := by
        rintro b b' ⟨H, h, hb⟩ ⟨H', h', hb'⟩
        refine ⟨H + H', by rw [add_mul, mul_add, h, h'], ?_⟩
        rw [Subalgebra.coe_add, hb, hb', mul_add, add_mul]
        abel
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := by
        rintro z b ⟨H, h, hb⟩
        refine ⟨z * H, by rw [mul_assoc, h, ← mul_assoc, (hZ z).1, mul_assoc], ?_⟩
        rw [smul_eq_mul, Subalgebra.coe_mul, hb, mul_add, ← mul_assoc, (hZ z).2, mul_assoc,
          mul_assoc] }
  have hB : B.IsTwoSided := ⟨by
    rintro b z ⟨H, h, hb⟩
    refine ⟨H * z, by rw [mul_assoc, (hZ z).1, ← mul_assoc, h, mul_assoc], ?_⟩
    rw [Subalgebra.coe_mul, hb, add_mul, mul_assoc, mul_assoc, ← (hZ z).2, mul_assoc]⟩
  let toZ : {φ // IsEquivariantChainMap C.variableMap C.differential C.variableMap
      C.differential φ} → Z := fun φ => ⟨lift φ.1 φ.2.1, Subalgebra.mem_centralizer_iff T |>.2 (by
    rintro _ (rfl | rfl)
    · exact LinearMap.ext fun v => (LinearMap.congr_fun φ.2.1 v).symm
    · exact LinearMap.ext fun v => (LinearMap.congr_fun φ.2.2 v).symm)⟩
  let ι : End C →* Z ⧸ B :=
    { toFun := Quotient.lift (fun φ => Ideal.Quotient.mk B (toZ φ)) (by
        rintro φ ψ ⟨-, -, H, hH, e⟩
        exact Ideal.Quotient.eq.2 ⟨lift H hH, LinearMap.ext fun v => LinearMap.congr_fun hH v,
          LinearMap.ext fun v => LinearMap.congr_fun e v⟩)
      map_one' := rfl
      map_mul' := by
        rintro ⟨φ⟩ ⟨ψ⟩
        rfl }
  have : Module.Finite T Z := .of_fg (IsNoetherian.noetherian Z.toSubmodule)
  have : Module.Finite T (Z ⧸ B) := .of_surjective (Ideal.Quotient.mkₐ T B).toLinearMap
    Ideal.Quotient.mk_surjective
  refine residuallyFinite_aut fun φ hφ => ?_
  have hι : ι φ - 1 ≠ 0 := fun h => hφ (by
    induction φ using Quotient.inductionOn with | h φ => ?_
    obtain ⟨H, hH, e⟩ := Ideal.Quotient.eq.1 (sub_eq_zero.1 h)
    exact Quotient.sound ⟨φ.2, .id, H.restrictScalars R, LinearMap.ext fun v =>
      LinearMap.congr_fun hH v, LinearMap.ext fun v => LinearMap.congr_fun e v⟩)
  obtain ⟨Q, _, hQ, F, hF⟩ := exists_ringHom_apply_ne_zero (T := T) hT hι
  exact ⟨Q, inferInstance, hQ, (F : _ →* _).comp ι, fun e => hF (by
    rw [map_sub, map_one, sub_eq_zero]
    exact e)⟩

/-- **Homotopies on the kernels of all powers of the variable give a homotopy**, when these kernels
are finite and cover the module. -/
theorem exists_homotopy_of_forall_ker {M : Type v} [AddCommGroup M] [Module R M]
    {U δ θ : Module.End R M} (hU : ∀ v, ∃ n, (U ^ n) v = 0)
    (hfin : ∀ n, Finite (LinearMap.ker (U ^ n)))
    (h : ∀ n, ∃ H : LinearMap.ker (U ^ n) →ₗ[R] M, ∀ v w : LinearMap.ker (U ^ n),
      (w.1 = U v → H w = U (H v)) ∧ (w.1 = δ v → θ v = δ (H v) + H w)) :
    ∃ H : Module.End R M, H * U = U * H ∧ θ = δ * H + H * δ := by
  choose H hH using h
  choose k hk using hU
  have mem : ∀ {m v}, k v ≤ m → v ∈ LinearMap.ker (U ^ m) := fun {m v} h => by
    rw [LinearMap.mem_ker, ← Nat.sub_add_cancel h, pow_add, Module.End.mul_apply, hk, map_zero]
  have hpow : ∀ m j, ∀ v w : LinearMap.ker (U ^ m), w.1 = (U ^ j) v → H m w = (U ^ j) (H m v) := by
    intro m j
    induction j with
    | zero => exact fun v w e => by rw [Subtype.ext e]; rfl
    | succ j ih =>
      intro v w e
      have hv : U v ∈ LinearMap.ker (U ^ m) := by
        rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply,
          v.2, map_zero]
      rw [pow_succ, Module.End.mul_apply, ← (hH m v ⟨_, hv⟩).1 rfl]
      exact ih ⟨_, hv⟩ w e
  obtain ⟨χ, hχ⟩ := Finset.rado_selection_subtype (β := fun v => LinearMap.ker (U ^ k v))
    fun (s : Finset M) v => ⟨H (s.sup k) ⟨v, mem (Finset.le_sup v.2)⟩, by
      rw [LinearMap.mem_ker, ← hpow (s.sup k) (k v) _ 0 (hk v).symm, map_zero]⟩
  have key : ∀ s : Finset M, ∃ m, ∃ hs : ∀ v ∈ s, v ∈ LinearMap.ker (U ^ m),
      ∀ v (hv : v ∈ s), (χ v : M) = H m ⟨v, hs v hv⟩ := fun s => by
    obtain ⟨t, hst, h⟩ := hχ s
    exact ⟨t.sup k, fun v hv => mem (Finset.le_sup (hst hv)), fun v hv =>
      congrArg Subtype.val (h ⟨v, hv⟩)⟩
  classical
  refine ⟨{ toFun := fun v => χ v, map_add' := fun u v => ?_, map_smul' := fun r v => ?_ },
    LinearMap.ext fun v => ?_, LinearMap.ext fun v => ?_⟩
  · obtain ⟨m, hs, h⟩ := key {u, v, u + v}
    rw [h u (by simp), h v (by simp), h (u + v) (by simp), ← map_add]
    rfl
  · obtain ⟨m, hs, h⟩ := key {v, r • v}
    rw [h v (by simp), h (r • v) (by simp), RingHom.id_apply, ← map_smul]
    rfl
  · obtain ⟨m, hs, h⟩ := key {v, U v}
    show (χ (U v) : M) = U (χ v)
    rw [h v (by simp), h (U v) (by simp)]
    exact (hH m _ _).1 rfl
  · obtain ⟨m, hs, h⟩ := key {v, δ v}
    show θ v = δ (χ v) + χ (δ v)
    rw [h v (by simp), h (δ v) (by simp)]
    exact (hH m ⟨v, hs v (by simp)⟩ ⟨δ v, hs _ (by simp)⟩).2 rfl

/-- **Automorphisms of a complex with a nilpotent variable** are residually finite, if the powers of
the variable have finite kernels and every element lies in one of them. -/
theorem residuallyFinite_aut_of_nilpotent (hδ : Commute C.differential C.variableMap)
    (hU : ∀ v, ∃ n, (C.variableMap ^ n) v = 0)
    (hfin : ∀ n, Finite (LinearMap.ker (C.variableMap ^ n))) : Group.ResiduallyFinite (Aut C) := by
  let N : ℕ → Submodule R C.carrier := fun n => LinearMap.ker (C.variableMap ^ n)
  have hN : ∀ {θ : Module.End R C.carrier}, Commute θ C.variableMap → ∀ n, ∀ v ∈ N n, θ v ∈ N n :=
    fun {θ} hθ n v hv => by
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← (hθ.pow_right n).eq, Module.End.mul_apply,
        LinearMap.mem_ker.1 hv, map_zero]
  let C' : ℕ → VariableComplex.{u, v} R := fun n =>
    { carrier := N n
      variableMap := C.variableMap.restrict (hN (Commute.refl _) n)
      differential := C.differential.restrict (hN hδ n) }
  have hC : ∀ n (φ : {φ // IsEquivariantChainMap C.variableMap C.differential C.variableMap
      C.differential φ}), IsEquivariantChainMap (C' n).variableMap (C' n).differential
        (C' n).variableMap (C' n).differential (φ.1.restrict (hN φ.2.1 n)) := fun n φ =>
    ⟨LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun φ.2.1 v),
      LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun φ.2.2 v)⟩
  let F : ∀ n, End C →* End (C' n) := fun n =>
    { toFun := Quotient.map (fun φ => ⟨_, hC n φ⟩) fun φ ψ h =>
        have ⟨H, hH, e⟩ := h.2.2
        ⟨hC n φ, hC n ψ, H.restrict (hN hH n), LinearMap.ext fun v =>
          Subtype.ext (LinearMap.congr_fun hH v), LinearMap.ext fun v =>
            Subtype.ext (LinearMap.congr_fun e v)⟩
      map_one' := rfl
      map_mul' := by
        rintro ⟨φ⟩ ⟨ψ⟩
        rfl }
  have hC' : ∀ n, Finite (End (C' n)) := fun n => by
    have := hfin n
    have : Finite (Module.End R (N n)) := .of_injective _ DFunLike.coe_injective
    exact Quotient.finite _
  refine residuallyFinite_aut fun φ hφ => ?_
  by_contra! h
  have h1 : ∀ n, F n φ = 1 := fun n => h _ inferInstance (hC' n) (F n)
  induction φ using Quotient.inductionOn with | h φ => ?_
  obtain ⟨H, hH, e⟩ := exists_homotopy_of_forall_ker (θ := φ.1 - 1) hU hfin fun n => by
    obtain ⟨-, -, H, hH, e⟩ := Quotient.exact (h1 n)
    refine ⟨(N n).subtype ∘ₗ H, fun v w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
    · obtain rfl : w = C.variableMap.restrict (hN (Commute.refl _) n) v := Subtype.ext hw
      exact congrArg Subtype.val (LinearMap.congr_fun hH v)
    · obtain rfl : w = C.differential.restrict (hN hδ n) v := Subtype.ext hw
      exact congrArg Subtype.val (LinearMap.congr_fun e v)
  exact hφ (Quotient.sound ⟨φ.2, .id, H, hH, e⟩)

/-- Automorphisms of a complex are residually finite if an endomorphism that commutes with all
equivariant maps spreads finitely many elements over the complex. -/
theorem residuallyFinite_aut_of_spread [Finite R] (hδ : Commute C.differential C.variableMap)
    {V : Module.End R C.carrier} (hV : ∀ θ, Commute θ C.variableMap → Commute θ V)
    {s : Set C.carrier} (hs : s.Finite)
    (hsV : ∀ N : Submodule R C.carrier, s ⊆ N → (∀ v ∈ N, V v ∈ N) → N = ⊤) :
    Group.ResiduallyFinite (Aut C) := by
  let _ : Module R[X] C.carrier := Module.compHom _ (Polynomial.aeval V).toRingHom
  have hsmul : ∀ (p : R[X]) (v : C.carrier), p • v = Polynomial.aeval V p v := fun _ _ => rfl
  have : IsScalarTower R R[X] C.carrier := ⟨fun r p v => by
    rw [hsmul, hsmul, map_smul, LinearMap.smul_apply]⟩
  have : Module.Finite R[X] C.carrier := ⟨⟨hs.toFinset, by
    rw [hs.coe_toFinset, ← Submodule.restrictScalars_eq_top_iff R R[X]]
    refine hsV _ Submodule.subset_span fun v hv => ?_
    have h := (Submodule.span R[X] s).smul_mem Polynomial.X hv
    rwa [hsmul, Polynomial.aeval_X] at h⟩⟩
  refine residuallyFinite_aut_of_finite (T := R[X]) hδ (fun m hm => ?_) fun θ hθ p v => ?_
  · let _ := Ideal.Quotient.field m
    have := finite_of_finite_type_of_isJacobsonRing R (R[X] ⧸ m)
    exact Module.finite_of_finite R
  · have h : Polynomial.aeval V p ∈ Subalgebra.centralizer R {θ} :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 (Subalgebra.mem_centralizer_iff R |>.2 (by
        rintro _ rfl
        exact hV _ hθ))) (Polynomial.aeval_mem_adjoin_singleton R V)
    exact LinearMap.congr_fun (Subalgebra.mem_centralizer_iff R |>.1 h θ rfl) v

end FurtherProofs.FloerNaturality
