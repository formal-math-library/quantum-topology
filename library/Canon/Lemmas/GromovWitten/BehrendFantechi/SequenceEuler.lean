/-
Charts that carry the obstruction theory of the stable maps have its Euler classes.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.Differential
import Canon.Lemmas.GromovWitten.BehrendFantechi.Rescaled
import Canon.Lemmas.GromovWitten.BehrendFantechi.TangentObstruction
import Canon.Lemmas.GromovWitten.FixedMaps.DomainHomomorphism
import Canon.Lemmas.GromovWitten.FixedMaps.NormalFibres

/-!
# The Euler classes of a chart of the stable maps

A chart that carries the obstruction theory of the stable maps has the exact sequence

`0 → Aut C → H⁰(C, f^*T) → N → O ⊕ Def C → H¹(C, f^*T) → 0`

for the fibres `N` and `O` of its deformations and obstructions at a fixed map `f` from a curve `C`
to the sphere with the tangent bundle `T`.  It stays exact if `Aut C` and `H⁰(C, f^*T)` are replaced
by the parts that the torus moves.  So the equivariant Euler class of `N` over that of `O` is the
one of the moving part of `H⁰(C, f^*T) + Def C - H¹(C, f^*T) - Aut C`.

## Main result

* `GromovWitten.FixedMaps.GraphObstructionChart.TangentSequence.isOfMaps`
-/

open Function StableMappingClass.Moduli GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

section

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Let an injective map `f` commute with endomorphisms `T` and `T'`, and let only the zero vector
lie both in the range and in the kernel of `T'`.  Then `f` sends only vectors in the range of `T` to
vectors in the range of `T'`. -/
theorem mem_range_of_injective [FiniteDimensional ℂ V] {f : V →ₗ[ℂ] W}
    (hf : Injective f) {T : Module.End ℂ V} {T' : Module.End ℂ W} (h : ∀ x, f (T x) = T' (f x))
    (hT : Disjoint (LinearMap.range T') (LinearMap.ker T')) {x : V}
    (hx : f x ∈ LinearMap.range T') : x ∈ LinearMap.range T := by
  let U : Submodule ℂ V := (LinearMap.range T').comap f
  have hU (y) (hy : y ∈ U) : T y ∈ U := ⟨f y, (h y).symm⟩
  have h1 : Injective (T.restrict hU) := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => Subtype.ext (hf ?_)
    rw [ZeroMemClass.coe_zero, map_zero]
    refine Submodule.disjoint_def.1 hT _ y.2 ?_
    rw [LinearMap.mem_ker, ← h]
    exact (congrArg f (congrArg Subtype.val hy)).trans (map_zero f)
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.1 h1 ⟨x, hx⟩
  exact ⟨y, congrArg Subtype.val hy⟩

/-- Let an exact sequence of maps `f` and `g` commute with endomorphisms, of which the middle one is
injective.  It stays exact if the domain of `f` is replaced by the range of its endomorphism. -/
theorem exists_mem_range_of_exact [FiniteDimensional ℂ W] {U : Type*} [AddCommGroup U] [Module ℂ U]
    {f : V →ₗ[ℂ] W} {g : W →ₗ[ℂ] U} (hfg : Exact f g) {T : Module.End ℂ V} {T' : Module.End ℂ W}
    {T'' : Module.End ℂ U} (h : ∀ x, f (T x) = T' (f x)) (h' : ∀ x, g (T' x) = T'' (g x))
    (hT : Injective T') {y : W} (hy : g y = 0) : ∃ x ∈ LinearMap.range T, f x = y := by
  have hU (y) (hy : y ∈ LinearMap.ker g) : T' y ∈ LinearMap.ker g := by
    rw [LinearMap.mem_ker, h', LinearMap.mem_ker.1 hy, map_zero]
  have h1 : Injective (T'.restrict hU) := fun y z hyz =>
    Subtype.ext (hT (congrArg Subtype.val hyz))
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.1 h1 ⟨y, hy⟩
  obtain ⟨x, hx⟩ := (hfg z.1).1 z.2
  exact ⟨T x, ⟨x, rfl⟩, by rw [h, hx]; exact congrArg Subtype.val hz⟩

end

/-- The fibres of a torus bundle have finite dimension. -/
theorem TorusBundle.HasFibres.finiteDimensional {g d h n a b e : ℕ}
    {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
    {B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)} {E : NaturalRepresentation Γ m}
    (hB : B.HasFibres E) (A : AssembledMap Γ m) : FiniteDimensional ℂ (E.space A) := by
  obtain ⟨ε, -⟩ := hB
  choose φ _ using fun i => (B.bundle i).exists_frame (A.part (B.vertex i))
  exact (ε A ≪≫ₗ .piCongrRight φ).symm.finiteDimensional

/-- The torus acts on the fibres of a torus bundle by a diagonal matrix. -/
theorem TorusBundle.HasFibres.disjoint_range_action {g d h n a b e : ℕ}
    {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
    {B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)} {E : NaturalRepresentation Γ m}
    (hB : B.HasFibres E) (A : AssembledMap Γ m) :
    Disjoint (LinearMap.range (E.action A)) (LinearMap.ker (E.action A)) := by
  obtain ⟨ε, h1, -⟩ := hB
  have h2 (x i) : ε A (E.action A x) i = B.weight i • ε A x i := congrFun (h1 A x) i
  refine Submodule.disjoint_def.2 fun _ hx hy => ?_
  obtain ⟨x, rfl⟩ := hx
  refine (ε A).map_eq_zero_iff.1 (funext fun i => ?_)
  have h3 := (h2 (E.action A x) i).symm.trans (congrFun ((congrArg (ε A) hy).trans (map_zero _)) i)
  rw [h2] at h3 ⊢
  obtain h4 | h4 := smul_eq_zero.1 h3
  · rw [h4, zero_smul]; rfl
  · exact h4

section

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {E F G : NaturalRepresentation Γ m}

/-- Sums of converging vectors converge. -/
theorem TorusBundle.HasFibres.tendsTo_add
    {B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)} (hB : B.HasFibres E)
    {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m}
    {h : ∀ v k, (A.part v).carrier → ((D k).part v).carrier}
    (H : ∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (h v)) {x y : ∀ k, E.space (D k)}
    {x₀ y₀ : E.space A} (hx : E.TendsTo h x x₀) (hy : E.TendsTo h y y₀) :
    E.TendsTo h (fun k => x k + y k) (x₀ + y₀) := by
  have h0 := hB.tendsTo_zero H
  obtain ⟨ε, -, -, h3⟩ := hB
  rw [h3 H] at h0 hx hy ⊢
  simpa using hx.sub (h0.sub hy)

namespace NaturalRepresentation.IsHom

/-- A homomorphism restricts to the moving parts. -/
theorem moving {f : ∀ A, E.space A →ₗ[ℂ] F.space A} (hf : E.IsHom F f) :
    E.moving.IsHom F.moving fun A => (f A).restrict (p := LinearMap.range (E.action A))
      (q := LinearMap.range (F.action A)) (by
        rintro _ ⟨x, rfl⟩
        exact ⟨f A x, (hf.action A x).symm⟩) where
  action A x := Subtype.ext (hf.action A x.1)
  map I x := Subtype.ext (hf.map I x.1)
  tendsTo H _ _ hx := hf.tendsTo H hx

/-- A homomorphism restricts to the moving part of its domain. -/
theorem domRestrict {f : ∀ A, E.space A →ₗ[ℂ] F.space A} (hf : E.IsHom F f) :
    E.moving.IsHom F fun A => (f A).domRestrict (LinearMap.range (E.action A)) where
  action A x := hf.action A x.1
  map I x := hf.map I x.1
  tendsTo H _ _ hx := hf.tendsTo H hx

/-- A pair of homomorphisms is one to the direct sum. -/
theorem prod {f : ∀ A, E.space A →ₗ[ℂ] F.space A} (hf : E.IsHom F f)
    {f' : ∀ A, E.space A →ₗ[ℂ] G.space A} (hf' : E.IsHom G f') :
    E.IsHom (F.prod G) fun A => (f A).prod (f' A) where
  action A x := Prod.ext (hf.action A x) (hf'.action A x)
  map I x := Prod.ext (hf.map I x) (hf'.map I x)
  tendsTo H _ _ hx := ⟨hf.tendsTo H hx, hf'.tendsTo H hx⟩

/-- The sum of two homomorphisms is one of the direct sum. -/
theorem coprod {f : ∀ A, E.space A →ₗ[ℂ] G.space A} (hf : E.IsHom G f)
    {f' : ∀ A, F.space A →ₗ[ℂ] G.space A} (hf' : F.IsHom G f')
    {B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)} (hB : B.HasFibres G) :
    (E.prod F).IsHom G fun A => (f A).coprod (f' A) where
  action A x := (congrArg₂ (· + ·) (hf.action A x.1) (hf'.action A x.2)).trans
    (map_add (G.action A) _ _).symm
  map I x := (congrArg₂ (· + ·) (hf.map I x.1) (hf'.map I x.2)).trans
    (map_add (G.map I) _ _).symm
  tendsTo H _ _ hx := hB.tendsTo_add H (hf.tendsTo H hx.1) (hf'.tendsTo H hx.2)

end NaturalRepresentation.IsHom

end

namespace GraphObstructionChart.TangentSequence

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {hd : 0 < d}
  {K : GraphObstructionChart hd Γ} (S : K.TangentSequence)

/-- The torus fixes only the zero vectors of the deformations. -/
theorem injective_torusAction (C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ ![] v)) :
    Injective (S.deformations.bundle.torusAction C) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨k, hk, h1⟩ := S.deformations.exists_act
  obtain ⟨L, hL⟩ := S.deformations.exists_linear C
  refine L.map_eq_zero_iff.1 ((K.deformations.toFun_mem_range_zero
    (K.deformations.chartAt _).zero_mem).1 (hL x ▸ K.eq_zero_of_act _ fun u _ =>
      (h1 u x).trans (congrArg _ (congrArg _ (funext fun i => ?_)))))
  have h2 : S.deformations.bundle.weight i • x i = 0 := congrFun hx i
  obtain h3 | h3 := smul_eq_zero.1 h2
  · rw [hk, Int.cast_eq_zero] at h3
    rw [h3, zpow_zero, Units.val_one, one_smul]
  · rw [h3, smul_zero]

include S in
/-- **A chart that carries the obstruction theory of the maps has its Euler classes**: the
equivariant Euler class of its deformations over that of its obstructions is the one of the moving
part of `H⁰(C, f^*T) + Def C - H¹(C, f^*T) - Aut C`. -/
theorem isOfMaps : K.IsOfMaps := by
  intro t ht
  have hg := two_lt_numPoints Γ ![]
  have hp : (K.power : ℂ) ≠ 0 := Nat.cast_ne_zero.2 K.power_pos.ne'
  set s := t / K.power
  have hsp : s * K.power = t := div_mul_cancel₀ t hp
  have hs0 : s ≠ 0 := div_ne_zero ht hp
  have hA : Nonempty (AssembledMap Γ ![]) := by
    obtain ⟨C, -⟩ := exists_curves (Γ := Γ) (Classical.arbitrary _)
    obtain ⟨f, i, j, hA⟩ := exists_isAssembly (N := numPoints Γ ![]) (fun _ hv => (if_neg hv).symm)
      (fun v _ => exists_slotVertex_eq_of_pos hd Γ v) C
    exact ⟨⟨C, f, i, j, hA⟩⟩
  have key := TorusBundle.HasFibres.eulerClass_mul_eq_mul hg
    ((hasFibres_autBundle Γ ![] hp).rescale s)
    ((hasFibres_sectionBundle Γ ![] (Or.inr two_pos) K.power K.power).moving.rescale s)
    (S.deformations.bundle.hasFibres_representation.rescale s)
    ((S.obstructions.bundle.hasFibres_representation.sum (hasFibres_defBundle Γ ![] hp)).rescale s)
    ((hasFibres_tangentObstruction Γ ![] K.power).rescale s)
    ((isHom_mapDifferential _).moving.rescale s) (S.ofSections.isHom.domRestrict.rescale s)
    ((S.derivative.isHom.prod S.toDomain.isHom).rescale s)
    ((S.toObstructions.isHom.coprod (isHom_domainObstruction Γ ![] K.power)
      (hasFibres_tangentObstruction Γ ![] K.power)).rescale s) ?_ ?_ ?_ S.exact_derivative
      S.surjective fun _ => True
  · rw [S.obstructions.fromSmall_eval_euler, S.deformations.fromSmall_eval_euler,
      ← Subalgebra.coe_mul, ← Subalgebra.coe_mul]
    refine congrArg Subtype.val ?_
    have h1 (B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ ![])) :
        (B.restrict fun _ => True).eulerClass hg = B.eulerClass hg := by
      classical
      exact (B.eulerClass_restrict hg _).trans (Finset.prod_congr rfl fun _ _ => if_pos trivial)
    rw [h1, h1, h1, h1, h1, TorusBundle.eulerClass_moving_rescale _ hs0, rescale_sectionBundle,
      TorusBundle.rescale_sum, TorusBundle.eulerClass_sum, rescale_defBundle, rescale_autBundle,
      rescale_tangentObstruction, hsp] at key
    linear_combination key
  · exact fun A x y h => Subtype.ext (A.isAssembly.injective_mapDifferential
      (congrArg Subtype.val h))
  · rintro A ⟨x, hx⟩
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨v, rfl⟩ := (S.exact_differential A x).1 h
      have : FiniteDimensional ℂ (RiemannSurface.vectorFieldsVanishing A.map.curve.specialSet) :=
        have : FiniteDimensional ℂ (lineSections A.map.curve.node A.map.toFun 2) :=
          (hasFibres_sectionBundle Γ ![] (Or.inr two_pos) K.power K.power).finiteDimensional A
        .of_injective _ A.isAssembly.injective_mapDifferential
      exact ⟨⟨v, mem_range_of_injective A.isAssembly.injective_mapDifferential
        ((isHom_mapDifferential _).action A) ((hasFibres_sectionBundle Γ ![] (Or.inr two_pos) _
          K.power).disjoint_range_action A) hx⟩, rfl⟩
    · rintro ⟨v, hv⟩
      exact (S.exact_differential A x).2 ⟨v.1, congrArg Subtype.val hv⟩
  · intro A x
    refine ⟨fun h => ?_, ?_⟩
    · have := S.deformations.bundle.hasFibres_representation.finiteDimensional A
      obtain ⟨y, hy, h⟩ := exists_mem_range_of_exact (S.exact_ofSections A)
        (S.ofSections.isHom.action A) ((S.derivative.isHom.prod S.toDomain.isHom).action A)
          (S.injective_torusAction A.part) h
      exact ⟨⟨y, hy⟩, h⟩
    · rintro ⟨v, hv⟩
      exact (S.exact_ofSections A x).2 ⟨v.1, hv⟩

end GraphObstructionChart.TangentSequence

end GromovWitten.FixedMaps
