/-
The fibres of a torus bundle as real representations of the circle.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.NaturalSum

/-!
# Torus bundles as real bundles with an action of the circle

The sections over a curve with boundary that take values in a real subbundle over the boundary form
a real vector space, on which only the circle of the torus acts.  A torus bundle whose weights are
real numbers has an underlying real bundle with an action of the circle.  We say that its fibres are
given real representations of the circle.

## Main definitions

* `GromovWitten.FixedMaps.NaturalRealRepresentation`: a real representation of the circle for every
  map.
* `GromovWitten.FixedMaps.NaturalRealRepresentation.moving`, `NaturalRealRepresentation.fixed`: the
  part that the circle moves, and that which it fixes.
* `GromovWitten.FixedMaps.NaturalRealRepresentation.pi`, `NaturalRealRepresentation.prod`: direct
  sums.
* `GromovWitten.FixedMaps.NaturalRepresentation.toReal`: a representation of the torus as one of the
  circle.
* `GromovWitten.FixedMaps.TorusBundle.HasRealFibres`: the fibres of a torus bundle.
-/

open GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

variable (Γ m) in
/-- A **natural representation of the circle**: a real vector space for every stable map that is put
together along a numbered graph, with the derivative of an action of the circle, a linear map for
every isomorphism of such maps, and a convergence of vectors over converging maps. -/
structure NaturalRealRepresentation where
  /-- The vector space of a map. -/
  space : AssembledMap Γ m → Type
  [addCommGroup : ∀ A, AddCommGroup (space A)]
  [module : ∀ A, Module ℝ (space A)]
  /-- The derivative of the action of the circle. -/
  generator : ∀ A, Module.End ℝ (space A)
  /-- The linear map of an isomorphism. -/
  map : ∀ {A A' : AssembledMap Γ m}, A.Iso A' → space A →ₗ[ℝ] space A'
  map_generator : ∀ {A A' : AssembledMap Γ m} (I : A.Iso A') (x : space A),
    map I (generator A x) = generator A' (map I x)
  /-- The convergence of vectors over maps `D k` to a vector over a map `A`, if the curves at the
  vertices `v` of the `D k` tend to those of `A` by maps `h v k`. -/
  TendsTo : ∀ {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m},
    (∀ v k, (A.part v).carrier → ((D k).part v).carrier) → (∀ k, space (D k)) → space A → Prop

namespace NaturalRealRepresentation

variable (E : NaturalRealRepresentation Γ m)

instance (A : AssembledMap Γ m) : AddCommGroup (E.space A) :=
  E.addCommGroup A

instance (A : AssembledMap Γ m) : Module ℝ (E.space A) :=
  E.module A

/-- The **part that the circle moves**. -/
def moving : NaturalRealRepresentation Γ m where
  space A := LinearMap.range (E.generator A)
  generator A := (E.generator A).rangeRestrict ∘ₗ Submodule.subtype _
  map {A A'} I := (E.map I).restrict (by
    rintro _ ⟨x, rfl⟩
    exact ⟨E.map I x, (E.map_generator I x).symm⟩)
  map_generator I x := Subtype.ext (E.map_generator I x)
  TendsTo h x x₀ := E.TendsTo h (fun k => (x k).1) x₀.1

/-- The **part that the circle fixes**. -/
def fixed : NaturalRealRepresentation Γ m where
  space A := LinearMap.ker (E.generator A)
  generator A := 0
  map {A A'} I := (E.map I).restrict fun x hx => by
    rw [LinearMap.mem_ker, ← E.map_generator, LinearMap.mem_ker.1 hx, map_zero]
  map_generator I x := map_zero _
  TendsTo h x x₀ := E.TendsTo h (fun k => (x k).1) x₀.1

/-- The **direct sum** of a family of natural representations. -/
def pi {κ : Type} (E : κ → NaturalRealRepresentation Γ m) : NaturalRealRepresentation Γ m where
  space A := ∀ k, (E k).space A
  generator A := LinearMap.pi fun k => (E k).generator A ∘ₗ LinearMap.proj k
  map I := LinearMap.pi fun k => (E k).map I ∘ₗ LinearMap.proj k
  map_generator I x := funext fun k => (E k).map_generator I (x k)
  TendsTo h x x₀ := ∀ k, (E k).TendsTo h (fun i => x i k) (x₀ k)

/-- The direct sum of two natural representations. -/
def prod (E F : NaturalRealRepresentation Γ m) : NaturalRealRepresentation Γ m where
  space A := E.space A × F.space A
  generator A := (E.generator A).prodMap (F.generator A)
  map I := (E.map I).prodMap (F.map I)
  map_generator I x := Prod.ext (E.map_generator I x.1) (F.map_generator I x.2)
  TendsTo h x x₀ := E.TendsTo h (fun i => (x i).1) x₀.1 ∧ F.TendsTo h (fun i => (x i).2) x₀.2

end NaturalRealRepresentation

/-- A representation of the torus, as a **real representation of the circle** in it. -/
def NaturalRepresentation.toReal (E : NaturalRepresentation Γ m) :
    NaturalRealRepresentation Γ m where
  space := E.space
  generator A := (Complex.I • E.action A).restrictScalars ℝ
  map I := (E.map I).restrictScalars ℝ
  map_generator I x := ((E.map I).map_smul _ _).trans (congrArg _ (E.map_action I x))
  TendsTo := E.TendsTo

namespace TorusBundle

/-- The real bundle with an action of the circle that underlies the torus bundle `B` **is the bundle
of the representations** `E`: the weights of `B` are real, and real linear isomorphisms of these
representations and the fibres of `B` respect the circle, the isomorphisms of the maps and the
convergence of vectors. -/
def HasRealFibres (B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m))
    (E : NaturalRealRepresentation Γ m) : Prop :=
  (∀ i, (B.weight i).im = 0) ∧ ∃ ε : ∀ A, E.space A ≃ₗ[ℝ] B.fibre A.part,
    (∀ A x, ε A (E.generator A x) = Complex.I • B.torusAction A.part (ε A x)) ∧
    (∀ {A A' : AssembledMap Γ m} (I : A.Iso A') (x : E.space A),
      ε A' (E.map I x) = B.map I.part I.isNodalIso (ε A x)) ∧
    ∀ {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m}
      {h : ∀ v k, (A.part v).carrier → ((D k).part v).carrier},
      (∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (h v)) →
        ∀ (x : ∀ k, E.space (D k)) (x₀ : E.space A),
          E.TendsTo h x x₀ ↔ B.TendsToVector h (fun k => ε (D k) (x k)) (ε A x₀)

variable {B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}

/-- The fibres of a torus bundle with real weights, as real representations of the circle. -/
theorem HasFibres.toReal {E : NaturalRepresentation Γ m} (hB : B.HasFibres E)
    (hw : ∀ i, (B.weight i).im = 0) : B.HasRealFibres E.toReal := by
  obtain ⟨ε, h1, h2, h3⟩ := hB
  exact ⟨hw, fun A => (ε A).restrictScalars ℝ,
    fun A x => ((ε A).map_smul _ _).trans (congrArg _ (h1 A x)), h2, h3⟩

variable {E F : NaturalRealRepresentation Γ m}

/-- A bundle has the fibres of every isomorphic natural representation. -/
theorem HasRealFibres.congr (hB : B.HasRealFibres E) (φ : ∀ A, F.space A ≃ₗ[ℝ] E.space A)
    (h1 : ∀ A x, φ A (F.generator A x) = E.generator A (φ A x))
    (h2 : ∀ {A A' : AssembledMap Γ m} (I : A.Iso A') x, φ A' (F.map I x) = E.map I (φ A x))
    (h3 : ∀ {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m}
      {h : ∀ v k, (A.part v).carrier → ((D k).part v).carrier},
      (∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (h v)) → ∀ (x : ∀ k, F.space (D k)) x₀,
        F.TendsTo h x x₀ ↔ E.TendsTo h (fun k => φ (D k) (x k)) (φ A x₀)) :
    B.HasRealFibres F := by
  obtain ⟨hw, ε, hε, hε', hε''⟩ := hB
  refine ⟨hw, fun A => φ A ≪≫ₗ ε A, fun A x => ?_, fun I x => ?_, fun H x x₀ =>
    (h3 H x x₀).trans (hε'' H _ _)⟩
  · exact (congrArg (ε A) (h1 A x)).trans (hε A _)
  · exact (congrArg (ε _) (h2 I x)).trans (hε' I _)

/-- The **direct sum** of bundles has the direct sums of their fibres. -/
theorem HasRealFibres.pi {κ : Type} [Fintype κ]
    {B : κ → TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}
    {E : κ → NaturalRealRepresentation Γ m} (hB : ∀ k, (B k).HasRealFibres (E k)) :
    (TorusBundle.pi B).HasRealFibres (.pi E) := by
  choose hw ε h1 h2 h3 using hB
  refine ⟨fun i => hw i.1 i.2, fun A => .piCongrRight (fun k => ε k A) ≪≫ₗ
      (LinearEquiv.piCurry ℝ _).symm, fun A x => funext fun i => congrFun (h1 i.1 A (x i.1)) i.2,
    fun I x => funext fun i => congrFun (h2 i.1 I (x i.1)) i.2, fun H x x₀ => ?_⟩
  exact ⟨fun hx i => (h3 i.1 H _ _).1 (hx i.1) i.2, fun hx k => (h3 k H _ _).2 fun i => hx ⟨k, i⟩⟩

theorem HasRealFibres.sum {B' : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}
    (hB : B.HasRealFibres E) (hB' : B'.HasRealFibres F) :
    (B.sum B').HasRealFibres (E.prod F) := by
  refine (HasRealFibres.pi (B := fun b : Bool => bif b then B' else B)
    (E := fun b : Bool => bif b then F else E) fun b => by cases b <;> assumption).congr (fun A =>
      { toFun := fun x => fun
          | false => x.1
          | true => x.2
        map_add' := fun x y => funext fun b => by cases b <;> rfl
        map_smul' := fun c x => funext fun b => by cases b <;> rfl
        invFun := fun x => (x false, x true)
        left_inv := fun x => rfl
        right_inv := fun x => funext fun b => by cases b <;> rfl })
    (fun A x => funext fun b => by cases b <;> rfl) (fun I x => funext fun b => by cases b <;> rfl)
    fun _ x x₀ => ⟨fun hx b => ?_, fun hx => ⟨hx false, hx true⟩⟩
  cases b
  exacts [hx.1, hx.2]

/-- The bundle of the moving parts. -/
theorem HasRealFibres.moving (hB : B.HasRealFibres E) : B.moving.HasRealFibres E.moving := by
  classical
  obtain ⟨hw, ε, h1, h2, h3⟩ := hB
  have h4 (A x i) : ε A (E.generator A x) i = Complex.I • B.weight i • ε A x i :=
    congrFun (h1 A x) i
  let δ (A : AssembledMap Γ m) : E.moving.space A →ₗ[ℝ] B.moving.fibre A.part :=
    (B.project A.part _).restrictScalars ℝ ∘ₗ (ε A).toLinearMap ∘ₗ Submodule.subtype _
  have h5 (A x) : B.extend A.part _ (δ A x) = ε A x.1 := extend_project fun i hi => by
    obtain ⟨_, x, rfl⟩ := x
    exact (h4 A x i).trans (by rw [not_not.1 hi, zero_smul, smul_zero])
  refine ⟨fun i => hw i.1, fun A => .ofBijective (δ A) ⟨fun x y h => Subtype.ext
      ((ε A).injective ?_), fun q => ?_⟩, fun A x => funext fun i => h4 A x.1 i.1,
    fun I x => funext fun i => congrFun (h2 I x.1) i.1, fun {A D _} H x x₀ => (h3 H _ _).trans ?_⟩
  · rw [← h5, ← h5, h]
  · refine ⟨⟨E.generator A ((ε A).symm (B.extend A.part (B.weight · ≠ 0) fun i =>
      (B.weight i.1)⁻¹ • Complex.I⁻¹ • q i)), LinearMap.mem_range_self _ _⟩,
        funext fun i => (h4 A _ i.1).trans ?_⟩
    rw [LinearEquiv.apply_symm_apply, extend_of_pos i.2]
    exact (congrArg (Complex.I • ·) (smul_inv_smul₀ i.2 _)).trans
      (smul_inv_smul₀ Complex.I_ne_zero _)
  · rw [← tendsToVector_extend_iff]
    exact iff_of_eq (congrArg₂ _ (funext fun k => (h5 (D k) (x k)).symm) (h5 A x₀).symm)

/-- The bundle of the fixed parts. -/
theorem HasRealFibres.fixed (hB : B.HasRealFibres E) :
    (B.restrict fun i => B.weight i = 0).HasRealFibres E.fixed := by
  classical
  obtain ⟨hw, ε, h1, h2, h3⟩ := hB
  have h4 (A x i) : ε A (E.generator A x) i = Complex.I • B.weight i • ε A x i :=
    congrFun (h1 A x) i
  let δ (A : AssembledMap Γ m) :
      E.fixed.space A →ₗ[ℝ] (B.restrict fun i => B.weight i = 0).fibre A.part :=
    (B.project A.part _).restrictScalars ℝ ∘ₗ (ε A).toLinearMap ∘ₗ Submodule.subtype _
  have h5 (A x) : B.extend A.part _ (δ A x) = ε A x.1 := extend_project fun i hi => by
    have h6 := h4 A x.1 i
    rw [LinearMap.mem_ker.1 x.2, map_zero] at h6
    exact (smul_eq_zero.1 ((smul_eq_zero.1 h6.symm).resolve_left Complex.I_ne_zero)).resolve_left hi
  refine ⟨fun i => hw i.1, fun A => .ofBijective (δ A) ⟨fun x y h => Subtype.ext
      ((ε A).injective ?_), fun q => ?_⟩, fun A x => funext fun i => ?_,
    fun I x => funext fun i => congrFun (h2 I x.1) i.1, fun {A D _} H x x₀ => (h3 H _ _).trans ?_⟩
  · rw [← h5, ← h5, h]
  · refine ⟨⟨(ε A).symm (B.extend A.part (B.weight · = 0) q), LinearMap.mem_ker.2
      ((ε A).injective (funext fun i => (h4 A _ i).trans ?_))⟩, ?_⟩
    · rw [LinearEquiv.apply_symm_apply, map_zero]
      by_cases hi : B.weight i = 0
      · rw [hi, zero_smul, smul_zero]
        rfl
      · rw [extend_of_neg hi, smul_zero, smul_zero]
        rfl
    · refine Eq.trans (congrArg (B.project A.part _) ((ε A).apply_symm_apply _)) ?_
      exact project_extend q
  · refine (congrFun (map_zero (δ A)) i).trans (Eq.symm ?_)
    refine (congrArg (fun w : ℂ => Complex.I • w • δ A x i) i.2).trans ?_
    rw [zero_smul, smul_zero]
    rfl
  · rw [← tendsToVector_extend_iff]
    exact iff_of_eq (congrArg₂ _ (funext fun k => (h5 (D k) (x k)).symm) (h5 A x₀).symm)

end TorusBundle

end GromovWitten.FixedMaps
