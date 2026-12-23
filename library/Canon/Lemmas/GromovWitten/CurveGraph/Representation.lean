/-
Natural representations of a torus on objects that are made of stable curves.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.EulerUnit
import Canon.Lemmas.GromovWitten.FixedMaps.TorusBundleIso
import Canon.Lemmas.GromovWitten.VirtualClass.PolarVectorLimit

/-!
# Natural representations of a torus

The stable maps that a torus fixes and that have one graph are made of the stable curves at its
vertices.  Such a map has vector spaces on which the torus acts, such as the deformations of its
domain.  They form a bundle over the product of the moduli spaces of the curves, and the Euler class
of this bundle depends on nothing else.

## Main definitions

* `GromovWitten.CurveObjects`: a kind of objects that are made of stable curves.
* `GromovWitten.CurveObjects.Representation`: a representation of the torus for every object.
* `GromovWitten.CurveObjects.Representation.HasBundle`: the bundle of these representations.

## Main results

* `GromovWitten.CurveObjects.Representation.HasBundle.exists_isIso`: there is only one such bundle.
* `GromovWitten.CurveObjects.Representation.HasBundle.eulerClass_eq`
-/

open Filter GromovWitten.FixedMaps StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

/-- A **kind of objects that are made of stable curves**, such as the stable maps that are put
together along one graph.  Every object has a stable curve at each vertex, and an isomorphism of
objects contains isomorphisms of these curves. -/
structure CurveObjects {V : Type} (g n : V → ℕ) where
  /-- The objects. -/
  Obj : Type 1
  /-- The stable curves of an object. -/
  part : Obj → ∀ v, StableNodalCurve (g v) (n v)
  /-- The isomorphisms of objects. -/
  Iso : Obj → Obj → Type
  /-- The isomorphisms of the curves. -/
  isoPart : ∀ {A A' : Obj}, Iso A A' → ∀ v,
    RiemannSurface.Biholomorph (part A v).carrier (part A' v).carrier
  isNodalIso : ∀ {A A' : Obj} (I : Iso A A') (v), IsNodalIso (part A v) (part A' v) (isoPart I v)

namespace CurveObjects

variable {V : Type} {g n : V → ℕ}

/-- All curves and all their isomorphisms occur. -/
structure IsFull (𝒜 : CurveObjects g n) : Prop where
  exists_part_eq : ∀ C, ∃ A, 𝒜.part A = C
  exists_isoPart_eq : ∀ {A A'}
    (e : ∀ v, RiemannSurface.Biholomorph (𝒜.part A v).carrier (𝒜.part A' v).carrier),
    (∀ v, IsNodalIso (𝒜.part A v) (𝒜.part A' v) (e v)) → ∃ I : 𝒜.Iso A A', 𝒜.isoPart I = e

/-- A **natural representation of the torus**: a vector space for every object of the kind `𝒜`, with
an endomorphism by which the torus acts, a linear map for every isomorphism of objects, and a
convergence of vectors over converging objects. -/
structure Representation (𝒜 : CurveObjects g n) where
  /-- The vector space of an object. -/
  space : 𝒜.Obj → Type
  [addCommGroup : ∀ A, AddCommGroup (space A)]
  [module : ∀ A, Module ℂ (space A)]
  /-- The action of the torus. -/
  action : ∀ A, Module.End ℂ (space A)
  /-- The linear map of an isomorphism. -/
  map : ∀ {A A' : 𝒜.Obj}, 𝒜.Iso A A' → space A →ₗ[ℂ] space A'
  map_action : ∀ {A A' : 𝒜.Obj} (I : 𝒜.Iso A A') (x : space A),
    map I (action A x) = action A' (map I x)
  /-- The convergence of vectors over objects `D k` to a vector over an object `A`, if the curves at
  the vertices `v` of the `D k` tend to those of `A` by maps `h v k`. -/
  TendsTo : ∀ {A : 𝒜.Obj} {D : ℕ → 𝒜.Obj},
    (∀ v k, (𝒜.part A v).carrier → (𝒜.part (D k) v).carrier) → (∀ k, space (D k)) → space A → Prop

namespace Representation

variable {𝒜 : CurveObjects g n} (E F : 𝒜.Representation)

instance (A : 𝒜.Obj) : AddCommGroup (E.space A) :=
  E.addCommGroup A

instance (A : 𝒜.Obj) : Module ℂ (E.space A) :=
  E.module A

/-- The **part that the torus moves**: the range of its action.  If this is diagonalisable, it is
the sum of the spaces of the weights that are not `0`. -/
def moving : 𝒜.Representation where
  space A := LinearMap.range (E.action A)
  action A := (E.action A).rangeRestrict ∘ₗ Submodule.subtype _
  map {A A'} I := (E.map I).restrict (by
    rintro _ ⟨x, rfl⟩
    exact ⟨E.map I x, (E.map_action I x).symm⟩)
  map_action I x := Subtype.ext (E.map_action I x)
  TendsTo h x x₀ := E.TendsTo h (fun k => (x k).1) x₀.1

/-- The **part that the torus does not move**: the kernel of its action. -/
def fixed : 𝒜.Representation where
  space A := LinearMap.ker (E.action A)
  action A := 0
  map {A A'} I := (E.map I).restrict fun x hx => by
    rw [LinearMap.mem_ker, ← E.map_action, LinearMap.mem_ker.1 hx, map_zero]
  map_action I x := map_zero _
  TendsTo h x x₀ := E.TendsTo h (fun k => (x k).1) x₀.1

variable (𝒜) in
/-- A constant line on which the torus acts with the weight `w`. -/
def line (w : ℂ) : 𝒜.Representation where
  space _ := ℂ
  action _ := w • LinearMap.id
  map _ := LinearMap.id
  map_action _ _ := rfl
  TendsTo _ x x₀ := Tendsto x atTop (nhds x₀)

/-- The **direct sum** of a family of natural representations. -/
def pi {κ : Type} (E : κ → 𝒜.Representation) : 𝒜.Representation where
  space A := ∀ k, (E k).space A
  action A := LinearMap.pi fun k => (E k).action A ∘ₗ LinearMap.proj k
  map I := LinearMap.pi fun k => (E k).map I ∘ₗ LinearMap.proj k
  map_action I x := funext fun k => (E k).map_action I (x k)
  TendsTo h x x₀ := ∀ k, (E k).TendsTo h (fun i => x i k) (x₀ k)

/-- The direct sum of two natural representations. -/
def prod : 𝒜.Representation where
  space A := E.space A × F.space A
  action A := (E.action A).prodMap (F.action A)
  map I := (E.map I).prodMap (F.map I)
  map_action I x := Prod.ext (E.map_action I x.1) (F.map_action I x.2)
  TendsTo h x x₀ := E.TendsTo h (fun i => (x i).1) x₀.1 ∧ F.TendsTo h (fun i => (x i).2) x₀.2

/-- The torus bundle `B` **is the bundle of the representations** `E`: linear isomorphisms of these
and the fibres of `B` respect the torus, the isomorphisms of the objects and the convergence of
vectors.  So `E` determines `B` up to isomorphism (`HasBundle.exists_isIso`). -/
def HasBundle (B : TorusBundle g n) : Prop :=
  ∃ ε : ∀ A, E.space A ≃ₗ[ℂ] B.fibre (𝒜.part A),
    (∀ A x, ε A (E.action A x) = B.torusAction (𝒜.part A) (ε A x)) ∧
    (∀ {A A' : 𝒜.Obj} (I : 𝒜.Iso A A') (x : E.space A),
      ε A' (E.map I x) = B.map (𝒜.isoPart I) (𝒜.isNodalIso I) (ε A x)) ∧
    ∀ {A : 𝒜.Obj} {D : ℕ → 𝒜.Obj} {h : ∀ v k, (𝒜.part A v).carrier → (𝒜.part (D k) v).carrier},
      (∀ v, IsNearLimit (𝒜.part A v) (fun k => 𝒜.part (D k) v) (h v)) →
        ∀ (x : ∀ k, E.space (D k)) (x₀ : E.space A),
          E.TendsTo h x x₀ ↔ B.TendsToVector h (fun k => ε (D k) (x k)) (ε A x₀)

variable {E F} {B B' : TorusBundle g n}

namespace HasBundle

/-- The bundle of the moving parts. -/
theorem moving (hB : E.HasBundle B) : E.moving.HasBundle B.moving := by
  classical
  obtain ⟨ε, h1, h2, h3⟩ := hB
  have h4 (A x i) : ε A (E.action A x) i = B.weight i • ε A x i := congrFun (h1 A x) i
  let δ (A : 𝒜.Obj) : E.moving.space A →ₗ[ℂ] B.moving.fibre (𝒜.part A) :=
    B.project (𝒜.part A) _ ∘ₗ (ε A).toLinearMap ∘ₗ Submodule.subtype _
  have h5 (A x) : B.extend (𝒜.part A) _ (δ A x) = ε A x.1 :=
    TorusBundle.extend_project fun i hi => by
      obtain ⟨_, x, rfl⟩ := x
      exact (h4 A x i).trans (by rw [not_not.1 hi, zero_smul])
  refine ⟨fun A => .ofBijective (δ A) ⟨fun x y h => Subtype.ext ((ε A).injective ?_), fun q => ?_⟩,
    fun A x => funext fun i => h4 A x.1 i.1, fun I x => funext fun i => congrFun (h2 I x.1) i.1,
    fun {A D _} H x x₀ => (h3 H _ _).trans ?_⟩
  · rw [← h5, ← h5, h]
  · refine ⟨⟨E.action A ((ε A).symm (B.extend (𝒜.part A) (B.weight · ≠ 0) fun i =>
      (B.weight i.1)⁻¹ • q i)), LinearMap.mem_range_self _ _⟩,
        funext fun i => (h4 A _ i.1).trans ?_⟩
    rw [LinearEquiv.apply_symm_apply, TorusBundle.extend_of_pos i.2]
    exact smul_inv_smul₀ i.2 _
  · rw [← TorusBundle.tendsToVector_extend_iff]
    exact iff_of_eq (congrArg₂ _ (funext fun k => (h5 (D k) (x k)).symm) (h5 A x₀).symm)

/-- Isomorphic natural representations have the same bundle. -/
theorem congr (hB : E.HasBundle B) (φ : ∀ A, F.space A ≃ₗ[ℂ] E.space A)
    (h1 : ∀ A x, φ A (F.action A x) = E.action A (φ A x))
    (h2 : ∀ {A A' : 𝒜.Obj} (I : 𝒜.Iso A A') x, φ A' (F.map I x) = E.map I (φ A x))
    (h3 : ∀ {A : 𝒜.Obj} {D : ℕ → 𝒜.Obj}
      {h : ∀ v k, (𝒜.part A v).carrier → (𝒜.part (D k) v).carrier},
      (∀ v, IsNearLimit (𝒜.part A v) (fun k => 𝒜.part (D k) v) (h v)) →
        ∀ (x : ∀ k, F.space (D k)) x₀,
          F.TendsTo h x x₀ ↔ E.TendsTo h (fun k => φ (D k) (x k)) (φ A x₀)) : F.HasBundle B := by
  obtain ⟨ε, hε, hε', hε''⟩ := hB
  refine ⟨fun A => φ A ≪≫ₗ ε A, fun A x => ?_, fun I x => ?_, fun H x x₀ => (h3 H x x₀).trans
    (hε'' H _ _)⟩
  · exact (congrArg (ε A) (h1 A x)).trans (hε A _)
  · exact (congrArg (ε _) (h2 I x)).trans (hε' I _)

/-- The **direct sum** of bundles is the bundle of the direct sums. -/
theorem pi {κ : Type} [Fintype κ] {B : κ → TorusBundle g n} {E : κ → 𝒜.Representation}
    (hB : ∀ k, (E k).HasBundle (B k)) :
    (Representation.pi E).HasBundle (TorusBundle.pi B) := by
  choose ε h1 h2 h3 using hB
  refine ⟨fun A => .piCongrRight (fun k => ε k A) ≪≫ₗ (LinearEquiv.piCurry ℂ _).symm,
    fun A x => funext fun i => congrFun (h1 i.1 A (x i.1)) i.2,
    fun I x => funext fun i => congrFun (h2 i.1 I (x i.1)) i.2, fun H x x₀ => ?_⟩
  exact ⟨fun hx i => (h3 i.1 H _ _).1 (hx i.1) i.2, fun hx k => (h3 k H _ _).2 fun i => hx ⟨k, i⟩⟩

theorem prod (hB : E.HasBundle B) (hB' : F.HasBundle B') : (E.prod F).HasBundle (B.sum B') := by
  refine (HasBundle.pi (B := fun b : Bool => bif b then B' else B)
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
    fun H x x₀ => ⟨fun hx b => ?_, fun hx => ⟨hx false, hx true⟩⟩
  cases b
  exacts [hx.1, hx.2]

/-- One curve bundle with a weight. -/
theorem single {v : V} {ι : Type} [Fintype ι] {L : CurveBundle (g v) (n v) fun _ : ι => 1} {u : ℂ}
    (ε : ∀ A, E.space A ≃ₗ[ℂ] L.fibre (𝒜.part A v)) (h1 : ∀ A x, ε A (E.action A x) = u • ε A x)
    (h2 : ∀ {A A' : 𝒜.Obj} (I : 𝒜.Iso A A') (x : E.space A),
      ε A' (E.map I x) = L.map (𝒜.isoPart I v) (𝒜.isNodalIso I v) (ε A x))
    (h3 : ∀ {A : 𝒜.Obj} {D : ℕ → 𝒜.Obj}
      {h : ∀ v k, (𝒜.part A v).carrier → (𝒜.part (D k) v).carrier},
      (∀ v, IsNearLimit (𝒜.part A v) (fun k => 𝒜.part (D k) v) (h v)) → ∀ x x₀,
        E.TendsTo h x x₀ ↔ L.TendsToVector (h v) (fun k => ε (D k) (x k)) (ε A x₀)) :
    E.HasBundle (.single v L u) :=
  ⟨fun A => ε A ≪≫ₗ (LinearEquiv.funUnique Unit ℂ _).symm, fun A x => funext fun _ => h1 A x,
    fun I x => funext fun _ => h2 I x, fun H x x₀ =>
      (h3 H x x₀).trans ⟨fun h _ => h, fun h => h ()⟩⟩

variable (𝒜) in
theorem line (v : V) (w : ℂ) : (Representation.line 𝒜 w).HasBundle (.line v w) :=
  .single (fun _ => (LinearEquiv.funUnique Unit ℂ ℂ).symm) (fun _ _ => rfl) (fun _ _ => rfl)
    fun H _ _ => Iff.symm ((CurveBundle.tendsToVector_trivial_iff (H _)).trans
      (tendsto_pi_nhds.trans ⟨fun h => h (), fun h _ => h⟩))

/-- **There is only one bundle** of the representations, up to isomorphism. -/
theorem exists_isIso (h𝒜 : 𝒜.IsFull) (hB : E.HasBundle B) (hB' : E.HasBundle B') :
    ∃ δ : ∀ C, B.fibre C ≃ₗ[ℂ] B'.fibre C, TorusBundle.IsIso δ := by
  obtain ⟨ε, h1, h2, h3⟩ := hB
  obtain ⟨ε', h1', h2', h3'⟩ := hB'
  let δ {C} (A : {A // 𝒜.part A = C}) : B.fibre C ≃ₗ[ℂ] B'.fibre C :=
    A.2 ▸ (ε A.1).symm ≪≫ₗ ε' A.1
  have h4 {C} {D : ℕ → ∀ v, StableNodalCurve (g v) (n v)}
      {h : ∀ v k, (C v).carrier → (D k v).carrier} {a} (ha : 𝒜.part a = C) {b : ℕ → 𝒜.Obj}
      (hb : ∀ k, 𝒜.part (b k) = D k) (H : ∀ v, IsNearLimit (C v) (fun k => D k v) (h v)) (x x₀) :
      B'.TendsToVector h (fun k => δ ⟨b k, hb k⟩ (x k)) (δ ⟨a, ha⟩ x₀) ↔
        B.TendsToVector h x x₀ := by
    subst ha
    obtain rfl := funext hb
    have h5 := h3' (A := a) (D := b) H (fun k => (ε (b k)).symm (x k)) ((ε a).symm x₀)
    rw [h3 H] at h5
    simpa [δ] using h5.symm
  choose A hA using h𝒜.exists_part_eq
  refine ⟨fun C => δ ⟨A C, hA C⟩, fun C x => ?_, fun {C C'} u hu x => ?_,
    fun {C D k} H x x₀ => h4 (hA C) (fun k => hA (D k)) H x x₀⟩
  · generalize (⟨A C, hA C⟩ : {A // 𝒜.part A = C}) = a
    obtain ⟨a, rfl⟩ := a
    obtain ⟨y, rfl⟩ := (ε a).surjective x
    rw [← h1 a y]
    simpa [δ] using h1' a y
  · generalize (⟨A C, hA C⟩ : {A // 𝒜.part A = C}) = a
    generalize (⟨A C', hA C'⟩ : {A // 𝒜.part A = C'}) = a'
    obtain ⟨a, rfl⟩ := a
    obtain ⟨a', rfl⟩ := a'
    obtain ⟨I, rfl⟩ := h𝒜.exists_isoPart_eq u hu
    obtain ⟨y, rfl⟩ := (ε a).surjective x
    rw [← h2 I y]
    simpa [δ] using h2' I y

/-- **Torus bundles of the same representations have the same equivariant Euler class.** -/
theorem eulerClass_eq [Fintype V] (h𝒜 : 𝒜.IsFull) (hB : E.HasBundle B) (hB' : E.HasBundle B')
    (hg : ∀ v, 2 < 2 * g v + n v) : B.eulerClass hg = B'.eulerClass hg := by
  obtain ⟨δ, hδ⟩ := hB.exists_isIso h𝒜 hB'
  exact hδ.eulerClass_eq hg

end HasBundle

end Representation

end CurveObjects

end GromovWitten
