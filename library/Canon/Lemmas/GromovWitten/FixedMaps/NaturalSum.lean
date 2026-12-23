/-
Direct sums of natural representations of a torus.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssembledMap

/-!
# Direct sums of natural representations

Direct sums of torus bundles have the direct sums of their fibres.

## Main definitions

* `GromovWitten.FixedMaps.NaturalRepresentation.pi`, `NaturalRepresentation.prod`: direct sums.

## Main results

* `GromovWitten.FixedMaps.TorusBundle.HasFibres.pi`, `TorusBundle.HasFibres.sum`
-/

open GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

/-- The **direct sum** of a family of natural representations. -/
def NaturalRepresentation.pi {κ : Type} (E : κ → NaturalRepresentation Γ m) :
    NaturalRepresentation Γ m where
  space A := ∀ k, (E k).space A
  action A := LinearMap.pi fun k => (E k).action A ∘ₗ LinearMap.proj k
  map I := LinearMap.pi fun k => (E k).map I ∘ₗ LinearMap.proj k
  map_action I x := funext fun k => (E k).map_action I (x k)
  TendsTo h x x₀ := ∀ k, (E k).TendsTo h (fun i => x i k) (x₀ k)

/-- The direct sum of two natural representations. -/
def NaturalRepresentation.prod (E F : NaturalRepresentation Γ m) : NaturalRepresentation Γ m where
  space A := E.space A × F.space A
  action A := (E.action A).prodMap (F.action A)
  map I := (E.map I).prodMap (F.map I)
  map_action I x := Prod.ext (E.map_action I x.1) (F.map_action I x.2)
  TendsTo h x x₀ := E.TendsTo h (fun i => (x i).1) x₀.1 ∧ F.TendsTo h (fun i => (x i).2) x₀.2

namespace TorusBundle

/-- A bundle has the fibres of every isomorphic natural representation. -/
theorem HasFibres.congr {B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}
    {E F : NaturalRepresentation Γ m} (hB : B.HasFibres E) (φ : ∀ A, F.space A ≃ₗ[ℂ] E.space A)
    (h1 : ∀ A x, φ A (F.action A x) = E.action A (φ A x))
    (h2 : ∀ {A A' : AssembledMap Γ m} (I : A.Iso A') x, φ A' (F.map I x) = E.map I (φ A x))
    (h3 : ∀ {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m}
      {h : ∀ v k, (A.part v).carrier → ((D k).part v).carrier} (x : ∀ k, F.space (D k)) x₀,
        F.TendsTo h x x₀ ↔ E.TendsTo h (fun k => φ (D k) (x k)) (φ A x₀)) : B.HasFibres F := by
  obtain ⟨ε, hε, hε', hε''⟩ := hB
  refine ⟨fun A => φ A ≪≫ₗ ε A, fun A x => ?_, fun I x => ?_, fun H x x₀ => (h3 x x₀).trans
    (hε'' H _ _)⟩
  · exact (congrArg (ε A) (h1 A x)).trans (hε A _)
  · exact (congrArg (ε _) (h2 I x)).trans (hε' I _)

/-- The **direct sum** of bundles has the direct sums of their fibres. -/
theorem HasFibres.pi {κ : Type} [Fintype κ]
    {B : κ → TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}
    {E : κ → NaturalRepresentation Γ m} (hB : ∀ k, (B k).HasFibres (E k)) :
    (TorusBundle.pi B).HasFibres (.pi E) := by
  choose ε h1 h2 h3 using hB
  refine ⟨fun A => .piCongrRight (fun k => ε k A) ≪≫ₗ (LinearEquiv.piCurry ℂ _).symm,
    fun A x => funext fun i => congrFun (h1 i.1 A (x i.1)) i.2,
    fun I x => funext fun i => congrFun (h2 i.1 I (x i.1)) i.2, fun H x x₀ => ?_⟩
  exact ⟨fun hx i => (h3 i.1 H _ _).1 (hx i.1) i.2, fun hx k => (h3 k H _ _).2 fun i => hx ⟨k, i⟩⟩

theorem HasFibres.sum {B B' : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}
    {E E' : NaturalRepresentation Γ m} (hB : B.HasFibres E) (hB' : B'.HasFibres E') :
    (B.sum B').HasFibres (E.prod E') := by
  refine (HasFibres.pi (B := fun b : Bool => bif b then B' else B)
    (E := fun b : Bool => bif b then E' else E) fun b => by cases b <;> assumption).congr (fun A =>
      { toFun := fun x => fun
          | false => x.1
          | true => x.2
        map_add' := fun x y => funext fun b => by cases b <;> rfl
        map_smul' := fun c x => funext fun b => by cases b <;> rfl
        invFun := fun x => (x false, x true)
        left_inv := fun x => rfl
        right_inv := fun x => funext fun b => by cases b <;> rfl })
    (fun A x => funext fun b => by cases b <;> rfl) (fun I x => funext fun b => by cases b <;> rfl)
    fun x x₀ => ⟨fun hx b => ?_, fun hx => ⟨hx false, hx true⟩⟩
  cases b
  exacts [hx.1, hx.2]

/-- Summands that are zero may be left out. -/
theorem HasFibres.pi_subtype {κ : Type} {p : κ → Prop} [Fintype {k // p k}]
    {B : {k // p k} → TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}
    {E : κ → NaturalRepresentation Γ m} (hB : ∀ k, (B k).HasFibres (E k))
    (h0 : ∀ k, ¬ p k → ∀ A, Subsingleton ((E k).space A))
    (h1 : ∀ k, ¬ p k → ∀ {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m}
      (h : ∀ v k, (A.part v).carrier → ((D k).part v).carrier), (E k).TendsTo h 0 0) :
    (TorusBundle.pi B).HasFibres (.pi E) := by
  classical
  refine (HasFibres.pi hB).congr (fun A => .ofBijective
    (LinearMap.pi fun k : {k // p k} => LinearMap.proj k.1 :
      (∀ k, (E k).space A) →ₗ[ℂ] ∀ k : {k // p k}, (E k).space A)
        ⟨fun x y hxy => funext fun k => ?_,
        fun y => ⟨fun k => if hk : p k then y ⟨k, hk⟩ else 0, funext fun k => dif_pos k.2⟩⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) fun {A D h} x x₀ => ⟨fun hx k => hx k.1, fun hx k => ?_⟩
  · by_cases hk : p k
    · exact congrFun hxy ⟨k, hk⟩
    · exact (h0 k hk A).elim _ _
  · by_cases hk : p k
    · exact hx ⟨k, hk⟩
    · have h2 : (fun i => x i k) = 0 := funext fun i => (h0 k hk (D i)).elim _ _
      rw [h2, (h0 k hk A).elim (x₀ k) 0]
      exact h1 k hk h

end TorusBundle

end GromovWitten.FixedMaps
