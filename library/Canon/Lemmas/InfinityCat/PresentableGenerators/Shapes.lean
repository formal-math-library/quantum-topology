import Canon.Lemmas.InfinityCat.SmallClosure

/-!
# A small set of shapes

For a cardinal `κ` there is, up to isomorphism, only a small set of simplicial sets with fewer
than `κ` nondegenerate simplices: the simplices of each dimension embed in one small type, and
the simplicial set is recovered from its graphs there.

## Main results

* `InfinityCat.exists_small_shapes`: the small family of shapes.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- The simplices of a simplicial set with fewer than `κ` nondegenerate simplices embed in a type
that depends on `κ` and the dimension only. -/
theorem exists_injective_simplices {κ : Cardinal.{w}} {A : SSet.{u}}
    (hA : HasCardinalLT (Σ n, A.nonDegenerate n) κ) (n : ℕ) :
    ∃ e : A _⦋n⦌ → κ.ord.ToType × Σ m : ℕ, (⦋n⦌ ⟶ ⦋m⦌), Function.Injective e := by
  obtain ⟨ψ⟩ : Nonempty ((Σ m, A.nonDegenerate m) ↪ κ.ord.ToType) := by
    refine Cardinal.lift_mk_le'.1 ?_
    rw [Cardinal.mk_toType, Cardinal.card_ord]
    exact le_of_lt hA
  choose m f hf y hy using fun x : A _⦋n⦌ => A.exists_nonDegenerate x
  have key : ∀ (a b : ℕ) (p : ⦋n⦌ ⟶ ⦋a⦌) (q : ⦋n⦌ ⟶ ⦋b⦌) (s : A.nonDegenerate a)
      (t : A.nonDegenerate b), (⟨a, s⟩ : Σ m, A.nonDegenerate m) = ⟨b, t⟩ →
      (⟨a, p⟩ : Σ m, (⦋n⦌ ⟶ ⦋m⦌)) = ⟨b, q⟩ → A.map p.op s.1 = A.map q.op t.1 := by
    intro a b p q s t h₁ h₂
    obtain ⟨rfl, hst⟩ := Sigma.mk.inj_iff.1 h₁
    obtain ⟨-, hpq⟩ := Sigma.mk.inj_iff.1 h₂
    rw [eq_of_heq hst, eq_of_heq hpq]
  refine ⟨fun x => (ψ ⟨m x, y x⟩, ⟨m x, f x⟩), fun x x' h => ?_⟩
  rw [hy x, hy x']
  exact key _ _ _ _ _ _ (ψ.injective (congrArg Prod.fst h)) (congrArg Prod.snd h)

/-- There is a small family of shapes with fewer than `κ` nondegenerate simplices that meets
every isomorphism class of such simplicial sets. -/
theorem exists_small_shapes (κ : Cardinal.{w}) :
    ∃ (ι : Type w) (T : ι → SSet.{u}),
      (∀ i, HasCardinalLT (Σ n, (T i).nonDegenerate n) κ) ∧
      ∀ A : SSet.{u}, HasCardinalLT (Σ n, A.nonDegenerate n) κ → ∃ i, Nonempty (A ≅ T i) := by
  classical
  let Base : ℕ → Type w := fun n => κ.ord.ToType × Σ m : ℕ, (⦋n⦌ ⟶ ⦋m⦌)
  let Shape := {A : SSet.{u} // HasCardinalLT (Σ n, A.nonDegenerate n) κ}
  choose e he using fun (A : Shape) (n : ℕ) => exists_injective_simplices A.2 n
  let code : Shape → ∀ m n : ℕ, (⦋n⦌ ⟶ ⦋m⦌) → Set (Base m × Base n) := fun A m n f =>
    Set.range fun x : A.1 _⦋m⦌ => (e A m x, e A n (A.1.map f.op x))
  have key : ∀ A B : Shape, code A = code B → Nonempty (A.1 ≅ B.1) := fun A B h => by
    have move_ : ∀ (P Q : Shape), code P = code Q → ∀ n (x : P.1 _⦋n⦌), ∃ y, e Q n y = e P n x :=
      fun P Q h n x => by
        have hx : (e P n x, e P n (P.1.map (𝟙 ⦋n⦌).op x)) ∈ code Q n n (𝟙 _) := h ▸ ⟨x, rfl⟩
        obtain ⟨y, hy⟩ := hx
        exact ⟨y, congrArg Prod.fst hy⟩
    choose φ hφ using move_ A B h
    choose ψ hψ using move_ B A h.symm
    have hnat : ∀ {m n : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (x : A.1 _⦋m⦌),
        φ n (A.1.map f.op x) = B.1.map f.op (φ m x) := fun {m n} f x => by
      have hx : (e A m x, e A n (A.1.map f.op x)) ∈ code B m n f := h ▸ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hx
      obtain rfl : y = φ m x := he B m ((congrArg Prod.fst hy).trans (hφ m x).symm)
      exact he B n ((hφ n _).trans (congrArg Prod.snd hy).symm)
    refine ⟨NatIso.ofComponents (fun d => Equiv.toIso
      { toFun := φ d.unop.len
        invFun := ψ d.unop.len
        left_inv := fun x => he A _ ((hψ _ _).trans (hφ _ x))
        right_inv := fun y => he B _ ((hφ _ _).trans (hψ _ y)) }) fun {d d'} g => ?_⟩
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact hnat g.unop x
  let ι := {c : ∀ m n : ℕ, (⦋n⦌ ⟶ ⦋m⦌) → Set (Base m × Base n) // ∃ A, code A = c}
  refine ⟨ι, fun i => i.2.choose.1, fun i => i.2.choose.2, fun A hA => ?_⟩
  refine ⟨⟨code ⟨A, hA⟩, _, rfl⟩, key ⟨A, hA⟩ _ ?_⟩
  exact (Exists.choose_spec (⟨⟨A, hA⟩, rfl⟩ : ∃ B, code B = code ⟨A, hA⟩)).symm

end InfinityCat
