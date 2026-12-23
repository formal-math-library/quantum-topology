import Canon.Lemmas.InfinityCat.SmallClosure
import Mathlib.Logic.UnivLE

/-!
# A small simplicial set containing all those with few cells

For a cardinal `κ` there is a small simplicial set into which every simplicial set with fewer
than `κ` nondegenerate simplices embeds: a simplex of the latter is recorded by the degeneracy
data of all its faces, labelled in a type of cardinality `κ`.  Paired with such an embedding, a
diagram with few cells in a simplicial set `D` becomes a simplicial subset of a product of `D`
with a small simplicial set.

## Main results

* `InfinityCat.exists_small_embedding`: the simplicial set.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- There is a small simplicial set, with simplices in all dimensions, in which every simplicial
set with fewer than `κ` nondegenerate simplices embeds. -/
theorem exists_small_embedding [UnivLE.{w, u}] {κ : Cardinal.{w}} (hκ : κ ≠ 0) :
    ∃ W : SSet.{u}, (∀ d, Small.{w} (W.obj d)) ∧ (∀ d, Nonempty (W.obj d)) ∧
      ∀ A : SSet.{u}, HasCardinalLT (Σ n, A.nonDegenerate n) κ →
        ∃ e : A ⟶ W, Mono e := by
  have : Nonempty κ.out := Cardinal.mk_ne_zero_iff.1 (by rwa [Cardinal.mk_out])
  let Ω₀ : Type w := Σ n : ℕ, Σ m : ℕ, (⦋n⦌ ⟶ ⦋m⦌) × κ.out
  have : Nonempty Ω₀ := ⟨⟨0, 0, 𝟙 _, Classical.arbitrary _⟩⟩
  let Ω : Type u := Shrink.{u} Ω₀
  let W : SSet.{u} :=
    { obj := fun d => ∀ k : SimplexCategoryᵒᵖ, (d ⟶ k) → Ω
      map := fun θ => ↾ fun f k φ => f k (θ ≫ φ)
      map_id := fun d => ConcreteCategory.hom_ext _ _ fun f =>
        funext fun k => funext fun φ => congrArg (f k) (Category.id_comp φ)
      map_comp := fun θ θ' => ConcreteCategory.hom_ext _ _ fun f =>
        funext fun k => funext fun φ => congrArg (f k) (Category.assoc θ θ' φ) }
  have : Small.{w} Ω := ⟨⟨Ω₀, ⟨(equivShrink Ω₀).symm⟩⟩⟩
  have : Nonempty Ω := ⟨equivShrink Ω₀ (Classical.arbitrary _)⟩
  refine ⟨W, fun d => ?_, fun d => ⟨fun _ _ => Classical.arbitrary _⟩, fun A hA => ?_⟩
  · change Small.{w} (∀ k : SimplexCategoryᵒᵖ, (d ⟶ k) → Ω)
    infer_instance
  obtain ⟨ι⟩ : Nonempty ((Σ n, A.nonDegenerate n) ↪ κ.out) := by
    rw [← Cardinal.lift_mk_le', Cardinal.mk_out]
    exact hA.le
  have hdec : ∀ s : Σ n : ℕ, A _⦋n⦌, ∃ t : Σ y : Σ m, A.nonDegenerate m, (⦋s.1⦌ ⟶ ⦋y.1⦌),
      A.map t.2.op t.1.2.1 = s.2 := fun s => by
    obtain ⟨m, φ, -, y, hy⟩ := A.exists_nonDegenerate (n := s.1) s.2
    exact ⟨⟨⟨m, y⟩, φ⟩, hy.symm⟩
  choose t ht using hdec
  let code : (Σ n : ℕ, A _⦋n⦌) → Ω₀ := fun s => ⟨s.1, (t s).1.1, (t s).2, ι (t s).1⟩
  let app : ∀ d, A.obj d → W.obj d := fun d a (k : SimplexCategoryᵒᵖ) φ =>
    equivShrink Ω₀ (code ⟨k.unop.len, A.map φ a⟩)
  let e : A ⟶ W :=
    { app := fun d => ↾ app d
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun a => funext fun (k : SimplexCategoryᵒᵖ) =>
        funext fun φ => congrArg (fun b => equivShrink Ω₀ (code ⟨k.unop.len, b⟩))
          (Functor.map_comp_apply A θ φ a).symm }
  have hinj : ∀ (n : ℕ) (a b : A _⦋n⦌), code ⟨n, a⟩ = code ⟨n, b⟩ → a = b := by
    intro n a b h
    refine ((ht ⟨n, a⟩).symm.trans ?_).trans (ht ⟨n, b⟩)
    revert h
    simp only [code]
    generalize t ⟨n, a⟩ = p, t ⟨n, b⟩ = q
    obtain ⟨⟨m, y⟩, φ⟩ := p
    obtain ⟨⟨m', y'⟩, φ'⟩ := q
    intro h
    have hy := ι.injective (congrArg (fun x : Ω₀ => x.2.2.2) h)
    cases hy
    cases eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2
    rfl
  have : ∀ d, Mono (e.app d) := fun d => by
    rw [CategoryTheory.mono_iff_injective]
    intro a b h
    obtain ⟨⟨n⟩⟩ := d
    have h' := (equivShrink Ω₀).injective (congrFun (congrFun h (op ⦋n⦌)) (𝟙 _))
    rw [Functor.map_id_apply, Functor.map_id_apply] at h'
    exact hinj n a b h'
  exact ⟨e, NatTrans.mono_of_mono_app e⟩

end InfinityCat
