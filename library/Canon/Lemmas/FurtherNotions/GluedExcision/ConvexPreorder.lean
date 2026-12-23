import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.SSet.FilteredContractible
import Mathlib.Analysis.Convex.Basic
import Mathlib.Order.Hom.Order

/-!
# Preorders with convex charts

A preorder that is a convex set of points of a finite-dimensional real space, in the coordinatewise
order, and that contains with each point a point strictly below it on the diagonal, has a weakly
contractible nerve: finitely many of its points move to a fixed one along straight lines, and two
positions close to each other lie above a common one.

## Main results

* `FurtherNotions.GluedExcision.isContractible_nerve_of_finite_parts`
* `FurtherNotions.GluedExcision.isContractible_nerve_of_convex`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Topology

namespace FurtherNotions.GluedExcision

variable {K : Type u} [Preorder K]

/-- The nerve of a preorder is weakly contractible if the inclusion of every finite part is joined
to a constant map by a chain of monotone maps, each below or above the next. -/
theorem isContractible_nerve_of_finite_parts
    (hK : ∀ O : Set K, O.Finite → ∃ k : K,
      Relation.EqvGen (· ≤ ·) (OrderHom.Subtype.val (· ∈ O)) (OrderHom.const O k)) :
    SSet.IsContractible (nerve K) := by
  refine isContractible_of_finite_eqvGen_homotopy fun S _ s => ?_
  let O : Set K := Set.range fun x : S _⦋0⦌ =>
    (show ComposableArrows K 0 from s.app _ x).obj 0
  have hO : ∀ {d : SimplexCategoryᵒᵖ} (σ : S.obj d) (i : Fin (d.unop.len + 1)),
      (show ComposableArrows K d.unop.len from s.app d σ).obj i ∈ O := fun {d} σ i => by
    refine ⟨S.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ, ?_⟩
    dsimp only
    rw [NatTrans.naturality_apply]
    rfl
  obtain ⟨k, hk⟩ := hK O (Set.finite_range _)
  let t : S ⟶ nerve O :=
    { app := fun d => ↾fun σ =>
        { obj := fun i => ⟨_, hO σ i⟩
          map := fun f => homOfLE
            (leOfHom ((show ComposableArrows K d.unop.len from s.app d σ).map f)) }
      naturality := fun d d' φ => by
        refine ConcreteCategory.hom_ext _ _ fun σ => ?_
        refine CategoryTheory.Functor.ext (fun i => Subtype.ext ?_)
          fun _ _ _ => Subsingleton.elim _ _
        exact congrArg (fun c : ComposableArrows K d'.unop.len => c.obj i)
          (NatTrans.naturality_apply s φ σ) }
  have ht : t ≫ nerveMap (OrderHom.Subtype.val (· ∈ O)).monotone.functor = s := rfl
  have key : ∀ f g : O →o K, Relation.EqvGen (· ≤ ·) f g →
      Relation.EqvGen (fun a b : S ⟶ nerve K => Nonempty (Homotopy a b))
        (t ≫ nerveMap f.monotone.functor) (t ≫ nerveMap g.monotone.functor) := by
    intro f g h
    induction h with
    | rel f g h =>
      let α : f.monotone.functor ⟶ g.monotone.functor :=
        { app := fun x => homOfLE (h x)
          naturality := fun _ _ _ => Subsingleton.elim _ _ }
      refine .rel _ _ ⟨RelativeMorphism.Homotopy.mk (t ▷ Δ[1] ≫ InfinityCat.nerveHomotopy α) ?_ ?_
        (by ext k ⟨⟨x, hx⟩, _⟩; exact False.elim hx)⟩
      · rw [ι₀_comp_assoc, InfinityCat.ι₀_nerveHomotopy]
        rfl
      · rw [ι₁_comp_assoc, InfinityCat.ι₁_nerveHomotopy]
        rfl
    | refl f => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  refine ⟨nerveEquiv.symm k, ?_⟩
  have := key _ _ hk
  rw [ht] at this
  refine Eq.mp (congrArg (Relation.EqvGen _ s) ?_) this
  refine (congrArg (t ≫ ·) (InfinityCat.nerveMap_const (J := O) k)).trans (comp_const t _)

/-- **A preorder with a convex chart has a weakly contractible nerve.** -/
theorem isContractible_nerve_of_convex [Nonempty K] {ι : Type*} [Finite ι] (e : K → ι → ℝ)
    (he : ∀ x y, x ≤ y ↔ e x ≤ e y) (hc : Convex ℝ (Set.range e))
    (hs : ∀ x, ∃ ε > 0, e x - Function.const ι ε ∈ Set.range e) :
    SSet.IsContractible (nerve K) := by
  obtain ⟨k⟩ := ‹Nonempty K›
  refine isContractible_nerve_of_finite_parts fun O hO => ⟨k, ?_⟩
  have hs' : ∀ x, ∀ᶠ ε in 𝓝[>] (0 : ℝ), e x - Function.const ι ε ∈ Set.range e := fun x => by
    obtain ⟨ε, hε, h⟩ := hs x
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
    have hδ' : δ / ε ≤ 1 := (div_le_one hε).2 hδ.2.le
    convert hc ⟨x, rfl⟩ h (sub_nonneg.2 hδ') (div_nonneg hδ.1.le hε.le) (by ring) using 1
    ext i
    simp only [Pi.sub_apply, Function.const_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  obtain ⟨ε, ⟨hεO, hεk⟩, hε⟩ := (((Filter.eventually_all_finite hO).2 fun x _ => hs' x).and
    (hs' k)).and self_mem_nhdsWithin |>.exists
  obtain ⟨N, hN, hN₀⟩ := (((Filter.eventually_all_finite hO).2 fun x _ =>
    Filter.eventually_all.2 fun i => (tendsto_natCast_atTop_atTop.atTop_mul_const
      (show (0 : ℝ) < ε from hε)).eventually_ge_atTop (e x i - e k i)).and
    (Filter.eventually_gt_atTop 0)).exists
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN₀
  have hle : ∀ s ≤ N, (0 : ℝ) ≤ 1 - s / N := fun s hs =>
    sub_nonneg.2 ((div_le_one hN').2 (Nat.cast_le.2 hs))
  -- the positions after `s` of `N` steps towards `k`, and the points below them on the diagonal
  have hpos : ∀ s ≤ N, ∃ f : O →o K, ∀ x,
      e (f x) = (1 - s / N : ℝ) • e x + (s / N : ℝ) • e k := fun s hs => by
    choose f hf using fun x : O =>
      hc ⟨x, rfl⟩ ⟨k, rfl⟩ (hle s hs) (by positivity) (by ring : (1 - s / N : ℝ) + s / N = 1)
    refine ⟨⟨f, fun x y h => (he _ _).2 ?_⟩, hf⟩
    rw [hf, hf]
    gcongr
    exacts [hle s hs, (he _ _).1 h]
  have hmid : ∀ s ≤ N, ∃ f : O →o K, ∀ x,
      e (f x) = (1 - s / N : ℝ) • e x + (s / N : ℝ) • e k - Function.const ι ε := fun s hs => by
    choose f hf using fun x : O =>
      hc (hεO x x.2) hεk (hle s hs) (by positivity) (by ring : (1 - s / N : ℝ) + s / N = 1)
    have hf' : ∀ x : O, e (f x) =
        (1 - s / N : ℝ) • e x + (s / N : ℝ) • e k - Function.const ι ε := fun x => by
      rw [hf]
      ext i
      simp only [Pi.sub_apply, Function.const_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    refine ⟨⟨f, fun x y h => (he _ _).2 ?_⟩, hf'⟩
    rw [hf', hf']
    gcongr
    exacts [hle s hs, (he _ _).1 h]
  have key : ∀ s ≤ N, ∃ f : O →o K, (∀ x, e (f x) = (1 - s / N : ℝ) • e x + (s / N : ℝ) • e k) ∧
      Relation.EqvGen (· ≤ ·) (OrderHom.Subtype.val (· ∈ O)) f := fun s => by
    induction s with
    | zero => exact fun _ => ⟨OrderHom.Subtype.val _, fun x => by simp, .refl _⟩
    | succ s ih =>
      intro hs
      obtain ⟨f, hf, hr⟩ := ih (Nat.le_of_succ_le hs)
      obtain ⟨m, hm⟩ := hmid s (Nat.le_of_succ_le hs)
      obtain ⟨g, hg⟩ := hpos (s + 1) hs
      refine ⟨g, hg, .trans _ _ _ hr (.trans _ m _ (.symm _ _ (.rel _ _ fun x => (he _ _).2 ?_))
        (.rel _ _ fun x => (he _ _).2 ?_))⟩
      · rw [hf, hm]
        exact sub_le_self _ fun _ => (show (0 : ℝ) < ε from hε).le
      · rw [hm, hg]
        intro i
        have h := (div_le_iff₀' hN').2 (hN x x.2 i)
        simp only [Pi.sub_apply, Function.const_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Nat.cast_succ]
        linear_combination h
  obtain ⟨f, hf, hr⟩ := key N le_rfl
  refine .trans _ _ _ hr (.rel _ _ fun x => (he _ _).2 ?_)
  rw [hf, div_self hN'.ne']
  simp

end FurtherNotions.GluedExcision
