import Canon.Lemmas.InfinityCat.CardinalFilteredCocone
import Canon.Lemmas.InfinityCat.CompactObjects.FiniteFactor
import Canon.Lemmas.InfinityCat.TruthValuesPresentable
import Canon.Lemmas.SSet.CommaNerve
import Canon.Lemmas.SSet.CommaNerveCat
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Cardinal compactness in the nerve of a preorder

A compact element under the colimit of a filtered diagram lies under a value of the diagram.  In
a preorder with fewer than `κ` elements the values of a `κ`-filtered diagram have an upper bound
among them, so every element is `κ`-compact.

## Main results

* `exists_le_app_of_compact`: compactness gives a value above.
* `isCardinalCompact_nerve_of_mk_lt`: few elements are all compact.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite Limits
open scoped Cardinal

noncomputable section

namespace FoundationalLemmas.TensorPresentable

open InfinityCat

variable {P : Type u} [Preorder P]

/-- The values of a filtered diagram at fewer than `κ` vertices lie under one of its values. -/
theorem exists_forall_app_le {κ : Cardinal.{w}} {K : SSet.{u}}
    (hK : SSet.IsCardinalFiltered.{w} κ K) (p : K ⟶ nerve P) {ι : Type u} (f : ι → K _⦋0⦌)
    (hι : HasCardinalLT ι κ) :
    ∃ k : K _⦋0⦌, ∀ i, nerveEquiv (p.app _ (f i)) ≤ nerveEquiv (p.app _ k) := by
  obtain ⟨g, hg⟩ := DiscreteDiagram.exists_surjective_N ι
  have hg' : Function.Surjective fun t : (DiscreteDiagram.sset ι).N =>
      (⟨t.dim, t.simplex, t.nonDegenerate⟩ :
        Σ n : ℕ, (DiscreteDiagram.sset ι).nonDegenerate n) :=
    fun x => ⟨SSet.N.mk x.2.1 x.2.2, rfl⟩
  obtain ⟨c⟩ := hK.2 (DiscreteDiagram.sset ι) (DiscreteDiagram.hom (C := K) f)
    (hι.of_surjective _ (hg'.comp hg))
  refine ⟨coconeApex c, fun i => ?_⟩
  let e : (Δ[1] : SSet.{u}) ⟶ nerve P :=
    lift (𝟙 _) (const (show (DiscreteDiagram.sset ι) _⦋0⦌ from i)) ≫ coconeHomotopy c ≫ p
  have h0 : e.app _ (stdSimplex.obj₀Equiv.symm 0) = p.app _ (f i) :=
    congrArg (p.app _) ((coconeHomotopy_app_const_zero c _ (fun _ => rfl) _).trans
      (DiscreteDiagram.hom_app_zero (C := K) f i))
  have h1 : e.app _ (stdSimplex.obj₀Equiv.symm 1) = p.app _ (coconeApex c) :=
    congrArg (p.app _) ((coconeHomotopy_app_const_one c _ (fun _ => rfl) _).trans
      (InitialVertex.const_app_zero _ _))
  have hle := nerve_app_zero_le_app_one e
  rwa [h0, h1] at hle

/-- An element that is compact in the nerve and lies under the colimit of a filtered diagram
lies under a value of the diagram. -/
theorem exists_le_app_of_compact {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) {x : P}
    (hx : IsCardinalCompact.{w} κ (X := nerve P) (nerveEquiv.symm x)) {K : SSet.{u}}
    (hsmall : ∀ n, Small.{w} (K.obj n)) {p : K ⟶ nerve P} {c : (coconeSpace p) _⦋0⦌}
    (hK : SSet.IsCardinalFiltered.{w} κ K) (hc : SSet.IsColimitCocone c)
    (hle : x ≤ nerveEquiv (coconeApex c)) : ∃ k : K _⦋0⦌, x ≤ nerveEquiv (p.app _ k) := by
  obtain ⟨k₀⟩ := IsCardinalFiltered.nonempty_vertex hκ hK
  by_contra! hno
  have hx0 : ∀ e : (Δ[0] : SSet.{u}) _⦋0⦌, nerveEquiv ((const (X := Δ[0]) (Y := nerve P)
      (nerveEquiv.symm x)).app _ e) = x := fun e =>
    (congrArg nerveEquiv (InitialVertex.const_app_zero (Y := nerve P) (nerveEquiv.symm x) e)).trans
      (Equiv.apply_symm_apply _ _)
  obtain ⟨w, -⟩ := CommaNerve.exists_comma_vertex (const (X := Δ[0]) (Y := nerve P)
    (nerveEquiv.symm x)) (coconeHomotopy c)
      (stdSimplex.obj₀Equiv.symm 0, (stdSimplex.obj₀Equiv.symm 1, k₀))
      ((hx0 _).trans_le (hle.trans_eq (congrArg nerveEquiv
        ((coconeHomotopy_app_const_one c _ (fun _ => rfl) k₀).trans
          (InitialVertex.const_app_zero _ _))).symm))
  let T := comma.toProd (const (X := Δ[0]) (Y := nerve P) (nerveEquiv.symm x)) (coconeHomotopy c)
  let j : (Δ[0] : SSet.{u}) ⊗ K ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) :=
    Δ[0] ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)
  have hE : IsEmpty ((pullback T j) _⦋0⦌) := by
    refine ⟨fun z => hno ((pullback.snd T j).app _ z).2 ?_⟩
    have hz := CommaNerve.le_of_comma_vertex (const (X := Δ[0]) (Y := nerve P)
      (nerveEquiv.symm x)) (coconeHomotopy c) ((pullback.fst T j).app _ z)
    rw [hx0] at hz
    have hq : (T.app _ ((pullback.fst T j).app _ z)).2 =
        ((const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]).app _ ((pullback.snd T j).app _ z).2,
          ((pullback.snd T j).app _ z).2) :=
      congrArg (fun χ : pullback T j ⟶ (Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ K) =>
        (χ.app (op ⦋0⦌) z).2) (pullback.condition (f := T) (g := j))
    refine hz.trans_eq (congrArg nerveEquiv ?_)
    refine (congrArg ((coconeHomotopy c).app (op ⦋0⦌)) hq).trans ?_
    exact coconeHomotopy_app_const_zero c _ (fun _ => rfl) _
  exact (isEmpty_vertices_of_isWeakEquivalence (hx K hsmall p c hK hc) hE).elim w

/-- In the nerve of a preorder with fewer than `κ` elements every element is `κ`-compact: the
values of a `κ`-filtered diagram have an upper bound among them. -/
theorem isCardinalCompact_nerve_of_mk_lt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hP : Cardinal.mk P < κ)
    (x : P) : IsCardinalCompact.{u} κ (X := nerve P) (nerveEquiv.symm x) := by
  intro K _ p c hK hc
  obtain ⟨a, α, ha, hα, -⟩ := InfinityCat.exists_legs_of_cocone (coconeCylinder c)
    (ι₀_coconeCylinder c) (coconeApex c) (ι₁_coconeCylinder c)
  choose f hf using fun r : Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k) => r.2
  obtain ⟨k₁, hk₁⟩ := exists_forall_app_le hK p f
    ((hasCardinalLT_iff_cardinal_mk_lt _ _).2 ((Cardinal.mk_set_le _).trans_lt hP))
  refine CommaNerveCat.isWeakEquivalence_fst x (coconeHomotopy c) ?_
    (fun S _ s => hK.exists_homotopy_const hκ S s) p ?_ α (fun k => ?_) (fun g => ?_)
    fun k g g' _ => ⟨k, Edge.id k, congrArg (· ≫ _) (Subsingleton.elim g g')⟩
  · rw [coconeHomotopy_eq_braiding_coconeCylinder, ← Category.assoc]
    exact (congrArg (· ≫ coconeCylinder c) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by simp))).trans ((ι₁_coconeCylinder c).trans (congrArg const ha))
  · rw [coconeHomotopy_eq_braiding_coconeCylinder, ← Category.assoc]
    exact (congrArg (· ≫ coconeCylinder c) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by simp))).trans (ι₀_coconeCylinder c)
  · rw [coconeHomotopy_eq_braiding_coconeCylinder]
    exact hα k
  · refine ⟨k₁, homOfLE (((leOfHom g).trans_eq
      ((congrArg nerveEquiv ha).trans (Equiv.apply_symm_apply _ _)).symm).trans ?_),
      Subsingleton.elim _ _⟩
    refine ((isColimitCocone_nerve_iff_isLUB p c).1 hc).2 ?_
    rintro _ ⟨k, rfl⟩
    have := hk₁ ⟨_, k, rfl⟩
    exact (hf ⟨_, k, rfl⟩).ge.trans this

end FoundationalLemmas.TensorPresentable
