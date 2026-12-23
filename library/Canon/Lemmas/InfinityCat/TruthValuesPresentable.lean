import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal
import Canon.Lemmas.Quasicategory.ChainColimit
import Canon.Lemmas.SSet.ColimitCoconeNerveCat
import Canon.Lemmas.SSet.CommaNerveCat
import Canon.Lemmas.SSet.CompactIso
import Canon.Lemmas.SSet.HomSpaceNerveCatSmall
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Finite powers of the truth values are compactly generated

In the nerve of the category of families of `n` truth values a colimit is a memberwise
disjunction and every object is `κ`-compact for every infinite `κ`: a filtered diagram whose
disjunctions hold at some of the `n` members has one value holding at all of them.  So every
object is the colimit of its own constant filtered diagram of compact objects.  For `n = 1` this
is the underlying infinity-category of the truth values with disjunction, for `n = 0` it is a
point, the underlying infinity-category of the identity of the nerve of pointed finite sets.

## Main results

* `InfinityCat.PropFam.exists_isColimitCocone_fibre`, `InfinityCat.PropFam.exists_small_homSpace`,
  `InfinityCat.PropFam.exists_generators_fibre`.
* `InfinityCat.PropFam.fibreZeroIso`: the point.
-/

universe w v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet
open scoped Cardinal

namespace SSet

variable {K X : SSet.{v}} {p : K ⟶ X}

/-- The legs map of a cocone is the cylinder of the cocone with the factors in the other order. -/
theorem coconeHomotopy_eq_braiding_coconeCylinder (c : (coconeSpace p) _⦋0⦌) :
    coconeHomotopy c = (β_ _ _).hom ≫ coconeCylinder c := by
  have e : (yonedaEquiv.symm (coconeLegs c) : Δ[0] ⟶ (ihom K).obj ((ihom Δ[1]).obj X)) =
      yonedaEquiv.symm c ≫ pullback.fst _ _ :=
    (yonedaEquiv_symm_comp c (pullback.fst _ _)).symm
  have h : coconeHomotopy c = Δ[1] ◁ lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
      uncurry (uncurry (yonedaEquiv.symm c ≫ pullback.fst _ _)) :=
    (congrArg (fun t : Δ[0] ⟶ (ihom K).obj ((ihom Δ[1]).obj X) =>
      Δ[1] ◁ (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ uncurry t) ≫
        (ihom.ev Δ[1]).app X) e).trans
      ((congrArg (· ≫ (ihom.ev Δ[1]).app X) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (uncurry_eq _).symm)))
  rw [h, coconeCylinder, ← Category.assoc]
  congr 1

/-- A constant map of the standard `0`-simplex has a cocone, so the point is filtered. -/
theorem isCardinalFiltered_point (κ : Cardinal.{w}) :
    SSet.IsCardinalFiltered.{w} κ (Δ[0] : SSet.{v}) := by
  refine ⟨ChainColimit.quasicategory_stdSimplex 0, fun A q _ => ?_⟩
  obtain ⟨c, -⟩ := exists_coconeCylinder_eq (p := q) (stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact ⟨c⟩

end SSet

namespace InfinityCat.PropFam

variable {n : ℕ} {K : SSet.{w}} {p : K ⟶ nerve (Fibre.{w} n)}

/-- The memberwise disjunction of the values of a diagram is a colimit of it. -/
theorem exists_isColimitCocone_fibre (p : K ⟶ nerve (Fibre.{w} n)) :
    ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c ∧
      coconeApex c = nerveEquiv.symm
        (⟨fun i => ∃ k, (nerveEquiv (p.app (op ⦋0⦌) k)).mem i⟩ : Fibre.{w} n) := by
  let a : Fibre.{w} n := ⟨fun i => ∃ k, (nerveEquiv (p.app (op ⦋0⦌) k)).mem i⟩
  let α : ∀ k, nerveEquiv (p.app (op ⦋0⦌) k) ⟶ a := fun k => ⟨fun _ h => ⟨k, h⟩⟩
  obtain ⟨H, h₀, h₁, hl⟩ :=
    InfinityCat.exists_cocone_of_legs.{0, w} p a α fun _ => Subsingleton.elim _ _
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq H (nerveEquiv.symm a) h₀ h₁
  refine ⟨c, ?_, hx⟩
  rw [isColimitCocone_nerve_iff_infinityCat.{0, w}, hc, hx,
    InfinityCat.isColimitCocone_nerve_iff_of_legs.{0, w} H h₀ h₁ hl]
  exact fun b β _ => ⟨⟨fun i ⟨k, hk⟩ => (β k).down i hk⟩, fun _ => Subsingleton.elim _ _,
    fun _ _ => Subsingleton.elim _ _⟩

/-- The mapping spaces between families of truth values are small in every universe. -/
theorem exists_small_homSpace (a b : (nerve (Fibre.{w} n)) _⦋0⦌) :
    ∃ (Y : SSet.{w}) (_ : ∀ m, Small.{v} (Y.obj m))
      (f : Y ⟶ homSpace (nerve (Fibre.{w} n)) a b), IsWeakEquivalence f := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective b
  have : Small.{v} (x ⟶ y) := inferInstance
  exact ⟨_, small_homSpace_nerve_obj x y, 𝟙 _, isWeakEquivalence_of_isIso _⟩

/-- Every family of `n` truth values is `κ`-compact for every infinite `κ`. -/
theorem isCardinalCompact_fibre {κ : Cardinal.{v}} (hκ : ℵ₀ ≤ κ) (x : Fibre.{w} n) :
    SSet.IsCardinalCompact.{v} κ (X := nerve (Fibre.{w} n)) (nerveEquiv.symm x) := by
  classical
  intro K _ p c hfil hcol
  have hnull : ∀ (S : SSet.{w}) [S.Finite] (s : S ⟶ K),
      ∃ (a : K _⦋0⦌) (H : S ⊗ Δ[1] ⟶ K), ι₀ ≫ H = s ∧ ι₁ ≫ H = const a := fun S _ s => by
    have := Finite.of_surjective (fun t : S.N =>
      (⟨t.dim, t.simplex, t.nonDegenerate⟩ : Σ m : ℕ, S.nonDegenerate m))
        fun t => ⟨SSet.N.mk t.2.1 t.2.2, rfl⟩
    obtain ⟨d⟩ := hfil.2 S s (lt_of_lt_of_le
      (Cardinal.lift_lt_aleph0.2 (Cardinal.lt_aleph0_of_finite _))
      (Cardinal.aleph0_le_lift.2 hκ))
    exact ⟨coconeApex d, coconeCylinder d, ι₀_coconeCylinder d, ι₁_coconeCylinder d⟩
  obtain ⟨a, α, ha, hα, -⟩ := InfinityCat.exists_legs_of_cocone.{0, w} (coconeCylinder c)
    (ι₀_coconeCylinder c) (coconeApex c) (ι₁_coconeCylinder c)
  have hc := (isColimitCocone_nerve_iff_infinityCat.{0, w} c).1 hcol
  rw [ha] at hc
  obtain ⟨⟨f⟩, -, -⟩ := (InfinityCat.isColimitCocone_nerve_iff_of_legs.{0, w} (coconeCylinder c)
    (ι₀_coconeCylinder c) ((ι₁_coconeCylinder c).trans (congrArg const ha)) hα).1 hc
      ⟨fun i => ∃ k, (nerveEquiv (p.app (op ⦋0⦌) k)).mem i⟩ (fun k => ⟨fun _ h => ⟨k, h⟩⟩)
      fun _ => Subsingleton.elim _ _
  refine CommaNerveCat.isWeakEquivalence_fst x (coconeHomotopy c) ?_ hnull p ?_ α (fun k => ?_)
    (fun g => ?_) fun k g g' _ => ⟨k, Edge.id k, congrArg (· ≫ _) (Subsingleton.elim g g')⟩
  · rw [coconeHomotopy_eq_braiding_coconeCylinder, ← Category.assoc]
    exact (congrArg (· ≫ coconeCylinder c) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by simp))).trans ((ι₁_coconeCylinder c).trans (congrArg const ha))
  · rw [coconeHomotopy_eq_braiding_coconeCylinder, ← Category.assoc]
    exact (congrArg (· ≫ coconeCylinder c) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by simp))).trans (ι₀_coconeCylinder c)
  · rw [coconeHomotopy_eq_braiding_coconeCylinder]
    exact hα k
  · choose k hk using fun i : {i : Fin n // x.mem i} => f i.1 (g.down i.1 i.2)
    let R : K.Subcomplex := ⨆ i, Subcomplex.range (const (k i) : Δ[0] ⟶ K)
    have : SSet.Finite (R : SSet.{w}) := (finite_iSup_iff _).2 fun _ => inferInstance
    obtain ⟨m, H, h₀, h₁⟩ := hnull R R.ι
    refine ⟨m, ⟨fun i hi => ?_⟩, Subsingleton.elim _ _⟩
    have hmem : k ⟨i, hi⟩ ∈ R.obj (op ⦋0⦌) :=
      le_iSup (fun i => Subcomplex.range (const (k i) : Δ[0] ⟶ K)) ⟨i, hi⟩ _
        ⟨stdSimplex.obj₀Equiv.symm 0, InitialVertex.const_app_zero _ _⟩
    exact (nerve.homEquiv ((show Edge (k ⟨i, hi⟩) m from
      CommaNerveCat.toVertex H h₀ h₁ ⟨k ⟨i, hi⟩, hmem⟩).map p)).down i (hk ⟨i, hi⟩)

/-- The families of `n` truth values form a small set of compact generators. -/
theorem exists_generators_fibre {κ : Cardinal.{v}} (hκ : ℵ₀ ≤ κ) :
    ∃ S : Set ((nerve (Fibre.{w} n)) _⦋0⦌), Small.{v} S ∧
      (∀ s ∈ S, SSet.IsCardinalCompact.{v} κ s) ∧
      ∀ x : (nerve (Fibre.{w} n)) _⦋0⦌, ∃ (K : SSet.{w}) (_ : ∀ m, Small.{v} (K.obj m))
        (p : K ⟶ nerve (Fibre.{w} n)) (c : (coconeSpace p) _⦋0⦌),
        SSet.IsCardinalFiltered.{v} κ K ∧ (∀ k : K _⦋0⦌, p.app _ k ∈ S) ∧
          SSet.IsColimitCocone c ∧ coconeApex c = x := by
  have : Finite (Fibre.{w} n) := Finite.of_injective Fibre.mem fun _ _ => Fibre.ext
  refine ⟨Set.univ, ?_, fun s _ => ?_, fun x => ?_⟩
  · have : Finite ((nerve (Fibre.{w} n)) _⦋0⦌) := Finite.of_equiv _ nerveEquiv.symm
    infer_instance
  · obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective s
    exact isCardinalCompact_fibre hκ y
  · obtain ⟨c, hc, hx⟩ := exists_isColimitCocone_fibre (const x : (Δ[0] : SSet.{w}) ⟶ _)
    refine ⟨Δ[0], fun _ => Countable.toSmall _, _, c, isCardinalFiltered_point κ,
      fun _ => trivial, hc, nerveEquiv.injective (hx.symm ▸ ?_)⟩
    rw [Equiv.apply_symm_apply]
    ext i
    have hv : ∀ k, (const x : (Δ[0] : SSet.{w}) ⟶ _).app (op ⦋0⦌) k = x := fun k =>
      InitialVertex.const_app_zero x k
    simp only [hv]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨stdSimplex.obj₀Equiv.symm 0, h⟩⟩

/-- The nerve of the families of no truth values is the underlying infinity-category of the
identity of the nerve of pointed finite sets: both are points. -/
noncomputable def fibreZeroIso :
    nerve (Fibre.{w} 0) ≅ (underlying (𝟙 NFin.{w}) : SSet.{w}) :=
  have h0 : ∀ {Z : SSet.{w}} (f g : Z ⟶ nerve (Fibre.{w} 0)), f = g := fun f g => by
    apply NatTrans.ext
    funext d
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    induction d using Opposite.rec with | _ d => ?_
    exact CategoryTheory.Functor.ext (F := (f.app _ z : ComposableArrows (Fibre.{w} 0) d.len))
      (G := (g.app _ z : ComposableArrows (Fibre.{w} 0) d.len))
      (fun _ => Fibre.ext (funext fun i => i.elim0)) fun _ _ _ => Subsingleton.elim _ _
  have h1 : ∀ {Z : SSet.{w}} (f g : Z ⟶ (underlying (𝟙 NFin.{w}) : SSet.{w})), f = g :=
    fun f g => by
      ext d z
      exact Subtype.ext (eq_of_mem_ofSimplex_vertex (NFin.pt 1) (f.app d z).2 (g.app d z).2)
  IsTerminal.uniqueUpToIso
    (IsTerminal.ofUniqueHom (fun _ => const (nerveEquiv.symm ⟨fun i => i.elim0⟩)) fun _ _ => h0 _ _)
    (IsTerminal.ofUniqueHom
      (fun _ => const ⟨NFin.pt 1, Subcomplex.mem_ofSimplex_obj _⟩) fun _ _ => h1 _ _)

/-- The underlying infinity-category of the identity of the nerve of pointed finite sets has at
most one map into it from any simplicial set. -/
theorem hom_ext_underlying_id {Z : SSet.{w}} (f g : Z ⟶ (underlying (𝟙 NFin.{w}) : SSet.{w})) :
    f = g := by
  ext d z
  exact Subtype.ext (eq_of_mem_ofSimplex_vertex (NFin.pt 1) (f.app d z).2 (g.app d z).2)

end InfinityCat.PropFam
