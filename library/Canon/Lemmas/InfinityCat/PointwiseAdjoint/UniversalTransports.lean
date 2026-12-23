import Canon.Lemmas.InfinityCat.PointwiseAdjoint.TransportPair
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.UniversalPairs

/-!
# Universal arrows to restriction from universal arrows to transports

Let restriction `F` of coCartesian sections along `z : Z ⟶ K` have at every vertex `y` of `K` an
initial comma vertex, an arrow `α` out of `y` with a point `w` over its end.  A morphism
`e : x ⟶ F d` is a universal arrow when at each of them its component at `w` is, up to the
comparison of `d` with its transport, a universal arrow to the transport along `α`.

## Main definitions and results

* `InfinityCat.IsUniversalTransport q a α η`: the condition at an arrow.
* `InfinityCat.sectionsAt.isUniversalArrow_of_transports`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

variable {E S K Z T : SSet.{u}}

/-- The vertical arrow `η` into the end of the value of `a` along `α` is, up to the link of that
value with a transport of the start, a universal arrow to the transport along `α`. -/
def IsUniversalTransport (q : E ⟶ S) (a : K ⟶ E) (α : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ K)
    (η : (Δ[1] : SSet.{u}) ⟶ E) : Prop :=
  ∃ (s s' : S _⦋0⦌) (P : (fibre q s : SSet.{u}) ⊗ Δ[1] ⟶ E)
    (F : (fibre q s : SSet.{u}) ⟶ (fibre q s' : SSet.{u})) (A : (fibre q s : SSet.{u}) _⦋0⦌)
    (X D : (fibre q s' : SSet.{u}) _⦋0⦌) (η' : Edge X D) (θ : Edge (F.app _ A) D)
    (e : Edge X (F.app _ A)) (L : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E),
    P ≫ q = snd _ _ ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ α ≫ a ≫ q ∧
      ι₀ ≫ P = (fibre q s).ι ∧
      (∀ x : (fibre q s : SSet.{u}) _⦋0⦌,
        IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ P))) ∧
      F ≫ (fibre q s').ι = ι₁ ≫ P ∧ ι₀ ≫ α ≫ a = SSet.const A.1 ∧
      η'.edge.1 = SSet.yonedaEquiv η ∧
      IsTransportLink q (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ α ≫ a ≫ q)
        (lift (SSet.const A) (𝟙 Δ[1]) ≫ P)
        (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ α ≫ a) L ∧
      θ.edge.1 = SSet.yonedaEquiv (ι₁ ≫ L) ∧
      IsUniversalArrow F e ∧ Nonempty (Edge.CompStruct e θ η')

namespace sectionsAt

variable {q : E ⟶ S} {G : K ⊗ T ⟶ S} {G' : Z ⊗ T ⟶ S} {t : T _⦋0⦌} {z : Z ⟶ K}
  {F : (sectionsAt q G t : SSet.{u}) ⟶ (sectionsAt q G' t : SSet.{u})}
  {x : (sectionsAt q G' t : SSet.{u}) _⦋0⦌} {d : (sectionsAt q G t : SSet.{u}) _⦋0⦌}
  [Quasicategory (sectionsAt q G t : SSet.{u})] [Quasicategory (sectionsAt q G' t : SSet.{u})]

/-- **Universal arrows from transports.**  If every vertex of `K` has an initial comma vertex at
which the component of `e` is a universal arrow to the transport, `e` is a universal arrow to
restriction. -/
theorem isUniversalArrow_of_transports [Quasicategory S] [Quasicategory K]
    (hq : IsCoCartesianFibration q) (hF : Z ◁ F ≫ family q G' t = z ▷ _ ≫ family q G t)
    (e : Edge x (F.app _ d))
    (h : ∀ y : K _⦋0⦌, ∃ (g : Δ[0] ⟶ (ihom Δ[1]).obj K) (w : Δ[0] ⟶ Z)
      (hg : SSet.const y = g ≫ source K) (hw : g ≫ target K = w ≫ z),
      SSet.leftAnodyne (pullback.lift (pullback.lift (𝟙 _) g ((Category.id_comp _).trans hg)) w
        ((pullback.lift_snd_assoc _ _ _ _).trans hw) :
          Δ[0] ⟶ pullback (outArrows (SSet.const y : Δ[0] ⟶ K)).hom z) ∧
        IsUniversalTransport q (value q G t d) (toHomotopy g)
          (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ w ▷ Δ[1] ≫ cylinder e)) :
    IsUniversalArrow F e := by
  refine isUniversalArrow_of_pairsPush hq hF e fun b => ?_
  have := hq.1
  obtain ⟨c, Q, hcQ⟩ := exists_precomposite (b := b) (z := z) hF e
  obtain ⟨hc, hQq, hQ₂, hQ₀, hQ₁⟩ := id hcQ
  refine ⟨c, Q, hcQ, fun y => ?_⟩
  obtain ⟨g, w, hg, hw, hv, s, s', P, F', A, X, D, η, θ, e', L, hP, hP₀, hPc, hF', hA, hη, hL,
    hθ, he', ⟨t'⟩⟩ := h y
  let γ : (Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1] :=
    lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  have hw' : ι₁ ≫ toHomotopy g = w ≫ z := (comp_target g).symm.trans hw
  have hend : ∀ i : Fin 2, (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ γ =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := fun i =>
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by simp [γ])
  have hsymm : (SSet.yonedaEquiv.symm η.edge.1 : (Δ[1] : SSet.{u}) ⟶ E) =
      γ ≫ w ▷ Δ[1] ≫ cylinder e := by rw [hη, Equiv.symm_apply_apply]
  have hX : w ≫ value q G' t x = SSet.const X.1 := by
    have h₀ := congrArg ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ ·) hsymm
    rw [← Category.assoc _ γ, hend] at h₀
    change _ = ι₀ ≫ w ▷ Δ[1] ≫ cylinder e at h₀
    rw [ι₀_comp_assoc, ι₀_cylinder, const_comp, yonedaEquiv_symm_app_vertex_zero] at h₀
    rw [← h₀]
    exact congrArg (fun v => SSet.const v.1) η.src_eq
  have hD : w ≫ z ≫ value q G t d = SSet.const D.1 := by
    have h₁ := congrArg ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ ·) hsymm
    rw [← Category.assoc _ γ, hend] at h₁
    change _ = ι₁ ≫ w ▷ Δ[1] ≫ cylinder e at h₁
    rw [ι₁_comp_assoc, ι₁_cylinder, const_comp, yonedaEquiv_symm_app_vertex_one,
      value_app hF] at h₁
    rw [← h₁]
    exact congrArg (fun v => SSet.const v.1) η.tgt_eq
  have hbase : base G' t = z ≫ base G t := by
    rw [← value_comp (F.app _ d), value_app hF, Category.assoc, value_comp]
  exact isWeakEquivalence_pairsPush_outArrows_of_leftAnodyne
    (sectionArrows.leftFibrations_proj hq (by rw [value_comp, value_comp])
      (isCoCartesianEdge_value d) (isCoCartesianEdge_value b))
    (sectionArrows.leftFibrations_proj hq (by rw [value_comp, value_comp])
      (isCoCartesianEdge_value x) (isCoCartesianEdge_value (F.app _ b)))
    c hc y g w hg hw hv
    (isWeakEquivalence_pairsPush_of_transport hq (by rw [value_comp, value_comp])
      (isCoCartesianEdge_value d) (isCoCartesianEdge_value b) (value_app hF b).symm c hc
      (by rw [hQq, hbase, value_comp]) hQ₂ hQ₀ hQ₁ (toHomotopy g) w hw' P hP hP₀ hPc F' hF'
      hA hX hD η hη L hL θ hθ e' he' t')

end sectionsAt

end InfinityCat
