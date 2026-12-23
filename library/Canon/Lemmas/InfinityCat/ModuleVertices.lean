import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.ModuleUnit.PromotedLiftsFibre
import Canon.Lemmas.InfinityCat.PrRLimits.IsofibrationOp
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Mathlib.Logic.Small.Basic

/-!
# Objects of a module over every family of the algebra

Let `M` lie over the sets with marked points and over an algebra `V`, as a module does or the
domain of bilinear functors.  If over `{1, …, n}` it is equivalent to the product of the families
of `n` objects of the algebra with something that is not empty, every such family is that of an
object of `M`.  Hence the algebra is small if `M` is.

See more: Lurie, *Higher algebra*, Section 4.5.1.

## Main results

* `InfinityCat.exists_vertex_of_segal`, `InfinityCat.small_of_segal`
* `InfinityCat.IsCommutativeModule.small_fibre`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A coCartesian fibration over the sets with marked points that is not empty has objects over
every set. -/
theorem exists_vertex_over_pt {ι : Type} {M : SSet.{u}} {s : M ⟶ NMarked.{u} ι}
    (hs : IsCoCartesianFibration s) (m : M _⦋0⦌) (n : ℕ) :
    ∃ x : M _⦋0⦌, s.app _ x = NMarked.pt n := by
  let φ : nerveEquiv (s.app _ m) ⟶ MarkedFin.of.{u} (ι := ι) n := fun _ => .base
  obtain ⟨e, -, he, -⟩ := hs.2 m (nerve.edgeMk φ).edge
    ((nerve.edgeMk φ).src_eq.trans (nerveEquiv.symm_apply_apply _))
  exact ⟨M.δ 0 e, (NatTrans.naturality_apply s _ _).trans
    ((congrArg ((NMarked.{u} ι).δ 0) he).trans (nerve.edgeMk φ).tgt_eq)⟩

section Segal

variable {ι : Type} {V M Z : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} ι} {r : M ⟶ V}
  {h : r ≫ q = s ≫ NMarked.collapse} (hi : IsIsofibration (pullback.lift r s h)) {n : ℕ}
  {F : (fibre s (NMarked.pt n) : SSet.{u}) ⟶ Z}
  (hF : IsEquivalence (lift (fibreMapOver NMarked.collapse r h (NMarked.pt n)) F)) (z : Z _⦋0⦌)

include hi hF z

/-- Every family of the algebra is that of an object. -/
theorem exists_vertex_of_segal (c : (fibre q (NFin.pt n) : SSet.{u}) _⦋0⦌) :
    ∃ x : M _⦋0⦌, s.app _ x = NMarked.pt n ∧ r.app _ x = c.1 := by
  let pt : (NMarked.{u} ι) _⦋0⦌ := NMarked.pt n
  let A : (fibre s pt : SSet.{u}) ⟶ fibre q (NFin.pt n) := fibreMapOver NMarked.collapse r h pt
  -- an object whose family is equivalent to `c`
  obtain ⟨hQ, hQ', G, -, hG⟩ : IsEquivalence (lift A F) := hF
  let p : ((fibre q (NFin.pt n) : SSet.{u}) ⊗ Z) _⦋0⦌ := (c, z)
  obtain ⟨e, he⟩ := hG.exists_edge p
  obtain ⟨J⟩ := he.nonempty_invStruct
  -- the equivalence lifts
  let i : (fibre q (NFin.pt.{u} n) : SSet.{u}) ⟶ pullback q (NMarked.collapse (ι := ι)) :=
    pullback.lift (fibre q _).ι (SSet.const pt)
      ((fibre_ι_comp q _).trans (const_comp pt NMarked.collapse).symm)
  have hA : A ≫ i = (fibre s pt).ι ≫ pullback.lift r s h := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst]
      exact fibreMapOver_ι _ _ _ _
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, fibre_ι_comp]
      exact comp_const _ _
  let g := fst (fibre q (NFin.pt.{u} n) : SSet.{u}) Z ≫ i
  let f : Edge ((pullback.lift r s h).app _ (G.app _ p).1) (i.app _ c) :=
    Edge.mk (g.app _ e.edge)
      ((e.map g).src_eq.trans (congrArg (fun g => g.app _ (G.app _ p)) hA)) (e.map g).tgt_eq
  obtain ⟨x, e', -, he'⟩ := hi.2.2.2 (G.app _ p).1 (i.app _ c) f ⟨(J.map g).ofEq rfl⟩
  have hx : (pullback.lift r s h).app _ x = i.app _ c :=
    (e'.map (pullback.lift r s h)).tgt_eq.symm.trans ((congrArg _ he').trans f.tgt_eq)
  have hs : (pullback.lift r s h ≫ pullback.snd _ _).app _ x = (i ≫ pullback.snd _ _).app _ c :=
    congrArg ((pullback.snd q (NMarked.collapse (ι := ι))).app _) hx
  have hr : (pullback.lift r s h ≫ pullback.fst _ _).app _ x = (i ≫ pullback.fst _ _).app _ c :=
    congrArg ((pullback.fst q (NMarked.collapse (ι := ι))).app _) hx
  rw [pullback.lift_snd, pullback.lift_snd] at hs
  rw [pullback.lift_fst, pullback.lift_fst] at hr
  exact ⟨x, hs, hr⟩

/-- The families of the algebra form a small set if the objects do. -/
theorem small_of_segal [Small.{w} (M _⦋0⦌)] : Small.{w} ((fibre q (NFin.pt n) : SSet.{u}) _⦋0⦌) :=
  small_of_injective (f := fun c => (exists_vertex_of_segal hi hF z c).choose) fun c c' e =>
    Subtype.ext ((exists_vertex_of_segal hi hF z c).choose_spec.2.symm.trans
      ((congrArg (r.app _) e).trans (exists_vertex_of_segal hi hF z c').choose_spec.2))

end Segal

/-- The algebra is small if a module over it is that is not empty. -/
theorem IsCommutativeModule.small_fibre {V M : SSet.{u}} {q : V ⟶ NFin.{u}}
    {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V} (h : IsCommutativeModule q s r) (m : M _⦋0⦌)
    [Small.{w} (M _⦋0⦌)] (n : ℕ) : Small.{w} ((fibre q (NFin.pt n) : SSet.{u}) _⦋0⦌) :=
  have ⟨x, hx⟩ := exists_vertex_over_pt h.isCoCartesianFibration m 0
  have ⟨_, _, hF⟩ := h.segal n
  small_of_segal h.isIsofibration hF ⟨x, (vertex_mem_fibre_iff _ _ _).2 hx⟩

end InfinityCat
