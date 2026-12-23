/-
The state space of a web in two half planes.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.FullSystem
import Canon.Lemmas.FurtherProofs.SplitProduct.Walls
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The state space of a split web

For a web made of one left and one right of the axis, both with integral splittings, putting
foams side by side is a bilinear map of the state spaces over the integers that does not depend
on the foams, and makes the state space of the union their tensor product.

* `FurtherProofs.SplitProduct.joinMap`: the map.
* `FurtherProofs.SplitProduct.foamClass_eq_joinMap`: it sends the classes of two foams to that
  of any union of them.
* `FurtherProofs.SplitProduct.bijective_joinMap`: **it is the tensor product**.
* `FurtherProofs.SplitProduct.foamMap_joinMap`: it commutes with the maps of foams side by side.
-/

namespace FurtherProofs.SplitProduct

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween
open scoped Kronecker TensorProduct

set_option maxSynthPendingDepth 3

variable {Γ Δ Θ Γ' Δ' Θ' : PlaneWeb}

namespace WebUnion

variable (V : WebUnion Γ Δ Θ)

include V

theorem neg_left (e : Fin Γ.numEdges) :
    0 < (-1 : ℝ) * (Γ.tail e).1 ∧ 0 < (-1 : ℝ) * (Γ.head e).1 :=
  ⟨by linarith [(V.left e).1], by linarith [(V.left e).2]⟩

theorem pos_right (e : Fin Δ.numEdges) :
    0 < (1 : ℝ) * (Δ.tail e).1 ∧ 0 < (1 : ℝ) * (Δ.head e).1 :=
  ⟨by linarith [(V.right e).1], by linarith [(V.right e).2]⟩

theorem apartWebs : ApartWebs Γ Δ := by
  rintro p ⟨⟨e, he⟩⟩ ⟨⟨e', he'⟩⟩
  have hl := V.left e
  have hr := V.right e'
  rcases he with rfl | rfl <;> rcases he' with h | h <;> rw [h] at hr <;> linarith [hl.1, hl.2]

/-- A labelling of the union colours it when its two parts colour the two webs. -/
theorem isColouring_iff {N : ℕ} (c : Fin Θ.numEdges → Finset (Fin N)) :
    Θ.IsColouring c ↔ Γ.IsColouring (fun e => c (V.edge (.inl e))) ∧
      Δ.IsColouring (fun e => c (V.edge (.inr e))) := by
  have sL : ∀ x, (Sum.elim Γ.tail Δ.tail x).1 < 0 → ∃ e, x = .inl e := by
    rintro (e | e) h
    · exact ⟨e, rfl⟩
    · exact absurd (V.right e).1 (not_lt.2 h.le)
  constructor
  · intro h
    refine ⟨⟨fun e => (h.1 _).trans (V.thickness_eq _), fun e e' hne he => ?_, fun e e' hne he => ?_,
      fun p i => ?_⟩, ⟨fun e => (h.1 _).trans (V.thickness_eq _), fun e e' hne he => ?_,
      fun e e' hne he => ?_, fun p i => ?_⟩⟩
    · exact h.2.1 _ _ (V.edge.injective.ne fun x => hne (Sum.inl_injective x))
        (by rw [V.head_eq, V.head_eq]; exact he)
    · exact h.2.2.1 _ _ (V.edge.injective.ne fun x => hne (Sum.inl_injective x))
        (by rw [V.tail_eq, V.tail_eq]; exact he)
    · constructor <;> rintro ⟨e, rfl, hi⟩
      · obtain ⟨e', he', hi'⟩ := (h.2.2.2 (Γ.head e) i).1 ⟨V.edge (.inl e), V.head_eq _, hi⟩
        obtain ⟨x, rfl⟩ := V.edge.surjective e'
        rw [V.tail_eq] at he'
        obtain ⟨a, rfl⟩ := sL x (by rw [he']; exact (V.left e).2)
        exact ⟨a, he', hi'⟩
      · obtain ⟨e', he', hi'⟩ := (h.2.2.2 (Γ.tail e) i).2 ⟨V.edge (.inl e), V.tail_eq _, hi⟩
        obtain ⟨a | a, rfl⟩ := V.edge.surjective e'
        · exact ⟨a, (V.head_eq _).symm.trans he', hi'⟩
        · rw [V.head_eq] at he'
          have h1 := (V.right a).2
          rw [show Δ.head a = Γ.tail e from he'] at h1
          linarith [(V.left e).1]
    · exact h.2.1 _ _ (V.edge.injective.ne fun x => hne (Sum.inr_injective x))
        (by rw [V.head_eq, V.head_eq]; exact he)
    · exact h.2.2.1 _ _ (V.edge.injective.ne fun x => hne (Sum.inr_injective x))
        (by rw [V.tail_eq, V.tail_eq]; exact he)
    · constructor <;> rintro ⟨e, rfl, hi⟩
      · obtain ⟨e', he', hi'⟩ := (h.2.2.2 (Δ.head e) i).1 ⟨V.edge (.inr e), V.head_eq _, hi⟩
        obtain ⟨a | a, rfl⟩ := V.edge.surjective e'
        · rw [V.tail_eq] at he'
          have h1 := (V.left a).1
          rw [show Γ.tail a = Δ.head e from he'] at h1
          linarith [(V.right e).2]
        · exact ⟨a, (V.tail_eq _).symm.trans he', hi'⟩
      · obtain ⟨e', he', hi'⟩ := (h.2.2.2 (Δ.tail e) i).2 ⟨V.edge (.inr e), V.tail_eq _, hi⟩
        obtain ⟨a | a, rfl⟩ := V.edge.surjective e'
        · rw [V.head_eq] at he'
          have h1 := (V.left a).2
          rw [show Γ.head a = Δ.tail e from he'] at h1
          linarith [(V.right e).1]
        · exact ⟨a, (V.head_eq _).symm.trans he', hi'⟩
  · rintro ⟨hA, hB⟩
    refine ⟨fun e => ?_, fun e e' hne he => ?_, fun e e' hne he => ?_, fun p i => ?_⟩
    · obtain ⟨a | a, rfl⟩ := V.edge.surjective e
      · exact (hA.1 a).trans (V.thickness_eq (.inl a)).symm
      · exact (hB.1 a).trans (V.thickness_eq (.inr a)).symm
    · obtain ⟨a | a, rfl⟩ := V.edge.surjective e <;> obtain ⟨b | b, rfl⟩ := V.edge.surjective e' <;>
        rw [V.head_eq, V.head_eq] at he
      · exact hA.2.1 a b (fun x => hne (by rw [x])) he
      · exact absurd (congrArg Prod.fst he)
          (ne_of_lt ((V.left a).2.trans (V.right b).2))
      · exact absurd (congrArg Prod.fst he).symm
          (ne_of_lt ((V.left b).2.trans (V.right a).2))
      · exact hB.2.1 a b (fun x => hne (by rw [x])) he
    · obtain ⟨a | a, rfl⟩ := V.edge.surjective e <;> obtain ⟨b | b, rfl⟩ := V.edge.surjective e' <;>
        rw [V.tail_eq, V.tail_eq] at he
      · exact hA.2.2.1 a b (fun x => hne (by rw [x])) he
      · exact absurd (congrArg Prod.fst he)
          (ne_of_lt ((V.left a).1.trans (V.right b).1))
      · exact absurd (congrArg Prod.fst he).symm
          (ne_of_lt ((V.left b).1.trans (V.right a).1))
      · exact hB.2.2.1 a b (fun x => hne (by rw [x])) he
    · constructor <;> rintro ⟨e, rfl, hi⟩ <;> obtain ⟨a | a, rfl⟩ := V.edge.surjective e
      · obtain ⟨b, hb, hi'⟩ := (hA.2.2.2 _ i).1 ⟨a, rfl, hi⟩
        exact ⟨V.edge (.inl b), (V.tail_eq _).trans (hb.trans (V.head_eq (.inl a)).symm), hi'⟩
      · obtain ⟨b, hb, hi'⟩ := (hB.2.2.2 _ i).1 ⟨a, rfl, hi⟩
        exact ⟨V.edge (.inr b), (V.tail_eq _).trans (hb.trans (V.head_eq (.inr a)).symm), hi'⟩
      · obtain ⟨b, hb, hi'⟩ := (hA.2.2.2 _ i).2 ⟨a, rfl, hi⟩
        exact ⟨V.edge (.inl b), (V.head_eq _).trans (hb.trans (V.tail_eq (.inl a)).symm), hi'⟩
      · obtain ⟨b, hb, hi'⟩ := (hB.2.2.2 _ i).2 ⟨a, rfl, hi⟩
        exact ⟨V.edge (.inr b), (V.head_eq _).trans (hb.trans (V.tail_eq (.inr a)).symm), hi'⟩

open Classical in
/-- The colourings of the union are the pairs of colourings of the two webs. -/
noncomputable def colEquiv (N : ℕ) : {γ // γ ∈ Θ.colourings N} ≃
    {γ // γ ∈ Γ.colourings N} × {γ // γ ∈ Δ.colourings N} where
  toFun c :=
    (⟨fun e => c.1 (V.edge (.inl e)), Finset.mem_filter.2 ⟨Finset.mem_univ _,
        ((V.isColouring_iff _).1 (Finset.mem_filter.1 c.2).2).1⟩⟩,
      ⟨fun e => c.1 (V.edge (.inr e)), Finset.mem_filter.2 ⟨Finset.mem_univ _,
        ((V.isColouring_iff _).1 (Finset.mem_filter.1 c.2).2).2⟩⟩)
  invFun p := ⟨fun e => Sum.elim p.1.1 p.2.1 (V.edge.symm e), Finset.mem_filter.2
    ⟨Finset.mem_univ _, (V.isColouring_iff _).2
      ⟨by simpa using (Finset.mem_filter.1 p.1.2).2, by simpa using (Finset.mem_filter.1 p.2.2).2⟩⟩⟩
  left_inv c := Subtype.ext <| funext fun e => by
    obtain ⟨a | a, rfl⟩ := V.edge.surjective e <;> simp
  right_inv p := by
    refine Prod.ext (Subtype.ext <| funext fun e => ?_) (Subtype.ext <| funext fun e => ?_) <;> simp

end WebUnion

/-- Foams out of the empty web have lower collars of every height. -/
theorem hasLowerCollar_empty (F : FoamBetween PlaneWeb.empty Γ) (ε : ℝ) :
    F.toFoam.HasLowerCollar PlaneWeb.empty ε := by
  obtain ⟨-, -, fan, -, honly⟩ := F.lower_collar
  exact ⟨fan, fun e => e.elim0, honly⟩

/-- Foams into the empty web have upper collars of every height. -/
theorem hasUpperCollar_empty (G : FoamBetween Γ PlaneWeb.empty) (ε : ℝ) :
    G.toFoam.HasUpperCollar PlaneWeb.empty ε := by
  obtain ⟨-, -, fan, -, honly⟩ := G.upper_collar
  exact ⟨fan, fun e => e.elim0, honly⟩

/-- Two foams into webs in the half planes, side by side. -/
noncomputable def intoUnion (V : WebUnion Γ Δ Θ) (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween PlaneWeb.empty Δ) (hF : InHalf (-1) F) (hG : InHalf 1 G)
    (hu : ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      F.toFoam.HasUpperCollar Γ ε ∧ G.toFoam.HasUpperCollar Δ ε) :
    FoamBetween PlaneWeb.empty Θ :=
  sideBySide F G hF hG WebUnion.empty V
    ⟨1 / 2, by norm_num, hasLowerCollar_empty F _, hasLowerCollar_empty G _⟩ hu

/-- Two foams into webs, side by side, are their union. -/
noncomputable def intoUnionParts (V : WebUnion Γ Δ Θ) {F : FoamBetween PlaneWeb.empty Γ}
    {G : FoamBetween PlaneWeb.empty Δ} (hF : InHalf (-1) F) (hG : InHalf 1 G)
    (hu : ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      F.toFoam.HasUpperCollar Γ ε ∧ G.toFoam.HasUpperCollar Δ ε) :
    Union (intoUnion V F G hF hG hu).toFoam F.toFoam G.toFoam :=
  sideBySideUnion WebUnion.empty V
    ⟨1 / 2, by norm_num, hasLowerCollar_empty F _, hasLowerCollar_empty G _⟩ hu

theorem multiplies_intoUnionParts (V : WebUnion Γ Δ Θ) {F : FoamBetween PlaneWeb.empty Γ}
    {G : FoamBetween PlaneWeb.empty Δ} (hF : InHalf (-1) F) (hG : InHalf 1 G)
    (hu : ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      F.toFoam.HasUpperCollar Γ ε ∧ G.toFoam.HasUpperCollar Δ ε) :
    Union.Multiplies (W := (intoUnion V F G hF hG hu).toDecoratedFoam)
      (F := F.toDecoratedFoam) (G := G.toDecoratedFoam) (intoUnionParts V hF hG hu) :=
  multiplies_sideBySideUnion _ _ _ _

/-- Two foams out of webs in the half planes, side by side. -/
noncomputable def outUnion (V : WebUnion Γ Δ Θ) (P : FoamBetween Γ PlaneWeb.empty)
    (Q : FoamBetween Δ PlaneWeb.empty) (hP : InHalf (-1) P) (hQ : InHalf 1 Q)
    (hl : ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      P.toFoam.HasLowerCollar Γ ε ∧ Q.toFoam.HasLowerCollar Δ ε) :
    FoamBetween Θ PlaneWeb.empty :=
  sideBySide P Q hP hQ V WebUnion.empty hl
    ⟨1 / 2, by norm_num, hasUpperCollar_empty P _, hasUpperCollar_empty Q _⟩

variable {N : ℕ} (V : WebUnion Γ Δ Θ)

/-- **The values of foams side by side multiply.** -/
theorem polynomialValue_stack_outUnion {W : FoamBetween PlaneWeb.empty Θ}
    {F : FoamBetween PlaneWeb.empty Γ} {G : FoamBetween PlaneWeb.empty Δ}
    {U : Union W.toFoam F.toFoam G.toFoam} (hU : U.IsPlaced) (hUm : U.Multiplies)
    (P : FoamBetween Γ PlaneWeb.empty) (Q : FoamBetween Δ PlaneWeb.empty) (hP : InHalf (-1) P)
    (hQ : InHalf 1 Q) (hl) (k : Type) [CommRing k] :
    (W.stack (outUnion V P Q hP hQ hl)).toDecoratedFoam.polynomialValue N k =
      (F.stack P).toDecoratedFoam.polynomialValue N k *
        (G.stack Q).toDecoratedFoam.polynomialValue N k := by
  let U' := sideBySideUnion (F := P) (G := Q) (hF := hP) (hG := hQ) V WebUnion.empty hl
    ⟨1 / 2, by norm_num, hasUpperCollar_empty P _, hasUpperCollar_empty Q _⟩
  exact (U.stack U' hU ⟨rfl, rfl⟩ V.apartWebs).polynomialValue_eq
    (Union.multiplies_stack hU ⟨rfl, rfl⟩ V.apartWebs hUm (multiplies_sideBySideUnion _ _ _ _))
    (F.isClosed_stack P) (G.isClosed_stack Q) N k

variable {ι ο : Type} [Fintype ι] [Fintype ο]

/-- A class is the combination of the foams of a full system by their coordinates. -/
theorem IsFull.eq_sum {F : ι → FoamBetween PlaneWeb.empty Γ}
    {G : ο → FoamBetween Γ PlaneWeb.empty} {T : Matrix ο ι (SymPoly N ℤ)} (h : IsFull N F G T)
    (x : StateSpace N ℤ Γ) :
    x = ∑ i, (∑ o, T o i * StateSpace.pairingWith N ℤ (G o) x) •
      StateSpace.foamClass N ℤ (F i) := by
  have e : (LinearMap.id : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ) =
      ∑ i, (∑ o, T o i • StateSpace.pairingWith N ℤ (G o)).smulRight
        (StateSpace.foamClass N ℤ (F i)) := by
    refine StateSpace.linearMap_ext fun F₀ => ?_
    rw [LinearMap.id_apply, LinearMap.sum_apply]
    conv_lhs => rw [h.foamClass_eq_sum F₀]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smulRight_apply, LinearMap.sum_apply]
    refine congrArg (· • _) (Finset.sum_congr rfl fun o _ => ?_)
    rw [LinearMap.smul_apply, StateSpace.pairingWith_foamClass, smul_eq_mul, mul_comm]
  have h2 := LinearMap.congr_fun e x
  rw [LinearMap.id_apply, LinearMap.sum_apply] at h2
  refine h2.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [LinearMap.smulRight_apply, LinearMap.sum_apply]
  rfl

/-- A web in a half plane with an integral splitting has a full system of confined foams. -/
theorem exists_confined_isFull {σ : ℝ} (hσ : σ ≠ 0)
    (h : ∀ e, 0 < σ * (Γ.tail e).1 ∧ 0 < σ * (Γ.head e).1) (hs : HasIntegralSplitting N Γ) :
    ∃ (ι ο : Type) (_ : Fintype ι) (_ : Fintype ο) (F : ι → FoamBetween PlaneWeb.empty Γ)
      (G : ο → FoamBetween Γ PlaneWeb.empty) (T : Matrix ο ι (SymPoly N ℤ)),
      (∀ i, InHalf σ (F i) ∧ (F i).toFoam.HasUpperCollar Γ (1 / 12)) ∧
      (∀ o, InHalf σ (G o) ∧ (G o).toFoam.HasLowerCollar Γ (1 / 12)) ∧ IsFull N F G T := by
  obtain ⟨ι, ο, hι, hο, F, G, T, P, R, h1, h2⟩ := exists_isFull hs
  choose F' hF'h hF'c hF'e using fun i => exists_confined_into hσ h N ℤ (F i)
  choose G' hG'h hG'c hG'e using fun o => exists_confined_out hσ h N ℤ (G o)
  refine ⟨ι, ο, hι, hο, F', G', T, fun i => ⟨hF'h i, hF'c i⟩, fun o => ⟨hG'h o, hG'c o⟩,
    P, R, ?_, h2⟩
  rwa [show gram N F' G' = gram N F G from Matrix.ext fun i o => by
    show ((F' i).stack (G' o)).toDecoratedFoam.polynomialValue N ℤ =
      ((F i).stack (G o)).toDecoratedFoam.polynomialValue N ℤ
    rw [← StateSpace.pairingWith_foamClass, ← StateSpace.pairingWith_foamClass, hF'e, hG'e]]

variable {ι' ο' : Type} [Fintype ι'] [Fintype ο']

/-- Two families of confined foams into the two webs, side by side in pairs. -/
noncomputable def intoPairs {F : ι → FoamBetween PlaneWeb.empty Γ}
    {F' : ι' → FoamBetween PlaneWeb.empty Δ}
    (hF : ∀ i, InHalf (-1) (F i) ∧ (F i).toFoam.HasUpperCollar Γ (1 / 12))
    (hF' : ∀ i, InHalf 1 (F' i) ∧ (F' i).toFoam.HasUpperCollar Δ (1 / 12)) :
    ι × ι' → FoamBetween PlaneWeb.empty Θ := fun p =>
  intoUnion V (F p.1) (F' p.2) (hF p.1).1 (hF' p.2).1
    ⟨1 / 12, by norm_num, (hF p.1).2, (hF' p.2).2⟩

/-- Two families of confined foams out of the two webs, side by side in pairs. -/
noncomputable def outPairs {G : ο → FoamBetween Γ PlaneWeb.empty}
    {G' : ο' → FoamBetween Δ PlaneWeb.empty}
    (hG : ∀ o, InHalf (-1) (G o) ∧ (G o).toFoam.HasLowerCollar Γ (1 / 12))
    (hG' : ∀ o, InHalf 1 (G' o) ∧ (G' o).toFoam.HasLowerCollar Δ (1 / 12)) :
    ο × ο' → FoamBetween Θ PlaneWeb.empty := fun p =>
  outUnion V (G p.1) (G' p.2) (hG p.1).1 (hG' p.2).1
    ⟨1 / 12, by norm_num, (hG p.1).2, (hG' p.2).2⟩

section Pairs

variable {F : ι → FoamBetween PlaneWeb.empty Γ} {G : ο → FoamBetween Γ PlaneWeb.empty}
  {T : Matrix ο ι (SymPoly N ℤ)} {F' : ι' → FoamBetween PlaneWeb.empty Δ}
  {G' : ο' → FoamBetween Δ PlaneWeb.empty} {T' : Matrix ο' ι' (SymPoly N ℤ)}
  (hF : ∀ i, InHalf (-1) (F i) ∧ (F i).toFoam.HasUpperCollar Γ (1 / 12))
  (hG : ∀ o, InHalf (-1) (G o) ∧ (G o).toFoam.HasLowerCollar Γ (1 / 12))
  (hF' : ∀ i, InHalf 1 (F' i) ∧ (F' i).toFoam.HasUpperCollar Δ (1 / 12))
  (hG' : ∀ o, InHalf 1 (G' o) ∧ (G' o).toFoam.HasLowerCollar Δ (1 / 12))

omit [Fintype ι] [Fintype ι'] in
theorem pairing_intoPairs (p : ι × ι') (P Q hP hQ hl) :
    StateSpace.pairingWith N ℤ (outUnion V P Q hP hQ hl)
        (StateSpace.foamClass N ℤ (intoPairs V hF hF' p)) =
      StateSpace.pairingWith N ℤ P (StateSpace.foamClass N ℤ (F p.1)) *
        StateSpace.pairingWith N ℤ Q (StateSpace.foamClass N ℤ (F' p.2)) := by
  rw [StateSpace.pairingWith_foamClass, StateSpace.pairingWith_foamClass,
    StateSpace.pairingWith_foamClass]
  exact polynomialValue_stack_outUnion V
    (U := intoUnionParts V (hF p.1).1 (hF' p.2).1 _) ⟨rfl, rfl⟩
    (multiplies_intoUnionParts _ _ _ _) P Q hP hQ hl ℤ

omit [Fintype ι] [Fintype ι'] [Fintype ο] [Fintype ο'] in
theorem gram_pairs :
    gram N (intoPairs V hF hF') (outPairs V hG hG') = gram N F G ⊗ₖ gram N F' G' :=
  Matrix.ext fun p q => polynomialValue_stack_outUnion V
    (U := intoUnionParts V (hF p.1).1 (hF' p.2).1 ⟨1 / 12, by norm_num, (hF p.1).2, (hF' p.2).2⟩)
    ⟨rfl, rfl⟩ (multiplies_intoUnionParts _ _ _ _) (G q.1) (G' q.2) (hG q.1).1 (hG' q.2).1
    ⟨1 / 12, by norm_num, (hG q.1).2, (hG' q.2).2⟩ ℤ

/-- **Full systems side by side are a full system of the union.** -/
theorem IsFull.union (h : IsFull N F G T) (h' : IsFull N F' G' T') :
    IsFull N (intoPairs V hF hF') (outPairs V hG hG') (T ⊗ₖ T') := by
  classical
  obtain ⟨P, R, h1, h2⟩ := h
  obtain ⟨P', R', h1', h2'⟩ := h'
  let e := V.colEquiv N
  let f := algebraMap (SymPoly N ℤ) (RatFunInt N)
  have hmap : ∀ {l m n p : Type} (A : Matrix l m (SymPoly N ℤ)) (B : Matrix n p (SymPoly N ℤ)),
      (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := fun A B => Matrix.ext fun i j => map_mul f _ _
  refine ⟨(P ⊗ₖ P').submatrix e id, (R ⊗ₖ R').submatrix id e, ?_, ?_⟩
  · rw [gram_pairs, hmap, ← Matrix.submatrix_id_id ((gram N F G).map f ⊗ₖ (gram N F' G').map f),
      ← Matrix.submatrix_mul _ _ e id id Function.bijective_id,
      ← Matrix.submatrix_mul _ _ e id e Function.bijective_id, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, h1, h1', Matrix.one_kronecker_one,
      Matrix.submatrix_one_equiv]
  · rw [← Matrix.submatrix_mul _ _ id e id e.bijective, ← Matrix.mul_kronecker_mul, h2, h2',
      Matrix.submatrix_id_id, hmap]

end Pairs

variable (hΓ : HasIntegralSplitting N Γ) (hΔ : HasIntegralSplitting N Δ)

include hΓ hΔ in
/-- **The state space of the union separates by foams side by side.** -/
theorem eq_zero_of_outUnion {z : StateSpace N ℤ Θ}
    (hz : ∀ P Q hP hQ hl, StateSpace.pairingWith N ℤ (outUnion V P Q hP hQ hl) z = 0) :
    z = 0 := by
  obtain ⟨ι, ο, hι, hο, F, G, T, hF, hG, hfl⟩ :=
    exists_confined_isFull (by norm_num) V.neg_left hΓ
  obtain ⟨ι', ο', hι', hο', F', G', T', hF', hG', hfl'⟩ :=
    exists_confined_isFull (by norm_num) V.pos_right hΔ
  exact (IsFull.union V hF hG hF' hG' hfl hfl').eq_zero fun p => hz _ _ _ _ _

include hΓ hΔ in
/-- A bilinear map with multiplying pairings exists. -/
theorem exists_pairing_mul : ∃ μ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ]
      StateSpace N ℤ Δ →ₗ[SymPoly N ℤ] StateSpace N ℤ Θ,
    ∀ P Q hP hQ hl x y, StateSpace.pairingWith N ℤ (outUnion V P Q hP hQ hl) (μ x y) =
      StateSpace.pairingWith N ℤ P x * StateSpace.pairingWith N ℤ Q y := by
  obtain ⟨ι, ο, hι, hο, F, G, T, hF, hG, hfl⟩ :=
    exists_confined_isFull (by norm_num) V.neg_left hΓ
  obtain ⟨ι', ο', hι', hο', F', G', T', hF', hG', hfl'⟩ :=
    exists_confined_isFull (by norm_num) V.pos_right hΔ
  refine ⟨∑ i, ∑ j, (∑ o, T o i • StateSpace.pairingWith N ℤ (G o)).smulRight
    ((∑ o, T' o j • StateSpace.pairingWith N ℤ (G' o)).smulRight
      (StateSpace.foamClass N ℤ (intoPairs V hF hF' (i, j)))), fun P Q hP hQ hl x y => ?_⟩
  conv_rhs => rw [hfl.eq_sum x, hfl'.eq_sum y]
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, map_sum,
    map_smul, pairing_intoPairs, smul_eq_mul]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

include hΓ hΔ in
/-- A bilinear map with multiplying pairings sends the classes of two foams to that of any union
of them. -/
theorem foamClass_eq_of_pairing_mul
    {μ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Δ →ₗ[SymPoly N ℤ] StateSpace N ℤ Θ}
    (hμ : ∀ P Q hP hQ hl x y, StateSpace.pairingWith N ℤ (outUnion V P Q hP hQ hl) (μ x y) =
      StateSpace.pairingWith N ℤ P x * StateSpace.pairingWith N ℤ Q y)
    {W : FoamBetween PlaneWeb.empty Θ} {F : FoamBetween PlaneWeb.empty Γ}
    {G : FoamBetween PlaneWeb.empty Δ} {U : Union W.toFoam F.toFoam G.toFoam} (hU : U.IsPlaced)
    (hUm : U.Multiplies) :
    μ (StateSpace.foamClass N ℤ F) (StateSpace.foamClass N ℤ G) =
      StateSpace.foamClass N ℤ W := by
  refine sub_eq_zero.1 (eq_zero_of_outUnion V hΓ hΔ fun P Q hP hQ hl => ?_)
  rw [map_sub, sub_eq_zero, hμ]
  simp only [StateSpace.pairingWith_foamClass]
  exact (polynomialValue_stack_outUnion V hU hUm P Q hP hQ hl ℤ).symm

omit [Fintype ι] [Fintype ο] [Fintype ι'] [Fintype ο'] in
/-- A bilinear map that carries coordinates in two spanning families to coordinates in their
products is a tensor product. -/
theorem bijective_lift_of_coordinates {R A B C : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (μ : A →ₗ[R] B →ₗ[R] C) {I J : Type*} [Fintype I] [Fintype J] (a : I → A)
    (φ : I → A → R) (ha : ∀ x, x = ∑ i, φ i x • a i) (b : J → B) (ψ : J → B → R)
    (hb : ∀ y, y = ∑ j, ψ j y • b j) (χ : I → J → C →ₗ[R] R)
    (hχ : ∀ i j x y, χ i j (μ x y) = φ i x * ψ j y)
    (hc : ∀ z, z = ∑ i, ∑ j, χ i j z • μ (a i) (b j)) :
    Function.Bijective (TensorProduct.lift μ) := by
  let L : C →ₗ[R] A ⊗[R] B := ∑ i, ∑ j, (χ i j).smulRight (a i ⊗ₜ b j)
  have h1 : L ∘ₗ TensorProduct.lift μ = LinearMap.id := TensorProduct.ext' fun x y => by
    rw [LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.id_apply]
    conv_rhs => rw [ha x, hb y]
    simp only [L, LinearMap.sum_apply, LinearMap.smulRight_apply, hχ, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun j _ => (TensorProduct.smul_tmul_smul _ _ _ _).symm
  refine ⟨Function.LeftInverse.injective (g := L) (LinearMap.congr_fun h1),
    fun z => ⟨L z, ?_⟩⟩
  conv_rhs => rw [hc z]
  simp only [L, LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum, map_smul,
    TensorProduct.lift.tmul]

include hΓ hΔ in
/-- A bilinear map with multiplying pairings is a tensor product. -/
theorem bijective_of_pairing_mul
    {μ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Δ →ₗ[SymPoly N ℤ] StateSpace N ℤ Θ}
    (hμ : ∀ P Q hP hQ hl x y, StateSpace.pairingWith N ℤ (outUnion V P Q hP hQ hl) (μ x y) =
      StateSpace.pairingWith N ℤ P x * StateSpace.pairingWith N ℤ Q y) :
    Function.Bijective (TensorProduct.lift μ) := by
  obtain ⟨ι, ο, hι, hο, F, G, T, hF, hG, hfl⟩ :=
    exists_confined_isFull (by norm_num) V.neg_left hΓ
  obtain ⟨ι', ο', hι', hο', F', G', T', hF', hG', hfl'⟩ :=
    exists_confined_isFull (by norm_num) V.pos_right hΔ
  refine bijective_lift_of_coordinates μ (fun i => StateSpace.foamClass N ℤ (F i))
    (fun i x => ∑ o, T o i * StateSpace.pairingWith N ℤ (G o) x) hfl.eq_sum
    (fun j => StateSpace.foamClass N ℤ (F' j))
    (fun j y => ∑ o, T' o j * StateSpace.pairingWith N ℤ (G' o) y) hfl'.eq_sum
    (fun i j => ∑ q, (T ⊗ₖ T') q (i, j) • StateSpace.pairingWith N ℤ (outPairs V hG hG' q))
    (fun i j x y => ?_) fun z => ?_
  · rw [LinearMap.sum_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun o' _ => ?_
    rw [LinearMap.smul_apply, smul_eq_mul, outPairs, hμ, Matrix.kronecker_apply]
    ring
  · refine ((IsFull.union V hF hG hF' hG' hfl hfl').eq_sum z).trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.sum_apply, foamClass_eq_of_pairing_mul V hΓ hΔ hμ
      (W := intoPairs V hF hF' (i, j)) (U := intoUnionParts V (hF i).1 (hF' j).1 _) ⟨rfl, rfl⟩
      (multiplies_intoUnionParts _ _ _ _)]
    rfl

/-- **Side by side, as a bilinear map of state spaces.** -/
noncomputable def joinMap : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ]
    StateSpace N ℤ Δ →ₗ[SymPoly N ℤ] StateSpace N ℤ Θ :=
  (exists_pairing_mul V hΓ hΔ).choose

theorem pairing_joinMap (P Q hP hQ hl) (x : StateSpace N ℤ Γ) (y : StateSpace N ℤ Δ) :
    StateSpace.pairingWith N ℤ (outUnion V P Q hP hQ hl) (joinMap V hΓ hΔ x y) =
      StateSpace.pairingWith N ℤ P x * StateSpace.pairingWith N ℤ Q y :=
  (exists_pairing_mul V hΓ hΔ).choose_spec P Q hP hQ hl x y

/-- **The state space of a split web is the tensor product.** -/
theorem bijective_joinMap : Function.Bijective (TensorProduct.lift (joinMap V hΓ hΔ)) :=
  bijective_of_pairing_mul V hΓ hΔ (pairing_joinMap V hΓ hΔ)

/-- **The class of a union depends on the two classes only**: it is their join. -/
theorem foamClass_eq_joinMap {W : FoamBetween PlaneWeb.empty Θ}
    {F : FoamBetween PlaneWeb.empty Γ} {G : FoamBetween PlaneWeb.empty Δ}
    {U : Union W.toFoam F.toFoam G.toFoam} (hU : U.IsPlaced) (hUm : U.Multiplies) :
    StateSpace.foamClass N ℤ W =
      joinMap V hΓ hΔ (StateSpace.foamClass N ℤ F) (StateSpace.foamClass N ℤ G) :=
  (foamClass_eq_of_pairing_mul V hΓ hΔ (pairing_joinMap V hΓ hΔ) hU hUm).symm

/-- **Maps side by side.**  The join commutes with the maps of two foams and of a union of
them. -/
theorem foamMap_joinMap (V' : WebUnion Γ' Δ' Θ') (hΓ' : HasIntegralSplitting N Γ')
    (hΔ' : HasIntegralSplitting N Δ') {M : FoamBetween Θ Θ'} {A : FoamBetween Γ Γ'}
    {B : FoamBetween Δ Δ'} {U : Union M.toFoam A.toFoam B.toFoam} (hU : U.IsPlaced)
    (hUm : U.Multiplies) (x : StateSpace N ℤ Γ) (y : StateSpace N ℤ Δ) :
    StateSpace.foamMap N ℤ M (joinMap V hΓ hΔ x y) =
      joinMap V' hΓ' hΔ' (StateSpace.foamMap N ℤ A x) (StateSpace.foamMap N ℤ B y) := by
  suffices h : (joinMap V hΓ hΔ).compr₂ (StateSpace.foamMap N ℤ M) =
      (joinMap V' hΓ' hΔ').compl₁₂ (StateSpace.foamMap N ℤ A) (StateSpace.foamMap N ℤ B) from
    LinearMap.congr_fun (LinearMap.congr_fun h x) y
  refine StateSpace.linearMap_ext fun F₀ => StateSpace.linearMap_ext fun G₀ => ?_
  obtain ⟨F, hF, hFc, hFe⟩ := exists_confined_into (by norm_num) V.neg_left N ℤ F₀
  obtain ⟨G, hG, hGc, hGe⟩ := exists_confined_into (by norm_num) V.pos_right N ℤ G₀
  have hu : ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      F.toFoam.HasUpperCollar Γ ε ∧ G.toFoam.HasUpperCollar Δ ε :=
    ⟨1 / 12, by norm_num, hFc, hGc⟩
  let U₀ := intoUnionParts V hF hG hu
  show StateSpace.foamMap N ℤ M (joinMap V hΓ hΔ (StateSpace.foamClass N ℤ F₀)
      (StateSpace.foamClass N ℤ G₀)) =
    joinMap V' hΓ' hΔ' (StateSpace.foamMap N ℤ A (StateSpace.foamClass N ℤ F₀))
      (StateSpace.foamMap N ℤ B (StateSpace.foamClass N ℤ G₀))
  rw [← hFe, ← hGe, StateSpace.foamMap_foamClass, StateSpace.foamMap_foamClass,
    ← foamClass_eq_joinMap V hΓ hΔ (W := intoUnion V F G hF hG hu) (U := U₀) ⟨rfl, rfl⟩
      (multiplies_intoUnionParts _ _ _ _),
    StateSpace.foamMap_foamClass]
  exact foamClass_eq_joinMap V' hΓ' hΔ' (U := U₀.stack U ⟨rfl, rfl⟩ hU V.apartWebs)
    (Union.isPlaced_stack _ _ _ _ _)
    (Union.multiplies_stack ⟨rfl, rfl⟩ hU V.apartWebs (multiplies_intoUnionParts _ _ _ _) hUm)

end FurtherProofs.SplitProduct
