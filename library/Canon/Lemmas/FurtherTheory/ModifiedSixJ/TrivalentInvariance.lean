/-
Invariance of the modified 6j-symbols of a trivalent-ambidextrous pair.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.SixJSymmetry

/-!
# Invariance of modified 6j-symbols

For a trivalent-ambidextrous pair `(A, d)` the modified 6j-symbol of a labelled tetrahedron with
colours in `A` is multilinear in the vectors at its vertices, and it is unchanged by the reversal of
an edge and by the rotations of the tetrahedron.

## Main results

* `FurtherTheory.IsTrivalentAmbidextrous.exists_multilinearMap`: multilinearity.
* `FurtherTheory.IsTrivalentAmbidextrous.modifiedSixJ_reverse`: the reversal of an edge.
* `FurtherTheory.IsTrivalentAmbidextrous.isRelabelInvariant`: the rotations of the tetrahedron.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w v u

namespace CategoryTheory.PivotalCategoryB.TetrahedralLabelling

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] leftDualPairing edgePairing

/-- The reversal isomorphisms respect the evaluations of the two ends of a strand. -/
theorem reverseIfIso_comp_evaluation {r r' : Bool} (hr : r = r') {e e' : C × Bool}
    (h : e = (e'.1, !e'.2))
    (h' : reverseIf r e = ((reverseIf r' e').1, !(reverseIf r' e').2)) :
    ((reverseIfIso r e).hom ⊗ₘ (reverseIfIso r' e').hom) ≫
        @ExactPairing.evaluation _ _ _ (signedEnd id (reverseIf r' e'))
          (signedEnd id (reverseIf r e)) (endPairing h') =
      @ExactPairing.evaluation _ _ _ (signedEnd id e') (signedEnd id e) (endPairing h) := by
  subst hr h
  obtain ⟨x, b⟩ := e'
  cases r <;> cases b
  · exact (congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)
  · exact (congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)
  · change ((pivotalIso x).hom ⊗ₘ 𝟙 (xᘁ : C)) ≫ ε_ (xᘁ : C) ((xᘁ : C)ᘁ : C) =
      (pivotalIso x).hom ▷ (xᘁ : C) ≫ ε_ (xᘁ : C) ((xᘁ : C)ᘁ : C)
    rw [tensorHom_id]
  · change (𝟙 (xᘁ : C) ⊗ₘ (pivotalIso x).hom) ≫ (pivotalIso (xᘁ : C)).hom ▷ ((xᘁ : C)ᘁ : C) ≫
        ε_ ((xᘁ : C)ᘁ : C) (((xᘁ : C)ᘁ : C)ᘁ : C) = ε_ x (xᘁ : C)
    rw [id_tensorHom, whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation,
      ← comp_whiskerRight_assoc, pivotalIso_rightDual_hom_comp]
    simp

variable (L : TetrahedralLabelling C)

/-- The isomorphism of the object of an end and that of its end after the reversal of `s`. -/
abbrev reverseEndIso (s : Sym2 (Fin 4)) (a b : Fin 4) (h : a ≠ b) :
    L.edgeObj a b h ≅ (L.reverse s).edgeObj a b h :=
  reverseIfIso (decide (s(a, b) = s)) (L.edgeEnd a b h)

/-- The reversal isomorphisms respect the evaluations of the edges. -/
theorem reverseEndIso_comp_evaluation (s : Sym2 (Fin 4)) (a b : Fin 4) (h : a ≠ b) :
    ((L.reverseEndIso s a b h).hom ⊗ₘ (L.reverseEndIso s b a h.symm).hom) ≫
        ε_ ((L.reverse s).edgeObj b a h.symm) ((L.reverse s).edgeObj a b h) =
      ε_ (L.edgeObj b a h.symm) (L.edgeObj a b h) :=
  reverseIfIso_comp_evaluation (decide_eq_decide.2 (by rw [Sym2.eq_swap]))
    (L.edgeEnd_symm b a h.symm) ((L.reverse s).edgeEnd_symm b a h.symm)

/-- The reversal of an edge keeps families symmetrised. -/
theorem IsSymmetrized.reverseVectors {x : ∀ τ, L.multiplicitySpace τ} (hx : L.IsSymmetrized x)
    (s : Sym2 (Fin 4)) : (L.reverse s).IsSymmetrized (L.reverseVectors s x) := by
  intro τ
  have ne : ∀ i j : Fin 4, i ≠ j → τ.1 i ≠ τ.1 j := fun i j hij => τ.1.injective.ne hij
  refine Eq.trans ?_ ((L.reverse s).cyclicMap_eq τ _).symm
  refine Eq.trans ?_ (rotateFirst_naturality (L.edgeObj (τ.1 1) (τ.1 0) (ne 1 0 (by decide))) _
    (L.edgePairing_compatible _ _ _) ((L.reverse s).edgePairing_compatible _ _ _)
    (L.reverseEndIso s _ _ (ne 0 1 (by decide))).hom
    (L.reverseEndIso s _ _ (ne 0 3 (by decide))).hom
    (L.reverseEndIso s _ _ (ne 0 2 (by decide))).hom (x τ)).symm
  dsimp only [TetrahedralLabelling.reverseVectors]
  rw [hx τ, L.cyclicMap_eq]
  rfl

/-- When the colour of the edge from `2` to `0` is in `I₀`, no rotation is applied before the
cut. -/
theorem modifiedSixJ_eq_cutValue {k : Type w} [Field k] [Preadditive C] [Linear k C]
    {I₀ : ObjectProperty C} {d : C → k}
    (h : I₀ (L.edgeEnd 2 0 (vertex_ne rfl)).1) (x : ∀ τ, L.multiplicitySpace τ) :
    L.modifiedSixJ k I₀ d x = (L.tetrahedralGraph x).cutValue k d := by
  have h1 : L.cutRotation I₀ = 1 := by
    simp only [cutRotation, cutRotations]
    simp [h]
  rw [modifiedSixJ, h1]
  rfl

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The endomorphism made by four bent vertices depends linearly on each of them. -/
theorem exists_multilinearMap_tetraEnd :
    ∃ Ψ : MultilinearMap k (fun v => L.multiplicitySpace (frame v))
        (L.edgeObj 2 0 (vertex_ne rfl) ⟶ L.edgeObj 2 0 (vertex_ne rfl)),
      ∀ φ, Ψ φ = L.tetraEnd (φ 2) (φ 1) (φ 0) (φ 3) := by
  have key : ∀ (φ : ∀ v, L.multiplicitySpace (frame v)) (v : Fin 4), IsLinearMap k fun x =>
      L.tetraEnd (Function.update φ v x 2) (Function.update φ v x 1) (Function.update φ v x 0)
        (Function.update φ v x 3) := by
    intro φ v
    have h₀ : IsLinearMap k fun x : 𝟙_ C ⟶ L.edgeObj 0 1 (vertex_ne rfl) ⊗
        (L.edgeObj 0 3 (vertex_ne rfl) ⊗ L.edgeObj 0 2 (vertex_ne rfl)) =>
        L.tetraEnd (φ 2) (φ 1) x (φ 3) := by
      constructor <;> intros <;> simp [tetraEnd, tetraComp, Pivotal.splitLast]
    have h₁ : IsLinearMap k fun x : 𝟙_ C ⟶ L.edgeObj 1 2 (vertex_ne rfl) ⊗
        (L.edgeObj 1 3 (vertex_ne rfl) ⊗ L.edgeObj 1 0 (vertex_ne rfl)) =>
        L.tetraEnd (φ 2) x (φ 0) (φ 3) := by
      constructor <;> intros <;> simp [tetraEnd, tetraComp, Pivotal.splitLast]
    have h₂ : IsLinearMap k fun x : 𝟙_ C ⟶ L.edgeObj 2 0 (vertex_ne rfl) ⊗
        (L.edgeObj 2 3 (vertex_ne rfl) ⊗ L.edgeObj 2 1 (vertex_ne rfl)) =>
        L.tetraEnd x (φ 1) (φ 0) (φ 3) := by
      constructor <;> intros <;>
        simp [tetraEnd, tetraComp, Pivotal.splitLast, tensorRightHomEquiv]
    have h₃ : IsLinearMap k fun x : 𝟙_ C ⟶ L.edgeObj 3 0 (vertex_ne rfl) ⊗
        (L.edgeObj 3 1 (vertex_ne rfl) ⊗ L.edgeObj 3 2 (vertex_ne rfl)) =>
        L.tetraEnd (φ 2) (φ 1) (φ 0) x := by
      constructor <;> intros <;>
        simp [tetraEnd, tetraComp, Pivotal.splitFirst, tensorLeftHomEquiv]
    fin_cases v
    exacts [h₀, h₁, h₂, h₃]
  exact ⟨⟨fun φ => L.tetraEnd (φ 2) (φ 1) (φ 0) (φ 3), fun {inst} φ v a b => by
    rw [Subsingleton.elim inst (instDecidableEqFin 4)]
    exact (key φ v).map_add a b, fun {inst} φ v c a => by
    rw [Subsingleton.elim inst (instDecidableEqFin 4)]
    exact (key φ v).map_smul c a⟩, fun _ => rfl⟩

end CategoryTheory.PivotalCategoryB.TetrahedralLabelling

namespace ModifiedTrace

open PivotalCategoryB TensorCat TetrahedralLabelling

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The scalar is additive on a simple object. -/
theorem IsSimple.endScalar_add {V : C} (hV : IsSimple k V) (f g : V ⟶ V) :
    endScalar k (f + g) = endScalar k f + endScalar k g :=
  TensorCat.endScalar_add hV.bijective_algebraMap f g

/-- The scalar commutes with scalars on a simple object. -/
theorem IsSimple.endScalar_smul {V : C} (hV : IsSimple k V) (c : k) (f : V ⟶ V) :
    endScalar k (c • f) = c * endScalar k f :=
  TensorCat.endScalar_smul hV.bijective_algebraMap c f

attribute [local instance] leftDualPairing edgePairing

/-- The modified 6j-symbol is the weighted scalar of the four bent vertices when the colour of
the edge from `2` to `0` is in the family. -/
theorem modifiedSixJ_eq_tetraEnd [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    {A : ObjectProperty C} {d : C → k} (L : TetrahedralLabelling C)
    (hA : A (L.edgeEnd 2 0 (vertex_ne rfl)).1) (x : ∀ τ, L.multiplicitySpace τ) :
    L.modifiedSixJ k A d x = d (L.edgeEnd 2 0 (vertex_ne rfl)).1 *
      endScalar k (L.tetraEnd (x (frame 2)) (x (frame 1)) (x (frame 0)) (x (frame 3))) := by
  rw [modifiedSixJ_eq_cutValue L hA, ← L.cutEnd_tetrahedralGraph x]
  rfl

end ModifiedTrace

namespace FurtherTheory

open PivotalCategoryB TensorCat TetrahedralLabelling ModifiedTrace

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C} {d : C → k}

attribute [local instance] leftDualPairing edgePairing

namespace IsTrivalentAmbidextrous

variable (h : IsTrivalentAmbidextrous k A d)

include h

section Labelling

variable (L : TetrahedralLabelling C) (hL : ∀ a b h, A (L.edgeEnd a b h).1)

include hL

/-- The modified 6j-symbol is multilinear in the vectors at the frame. -/
theorem exists_multilinearMap_frame :
    ∃ Ψ : MultilinearMap k (fun v => L.multiplicitySpace (frame v)) k,
      ∀ x, L.modifiedSixJ k A d x = Ψ fun v => x (frame v) := by
  obtain ⟨Φ, hΦ⟩ := L.exists_multilinearMap_tetraEnd (k := k)
  obtain ⟨hA, hd⟩ := h.signedEnd (hL 2 0 (vertex_ne rfl))
  refine ⟨(h.value hA).compMultilinearMap Φ, fun x => ?_⟩
  rw [modifiedSixJ_eq_tetraEnd L (hL 2 0 _) x, ← hd, LinearMap.compMultilinearMap_apply, hΦ]
  rfl

/-- The modified 6j-symbol is multilinear in one chosen vector at each vertex. -/
theorem exists_multilinearMap (t : Fin 4 → alternatingGroup (Fin 4)) (ht : ∀ v, (t v).1 0 = v) :
    ∃ Φ : MultilinearMap k (fun v => L.multiplicitySpace (t v)) k,
      ∀ x, L.IsSymmetrized x → L.modifiedSixJ k A d x = Φ fun v => x (t v) := by
  obtain ⟨Ψ, hΨ⟩ := h.exists_multilinearMap_frame L hL
  have hf : ∀ v, (frame v).1 0 = v := by decide
  refine ⟨Ψ.compLinearMap fun v => L.carry (t v) (frame v) ((hf v).trans (ht v).symm),
    fun x hx => ?_⟩
  rw [hΨ, MultilinearMap.compLinearMap_apply]
  exact congrArg Ψ (funext fun v => hx.eq_carry (t v) (frame v) _)

/-- The reversal of an edge with the dual colour keeps the modified 6j-symbol. -/
theorem modifiedSixJ_reverse (s : Sym2 (Fin 4)) (x : ∀ τ, L.multiplicitySpace τ) :
    (L.reverse s).modifiedSixJ k A d (L.reverseVectors s x) = L.modifiedSixJ k A d x := by
  have hmem : ∀ (r : Bool) (e : C × Bool), A e.1 →
      A (reverseIf r e).1 ∧ d (reverseIf r e).1 = d e.1
    | false, _, he => ⟨he, rfl⟩
    | true, _, he => ⟨h.rightDual_mem _ he, h.apply_rightDual _ he⟩
  obtain ⟨hA, hd⟩ := hmem (decide (s(2, 0) = s)) _ (hL 2 0 (vertex_ne rfl))
  rw [modifiedSixJ_eq_tetraEnd L (hL 2 0 _) x, modifiedSixJ_eq_tetraEnd (L.reverse s) hA]
  refine congrArg₂ (· * ·) hd ?_
  exact (endScalar_eq_of_iso k (L.reverseEndIso s 2 0 (vertex_ne rfl))
    (L.tetraEnd_naturality (L.reverse s) (fun a b h => (L.reverseEndIso s a b h).hom)
      (L.reverseEndIso_comp_evaluation s) (x (frame 2)) (x (frame 1)) (x (frame 0))
      (x (frame 3)))).symm

end Labelling

/-- The rotations of the tetrahedron keep the modified 6j-symbol of symmetrised vectors. -/
theorem isRelabelInvariant (σ : alternatingGroup (Fin 4)) (L : TetrahedralLabelling C)
    (hL : ∀ a b h, A (L.edgeEnd a b h).1) (x : ∀ τ, L.multiplicitySpace τ)
    (hx : L.IsSymmetrized x) :
    (L.relabel σ).modifiedSixJ k A d (fun τ => x (σ * τ)) = L.modifiedSixJ k A d x := by
  let P (σ : alternatingGroup (Fin 4)) : Prop :=
    ∀ L : TetrahedralLabelling C, (∀ a b h, A (L.edgeEnd a b h).1) →
      ∀ x : ∀ τ, L.multiplicitySpace τ, L.IsSymmetrized x →
        (L.relabel σ).modifiedSixJ k A d (fun τ => x (σ * τ)) = L.modifiedSixJ k A d x
  have mul {σ τ : alternatingGroup (Fin 4)} (hσ : P σ) (hτ : P τ) : P (σ * τ) :=
    fun L hL x hx => Eq.trans (hτ (L.relabel σ) (fun _ _ _ => hL _ _ _) (fun ρ => x (σ * ρ))
      fun ρ => hx (σ * ρ)) (hσ L hL x hx)
  -- a vector at a rotated first edge
  have v {L : TetrahedralLabelling C} (x : ∀ τ, L.multiplicitySpace τ)
      {σ τ : alternatingGroup (Fin 4)} (e : σ = τ) :
      x σ = x τ ≫ eqToHom (congrArg (fun ρ => rowObj (endRow id (L.ends ρ))) e.symm) :=
    L.vector_congr e x
  have three : P rotationThree := fun L hL x hx => by
    have e₂ := (v x (by decide : rotationThree * frame 2 = frame 0 * turn)).trans
      ((Category.comp_id _).trans (hx (frame 0)))
    have e₁ := (v x (by decide : rotationThree * frame 1 = frame 1 * turn * turn)).trans
      ((Category.comp_id _).trans
        ((hx (frame 1 * turn)).trans (congrArg (L.cyclicMap _) (hx (frame 1)))))
    have e₀ := (v x (by decide : rotationThree * frame 0 = frame 3 * turn)).trans
      ((Category.comp_id _).trans (hx (frame 3)))
    have e₃ := (v x (by decide : rotationThree * frame 3 = frame 2 * turn)).trans
      ((Category.comp_id _).trans (hx (frame 2)))
    refine (modifiedSixJ_eq_tetraEnd (L.relabel _) (hL _ _ _) _).trans ?_
    rw [modifiedSixJ_eq_tetraEnd L (hL 2 0 _) x, ← (h.signedEnd (hL 2 0 (vertex_ne rfl))).2,
      h.tetraEnd_rotationThree L fun a b hab => (h.signedEnd (hL a b hab)).1]
    exact congrArg₂ (fun a b => a * endScalar k b) (h.signedEnd (hL 0 3 (vertex_ne rfl))).2.symm
      (congr (congr (congr (congrArg (L.relabel rotationThree).tetraEnd e₂) e₁) e₀) e₃)
  have two : P rotationTwo := fun L hL x hx => by
    have e₂ := (v x (by decide : rotationTwo * frame 2 = frame 1 * turn)).trans
      ((Category.comp_id _).trans (hx (frame 1)))
    have e₁ := (v x (by decide : rotationTwo * frame 1 = frame 2 * turn * turn)).trans
      ((Category.comp_id _).trans
        ((hx (frame 2 * turn)).trans (congrArg (L.cyclicMap _) (hx (frame 2)))))
    have e₀ := (v x (by decide : rotationTwo * frame 0 = frame 3 * turn * turn)).trans
      ((Category.comp_id _).trans
        ((hx (frame 3 * turn)).trans (congrArg (L.cyclicMap _) (hx (frame 3)))))
    have e₃ := (v x (by decide : rotationTwo * frame 3 = frame 0 * turn)).trans
      ((Category.comp_id _).trans (hx (frame 0)))
    refine (modifiedSixJ_eq_tetraEnd (L.relabel _) (hL _ _ _) _).trans ?_
    rw [modifiedSixJ_eq_tetraEnd L (hL 2 0 _) x, ← (h.signedEnd (hL 2 0 (vertex_ne rfl))).2,
      h.tetraEnd_rotationTwo L fun a b hab => (h.signedEnd (hL a b hab)).1]
    exact congrArg₂ (fun a b => a * endScalar k b) (h.signedEnd (hL 1 3 (vertex_ne rfl))).2.symm
      (congr (congr (congr (congrArg (L.relabel rotationTwo).tetraEnd e₂) e₁) e₀) e₃)
  have hp (n : ℕ) : P (rotationThree ^ n) := by
    induction n with
    | zero => exact fun _ _ _ _ => rfl
    | succ n ih => rw [pow_succ]; exact mul ih three
  have key : ∀ σ : alternatingGroup (Fin 4), ∃ i j : Fin 3, σ = rotationThree ^ i.1 ∨
      σ = rotationThree ^ i.1 * rotationTwo * rotationThree ^ j.1 := by decide +kernel
  suffices P σ from this L hL x hx
  obtain ⟨i, j, rfl | rfl⟩ := key σ
  exacts [hp _, mul (mul (hp _) two) (hp _)]

end IsTrivalentAmbidextrous

end FurtherTheory
