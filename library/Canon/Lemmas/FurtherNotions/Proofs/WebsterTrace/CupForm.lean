import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxFlip
import Canon.Lemmas.FloerLinks.Webster.Moves.ExchangeReflection
import Canon.Lemmas.FurtherNotions.Proofs.WebsterTrace.BlockForm
import Canon.Lemmas.FurtherNotions.Proofs.WebsterTrace.DualPairing
import Canon.Lemmas.FurtherNotions.Proofs.WebsterTrace.FreeCup

/-!
# The bimodules of a cup and of a cap are dual

For a cup at the first place the form of the box, with coefficients in the algebra above, is a form
on the bimodule of the cup. It is contravariant for the algebra below and has dual bases, so the
bimodules of the cup and of the cap are dual over the algebra above.

## Main results

* `FurtherNotions.WebsterTrace.below_induction`, `FurtherNotions.WebsterTrace.cup_induction`: induction on
  elements of the algebra below and of the bimodule of the cup.
* `FurtherNotions.WebsterTrace.exists_cupForm`: the form.
* `FurtherNotions.WebsterTrace.nonempty_dualPairing`: the duality.
-/

noncomputable section

universe u v

namespace FurtherNotions.WebsterTrace

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (Triple)
open FloerLinks.Webster
open FloerLinks.Webster.Stendhal
open FloerLinks.Webster.RedKLR FloerLinks.Webster.CupFirst
open scoped TensorProduct Classical

section Induction

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I} [Fact (IsParameterPolynomials C Q)]

omit [Fintype I] in
/-- To check something for all elements below a cup at the first place, check it for diagrams of the
box beside the other strands and for those that act on the cup, also reflected, by zero. -/
theorem below_induction (hmod : HasCapModules C Q D w lamPlus 0 ν)
    {p : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0) → Prop}
    (add : ∀ a b, p a → p b → p (a + b))
    (beside : ∀ (a : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc)
        (lamPlus (0 : Fin (l + 1)).succ))
      (b : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
      (c : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)),
      (∀ m, op c • boxPr C Q D w lamPlus ν m = b • boxPr C Q D w lamPlus ν m) →
      (∀ m, op (TensorProductAlgebra.flip Q lamPlus c) • boxPr C Q D w lamPlus ν m =
        TensorProductAlgebra.flip Q _ b • boxPr C Q D w lamPlus ν m) →
      p (boxBelow C Q w lamPlus ν a * c))
    (behind : ∀ c : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0),
      (∀ x : (cupBimodule C Q D w lamPlus 0 ν).carrier, op c • x = 0) →
      (∀ x : (cupBimodule C Q D w lamPlus 0 ν).carrier,
        op (TensorProductAlgebra.flip Q lamPlus c) • x = 0) → p c)
    (a : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) : p a := by
  have hQ : IsParameterPolynomials C Q := Fact.out
  set μ := Multiset.toFinsupp ν
  set g := Multiset.toFinsupp (capContent C w lamPlus (0 : Fin (l + 1)))
  have hν : Finsupp.toMultiset μ = ν := Multiset.toFinsupp_toMultiset ν
  have hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)) :=
    Multiset.toFinsupp_toMultiset _
  have hpr := fun b m => topValue_smul_boxBeside_pr (D := D) hν hg hQ hmod b m
  have hzero : ∀ (S : Triple (μ + g) (l + 2)), ¬ IsFront S → ∀ y y'
      (x : (cupBimodule C Q D w lamPlus 0 ν).carrier),
      op (toBelow C Q w lamPlus 0 hν hg hQ
        (y * Canon.StendhalAlgebra.e hQ.toOther lamPlus S * y')) • x = 0 := fun S hS y y' x => by
    obtain ⟨z, rfl⟩ := frontClass_surjective hν hg hQ hmod x
    obtain ⟨z, rfl⟩ := toBelow_surjective hν hg hQ z
    show op _ • cupClass C Q D w lamPlus ν _ = 0
    rw [← cupClass_mul, map_mul (toBelow C Q w lamPlus 0 hν hg hQ) (y * _), ← mul_assoc,
      cupClass_mul, ← map_mul, ← mul_assoc]
    rw [show cupClass C Q D w lamPlus ν _ = 0 from frontClass_mul_e_eq_zero hν hg hQ hmod hS _]
    exact smul_zero _
  have hflip : ∀ S : Triple (μ + g) (l + 2), TensorProductAlgebra.flip Q lamPlus
      (toBelow C Q w lamPlus 0 hν hg hQ (Canon.StendhalAlgebra.e hQ.toOther lamPlus S)) =
      toBelow C Q w lamPlus 0 hν hg hQ (Canon.StendhalAlgebra.e hQ.toOther lamPlus S) := fun S => by
    rw [toBelow_apply, StendhalAlgebra.ofOther_e, TensorProductAlgebra.flip_mk,
      StendhalAlgebra.flip_idem]
  obtain ⟨y, rfl⟩ := toBelow_surjective hν hg hQ a
  obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := Submodule.mem_sup.1 (mem_besideSpan_sup (P := hQ.toOther) y)
  have h0 : p 0 := behind 0 (fun x => by rw [MulOpposite.op_zero]; exact zero_smul _ x) fun x => by
    rw [map_zero, MulOpposite.op_zero]; exact zero_smul _ x
  rw [map_add]
  refine add _ _ ?_ ?_
  · suffices h : ∀ c : k, p (toBelow C Q w lamPlus 0 hν hg hQ (c • y₁)) from
      (congrArg (fun z => p (toBelow C Q w lamPlus 0 hν hg hQ z)) (one_smul k y₁)).mp (h 1)
    induction h₁ using Submodule.span_induction with
    | zero => exact fun c => by rw [smul_zero, map_zero]; exact h0
    | add _ _ _ _ h h' => exact fun c => by rw [smul_add, map_add]; exact add _ _ (h c) (h' c)
    | smul c _ _ h => exact fun c' => by rw [smul_smul]; exact h _
    | mem a ha =>
      obtain ⟨x, b, rfl⟩ := ha
      intro c
      rw [map_smul, show toBelow C Q w lamPlus 0 hν hg hQ _ = _ from
        belowValue_boxJoin (w := w) hν hg hQ x b, ← mul_smul_comm, ← map_smul]
      obtain ⟨b', hb, hb'⟩ := exists_flip_restBelow (C := C) (w := w) hν hg hQ (c • b)
      refine beside _ _ _ (fun m => (hpr _ m).symm) fun m => ?_
      rw [← hb', ← hb]
      exact (hpr _ m).symm
  · suffices h : ∀ c : k, p (toBelow C Q w lamPlus 0 hν hg hQ (c • y₂)) from
      (congrArg (fun z => p (toBelow C Q w lamPlus 0 hν hg hQ z)) (one_smul k y₂)).mp (h 1)
    induction h₂ using Submodule.span_induction with
    | zero => exact fun c => by rw [smul_zero, map_zero]; exact h0
    | add _ _ _ _ h h' => exact fun c => by rw [smul_add, map_add]; exact add _ _ (h c) (h' c)
    | smul c _ _ h => exact fun c' => by rw [smul_smul]; exact h _
    | mem a ha =>
      obtain ⟨y, S, y', hS, rfl⟩ := ha
      intro c
      refine behind _ (fun x => ?_) fun x => ?_
      · rw [← smul_mul_assoc, ← smul_mul_assoc]
        exact hzero S hS _ _ x
      · obtain ⟨z, hz⟩ := toBelow_surjective hν hg hQ
          (TensorProductAlgebra.flip Q lamPlus (toBelow C Q w lamPlus 0 hν hg hQ (c • y)))
        obtain ⟨z', hz'⟩ := toBelow_surjective hν hg hQ
          (TensorProductAlgebra.flip Q lamPlus (toBelow C Q w lamPlus 0 hν hg hQ y'))
        have := hzero S hS z' z x
        rwa [map_mul, map_mul, hz, hz', ← hflip, mul_assoc, ← TensorProductAlgebra.flip_mul,
          ← TensorProductAlgebra.flip_mul, ← map_mul, ← map_mul, smul_mul_assoc,
          smul_mul_assoc] at this

omit [Fintype I] in
/-- To check something for all elements of the bimodule of a cup at the first place, check it for
the multiples of the classes of the box. -/
theorem cup_induction (hmod : HasCapModules C Q D w lamPlus 0 ν)
    {p : (cupBimodule C Q D w lamPlus 0 ν).carrier → Prop}
    (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (b : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) m,
      p (b • boxPr C Q D w lamPlus ν m))
    (x : (cupBimodule C Q D w lamPlus 0 ν).carrier) : p x := by
  have hQ : IsParameterPolynomials C Q := Fact.out
  obtain ⟨z, rfl⟩ := frontClass_surjective (Multiset.toFinsupp_toMultiset ν)
    (Multiset.toFinsupp_toMultiset _) hQ hmod x
  show p (cupClass C Q D w lamPlus ν z)
  induction z using below_induction hmod with
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | beside a b c h _ =>
    rw [cupClass_mul, ← TensorProductAlgebra.flip_flip Q _ a, ← boxPr_boxClass, h]
    exact smul _ _
  | behind c h _ =>
    rw [← one_mul c, cupClass_mul, h]
    exact (congrArg p (zero_smul _ _)).mp (smul 0 0)


end Induction

section Coordinates

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I} [Fact (IsParameterPolynomials C Q)]

omit [Fintype I] in
/-- A linear form on the module of the box gives a coordinate on the bimodule of the cup. -/
theorem exists_coordinate (hmod : HasCapModules C Q D w lamPlus 0 ν)
    (f : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₗ[k] k)
    (hf : ∀ y ∈ Submodule.span
      (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
      (killed C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) :
        Set (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))),
      f y = 0) :
    ∃ c : (cupBimodule C Q D w lamPlus 0 ν).carrier →+
        TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν,
      ∀ b p, c (b • boxPr C Q D w lamPlus ν (boxClass C Q D w lamPlus p)) = f p • b := by
  let S : (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →₀
      TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) →+
      (cupBimodule C Q D w lamPlus 0 ν).carrier :=
    Finsupp.liftAddHom fun p => (AddMonoidHom.mk' (fun b : TensorProductAlgebra Q
      (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν => b •
        boxPr C Q D w lamPlus ν (boxClass C Q D w lamPlus p)) fun b b' => add_smul _ _ _)
  let F : (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →₀
      TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) →+
      TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν :=
    Finsupp.liftAddHom fun p => (AddMonoidHom.mk' (fun b : TensorProductAlgebra Q
      (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν => f p • b) fun b b' => smul_add _ _ _)
  have hSs : ∀ p b, S (Finsupp.single p b) =
      b • boxPr C Q D w lamPlus ν (boxClass C Q D w lamPlus p) :=
    fun p b => Finsupp.liftAddHom_apply_single _ _ _
  have hS : Function.Surjective S := fun x => by
    induction x using cup_induction hmod with
    | add x y hx hy =>
      obtain ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩ := And.intro hx hy
      exact ⟨s + t, map_add S s t⟩
    | smul b m =>
      obtain ⟨p, rfl⟩ := boxClass_surjective m
      exact ⟨Finsupp.single p b, hSs p b⟩
  have hker : S.ker ≤ F.ker := fun s hs =>
    sum_apply_smul_eq_zero hmod s.support f hf id s ((Finsupp.liftAddHom_apply _ _).symm.trans hs)
  refine ⟨AddMonoidHom.liftOfSurjective S hS ⟨F, hker⟩, fun b p => ?_⟩
  rw [← hSs]
  exact (AddMonoidHom.liftOfRightInverse_comp_apply S _ (Function.rightInverse_surjInv hS)
    ⟨F, hker⟩ _).trans (Finsupp.liftAddHom_apply_single _ _ _)

end Coordinates

/-- A product acts on a bimodule as the composite. -/
theorem carrier_mul_smul {k : Type v} [CommRing k] {A B : Type u} [Ring A] [Algebra k A] [Ring B]
    [Algebra k B]
    {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
    (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ) (a a' : A) (x : P.carrier) :
    (a * a') • x = a • a' • x :=
  mul_smul a a' x

section CupPairing

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I} [Fact (IsParameterPolynomials C Q)]

variable (C Q D w lamPlus ν) in
/-- The class of a diagram of the box in the bimodule of the cup. -/
def boxValue :
    Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →+
      (cupBimodule C Q D w lamPlus 0 ν).carrier :=
  (boxPr C Q D w lamPlus ν).comp (boxClass C Q D w lamPlus)

omit [Fintype I] in
/-- Killed diagrams have the class zero. -/
theorem boxValue_eq_of_sub_mem
    {s p : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ)}
    (h : s - p ∈ Submodule.span
      (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
      (killed C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) :
        Set (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ)))) :
    boxValue C Q D w lamPlus ν s = boxValue C Q D w lamPlus ν p :=
  congrArg (boxPr C Q D w lamPlus ν) ((Submodule.Quotient.eq _).2 h)

omit [Fintype I] in
/-- Scalars move from the algebra above to the box. -/
theorem smul_smul_boxValue (r : k)
    (b : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (p : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ)) :
    (r • b) • boxValue C Q D w lamPlus ν p = b • boxValue C Q D w lamPlus ν (r • p) := by
  rw [Algebra.smul_def, Algebra.commutes, carrier_mul_smul]
  refine congrArg (b • ·) (((cupBimodule C Q D w lamPlus 0 ν).central r _).trans ?_)
  refine (cupClass_mul _ _).symm.trans (congrArg (cupClass C Q D w lamPlus ν) ?_)
  rw [← Algebra.commutes, ← Algebra.smul_def]
  show r • boxBelow C Q w lamPlus ν (TensorProductAlgebra.flip Q _ p) =
    boxBelow C Q w lamPlus ν (TensorProductAlgebra.flip Q _ (r • p))
  rw [map_smul, map_smul]

omit [Fintype I] in
/-- The box below acts on the classes by reflected multiplication. -/
theorem op_boxBelow_smul_boxValue
    (a p : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ)) :
    op (boxBelow C Q w lamPlus ν a) • boxValue C Q D w lamPlus ν p =
      boxValue C Q D w lamPlus ν (TensorProductAlgebra.flip Q _ a * p) :=
  (boxPr_smul a (boxClass C Q D w lamPlus p)).symm

omit [Fintype I] in
/-- To check something for all elements of the bimodule of the cup, check it for the multiples of
the classes of diagrams of the box. -/
theorem cup_induction' (hmod : HasCapModules C Q D w lamPlus 0 ν)
    {p : (cupBimodule C Q D w lamPlus 0 ν).carrier → Prop}
    (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (b : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) z,
      p (b • boxValue C Q D w lamPlus ν z))
    (x : (cupBimodule C Q D w lamPlus 0 ν).carrier) : p x :=
  cup_induction hmod add (fun b m => by
    obtain ⟨z, rfl⟩ := boxClass_surjective m
    exact smul b z) x

variable (hmod : HasCapModules C Q D w lamPlus 0 ν)
  (H : (cupBimodule C Q D w lamPlus 0 ν).carrier →+ (cupBimodule C Q D w lamPlus 0 ν).carrier →+
    TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
  (δ : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₗ[k]
    Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₗ[k] k)
  (hH : ∀ b p b' p', H (b • boxValue C Q D w lamPlus ν p) (b' • boxValue C Q D w lamPlus ν p') =
    δ p p' • (b * TensorProductAlgebra.flip Q _ b'))

include hmod hH

omit [Fintype I] in
/-- The algebra above moves out of the form on the left. -/
theorem cupForm_smul_left (b : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (x y : (cupBimodule C Q D w lamPlus 0 ν).carrier) : H (b • x) y = b * H x y := by
  refine cup_induction' hmod (p := fun x => H (b • x) y = b * H x y) (fun x x' hx hx' => ?_)
    (fun b₁ p => ?_) x
  · rw [smul_add, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hx, hx',
      mul_add]
  refine cup_induction' hmod (p := fun y => H (b • b₁ • boxValue C Q D w lamPlus ν p) y =
    b * H _ y) (fun y y' hy hy' => ?_) (fun b₂ p' => ?_) y
  · rw [map_add, map_add, hy, hy', mul_add]
  rw [← carrier_mul_smul, hH, hH, mul_smul_comm, mul_assoc]

omit [Fintype I] in
/-- The algebra above moves out of the form on the right, reflected. -/
theorem cupForm_smul_right (b : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (x y : (cupBimodule C Q D w lamPlus 0 ν).carrier) :
    H x (TensorProductAlgebra.flip Q _ b • y) = H x y * b := by
  refine cup_induction' hmod (p := fun x => H x _ = H x y * b) (fun x x' hx hx' => ?_)
    (fun b₁ p => ?_) x
  · rw [map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hx, hx', add_mul]
  refine cup_induction' hmod (p := fun y => H (b₁ • boxValue C Q D w lamPlus ν p)
    (TensorProductAlgebra.flip Q _ b • y) = H _ y * b) (fun y y' hy hy' => ?_) (fun b₂ p' => ?_) y
  · rw [smul_add, map_add, map_add, hy, hy', add_mul]
  rw [← carrier_mul_smul, hH, hH, TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_flip,
    smul_mul_assoc, mul_assoc]

omit [Fintype I] in
/-- **The form is contravariant** for the algebra below. -/
theorem cupForm_op_smul
    (hδ : ∀ b y x, δ (b * y) x = δ y (TensorProductAlgebra.flip Q _ b * x))
    (a : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0))
    (x y : (cupBimodule C Q D w lamPlus 0 ν).carrier) :
    H (op a • x) y = H x (op (TensorProductAlgebra.flip Q lamPlus a) • y) := by
  induction a using below_induction hmod generalizing x y with
  | add a b ha hb =>
    rw [map_add, MulOpposite.op_add, MulOpposite.op_add, add_smul, add_smul, map_add, map_add,
      AddMonoidHom.add_apply, ha, hb]
  | behind a h h' => rw [h, h', map_zero, map_zero, AddMonoidHom.zero_apply]
  | beside a b c h h' =>
    have h1 : ∀ b₀ p, op (boxBelow C Q w lamPlus ν a * c) • (b₀ • boxValue C Q D w lamPlus ν p) =
        (b₀ * b) • boxValue C Q D w lamPlus ν (TensorProductAlgebra.flip Q _ a * p) :=
      fun b₀ p => by
        rw [MulOpposite.op_mul, mul_smul, ← smul_comm b₀, op_boxBelow_smul_boxValue,
          ← smul_comm b₀, carrier_mul_smul]
        exact congrArg (b₀ • ·) (h (boxClass C Q D w lamPlus _))
    have h2 : ∀ b₀ p, op (TensorProductAlgebra.flip Q lamPlus (boxBelow C Q w lamPlus ν a * c)) •
        (b₀ • boxValue C Q D w lamPlus ν p) =
          (b₀ * TensorProductAlgebra.flip Q _ b) • boxValue C Q D w lamPlus ν (a * p) :=
      fun b₀ p => by
        rw [TensorProductAlgebra.flip_mul, flip_boxBelow, MulOpposite.op_mul, mul_smul,
          ← smul_comm b₀, show op _ • boxValue C Q D w lamPlus ν p = _ from
            h' (boxClass C Q D w lamPlus p), ← smul_comm b₀,
          ← smul_comm (TensorProductAlgebra.flip Q _ b)]
        refine Eq.trans (congrArg (fun m => b₀ • TensorProductAlgebra.flip Q _ b • m)
          (op_boxBelow_smul_boxValue _ p)) ?_
        rw [TensorProductAlgebra.flip_flip, carrier_mul_smul]
    refine cup_induction' hmod (p := fun x => H (op _ • x) y = H x _) (fun x x' hx hx' => ?_)
      (fun b₁ p => ?_) x
    · rw [smul_add, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hx, hx']
    refine cup_induction' hmod (p := fun y => H (op _ • b₁ • boxValue C Q D w lamPlus ν p) y =
      H _ (op _ • y)) (fun y y' hy hy' => ?_) (fun b₂ p' => ?_) y
    · rw [smul_add, map_add, map_add, hy, hy']
    rw [h1, h2, hH, hH, hδ, TensorProductAlgebra.flip_flip, TensorProductAlgebra.flip_mul,
      TensorProductAlgebra.flip_flip, mul_assoc]

end CupPairing

section CupDuality

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I} [Fact (IsParameterPolynomials C Q)]

/-- **The form on the bimodule of a cup at the first place**, with values in the algebra above: it
is the form of the box with the coefficients multiplied, and it has dual bases. -/
theorem exists_cupForm (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
    (hd : lamPlus (0 : Fin (l + 1)).succ =
      dualWeight C w (lamPlus (0 : Fin (l + 1)).castSucc))
    (hmod : HasCapModules C Q D w lamPlus 0 ν) :
    ∃ (H : (cupBimodule C Q D w lamPlus 0 ν).carrier →+
          (cupBimodule C Q D w lamPlus 0 ν).carrier →+
          TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
      (δ : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₗ[k]
        Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₗ[k] k)
      (ι : Type) (_ : Fintype ι) (d : ι → ℤ)
      (e e' : ι → (cupBimodule C Q D w lamPlus 0 ν).carrier),
      (∀ b y x, δ (b * y) x = δ y (TensorProductAlgebra.flip Q _ b * x)) ∧
      (∀ b p b' p', H (b • boxValue C Q D w lamPlus ν p) (b' • boxValue C Q D w lamPlus ν p') =
        δ p p' • (b * TensorProductAlgebra.flip Q _ b')) ∧
      (∀ i, e i ∈ (cupBimodule C Q D w lamPlus 0 ν).deg (d i)) ∧
      (∀ i, e' i ∈ (cupBimodule C Q D w lamPlus 0 ν).deg (-d i)) ∧
      (∀ x, ∑ i, H x (e' i) • e i = x) ∧
      ∀ y, ∑ i, TensorProductAlgebra.flip Q _ (H (e i) y) • e' i = y := by
  obtain ⟨δ, ι, hι, d, e, e', hδ, hkill, he, he', hs, hs'⟩ := exists_blockForm C Q D w
    (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) hC hw hd
  choose c hc using fun i => exists_coordinate hmod (δ.flip (e' i)) fun y hy => (hkill y hy _).1
  choose c' hc' using fun i => exists_coordinate hmod (δ (e i)) fun y hy => (hkill y hy _).2
  let H : (cupBimodule C Q D w lamPlus 0 ν).carrier →+ (cupBimodule C Q D w lamPlus 0 ν).carrier →+
      TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => ∑ i, c i x *
        TensorProductAlgebra.flip Q _ (c' i y)) fun y y' => by
        simp only [map_add, mul_add, Finset.sum_add_distrib])
      fun x x' => AddMonoidHom.ext fun y => by
        show ∑ i, c i (x + x') * TensorProductAlgebra.flip Q _ (c' i y) =
          ∑ i, c i x * TensorProductAlgebra.flip Q _ (c' i y) +
            ∑ i, c i x' * TensorProductAlgebra.flip Q _ (c' i y)
        simp only [map_add, add_mul, Finset.sum_add_distrib]
  have hH : ∀ b p b' p', H (b • boxValue C Q D w lamPlus ν p)
      (b' • boxValue C Q D w lamPlus ν p') =
        δ p p' • (b * TensorProductAlgebra.flip Q _ b') := fun b p b' p' => by
    show ∑ i, c i (b • boxValue C Q D w lamPlus ν p) *
      TensorProductAlgebra.flip Q _ (c' i (b' • boxValue C Q D w lamPlus ν p')) = _
    have h := (hkill _ (hs p) p').1
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, map_sum, LinearMap.sum_apply] at h
    rw [← h, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show c i (b • boxValue C Q D w lamPlus ν p) = _ from hc i b p,
      show c' i (b' • boxValue C Q D w lamPlus ν p') = _ from hc' i b' p', map_smul,
      smul_mul_smul_comm, map_smul, LinearMap.smul_apply, smul_eq_mul, LinearMap.flip_apply]
  have hone : ∀ p, boxValue C Q D w lamPlus ν p =
      (1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) •
        boxValue C Q D w lamPlus ν p := fun p => (one_smul _ _).symm
  have hfl1 : TensorProductAlgebra.flip Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) (ν := ν) 1 = 1 := by
    rw [TensorProductAlgebra.flip_apply, map_one, unop_one]
  have hsum : ∀ (b : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
      (v : ι → Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ)) p,
      ∑ i, v i - p ∈ Submodule.span
        (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
        (killed C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) :
          Set (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc)
            (lamPlus (0 : Fin (l + 1)).succ))) →
      ∑ i, b • boxValue C Q D w lamPlus ν (v i) = b • boxValue C Q D w lamPlus ν p :=
    fun b v p h => by
      rw [← Finset.smul_sum, ← map_sum, boxValue_eq_of_sub_mem h]
  refine ⟨H, δ, ι, hι, d, fun i => boxValue C Q D w lamPlus ν (e i),
    fun i => boxValue C Q D w lamPlus ν (e' i), hδ, hH, fun i => boxPr_mem (d i) _ (he i),
    fun i => boxPr_mem (-d i) _ (he' i), fun x => ?_, fun y => ?_⟩
  · refine cup_induction' hmod (p := fun x => ∑ i, H x (boxValue C Q D w lamPlus ν (e' i)) •
      boxValue C Q D w lamPlus ν (e i) = x) (fun x x' hx hx' => ?_) (fun b p => ?_) x
    · simp only [map_add, AddMonoidHom.add_apply, add_smul, Finset.sum_add_distrib, hx, hx']
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hsum b _ p (hs p))
      rw [hone (e' i), hH, hfl1, mul_one, smul_smul_boxValue]
  · refine cup_induction' hmod (p := fun y => ∑ i, TensorProductAlgebra.flip Q _
      (H (boxValue C Q D w lamPlus ν (e i)) y) • boxValue C Q D w lamPlus ν (e' i) = y)
      (fun y y' hy hy' => ?_) (fun b p => ?_) y
    · simp only [map_add, add_smul, Finset.sum_add_distrib, hy, hy']
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hsum b _ p (hs' p))
      rw [hone (e i), hH, one_mul, map_smul, TensorProductAlgebra.flip_flip, smul_smul_boxValue]

/-- **The bimodules of a cup and of a cap at the first place are dual over the algebra above.** -/
theorem nonempty_dualPairing (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
    (hd : lamPlus (0 : Fin (l + 1)).succ =
      dualWeight C w (lamPlus (0 : Fin (l + 1)).castSucc))
    (hmod : HasCapModules C Q D w lamPlus 0 ν) :
    Nonempty (DualPairing (capBimodule C Q D w lamPlus 0 ν)
      (cupBimodule C Q D w lamPlus 0 ν)) := by
  obtain ⟨H, δ, ι, hι, d, e, e', hδ, hH, he, he', hs, hs'⟩ := exists_cupForm (Q := Q) (ν := ν)
    hC hw hd hmod
  obtain ⟨f, hf⟩ := isReflection_cup_cap (C := C) (Q := Q) (D := D) w lamPlus 0 ν
  obtain ⟨hl, hr, hdeg⟩ := hf.symm (TensorProductAlgebra.flip_flip Q _)
    (TensorProductAlgebra.flip_flip Q _)
  exact ⟨{
    form := AddMonoidHom.mk' (fun x => (H x).comp f.symm.toAddMonoidHom) fun x x' =>
      AddMonoidHom.ext fun y => by rw [map_add]; rfl
    form_smul_left := fun b x y => cupForm_smul_left hmod H δ hH b x _
    form_smul_right := fun b x y => (congrArg (H x) (hr b y)).trans
      (cupForm_smul_right hmod H δ hH b x _)
    form_smul_mid := fun a x y => (cupForm_op_smul hmod H δ hH hδ a x _).trans
      (congrArg (H x) (hl a y)).symm
    ι := ι
    fintype := hι
    d := d
    e := e
    e' := fun i => f (e' i)
    e_mem := he
    e'_mem := fun i => (hf.2.2 _ _).1 (he' i)
    sum_e := fun x => Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (fun y => H x y • e i)
      (f.symm_apply_apply _)) (hs x)
    sum_e' := fun y => by
      obtain ⟨y, rfl⟩ := f.surjective y
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((map_sum f _ Finset.univ).symm.trans
        (congrArg f (hs' y)))
      rw [hf.1, TensorProductAlgebra.flip_flip]
      exact congrArg (fun y => op (H (e i) y) • f (e' i)) (f.symm_apply_apply y) }⟩

end CupDuality

end FurtherNotions.WebsterTrace

end
