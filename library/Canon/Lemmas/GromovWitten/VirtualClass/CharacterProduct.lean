/-
The Euler class of a product of characters.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Parameter
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Framed

/-!
# The Euler class of a product of characters

The products of the values of two sequences form a sequence, on which two scalars act by their
product.  So the Euler class of a product of two characters is the sum of their Euler classes, on a
space with a map to the non-zero sequences for each of them.

## Main definitions

* `GromovWitten.seqMul`: the products of the values of two sequences.

## Main results

* `GromovWitten.euler_mul`: the Euler class of a product.
-/

open Set Topology AlgebraicTopology StableMappingClass StableMappingClass.Recon

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- The products of the values of two sequences, as a sequence. -/
def seqMul : C(NonzeroSeq × NonzeroSeq, NonzeroSeq) where
  toFun p := ⟨p.1.1.compContinuous ⟨fun k => k.unpair.1, continuous_of_discreteTopology⟩ *
      p.2.1.compContinuous ⟨fun k => k.unpair.2, continuous_of_discreteTopology⟩, fun h => by
    obtain ⟨m, hm⟩ := DFunLike.ne_iff.1 p.1.2
    obtain ⟨n, hn⟩ := DFunLike.ne_iff.1 p.2.2
    have h' := DFunLike.congr_fun h (Nat.pair m n)
    simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply,
      BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, Nat.unpair_pair] at h'
    exact mul_ne_zero hm hn h'⟩
  continuous_toFun := Continuous.subtype_mk
    (((BoundedContinuousFunction.continuous_compContinuous _).comp
      (continuous_subtype_val.comp continuous_fst)).mul
      ((BoundedContinuousFunction.continuous_compContinuous _).comp
        (continuous_subtype_val.comp continuous_snd))) _

/-- The scalars act on a product by their product. -/
theorem seqMul_smul (s t : ℂˣ) (v w : NonzeroSeq) :
    seqMul (s • v, t • w) = (s * t) • seqMul (v, w) :=
  Subtype.ext (BoundedContinuousFunction.ext fun _ => mul_mul_mul_comm (s : ℂ) _ (t : ℂ) _)

/-- The lines of sequences: the homotopy quotient of a point. -/
abbrev SeqLine : Type :=
  HomotopyQuotient Unit (Still Unit)

/-- The line of a sequence. -/
def toSeqLine : C(NonzeroSeq, SeqLine) :=
  ⟨fun v => toHomotopyQuotient ((), fun _ => v), by fun_prop⟩

/-- The product of a line of sequences and a sequence. -/
def lineMul : C(Still SeqLine × (Unit → NonzeroSeq), SeqLine) where
  toFun p := Quotient.lift (fun a : Still Unit × (Unit → NonzeroSeq) =>
    toSeqLine (seqMul (a.2 (), p.2 ()))) (fun a b hab => by
      obtain ⟨t, rfl⟩ := hab
      refine toOrbitSpace_eq_iff.2 ⟨t, Prod.ext rfl (funext fun i => ?_)⟩
      have h := seqMul_smul (t.1 i) 1 (b.2 i) (p.2 i)
      rw [one_smul, mul_one] at h
      exact h.symm) p.1
  continuous_toFun := by
    have hq : IsOpenQuotientMap (Prod.map (toHomotopyQuotient (ι := Unit) (P := Still Unit))
        (id : (Unit → NonzeroSeq) → _)) :=
      (isOpenQuotientMap_toOrbitSpace _).prodMap IsOpenQuotientMap.id
    refine hq.isQuotientMap.continuous_iff.2 ?_
    exact toSeqLine.continuous.comp (seqMul.continuous.comp (by fun_prop))

/-- A line of sequences is not changed by scalars. -/
theorem toSeqLine_smul (t : ℂˣ) (v : NonzeroSeq) : toSeqLine (t • v) = toSeqLine v :=
  toOrbitSpace_eq_iff.2 ⟨⟨fun _ => t, Subgroup.mem_top _⟩, rfl⟩

/-- The product of the lines of sequences. -/
def seqLineMul : C(HomotopyQuotient Unit (Still SeqLine), SeqLine) :=
  ⟨Quotient.lift lineMul fun a b hab => by
    obtain ⟨t, rfl⟩ := hab
    obtain ⟨b, e⟩ := b
    obtain ⟨c, rfl⟩ := Quotient.mk_surjective b
    have h := seqMul_smul 1 (t.1 ()) (c.2 ()) (e ())
    rw [one_smul, one_mul] at h
    exact (congrArg toSeqLine h).trans (toSeqLine_smul _ _), lineMul.continuous.quotient_lift _⟩

/-- The parameter, as a class of the lines of sequences. -/
abbrev seqClass : singularCohomologyB ℂ SeqLine ℂ 2 :=
  coordinateClass Unit (Still Unit) ℂ ()

/-- The homotopy quotient of a path connected space is path connected. -/
instance {P : Type} [TopologicalSpace P] [MulAction (Unit → ℂˣ) P] [PathConnectedSpace P] :
    PathConnectedSpace (HomotopyQuotient Unit P) :=
  Function.Surjective.pathConnectedSpace (f := toHomotopyQuotient (ι := Unit) (P := P))
    Quotient.mk_surjective (ContinuousMap.continuous _)

instance {B : Type} [TopologicalSpace B] [PathConnectedSpace B] : PathConnectedSpace (Still B) :=
  inferInstanceAs (PathConnectedSpace B)

/-- The product with one. -/
theorem one_cup_coordinateClass (P : Type) [TopologicalSpace P] [MulAction (Unit → ℂˣ) P]
    [ContinuousSMul (Unit → ℂˣ) P] : cupProductB (LinearMap.mul ℂ ℂ) GradedMonoid.GOne.one
      (coordinateClass Unit P ℂ ()) = coordinateClass Unit P ℂ () :=
  DirectSum.of_injective (β := fun k => singularCohomologyB ℂ (HomotopyQuotient Unit P) ℂ k) 2
    ((DirectSum.of_mul_of (A := fun k => singularCohomologyB ℂ (HomotopyQuotient Unit P) ℂ k)
      GradedMonoid.GOne.one (coordinateClass Unit P ℂ ())).symm.trans (one_mul _))

/-- The parameter is zero on the product with the sequences. -/
theorem map_toHomotopyQuotient_coordinateClass (P : Type) [TopologicalSpace P]
    [MulAction (Unit → ℂˣ) P] [ContinuousSMul (Unit → ℂˣ) P] :
    singularCohomologyB.map ℂ ℂ 2 toHomotopyQuotient (coordinateClass Unit P ℂ ()) = 0 :=
  ((gysin_toHomotopyQuotient P).2.1 0 _).2 ⟨_, one_cup_coordinateClass P⟩

/-- The class of the lines of sequences is not zero. -/
theorem seqClass_ne_zero : seqClass ≠ 0 := fun h => by
  let e := singularCohomologyZeroEquivOfPathConnected (R := ℂ) (X := SeqLine) (A := ℂ)
  have h1 := (gysin_toHomotopyQuotient (Still Unit)).2.2 0 (surjective_map_toHomotopyQuotient 1)
    (a₁ := e.symm 1) (a₂ := 0) (by
      change cupProductB _ _ seqClass = cupProductB _ _ seqClass
      rw [h, map_zero, map_zero])
  exact one_ne_zero ((e.apply_symm_apply 1).symm.trans ((congrArg e h1).trans (map_zero e)))

variable {G Q : Type} [Group G] [TopologicalSpace Q] [MulAction G Q] [ContinuousConstSMul G Q]
  {K : Subgroup G} {χ χ₁ χ₂ : K →* ℂˣ}

/-- The Euler class of a character with a map to the sequences is the class of their lines. -/
theorem map_seqClass (F : CharacterFrame Q K χ) {σ : C(Q, NonzeroSeq)}
    (h : ∀ (k : K) x, σ (k • x) = χ k • σ x) (f : C(OrbitSpace K Q, SeqLine))
    (hf : ∀ x, f (toOrbitSpace K x) = toSeqLine (σ x)) :
    singularCohomologyB.map ℂ ℂ 2 f seqClass = F.euler ℂ := by
  refine Eq.trans (congrArg (fun f => singularCohomologyB.map ℂ ℂ 2 f seqClass)
    (ContinuousMap.ext fun u => ?_)) (CharacterFrame.map_euler (coordinateFrame ⊤ ()) F ℂ
      { toFun := fun k => ⟨fun _ => χ k, Subgroup.mem_top _⟩
        map_one' := Subtype.ext (funext fun _ => map_one χ)
        map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul χ _ _) } (fun _ => rfl)
      ⟨fun x => (((), fun _ => σ x) : Still Unit × (Unit → NonzeroSeq)), by fun_prop⟩
      fun k x => Prod.ext rfl (funext fun _ => h k x))
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
  exact hf x

/-- **The class of a product of lines** is the sum of the classes. -/
theorem map_seqLineMul : singularCohomologyB.map ℂ ℂ 2 seqLineMul seqClass =
    singularCohomologyB.map ℂ ℂ 2 toBase seqClass +
      coordinateClass Unit (Still SeqLine) ℂ () := by
  let a := singularCohomologyB.map ℂ ℂ 2 seqLineMul seqClass -
    (singularCohomologyB.map ℂ ℂ 2 toBase seqClass + coordinateClass Unit (Still SeqLine) ℂ ())
  have h0 : singularCohomologyB.map ℂ ℂ 2 toHomotopyQuotient a = 0 := by
    rw [← singularCohomologyB.eq_map_fst_of_contractible (fun _ => NonzeroSeq.basic) 2
      (singularCohomologyB.map ℂ ℂ 2 toHomotopyQuotient a)]
    refine (congrArg _ ?_).trans (map_zero _)
    rw [map_sub, map_add, map_toHomotopyQuotient_coordinateClass, add_zero, map_sub,
      singularCohomologyB.map_map, singularCohomologyB.map_map, singularCohomologyB.map_map,
      singularCohomologyB.map_map]
    refine sub_eq_zero.2 (Eq.trans ?_ (LinearMap.congr_fun (singularCohomologyB.map_id ℂ ℂ 2)
      seqClass).symm)
    exact map_seqClass (coordinateFrame ⊤ ())
      (σ := ⟨fun x => seqMul (x.2 (), NonzeroSeq.basic), by fun_prop⟩) (fun t x => by
        have h := seqMul_smul (t.1 ()) 1 (x.2 ()) NonzeroSeq.basic
        rwa [one_smul, mul_one] at h) _ fun _ => rfl
  obtain ⟨y, hy⟩ := ((gysin_toHomotopyQuotient (Still SeqLine)).2.1 0 a).1 h0
  obtain ⟨c, rfl⟩ := exists_eq_smul_one_of_pathConnectedSpace y
  replace hy : c • coordinateClass Unit (Still SeqLine) ℂ () = a := by
    rw [← hy, map_smul, LinearMap.smul_apply]
    exact congrArg (c • ·) (one_cup_coordinateClass _).symm
  let j : C(SeqLine, HomotopyQuotient Unit (Still SeqLine)) :=
    homotopyQuotientMap (P := Still Unit) (P' := Still SeqLine) id
      (ContinuousMap.const _ (toSeqLine NonzeroSeq.basic)) fun _ _ => rfl
  have hj : singularCohomologyB.map ℂ ℂ 2 j (coordinateClass Unit (Still SeqLine) ℂ ()) =
      seqClass := map_coordinateClass ℂ id _ _ ()
  have h1 : singularCohomologyB.map ℂ ℂ 2 j a = 0 := by
    have h2 : singularCohomologyB.map ℂ ℂ 2 (seqLineMul.comp j) seqClass = seqClass :=
      map_seqClass (coordinateFrame ⊤ ())
        (σ := ⟨fun x => seqMul (NonzeroSeq.basic, x.2 ()), by fun_prop⟩) (fun t x => by
          have h := seqMul_smul 1 (t.1 ()) NonzeroSeq.basic (x.2 ())
          rwa [one_smul, one_mul] at h) _ fun _ => rfl
    have h3 : toBase.comp j = ContinuousMap.const SeqLine (toSeqLine NonzeroSeq.basic) :=
      ContinuousMap.ext fun u => by
        obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
        rfl
    rw [map_sub, map_add, singularCohomologyB.map_map, singularCohomologyB.map_map, hj, h2, h3,
      singularCohomologyB.map_const ℂ ℂ two_ne_zero, LinearMap.zero_apply, zero_add, sub_self]
  rw [← hy, map_smul, hj] at h1
  obtain rfl := (smul_eq_zero.1 h1).resolve_right seqClass_ne_zero
  exact sub_eq_zero.1 (hy.symm.trans (zero_smul ℂ _))

/-- **The Euler class of a product of characters** is the sum of their Euler classes. -/
theorem euler_mul (F₁ : CharacterFrame Q K χ₁) (F₂ : CharacterFrame Q K χ₂)
    (F : CharacterFrame Q K χ) (h : ∀ k, χ k = χ₁ k * χ₂ k) {σ₁ σ₂ : C(Q, NonzeroSeq)}
    (h₁ : ∀ (k : K) x, σ₁ (k • x) = χ₁ k • σ₁ x) (h₂ : ∀ (k : K) x, σ₂ (k • x) = χ₂ k • σ₂ x) :
    F.euler ℂ = F₁.euler ℂ + F₂.euler ℂ := by
  let φ : K →* (⊤ : Subgroup (Unit → ℂˣ)) :=
    { toFun := fun k => ⟨fun _ => χ₂ k, Subgroup.mem_top _⟩
      map_one' := Subtype.ext (funext fun _ => map_one χ₂)
      map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul χ₂ _ _) }
  let g : C(Q, Still SeqLine × (Unit → NonzeroSeq)) :=
    ⟨fun x => (toSeqLine (σ₁ x), fun _ => σ₂ x), by fun_prop⟩
  have hg : ∀ (k : K) x, g (k • x) = φ k • g x := fun k x =>
    Prod.ext ((congrArg toSeqLine (h₁ k x)).trans (toSeqLine_smul _ _)) (funext fun _ => h₂ k x)
  let M : C(OrbitSpace K Q, HomotopyQuotient Unit (Still SeqLine)) :=
    CharacterFrame.orbitSpaceLift φ g hg
  have e : singularCohomologyB.map ℂ ℂ 2 (seqLineMul.comp M) seqClass = F.euler ℂ :=
    map_seqClass F (σ := seqMul.comp (σ₁.prodMk σ₂)) (fun k x => by
      rw [h]
      exact (congrArg seqMul (Prod.ext (h₁ k x) (h₂ k x))).trans (seqMul_smul _ _ _ _)) _
      fun _ => rfl
  have e₁ : singularCohomologyB.map ℂ ℂ 2 (toBase.comp M) seqClass = F₁.euler ℂ :=
    map_seqClass F₁ h₁ _ fun _ => rfl
  have e₂ : singularCohomologyB.map ℂ ℂ 2 M (coordinateClass Unit (Still SeqLine) ℂ ()) =
    F₂.euler ℂ := CharacterFrame.map_euler _ F₂ ℂ φ (fun _ => rfl) g hg
  rw [← e, ← e₁, ← e₂, ← singularCohomologyB.map_map, ← singularCohomologyB.map_map,
    map_seqLineMul, map_add]

/-- The Euler class of the trivial character is zero. -/
theorem euler_eq_zero (F : CharacterFrame Q K χ) (h : ∀ k, χ k = 1) : F.euler ℂ = 0 := by
  have hσ : ∀ (k : K) (x : Q), ContinuousMap.const Q NonzeroSeq.basic (k • x) =
      χ k • ContinuousMap.const Q NonzeroSeq.basic x := fun k x => by
    rw [h, one_smul]
    rfl
  exact left_eq_add.1 (euler_mul F F F (fun k => by rw [h, mul_one]) hσ hσ)

end GromovWitten
