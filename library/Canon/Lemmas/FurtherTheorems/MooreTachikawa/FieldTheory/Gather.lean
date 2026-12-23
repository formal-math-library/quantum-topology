/-
Symplectic varieties with copies of a group as correspondences between powers.
-/
import Canon.AlgebraicGeometry.Hamiltonian.FieldTheory
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.Gather
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.FieldTheory.Identities
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.ReducedComposite

/-!
# Symplectic varieties with copies of a group

A holomorphic symplectic variety with incoming and outgoing copies of `G` is the same as a
correspondence between two powers of `G`.

## Main definitions

* `HamiltonianAlgebra.toCorrespondence`: the correspondence.

## Main results

* `HamiltonianAlgebra.exists_isomorphic_toCorrespondence`: every correspondence between powers is of
  this form.
* `HamiltonianAlgebra.isomorphic_toCorrespondence`,
  `HamiltonianAlgebra.isComposite_toCorrespondence`,
  `HamiltonianAlgebra.isomorphic_toCorrespondence_prod`: isomorphisms, composites and products are
  those of the powers.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup FurtherTheorems.MooreTachikawa
open FurtherNotions.Hamiltonian
open GarsideBaxter.MooreTachikawa (IsHolonomic)
open LaurentPolynomial (T)

namespace HamiltonianAlgebra

variable {G : ComplexAlgebraicGroup} {ι κ τ : Type} [Finite ι] [Finite κ] [Finite τ]

/-- A power commutes with a scaling when its factors do. -/
theorem scaling_act_comm {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
    {s : Scaling P} {c : HamiltonianAction P (power G ι)} {a : ι → HamiltonianAction P G}
    (hc : ∀ i, pullAction (inclusion G i) c = a i)
    (h : ∀ i t g x, s.act t ((a i).act g x) = (a i).act g (s.act t x))
    (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (p : (power G ι).Point) (x : A) :
    s.act t (c.act p x) = c.act p (s.act t x) := by
  obtain rfl : _ = a := funext hc
  refine act_rel_of_inclusion (R := fun y z ↦ s.act t y = z) (fun i g y z hyz ↦ ?_) p rfl
  rw [h, hyz]

/-- The moment map of a power has the weight of those of the factors. -/
theorem scaling_act_comoment {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
    {s : Scaling P} {c : HamiltonianAction P (power G ι)} {a : ι → HamiltonianAction P G}
    (hc : ∀ i, pullAction (inclusion G i) c = a i)
    (h : ∀ i t ξ, s.act t ((a i).comoment ξ) = t (T 2) • (a i).comoment ξ)
    (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (ζ : (power G ι).LieAlg) :
    s.act t (c.comoment ζ) = t (T 2) • c.comoment ζ := by
  obtain rfl : _ = a := funext hc
  have := Fintype.ofFinite ι
  rw [comoment_eq_finsum, finsum_eq_sum_of_fintype, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ h i t _

/-- A holomorphic symplectic variety with finitely many symplectic leaves and with incoming and
outgoing copies of `G`, as a correspondence between powers of `G`. -/
abbrev toCorrespondence (X : HamiltonianAlgebra (fun _ : ι ⊕ κ ↦ G) True)
    (hX : IsHolonomic X.poisson) : Correspondence (power G ι) (power G κ) where
  carrier := X.carrier
  poisson := X.poisson
  isSymplectic := X.isSymplectic trivial
  isHolonomic := hX
  source := X.underlying.gather.source
  target := X.underlying.gather.target
  act_comm := X.underlying.gather.commutingActions.act
  source_comoment := X.underlying.gather.commutingActions.act_comoment
  target_comoment := X.underlying.gather.commutingActions.comoment_act
  scaling := X.scaling trivial
  scale_source := scaling_act_comm X.underlying.pullAction_source_gather
    fun i ↦ X.scale_act trivial (.inl i)
  scale_target := scaling_act_comm X.underlying.pullAction_target_gather
    fun k ↦ X.scale_act trivial (.inr k)
  scale_source_comoment := scaling_act_comoment X.underlying.pullAction_source_gather
    fun i ↦ X.scale_comoment trivial (.inl i)
  scale_target_comoment := scaling_act_comoment X.underlying.pullAction_target_gather
    fun k ↦ X.scale_comoment trivial (.inr k)

/-- Isomorphisms are those of the powers. -/
theorem isomorphic_toCorrespondence {X Y : HamiltonianAlgebra (fun _ : ι ⊕ κ ↦ G) True}
    {hX : IsHolonomic X.poisson} {hY : IsHolonomic Y.poisson} :
    (X.toCorrespondence hX).Isomorphic (Y.toCorrespondence hY) ↔ X.Isomorphic Y := by
  refine exists_congr fun e ↦ Correspondence.isIsomorphism_iff_relates.trans
    (and_congr_right fun _ ↦ ?_)
  have hR := isAdditive_algEquiv e
  have h₁ := relates_power_iff hR X.underlying.pullAction_source_gather
    Y.underlying.pullAction_source_gather
  have h₂ := relates_power_iff hR X.underlying.pullAction_target_gather
    Y.underlying.pullAction_target_gather
  refine (and_congr_left fun _ ↦ and_congr h₁ h₂).trans ⟨fun h ↦ ⟨?_, ?_, fun _ ↦ h.2⟩, fun h ↦
    ⟨⟨fun i ↦ ⟨?_, h.2.1 (.inl i)⟩, fun k ↦ ⟨?_, h.2.1 (.inr k)⟩⟩, h.2.2 trivial⟩⟩
  · rintro (i | k) g a
    exacts [(h.1.1 i).act g rfl, (h.1.2 k).act g rfl]
  · rintro (i | k) ξ
    exacts [(h.1.1 i).comoment ξ, (h.1.2 k).comoment ξ]
  · rintro g x _ rfl
    exact h.1 (.inl i) g x
  · rintro g x _ rfl
    exact h.1 (.inr k) g x

/-- Every correspondence of powers is given by the actions of the factors. -/
theorem exists_isomorphic_toCorrespondence (X : Correspondence (power G ι) (power G κ)) :
    ∃ (Y : HamiltonianAlgebra (fun _ : ι ⊕ κ ↦ G) True) (hY : IsHolonomic Y.poisson),
      (Y.toCorrespondence hY).Isomorphic X := by
  let V := scatter (ofCommuting X.commutingActions)
  let Y : HamiltonianAlgebra (fun _ : ι ⊕ κ ↦ G) True :=
    { carrier := X.carrier
      poisson := X.poisson
      action := V.action
      act_comm := V.act_comm
      act_comoment := V.act_comoment
      isSymplectic := fun _ ↦ X.isSymplectic
      scaling := fun _ ↦ X.scaling
      scale_act := fun _ i t g x ↦ by
        rcases i with i | k
        exacts [(X.pullSource (inclusion G i)).scale_source t g x,
          (X.pullTarget (inclusion G k)).scale_target t g x]
      scale_comoment := fun _ i t ξ ↦ by
        rcases i with i | k
        exacts [X.scale_source_comoment t _, X.scale_target_comoment t _] }
  have hs : Y.underlying.gather.source = X.source :=
    (eq_powerAction Y.underlying.pairwise_inl (c := X.source) fun _ ↦ rfl).symm
  have ht : Y.underlying.gather.target = X.target :=
    (eq_powerAction Y.underlying.pairwise_inr (c := X.target) fun _ ↦ rfl).symm
  exact ⟨Y, X.isHolonomic, AlgEquiv.refl, fun _ _ ↦ rfl,
    fun g x ↦ congrArg (fun a : HamiltonianAction X.poisson _ ↦ a.act g x) hs,
    fun g x ↦ congrArg (fun a : HamiltonianAction X.poisson _ ↦ a.act g x) ht,
    fun ξ ↦ congrArg (fun a : HamiltonianAction X.poisson _ ↦ a.comoment ξ) hs,
    fun ξ ↦ congrArg (fun a : HamiltonianAction X.poisson _ ↦ a.comoment ξ) ht, fun _ _ ↦ rfl⟩

/-- **Composition over powers.**  Composites are those of the powers. -/
theorem isComposite_toCorrespondence (hG : IsReductive ℂ G.functions)
    {X : HamiltonianAlgebra (fun _ : ι ⊕ κ ↦ G) True}
    {Y : HamiltonianAlgebra (fun _ : κ ⊕ τ ↦ G) True}
    {Z : HamiltonianAlgebra (fun _ : ι ⊕ τ ↦ G) True} {hX : IsHolonomic X.poisson}
    {hY : IsHolonomic Y.poisson} {hZ : IsHolonomic Z.poisson} :
    (X.toCorrespondence hX).IsComposite (Y.toCorrespondence hY) (Z.toCorrespondence hZ) ↔
      IsSymplecticComposite X.split Y.split Z.split := by
  have := hG.1
  have : Nontrivial G.functions :=
    (Bialgebra.counitAlgHom ℂ G.functions).toRingHom.domain_nontrivial
  obtain ⟨μ, hμ⟩ := RightComodule.exists_isNormalizedIntegral hG.hasStableComplements
  have h₁ := X.underlying.gather.commutingActions
  have h₂ := Y.underlying.gather.commutingActions
  have h₃ := Z.underlying.gather.commutingActions
  have ht₁ := X.underlying.pullAction_target_gather
  have hs₂ := Y.underlying.pullAction_source_gather
  refine Iff.symm ((Supplements.Hamiltonian.isSymplecticComposite_iff_fixed (X := X.split)
    (Y := Y.split) (Z := Z.split) (μ := fun _ ↦ μ) (fun _ ↦ hμ)
      (S := Correspondence.invariants (X.toCorrespondence hX) (Y.toCorrespondence hY))
      fun z ↦ ?_).trans (exists_congr fun π ↦
        Iff.trans ?_ Supplements.Hamiltonian.isReduction_iff.symm))
  · have h := invariantsModulo_ofCommuting (X := X.split.underlying) (Y := Y.split.underlying)
      h₁ h₂ ht₁ hs₂ (I := ⊥) fun k g z hz ↦ by rw [Ideal.mem_bot] at hz ⊢; rw [hz, map_zero]
    rw [← mem_invariantsModulo_bot, ← h, mem_invariantsModulo_bot]
    exact Correspondence.mem_invariants.trans (forall_const Unit).symm
  · refine and_congr ?_ ⟨fun h ↦ h trivial, fun h _ ↦ h⟩
    have hmom := momentIdeal_ofCommuting (X := X.split.underlying) (Y := Y.split.underlying)
      h₁ h₂ ht₁ hs₂
    refine (isSubquotient_ofCommuting_iff (X := X.split.underlying) (Y := Y.split.underlying)
      (Z := Z.split.underlying) h₁ h₂ h₃ X.underlying.pullAction_source_gather
      Y.underlying.pullAction_target_gather Z.underlying.pullAction_source_gather
      Z.underlying.pullAction_target_gather).symm.trans ?_
    rw [← hmom]
    rfl

/-- Relabelling the incoming factors permutes the factors of the source. -/
theorem toCorrespondence_reindex {ι' : Type} [Finite ι']
    (X : HamiltonianAlgebra (fun _ : ι ⊕ κ ↦ G) True) (hX : IsHolonomic X.poisson) (σ : ι' ≃ ι) :
    ((X.reindex (σ.sumCongr (Equiv.refl κ))).toCorrespondence hX).Isomorphic
      ((X.toCorrespondence hX).pullSource (powerCongr G σ).symm.toBialgHom) := by
  have hs := powerAction_comp X.underlying.pairwise_inl σ fun _ _ h ↦
    X.underlying.commutingActions_of_ne (Sum.inl_injective.ne (σ.injective.ne h))
  exact ⟨AlgEquiv.refl, fun _ _ ↦ rfl,
    fun g x ↦ congrArg (fun a : HamiltonianAction X.poisson _ ↦ a.act g x) hs, fun _ _ ↦ rfl,
    fun ξ ↦ congrArg (fun a : HamiltonianAction X.poisson _ ↦ a.comoment ξ) hs, fun _ ↦ rfl,
    fun _ _ ↦ rfl⟩

/-- The action of a product of two powers. -/
theorem prodAction_powerAction {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
    {a : τ → HamiltonianAction P G} (ha : Pairwise fun i j ↦ CommutingActions (a i) (a j))
    (e : ι ⊕ κ ≃ τ) (h₁ : Pairwise fun i j ↦ CommutingActions (a (e (.inl i))) (a (e (.inl j))))
    (h₂ : Pairwise fun i j ↦ CommutingActions (a (e (.inr i))) (a (e (.inr j))))
    (h : CommutingActions (powerAction _ h₁) (powerAction _ h₂)) :
    prodAction (powerAction _ h₁) (powerAction _ h₂) h =
      pullAction (powerSum G e).symm.toBialgHom (powerAction a ha) := by
  refine Eq.trans ?_ (prodAction_pullAction _)
  have e₁ := (eq_powerAction h₁ (c := pullAction (inl _ _) (pullAction
    (powerSum G e).symm.toBialgHom (powerAction a ha))) fun i ↦ by
      rw [← pullAction_comp, ← pullAction_comp, inclusion_comp_powerSum_inl,
        pullAction_inclusion_powerAction]).symm
  have e₂ := (eq_powerAction h₂ (c := pullAction (inr _ _) (pullAction
    (powerSum G e).symm.toBialgHom (powerAction a ha))) fun i ↦ by
      rw [← pullAction_comp, ← pullAction_comp, inclusion_comp_powerSum_inr,
        pullAction_inclusion_powerAction]).symm
  congr 1

/-- Incoming factors gathered in two powers, and then in their product. -/
theorem toSource_toCorrespondence {ρ : Type} [Finite ρ] [IsEmpty ρ]
    (X : HamiltonianAlgebra (fun _ : τ ⊕ ρ ↦ G) True) (hX : IsHolonomic X.poisson) (e : ι ⊕ κ ≃ τ) :
    (((X.toCorrespondence hX).pullSource (powerSum G e).symm.toBialgHom).pullTarget
      (powerEmpty G ρ).symm.toBialgHom).Isomorphic
        ((X.reindex (e.trans (Equiv.sumEmpty τ ρ).symm)).toCorrespondence hX).toSource := by
  have hs := prodAction_powerAction X.underlying.pairwise_inl e
    (X.reindex (e.trans (Equiv.sumEmpty τ ρ).symm)).underlying.pairwise_inl
    (X.reindex (e.trans (Equiv.sumEmpty τ ρ).symm)).underlying.pairwise_inr
    (X.reindex (e.trans (Equiv.sumEmpty τ ρ).symm)).underlying.gather.commutingActions
  have ht : pullAction (powerEmpty G ρ).symm.toBialgHom (X.toCorrespondence hX).target =
      HamiltonianWitness.trivialAction X.poisson _ := eq_of_trivialGroup _ _
  exact ⟨AlgEquiv.refl, fun _ _ ↦ rfl,
    fun g x ↦ congrArg (fun a : HamiltonianAction X.poisson _ ↦ a.act g x) hs.symm,
    fun g x ↦ congrArg (fun a : HamiltonianAction X.poisson _ ↦ a.act g x) ht,
    fun ξ ↦ congrArg (fun a : HamiltonianAction X.poisson _ ↦ a.comoment ξ) hs.symm,
    fun ξ ↦ congrArg (fun a : HamiltonianAction X.poisson _ ↦ a.comoment ξ) ht,
    fun _ _ ↦ rfl⟩

section External

variable {ι' κ' ρ μ : Type} [Finite ι'] [Finite κ'] [Finite ρ] [Finite μ]

/-- Products are those of the powers. -/
theorem isomorphic_toCorrespondence_prod {X : HamiltonianAlgebra (fun _ : ι ⊕ κ ↦ G) True}
    {Y : HamiltonianAlgebra (fun _ : ι' ⊕ κ' ↦ G) True}
    {Z : HamiltonianAlgebra (fun _ : ρ ⊕ μ ↦ G) True} {hX : IsHolonomic X.poisson}
    {hY : IsHolonomic Y.poisson} {hZ : IsHolonomic Z.poisson} (e : ι ⊕ ι' ≃ ρ) (e' : κ ⊕ κ' ≃ μ) :
    (((X.toCorrespondence hX).prod (Y.toCorrespondence hY)).pullTarget
        (powerSum G e').toBialgHom).Isomorphic
        ((Z.toCorrespondence hZ).pullSource (powerSum G e).symm.toBialgHom) ↔
      IsProduct (K := fun _ ↦ G) (p := Sum.map (fun i ↦ e (.inl i)) fun i ↦ e' (.inl i))
        (q := Sum.map (fun i ↦ e (.inr i)) fun i ↦ e' (.inr i)) X Y Z := by
  have hbij : Function.Bijective (Sum.elim (Sum.map (fun i ↦ e (.inl i)) fun i ↦ e' (.inl i))
      (Sum.map (fun i ↦ e (.inr i)) fun i ↦ e' (.inr i))) := by
    convert ((Equiv.sumSumSumComm ι κ ι' κ').trans (e.sumCongr e')).bijective using 1
    funext x
    rcases x with (_ | _) | (_ | _) <;> rfl
  refine Iff.trans ?_ (and_iff_right hbij).symm
  refine exists_congr fun f ↦ Correspondence.isIsomorphism_iff_relates.trans
    (and_congr_right fun _ ↦ ?_)
  have hR := isAdditive_algEquiv f
  have h₁ := relates_external_iff hR e X.underlying.pullAction_source_gather
    Y.underlying.pullAction_source_gather Z.underlying.pullAction_source_gather
  have h₂ := relates_external_iff hR e' X.underlying.pullAction_target_gather
    Y.underlying.pullAction_target_gather Z.underlying.pullAction_target_gather
  refine (and_congr_left fun _ ↦ and_congr h₁ ((relates_pullAction_iff _).trans h₂)).trans
    ⟨fun h ↦ ⟨?_, ?_, Sum.rec (fun i ↦ (h.1.1.1 i).comoment) fun i ↦ (h.1.2.1 i).comoment,
      Sum.rec (fun i ↦ (h.1.1.2 i).comoment) fun i ↦ (h.1.2.2 i).comoment, fun _ ↦ h.2⟩,
      fun h ↦ ⟨⟨⟨fun i ↦ ⟨?_, h.2.2.1 (.inl i)⟩, fun i ↦ ⟨?_, h.2.2.2.1 (.inl i)⟩⟩,
        fun i ↦ ⟨?_, h.2.2.1 (.inr i)⟩, fun i ↦ ⟨?_, h.2.2.2.1 (.inr i)⟩⟩, h.2.2.2.2 trivial⟩⟩
  · rintro (i | i) g u
    exacts [(h.1.1.1 i).act g rfl, (h.1.2.1 i).act g rfl]
  · rintro (i | i) g u
    exacts [(h.1.1.2 i).act g rfl, (h.1.2.2 i).act g rfl]
  · rintro g u _ rfl
    exact h.1 (.inl i) g u
  · rintro g u _ rfl
    exact h.2.1 (.inl i) g u
  · rintro g u _ rfl
    exact h.1 (.inr i) g u
  · rintro g u _ rfl
    exact h.2.1 (.inr i) g u

end External

section Two

variable {G H : ComplexAlgebraicGroup}

/-- A holomorphic symplectic variety of two groups with finitely many symplectic leaves, as a
correspondence. -/
abbrev asCorrespondence
    (V : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ H) True)
    (hV : IsHolonomic V.poisson) : Correspondence G H where
  carrier := V.carrier
  poisson := V.poisson
  isSymplectic := V.isSymplectic trivial
  isHolonomic := hV
  source := V.underlying.source
  target := V.underlying.target
  act_comm := V.underlying.commutingActions.act
  source_comoment := V.underlying.commutingActions.act_comoment
  target_comoment := V.underlying.commutingActions.comoment_act
  scaling := V.scaling trivial
  scale_source := V.scale_act trivial (.inl ())
  scale_target := V.scale_act trivial (.inr ())
  scale_source_comoment := V.scale_comoment trivial (.inl ())
  scale_target_comoment := V.scale_comoment trivial (.inr ())

/-- The cotangent bundle as a correspondence. -/
theorem isCotangent_asCorrespondence
    {V : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ G) True}
    {hV : IsHolonomic V.poisson} : (V.asCorrespondence hV).IsCotangent ↔ V.IsCotangentValue := by
  refine exists_congr fun e ↦ ⟨fun h ↦ ⟨⟨h.bracket_base, h.bracket_fibre_base, h.bracket_fibre,
    h.source_base, h.source_fibre, h.target_base, h.target_fibre, h.source_comoment,
    h.target_comoment⟩, fun _ ↦ h.scaling_base⟩, fun ⟨h, hs⟩ ↦ ⟨h.bracket_base,
    h.bracket_fibre_base, h.bracket_fibre, h.act_left_base, h.act_left_fibre, h.act_right_base,
    h.act_right_fibre, h.comoment_left, h.comoment_right, hs trivial, fun t η ↦ ?_⟩⟩
  have h' := V.scale_comoment trivial (.inr ()) t η
  have hr : (V.action (.inr ())).comoment η = -e (fibreFunction η) := h.comoment_right η
  rwa [hr, map_neg, smul_neg, neg_inj] at h'

end Two

/-- With one factor on each side nothing changes. -/
theorem toCorrespondence_unique (X : HamiltonianAlgebra (fun _ : ι ⊕ κ ↦ G) True)
    (hX : IsHolonomic X.poisson) (σ : Unit ≃ ι) (σ' : Unit ≃ κ) :
    (((X.reindex (σ.sumCongr σ')).split.asCorrespondence hX).pullTarget
      (powerUnique G (σ' ()) fun j ↦ (σ'.apply_symm_apply j).symm).toBialgHom).Isomorphic
      ((X.toCorrespondence hX).pullSource
        (powerUnique G (σ ()) fun j ↦ (σ.apply_symm_apply j).symm).symm.toBialgHom) := by
  have hs : X.action (.inl (σ ())) = pullAction (powerUnique G (σ ()) fun j ↦
      (σ.apply_symm_apply j).symm).symm.toBialgHom X.underlying.gather.source := by
    rw [powerUnique_symm, pullAction_source_gather]
  have ht := pullAction_powerUnique X.underlying.pairwise_inr (σ' ())
    fun j ↦ (σ'.apply_symm_apply j).symm
  exact ⟨AlgEquiv.refl, fun _ _ ↦ rfl,
    fun g x ↦ congrArg (fun a : HamiltonianAction X.poisson _ ↦ a.act g x) hs,
    fun g x ↦ congrArg (fun a : HamiltonianAction X.poisson _ ↦ a.act g x) ht,
    fun ξ ↦ congrArg (fun a : HamiltonianAction X.poisson _ ↦ a.comoment ξ) hs,
    fun ξ ↦ congrArg (fun a : HamiltonianAction X.poisson _ ↦ a.comoment ξ) ht, fun _ _ ↦ rfl⟩

end HamiltonianAlgebra
