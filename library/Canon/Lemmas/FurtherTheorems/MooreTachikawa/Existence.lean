/-
Composites of correspondences exist.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Exists
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.InvariantQuotient
import Canon.Lemmas.Hopf.ReductiveLinearlyReductive
import Canon.FurtherTheorems.MooreTachikawa.Product

/-!
# Existence of composites

The functions on a product of correspondences fixed by a reductive middle group, modulo those that
vanish on the zero locus of its moment map, carry the bracket, the actions of the outer groups and
the scaling.  They are of finite type and their Hamiltonian vectors span, so that they are the
functions on a correspondence.

## Main results

* `FurtherTheorems.MooreTachikawa.Correspondence.exists_isComposite`: composites exist.
-/

noncomputable section

open TensorProduct HopfAlgebra RightComodule GarsideBaxter.MooreTachikawa
open LaurentPolynomial (T)

namespace FurtherTheorems.MooreTachikawa

/-- A scaling induces one on a stable subquotient with the induced bracket. -/
theorem Scaling.exists_subquotient {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
    (s : Scaling P) (S : Subalgebra ℂ A) (hS : ∀ t, ∀ x ∈ S, s.act t x ∈ S)
    (hbr : ∀ x y : S, P.bracket (x : A) y ∈ S) (K : Ideal S)
    (hK : ∀ t, ∀ x : S, x ∈ K → ⟨s.act t x, hS t x x.2⟩ ∈ K) (Q : PoissonAlgebra ℂ (S ⧸ K))
    (hQ : ∀ x y : S, Q.bracket (Ideal.Quotient.mk K x) (Ideal.Quotient.mk K y) =
      Ideal.Quotient.mk K ⟨P.bracket (x : A) y, hbr x y⟩) :
    ∃ c : Scaling Q, ∀ t x,
      c.act t (Ideal.Quotient.mk K x) = Ideal.Quotient.mk K ⟨s.act t x, hS t x x.2⟩ := by
  have := smooth_of_finiteType_of_charZero ℂ (LaurentPolynomial ℂ)
  have hst : s.coaction.IsStable (Subalgebra.toSubmodule S) :=
    isStable_of_forall_point fun t x hx ↦ hS t x hx
  let R := s.isAlgebraCoaction.restrict S hst
  have hR := s.isAlgebraCoaction.isAlgebraCoaction_restrict S hst
  have hRact : ∀ t x, R.reynolds (AlgHom.toLinearMap t) x = ⟨s.act t x, hS t x x.2⟩ := fun t x ↦
    Subtype.ext ((s.isAlgebraCoaction.isEquivariant_val S hst).reynolds_apply _ x)
  have hKs : R.IsStable (K.restrictScalars ℂ) :=
    isStable_of_forall_point fun t x hx ↦ by rw [hRact]; exact hK t x hx
  have hact : ∀ t x, (hR.isAlgebraCoaction_quotient K hKs).point t (Ideal.Quotient.mk K x) =
      Ideal.Quotient.mk K ⟨s.act t x, hS t x x.2⟩ := fun t x ↦ by
    rw [← hRact]
    exact ((hR.isEquivariant_mk K hKs).reynolds_apply _ x).symm
  suffices h : _ by
    obtain ⟨c, hc⟩ := Scaling.exists_of_point (P := Q) (hR.isAlgebraCoaction_quotient K hKs) h
    exact ⟨c, fun t x ↦ (DFunLike.congr_fun (hc t) _).trans (hact t x)⟩
  intro t u v
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [hQ, hact, hact, hact, hQ]
  exact congrArg (Ideal.Quotient.mkₐ ℂ K) (Subtype.ext (s.act_bracket t x y))

/-- Products of commuting maps commute. -/
theorem map_map_comm {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {f f' : A →ₐ[ℂ] A} {g g' : B →ₐ[ℂ] B} (hf : ∀ x, f (f' x) = f' (f x))
    (hg : ∀ x, g (g' x) = g' (g x)) (x : A ⊗[ℂ] B) :
    Algebra.TensorProduct.map f g (Algebra.TensorProduct.map f' g' x) =
      Algebra.TensorProduct.map f' g' (Algebra.TensorProduct.map f g x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [hf, hg]

namespace Correspondence

variable {G H K : ComplexAlgebraicGroup}

/-- The reduction of a correspondence by a reductive group that commutes with the source, the
target and the scaling. -/
theorem exists_reduction (W : Correspondence G K) (d : HamiltonianAction W.poisson H)
    (hH : IsReductive ℂ H.functions) (hs : CommutingActions W.source d)
    (ht : CommutingActions W.target d)
    (hc : ∀ t h x, W.scaling.act t (d.act h x) = d.act h (W.scaling.act t x))
    (hm : ∀ t η, W.scaling.act t (d.comoment η) = t (T 2) • d.comoment η)
    {S : Subalgebra ℂ W.carrier} (hS : ∀ x, x ∈ S ↔ ∀ h, d.act h x = x) :
    ∃ (Z : Correspondence G K) (π : S →ₐ[ℂ] Z.carrier), Function.Surjective π ∧
      (∀ x, π x = 0 ↔ (x : W.carrier) ∈ (Ideal.span (Set.range d.comoment)).radical) ∧
      (∀ x y : S, ∃ r : S, (r : W.carrier) = W.poisson.bracket x y ∧
        π r = Z.poisson.bracket (π x) (π y)) ∧
      (∀ g (x : S), ∃ r : S, (r : W.carrier) = W.source.act g x ∧ π r = Z.source.act g (π x)) ∧
      (∀ k (x : S), ∃ r : S, (r : W.carrier) = W.target.act k x ∧ π r = Z.target.act k (π x)) ∧
      (∀ ξ, ∃ r : S, (r : W.carrier) = W.source.comoment ξ ∧ π r = Z.source.comoment ξ) ∧
      (∀ ζ, ∃ r : S, (r : W.carrier) = W.target.comoment ζ ∧ π r = Z.target.comoment ζ) ∧
      ∀ t (x : S), ∃ r : S, (r : W.carrier) = W.scaling.act t x ∧
        π r = Z.scaling.act t (π x) := by
  have := hH.1
  have := G.finiteType
  have := K.finiteType
  have := smooth_of_finiteType_of_charZero ℂ G.functions
  have := smooth_of_finiteType_of_charZero ℂ K.functions
  have : Nontrivial H.functions :=
    (Bialgebra.counitAlgHom ℂ H.functions).toRingHom.domain_nontrivial
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral hH.hasStableComplements
  have := W.isSymplectic.finiteType
  let I₀ : Ideal W.carrier := Ideal.span (Set.range d.comoment)
  let J : Ideal S := I₀.radical.comap S.val
  have hJ : ∀ x, Ideal.Quotient.mkₐ ℂ J x = 0 ↔ (x : W.carrier) ∈ I₀.radical := fun x ↦
    Ideal.Quotient.eq_zero_iff_mem
  -- operators that commute with the middle group descend
  have hTS : ∀ f : W.carrier →ₐ[ℂ] W.carrier, (∀ h x, d.act h (f x) = f (d.act h x)) →
      ∀ x ∈ S, f x ∈ S := fun f hf x hx ↦ (hS _).2 fun h ↦ by rw [hf, (hS x).1 hx]
  have hTI : ∀ f : W.carrier →ₐ[ℂ] W.carrier, (∀ η, f (d.comoment η) ∈ I₀) →
      ∀ x ∈ I₀.radical, f x ∈ I₀.radical := fun f hf x hx ↦
    have : I₀ ≤ I₀.comap f := Ideal.span_le.2 (by rintro _ ⟨η, rfl⟩; exact hf η)
    map_mem_radical (I := I₀) f (fun y hy ↦ this hy) hx
  -- the bracket
  have hbr : ∀ x y : S, W.poisson.bracket (x : W.carrier) y ∈ S := fun x y ↦ (hS _).2 fun h ↦ by
    rw [d.act_bracket_apply, (hS _).1 x.2, (hS _).1 y.2]
  have hbrI : ∀ f ∈ S, ∀ x ∈ I₀.radical, W.poisson.bracket f x ∈ I₀.radical := fun f hf x hx ↦
    mem_radical_of_derivation (Derivation.mk' (W.poisson.bracket f) fun a b ↦ by
      rw [W.poisson.leibniz, smul_eq_mul, smul_eq_mul]; ring) (fun y hy ↦
        W.poisson.bracket_mem_span (by
          rintro _ ⟨η, rfl⟩
          rw [W.poisson.bracket_swap, d.bracket_comoment_eq_infinitesimal,
            infinitesimal_of_mem_invariants _ (HamiltonianAction.isPointDerivation_toForm η)
              (d.mem_invariants ((hS f).1 hf)), neg_zero]
          exact zero_mem _) hy) hx
  obtain ⟨Q, hQ⟩ := W.poisson.exists_mapOfSurjective S (fun a ha b hb ↦ hbr ⟨a, ha⟩ ⟨b, hb⟩)
    (Ideal.Quotient.mkₐ ℂ J) Ideal.Quotient.mk_surjective fun a b hb ↦
      (hJ _).2 (hbrI a a.2 b ((hJ b).1 hb))
  have hQ' : ∀ x y r : S, (r : W.carrier) = W.poisson.bracket x y →
      Q.bracket (Ideal.Quotient.mk J x) (Ideal.Quotient.mk J y) = Ideal.Quotient.mk J r :=
    fun x y r hr ↦ (hQ x y).trans (congrArg (Ideal.Quotient.mkₐ ℂ J) (Subtype.ext hr.symm))
  -- the actions
  have haS := fun g ↦ hTS (W.source.act g) fun h x ↦ (hs.act g h x).symm
  have hbS := fun k ↦ hTS (W.target.act k) fun h x ↦ (ht.act k h x).symm
  have hcS := fun t ↦ hTS (W.scaling.act t) fun h x ↦ (hc t h x).symm
  have haI := fun g ↦ hTI (W.source.act g) fun η ↦
    Ideal.subset_span ⟨η, (hs.act_comoment g η).symm⟩
  have hbI := fun k ↦ hTI (W.target.act k) fun η ↦
    Ideal.subset_span ⟨η, (ht.act_comoment k η).symm⟩
  have hcI := fun t ↦ hTI (W.scaling.act t) fun η ↦ by
    rw [hm, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨η, rfl⟩)
  have han : ∀ ξ, W.source.comoment ξ ∈ S := fun ξ ↦ (hS _).2 fun h ↦ hs.comoment_act h ξ
  have hbn : ∀ ζ, W.target.comoment ζ ∈ S := fun ζ ↦ (hS _).2 fun h ↦ ht.comoment_act h ζ
  obtain ⟨a, ha, ham⟩ := exists_subquotientAction W.source S haS hbr han J
    (fun g x hx ↦ haI g x hx) Q hQ'
  obtain ⟨b, hb, hbm⟩ := exists_subquotientAction W.target S hbS hbr hbn J
    (fun g x hx ↦ hbI g x hx) Q hQ'
  obtain ⟨c, hc'⟩ := W.scaling.exists_subquotient S hcS hbr J (fun t x hx ↦ hcI t x hx) Q hQ
  have : Algebra.FiniteType ℂ S := (Subalgebra.fg_iff_finiteType S).1 (fg_fixed
    (d := fun _ : Unit ↦ d) hμ (fun _ _ h ↦ (h rfl).elim) fun x ↦
      (hS x).trans ⟨fun h _ ↦ h, fun h ↦ h ()⟩)
  have : Algebra.FiniteType ℂ (S ⧸ J) :=
    .of_surjective (Ideal.Quotient.mkₐ ℂ J) Ideal.Quotient.mk_surjective
  have : IsReduced (S ⧸ J) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (I₀.radical_isRadical.comap S.val)
  have hhol : IsHolonomic Q := W.isHolonomic.invariantQuotient hμ d hS
    (fun h ↦ hTI (d.act h) fun η ↦ Ideal.subset_span ⟨_, (d.act_comoment_adjoint h η).symm⟩)
    (fun ξ ↦ Ideal.le_radical (Ideal.subset_span ⟨ξ, rfl⟩)) ⟨Ideal.Quotient.mk_surjective, hJ⟩
    fun x y ↦ ⟨⟨_, hbr x y⟩, rfl, (hQ x y).symm⟩
  have key : ∀ x y : S, (x : W.carrier) = y → Ideal.Quotient.mk J x = Ideal.Quotient.mk J y :=
    fun x y h ↦ congrArg (Ideal.Quotient.mkₐ ℂ J) (Subtype.ext h)
  refine ⟨{
    carrier := S ⧸ J
    poisson := Q
    isSymplectic := hhol.isHolomorphicSymplecticVariety
    isHolonomic := hhol
    source := a
    target := b
    scaling := c
    act_comm := fun g k u ↦ ?_
    source_comoment := fun g ζ ↦ ?_
    target_comoment := fun k ξ ↦ ?_
    scale_source := fun t g u ↦ ?_
    scale_target := fun t k u ↦ ?_
    scale_source_comoment := fun t ξ ↦ ?_
    scale_target_comoment := fun t ζ ↦ ?_ }, Ideal.Quotient.mkₐ ℂ J, Ideal.Quotient.mk_surjective,
    hJ, fun x y ↦ ⟨_, rfl, (hQ x y).symm⟩, fun g x ↦ ⟨_, rfl, (ha g x).symm⟩,
    fun k x ↦ ⟨_, rfl, (hb k x).symm⟩, fun ξ ↦ ⟨_, rfl, (ham ξ).symm⟩,
    fun ζ ↦ ⟨_, rfl, (hbm ζ).symm⟩, fun t x ↦ ⟨_, rfl, (hc' t x).symm⟩⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [ha, hb, hb, ha]
    exact key _ _ (W.act_comm g k x)
  · rw [hbm, ha]
    exact key _ _ (W.source_comoment g ζ)
  · rw [ham, hb]
    exact key _ _ (W.target_comoment k ξ)
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [ha, hc', hc', ha]
    exact key _ _ (W.scale_source t g x)
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [hb, hc', hc', hb]
    exact key _ _ (W.scale_target t k x)
  · rw [ham, hc']
    exact key ⟨_, hcS t _ (han ξ)⟩ (t (T 2) • ⟨_, han ξ⟩) (W.scale_source_comoment t ξ)
  · rw [hbm, hc']
    exact key ⟨_, hcS t _ (hbn ζ)⟩ (t (T 2) • ⟨_, hbn ζ⟩) (W.scale_target_comoment t ζ)

/-- A map of the first factor extends to a product. -/
theorem act_extendLeft {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {P : PoissonAlgebra ℂ A} (a : HamiltonianAction P G) (Q : PoissonAlgebra ℂ B) (g : G.Point) :
    (a.extendLeft Q).act g = Algebra.TensorProduct.map (a.act g) (AlgHom.id ℂ B) :=
  Algebra.TensorProduct.ext' (a.act_extendLeft g)

/-- A map of the second factor extends to a product. -/
theorem act_extendRight {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (P : PoissonAlgebra ℂ A) {Q : PoissonAlgebra ℂ B} (b : HamiltonianAction Q G) (g : G.Point) :
    (b.extendRight P).act g = Algebra.TensorProduct.map (AlgHom.id ℂ A) (b.act g) :=
  Algebra.TensorProduct.ext' (b.act_extendRight g)

/-- The product of two correspondences as a correspondence between the outer groups. -/
abbrev outer (X : Correspondence G H) (Y : Correspondence H K) : Correspondence G K where
  carrier := X.carrier ⊗[ℂ] Y.carrier
  poisson := X.poisson.tensorProduct Y.poisson
  isSymplectic := (X.prod Y).isSymplectic
  isHolonomic := (X.prod Y).isHolonomic
  source := X.source.extendLeft Y.poisson
  target := Y.target.extendRight X.poisson
  act_comm g k x := by
    rw [act_extendLeft, act_extendRight]
    exact map_map_comm (fun _ ↦ by rfl) (fun _ ↦ by rfl) x
  source_comoment g ζ := (X.source.act_extendLeft g 1 _).trans (by rw [map_one]; rfl)
  target_comoment k ξ := (Y.target.act_extendRight k _ 1).trans (by rw [map_one]; rfl)
  scaling := X.scaling.prod Y.scaling
  scale_source t g x := by
    rw [act_extendLeft, Scaling.prod_act]
    exact map_map_comm (X.scale_source t g) (fun _ ↦ by rfl) x
  scale_target t k x := by
    rw [act_extendRight, Scaling.prod_act]
    exact map_map_comm (fun _ ↦ by rfl) (Y.scale_target t k) x
  scale_source_comoment t ξ := by
    show (X.scaling.prod Y.scaling).act t (X.source.comoment ξ ⊗ₜ 1) =
      t (T 2) • X.source.comoment ξ ⊗ₜ 1
    rw [Scaling.prod_act, Algebra.TensorProduct.map_tmul, map_one, X.scale_source_comoment,
      smul_tmul']
  scale_target_comoment t ζ := by
    show (X.scaling.prod Y.scaling).act t (1 ⊗ₜ Y.target.comoment ζ) =
      t (T 2) • 1 ⊗ₜ Y.target.comoment ζ
    rw [Scaling.prod_act, Algebra.TensorProduct.map_tmul, map_one, Y.scale_target_comoment,
      tmul_smul]

/-- Correspondences compose over a reductive group. -/
theorem exists_isComposite (X : Correspondence G H) (Y : Correspondence H K)
    (hH : IsReductive ℂ H.functions) : ∃ Z, X.IsComposite Y Z := by
  let d : HamiltonianAction (outer X Y).poisson H := X.target.tensor Y.source
  have hd : ∀ h, d.act h = Algebra.TensorProduct.map (X.target.act h) (Y.source.act h) :=
    X.target.tensor_act Y.source
  have hdm : ∀ η, d.comoment η = X.target.comoment η ⊗ₜ[ℂ] (1 : Y.carrier) +
    (1 : X.carrier) ⊗ₜ[ℂ] Y.source.comoment η := fun _ ↦ rfl
  have ha : ∀ g, (outer X Y).source.act g = Algebra.TensorProduct.map (X.source.act g)
    (AlgHom.id ℂ Y.carrier) := act_extendLeft X.source Y.poisson
  have hb : ∀ k, (outer X Y).target.act k = Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier)
    (Y.target.act k) := act_extendRight X.poisson Y.target
  have hc : ∀ t, (outer X Y).scaling.act t = Algebra.TensorProduct.map (X.scaling.act t)
    (Y.scaling.act t) := X.scaling.prod_act Y.scaling
  have hs : CommutingActions (outer X Y).source d := by
    refine ⟨fun g h x ↦ ?_, fun g η ↦ ?_, fun h ξ ↦ ?_⟩
    · rw [hd, ha]
      exact map_map_comm (X.act_comm g h) (fun _ ↦ by rfl) x
    · rw [hdm, ha]
      simp [X.source_comoment]
    · rw [hd]
      exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans
        (congrArg₂ (· ⊗ₜ[ℂ] ·) (X.target_comoment h ξ) (map_one _))
  have ht : CommutingActions (outer X Y).target d := by
    refine ⟨fun k h x ↦ ?_, fun k η ↦ ?_, fun h ζ ↦ ?_⟩
    · rw [hd, hb]
      exact map_map_comm (fun _ ↦ by rfl) (fun y ↦ (Y.act_comm h k y).symm) x
    · rw [hdm, hb]
      simp [Y.target_comoment]
    · rw [hd]
      exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans
        (congrArg₂ (· ⊗ₜ[ℂ] ·) (map_one _) (Y.source_comoment h ζ))
  obtain ⟨Z, π, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := exists_reduction (S := invariants X Y)
    (outer X Y) d hH hs ht (fun t h x ↦ by
      rw [hd, hc]
      exact map_map_comm (X.scale_target t h) (Y.scale_source t h) x) (fun t η ↦ by
      rw [hdm, hc]
      simp [X.scale_target_comoment, Y.scale_source_comoment, smul_tmul']) fun x ↦
        Algebra.mem_iInf.trans (forall_congr' fun h ↦ by rw [hd]; rfl)
  simp only [ha, hb, hc] at h₄ h₅ h₈
  exact ⟨Z, π, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

end Correspondence

end FurtherTheorems.MooreTachikawa
