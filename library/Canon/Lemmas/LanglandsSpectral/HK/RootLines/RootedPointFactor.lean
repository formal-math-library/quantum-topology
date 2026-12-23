import Canon.LanglandsStatement.DetRatio
import Canon.Lemmas.LanglandsSpectral.HK.ChainPointPush
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.SemilinearLines

/-!
# Morphisms of chains with roots on discs are cocartesian over operations and algebras

The maps of lines of a morphism of chains with roots are base changes.  So, when elements of
relative determinants have one image along every morphism of chains, a morphism out of the source
of another factors through it as soon as its operation and algebra do, and in one way.

## Main results

* `LanglandsSpectral.isRunPushed_comp`
* `LanglandsSpectral.rootedChainPoint_existsUnique_factor`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open scoped TensorProduct

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- Images of elements of relative determinants compose. -/
theorem isRunPushed_comp {P Q S : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    (g : ChainPoint.Hom Q S) {D : RootSet P.operation} {E : RootSet Q.operation}
    {F : RootSet S.operation} (h₁ : RootSet.IsComap f.operation D E)
    (h₂ : RootSet.IsComap g.operation E F)
    (h : RootSet.IsComap (ChainPoint.Hom.comp f g).operation D F) {a : P.RunDet D}
    {b : Q.RunDet E} {c : S.RunDet F} (ha : ChainPoint.IsRunPushed f h₁ a b)
    (hb : ChainPoint.IsRunPushed g h₂ b c) :
    ChainPoint.IsRunPushed (ChainPoint.Hom.comp f g) h a c :=
  ha.trans hb h

/-- Equal morphisms of chains with roots have equal maps of lines. -/
theorem rootedHom_root_congr {A C : RootedChainPoint.{u, w} k H X} {f g : A ⟶ C} (e : f = g)
    {D : RootSet A.chain.operation} {E : RootSet C.chain.operation}
    (h : RootSet.IsComap (RootedChainPoint.Hom.chain f).operation D E)
    (h' : RootSet.IsComap (RootedChainPoint.Hom.chain g).operation D E) (x : A.root D) :
    f.root h x = g.root h' x := by
  subst e
  rfl

/-- **A morphism of chains with roots factors uniquely** every morphism out of its source whose
operation and algebra factor through its own, when relative determinants have one image along
every morphism of chains. -/
theorem rootedChainPoint_existsUnique_factor
    (hpush : ∀ {P Q : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D : RootSet P.operation} {E : RootSet Q.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
        Submodule.span Q.algebra (Set.range p) = ⊤ ∧
          ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
    {A B C : RootedChainPoint.{u, w} k H X} (m : A ⟶ B) (l : A ⟶ C)
    (g : B.chain.operation ⟶ C.chain.operation) (ψ : B.chain.algebra ⟶ C.chain.algebra)
    (hg : (RootedChainPoint.Hom.chain m).operation ≫ g = (RootedChainPoint.Hom.chain l).operation)
    (hψ : (RootedChainPoint.Hom.chain m).map ≫ ψ = (RootedChainPoint.Hom.chain l).map) :
    ∃! χ : B ⟶ C, (RootedChainPoint.Hom.chain χ).operation = g ∧
      (RootedChainPoint.Hom.chain χ).map = ψ ∧ m ≫ χ = l := by
  obtain ⟨lc, lr, lspan, lsq, lmul⟩ := l
  obtain ⟨χ₀, ⟨rfl, rfl, hl⟩, huniq⟩ :=
    ChainPoint.existsUnique_factor (RootedChainPoint.Hom.chain m) lc g ψ hg hψ
  subst hl
  let mc := RootedChainPoint.Hom.chain m
  let l₀ : RootedChainPoint.Hom A C := ⟨ChainPoint.Hom.comp mc χ₀, lr, lspan, lsq, lmul⟩
  change ∃! χ : B ⟶ C, (RootedChainPoint.Hom.chain χ).operation = _ ∧
    (RootedChainPoint.Hom.chain χ).map = _ ∧ m ≫ χ = l₀
  have h₁ : ∀ c : RootSet C.chain.operation, RootSet.IsComap mc.operation
      (RootSet.comap mc.operation (RootSet.comap χ₀.operation c))
      (RootSet.comap χ₀.operation c) := fun c => RootSet.isComap_comap _ _
  have hl₀ : ∀ c : RootSet C.chain.operation, RootSet.IsComap l₀.chain.operation
      (RootSet.comap mc.operation (RootSet.comap χ₀.operation c)) c := fun c =>
    (h₁ c).comp (RootSet.isComap_comap χ₀.operation c)
  have : ∀ D, Module.Invertible A.chain.algebra (A.root D) := A.invertible
  have : ∀ D, Module.Invertible B.chain.algebra (B.root D) := B.invertible
  choose r hr hru using fun c => existsUnique_semilinear_extension
    (τ := χ₀.map.hom.toRingHom) (RootedChainPoint.Hom.span_root m (h₁ c)) (fun _ => rfl)
    (l₀.root (hl₀ c))
  let χ : B ⟶ C :=
    { chain := χ₀
      root := fun {E c} h => (r c).comp (B.rootCast h.eq_comap)
      span_root := fun {E c} h => by
        obtain rfl := h.eq_comap
        exact span_range_of_comp (l₀.span_root (hl₀ c)) (hr c)
      root_square := fun {E c} h => by
        obtain rfl := h.eq_comap
        obtain ⟨p, -, hp⟩ := hpush χ₀ h
        obtain ⟨p₀, -, hp₀⟩ := hpush mc (h₁ c)
        obtain ⟨p₁, -, hp₁⟩ := hpush l₀.chain (hl₀ c)
        have key : p.comp (B.square _) = (C.square c).comp (TensorProduct.map (r c) (r c)) := by
          refine tensor_ext_of_span (RootedChainPoint.Hom.span_root m (h₁ c))
            (RootedChainPoint.Hom.span_root m (h₁ c)) fun x y => ?_
          change p (B.square _ (_ ⊗ₜ _)) = C.square c (r c _ ⊗ₜ r c _)
          rw [hr c x, hr c y,
            (hp₁ _ _).1 (l₀.root_square (hl₀ c) x y),
            (hp₀ _ _).1 (RootedChainPoint.Hom.root_square m (h₁ c) x y)]
          exact (hp₁ _ _).1 (isRunPushed_comp mc χ₀ (h₁ c) h (hl₀ c)
            ((hp₀ _ _).2 rfl) ((hp _ _).2 rfl))
        intro x y
        exact (hp _ _).2 (LinearMap.congr_fun key (x ⊗ₜ y)).symm
      root_mul := fun {D₁ D₂ D₃ c₁ c₂ c₃} e₁ e₂ e₃ h h' x y => by
        obtain rfl := e₁.eq_comap
        obtain rfl := e₂.eq_comap
        obtain rfl := e₃.eq_comap
        have key : (r c₃).comp (B.mul h) =
            (C.mul h').comp (TensorProduct.map (r c₁) (r c₂)) := by
          refine tensor_ext_of_span (RootedChainPoint.Hom.span_root m (h₁ c₁))
            (RootedChainPoint.Hom.span_root m (h₁ c₂)) fun x y => ?_
          change r c₃ (B.mul h (_ ⊗ₜ _)) = C.mul h' (r c₁ _ ⊗ₜ r c₂ _)
          rw [hr c₁ x, hr c₂ y,
            ← RootedChainPoint.Hom.root_mul m (h₁ c₁) (h₁ c₂) (h₁ c₃)
              (h.comap (h₁ c₁) (h₁ c₂) (h₁ c₃)) h x y, hr c₃]
          exact l₀.root_mul (hl₀ c₁) (hl₀ c₂) (hl₀ c₃) _ h' x y
        exact LinearMap.congr_fun key (x ⊗ₜ y) }
  refine ⟨χ, ⟨rfl, rfl, RootedChainPoint.Hom.ext' rfl fun {E c} h h' x => ?_⟩, ?_⟩
  · obtain rfl : E = _ := (RootSet.IsComap.of_comp h).eq_comap
    exact (RootedChainPoint.Hom.comp_root m χ h (h₁ c) (RootSet.isComap_comap _ c) x).trans
      (hr c x)
  · rintro χ' ⟨e₁, e₂, e₃⟩
    obtain ⟨χc, χr, χspan, χsq, χmul⟩ := χ'
    obtain rfl : χc = χ₀ :=
      huniq χc ⟨e₁, e₂, congrArg RootedChainPoint.Hom.chain e₃⟩
    refine RootedChainPoint.Hom.ext' rfl fun {E c} h h' x => ?_
    obtain rfl := h.eq_comap
    refine LinearMap.congr_fun (hru c (χr h) fun x => ?_) x
    let χ' : B ⟶ C := ⟨χc, χr, χspan, χsq, χmul⟩
    refine (RootedChainPoint.Hom.comp_root m χ' (hl₀ c) (h₁ c) h x).symm.trans ?_
    exact rootedHom_root_congr e₃ (hl₀ c) (hl₀ c) x

end LanglandsSpectral
