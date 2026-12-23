import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.RootSystem

/-!
# The initial chain with roots under given roots of all runs

Solutions of the table of squares of products and prescribed maps are the chains with roots under
given roots of all runs of a chain.  So among those chains with roots there is an initial one,
finite over the chain.

## Main results

* `LanglandsTheory.Hecke.exists_universal_rootSolution`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open scoped TensorProduct

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {c : ChainPoint.{u, w} X (hopfGroup k H)} {Q : RunRoots c}
  {v : RootedChainPoint.{u, w} k H X} {P : Type} [Finite P] {a : P → RootSet v.chain.operation}
  {b : P → RootSet c.operation} {σ₀ : v.chain.algebra ⟶ c.algebra}
  {θ₀ : ∀ p, v.chain.RunDet (a p) →ₛₗ[σ₀.hom.toRingHom] c.RunDet (b p)}
  (hinv : ∀ (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
  (hmul : ∀ (A : ChainPoint.{u, w} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet A.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ m : A.RunDet D₁ ⊗[A.algebra] A.RunDet D₂ →ₗ[A.algebra] A.RunDet D₃,
      Function.Bijective m ∧ ∀ x₁ x₂ x₃, A.IsRunComposite h x₁ x₂ x₃ ↔ x₃ = m (x₁ ⊗ₜ x₂))
  (hcomp : ∀ {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {x₁ x₂ x₃ y₁ y₂ y₃},
    ChainPoint.IsRunPushed f h₁ x₁ y₁ → ChainPoint.IsRunPushed f h₂ x₂ y₂ →
      ChainPoint.IsRunPushed f h₃ x₃ y₃ → A.IsRunComposite h x₁ x₂ x₃ →
        B.IsRunComposite h' y₁ y₂ y₃)

/-- An element is pushed along equal morphisms of chains alike. -/
theorem isRunPushed_congr {A B : ChainPoint.{u, w} X (hopfGroup k H)} {f g : ChainPoint.Hom A B}
    (e : f = g) {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E) (h' : RootSet.IsComap g.operation D E) {x : A.RunDet D}
    {y : B.RunDet E} (hxy : ChainPoint.IsRunPushed f h x y) : ChainPoint.IsRunPushed g h' x y := by
  subst e
  exact hxy

section OfTable

variable {S : CommAlgCat.{u} k} {τ : c.algebra ⟶ S}
  (sol : (rootTable Q θ₀ hmul).Solution (S := (pushed c τ).algebra) (pushHom c τ).map)

/-- The map of the root of a run to the line of a solution. -/
def tableRoot {D E : RootSet c.operation}
    (h : RootSet.IsComap (pushHom c τ).operation D E) :
    Q.root D →ₛₗ[(pushHom c τ).map.hom.toRingHom] sol.line E :=
  (sol.base E).comp (Q.cast (RootSet.isComap_id_iff.1 h))

/-- The map of a prescribed root to the line of a solution. -/
def tableExtra {p : P} {E : RootSet c.operation}
    (h : RootSet.IsComap (pushHom c τ).operation (b p) E) :
    v.root (a p) →ₛₗ[(σ₀ ≫ (pushHom c τ).map).hom.toRingHom] sol.line E :=
  semilinearComp (ν := (σ₀ ≫ (pushHom c τ).map).hom.toRingHom)
    (((eqToHom (congrArg sol.line (RootSet.isComap_id_iff.1 h : b p = E))).hom :
      sol.line (b p) →ₗ[(pushed c τ).algebra] sol.line E).comp (sol.extra p))
    (baseRootMap v a σ₀ p) (fun _ => rfl)

/-- The maps of the roots of runs to a solution square to pushed elements. -/
theorem isRootSquare_tableRoot {D E : RootSet c.operation}
    (h : RootSet.IsComap (pushHom c τ).operation D E) :
    ∀ x y, ChainPoint.IsRunPushed (pushHom c τ) h (Q.square D (x ⊗ₜ y))
      (solutionSquare hpush hmul sol E (tableRoot hmul sol h x ⊗ₜ tableRoot hmul sol h y)) := by
  obtain rfl : D = E := RootSet.isComap_id_iff.1 h
  intro x y
  exact (exists_solutionSquare hpush hmul sol D).choose_spec x y

/-- The prescribed maps to a solution square to pushed elements. -/
theorem isRunPushed_tableExtra {p : P} {E : RootSet c.operation}
    (h : RootSet.IsComap (pushHom c τ).operation (b p) E) (x y : v.root (a p)) :
    ChainPoint.IsRunPushed (pushHom c τ) h (θ₀ p (v.square (a p) (x ⊗ₜ y)))
      (solutionSquare hpush hmul sol E (tableExtra hmul sol h x ⊗ₜ tableExtra hmul sol h y)) := by
  obtain rfl : b p = E := RootSet.isComap_id_iff.1 h
  obtain ⟨q, -, hq⟩ := hpush (pushHom c τ) (D := b p) (E := b p) (RootSet.isComap_id_iff.2 rfl)
  refine (hq _ _).2 ?_
  rw [← square_extraSquare (θ₀ := θ₀) hmul p x y]
  refine (congrArg (solutionSquare hpush hmul sol (b p))
    (sol.extra_square p (baseRootMap v a σ₀ p x) (baseRootMap v a σ₀ p y))).trans ?_
  exact square_map_map
    (fun x y => (hq _ _).1 ((exists_solutionSquare hpush hmul sol (b p)).choose_spec x y)) _

/-- The prescribed maps to a solution commute with products. -/
theorem tableExtra_mul {p q r : P} {E₁ E₂ E₃ : RootSet c.operation}
    (h₁ : RootSet.IsComap (pushHom c τ).operation (b p) E₁)
    (h₂ : RootSet.IsComap (pushHom c τ).operation (b q) E₂)
    (h₃ : RootSet.IsComap (pushHom c τ).operation (b r) E₃)
    (ha : RootSet.IsSplit (a p) (a q) (a r)) (he : RootSet.IsSplit E₁ E₂ E₃) (x : v.root (a p))
    (y : v.root (a q)) :
    tableExtra hmul sol h₃ (v.mul ha (x ⊗ₜ y)) =
      sol.mul he (tableExtra hmul sol h₁ x ⊗ₜ tableExtra hmul sol h₂ y) := by
  obtain rfl : b p = E₁ := RootSet.isComap_id_iff.1 h₁
  obtain rfl : b q = E₂ := RootSet.isComap_id_iff.1 h₂
  obtain rfl : b r = E₃ := RootSet.isComap_id_iff.1 h₃
  exact (congrArg (sol.extra r) (sourceMul_baseRootMap hmul ⟨ha, he⟩ x y).symm).trans
    (sol.extra_mul ⟨ha, he⟩ _ _)

/-- The chain with roots of a solution of the table, with its maps. -/
def ofTableSolution : RootSolution Q v a b σ₀ θ₀ where
  point := solutionPoint hinv hpush hmul hcomp sol
  hom := pushHom c τ
  isIso := inferInstanceAs (IsIso (𝟙 c.operation))
  root h := tableRoot hmul sol h
  root_square h := isRootSquare_tableRoot hpush hmul sol h
  extra h := tableExtra hmul sol h
  extra_square h := isRunPushed_tableExtra hpush hmul sol h
  extra_mul h₁ h₂ h₃ ha he := tableExtra_mul hmul sol h₁ h₂ h₃ ha he

end OfTable

section ToTable

variable (s : RootSolution Q v a b σ₀ θ₀)

/-- The run of a solution over a run of the chain. -/
abbrev overRun (D : RootSet c.operation) : RootSet s.point.chain.operation :=
  have := s.isIso
  RootSet.comap (inv s.hom.operation) D

omit [Finite P] in
/-- A run lies over its run in a solution. -/
theorem isComap_overRun (D : RootSet c.operation) :
    RootSet.IsComap s.hom.operation D (overRun s D) :=
  have := s.isIso
  isComap_inv _ D

omit [Finite P] in
/-- A run of a solution over a run of the chain is the one. -/
theorem eq_overRun {D : RootSet c.operation} {E : RootSet s.point.chain.operation}
    (h : RootSet.IsComap s.hom.operation D E) : E = overRun s D :=
  have := s.isIso
  eq_of_isComap h

omit [Finite P] in
/-- Splits of runs are splits of the runs over them. -/
theorem isSplit_overRun {D₁ D₂ D₃ : RootSet c.operation} (h : RootSet.IsSplit D₁ D₂ D₃) :
    RootSet.IsSplit (overRun s D₁) (overRun s D₂) (overRun s D₃) :=
  h.comap (RootSet.isComap_comap _ _) (RootSet.isComap_comap _ _) (RootSet.isComap_comap _ _)

omit [Finite P] in
include hinv hpush in
/-- The maps of roots of a solution span. -/
theorem span_root (D : RootSet c.operation) :
    Submodule.span s.point.chain.algebra (Set.range (s.root (isComap_overRun s D))) = ⊤ := by
  have := s.point.invertible
  have := hinv s.point.chain
  obtain ⟨q, hq, hq'⟩ := hpush s.hom (isComap_overRun s D)
  exact span_range_of_square (Q.square_bijective D).surjective
    (s.point.square_bijective _).surjective hq
    fun x y => (hq' _ _).1 (s.root_square (isComap_overRun s D) x y)

omit [Finite P] in
/-- The prescribed map on the base change. -/
theorem exists_tableExtra (p : P) :
    ∃ g : baseRoot v a σ₀ p →ₛₗ[s.hom.map.hom.toRingHom] s.point.root (overRun s (b p)),
      ∀ x, g (baseRootMap v a σ₀ p x) = s.extra (isComap_overRun s (b p)) x := by
  have := v.invertible (a p)
  have := invertible_baseRoot (σ₀ := σ₀) (v := v) (a := a) p
  obtain ⟨g, hg, -⟩ := existsUnique_semilinear_extension (τ := s.hom.map.hom.toRingHom)
    (span_baseRootMap (σ₀ := σ₀) (v := v) (a := a) p)
    (fun _ => rfl : ∀ x, (σ₀ ≫ s.hom.map).hom.toRingHom x =
      s.hom.map.hom.toRingHom (σ₀.hom.toRingHom x)) (s.extra (isComap_overRun s (b p)))
  exact ⟨g, hg⟩

include hpush hcomp in
/-- The square of a product of roots in a solution is prescribed. -/
theorem square_tableMul {D₁ D₂ D₃ : RootSet c.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    (x₁ y₁ : Q.root D₁) (x₂ y₂ : Q.root D₂) :
    s.point.square (overRun s D₃)
        (s.point.mul (isSplit_overRun s h)
            (s.root (isComap_overRun s D₁) x₁ ⊗ₜ s.root (isComap_overRun s D₂) x₂) ⊗ₜ
          s.point.mul (isSplit_overRun s h)
            (s.root (isComap_overRun s D₁) y₁ ⊗ₜ s.root (isComap_overRun s D₂) y₂)) =
      s.point.square (overRun s D₃) (TensorProduct.map (s.root (isComap_overRun s D₃))
        (s.root (isComap_overRun s D₃))
        ((rootTable Q θ₀ hmul).mulSquare h ((x₁ ⊗ₜ x₂) ⊗ₜ (y₁ ⊗ₜ y₂)))) := by
  obtain ⟨q, -, hq⟩ := hpush s.hom (isComap_overRun s D₃)
  obtain ⟨cS, -, hcS⟩ := hmul s.point.chain (isSplit_overRun s h)
  rw [(hcS _ _ _).1 (s.point.square_mul (isSplit_overRun s h) _ _ _ _),
    square_map_map (fun x y => (hq _ _).1 (s.root_square (isComap_overRun s D₃) x y)),
    square_mulSquare]
  exact ((hcS _ _ _).1 (hcomp s.hom (isComap_overRun s D₁) (isComap_overRun s D₂)
    (isComap_overRun s D₃) h (isSplit_overRun s h) (s.root_square (isComap_overRun s D₁) x₁ y₁)
    (s.root_square (isComap_overRun s D₂) x₂ y₂) ((hq _ _).2 rfl)
    (((hmul c h).choose_spec.2 _ _ _).2 rfl))).symm

/-- A solution as a solution of the table. -/
def toTableSolution : (rootTable Q θ₀ hmul).Solution s.hom.map where
  line D := s.point.root (overRun s D)
  invertible D := s.point.invertible _
  base D := s.root (isComap_overRun s D)
  span_base := span_root hinv hpush s
  mul h := s.point.mul (isSplit_overRun s h)
  mul_square {D₁ D₂ D₃} h x y := by
    apply (s.point.square_bijective (overRun s D₃)).injective
    induction x using TensorProduct.induction_on with
    | zero => simp only [LinearMap.map_zero, TensorProduct.zero_tmul]
    | add x x' hx hx' => simp only [LinearMap.map_add, TensorProduct.add_tmul, hx, hx']
    | tmul x₁ x₂ =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [LinearMap.map_zero, TensorProduct.tmul_zero]
      | add y y' hy hy' => simp only [LinearMap.map_add, TensorProduct.tmul_add, hy, hy']
      | tmul y₁ y₂ => exact square_tableMul hpush hmul hcomp s h x₁ y₁ x₂ y₂
  extra p := (exists_tableExtra s p).choose
  extra_square p := by
    have := v.invertible (a p)
    have := invertible_baseRoot (σ₀ := σ₀) (v := v) (a := a) p
    have := s.point.invertible
    intro x y
    have key : TensorProduct.map (exists_tableExtra s p).choose (exists_tableExtra s p).choose =
        (TensorProduct.map (s.root (isComap_overRun s (b p)))
          (s.root (isComap_overRun s (b p)))).comp
          ((rootTable Q θ₀ hmul).extraSquare p) := by
      refine tensor_ext_of_span (span_baseRootMap p) (span_baseRootMap p) fun x y => ?_
      apply (s.point.square_bijective (overRun s (b p))).injective
      obtain ⟨q, -, hq⟩ := hpush s.hom (isComap_overRun s (b p))
      rw [TensorProduct.map_tmul, (exists_tableExtra s p).choose_spec,
        (exists_tableExtra s p).choose_spec, LinearMap.comp_apply,
        square_map_map (fun x y => (hq _ _).1 (s.root_square (isComap_overRun s (b p)) x y)),
        square_extraSquare]
      exact (hq _ _).1 (s.extra_square (isComap_overRun s (b p)) x y)
    exact LinearMap.congr_fun key (x ⊗ₜ y)
  mul_assoc h₁₂ h h₂₃ h' x y z := s.point.mul_mul (isSplit_overRun s h₁₂) (isSplit_overRun s h)
    (isSplit_overRun s h₂₃) (isSplit_overRun s h') _ _ _
  mul_comm h h' x y := s.point.mul_swap (isSplit_overRun s h) (isSplit_overRun s h') _ _
  extra_mul {p q r} h := by
    have := v.invertible (a p)
    have := v.invertible (a q)
    have := invertible_baseRoot (σ₀ := σ₀) (v := v) (a := a) p
    have := invertible_baseRoot (σ₀ := σ₀) (v := v) (a := a) q
    intro x y
    have key : (exists_tableExtra s r).choose.comp ((rootTable Q θ₀ hmul).sourceMul h) =
        (s.point.mul (isSplit_overRun s h.2)).comp
          (TensorProduct.map (exists_tableExtra s p).choose (exists_tableExtra s q).choose) := by
      refine tensor_ext_of_span (span_baseRootMap p) (span_baseRootMap q) fun x y => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, sourceMul_baseRootMap, TensorProduct.map_tmul,
        (exists_tableExtra s p).choose_spec, (exists_tableExtra s q).choose_spec,
        (exists_tableExtra s r).choose_spec]
      exact s.extra_mul (isComap_overRun s (b p)) (isComap_overRun s (b q))
        (isComap_overRun s (b r)) h.1 (isSplit_overRun s h.2) x y
    exact LinearMap.congr_fun key (x ⊗ₜ y)

end ToTable

include hinv hpush hmul hcomp in
/-- **The initial chain with roots under roots of all runs**, over the operation of the chain
and finite over it. -/
theorem exists_universal_rootSolution :
    ∃ (s : RootSolution Q v a b σ₀ θ₀) (h : c.operation = s.point.chain.operation),
      s.hom.operation = eqToHom h ∧ s.hom.map.hom.toRingHom.Finite ∧
      ∀ s' : RootSolution Q v a b σ₀ θ₀, ∃! χ : s.point ⟶ s'.point, s.Carries s' χ := by
  obtain ⟨B, σ, sol₀, hfin, huniv⟩ := (rootTable Q θ₀ hmul).exists_universal
  let sol : (rootTable Q θ₀ hmul).Solution (S := (pushed c σ).algebra) (pushHom c σ).map := sol₀
  refine ⟨ofTableSolution hinv hpush hmul hcomp sol, rfl, rfl, hfin, fun s' => ?_⟩
  have := sol.invertible
  have := s'.point.invertible
  have := hinv (pushed c σ)
  let sol' := toTableSolution hinv hpush hmul hcomp s'
  obtain ⟨π, ⟨hσπ, hπ⟩, hπu⟩ := huniv _ _ sol'
  obtain ⟨χ₀, ⟨hop, hmap, hχ⟩, hχu⟩ := LanglandsSpectral.ChainPoint.existsUnique_factor
    (pushHom c σ) s'.hom s'.hom.operation π (Category.id_comp _) hσπ
  subst hmap
  have hν : ∀ x, s'.hom.map.hom.toRingHom x = χ₀.map.hom.toRingHom (σ.hom.toRingHom x) := fun x =>
    (congrArg (fun f : c.algebra ⟶ s'.point.chain.algebra => f.hom x) hσπ).symm
  choose r hr hru using fun D => existsUnique_semilinear_extension
    (τ := χ₀.map.hom.toRingHom) (sol.span_base D) hν (s'.root (isComap_overRun s' D))
  obtain ⟨hrmul, hrextra⟩ := hπ r hr
  have hE : ∀ {D : RootSet c.operation} {E : RootSet s'.point.chain.operation},
      RootSet.IsComap χ₀.operation D E → overRun s' D = E := fun {D E} h =>
    (eq_overRun s' (hop ▸ h)).symm
  let χ : (ofTableSolution hinv hpush hmul hcomp sol).point ⟶ s'.point :=
    { chain := χ₀
      root := fun {D E} h => semilinearComp (s'.point.rootCast (hE h)) (r D) (fun _ => rfl)
      span_root := fun {D E} h => by
        obtain rfl := hE h
        exact span_range_of_comp (span_root hinv hpush s' D) (hr D)
      root_square := fun {D E} h => by
        obtain rfl := hE h
        intro x y
        obtain ⟨p₁, -, hp₁⟩ := hpush χ₀ h
        obtain ⟨p₀, -, hp₀⟩ := hpush (pushHom c σ) (D := D) (E := D) (RootSet.isComap_id_iff.2 rfl)
        obtain ⟨p', -, hp'⟩ := hpush s'.hom (isComap_overRun s' D)
        have key : p₁.comp (solutionSquare hpush hmul sol D) =
            (s'.point.square (overRun s' D)).comp (TensorProduct.map (r D) (r D)) := by
          refine tensor_ext_of_span (sol.span_base D) (sol.span_base D) fun a b => ?_
          rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul]
          refine Eq.trans ?_ (congrArg₂ (fun u w => s'.point.square (overRun s' D) (u ⊗ₜ w))
            (hr D a) (hr D b)).symm
          refine Eq.trans ?_ ((hp' _ _).1 (s'.root_square (isComap_overRun s' D) a b)).symm
          refine (hp' _ _).1 (isRunPushed_congr hχ ((RootSet.isComap_id_iff.2 rfl).comp h) _
            (isRunPushed_comp (pushHom c σ) χ₀ (RootSet.isComap_id_iff.2 rfl) h
              ((RootSet.isComap_id_iff.2 rfl).comp h)
              ((exists_solutionSquare hpush hmul sol D).choose_spec a b) ((hp₁ _ _).2 rfl)))
        exact (hp₁ _ _).2 (LinearMap.congr_fun key (x ⊗ₜ y)).symm
      root_mul := fun {D₁ D₂ D₃ E₁ E₂ E₃} h₁ h₂ h₃ h h' x y => by
        obtain rfl := hE h₁
        obtain rfl := hE h₂
        obtain rfl := hE h₃
        exact hrmul h x y }
  refine ⟨χ, ⟨hχ, fun {D E E'} h h' g x => ?_, fun {p E E'} h h' g x => ?_⟩, fun χ' hχ' => ?_⟩
  · obtain rfl : D = E := RootSet.isComap_id_iff.1 h
    obtain rfl := eq_overRun s' h'
    exact hr D x
  · obtain rfl : b p = E := RootSet.isComap_id_iff.1 h
    obtain rfl := eq_overRun s' h'
    exact (hrextra p _).trans ((exists_tableExtra s' p).choose_spec x)
  obtain ⟨χ'₀, χ'r, χ'span, χ'sq, χ'mul⟩ := χ'
  obtain ⟨hc', hroot', hextra'⟩ := hχ'
  let χ'' : (ofTableSolution hinv hpush hmul hcomp sol).point ⟶ s'.point :=
    ⟨χ'₀, χ'r, χ'span, χ'sq, χ'mul⟩
  change ChainPoint.Hom.comp (pushHom c σ) χ'₀ = s'.hom at hc'
  have hop' : χ'₀.operation = s'.hom.operation :=
    (Category.id_comp _).symm.trans (congrArg ChainPoint.Hom.operation hc')
  have hg : ∀ D : RootSet c.operation, RootSet.IsComap χ'₀.operation D (overRun s' D) :=
    fun D => hop'.symm ▸ isComap_overRun s' D
  have hσ' : σ ≫ χ'₀.map = s'.hom.map := congrArg ChainPoint.Hom.map hc'
  have hν' : ∀ x, s'.hom.map.hom.toRingHom x = χ'₀.map.hom.toRingHom (σ.hom.toRingHom x) :=
    fun x => (congrArg (fun f : c.algebra ⟶ s'.point.chain.algebra => f.hom x) hσ').symm
  have hbase : ∀ D x, χ'r (hg D) (sol.base D x) = s'.root (isComap_overRun s' D) x := fun D x =>
    hroot' (RootSet.isComap_id_iff.2 rfl) (isComap_overRun s' D) (hg D) x
  have hmap : χ'₀.map = χ₀.map := hπu _ ⟨hσ', fun r' hr' => by
    have er : ∀ D, r' D = χ'r (hg D) := fun D =>
      (existsUnique_semilinear_extension (sol.span_base D) hν'
        (s'.root (isComap_overRun s' D))).unique (hr' D) (hbase D)
    refine ⟨fun {D₁ D₂ D₃} h u w => ?_, fun p x => ?_⟩
    · rw [er, er, er]
      exact χ'mul (hg D₁) (hg D₂) (hg D₃) h (isSplit_overRun s' h) u w
    · have := v.invertible (a p)
      have := invertible_baseRoot (σ₀ := σ₀) (v := v) (a := a) p
      have e : semilinearComp (r' _) (sol.extra p) hν' = (exists_tableExtra s' p).choose := by
        refine LinearMap.ext_on (span_baseRootMap p) ?_
        rintro _ ⟨y, rfl⟩
        refine Eq.trans ?_ ((exists_tableExtra s' p).choose_spec y).symm
        refine Eq.trans (LinearMap.congr_fun (er _) (sol.extra p (baseRootMap v a σ₀ p y))) ?_
        exact hextra' (RootSet.isComap_id_iff.2 rfl) (isComap_overRun s' (b p)) (hg _) y
      exact LinearMap.congr_fun e x⟩
  obtain rfl : χ'₀ = χ₀ := hχu χ'₀ ⟨hop', hmap, hc'⟩
  refine RootedChainPoint.Hom.ext' rfl fun {D E} h h' x => ?_
  obtain rfl := hE h'
  refine LinearMap.congr_fun (hru D (χ'r h) fun y => ?_) x
  exact hbase D y

end LanglandsTheory.Hecke
