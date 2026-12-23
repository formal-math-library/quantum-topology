import Canon.Lemmas.LanglandsTheory.Grassmannian.BaseChange
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.RootedBackLift
import Canon.Lemmas.LanglandsTheory.LoopPosition.OpenPosition
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepParts

/-!
# Positions of the steps on an open part of a family

A chain of steps with roots has at each step chains with roots over the identity of one colour,
through the part at the step and the inert operation over it.  For a family over a domain of finite
type these become points of the Grassmannian after an injective change of the domain, and so there
is a non-empty open part over which, after the roots of the field, every field point has at each
step one dominant shape and every rational point one dominant position.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main definitions

* `LanglandsTheory.UnitAssociative.IsStep i Y P`: `P` is the `i`-th step of `Y`.

## Main results

* `LanglandsTheory.UnitAssociative.IsStep.baseChange`, `exists_point_cover`.
* `LanglandsTheory.UnitAssociative.exists_open_stepPositions`
-/

universe u v

open CategoryTheory Opposite AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperation DerivedGeometry
open LanglandsTheory.Translations (stepsOperation)
open LanglandsTheory.Hecke (IsMapOver)
open scoped TensorProduct

noncomputable section

namespace LanglandsTheory.UnitAssociative

/-- A map over a map of operations changes along maps of algebras. -/
theorem exists_mapOver_of_square {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B]
    {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
    (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
      p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
    {ρ σ : B} {o : ρ ⟶ σ} {a a' b b' : C} {l : a ⟶ b} (hl : IsMapOver p o l)
    {R S : CommAlgCat.{u} k} (φ : R ⟶ S) {y : a ⟶ a'} {z : b ⟶ b'}
    (hy : p.IsHomLift (Prod.mkHom (𝟙 ρ) φ) y) (hz : p.IsHomLift (Prod.mkHom (𝟙 σ) φ) z) :
    ∃ n : a' ⟶ b', IsMapOver p o n ∧ y ≫ n = l ≫ z := by
  obtain ⟨ha, hb, h, e⟩ := hl
  have hy₀ := @IsHomLift.domain_eq _ _ _ _ p _ _ _ _ _ _ hy
  have hy₁ := @IsHomLift.codomain_eq _ _ _ _ p _ _ _ _ _ _ hy
  have hz₁ := @IsHomLift.codomain_eq _ _ _ _ p _ _ _ _ _ _ hz
  have hy' := @IsHomLift.fac' _ _ _ _ p _ _ _ _ _ _ hy
  have hz' := @IsHomLift.fac' _ _ _ _ p _ _ _ _ _ _ hz
  let w : p.obj a' ⟶ p.obj b' := Prod.mkHom
    (eqToHom (congrArg Prod.fst hy₁) ≫ o ≫ eqToHom (congrArg Prod.fst hz₁).symm)
    (eqToHom ((congrArg Prod.snd hy₁).trans (congrArg Prod.snd hz₁).symm))
  obtain ⟨n, ⟨hn, hn'⟩, -⟩ := hfac y (l ≫ z) w (by
    rw [p.map_comp, e, hy', hz']
    exact Prod.ext (by simp [w]) (by simp [w]))
  exact ⟨n, ⟨congrArg Prod.fst hy₁, congrArg Prod.fst hz₁, _, hn⟩, hn'⟩

/-- A map of pairs fixing the second factor, followed by an equality of pairs. -/
theorem conj_over {B A : Type*} [Category* B] [Category* A] {x ρ σ : B} {R : A} {d : B × A}
    (v : x ⟶ ρ) (o : ρ ⟶ σ) (e : (σ, R) = d) :
    Prod.mkHom (v ≫ o) (𝟙 R) ≫ eqToHom e =
      Prod.mkHom (v ≫ o ≫ eqToHom (congrArg Prod.fst e)) (eqToHom (congrArg Prod.snd e)) := by
  subst e
  exact Prod.ext (by simp) (by simp)

section General

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {p : ℕ}

/-- **The chain `P` is the `i`-th step of the chain of steps `Y`**: both come over one algebra from
the chains at the part at the step and at the inert operation over it. -/
def IsStep (i : Fin (p + 1)) (Y P : RootedChainPoint.{u, u + 1} k H X) : Prop :=
  ∃ (Q S : RootedChainPoint.{u, u + 1} k H X) (l : Y ⟶ Q) (m : S ⟶ Q) (g : S ⟶ P),
    IsMapOver (RootedChainPoint.toBase k H X) (toStepPart i) l ∧
      IsMapOver (RootedChainPoint.toBase k H X) (spanToPart i) m ∧
      IsMapOver (RootedChainPoint.toBase k H X) (spanToIdentity i) g

variable
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)

include hR in
/-- A chain with roots over an operation has an image along a map of algebras. -/
theorem exists_baseChange {ρ : FactorisationOperation.{u + 1}}
    {a : RootedChainPoint.{u, u + 1} k H X} {R S : CommAlgCat.{u} k}
    (ha : (RootedChainPoint.toBase k H X).obj a = (ρ, R)) (φ : R ⟶ S) :
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (f : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift (Prod.mkHom (𝟙 ρ) φ) f := by
  obtain ⟨b, f, hf⟩ := hR a (eqToHom ha ≫ Prod.mkHom (𝟙 ρ) φ)
  exact ⟨b, f, IsHomLift.of_fac' _ _ _ ha (@IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hf)
    ((@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ hf).trans (by simp))⟩

include hR hR' in
/-- **Steps are kept by changes of algebra.** -/
theorem IsStep.baseChange {i : Fin (p + 1)} {Y Y' P P' : RootedChainPoint.{u, u + 1} k H X}
    (h : IsStep i Y P) {R S : CommAlgCat.{u} k} (φ : R ⟶ S) {y : Y ⟶ Y'} {f : P ⟶ P'}
    (hy : (RootedChainPoint.toBase k H X).IsHomLift (Prod.mkHom (𝟙 (stepsOperation p)) φ) y)
    (hf : (RootedChainPoint.toBase k H X).IsHomLift
      (Prod.mkHom (𝟙 (identity (FactorisationColour.whole 0 true))) φ) f) :
    IsStep i Y' P' := by
  obtain ⟨Q, S₀, l, m, g, hl, hm, hg⟩ := h
  obtain ⟨hY, hQ, hl', -⟩ := id hl
  obtain ⟨hS, -, hm', -⟩ := id hm
  have hR₀ : ((RootedChainPoint.toBase k H X).obj Y).2 = R :=
    congrArg Prod.snd (@IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _ hy)
  obtain ⟨Q', q, hq⟩ := exists_baseChange hR (ρ := stepPart i)
    (Prod.ext hQ (hl'.symm.trans hR₀)) φ
  obtain ⟨S', s, hs⟩ := exists_baseChange hR (ρ := stepSpan i)
    (Prod.ext hS (hm'.trans (hl'.symm.trans hR₀))) φ
  obtain ⟨l₁, hl₁, -⟩ := exists_mapOver_of_square hR' hl φ hy hq
  obtain ⟨m₁, hm₁, -⟩ := exists_mapOver_of_square hR' hm φ hs hq
  obtain ⟨g₁, hg₁, -⟩ := exists_mapOver_of_square hR' hg φ hs hf
  exact ⟨Q', S', l₁, m₁, g₁, hl₁, hm₁, hg₁⟩

section Existence

variable
  (hinv : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet P.operation),
    Module.Invertible P.algebra (P.RunDet D))
  (hpush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D : RootSet P.operation} {E : RootSet Q.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
      Submodule.span Q.algebra (Set.range p) = ⊤ ∧
        ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
  (hmul : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
      ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
  (hcomp : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
    ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
      ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
        Q.IsRunComposite h' b₁ b₂ b₃)

include hR hinv hpush hmul hcomp in
/-- **A chain of steps has steps over its algebra.** -/
theorem exists_isStep (i : Fin (p + 1)) {Y : RootedChainPoint.{u, u + 1} k H X}
    (hY : Y.chain.operation = stepsOperation p) :
    ∃ P : RootedChainPoint.{u, u + 1} k H X, IsStep i Y P ∧
      P.chain.operation = identity (FactorisationColour.whole 0 true) ∧
      P.chain.algebra = Y.chain.algebra := by
  have mkOver : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {ρ σ : FactorisationOperation.{u + 1}}
      (ha : a.chain.operation = ρ) (o : ρ ⟶ σ),
      ∃ (b : RootedChainPoint.{u, u + 1} k H X) (f : a ⟶ b),
        IsMapOver (RootedChainPoint.toBase k H X) o f := by
    intro a ρ σ ha o
    obtain ⟨b, f, hf⟩ := hR a (d := (σ, a.chain.algebra))
      (Prod.mkHom (eqToHom ha ≫ o) (𝟙 a.chain.algebra))
    have hb := @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hf
    exact ⟨b, f, ha, congrArg Prod.fst hb, (congrArg Prod.snd hb).symm,
      (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ hf).trans
        ((Category.id_comp _).trans (conj_over (eqToHom ha) o hb.symm))⟩
  obtain ⟨Q, l, hl⟩ := mkOver Y hY (toStepPart i)
  obtain ⟨-, hQ, hl', -⟩ := id hl
  obtain ⟨S, m, hm, -⟩ := Hecke.exists_rootedBackLift hinv hpush hmul hcomp Q
    (spanToPart i ≫ eqToHom hQ.symm) (by
      obtain ⟨Qc, _, _, _, _, _, _⟩ := Q
      obtain ⟨ρ, _, _, _, _, _, _, _⟩ := Qc
      obtain rfl : ρ = stepPart i := hQ
      simpa using isBijectivePart_spanToPart i)
  obtain ⟨hS, _, hm', eqm⟩ := hm
  have hm₀ : IsMapOver (RootedChainPoint.toBase k H X) (spanToPart i) m :=
    ⟨hS, hQ, hm', eqm.trans (Prod.ext
      (by simp; exact congrArg (fun x => _ ≫ _ ≫ x) (eqToHom_trans _ _)) rfl)⟩
  obtain ⟨P, g, hg⟩ := mkOver S hS (spanToIdentity i)
  obtain ⟨-, hP, hg', -⟩ := id hg
  exact ⟨P, ⟨Q, S, l, m, g, hl, hm₀, hg⟩, hP, hg'.symm.trans (hm'.trans hl'.symm)⟩

end Existence

end General

section Open

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {p : ℕ}
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
variable
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hH : HopfAlgebra.IsReductive k H) (T : HopfAlgebra.BorelTorus k H Λ)

omit [ConnectedSpace (PrimeSpectrum H)] in
include hR in
/-- **A step becomes a point of the Grassmannian after an injective change of a domain of finite
type**: the torsor at its start gets a section. -/
theorem exists_point_cover (P : RootedChainPoint.{u, u + 1} k H X)
    (hP : P.chain.operation = identity (FactorisationColour.whole 0 true))
    [IsDomain P.chain.algebra] [Algebra.FiniteType k P.chain.algebra] :
    ∃ (G : RootedGrassmannianPoint k H X 0) (f : P ⟶ G.point),
      (RootedChainPoint.toBase k H X).IsHomLift
        (Prod.mkHom (𝟙 (identity (FactorisationColour.whole 0 true))) f.chain.map) f ∧
      IsDomain G.point.chain.algebra ∧ Algebra.FiniteType k G.point.chain.algebra ∧
      Function.Injective f.chain.map.hom := by
  have hk : (colour P.chain.operation).isHecke = true := hP ▸ rfl
  have hprec : ∀ a b, ¬ Precedes P.chain.operation a b := by
    rw [hP]
    exact not_precedes_identity _
  have hpunct : ∀ C : ChainPoint.{u, u + 1} X (hopfGroup k H),
      (C.discOn Set.univ).punctured = ∅ := fun C =>
    Finset.eq_empty_of_forall_notMem fun q hq =>
      ((ChainNode.mem_pointsAt _).1 hq).elim fun _ h => h.1.elim
  let D := P.chain.discOn Set.univ
  have : IsDomain D.algebra := ‹IsDomain P.chain.algebra›
  have : Algebra.FiniteType k D.algebra := ‹Algebra.FiniteType k P.chain.algebra›
  obtain ⟨A, _, _, _, _, ι, hι, -, hsec⟩ := exists_section_after_cover D (hpunct _)
    (P.chain.torsor ((ChainPoint.startNode hk).around Set.univ))
  obtain ⟨P', f, hf⟩ := exists_baseChange hR (ρ := identity (FactorisationColour.whole 0 true))
    (R := P.chain.algebra) (Prod.ext hP rfl) (CommAlgCat.ofHom ι)
  have hcod := @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hf
  have hP' : P'.chain.operation = identity (FactorisationColour.whole 0 true) :=
    congrArg Prod.fst hcod
  have key : ∀ (S : CommAlgCat.{u} k) (e : P'.chain.algebra = S) (h : P.chain.algebra ⟶ S),
      f.chain.map = h ≫ eqToHom e.symm → ∀ i : A →ₐ[k] S, IsDomain S → Algebra.FiniteType k S →
      Function.Injective h.hom → i.comp ι = h.hom →
      ∃ (s : testScheme (PuncturedDiscData.functionsFunctor.obj (P'.chain.discOn Set.univ)) ⟶
          (P'.chain.torsor ((ChainPoint.startNode (hP' ▸ rfl)).around Set.univ)).tot),
        s ≫ (P'.chain.torsor ((ChainPoint.startNode (hP' ▸ rfl)).around Set.univ)).proj = 𝟙 _ ∧
        IsDomain P'.chain.algebra ∧ Algebra.FiniteType k P'.chain.algebra ∧
        Function.Injective f.chain.map.hom := by
    rintro S rfl h hfh i hd hft hinj hi
    rw [eqToHom_refl, Category.comp_id] at hfh
    subst hfh
    let F := ChainPoint.pushDiscHom f.chain (L := Set.univ) (L' := Set.univ) (Set.subset_univ _)
    obtain ⟨t, ht⟩ := hsec (P'.chain.discOn Set.univ) F (hpunct _) i hi
    let U := ChainPoint.pushTorsor f.chain (L := Set.univ) (L' := Set.univ)
      (n := ChainPoint.startNode hk) (n' := ChainPoint.startNode (hP' ▸ rfl))
      (start_le_lift hk (hP' ▸ rfl) hprec f.chain.operation)
    exact ⟨U.isPullback.lift t (𝟙 _) (ht.trans (Category.id_comp _).symm),
      U.isPullback.lift_snd _ _ _, hd, hft, hinj⟩
  have hmap : f.chain.map = CommAlgCat.ofHom ι ≫ eqToHom (congrArg Prod.snd hcod).symm :=
    (congrArg Prod.snd (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ hf)).trans
      (by rw [prod_comp, prod_comp, eqToHom_snd, eqToHom_snd]; exact Category.id_comp _)
  obtain ⟨s, hs, hd, hft, hinj⟩ := key (CommAlgCat.of k A) (congrArg Prod.snd hcod)
    (CommAlgCat.ofHom ι) hmap (AlgHom.id k A) ‹_› ‹_› hι rfl
  exact ⟨⟨P', hP', s, hs⟩, f, IsHomLift.of_fac' _ _ _ (Prod.ext hP rfl) (Prod.ext hP' rfl)
    (Prod.ext ((congrArg Prod.fst (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ hf)).trans (by simp))
      (by rw [prod_comp, prod_comp, eqToHom_snd, eqToHom_snd]
          exact ((Category.id_comp _).trans (Category.comp_id _)).symm)), hd, hft, hinj⟩

include hR hR' hH in
/-- One step: over a non-empty open part it has one dominant shape at the points in algebraically
closed fields and one dominant position at the rational ones. -/
theorem exists_open_stepPosition {i : Fin (p + 1)} {Y P : RootedChainPoint.{u, u + 1} k H X}
    (h : IsStep i Y P)
    (hP : P.chain.operation = identity (FactorisationColour.whole 0 true))
    (hPY : P.chain.algebra = Y.chain.algebra)
    [IsDomain Y.chain.algebra] [Algebra.FiniteType k Y.chain.algebra] :
    ∃ g : Y.chain.algebra, g ≠ 0 ∧ ∃ l : Λ →+ ℤ, T.IsDominant l ∧
      ∀ (Y' : RootedChainPoint.{u, u + 1} k H X) (y : Y ⟶ Y'),
        (RootedChainPoint.toBase k H X).IsHomLift
          (Prod.mkHom (𝟙 (stepsOperation p)) y.chain.map) y →
        ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K],
          Nonempty (Y'.chain.algebra ≅ CommAlgCat.of k K) → y.chain.map.hom g ≠ 0 →
          ∃ G : (grassmannianGerbe k H X 0).obj, IsStep i Y' G.obj.point ∧
            HasPositionShape G.obj T l ∧
            (Nonempty (Y'.chain.algebra ≅ CommAlgCat.of k k) → G.obj.HasPosition T l) := by
  have : IsDomain P.chain.algebra := hPY.symm ▸ ‹IsDomain Y.chain.algebra›
  have : Algebra.FiniteType k P.chain.algebra := hPY.symm ▸ ‹Algebra.FiniteType k Y.chain.algebra›
  obtain ⟨G, f, hf, hd, hft, hinj⟩ := exists_point_cover hR P hP
  obtain ⟨g₁, hg₁, l, hl, -, hshape⟩ :=
    exists_open_position hH T (Grassmannian.hasBaseChanges_point hH G)
  let φ : Y.chain.algebra ⟶ G.point.chain.algebra := eqToHom hPY.symm ≫ f.chain.map
  have hφ : Function.Injective φ.hom :=
    hinj.comp (CommAlgCat.algEquivOfIso (eqToIso hPY.symm)).injective
  have hle : Submonoid.powers g₁ ≤ nonZeroDivisors G.point.chain.algebra :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hg₁
  let A := Localization.Away g₁
  have : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  have : Algebra.FiniteType k A :=
    Algebra.FiniteType.trans hft (inferInstance : Algebra.FiniteType G.point.chain.algebra A)
  let loc := IsScalarTower.toAlgHom k G.point.chain.algebra A
  obtain ⟨g, hg, hext⟩ := exists_ne_zero_forall_extend (loc.comp φ.hom)
    ((IsLocalization.injective A hle).comp hφ)
  refine ⟨g, hg, l, hl, fun Y' y hy K _ _ _ ⟨e⟩ hgy => ?_⟩
  let ε := CommAlgCat.algEquivOfIso e
  obtain ⟨ψ, hψ⟩ := hext K (ε.toAlgHom.comp y.chain.map.hom)
    fun h => hgy ((map_eq_zero_iff ε ε.injective).1 h)
  let q : G.point.chain.algebra ⟶ Y'.chain.algebra :=
    CommAlgCat.ofHom (ε.symm.toAlgHom.comp (ψ.comp loc))
  have hq : φ ≫ q = y.chain.map := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    (congrArg ε.symm (AlgHom.congr_fun hψ x)).trans (ε.symm_apply_apply _))
  obtain ⟨B, b, hb⟩ := (Grassmannian.hasBaseChanges_point hH G).1 q
  have hB := @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hb
  have hbq := @IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ hb
  have hY' : Y'.chain.operation = stepsOperation p :=
    congrArg Prod.fst (@IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hy)
  have hassoc : ∀ {A₀ A₁ A₂ A₃ : CommAlgCat.{u} k} (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (hc : A₂ = A₂)
      (d : A₂ ⟶ A₃), (a ≫ b ≫ eqToHom hc) ≫ d = a ≫ b ≫ d := fun a b hc d => by simp
  -- the composite from the step is over the same map of algebras as `y`
  have hfb : (RootedChainPoint.toBase k H X).IsHomLift
      (Prod.mkHom (𝟙 (identity (FactorisationColour.whole 0 true))) y.chain.map)
      (f ≫ b.hom) := by
    refine IsHomLift.of_fac' _ _ _ (Prod.ext hP hPY) (Prod.ext B.operation_eq hB) ?_
    rw [Functor.map_comp, @IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ hf, ← hq]
    refine Prod.ext ?_ ?_
    · change _ ≫ b.hom.chain.operation = _
      rw [b.operation_eq]
      simp
      exact eqToHom_trans _ _
    · change _ ≫ b.hom.chain.map = _
      rw [show b.hom.chain.map = _ from hbq]
      simp [φ]
      exact hassoc _ _ _ _
  refine ⟨⟨B, Grassmannian.hasBaseChanges_point hH B⟩,
    h.baseChange hR hR' y.chain.map hy hfb, ?_⟩
  have hne : b.hom.chain.map.hom g₁ ≠ 0 := by
    have hu : IsUnit (q.hom g₁) :=
      ((IsLocalization.Away.algebraMap_isUnit (S := A) g₁).map ψ).map ε.symm
    have hu' : IsUnit (b.hom.chain.map.hom g₁) := by
      rw [show b.hom.chain.map = _ from hbq]
      have hmap : ∀ {A₀ A₁ A₂ : CommAlgCat.{u} k} (e : A₀ = A₀) (r : A₀ ⟶ A₁) (v : A₁ ⟶ A₂)
          (x : A₀), IsUnit (r.hom x) → IsUnit ((eqToHom e ≫ r ≫ v).hom x) := fun e r v x hx => by
        simpa using hx.map v.hom
      exact hmap _ _ _ _ hu
    have : Nontrivial B.point.chain.algebra :=
      (CommAlgCat.algEquivOfIso (eqToIso hB ≪≫ e)).toEquiv.nontrivial
    exact hu'.ne_zero
  have hsh := hshape B b K ⟨eqToIso hB ≪≫ e⟩ hne
  exact ⟨hsh, fun ⟨e'⟩ => hasPosition_iff_shape.2 ⟨⟨eqToIso hB ≪≫ e'⟩, hsh⟩⟩

include hR hR' hH in
/-- **The positions of the steps are constant on a non-empty open part** of a family of chains of
steps with roots over a domain of finite type. -/
theorem exists_open_stepPositions
    (hinv : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet P.operation),
      Module.Invertible P.algebra (P.RunDet D))
    (hpush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D : RootSet P.operation} {E : RootSet Q.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
        Submodule.span Q.algebra (Set.range p) = ⊤ ∧
          ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
    (hmul : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃),
      ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
        ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
    (hcomp : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
      (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
      (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
      (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
      ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
        ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
          Q.IsRunComposite h' b₁ b₂ b₃)
    {Y : RootedChainPoint.{u, u + 1} k H X} (hY : Y.chain.operation = stepsOperation p)
    [IsDomain Y.chain.algebra] [Algebra.FiniteType k Y.chain.algebra] :
    ∃ g : Y.chain.algebra, g ≠ 0 ∧ ∃ l : Fin (p + 1) → (Λ →+ ℤ), (∀ i, T.IsDominant (l i)) ∧
      ∀ (Y' : RootedChainPoint.{u, u + 1} k H X) (y : Y ⟶ Y'),
        (RootedChainPoint.toBase k H X).IsHomLift
          (Prod.mkHom (𝟙 (stepsOperation p)) y.chain.map) y →
        ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K],
          Nonempty (Y'.chain.algebra ≅ CommAlgCat.of k K) → y.chain.map.hom g ≠ 0 →
          ∀ i, ∃ G : (grassmannianGerbe k H X 0).obj, IsStep i Y' G.obj.point ∧
            HasPositionShape G.obj T (l i) ∧
            (Nonempty (Y'.chain.algebra ≅ CommAlgCat.of k k) → G.obj.HasPosition T (l i)) := by
  choose P hP hPid hPY using fun i => exists_isStep hR hinv hpush hmul hcomp i hY
  choose g hg l hl hpos using fun i =>
    exists_open_stepPosition hR hR' hH T (hP i) (hPid i) (hPY i)
  refine ⟨∏ i, g i, Finset.prod_ne_zero_iff.2 fun i _ => hg i, l, hl,
    fun Y' y hy K _ _ _ he hgy i => hpos i Y' y hy K he fun h => hgy ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) h

end Open

end LanglandsTheory.UnitAssociative

end
