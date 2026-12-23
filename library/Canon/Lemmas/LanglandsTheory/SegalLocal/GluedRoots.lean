import Canon.Lemmas.LanglandsTheory.SegalLocal.RootedGlue
import Canon.Lemmas.SatakeTheory.Factorisation.RootedExists

/-!
# Roots on a chain glued from two parts with roots

Let a chain map along isomorphisms of algebras to two chains with roots, compatibly over a common
part with roots, so that every run of one input lies over a run of a part.  The tensor products of
the lines of the parts at the runs of one input are roots of all runs, when relative determinants
compose bijectively, associatively and symmetrically, and with these roots the maps to the parts
are morphisms that agree over the common part.  No condition is put on the order of the inputs.

## Main results

* `LanglandsTheory.exists_rootedHom_of_inputs`
* `LanglandsTheory.exists_rootedPoint_of_gluing`, `LanglandsTheory.subsingleton_comap_of_pre_id`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
open LanglandsStatement.FactorisationOperation LanglandsSpectral
open LanglandsTheory.Hecke (runPush isRunPushed_iff square_root injective_runPush runPush_comp
  span_runPush exists_rootedHom)
open SatakeTheory.Factorisation (IsRootProduct tensorOver mulTensor isRootProduct_mulTensor
  squareProduct bijective_squareProduct surjective_map_self isRootProduct_comap bijective_of_span
  exists_semilinear_lift)
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

/-- The tensor product of lines over a run is a line, whatever the order of the inputs. -/
theorem invertible_tensorOver_run {R : Type u} [CommRing R] {ρ : FactorisationOperation.{w}}
    (L : Fin ρ.src.index.card → Type u) [∀ b, AddCommGroup (L b)] [∀ b, Module R (L b)]
    (hL : ∀ b ∈ heckeInputs ρ, Module.Invertible R (L b)) (D : RootSet ρ) :
    Module.Invertible R (tensorOver R L D.carrier) := by
  induction D using runs_induction with
  | h₁ D hD =>
    obtain ⟨b, hb⟩ := D.nonempty
    have := hL b (D.subset_heckeInputs hb)
    have : Subsingleton D.carrier := hD.coe_sort
    exact Module.Invertible.congr (PiTensorProduct.subsingletonEquiv (R := R)
      (s := fun c : D.carrier => L c.1) ⟨b, hb⟩).symm
  | @h₂ D₁ D₂ D₃ h e₁ e₂ => exact Module.Invertible.congr (mulTensor L h.union_eq h.disjoint)

/-- Surjective maps from the squares of lines on runs of one input extend to identifications of
all squares compatible with the products. -/
theorem exists_runSquares {R : Type u} [CommRing R] {ρ : FactorisationOperation.{w}}
    {M T : RootSet ρ → Type u} [∀ D, AddCommGroup (M D)] [∀ D, Module R (M D)]
    [∀ D, AddCommGroup (T D)] [∀ D, Module R (T D)] [∀ D, Module.Invertible R (M D)]
    [∀ D, Module.Invertible R (T D)]
    {μ : ∀ {D₁ D₂ D₃ : RootSet ρ}, RootSet.IsSplit D₁ D₂ D₃ → M D₁ ⊗[R] M D₂ →ₗ[R] M D₃}
    (hμ : IsRootProduct @μ) (hμb : ∀ {D₁ D₂ D₃ : RootSet ρ} (h : RootSet.IsSplit D₁ D₂ D₃),
      Function.Bijective (μ h))
    {ν : ∀ {D₁ D₂ D₃ : RootSet ρ}, RootSet.IsSplit D₁ D₂ D₃ → T D₁ ⊗[R] T D₂ →ₗ[R] T D₃}
    (hν : IsRootProduct @ν) (hνb : ∀ {D₁ D₂ D₃ : RootSet ρ} (h : RootSet.IsSplit D₁ D₂ D₃),
      Function.Surjective (ν h))
    (s₀ : ∀ D : RootSet ρ, D.carrier.Subsingleton → M D ⊗[R] M D →ₗ[R] T D)
    (hs₀ : ∀ D hD, Function.Surjective (s₀ D hD)) :
    ∃ s : ∀ D, M D ⊗[R] M D →ₗ[R] T D, (∀ D hD, s D = s₀ D hD) ∧
      (∀ D, Function.Bijective (s D)) ∧
      ∀ {D₁ D₂ D₃ : RootSet ρ} (h : RootSet.IsSplit D₁ D₂ D₃) (x₁ y₁ : M D₁) (x₂ y₂ : M D₂),
        s D₃ (μ h (x₁ ⊗ₜ x₂) ⊗ₜ μ h (y₁ ⊗ₜ y₂)) =
          ν h (s D₁ (x₁ ⊗ₜ y₁) ⊗ₜ s D₂ (x₂ ⊗ₜ y₂)) := by
  obtain ⟨s, ⟨hs, hsμ⟩, -⟩ := existsUnique_runMaps (σ := RingHom.id R) hμ.square
    (fun h => bijective_squareProduct h (hμb h)) hν s₀
  refine ⟨s, hs, fun D => ?_, fun h x₁ y₁ x₂ y₂ => hsμ h (x₁ ⊗ₜ y₁) (x₂ ⊗ₜ y₂)⟩
  suffices key : Function.Surjective (s D) from Module.Invertible.bijective_of_surjective key
  induction D using runs_induction with
  | h₁ D hD => rw [hs D hD]; exact hs₀ D hD
  | @h₂ D₁ D₂ D₃ h e₁ e₂ =>
    intro z
    obtain ⟨t, rfl⟩ := hνb h z
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | add a b ha hb =>
      obtain ⟨a', ha⟩ := ha
      obtain ⟨b', hb⟩ := hb
      exact ⟨a' + b', by rw [map_add, map_add, ha, hb]⟩
    | tmul z₁ z₂ =>
      obtain ⟨t₁, rfl⟩ := e₁ z₁
      obtain ⟨t₂, rfl⟩ := e₂ z₂
      exact ⟨_, hsμ h t₁ t₂⟩

/-- A line over the target of an isomorphism of algebras is carried from one over the source. -/
theorem exists_line_over {k : Type u} [CommRing k] {R S : CommAlgCat.{u} k} (ψ : R ⟶ S) [IsIso ψ]
    (M : ModuleCat.{u} S) (hM : Module.Invertible S M) :
    ∃ (N : ModuleCat.{u} R) (_ : Module.Invertible R N) (q : N →ₛₗ[ψ.hom.toRingHom] M),
      Function.Bijective q := by
  obtain ⟨N, i, hN, hi⟩ := exists_baseChange_line (inv ψ).hom.toRingHom M
  have hib := bijective_of_span (ConcreteCategory.bijective_of_isIso (inv ψ)) hi
  obtain ⟨q, hq⟩ := exists_semilinear_lift (σ := ψ.hom.toRingHom) (ν := RingHom.id R)
    (fun c => by
      change c = (ψ ≫ inv ψ).hom c
      rw [IsIso.hom_inv_id]
      rfl) hib (LinearMap.id : N →ₗ[R] N)
  exact ⟨N, hN, q, Function.LeftInverse.injective (g := i) hq, fun z => ⟨i z, hib.1 (hq (i z))⟩⟩

/-- Over the part keeping the inputs a run of one input of a colour's own part has one input. -/
theorem subsingleton_comap_of_pre_id {T Z : FactorisationOperad.{w}} {γ : T ⟶ Z}
    {d : Fin T.index.card} {c : Fin Z.index.card}
    {f : (⟨T, Z, γ, c⟩ : FactorisationOperation.{w}) ⟶ ⟨T, T, 𝟙 T, d⟩} (hf : f.pre = 𝟙 T)
    (G : RootSet (⟨T, T, 𝟙 T, d⟩ : FactorisationOperation.{w})) (hG : G.carrier.Subsingleton) :
    (RootSet.comap f G).carrier.Subsingleton := by
  obtain ⟨p, q, h₁, h₂⟩ := f
  dsimp only at hf
  subst p
  rintro x ⟨-, x', hx', hxx, -⟩ y ⟨-, y', hy', hyy, -⟩
  exact (Option.some_injective _ hxx).trans
    ((hG hx' hy').trans (Option.some_injective _ hyy).symm)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hinv : ∀ (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
  (hmul : ∀ (P : ChainPoint.{u, w} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
      Function.Bijective c ∧ ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
  (hcomp : ∀ {P Q : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
    ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
      ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
        Q.IsRunComposite h' b₁ b₂ b₃)

include hinv hmul hcomp in
/-- **Maps of the roots over the runs of one input give a morphism over a morphism of chains.** -/
theorem exists_rootedHom_of_inputs {A B : RootedChainPoint.{u, w} k H X}
    (c : ChainPoint.Hom A.chain B.chain)
    (r₀ : ∀ E : RootSet B.chain.operation, E.carrier.Subsingleton →
      A.root (RootSet.comap c.operation E) →ₛₗ[c.map.hom.toRingHom] B.root E)
    (hr₀ : ∀ E hE x y, B.square E (r₀ E hE x ⊗ₜ r₀ E hE y) =
      runPush hpush c (RootSet.isComap_comap c.operation E) (A.square _ (x ⊗ₜ y))) :
    ∃ g : A ⟶ B, RootedChainPoint.Hom.chain g = c ∧ ∀ E hE
      (h : RootSet.IsComap (RootedChainPoint.Hom.chain g).operation
        (RootSet.comap c.operation E) E) x,
      g.root h x = r₀ E hE x := by
  obtain ⟨r, ⟨hr, hrm⟩, -⟩ := existsUnique_runMaps (isRootProduct_comap A c.operation)
    (fun _ => A.mul_bijective _) (T := fun E => B.root E) (ν := fun h => B.mul h)
    ⟨fun _ _ _ _ => B.mul_mul _ _ _ _, fun _ _ => B.mul_swap _ _⟩ r₀
  have hc : ∀ E, RootSet.IsComap c.operation (RootSet.comap c.operation E) E :=
    fun E => RootSet.isComap_comap c.operation E
  have hsquare : ∀ E x y, B.square E (r E x ⊗ₜ r E y) =
      runPush hpush c (hc E) (A.square _ (x ⊗ₜ y)) := by
    intro E
    induction E using runs_induction with
    | h₁ E hE => intro x y; rw [hr E hE]; exact hr₀ E hE x y
    | @h₂ E₁ E₂ E₃ h e₁ e₂ =>
      intro x y
      obtain ⟨t, rfl⟩ := (A.mul_bijective (h.comap (hc E₁) (hc E₂) (hc E₃))).2 x
      obtain ⟨s, rfl⟩ := (A.mul_bijective (h.comap (hc E₁) (hc E₂) (hc E₃))).2 y
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.zero_tmul]
      | add t t' ht ht' => simp only [map_add, TensorProduct.add_tmul, ht, ht']
      | tmul x₁ x₂ =>
        induction s using TensorProduct.induction_on with
        | zero => simp only [map_zero, TensorProduct.tmul_zero]
        | add s s' hs hs' => simp only [map_add, TensorProduct.tmul_add, hs, hs']
        | tmul y₁ y₂ =>
          obtain ⟨μ, -, hμ⟩ := hmul B.chain h
          rw [hrm h, hrm h, (hμ _ _ _).1 (B.square_mul h (r E₁ x₁) (r E₁ y₁) (r E₂ x₂) (r E₂ y₂)),
            e₁, e₂]
          exact ((hμ _ _ _).1 (hcomp c (hc E₁) (hc E₂) (hc E₃) _ h
            ((isRunPushed_iff hpush c _).2 rfl) ((isRunPushed_iff hpush c _).2 rfl)
            ((isRunPushed_iff hpush c _).2 rfl)
            (A.square_mul (h.comap (hc E₁) (hc E₂) (hc E₃)) x₁ y₁ x₂ y₂))).symm
  obtain ⟨g, hgc, hgr⟩ := exists_rootedHom hinv hpush c
    (fun {D E} h => (r E).comp (A.rootCast h.eq_comap))
    (fun {D E} h x y => by
      obtain rfl := h.eq_comap
      exact hsquare E x y)
    (fun {D₁ D₂ D₃ E₁ E₂ E₃} h₁ h₂ h₃ h h' x y => by
      obtain rfl := h₁.eq_comap
      obtain rfl := h₂.eq_comap
      obtain rfl := h₃.eq_comap
      exact hrm h' x y)
  subst hgc
  refine ⟨g, rfl, fun E hE h x => ?_⟩
  rw [hgr h h x, ← hr E hE]
  rfl

include hinv in
/-- The square of a line carried onto the root of a part, on the run over it. -/
theorem exists_squareOverPart {P : ChainPoint.{u, w} X (hopfGroup k H)}
    {Q : RootedChainPoint.{u, w} k H X} (f : ChainPoint.Hom P Q.chain) [IsIso f.map]
    {D : RootSet P.operation} {E : RootSet Q.chain.operation}
    (h : RootSet.IsComap f.operation D E) {M : ModuleCat.{u} P.algebra}
    (r : M →ₛₗ[f.map.hom.toRingHom] Q.root E) (hr : Function.Bijective r) :
    ∃ s : M ⊗[P.algebra] M →ₗ[P.algebra] P.RunDet D, Function.Surjective s ∧
      ∀ x y, Q.square E (r x ⊗ₜ r y) = runPush hpush f h (s (x ⊗ₜ y)) := by
  have := hinv P D
  have := hinv Q.chain E
  have hpb := bijective_of_span (ConcreteCategory.bijective_of_isIso f.map)
    (span_runPush hpush f h)
  obtain ⟨s, hs⟩ := exists_semilinear_lift (σ := RingHom.id P.algebra) (fun _ => rfl) hpb
    ((Q.square E).comp (TensorProduct.map r r))
  refine ⟨s, fun z => ?_, fun x y => ?_⟩
  · obtain ⟨t, ht⟩ := (Q.square_bijective E).2 (runPush hpush f h z)
    obtain ⟨t', rfl⟩ := surjective_map_self hr.2 t
    exact ⟨t', hpb.1 ((hs t').trans ht)⟩
  · exact ((hs (x ⊗ₜ y)).trans
      (congrArg (Q.square E) (TensorProduct.map_tmul _ _ _ _))).symm

variable {U Y V : RootedChainPoint.{u, w} k H X} {pu : U ⟶ V} {py : Y ⟶ V}
  [IsIso (RootedChainPoint.Hom.chain py).map]
  (hV : ∀ G : RootSet V.chain.operation, G.carrier.Subsingleton →
    (RootSet.comap (RootedChainPoint.Hom.chain py).operation G).carrier.Subsingleton)

include hinv hmul hcomp hV in
/-- **Maps to two parts agree over a common part** when they are given on the runs of one input of
the first and on those of the second that lie over no run of the common part. -/
theorem exists_rootedHoms_of_inputs {B : RootedChainPoint.{u, w} k H X}
    (cu : ChainPoint.Hom B.chain U.chain) (cv : ChainPoint.Hom B.chain Y.chain)
    (hw : ChainPoint.Hom.comp cu (RootedChainPoint.Hom.chain pu) =
      ChainPoint.Hom.comp cv (RootedChainPoint.Hom.chain py))
    (hu : ∀ E : RootSet U.chain.operation, E.carrier.Subsingleton →
      ∃ r : B.root (RootSet.comap cu.operation E) →ₛₗ[cu.map.hom.toRingHom] U.root E,
        ∀ x y, U.square E (r x ⊗ₜ r y) =
          runPush hpush cu (RootSet.isComap_comap _ E) (B.square _ (x ⊗ₜ y)))
    (hv : ∀ F : RootSet Y.chain.operation, F.carrier.Subsingleton →
      (∀ G, ¬ RootSet.IsComap (RootedChainPoint.Hom.chain py).operation F G) →
      ∃ r : B.root (RootSet.comap cv.operation F) →ₛₗ[cv.map.hom.toRingHom] Y.root F,
        ∀ x y, Y.square F (r x ⊗ₜ r y) =
          runPush hpush cv (RootSet.isComap_comap _ F) (B.square _ (x ⊗ₜ y))) :
    ∃ (φu : B ⟶ U) (φy : B ⟶ Y), RootedChainPoint.Hom.chain φu = cu ∧
      RootedChainPoint.Hom.chain φy = cv ∧ φu ≫ pu = φy ≫ py := by
  choose ru hru using hu
  obtain ⟨φu, rfl, -⟩ := exists_rootedHom_of_inputs hinv hpush hmul hcomp cu ru hru
  have hlift : ∀ {F G}, RootSet.IsComap (RootedChainPoint.Hom.chain py).operation F G →
      RootSet.IsComap (RootedChainPoint.Hom.chain (φu ≫ pu)).operation
        (RootSet.comap cv.operation F) G := fun {F G} h => by
    change RootSet.IsComap (ChainPoint.Hom.comp (RootedChainPoint.Hom.chain φu)
      (RootedChainPoint.Hom.chain pu)).operation _ _
    rw [hw]
    exact (RootSet.isComap_comap cv.operation F).comp h
  have key : ∀ F : RootSet Y.chain.operation, F.carrier.Subsingleton →
      ∃ r : B.root (RootSet.comap cv.operation F) →ₛₗ[cv.map.hom.toRingHom] Y.root F,
        (∀ x y, Y.square F (r x ⊗ₜ r y) =
          runPush hpush cv (RootSet.isComap_comap _ F) (B.square _ (x ⊗ₜ y))) ∧
        ∀ G (h : RootSet.IsComap (RootedChainPoint.Hom.chain py).operation F G) x,
          py.root h (r x) = (φu ≫ pu).root (hlift h) x := by
    intro F hF
    by_cases hex : ∃ G, RootSet.IsComap (RootedChainPoint.Hom.chain py).operation F G
    · obtain ⟨G, hG⟩ := hex
      obtain ⟨r, hr⟩ := exists_semilinear_lift (σ := cv.map.hom.toRingHom) (fun s => by
        change (ChainPoint.Hom.comp (RootedChainPoint.Hom.chain φu)
          (RootedChainPoint.Hom.chain pu)).map.hom.toRingHom s = _
        rw [hw]
        rfl) (bijective_root py hG) ((φu ≫ pu).root (hlift hG))
      refine ⟨r, fun x y => ?_, fun G' h x => ?_⟩
      · refine injective_runPush hinv hpush inferInstance (f := RootedChainPoint.Hom.chain py)
          (h := hG) ?_
        rw [← square_root hpush py hG, hr, hr, square_root hpush (φu ≫ pu) (hlift hG),
          runPush_comp hpush _ hG hw.symm (hlift hG)]
        rfl
      · obtain rfl : G' = G := comap_injective _ (h.eq_comap.symm.trans hG.eq_comap)
        exact hr x
    · obtain ⟨r, hr⟩ := hv F hF fun G hG => hex ⟨G, hG⟩
      exact ⟨r, hr, fun G h => absurd ⟨G, h⟩ hex⟩
  choose ry hry hryV using key
  obtain ⟨φy, rfl, hφy⟩ := exists_rootedHom_of_inputs hinv hpush hmul hcomp cv ry hry
  refine ⟨φu, φy, rfl, rfl, rootedHom_ext_inputs hw fun G hG {D} e e' x => ?_⟩
  obtain rfl := e'.of_comp.eq_comap
  refine Eq.symm ((RootedChainPoint.Hom.comp_root φy py e' e'.of_comp
    (RootSet.isComap_comap _ G) x).trans ?_)
  rw [hφy _ (hV G hG)]
  exact hryV _ (hV G hG) G (RootSet.isComap_comap _ G) x

variable {P : ChainPoint.{u, w} X (hopfGroup k H)} (cu : ChainPoint.Hom P U.chain)
  (cv : ChainPoint.Hom P Y.chain) [IsIso cu.map] [IsIso cv.map]
  (hw : ChainPoint.Hom.comp cu (RootedChainPoint.Hom.chain pu) =
    ChainPoint.Hom.comp cv (RootedChainPoint.Hom.chain py))
  (hs : ∀ D : RootSet P.operation, D.carrier.Subsingleton →
    (∃ E, RootSet.IsComap cu.operation D E) ∨ ∃ F, RootSet.IsComap cv.operation D F)
  (hU : ∀ E : RootSet U.chain.operation, E.carrier.Subsingleton →
    (RootSet.comap cu.operation E).carrier.Subsingleton)
  (hY : ∀ F : RootSet Y.chain.operation, F.carrier.Subsingleton →
    ((RootSet.comap cv.operation F).carrier.Subsingleton ∧
      ∀ E, ¬ RootSet.IsComap cu.operation (RootSet.comap cv.operation F) E) ∨
      ∃ G, RootSet.IsComap (RootedChainPoint.Hom.chain py).operation F G)

include hs in
/-- Lines at the inputs, carried onto the roots of the parts over their runs. -/
theorem exists_inputLines :
    ∃ L : Fin P.operation.src.index.card → ModuleCat.{u} P.algebra,
      (∀ b, Module.Invertible P.algebra (L b)) ∧
      ∀ D : RootSet P.operation, D.carrier.Subsingleton →
        (∀ E, RootSet.IsComap cu.operation D E →
          ∃ r : tensorOver P.algebra (fun b => L b) D.carrier →ₛₗ[cu.map.hom.toRingHom] U.root E,
            Function.Bijective r) ∧
        ∀ F, RootSet.IsComap cv.operation D F → (∀ E, ¬ RootSet.IsComap cu.operation D E) →
          ∃ r : tensorOver P.algebra (fun b => L b) D.carrier →ₛₗ[cv.map.hom.toRingHom] Y.root F,
            Function.Bijective r := by
  classical
  have hline : ∀ b, ∃ N : ModuleCat.{u} P.algebra, Module.Invertible P.algebra N ∧
      ∀ hb : b ∈ heckeInputs P.operation,
        (∀ E, RootSet.IsComap cu.operation (inputRun hb) E →
          ∃ q : N →ₛₗ[cu.map.hom.toRingHom] U.root E, Function.Bijective q) ∧
        ∀ F, RootSet.IsComap cv.operation (inputRun hb) F →
          (∀ E, ¬ RootSet.IsComap cu.operation (inputRun hb) E) →
          ∃ q : N →ₛₗ[cv.map.hom.toRingHom] Y.root F, Function.Bijective q := fun b => by
    by_cases hb : b ∈ heckeInputs P.operation
    swap
    · exact ⟨ModuleCat.of P.algebra P.algebra, inferInstanceAs (Module.Invertible _ P.algebra),
        fun h => absurd h hb⟩
    by_cases hex : ∃ E, RootSet.IsComap cu.operation (inputRun hb) E
    · obtain ⟨E, hE⟩ := hex
      obtain ⟨N, hN, hq⟩ := exists_line_over cu.map (U.root E) (U.invertible E)
      refine ⟨N, hN, fun _ => ⟨fun E' h => ?_, fun _ _ h => absurd hE (h E)⟩⟩
      obtain rfl : E' = E := comap_injective _ (h.eq_comap.symm.trans hE.eq_comap)
      exact hq
    · obtain ⟨F, hF⟩ := (hs _ Set.subsingleton_singleton).resolve_left hex
      obtain ⟨N, hN, hq⟩ := exists_line_over cv.map (Y.root F) (Y.invertible F)
      refine ⟨N, hN, fun _ => ⟨fun E h => absurd ⟨E, h⟩ hex, fun F' h _ => ?_⟩⟩
      obtain rfl : F' = F := comap_injective _ (h.eq_comap.symm.trans hF.eq_comap)
      exact hq
  choose L hL hq using hline
  refine ⟨L, hL, fun D hD => ?_⟩
  obtain ⟨b, hb⟩ := D.nonempty
  have hk := D.subset_heckeInputs hb
  obtain rfl : D = inputRun hk := RootSet.ext (hD.eq_singleton_of_mem hb)
  have : Subsingleton (inputRun hk).carrier := hD.coe_sort
  let e := PiTensorProduct.subsingletonEquiv (R := P.algebra)
    (s := fun c : (inputRun hk).carrier => L c.1) ⟨b, rfl⟩
  refine ⟨fun E h => ?_, fun F h h' => ?_⟩
  · obtain ⟨q, hq'⟩ := (hq b hk).1 E h
    exact ⟨q.comp e.toLinearMap, hq'.comp e.bijective⟩
  · obtain ⟨q, hq'⟩ := (hq b hk).2 F h h'
    exact ⟨q.comp e.toLinearMap, hq'.comp e.bijective⟩

omit [IsIso cu.map] [IsIso cv.map] in
include hw hU hY hV hinv hmul hcomp in
/-- Roots with maps to the parts on the runs of one input give a chain with roots over both. -/
theorem exists_rootedPoint_of_squares {N : RootSet P.operation → ModuleCat.{u} P.algebra}
    (hN : ∀ D, Module.Invertible P.algebra (N D)) (s : ∀ D, P.SquareMap D (N D))
    (hsb : ∀ D, Function.Bijective (s D))
    {μ : ∀ {D₁ D₂ D₃ : RootSet P.operation}, RootSet.IsSplit D₁ D₂ D₃ →
      N D₁ ⊗[P.algebra] N D₂ →ₗ[P.algebra] N D₃}
    (hμ : IsRootProduct (M := fun D => N D) @μ)
    (hμb : ∀ {D₁ D₂ D₃ : RootSet P.operation} (h : RootSet.IsSplit D₁ D₂ D₃),
      Function.Bijective (μ h))
    (hsμ : ∀ {D₁ D₂ D₃ : RootSet P.operation} (h : RootSet.IsSplit D₁ D₂ D₃),
      P.IsSquareMul h (s D₁) (s D₂) (s D₃) (μ h))
    (hu : ∀ D : RootSet P.operation, D.carrier.Subsingleton → ∀ E
      (h : RootSet.IsComap cu.operation D E),
      ∃ r : N D →ₛₗ[cu.map.hom.toRingHom] U.root E, ∀ x y,
        U.square E (r x ⊗ₜ r y) = runPush hpush cu h (s D (x ⊗ₜ y)))
    (hv : ∀ D : RootSet P.operation, D.carrier.Subsingleton → ∀ F
      (h : RootSet.IsComap cv.operation D F), (∀ E, ¬ RootSet.IsComap cu.operation D E) →
      ∃ r : N D →ₛₗ[cv.map.hom.toRingHom] Y.root F, ∀ x y,
        Y.square F (r x ⊗ₜ r y) = runPush hpush cv h (s D (x ⊗ₜ y))) :
    ∃ (B : RootedChainPoint.{u, w} k H X) (e : B.chain = P) (φu : B ⟶ U) (φy : B ⟶ Y),
      RootedChainPoint.Hom.chain φu = eqToHom e ≫ cu ∧
        RootedChainPoint.Hom.chain φy = eqToHom e ≫ cv ∧ φu ≫ pu = φy ≫ py := by
  let B : RootedChainPoint.{u, w} k H X :=
    { chain := P
      root := N
      invertible := hN
      square := s
      square_bijective := hsb
      mul := fun h => μ h
      mul_bijective := fun h => hμb h
      square_mul := fun h => hsμ h
      mul_mul := fun h₁₂ h h₂₃ h' => hμ.assoc h₁₂ h h₂₃ h'
      mul_swap := fun h h' => hμ.swap h h' }
  obtain ⟨φu, φy, hφu, hφy, he⟩ := exists_rootedHoms_of_inputs hinv hpush hmul hcomp hV
    (B := B) cu cv hw (fun E hE => hu _ (hU E hE) E (RootSet.isComap_comap _ E))
    (fun F hF hnot => by
      obtain ⟨hD, hno⟩ := (hY F hF).resolve_right fun ⟨G, hG⟩ => hnot G hG
      exact hv _ hD F (RootSet.isComap_comap _ F) hno)
  exact ⟨B, rfl, φu, φy, hφu.trans (Category.id_comp (X := P) (Y := U.chain) cu).symm,
    hφy.trans (Category.id_comp (X := P) (Y := Y.chain) cv).symm, he⟩

variable (hassoc : ∀ (P : ChainPoint.{u, w} X (hopfGroup k H))
    {D₁ D₂ D₃ D₁₂ D₂₃ D : RootSet P.operation} (h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂)
    (h : RootSet.IsSplit D₁₂ D₃ D) (h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃)
    (h' : RootSet.IsSplit D₁ D₂₃ D) {a₁ a₂ a₃ a₁₂ a₂₃ a},
    P.IsRunComposite h₁₂ a₁ a₂ a₁₂ → P.IsRunComposite h a₁₂ a₃ a →
      P.IsRunComposite h₂₃ a₂ a₃ a₂₃ → P.IsRunComposite h' a₁ a₂₃ a)
  (hswap : ∀ (P : ChainPoint.{u, w} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) (h' : RootSet.IsSplit D₂ D₁ D₃) {a₁ a₂ a₃},
    P.IsRunComposite h a₁ a₂ a₃ → P.IsRunComposite h' a₂ a₁ a₃)

include hw hs hU hY hV hinv hpush hmul hcomp hassoc hswap in
/-- **A chain glued from two chains with roots has roots, with morphisms to both that agree over
their common part.** -/
theorem exists_rootedPoint_of_gluing :
    ∃ (B : RootedChainPoint.{u, w} k H X) (e : B.chain = P) (φu : B ⟶ U) (φy : B ⟶ Y),
      RootedChainPoint.Hom.chain φu = eqToHom e ≫ cu ∧
        RootedChainPoint.Hom.chain φy = eqToHom e ≫ cv ∧ φu ≫ pu = φy ≫ py := by
  classical
  classical
  obtain ⟨L, hL, hone⟩ := exists_inputLines cu cv hs
  have hN : ∀ D : RootSet P.operation,
      Module.Invertible P.algebra (tensorOver P.algebra (fun b => L b) D.carrier) :=
    invertible_tensorOver_run (fun b => L b) fun b _ => hL b
  choose rU hrU using fun D hD => (hone D hD).1
  choose rY hrY using fun D hD => (hone D hD).2
  -- their squares
  have hs₀ : ∀ D : RootSet P.operation, ∀ hD : D.carrier.Subsingleton,
      ∃ s : tensorOver P.algebra (fun b => L b) D.carrier ⊗[P.algebra]
          tensorOver P.algebra (fun b => L b) D.carrier →ₗ[P.algebra] P.RunDet D,
        Function.Surjective s ∧
        (∀ E (h : RootSet.IsComap cu.operation D E) x y,
          U.square E (rU D hD E h x ⊗ₜ rU D hD E h y) = runPush hpush cu h (s (x ⊗ₜ y))) ∧
        ∀ F (h : RootSet.IsComap cv.operation D F) (h' : ∀ E,
            ¬ RootSet.IsComap cu.operation D E) x y,
          Y.square F (rY D hD F h h' x ⊗ₜ rY D hD F h h' y) =
            runPush hpush cv h (s (x ⊗ₜ y)) := by
    intro D hD
    by_cases hex : ∃ E, RootSet.IsComap cu.operation D E
    · obtain ⟨E, hE⟩ := hex
      obtain ⟨s, hsurj, hs'⟩ := exists_squareOverPart hinv hpush
        (M := ModuleCat.of P.algebra (tensorOver P.algebra (fun b => L b) D.carrier)) cu hE _
        (hrU D hD E hE)
      refine ⟨s, hsurj, fun E' h => ?_, fun _ _ h' => absurd hE (h' E)⟩
      obtain rfl : E' = E := comap_injective _ (h.eq_comap.symm.trans hE.eq_comap)
      exact hs'
    · obtain ⟨F, hF⟩ := (hs D hD).resolve_left hex
      obtain ⟨s, hsurj, hs'⟩ := exists_squareOverPart hinv hpush
        (M := ModuleCat.of P.algebra (tensorOver P.algebra (fun b => L b) D.carrier)) cv hF _
        (hrY D hD F hF fun E h => hex ⟨E, h⟩)
      refine ⟨s, hsurj, fun E h => absurd ⟨E, h⟩ hex, fun F' h _ => ?_⟩
      obtain rfl : F' = F := comap_injective _ (h.eq_comap.symm.trans hF.eq_comap)
      exact hs'
  choose s₀ hs₀surj hs₀u hs₀v using hs₀
  choose c hcb hc using fun {D₁ D₂ D₃ : RootSet P.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃) => hmul P h
  have hν : IsRootProduct (M := fun D => P.RunDet D) fun h => c h :=
    ⟨fun h₁₂ h h₂₃ h' x y z => (hc h' _ _ _).1
        (hassoc P h₁₂ h h₂₃ h' ((hc h₁₂ _ _ _).2 rfl) ((hc h _ _ _).2 rfl)
          ((hc h₂₃ _ _ _).2 rfl)),
      fun h h' x y => ((hc h' _ _ _).1 (hswap P h h' ((hc h _ _ _).2 rfl))).symm⟩
  have hμ := isRootProduct_mulTensor (R := P.algebra) (ρ := P.operation) fun b => L b
  have := hinv P
  obtain ⟨s, hs₁, hsb, hsμ⟩ := exists_runSquares hμ (fun h => LinearEquiv.bijective _) hν
    (fun h => (hcb h).2) s₀ hs₀surj
  refine exists_rootedPoint_of_squares hinv hpush hmul hcomp hV cu cv hw hU hY
    (N := fun D => ModuleCat.of P.algebra (tensorOver P.algebra (fun b => L b) D.carrier))
    hN s hsb hμ (fun h => LinearEquiv.bijective _)
    (fun h x₁ y₁ x₂ y₂ => (hc h _ _ _).2 (hsμ h x₁ y₁ x₂ y₂))
    (fun D hD E h => ⟨rU D hD E h, fun x y => ?_⟩)
    (fun D hD F h h' => ⟨rY D hD F h h', fun x y => ?_⟩)
  · rw [hs₁ D hD]
    exact hs₀u D hD E h x y
  · rw [hs₁ D hD]
    exact hs₀v D hD F h h' x y

end LanglandsTheory

end
