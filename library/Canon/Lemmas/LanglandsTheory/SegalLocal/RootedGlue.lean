import Canon.Lemmas.LanglandsTheory.SegalLocal.InputRuns
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.RunMaps
import Canon.Lemmas.SatakeTheory.Factorisation.RootedHom

/-!
# Maps of roots into a chain covered by two parts glue

Let a chain with roots map to two parts, along isomorphisms of algebras, with the same image in a
common part, so that every run of one input lies over a run of a part.  Then a morphism of chains
into it carries exactly one map of roots over given compatible maps of roots into the parts.

## Main results

* `LanglandsTheory.rootedHom_ext_inputs`
* `LanglandsTheory.rootedHom_eq_of_parts`
* `LanglandsTheory.exists_rootedHom_of_parts`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation LanglandsSpectral
open LanglandsTheory.Hecke (runPush isRunPushed_iff square_root injective_runPush runPush_comp
  exists_rootedHom)
open SatakeTheory.Factorisation (isRootProduct_comap bijective_of_span exists_semilinear_lift)
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

/-- A run of a part is determined by the run over it. -/
theorem comap_injective {ρ ρ' : FactorisationOperation.{w}} (f : ρ ⟶ ρ') :
    Function.Injective (RootSet.comap f) := by
  intro E E' e
  have key : ∀ {E E' : RootSet ρ'}, RootSet.comap f E = RootSet.comap f E' →
      E.carrier ⊆ E'.carrier := by
    intro E E' e x hx
    obtain ⟨a, ha, h, -⟩ := RootSet.exists_mem_inputsOver f hx 0
    obtain ⟨-, y, hy, hay, -⟩ := (congrArg RootSet.carrier e).le ha
    rwa [Option.some_injective _ (h.symm.trans hay)]
  exact RootSet.ext (Set.Subset.antisymm (key e) (key e.symm))

/-- A run over which there is one input has one input. -/
theorem subsingleton_of_comap {ρ ρ' : FactorisationOperation.{w}} {f : ρ ⟶ ρ'} {D : RootSet ρ}
    {E : RootSet ρ'} (h : RootSet.IsComap f D E) (hD : D.carrier.Subsingleton) :
    E.carrier.Subsingleton := by
  intro x hx y hy
  obtain ⟨a, ha, hax, -⟩ := RootSet.exists_mem_inputsOver f hx 0
  obtain ⟨b, hb, hby, -⟩ := RootSet.exists_mem_inputsOver f hy 0
  obtain rfl := hD (h.symm.subset ha) (h.symm.subset hb)
  exact Option.some_injective _ (hax.symm.trans hby)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A B U Y V : RootedChainPoint.{u, w} k H X}

/-- Equal morphisms have equal maps of roots. -/
theorem root_congr {f g : A ⟶ B} (e : f = g) {D : RootSet A.chain.operation}
    {E : RootSet B.chain.operation}
    (h : RootSet.IsComap (RootedChainPoint.Hom.chain f).operation D E)
    (h' : RootSet.IsComap (RootedChainPoint.Hom.chain g).operation D E) (x : A.root D) :
    f.root h x = g.root h' x := by
  subst e
  rfl

/-- **Morphisms of chains with roots over one of chains agree when they do on the runs of one
input.** -/
theorem rootedHom_ext_inputs {f g : A ⟶ B}
    (hc : RootedChainPoint.Hom.chain f = RootedChainPoint.Hom.chain g)
    (h : ∀ (E : RootSet B.chain.operation), E.carrier.Subsingleton → ∀ {D}
      (e : RootSet.IsComap (RootedChainPoint.Hom.chain f).operation D E)
      (e' : RootSet.IsComap (RootedChainPoint.Hom.chain g).operation D E) x,
      f.root e x = g.root e' x) : f = g := by
  obtain ⟨c, r, hspan, hsq, hmul⟩ := f
  obtain ⟨c', r', hspan', hsq', hmul'⟩ := g
  dsimp only at hc h
  subst hc
  refine RootedChainPoint.Hom.ext' rfl fun {D E} e e' x => ?_
  obtain rfl := e.eq_comap
  refine LinearMap.congr_fun (?_ : r e = r' e') x
  clear x
  induction E using runs_induction with
  | h₁ E hE => exact LinearMap.ext fun x => h E hE e e' x
  | @h₂ E₁ E₂ E₃ hs e₁ e₂ =>
    refine LinearMap.ext fun z => ?_
    have h₁ := RootSet.isComap_comap c.operation E₁
    have h₂ := RootSet.isComap_comap c.operation E₂
    obtain ⟨t, rfl⟩ := (A.mul_bijective (hs.comap h₁ h₂ e)).2 z
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul x y => rw [hmul h₁ h₂ e _ hs, hmul' h₁ h₂ e' _ hs, e₁ h₁ h₁, e₂ h₂ h₂]

/-- The map of a root to a part with the same algebra is bijective. -/
theorem bijective_root (p : B ⟶ U) [IsIso (RootedChainPoint.Hom.chain p).map]
    {D : RootSet B.chain.operation} {E : RootSet U.chain.operation}
    (h : RootSet.IsComap (RootedChainPoint.Hom.chain p).operation D E) :
    Function.Bijective (p.root h) :=
  have := B.invertible D
  have := U.invertible E
  bijective_of_span (ConcreteCategory.bijective_of_isIso (RootedChainPoint.Hom.chain p).map)
    (RootedChainPoint.Hom.span_root p h)

variable (u : B ⟶ U) (v : B ⟶ Y) [IsIso (RootedChainPoint.Hom.chain u).map]
  [IsIso (RootedChainPoint.Hom.chain v).map]
  (hs : ∀ D : RootSet B.chain.operation, D.carrier.Subsingleton →
    (∃ E, RootSet.IsComap (RootedChainPoint.Hom.chain u).operation D E) ∨
      ∃ F, RootSet.IsComap (RootedChainPoint.Hom.chain v).operation D F)

include hs in
/-- **Morphisms over one of chains into a chain with roots are determined by their composites to
the parts.** -/
theorem rootedHom_eq_of_parts {f g : A ⟶ B}
    (hc : RootedChainPoint.Hom.chain f = RootedChainPoint.Hom.chain g) (hu : f ≫ u = g ≫ u)
    (hv : f ≫ v = g ≫ v) : f = g := by
  have key : ∀ {U : RootedChainPoint.{u, w} k H X} (p : B ⟶ U)
      [IsIso (RootedChainPoint.Hom.chain p).map], f ≫ p = g ≫ p →
      ∀ {D E} (e : RootSet.IsComap (RootedChainPoint.Hom.chain f).operation D E)
        (e' : RootSet.IsComap (RootedChainPoint.Hom.chain g).operation D E) x {G}
        (hG : RootSet.IsComap (RootedChainPoint.Hom.chain p).operation E G),
        f.root e x = g.root e' x := by
    intro U p _ hp D E e e' x G hG
    refine (bijective_root p hG).1 ?_
    exact (RootedChainPoint.Hom.comp_root f p (e.comp hG) e hG x).symm.trans
      ((root_congr hp (e.comp hG) (e'.comp hG) x).trans
        (RootedChainPoint.Hom.comp_root g p (e'.comp hG) e' hG x))
  refine rootedHom_ext_inputs hc fun E hE {D} e e' x => ?_
  rcases hs E hE with ⟨G, hG⟩ | ⟨G, hG⟩
  · exact key u hu e e' x hG
  · exact key v hv e e' x hG

variable {u v} {pu : U ⟶ V} {py : Y ⟶ V} [IsIso (RootedChainPoint.Hom.chain py).map]
  (hw : u ≫ pu = v ≫ py)
  (hU : ∀ E : RootSet U.chain.operation, E.carrier.Subsingleton →
    (RootSet.comap (RootedChainPoint.Hom.chain u).operation E).carrier.Subsingleton)
  (hY : ∀ F : RootSet Y.chain.operation, F.carrier.Subsingleton →
    ((RootSet.comap (RootedChainPoint.Hom.chain v).operation F).carrier.Subsingleton ∧
      ∀ E, ¬ RootSet.IsComap (RootedChainPoint.Hom.chain u).operation
        (RootSet.comap (RootedChainPoint.Hom.chain v).operation F) E) ∨
      ∃ G, RootSet.IsComap (RootedChainPoint.Hom.chain py).operation F G)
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
      ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
  (hcomp : ∀ {P Q : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
    ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
      ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
        Q.IsRunComposite h' b₁ b₂ b₃)

include hs hw hU hY hinv hpush hmul hcomp in
/-- **A morphism of chains lifts to the roots when its composites to the parts do, compatibly.** -/
theorem exists_rootedHom_of_parts (c : ChainPoint.Hom A.chain B.chain) {m : A ⟶ U} {n : A ⟶ Y}
    (hm : ChainPoint.Hom.comp c (RootedChainPoint.Hom.chain u) = RootedChainPoint.Hom.chain m)
    (hn : ChainPoint.Hom.comp c (RootedChainPoint.Hom.chain v) = RootedChainPoint.Hom.chain n)
    (hsq : m ≫ pu = n ≫ py) :
    ∃ g : A ⟶ B, RootedChainPoint.Hom.chain g = c ∧ g ≫ u = m ∧ g ≫ v = n := by
  classical
  let σ := c.map.hom.toRingHom
  have hco : ∀ {P : RootedChainPoint.{u, w} k H X} {p : B ⟶ P} {q : A ⟶ P}
      (_ : ChainPoint.Hom.comp c (RootedChainPoint.Hom.chain p) = RootedChainPoint.Hom.chain q)
      {D E}, RootSet.IsComap (RootedChainPoint.Hom.chain p).operation D E →
      RootSet.IsComap (RootedChainPoint.Hom.chain q).operation
        (RootSet.comap c.operation D) E := by
    intro P p q hpq D E h
    rw [← hpq]
    exact (RootSet.isComap_comap _ D).comp h
  -- the inverse of a part after the given map
  have lift : ∀ {P : RootedChainPoint.{u, w} k H X} (p : B ⟶ P) (q : A ⟶ P)
      [IsIso (RootedChainPoint.Hom.chain p).map]
      (hpq : ChainPoint.Hom.comp c (RootedChainPoint.Hom.chain p) = RootedChainPoint.Hom.chain q)
      {D E} (h : RootSet.IsComap (RootedChainPoint.Hom.chain p).operation D E),
      ∃ r : A.root (RootSet.comap c.operation D) →ₛₗ[σ] B.root D,
        ∀ x, p.root h (r x) = q.root (hco hpq h) x := by
    intro P p q _ hpq D E h
    refine exists_semilinear_lift (fun s => ?_) (bijective_root p h) (q.root (hco hpq h))
    rw [← hpq]
    rfl
  have key : ∀ (D : RootSet B.chain.operation), D.carrier.Subsingleton →
      ∃ r : A.root (RootSet.comap c.operation D) →ₛₗ[σ] B.root D,
        (∀ {E} (h : RootSet.IsComap (RootedChainPoint.Hom.chain u).operation D E) x,
          u.root h (r x) = m.root (hco hm h) x) ∧
        ∀ {F} (h : RootSet.IsComap (RootedChainPoint.Hom.chain v).operation D F),
          (∀ E, ¬ RootSet.IsComap (RootedChainPoint.Hom.chain u).operation D E) → ∀ x,
            v.root h (r x) = n.root (hco hn h) x := by
    intro D hD
    by_cases hex : ∃ E, RootSet.IsComap (RootedChainPoint.Hom.chain u).operation D E
    · obtain ⟨E, hE⟩ := hex
      obtain ⟨r, hr⟩ := lift u m hm hE
      refine ⟨r, fun {E'} h x => ?_, fun _ h' => absurd hE (h' E)⟩
      obtain rfl : E' = E := comap_injective _ (h.eq_comap.symm.trans hE.eq_comap)
      exact hr x
    · obtain ⟨F, hF⟩ := (hs D hD).resolve_left hex
      obtain ⟨r, hr⟩ := lift v n hn hF
      refine ⟨r, fun {E'} h => absurd ⟨E', h⟩ hex, fun {F'} h _ x => ?_⟩
      obtain rfl : F' = F := comap_injective _ (h.eq_comap.symm.trans hF.eq_comap)
      exact hr x
  choose r₀ hr₀u hr₀v using key
  obtain ⟨r, ⟨hr, hrm⟩, -⟩ := existsUnique_runMaps (isRootProduct_comap A c.operation)
    (fun _ => A.mul_bijective _) (T := fun D => B.root D) (ν := fun h => B.mul h)
    ⟨fun _ _ _ _ => B.mul_mul _ _ _ _, fun _ _ => B.mul_swap _ _⟩ r₀
  have hc : ∀ D, RootSet.IsComap c.operation (RootSet.comap c.operation D) D :=
    fun D => RootSet.isComap_comap c.operation D
  have hsquare : ∀ D x y, B.square D (r D x ⊗ₜ r D y) =
      runPush hpush c (hc D) (A.square _ (x ⊗ₜ y)) := by
    intro D
    induction D using runs_induction with
    | h₁ D hD =>
      intro x y
      rw [hr D hD]
      have one : ∀ {P : RootedChainPoint.{u, w} k H X} (p : B ⟶ P) (q : A ⟶ P)
          [IsIso (RootedChainPoint.Hom.chain p).map]
          (hpq : ChainPoint.Hom.comp c (RootedChainPoint.Hom.chain p) =
            RootedChainPoint.Hom.chain q) {E}
          (h : RootSet.IsComap (RootedChainPoint.Hom.chain p).operation D E),
          (∀ x, p.root h (r₀ D hD x) = q.root (hco hpq h) x) →
          B.square D (r₀ D hD x ⊗ₜ r₀ D hD y) = runPush hpush c (hc D) (A.square _ (x ⊗ₜ y)) := by
        intro P p q _ hpq E h hpr
        refine injective_runPush hinv hpush inferInstance (f := RootedChainPoint.Hom.chain p)
          (h := h) ?_
        rw [← square_root hpush p h, hpr, hpr, square_root hpush q (hco hpq h),
          runPush_comp hpush _ h hpq (hco hpq h)]
      by_cases hex : ∃ E, RootSet.IsComap (RootedChainPoint.Hom.chain u).operation D E
      · obtain ⟨E, hE⟩ := hex
        exact one u m hm hE (hr₀u D hD hE)
      · obtain ⟨F, hF⟩ := (hs D hD).resolve_left hex
        exact one v n hn hF (hr₀v D hD hF fun E hE => hex ⟨E, hE⟩)
    | @h₂ D₁ D₂ D₃ h e₁ e₂ =>
      intro x y
      obtain ⟨t, rfl⟩ := (A.mul_bijective (h.comap (hc D₁) (hc D₂) (hc D₃))).2 x
      obtain ⟨s, rfl⟩ := (A.mul_bijective (h.comap (hc D₁) (hc D₂) (hc D₃))).2 y
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.zero_tmul]
      | add t t' ht ht' => simp only [map_add, TensorProduct.add_tmul, ht, ht']
      | tmul x₁ x₂ =>
        induction s using TensorProduct.induction_on with
        | zero => simp only [map_zero, TensorProduct.tmul_zero]
        | add s s' hs hs' => simp only [map_add, TensorProduct.tmul_add, hs, hs']
        | tmul y₁ y₂ =>
          obtain ⟨μ, hμ⟩ := hmul B.chain h
          rw [hrm h, hrm h, (hμ _ _ _).1 (B.square_mul h (r D₁ x₁) (r D₁ y₁) (r D₂ x₂) (r D₂ y₂)),
            e₁, e₂]
          exact ((hμ _ _ _).1 (hcomp c (hc D₁) (hc D₂) (hc D₃) _ h
            ((isRunPushed_iff hpush c _).2 rfl) ((isRunPushed_iff hpush c _).2 rfl)
            ((isRunPushed_iff hpush c _).2 rfl)
            (A.square_mul (h.comap (hc D₁) (hc D₂) (hc D₃)) x₁ y₁ x₂ y₂))).symm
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
  have hgr' : ∀ {D E} (h : RootSet.IsComap (RootedChainPoint.Hom.chain g).operation D E) x,
      g.root h x = r E (A.rootCast h.eq_comap x) := fun h x => hgr h h x
  have hu : g ≫ u = m := rootedHom_ext_inputs hm fun E hE {D} e e' x => by
    obtain rfl := e.of_comp.eq_comap
    have hD : (RootSet.comap (RootedChainPoint.Hom.chain u).operation E).carrier.Subsingleton :=
      hU E hE
    refine (RootedChainPoint.Hom.comp_root g u e e.of_comp (RootSet.isComap_comap _ E) x).trans ?_
    rw [hgr', hr _ hD]
    exact hr₀u _ hD (RootSet.isComap_comap _ E) x
  refine ⟨g, rfl, hu, rootedHom_ext_inputs hn fun F hF {D} e e' x => ?_⟩
  rcases hY F hF with ⟨hD, hnot⟩ | ⟨G, hG⟩
  · obtain rfl := e.of_comp.eq_comap
    refine (RootedChainPoint.Hom.comp_root g v e e.of_comp (RootSet.isComap_comap _ F) x).trans ?_
    rw [hgr', hr _ hD]
    exact hr₀v _ hD (RootSet.isComap_comap _ F) hnot x
  · have hcomp' : (g ≫ v) ≫ py = n ≫ py := by rw [Category.assoc, ← hw, reassoc_of% hu, hsq]
    refine (bijective_root py hG).1 ?_
    exact (RootedChainPoint.Hom.comp_root (g ≫ v) py (e.comp hG) e hG x).symm.trans
      ((root_congr hcomp' (e.comp hG) (e'.comp hG) x).trans
        (RootedChainPoint.Hom.comp_root n py (e'.comp hG) e' hG x))

end LanglandsTheory

end
