import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Canon.Lemmas.LanglandsTheory.Hecke.KeptParts.ChainBackLift
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.BackLiftEquivalence
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.RunMaps

/-!
# Chains with roots lift backwards along parts with the same nodes and runs

Along a map to a part with the same labels, nodes and runs a chain with roots comes from one over
the whole: the root of a run is that of the run of the part under it and its square goes back
along the isomorphism of relative determinants.  So transport along such a map is an equivalence
over each algebra.

## Main results

* `LanglandsTheory.Hecke.exists_rootedBackLift`
* `LanglandsTheory.Hecke.isEquivalence_fiber_rootedTransport_of_isBijectivePart`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsStatement.FactorisationOperation
open scoped TensorProduct

noncomputable section

namespace LanglandsTheory.Hecke

/-- A part has one run under a run. -/
theorem comap_left_unique {ρ ρ' : FactorisationOperation.{u}} {o : ρ ⟶ ρ'} {D : RootSet ρ}
    {E E' : RootSet ρ'} (h : RootSet.IsComap o D E) (h' : RootSet.IsComap o D E') : E = E' := by
  have key : ∀ {E E' : RootSet ρ'}, RootSet.IsComap o D E → RootSet.IsComap o D E' →
      E.carrier ⊆ E'.carrier := fun {E E'} h h' a ha => by
    obtain ⟨x, hx, hxa, -⟩ := RootSet.exists_mem_inputsOver o ha 0
    obtain ⟨_, b, hb, hxb, _⟩ := h'.symm.trans h |>.ge hx
    exact Option.some_injective _ (hxb.symm.trans hxa) ▸ hb
  exact RootSet.ext (Set.Subset.antisymm (key h h') (key h' h))

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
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

section Back

variable (B : RootedChainPoint.{u, u + 1} k H X) {ρ : FactorisationOperation.{u + 1}}
  (o : ρ ⟶ B.chain.operation) (ho : IsBijectivePart o)

/-- The run of the part under a run. -/
def runUnder (c : RootSet ho.back.operation) : RootSet B.chain.operation :=
  (ho.exists_comap c).choose

/-- It is the run under it. -/
theorem isComap_runUnder (c : RootSet ho.back.operation) :
    RootSet.IsComap ho.fromBack.operation c (runUnder B o ho c) :=
  (ho.exists_comap c).choose_spec

/-- Splittings are those of the runs under them. -/
theorem isSplit_runUnder {c₁ c₂ c₃ : RootSet ho.back.operation} (h : RootSet.IsSplit c₁ c₂ c₃) :
    RootSet.IsSplit (runUnder B o ho c₁) (runUnder B o ho c₂) (runUnder B o ho c₃) :=
  ho.isSplit h (isComap_runUnder B o ho c₁) (isComap_runUnder B o ho c₂)
    (isComap_runUnder B o ho c₃)

/-- The identity of the algebra, back to that of the backward lift. -/
abbrev backRing : (B.chain.algebra : Type u) →+* (ho.back.algebra : Type u) :=
  RingHom.id _

include hinv hpush in
/-- Relative determinants of runs go back. -/
theorem exists_runPush_inverse (c : RootSet ho.back.operation) :
    ∃ q : B.chain.RunDet (runUnder B o ho c) →ₛₗ[backRing B o ho] ho.back.RunDet c,
      (∀ x, q (runPush hpush ho.fromBack (isComap_runUnder B o ho c) x) = x) ∧
        ∀ z, runPush hpush ho.fromBack (isComap_runUnder B o ho c) (q z) = z :=
  have := hinv ho.back c
  have := hinv B.chain (runUnder B o ho c)
  exists_inverse_of_span (fun _ => rfl) (fun _ => rfl)
    (span_runPush hpush ho.fromBack (isComap_runUnder B o ho c))

/-- The square of the root of a run of the backward lift. -/
def backSquare (c : RootSet ho.back.operation) :
    ho.back.SquareMap c (B.root (runUnder B o ho c)) :=
  (semilinearComp (exists_runPush_inverse hinv hpush B o ho c).choose
    (B.square (runUnder B o ho c)) (fun _ => rfl) :
      B.root (runUnder B o ho c) ⊗[B.chain.algebra] B.root (runUnder B o ho c)
        →ₛₗ[backRing B o ho] ho.back.RunDet c)

/-- It goes to the square of the root of the run of the part. -/
theorem runPush_backSquare (c : RootSet ho.back.operation) (z) :
    runPush hpush ho.fromBack (isComap_runUnder B o ho c) (backSquare hinv hpush B o ho c z) =
      B.square (runUnder B o ho c) z :=
  (exists_runPush_inverse hinv hpush B o ho c).choose_spec.2 _

include hinv in
/-- Images along the morphism from the backward lift determine elements. -/
theorem eq_of_runPush_eq (c : RootSet ho.back.operation) {x y : ho.back.RunDet c}
    (h : runPush hpush ho.fromBack (isComap_runUnder B o ho c) x =
      runPush hpush ho.fromBack (isComap_runUnder B o ho c) y) : x = y :=
  injective_runPush hinv hpush (inferInstanceAs (IsIso (𝟙 B.chain.algebra))) h

/-- The squares are bijective. -/
theorem backSquare_bijective (c : RootSet ho.back.operation) :
    Function.Bijective (backSquare hinv hpush B o ho c) := by
  refine ⟨fun x y h => (B.square_bijective (runUnder B o ho c)).1 ?_, fun y => ?_⟩
  · rw [← runPush_backSquare hinv hpush, ← runPush_backSquare hinv hpush, h]
  · obtain ⟨z, hz⟩ := (B.square_bijective (runUnder B o ho c)).2
      (runPush hpush ho.fromBack (isComap_runUnder B o ho c) y)
    exact ⟨z, eq_of_runPush_eq hinv hpush B o ho c
      ((runPush_backSquare hinv hpush B o ho c z).trans hz)⟩

include hinv hpush hmul hcomp in
/-- The products of the roots of the part square to composites. -/
theorem backSquare_mul {c₁ c₂ c₃ : RootSet ho.back.operation} (h : RootSet.IsSplit c₁ c₂ c₃) :
    ho.back.IsSquareMul h (backSquare hinv hpush B o ho c₁) (backSquare hinv hpush B o ho c₂)
      (backSquare hinv hpush B o ho c₃) (B.mul (isSplit_runUnder B o ho h)) := by
  obtain ⟨cC, hcC⟩ := hmul ho.back h
  obtain ⟨cB, hcB⟩ := hmul B.chain (isSplit_runUnder B o ho h)
  intro x₁ y₁ x₂ y₂
  refine (hcC _ _ _).2 (eq_of_runPush_eq hinv hpush B o ho c₃ ?_)
  refine (runPush_backSquare hinv hpush B o ho c₃ _).trans ?_
  have := (hcB _ _ _).1 (hcomp ho.fromBack (isComap_runUnder B o ho c₁)
    (isComap_runUnder B o ho c₂) (isComap_runUnder B o ho c₃) h (isSplit_runUnder B o ho h)
    ((isRunPushed_iff hpush ho.fromBack (isComap_runUnder B o ho c₁)).2 rfl)
    ((isRunPushed_iff hpush ho.fromBack (isComap_runUnder B o ho c₂)).2 rfl)
    ((isRunPushed_iff hpush ho.fromBack (isComap_runUnder B o ho c₃)).2 rfl)
    ((hcC (backSquare hinv hpush B o ho c₁ (x₁ ⊗ₜ[B.chain.algebra] y₁))
      (backSquare hinv hpush B o ho c₂ (x₂ ⊗ₜ[B.chain.algebra] y₂)) _).2 rfl))
  refine Eq.trans ?_ this.symm
  refine Eq.trans ?_ (congrArg₂ (fun a b => cB (a ⊗ₜ b))
    (runPush_backSquare hinv hpush B o ho c₁ _) (runPush_backSquare hinv hpush B o ho c₂ _)).symm
  exact (hcB _ _ _).1 (B.square_mul (isSplit_runUnder B o ho h) x₁ y₁ x₂ y₂)

/-- The backward lift with roots. -/
def rootedBack : RootedChainPoint.{u, u + 1} k H X where
  chain := ho.back
  root c := B.root (runUnder B o ho c)
  invertible c := B.invertible (runUnder B o ho c)
  square := backSquare hinv hpush B o ho
  square_bijective := backSquare_bijective hinv hpush B o ho
  mul h := B.mul (isSplit_runUnder B o ho h)
  mul_bijective h := B.mul_bijective (isSplit_runUnder B o ho h)
  square_mul := backSquare_mul hinv hpush hmul hcomp B o ho
  mul_mul _ _ _ _ := B.mul_mul _ _ _ _
  mul_swap _ _ := B.mul_swap _ _

/-- The morphism of chains from the backward lift with roots. -/
abbrev backChainHom : ChainPoint.Hom (rootedBack hinv hpush hmul hcomp B o ho).chain B.chain :=
  ho.fromBack

include hinv hpush hmul hcomp in
/-- The morphism from the backward lift with roots. -/
theorem exists_rootedFromBack : ∃ m : rootedBack hinv hpush hmul hcomp B o ho ⟶ B,
    RootedChainPoint.Hom.chain m = backChainHom hinv hpush hmul hcomp B o ho ∧
      ∀ {c : RootSet (rootedBack hinv hpush hmul hcomp B o ho).chain.operation}
        {E : RootSet B.chain.operation}
        (h : RootSet.IsComap (RootedChainPoint.Hom.chain m).operation c E)
        (e : runUnder B o ho c = E) (x : (rootedBack hinv hpush hmul hcomp B o ho).root c),
        m.root h x = B.rootCast e x := by
  obtain ⟨m, hm, hr⟩ := exists_rootedHom hinv hpush (A := rootedBack hinv hpush hmul hcomp B o ho)
    (B := B) (backChainHom hinv hpush hmul hcomp B o ho)
    (fun {c E} h =>
      { toFun := fun x => B.rootCast (comap_left_unique (isComap_runUnder B o ho c) h) x
        map_add' := fun x y =>
          map_add (B.rootCast (comap_left_unique (isComap_runUnder B o ho c) h)) x y
        map_smul' := fun a x =>
          (B.rootCast (comap_left_unique (isComap_runUnder B o ho c) h)).map_smul a x })
    (fun {c E} h x y => by
      obtain rfl := comap_left_unique (isComap_runUnder B o ho c) h
      exact (runPush_backSquare hinv hpush B o ho c _).symm)
    (fun {c₁ c₂ c₃ E₁ E₂ E₃} h₁ h₂ h₃ h h' x y => by
      obtain rfl := comap_left_unique (isComap_runUnder B o ho c₁) h₁
      obtain rfl := comap_left_unique (isComap_runUnder B o ho c₂) h₂
      obtain rfl := comap_left_unique (isComap_runUnder B o ho c₃) h₃
      rfl)
  exact ⟨m, hm, fun h e x => (hr (hm ▸ h) h x).trans rfl⟩

variable {A' : RootedChainPoint.{u, u + 1} k H X} (l : A' ⟶ B) (g : A'.chain.operation ⟶ ρ)
  (hg : (RootedChainPoint.Hom.chain l).operation = g ≫ o)

include hg in
/-- A run of the backward lift over a run gives the run of the part under it. -/
theorem isComap_of_toBack {D : RootSet A'.chain.operation} {c : RootSet ho.back.operation}
    (h : RootSet.IsComap (ho.toBack (RootedChainPoint.Hom.chain l) g hg).operation D c) :
    RootSet.IsComap (RootedChainPoint.Hom.chain l).operation D (runUnder B o ho c) :=
  ho.toBack_comp_fromBack _ _ hg ▸ h.comp (isComap_runUnder B o ho c)

/-- The factor of chains through the backward lift with roots. -/
abbrev toBackChainHom :
    ChainPoint.Hom A'.chain (rootedBack hinv hpush hmul hcomp B o ho).chain :=
  ho.toBack (RootedChainPoint.Hom.chain l) g hg

/-- The map of roots of the factor through the backward lift with roots. -/
def toBackRoot {D : RootSet A'.chain.operation}
    {c : RootSet (rootedBack hinv hpush hmul hcomp B o ho).chain.operation}
    (h : RootSet.IsComap (toBackChainHom hinv hpush hmul hcomp B o ho l g hg).operation D c) :
    A'.root D →ₛₗ[(toBackChainHom hinv hpush hmul hcomp B o ho l g hg).map.hom.toRingHom]
      (rootedBack hinv hpush hmul hcomp B o ho).root c :=
  l.root (isComap_of_toBack B o ho l g hg h)

include hinv hpush hmul hcomp hg in
/-- It squares to images. -/
theorem square_toBackRoot {D : RootSet A'.chain.operation}
    {c : RootSet (rootedBack hinv hpush hmul hcomp B o ho).chain.operation}
    (h : RootSet.IsComap (toBackChainHom hinv hpush hmul hcomp B o ho l g hg).operation D c)
    (x y : A'.root D) :
    (rootedBack hinv hpush hmul hcomp B o ho).square c
        (toBackRoot hinv hpush hmul hcomp B o ho l g hg h x ⊗ₜ
          toBackRoot hinv hpush hmul hcomp B o ho l g hg h y) =
      runPush hpush (toBackChainHom hinv hpush hmul hcomp B o ho l g hg) h
        (A'.square D (x ⊗ₜ y)) := by
  refine eq_of_runPush_eq hinv hpush B o ho c ?_
  refine ((runPush_backSquare hinv hpush B o ho c _).trans
    (square_root hpush l (isComap_of_toBack B o ho l g hg h) x y)).trans ?_
  exact (runPush_comp (f := ho.toBack (RootedChainPoint.Hom.chain l) g hg) (h := h) hpush
    ho.fromBack (isComap_runUnder B o ho c) (ho.toBack_comp_fromBack _ _ hg)
    (isComap_of_toBack B o ho l g hg h) _).symm

include hinv hpush hmul hcomp hg in
/-- The factor through the backward lift with roots. -/
theorem exists_rootedToBack : ∃ χ : A' ⟶ rootedBack hinv hpush hmul hcomp B o ho,
    RootedChainPoint.Hom.chain χ = ho.toBack (RootedChainPoint.Hom.chain l) g hg ∧
      ∀ {D : RootSet A'.chain.operation}
        {c : RootSet (rootedBack hinv hpush hmul hcomp B o ho).chain.operation}
        (h : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation D c)
        (h' : RootSet.IsComap (RootedChainPoint.Hom.chain l).operation D (runUnder B o ho c))
        (x : A'.root D), χ.root h x = l.root h' x := by
  obtain ⟨χ, hχ, hχr⟩ := exists_rootedHom hinv hpush (A := A')
    (B := rootedBack hinv hpush hmul hcomp B o ho)
    (toBackChainHom hinv hpush hmul hcomp B o ho l g hg)
    (toBackRoot hinv hpush hmul hcomp B o ho l g hg)
    (square_toBackRoot hinv hpush hmul hcomp B o ho l g hg)
    (fun h₁ h₂ h₃ h h' x y =>
      RootedChainPoint.Hom.root_mul l (isComap_of_toBack B o ho l g hg h₁)
        (isComap_of_toBack B o ho l g hg h₂) (isComap_of_toBack B o ho l g hg h₃) h
        (isSplit_runUnder B o ho h') x y)
  exact ⟨χ, hχ, fun h h' x => (hχr (hχ ▸ h) h x).trans rfl⟩

include hinv hpush hmul hcomp hg in
/-- The factor through the backward lift with roots is unique. -/
theorem existsUnique_rootedToBack (m : rootedBack hinv hpush hmul hcomp B o ho ⟶ B)
    (hm : RootedChainPoint.Hom.chain m = backChainHom hinv hpush hmul hcomp B o ho)
    (hr : ∀ {c : RootSet (rootedBack hinv hpush hmul hcomp B o ho).chain.operation}
        {E : RootSet B.chain.operation}
        (h : RootSet.IsComap (RootedChainPoint.Hom.chain m).operation c E)
        (e : runUnder B o ho c = E) (x : (rootedBack hinv hpush hmul hcomp B o ho).root c),
        m.root h x = B.rootCast e x) :
    ∃! χ : A' ⟶ rootedBack hinv hpush hmul hcomp B o ho,
      (RootedChainPoint.Hom.chain χ).operation = g ∧
        (RootedChainPoint.Hom.chain χ).map = (RootedChainPoint.Hom.chain l).map ∧ χ ≫ m = l := by
  obtain ⟨χ, hχ, hχr⟩ := exists_rootedToBack hinv hpush hmul hcomp B o ho l g hg
  refine ⟨χ, ⟨by rw [hχ]; rfl, by rw [hχ]; rfl, ?_⟩, fun χ' ⟨h₁, h₂, h₃⟩ => ?_⟩
  · refine RootedChainPoint.Hom.ext' ?_ fun {D E} h₀ h₁ x => ?_
    · change ChainPoint.Hom.comp (RootedChainPoint.Hom.chain χ) (RootedChainPoint.Hom.chain m) = _
      rw [hχ, hm]
      exact ho.toBack_comp_fromBack _ _ hg
    · obtain ⟨c, hc₁, hc₂⟩ : ∃ c, RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation D c ∧
          RootSet.IsComap (RootedChainPoint.Hom.chain m).operation c E :=
        ⟨_, h₀.of_comp, RootSet.isComap_comap _ _⟩
      have hE : RootSet.IsComap (backChainHom hinv hpush hmul hcomp B o ho).operation c E :=
        hm ▸ hc₂
      have he : runUnder B o ho c = E := comap_left_unique (isComap_runUnder B o ho c) hE
      subst he
      refine (RootedChainPoint.Hom.comp_root χ m h₀ hc₁ hc₂ x).trans ?_
      rw [hr hc₂ rfl, hχr hc₁ h₁]
      rfl
  · have e₁ : RootedChainPoint.Hom.chain χ' = ho.toBack (RootedChainPoint.Hom.chain l) g hg :=
      ho.eq_toBack _ _ hg _ h₁ h₂
        ((congrArg (ChainPoint.Hom.comp (RootedChainPoint.Hom.chain χ')) hm.symm).trans
          (congrArg RootedChainPoint.Hom.chain h₃))
    refine RootedChainPoint.Hom.ext' (e₁.trans hχ.symm) fun {D c} h₀ h₁ x => ?_
    have hm' : RootSet.IsComap (RootedChainPoint.Hom.chain m).operation c (runUnder B o ho c) :=
      hm ▸ isComap_runUnder B o ho c
    subst h₃
    have hl' : RootSet.IsComap (RootedChainPoint.Hom.chain (χ' ≫ m)).operation D
        (runUnder B o ho c) := h₀.comp hm'
    refine Eq.trans ?_ (hχr h₁ hl' x).symm
    refine Eq.trans ?_ (RootedChainPoint.Hom.comp_root χ' m hl' h₀ hm' x).symm
    rw [hr hm' rfl]
    rfl

include hinv hpush hmul hcomp ho in
/-- **A chain with roots over a part with the same nodes and runs has a backward lift**, through
which the morphisms to it over the same map factor uniquely. -/
theorem exists_rootedBackLift :
    ∃ (A : RootedChainPoint.{u, u + 1} k H X) (m : A ⟶ B),
      IsMapOver (RootedChainPoint.toBase k H X) o m ∧
        ∀ (A' : RootedChainPoint.{u, u + 1} k H X) (l : A' ⟶ B),
          IsMapOver (RootedChainPoint.toBase k H X) o l →
            ∃! χ : A' ⟶ A, IsMapOver (RootedChainPoint.toBase k H X) (𝟙 ρ) χ ∧ χ ≫ m = l := by
  obtain ⟨m, hm, hr⟩ := exists_rootedFromBack hinv hpush hmul hcomp B o ho
  refine ⟨_, m, ⟨rfl, rfl, rfl, Prod.ext ?_ ?_⟩, fun A' l hl => ?_⟩
  · change (RootedChainPoint.Hom.chain m).operation = _
    rw [hm]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · change (RootedChainPoint.Hom.chain m).map = _
    rw [hm]
    rfl
  obtain ⟨ha, _, h, e⟩ := hl
  have hg : (RootedChainPoint.Hom.chain l).operation = eqToHom ha ≫ o :=
    (congrArg Prod.fst e).trans ((congrArg (eqToHom ha ≫ ·) (Category.comp_id _)))
  have hlmap : (RootedChainPoint.Hom.chain l).map = eqToHom h := congrArg Prod.snd e
  obtain ⟨χ, ⟨h₁, h₂, h₃⟩, hu⟩ :=
    existsUnique_rootedToBack hinv hpush hmul hcomp B o ho l (eqToHom ha) hg m hm hr
  refine ⟨χ, ⟨⟨ha, rfl, h, Prod.ext ?_ (h₂.trans hlmap)⟩, h₃⟩,
    fun χ' ⟨⟨_, _, _, e'⟩, hχ'⟩ => hu χ' ⟨(congrArg Prod.fst e').trans ?_,
      (congrArg Prod.snd e').trans hlmap.symm, hχ'⟩⟩
  · exact h₁.trans
      ((congrArg (eqToHom ha ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)).symm
  · exact (congrArg (eqToHom ha ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)

end Back

include hinv hpush hmul hcomp in
/-- **Transport of chains with roots along a map to a part with the same nodes and runs is an
equivalence** over each algebra. -/
theorem isEquivalence_fiber_rootedTransport_of_isBijectivePart
    (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
      (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
      ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
        (RootedChainPoint.toBase k H X).IsHomLift f φ)
    (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
      (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
      (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
        ∃! m : b ⟶ c, (RootedChainPoint.toBase k H X).map m = w ∧ φ ≫ m = g)
    {ρ σ : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ} (ho : IsBijectivePart o)
    (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor (ClassicalPrestack.fiberInclusion_comp_eq
      (operationTransport (RootedChainPoint.toBase k H X) hR hR' o) R)).IsEquivalence :=
  isEquivalence_fiber_operationTransport_of_backLift hR hR' o R fun b hb _ => by
    change b.chain.operation = σ at hb
    subst hb
    exact exists_rootedBackLift hinv hpush hmul hcomp b o ho

end LanglandsTheory.Hecke

end
