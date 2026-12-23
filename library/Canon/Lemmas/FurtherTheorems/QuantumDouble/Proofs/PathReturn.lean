import Canon.Cluster.XMutationRun
import Canon.Lemmas.FurtherTheorems.QuantumDouble.Proofs.XTorus
import Canon.Lemmas.FurtherTheorems.QuantumDouble.Proofs.RunReturn
import Canon.Lemmas.FurtherTheorems.QuantumDouble.Proofs.DoubleReturn

/-!
# Composites of mutations that agree on the positive points

A composite of mutations and feed isomorphisms acts on the points with positive real coordinates
and on the quantum tori of the double and of the `X`-variety. For feeds with multipliers `1` the
first action determines the other two: two composites that agree on the positive points agree on the
quantum tori.

The composite is a run of mutations followed by one relabelling. If it is trivial on the positive
points, then it returns on the basic tropical points, so the quantum mutations of the double return.

## Main results

* `FurtherTheorems.QuantumDouble.exists_isRunPath`: the run and the relabelling.
* `FurtherTheorems.QuantumDouble.doublePathFunctor_map_eq`, `pathFunctor_map_eq`: the two statements.
-/

noncomputable section

namespace FurtherTheorems.QuantumDouble

open CategoryTheory Opposite
open Cluster Cluster.Feed Cluster.Feed.QuantumTorus Cluster.IsQuantumDouble
open Cluster.QuantumXVarietySanity (unitFeed unitFeed_ε pathFunctor)

/-- The values of the coordinates after a letter. -/
def letterValue {x y : IndexedFeed.{0}} (e : x ⟶ y) : (x.1 → ℝ) → (y.1 → ℝ) :=
  open Classical in
  Sum.elim (fun σ z => z ∘ σ.1.symm)
    (fun kμ z => xMutationValue x.2.ε kμ.1.1 z ∘ kμ.1.2.symm) (e : FeedStep x y)

/-- The values of the coordinates after a composite of mutations and feed isomorphisms. -/
def pathValue {x : Paths IndexedFeed.{0}} (z : x.1 → ℝ) {y : Paths IndexedFeed.{0}} (p : x ⟶ y) :
    y.1 → ℝ :=
  Quiver.Path.rec (motive := fun y _ => y.1 → ℝ) z (fun _ e w => letterValue e w) p

/-- The values after a composite. -/
theorem pathValue_comp {x y y' : Paths IndexedFeed.{0}} (z : x.1 → ℝ)
    (p : x ⟶ y) (q : y ⟶ y') : pathValue z (p ≫ q) = pathValue (pathValue z p) q := by
  induction q using Paths.induction with
  | id => exact congrArg (pathValue z) (Category.comp_id p)
  | comp q e ih =>
    exact (congrArg (pathValue z) (Category.assoc p q _).symm).trans
      (congrArg (letterValue e) (ih p))

/-- The composites of mutations with the identity bijection along a list of directions. -/
inductive IsRunPath (x : IndexedFeed.{0}) : List x.1 → ∀ h : RationalFeed x.1,
    ((Paths.of IndexedFeed.{0}).obj x ⟶ (Paths.of IndexedFeed.{0}).obj ⟨x.1, h⟩) → Prop
  | nil : IsRunPath x [] x.2 (𝟙 _)
  | concat {ks : List x.1} {h h' : RationalFeed x.1}
      {r : (Paths.of IndexedFeed.{0}).obj x ⟶ (Paths.of IndexedFeed.{0}).obj ⟨x.1, h⟩}
      (hr : IsRunPath x ks h r) (k : x.1) (hμ : h.IsMutation h' k (Equiv.refl x.1)) :
      IsRunPath x (ks ++ [k]) h'
        (r ≫ mutationPath (f := ⟨x.1, h⟩) (g := ⟨x.1, h'⟩) k (Equiv.refl x.1) hμ)

/-- The feed with the indices of another one under a bijection. -/
def pullFeed {I J : Type} [Finite I] [Finite J] (g : RationalFeed J) (σ : I ≃ J) :
    RationalFeed I where
  ε := Matrix.of fun a b => g.ε (σ a) (σ b)
  d a := g.d (σ a)
  d_pos _ := g.d_pos _
  skew _ _ := g.skew _ _

/-- The double of a feed isomorphism followed by a mutation. -/
theorem doublePathFunctor_iso_mutation {x g y : IndexedFeed.{0}} (σ : x.1 ≃ g.1)
    (hσ : x.2.IsIsomorphism g.2 σ) (k : g.1) (μ : g.1 ≃ y.1) (hμ : g.2.IsMutation y.2 k μ) :
    doublePathFunctor.map (isoPath σ hσ) ≫ doublePathFunctor.map (mutationPath k μ hμ) =
      doublePathFunctor.map (mutationPath (σ.symm k) (σ.trans μ)
        (isMutation_of_isIsomorphism_left hσ hμ)) := by
  rw [doublePathFunctor_isoPath, doublePathFunctor_mutationPath, doublePathFunctor_mutationPath]
  exact op_comp.symm.trans (congrArg Quiver.Hom.op
    (doubleMutationHom_comp_doubleRelabelHom σ k μ hσ hμ _))

/-- The double of a mutation followed by a feed isomorphism. -/
theorem doublePathFunctor_mutation_iso {x g y : IndexedFeed.{0}} (k : x.1) (μ : x.1 ≃ g.1)
    (hμ : x.2.IsMutation g.2 k μ) (σ : g.1 ≃ y.1) (hσ : g.2.IsIsomorphism y.2 σ) :
    doublePathFunctor.map (mutationPath k μ hμ) ≫ doublePathFunctor.map (isoPath σ hσ) =
      doublePathFunctor.map (mutationPath k (μ.trans σ)
        (isMutation_of_isIsomorphism_right hμ hσ)) := by
  rw [doublePathFunctor_isoPath, doublePathFunctor_mutationPath, doublePathFunctor_mutationPath]
  exact op_comp.symm.trans (congrArg Quiver.Hom.op
    (doubleRelabelHom_comp_doubleMutationHom k μ σ hμ hσ _))

/-- The double of two feed isomorphisms. -/
theorem doublePathFunctor_iso_iso {x g y : IndexedFeed.{0}} (σ : x.1 ≃ g.1)
    (hσ : x.2.IsIsomorphism g.2 σ) (τ : g.1 ≃ y.1) (hτ : g.2.IsIsomorphism y.2 τ)
    (hστ : x.2.IsIsomorphism y.2 (σ.trans τ)) :
    doublePathFunctor.map (isoPath σ hσ) ≫ doublePathFunctor.map (isoPath τ hτ) =
      doublePathFunctor.map (isoPath (σ.trans τ) hστ) := by
  rw [doublePathFunctor_isoPath, doublePathFunctor_isoPath, doublePathFunctor_isoPath]
  exact op_comp.symm.trans (congrArg Quiver.Hom.op (doubleRelabelHom_comp σ τ hσ hτ _))

/-- The values of a mutation after a feed isomorphism. -/
theorem xMutationValue_comp_symm {I J : Type} [Finite I] [Finite J] [DecidableEq I] [DecidableEq J]
    {f : RationalFeed I} {g : RationalFeed J} {σ : I ≃ J} (hσ : f.IsIsomorphism g σ) (k : J)
    (z : I → ℝ) :
    xMutationValue g.ε k (z ∘ σ.symm) = xMutationValue f.ε (σ.symm k) z ∘ σ.symm := by
  funext j
  obtain ⟨i, rfl⟩ := σ.surjective j
  have h1 : g.ε (σ i) k = f.ε i (σ.symm k) := by rw [← hσ.1, σ.apply_symm_apply]
  simp [xMutationValue, h1, Equiv.eq_symm_apply]

/-- Every composite of mutations and feed isomorphisms is a run followed by one relabelling. -/
theorem exists_isRunPath {x y : Paths IndexedFeed.{0}} (p : x ⟶ y) :
    ∃ (ks : List x.1) (h : RationalFeed x.1)
      (r : (Paths.of IndexedFeed.{0}).obj x ⟶ (Paths.of IndexedFeed.{0}).obj ⟨x.1, h⟩)
      (π : x.1 ≃ y.1) (hπ : h.IsIsomorphism y.2 π), IsRunPath x ks h r ∧
        doublePathFunctor.map p = doublePathFunctor.map r ≫
          doublePathFunctor.map (isoPath (f := ⟨x.1, h⟩) (g := y) π hπ) ∧
        ∀ z, pathValue z p = pathValue z r ∘ π.symm := by
  induction p using Paths.induction with
  | @id x =>
    have hx : x.2.IsIsomorphism x.2 (Equiv.refl x.1) := ⟨fun _ _ => rfl, fun _ => rfl⟩
    refine ⟨[], x.2, 𝟙 _, Equiv.refl _, hx, .nil, ?_, fun z => rfl⟩
    have h1 : doublePathFunctor.map (isoPath (Equiv.refl x.1) hx) = 𝟙 _ :=
      (doublePathFunctor_isoPath _ _).trans (congrArg Quiver.Hom.op (doubleRelabelHom_refl hx))
    exact ((congrArg (_ ≫ ·) h1).trans (Category.comp_id _)).symm
  | comp q e ih =>
    obtain ⟨ks, h, r, π, hπ, hr, hD, hV⟩ := ih
    have hD' := (doublePathFunctor.map_comp q ((Paths.of _).map e)).trans
      ((congrArg (· ≫ _) hD).trans (Category.assoc _ _ _))
    rcases e with ⟨σ, hσ⟩ | ⟨⟨k, μ⟩, hμ⟩
    · have hπσ : h.IsIsomorphism _ (π.trans σ) :=
        Cluster.SaturatedTests.isIsomorphism_trans hπ hσ
      exact ⟨ks, h, r, π.trans σ, hπσ, hr, hD'.trans (congrArg (_ ≫ ·)
        (doublePathFunctor_iso_iso (x := ⟨_, h⟩) π hπ σ hσ hπσ)),
        fun z => congrArg (· ∘ σ.symm) (hV z)⟩
    · have h1 := isMutation_of_isIsomorphism_left hπ hμ
      refine ⟨ks ++ [π.symm k], pullFeed _ (π.trans μ), _, π.trans μ,
        ⟨fun _ _ => rfl, fun _ => rfl⟩, hr.concat (π.symm k) h1, ?_, fun z => ?_⟩
      · refine hD'.trans ((congrArg (_ ≫ ·)
          (doublePathFunctor_iso_mutation (x := ⟨_, h⟩) π hπ k μ hμ)).trans ?_)
        refine Eq.symm ((congrArg (· ≫ _) (doublePathFunctor.map_comp _ _)).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
        exact doublePathFunctor_mutation_iso (x := ⟨_, h⟩) (g := ⟨_, pullFeed _ (π.trans μ)⟩)
          (π.symm k) (Equiv.refl _) h1 (π.trans μ) ⟨fun _ _ => rfl, fun _ => rfl⟩
      · classical
        exact (congrArg (fun w => xMutationValue _ k w ∘ μ.symm) (hV z)).trans
          (congrArg (· ∘ μ.symm) (xMutationValue_comp_symm hπ k _))

section Run

variable {x : IndexedFeed.{0}} {ks : List x.1} {h : RationalFeed x.1}
  {r : (Paths.of IndexedFeed.{0}).obj x ⟶ (Paths.of IndexedFeed.{0}).obj ⟨x.1, h⟩}

open Classical in
/-- The matrix at the end of a run. -/
theorem IsRunPath.ε_eq (hr : IsRunPath x ks h r) : h.ε = ks.foldl (matrixMutation id) x.2.ε := by
  induction hr with
  | nil => rfl
  | concat hr k hμ ih =>
    rw [List.foldl_append, ← ih]
    exact Matrix.ext fun a b => QuantumXVarietySanity.matrixMutation_of_isMutation hμ a b

open Classical in
/-- The values after a run. -/
theorem IsRunPath.pathValue_eq (hr : IsRunPath x ks h r) (z : x.1 → ℝ) :
    pathValue z r = xMutationRun x.2.ε ks z := by
  induction hr with
  | nil => rfl
  | concat hr k hμ ih =>
    rw [GarsideBaxter.DonaldsonThomas.xMutationRun_append, ← ih, ← hr.ε_eq]
    rfl

attribute [local instance] FintypeCat.fintype in
open Classical in
/-- The quantum mutations of the double after a run. -/
theorem IsRunPath.exists_isDoubleRun (hr : IsRunPath x ks h r) :
    ∃ φ, IsDoubleRun (unitFeed x) ks (unitFeed ⟨x.1, h⟩) φ ∧
      ∀ z, TorusHom.toRingHom (doublePathFunctor.map r).unop z = φ z := by
  induction hr with
  | nil => exact ⟨_, .nil, fun z => rfl⟩
  | @concat ks h h' r hr k hμ ih =>
    obtain ⟨φ, hφ, hz⟩ := ih
    refine ⟨_, hφ.concat (g' := unitFeed ⟨x.1, h'⟩) k rfl (unitFeed_ε_eq_matrixMutation hμ),
      fun z => ?_⟩
    have h1 := (doublePathFunctor.map_comp r
      (mutationPath (f := ⟨x.1, h⟩) (g := ⟨x.1, h'⟩) k (Equiv.refl x.1) hμ)).trans
      (congrArg (_ ≫ ·) (doublePathFunctor_mutationPath (f := ⟨x.1, h⟩) (g := ⟨x.1, h'⟩) k
        (Equiv.refl x.1) hμ))
    have h2 := congrArg (fun m => TorusHom.toRingHom m.unop z) h1
    refine h2.trans ((hz _).trans (congrArg φ ?_))
    exact doubleMutationHom_apply hμ z

attribute [local instance] FintypeCat.fintype in
open Classical in
/-- **A run that returns on the basic tropical points is trivial on the double**, when the
relabelling follows it. -/
theorem IsRunPath.doublePathFunctor_eq_id (hx : HasUnitMultipliers x) (hr : IsRunPath x ks h r)
    {π : Equiv.Perm x.1} (hπ : h.IsIsomorphism x.2 π)
    (hp : ∀ l i, tropicalXRun x.2.ε ks (Pi.single l 1) (π.symm i) = if l = i then 1 else 0) :
    doublePathFunctor.map (r ≫ isoPath (f := ⟨x.1, h⟩) (g := x) π hπ) = 𝟙 _ := by
  obtain ⟨φ, hφ, hz⟩ := hr.exists_isDoubleRun
  have hp' : ∀ l i, tropicalXRun (unitFeed x).ε ks (Pi.single l 1) (π.symm i) =
      if l = i then 1 else 0 := by rwa [unitFeed_ε hx]
  have hπ' : ∀ t, TorusHom.toRingHom
      (doublePathFunctor.map (r ≫ isoPath (f := ⟨x.1, h⟩) (g := x) π hπ)).unop t =
      φ (TorusHom.toRingHom (doubleRelabelHom (x := ⟨x.1, h⟩) (g := x) π hπ) t) := fun t =>
    (congrArg (fun m => TorusHom.toRingHom m.unop t) ((doublePathFunctor.map_comp _ _).trans
      (congrArg (_ ≫ ·) (doublePathFunctor_isoPath (f := ⟨x.1, h⟩) (g := x) π hπ)))).trans (hz _)
  refine Quiver.Hom.unop_inj (QuantumTorusCatSanity.hom_ext (fun k => (hπ' _).trans ?_)
    ((hπ' _).trans ?_))
  · rcases k with k | k
    · exact (congrArg (fun b => φ (TorusHom.toRingHom
        (doubleRelabelHom (x := ⟨x.1, h⟩) (g := x) π hπ) (B (unitFeed x) b)))
        (π.apply_symm_apply k).symm).trans
        ((congrArg φ (doubleRelabelHom_B (x := ⟨x.1, h⟩) (g := x) π hπ _)).trans
          (hφ.apply_B (fun _ => rfl) hp' k))
    · exact (congrArg (fun b => φ (TorusHom.toRingHom
        (doubleRelabelHom (x := ⟨x.1, h⟩) (g := x) π hπ) (IsQuantumDouble.X (unitFeed x) b)))
        (π.apply_symm_apply k).symm).trans
        ((congrArg φ (doubleRelabelHom_X (x := ⟨x.1, h⟩) (g := x) π hπ _)).trans
          (hφ.apply_X (fun _ => rfl) hp' k))
  · refine (congrArg φ (doubleRelabelHom_qRoot (x := ⟨x.1, h⟩) (g := x) π hπ)).trans ?_
    exact φ.commutes _

end Run

attribute [local instance] FintypeCat.fintype in
/-- **A composite of mutations and feed isomorphisms that is trivial on the positive points is
trivial on the double.** -/
theorem doublePathFunctor_eq_id {x : IndexedFeed.{0}} (hx : HasUnitMultipliers x)
    (w : (Paths.of IndexedFeed.{0}).obj x ⟶ (Paths.of IndexedFeed.{0}).obj x)
    (hw : ∀ z : x.1 → ℝ, (∀ i, 0 < z i) → pathValue z w = z) : doublePathFunctor.map w = 𝟙 _ := by
  classical
  obtain ⟨ks, h, r, π, hπ, hr, hD, hV⟩ := exists_isRunPath w
  refine (hD.trans (doublePathFunctor.map_comp _ _).symm).trans (hr.doublePathFunctor_eq_id hx hπ
    (tropicalXRun_single_of_run_eq (ε_eq_neg hx) fun z hz i => ?_))
  have h1 : pathValue z r (π.symm i) = z i := congrFun ((hV z).symm.trans (hw z hz)) i
  exact (congrFun (hr.pathValue_eq z) (π.symm i)).symm.trans h1

/-- The values after a letter at a positive point are positive. -/
theorem letterValue_pos {x y : IndexedFeed.{0}} (e : x ⟶ y) {z : x.1 → ℝ} (hz : ∀ i, 0 < z i)
    (j : y.1) : 0 < letterValue e z j := by
  classical
  rcases e with σ | kμ
  · exact hz _
  · exact GarsideBaxter.DonaldsonThomas.xMutationValue_pos _ _ hz _

/-- The values after a composite at a positive point are positive. -/
theorem pathValue_pos {x y : Paths IndexedFeed.{0}} (p : x ⟶ y) {z : x.1 → ℝ}
    (hz : ∀ i, 0 < z i) : ∀ j, 0 < pathValue z p j := by
  induction p using Paths.induction with
  | id => exact hz
  | comp q e ih => exact letterValue_pos e (ih hz)

/-- Every letter has a reverse. -/
theorem exists_reverse_letter {x y : IndexedFeed.{0}} (e : x ⟶ y) :
    ∃ e' : y ⟶ x, doublePathFunctor.map ((Paths.of _).map e') ≫
        doublePathFunctor.map ((Paths.of _).map e) = 𝟙 _ ∧
      ∀ z, (∀ i, 0 < z i) → letterValue e' (letterValue e z) = z := by
  classical
  rcases e with ⟨σ, hσ⟩ | ⟨⟨k, μ⟩, hμ⟩
  · have hσ' := SaturatedTests.isIsomorphism_symm hσ
    have h1 := SaturatedTests.isIsomorphism_trans hσ' hσ
    refine ⟨Sum.inl ⟨σ.symm, hσ'⟩, (doublePathFunctor_iso_iso σ.symm hσ' σ hσ h1).trans ?_,
      fun z _ => ?_⟩
    · exact (doublePathFunctor_isoPath _ _).trans (congrArg Quiver.Hom.op
        (doubleRelabelHom_eq_id σ.symm_trans_self h1))
    · exact funext fun i => congrArg z (σ.symm_apply_apply i)
  · obtain ⟨l, rfl⟩ := μ.symm.surjective k
    have hμ' : y.2.IsMutation x.2 l μ.symm := by
      simpa using SaturatedTests.isMutation_symm hμ
    refine ⟨Sum.inr ⟨(l, μ.symm), hμ'⟩, ?_, fun z hz => ?_⟩
    · refine (congrArg₂ (· ≫ ·) (doublePathFunctor_mutationPath l μ.symm hμ')
        (doublePathFunctor_mutationPath (μ.symm l) μ hμ)).trans ?_
      exact op_comp.symm.trans (congrArg Quiver.Hom.op
        (doubleMutationHom_comp_doubleMutationHom l μ.symm hμ' hμ))
    · have h1 := xMutationValue_comp_symm (f := pullFeed y.2 μ) (g := y.2) (σ := μ)
        ⟨fun _ _ => rfl, fun _ => rfl⟩ l (xMutationValue x.2.ε (μ.symm l) z)
      have h2 : (pullFeed y.2 μ).ε = matrixMutation id x.2.ε (μ.symm l) :=
        Matrix.ext fun a b => QuantumXVarietySanity.matrixMutation_of_isMutation hμ a b
      rw [h2, GarsideBaxter.DonaldsonThomas.xMutationValue_mutation _ _ hz] at h1
      refine (congrArg (· ∘ μ) h1).trans (funext fun i => congrArg z (μ.symm_apply_apply i))

/-- Every composite of mutations and feed isomorphisms has a reverse. -/
theorem exists_reverse {x y : Paths IndexedFeed.{0}} (q : x ⟶ y) :
    ∃ q' : y ⟶ x, doublePathFunctor.map q' ≫ doublePathFunctor.map q = 𝟙 _ ∧
      ∀ z, (∀ i, 0 < z i) → pathValue (pathValue z q) q' = z := by
  induction q using Paths.induction with
  | id => exact ⟨𝟙 _, by simp, fun z _ => rfl⟩
  | comp q e ih =>
    obtain ⟨q', hq, hv⟩ := ih
    obtain ⟨e', he, hv'⟩ := exists_reverse_letter e
    refine ⟨(Paths.of _).map e' ≫ q', ?_, fun z hz => ?_⟩
    · simp only [Functor.map_comp, Category.assoc]
      rw [reassoc_of% hq, he]
    · refine (pathValue_comp _ _ _).trans ((congrArg (pathValue · q') ?_).trans (hv z hz))
      exact hv' _ (pathValue_pos q hz)

/-- **Two composites of mutations and feed isomorphisms that agree on the positive points agree on
the double.** -/
theorem doublePathFunctor_map_eq {x y : Paths IndexedFeed.{0}}
    (hx : HasUnitMultipliers x) (p q : x ⟶ y)
    (h : ∀ z : x.1 → ℝ, (∀ i, 0 < z i) → pathValue z p = pathValue z q) :
    doublePathFunctor.map p = doublePathFunctor.map q := by
  obtain ⟨q', hq, hv⟩ := exists_reverse q
  have h1 := doublePathFunctor_eq_id hx (p ≫ q') fun z hz =>
    (pathValue_comp z p q').trans ((congrArg (pathValue · q') (h z hz)).trans (hv z hz))
  calc doublePathFunctor.map p = doublePathFunctor.map p ≫ doublePathFunctor.map q' ≫
        doublePathFunctor.map q := by rw [hq, Category.comp_id]
    _ = doublePathFunctor.map (p ≫ q') ≫ doublePathFunctor.map q := by
      rw [Functor.map_comp, Category.assoc]
    _ = doublePathFunctor.map q := (congrArg (· ≫ _) h1).trans (Category.id_comp _)

/-- **Two composites of mutations and feed isomorphisms that agree on the positive points agree on
the quantum tori.** -/
theorem pathFunctor_map_eq {x y : Paths IndexedFeed.{0}}
    (hx : HasUnitMultipliers x) (p q : x ⟶ y)
    (h : ∀ z : x.1 → ℝ, (∀ i, 0 < z i) → pathValue z p = pathValue z q) :
    pathFunctor.map p = pathFunctor.map q :=
  pathFunctor_eq hx (doublePathFunctor_map_eq hx p q h)

end FurtherTheorems.QuantumDouble
