import Canon.LanglandsStatement.RanPrestack
import Canon.Lemmas.CommAlgCat.FinitePresentationColimit
import Canon.Lemmas.LanglandsSpectral.SL.CurveCuttingFunctions
import Canon.RingTheory.ReducedQuotient
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Tuples of points and incidences over filtered colimits of algebras

Let `X` be a separated scheme of finite type over a Noetherian ring and quasi-compact.  Tuples of
points of `X` with values in a filtered colimit of algebras come from a stage, equal ones being
equal at a later stage (EGA IV 8.8.2), and a point lies in the graphs of a tuple at a stage as soon
as it does in the colimit, the locus where it does not being quasi-compact and open.  Passing to
reduced quotients keeps filtered colimits.

## Main results

* `LanglandsSpectral.nonempty_isColimit_nilradicalReduction`: reduced quotients.
* `LanglandsSpectral.tupleFunctor_filteredColimit`: tuples.
* `LanglandsSpectral.incidenceFunctor_filteredColimit`: incidences.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry LanglandsStatement
open ClassicalLanglands (LiesInGraphs)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {J : Type u} [SmallCategory J] [IsFiltered J]
  {G : J ⥤ CommAlgCat.{u} k} {d : Cocone G}

/-- An element of a filtered colimit of algebras comes from a stage. -/
theorem exists_stage_element (hd : IsColimit d) (a : d.pt) :
    ∃ (j : J) (b : G.obj j), (d.ι.app j).hom b = a := by
  obtain ⟨j, b, hb⟩ := Concrete.isColimit_exists_rep _ (CommAlgCat.isColimitRings hd) a
  exact ⟨j, b, hb⟩

/-- An element that vanishes in a filtered colimit of algebras vanishes at a later stage. -/
theorem exists_stage_eq_zero (hd : IsColimit d) {i : J} (b : G.obj i)
    (hb : (d.ι.app i).hom b = 0) : ∃ (j : J) (f : i ⟶ j), (G.map f).hom b = 0 := by
  obtain ⟨j, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq _
    (CommAlgCat.isColimitRings hd) (b : G.obj i) (0 : G.obj i) (hb.trans (map_zero _).symm)
  exact ⟨j, f, hfg.trans (map_zero _)⟩

/-- Finitely many elements that are nilpotent in a filtered colimit are so at a later stage. -/
theorem exists_stage_isNilpotent (hd : IsColimit d) {i : J} (s : Finset (G.obj i))
    (hs : ∀ b ∈ s, IsNilpotent ((d.ι.app i).hom b)) :
    ∃ (j : J) (f : i ⟶ j), ∀ b ∈ s, IsNilpotent ((G.map f).hom b) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨i, 𝟙 i, fun b hb => absurd hb (Finset.notMem_empty b)⟩
  | @insert a s _ IH =>
    obtain ⟨j, f, hf⟩ := IH fun b hb => hs b (Finset.mem_insert_of_mem hb)
    obtain ⟨n, hn⟩ := hs a (Finset.mem_insert_self _ _)
    obtain ⟨j', g, hg⟩ := exists_stage_eq_zero hd ((G.map f).hom a ^ n) (by
      rw [map_pow, show (d.ι.app j).hom ((G.map f).hom a) = (d.ι.app i).hom a from
        congr(CommAlgCat.Hom.hom $(d.w f) a)]
      exact hn)
    have hc : ∀ b, (G.map (f ≫ g)).hom b = (G.map g).hom ((G.map f).hom b) := fun b =>
      congr(CommAlgCat.Hom.hom $(G.map_comp f g) b)
    refine ⟨j', f ≫ g, fun b hb => ?_⟩
    rw [hc]
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact ⟨n, by rw [← map_pow]; exact hg⟩
    · exact (hf b hb).map _

/-- **Reduced quotients keep filtered colimits.** -/
theorem nonempty_isColimit_nilradicalReduction (hd : IsColimit d) :
    Nonempty (IsColimit ((CommAlgCat.nilradicalReduction k).mapCocone d)) := by
  let q : ∀ R : CommAlgCat.{u} k, R →ₐ[k] (CommAlgCat.nilradicalReduction k).obj R :=
    fun R => Ideal.Quotient.mkₐ k (nilradical R)
  have hq : ∀ R, Function.Surjective (q R) := fun R => Ideal.Quotient.mkₐ_surjective k _
  let s₀ : ∀ s : Cocone (G ⋙ CommAlgCat.nilradicalReduction k), Cocone G := fun s =>
    { pt := s.pt
      ι := { app := fun j => CommAlgCat.ofHom ((s.ι.app j).hom.comp (q (G.obj j)))
             naturality := fun i j f => by
              refine CommAlgCat.hom_ext (AlgHom.ext fun b => ?_)
              exact congr(CommAlgCat.Hom.hom $(s.w f) (q (G.obj i) b)) } }
  have hker : ∀ (s : Cocone (G ⋙ CommAlgCat.nilradicalReduction k)), ∀ a ∈ nilradical d.pt,
      (hd.desc (s₀ s)).hom a = 0 := by
    intro s a ha
    obtain ⟨i, b, rfl⟩ := exists_stage_element hd a
    classical
    obtain ⟨j, f, hf⟩ := exists_stage_isNilpotent hd {b} fun c hc => by
      rw [Finset.mem_singleton.1 hc]; exact mem_nilradical.1 ha
    rw [show (d.ι.app i).hom b = (d.ι.app j).hom ((G.map f).hom b) from
      congr(CommAlgCat.Hom.hom $((d.w f).symm) b)]
    refine congr(CommAlgCat.Hom.hom $(hd.fac (s₀ s) j) ((G.map f).hom b)).trans ?_
    change (s.ι.app j).hom (q (G.obj j) ((G.map f).hom b)) = 0
    rw [show q (G.obj j) ((G.map f).hom b) = 0 from Ideal.Quotient.eq_zero_iff_mem.2
      (mem_nilradical.2 (hf b (Finset.mem_singleton_self b))), map_zero]
  exact ⟨
    { desc := fun s => CommAlgCat.ofHom
        (Ideal.Quotient.liftₐ (nilradical d.pt) (hd.desc (s₀ s)).hom (hker s))
      fac := fun s j => CommAlgCat.hom_ext (AlgHom.ext fun c => by
        obtain ⟨b, rfl⟩ := hq (G.obj j) c
        exact congr(CommAlgCat.Hom.hom $(hd.fac (s₀ s) j) b))
      uniq := fun s m hm => CommAlgCat.hom_ext (AlgHom.ext fun c => by
        obtain ⟨a, rfl⟩ := hq d.pt c
        obtain ⟨j, b, rfl⟩ := exists_stage_element hd a
        exact (congr(CommAlgCat.Hom.hom $(hm j) (q (G.obj j) b))).trans
          congr(CommAlgCat.Hom.hom $(hd.fac (s₀ s) j) b).symm) }⟩

variable (X : Over (Spec (CommRingCat.of k)))

/-- **A point over a filtered colimit of algebras comes from a stage.** -/
theorem exists_stage_point [LocallyOfFinitePresentation X.hom] (hd : IsColimit d)
    (a : (specOver.obj d.pt).unop ⟶ X) :
    ∃ (j : J) (b : (specOver.obj (G.obj j)).unop ⟶ X), (specOver.map (d.ι.app j)).unop ≫ b = a := by
  have := preservesLimitsOfSize_algSpec.{u, u, u} (R := CommRingCat.of k)
  have : PreservesColimitsOfShape J (specOver (k := k)) :=
    preservesColimitsOfShape_rightOp J (algSpec (CommRingCat.of k))
  let D := (G ⋙ specOver).leftOp
  let c := coneLeftOpOfCocone (specOver.mapCocone d)
  have hc : IsLimit c := isLimitConeLeftOpOfCocone _ (isColimitOfPreserves specOver hd)
  have (i : Jᵒᵖ) : CompactSpace ((D ⋙ Over.forget _).obj i) :=
    inferInstanceAs (CompactSpace (Spec _))
  have (i : Jᵒᵖ) : QuasiSeparatedSpace ((D ⋙ Over.forget _).obj i) :=
    inferInstanceAs (QuasiSeparatedSpace (Spec _))
  have {i j : Jᵒᵖ} (f : i ⟶ j) : IsAffineHom ((D ⋙ Over.forget _).map f) :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  let f₀ : X.left ⟶ Spec (CommRingCat.of k) := X.hom
  have : LocallyOfFinitePresentation f₀ := ‹_›
  let t : D ⋙ Over.forget _ ⟶ (Functor.const Jᵒᵖ).obj (Spec (CommRingCat.of k)) :=
    { app := fun i => (D.obj i).hom
      naturality := fun i j f => (Over.w (D.map f)).trans (Category.comp_id _).symm }
  obtain ⟨j, g, hg, hg'⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (D ⋙ Over.forget _) t f₀ _
    (isLimitOfPreserves (Over.forget _) hc) a.left
      (NatTrans.ext (funext fun i => (Over.w (c.π.app i)).trans (Over.w a).symm))
  exact ⟨j.unop, Over.homMk g hg', Over.OverMorphism.ext hg⟩

/-- **Two points over a stage with one image in the colimit agree at a later stage.** -/
theorem exists_stage_point_eq [LocallyOfFiniteType X.hom] (hd : IsColimit d) {i : J}
    (a b : (specOver.obj (G.obj i)).unop ⟶ X)
    (h : (specOver.map (d.ι.app i)).unop ≫ a = (specOver.map (d.ι.app i)).unop ≫ b) :
    ∃ (j : J) (f : i ⟶ j), (specOver.map (G.map f)).unop ≫ a =
      (specOver.map (G.map f)).unop ≫ b := by
  have := preservesLimitsOfSize_algSpec.{u, u, u} (R := CommRingCat.of k)
  have : PreservesColimitsOfShape J (specOver (k := k)) :=
    preservesColimitsOfShape_rightOp J (algSpec (CommRingCat.of k))
  let D := (G ⋙ specOver).leftOp
  let c := coneLeftOpOfCocone (specOver.mapCocone d)
  have hc : IsLimit c := isLimitConeLeftOpOfCocone _ (isColimitOfPreserves specOver hd)
  have (i : Jᵒᵖ) : CompactSpace ((D ⋙ Over.forget _).obj i) :=
    inferInstanceAs (CompactSpace (Spec _))
  have {i j : Jᵒᵖ} (f : i ⟶ j) : IsAffineHom ((D ⋙ Over.forget _).map f) :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  let f₀ : X.left ⟶ Spec (CommRingCat.of k) := X.hom
  have : LocallyOfFiniteType f₀ := ‹_›
  let t : D ⋙ Over.forget _ ⟶ (Functor.const Jᵒᵖ).obj (Spec (CommRingCat.of k)) :=
    { app := fun i => (D.obj i).hom
      naturality := fun i j f => (Over.w (D.map f)).trans (Category.comp_id _).symm }
  obtain ⟨j, f, hf⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (D ⋙ Over.forget _) t f₀ _
    (isLimitOfPreserves (Over.forget _) hc) (i := op i) a.left b.left (Over.w a).symm
    (Over.w b).symm congr($(h).left)
  exact ⟨j.unop, f.unop, Over.OverMorphism.ext hf⟩

/-- The locus where two points of a scheme of finite type over a Noetherian base differ is
quasi-compact. -/
theorem isCompact_setOf_fromSpecResidueField_ne {T X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] [IsNoetherian S] [CompactSpace T] {y z : T ⟶ X}
    (h : y ≫ f = z ≫ f) :
    IsCompact {t : T | T.fromSpecResidueField t ≫ y ≠ T.fromSpecResidueField t ≫ z} := by
  let φ := pullback.lift y z h
  have : IsLocallyNoetherian (pullback f f) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f f ≫ f)
  have : CompactSpace (pullback f f : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst f f ≫ f)
  have : AlgebraicGeometry.IsNoetherian (pullback f f) := { }
  have e : {t : T | T.fromSpecResidueField t ≫ y ≠ T.fromSpecResidueField t ≫ z} =
      φ ⁻¹' (Set.range (pullback.diagonal f))ᶜ := by
    ext t
    rw [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq]
    refine not_congr ⟨fun ht => ?_, fun ht => ?_⟩
    · refine ⟨(T.fromSpecResidueField t ≫ y) (IsLocalRing.closedPoint _), ?_⟩
      have e' : T.fromSpecResidueField t ≫ φ =
          (T.fromSpecResidueField t ≫ y) ≫ pullback.diagonal f := by
        refine pullback.hom_ext ?_ ?_
        · simp only [φ, Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
        · simp only [φ, Category.assoc, pullback.lift_snd, pullback.diagonal_snd,
            Category.comp_id, ht]
      exact (congr($e' (IsLocalRing.closedPoint _))).symm.trans
        (congrArg φ (Scheme.fromSpecResidueField_apply t _))
    · obtain ⟨w, rfl⟩ : t ∈ Set.range (pullback.fst φ (pullback.diagonal f)) :=
        (Set.ext_iff.1 (Scheme.Pullback.range_fst φ (pullback.diagonal f)) t).2 ht
      refine (fromSpecResidueField_comp_eq_iff f h _ w).1 (congrArg _ ?_)
      refine (congrArg (_ ≫ ·) (pullback.lift_fst y z h)).symm.trans
        (Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_snd y z h)))
      rw [pullback.condition_assoc, pullback.condition_assoc, pullback.diagonal_fst,
        pullback.diagonal_snd]
  rw [e]
  exact QuasiCompact.isCompact_preimage (f := φ) _
    (pullback.diagonal f).isClosedEmbedding.isClosed_range.isOpen_compl
    (TopologicalSpace.NoetherianSpace.isCompact _)

/-- The locus where a point differs from every member of a finite tuple is open and
quasi-compact. -/
theorem isCompact_isOpen_iInter_ne {T X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] [IsNoetherian S] [CompactSpace T]
    [QuasiSeparatedSpace T] {ι : Type*} [Finite ι] {y : T ⟶ X} {x : ι → (T ⟶ X)}
    (h : ∀ i, y ≫ f = x i ≫ f) :
    IsCompact (⋂ i, {t : T | T.fromSpecResidueField t ≫ y ≠ T.fromSpecResidueField t ≫ x i}) ∧
      IsOpen (⋂ i, {t : T | T.fromSpecResidueField t ≫ y ≠ T.fromSpecResidueField t ≫ x i}) := by
  classical
  have := Fintype.ofFinite ι
  have hop : ∀ i, IsOpen {t : T |
      T.fromSpecResidueField t ≫ y ≠ T.fromSpecResidueField t ≫ x i} := fun i =>
    isOpen_compl_iff.2 (isClosed_setOf_fromSpecResidueField_eq f (h i))
  refine ⟨?_, isOpen_iInter_of_finite hop⟩
  suffices hs : ∀ s : Finset ι, IsCompact (⋂ i ∈ s,
      {t : T | T.fromSpecResidueField t ≫ y ≠ T.fromSpecResidueField t ≫ x i}) by
    simpa using hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using isCompact_univ
  | @insert i s _ IH =>
    rw [Finset.set_biInter_insert]
    exact (isCompact_setOf_fromSpecResidueField_ne f (h i)).inter_of_isOpen IH (hop i)
      (isOpen_biInter_finset fun j _ => hop j)

variable [IsNoetherianRing k] [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom]

/-- **A point in the graphs of a tuple over a filtered colimit is so at a stage.** -/
theorem exists_stage_liesInGraphs {ι : Type*} [Finite ι] (hd : IsColimit d) {i : J}
    (x : ι → ((specOver.obj (G.obj i)).unop ⟶ X)) (y : (specOver.obj (G.obj i)).unop ⟶ X)
    (h : LiesInGraphs (fun l => ((specOver.map (d.ι.app i)).unop ≫ x l).left) (𝟙 _)
      ((specOver.map (d.ι.app i)).unop ≫ y).left) :
    ∃ (j : J) (f : i ⟶ j), LiesInGraphs (fun l => ((specOver.map (G.map f)).unop ≫ x l).left)
      (𝟙 _) ((specOver.map (G.map f)).unop ≫ y).left := by
  let T : Scheme.{u} := Spec (CommRingCat.of (G.obj i))
  let y' : T ⟶ X.left := y.left
  let x' : ι → (T ⟶ X.left) := fun l => (x l).left
  have hyx : ∀ l, y' ≫ X.hom = x' l ≫ X.hom := fun l => (Over.w y).trans (Over.w (x l)).symm
  obtain ⟨s, hU⟩ := PrimeSpectrum.isCompact_isOpen_iff.1 (isCompact_isOpen_iInter_ne X.hom hyx)
  have hU' : ∀ t : PrimeSpectrum (G.obj i), (∀ l, T.fromSpecResidueField t ≫ y' ≠
      T.fromSpecResidueField t ≫ x' l) ↔ ¬ ((s : Set (G.obj i)) ⊆ t.asIdeal) := fun t => by
    have := (Set.ext_iff.1 hU t).symm
    exact ⟨fun h => this.1 (Set.mem_iInter.2 h), fun h => Set.mem_iInter.1 (this.2 h)⟩
  have hs' : ∀ b ∈ s, IsNilpotent ((d.ι.app i).hom b) := by
    intro b hb
    rw [nilpotent_iff_mem_prime]
    intro P hP
    by_contra hbP
    let t' : PrimeSpectrum d.pt := ⟨P, hP⟩
    let φ : Spec (CommRingCat.of d.pt) ⟶ T :=
      Spec.map (CommRingCat.ofHom (d.ι.app i).hom.toRingHom)
    obtain ⟨l, hl⟩ := h t'
    rw [Category.id_comp] at hl
    exact (hU' (φ t')).2 (fun hsub => hbP (hsub hb)) l
      ((fromSpecResidueField_comp_eq_iff X.hom (hyx l) φ t').1 hl)
  obtain ⟨j, f, hf⟩ := exists_stage_isNilpotent hd s hs'
  refine ⟨j, f, fun (t : PrimeSpectrum (G.obj j)) => ?_⟩
  let φ : Spec (CommRingCat.of (G.obj j)) ⟶ T :=
    Spec.map (CommRingCat.ofHom (G.map f).hom.toRingHom)
  by_contra hne
  rw [not_exists] at hne
  refine ((hU' (φ t)).1 fun l hl => hne l ?_) fun b hb =>
    nilpotent_iff_mem_prime.1 (hf b hb) _ t.isPrime
  rw [Category.id_comp]
  exact (fromSpecResidueField_comp_eq_iff X.hom (hyx l) φ t).2 hl

omit [IsNoetherianRing k] [IsSeparated X.hom] [QuasiCompact X.hom] in
/-- **Tuples commute with filtered colimits.** -/
theorem tupleFunctor_filteredColimit [LocallyOfFinitePresentation X.hom] {ι : Type u} [Finite ι]
    (hd : IsColimit d) :
    (∀ a : (tupleFunctor X ι).obj d.pt, ∃ (j : J) (b : (tupleFunctor X ι).obj (G.obj j)),
      (tupleFunctor X ι).map (d.ι.app j) b = a) ∧
    ∀ (j : J) (b b' : (tupleFunctor X ι).obj (G.obj j)),
      (tupleFunctor X ι).map (d.ι.app j) b = (tupleFunctor X ι).map (d.ι.app j) b' →
        ∃ (j' : J) (f : j ⟶ j'), (tupleFunctor X ι).map (G.map f) b =
          (tupleFunctor X ι).map (G.map f) b' := by
  classical
  constructor
  · intro a
    choose j b hb using fun l => exists_stage_point X hd (a.down l)
    have := Fintype.ofFinite ι
    obtain ⟨m, hm⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
    have g := fun l => (hm (Finset.mem_image_of_mem j (Finset.mem_univ l))).some
    refine ⟨m, ULift.up fun l => (specOver.map (G.map (g l))).unop ≫ b l,
      ULift.ext _ _ (funext fun l => ?_)⟩
    change (specOver.map (d.ι.app m)).unop ≫ (specOver.map (G.map (g l))).unop ≫ b l = _
    rw [← Category.assoc, ← unop_comp, ← specOver.map_comp, d.w, hb]
  · intro j b b' h
    have := Fintype.ofFinite ι
    suffices hs : ∀ s : Finset ι, ∃ (j' : J) (f : j ⟶ j'), ∀ l ∈ s,
        (specOver.map (G.map f)).unop ≫ b.down l = (specOver.map (G.map f)).unop ≫ b'.down l by
      obtain ⟨j', f, hf⟩ := hs Finset.univ
      exact ⟨j', f, ULift.ext _ _ (funext fun l => hf l (Finset.mem_univ l))⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨j, 𝟙 j, fun l hl => absurd hl (Finset.notMem_empty l)⟩
    | @insert l₀ s _ IH =>
      obtain ⟨j', f, hf⟩ := IH
      have hl₀ := congrFun (congrArg ULift.down h) l₀
      obtain ⟨j'', g, hg⟩ := exists_stage_point_eq X hd
        ((specOver.map (G.map f)).unop ≫ b.down l₀) ((specOver.map (G.map f)).unop ≫ b'.down l₀) (by
          rw [← Category.assoc, ← Category.assoc, ← unop_comp, ← specOver.map_comp, d.w]
          exact hl₀)
      refine ⟨j'', f ≫ g, fun l hl => ?_⟩
      rw [G.map_comp, specOver.map_comp, unop_comp, Category.assoc, Category.assoc]
      rcases Finset.mem_insert.1 hl with rfl | hl
      · exact hg
      · rw [hf l hl]

/-- **Incidences commute with filtered colimits.** -/
theorem incidenceFunctor_filteredColimit [LocallyOfFinitePresentation X.hom] {ι : Type u}
    [Finite ι] (hd : IsColimit d) :
    (∀ a : (incidenceFunctor X ι).obj d.pt, ∃ (j : J) (b : (incidenceFunctor X ι).obj (G.obj j)),
      (incidenceFunctor X ι).map (d.ι.app j) b = a) ∧
    ∀ (j : J) (b b' : (incidenceFunctor X ι).obj (G.obj j)),
      (incidenceFunctor X ι).map (d.ι.app j) b = (incidenceFunctor X ι).map (d.ι.app j) b' →
        ∃ (j' : J) (f : j ⟶ j'), (incidenceFunctor X ι).map (G.map f) b =
          (incidenceFunctor X ι).map (G.map f) b' := by
  obtain ⟨ht, ht'⟩ := tupleFunctor_filteredColimit X (ι := ι) hd
  constructor
  · intro a
    obtain ⟨⟨⟨a₁, a₂⟩, ha⟩⟩ := a
    obtain ⟨j₁, b₁, hb₁⟩ := ht (ULift.up a₁)
    obtain ⟨j₂, b₂, hb₂⟩ := exists_stage_point X hd a₂
    let m := IsFiltered.max j₁ j₂
    let x := fun l => (specOver.map (G.map (IsFiltered.leftToMax j₁ j₂))).unop ≫ b₁.down l
    let y := (specOver.map (G.map (IsFiltered.rightToMax j₁ j₂))).unop ≫ b₂
    have hx : ∀ l, (specOver.map (d.ι.app m)).unop ≫ x l = a₁ l := fun l => by
      rw [← Category.assoc, ← unop_comp, ← specOver.map_comp, d.w]
      exact congrFun (congrArg ULift.down hb₁) l
    have hy : (specOver.map (d.ι.app m)).unop ≫ y = a₂ := by
      rw [← Category.assoc, ← unop_comp, ← specOver.map_comp, d.w, hb₂]
    obtain ⟨j, f, hf⟩ := exists_stage_liesInGraphs X hd x y (by
      rw [hy, funext fun l => congrArg CommaMorphism.left (hx l)]
      exact ha)
    refine ⟨j, ULift.up ⟨(fun l => (specOver.map (G.map f)).unop ≫ x l,
      (specOver.map (G.map f)).unop ≫ y), hf⟩, ULift.ext _ _ (Subtype.ext (Prod.ext ?_ ?_))⟩
    · refine funext fun l => ?_
      change (specOver.map (d.ι.app j)).unop ≫ (specOver.map (G.map f)).unop ≫ x l = _
      rw [← Category.assoc, ← unop_comp, ← specOver.map_comp, d.w, hx]
    · change (specOver.map (d.ι.app j)).unop ≫ (specOver.map (G.map f)).unop ≫ y = _
      rw [← Category.assoc, ← unop_comp, ← specOver.map_comp, d.w, hy]
  · intro j b b' h
    obtain ⟨j₁, f, hf⟩ := ht' j (ULift.up b.down.1.1) (ULift.up b'.down.1.1)
      (congrArg (fun c : (incidenceFunctor X ι).obj d.pt =>
        (ULift.up c.down.1.1 : (tupleFunctor X ι).obj d.pt)) h)
    obtain ⟨j₂, g, hg⟩ := exists_stage_point_eq X hd
      ((specOver.map (G.map f)).unop ≫ b.down.1.2) ((specOver.map (G.map f)).unop ≫ b'.down.1.2) (by
        rw [← Category.assoc, ← Category.assoc, ← unop_comp, ← specOver.map_comp, d.w]
        exact congrArg (fun c => c.down.1.2) h)
    refine ⟨j₂, f ≫ g, ULift.ext _ _ (Subtype.ext (Prod.ext (funext fun l => ?_) ?_))⟩
    · change (specOver.map (G.map (f ≫ g))).unop ≫ b.down.1.1 l =
        (specOver.map (G.map (f ≫ g))).unop ≫ b'.down.1.1 l
      rw [G.map_comp, specOver.map_comp, unop_comp, Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (congrFun (congrArg ULift.down hf) l)
    · change (specOver.map (G.map (f ≫ g))).unop ≫ b.down.1.2 =
        (specOver.map (G.map (f ≫ g))).unop ≫ b'.down.1.2
      rw [G.map_comp, specOver.map_comp, unop_comp, Category.assoc, Category.assoc]
      exact hg

end LanglandsSpectral

end
