import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.ChainRestrictions
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepTranslations

/-!
# Restrictions of translation chains after a change of the algebra

Let a translation chain over a larger algebra map onwards to a chain at the output and, in
between, to chains of regrouped steps.  Then the translation point over the smaller algebra maps
to the chain at the output and the translation chains of the sums over the groups map to those in
between, compatibly with their maps to the translation point: all of them are the factorisations
of the change of the algebra through the restrictions of the translation chain.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.UnitAssociative.exists_hom_of_bijectivePart`: factors over parts with the same
  nodes.
* `LanglandsTheory.UnitAssociative.exists_translationPoint_baseChange`: the map at the output.
* `LanglandsTheory.UnitAssociative.exists_translationChain_baseChange`: the maps in between.
* `LanglandsTheory.UnitAssociative.exists_translationRestrictions`: both, for chains with roots over
  the regroupings of a translation chain.
* `LanglandsTheory.UnitAssociative.exists_translationRestrictions_backPart`: both, through a lift
  along a part with the same nodes.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral LanglandsStatement.FactorisationOperation
open LanglandsTheory.Hecke (IsMapOver)
open LanglandsTheory.Translations (offNode offHom stepsOperation isHecke_stepsOperation
  isHecke_outputPart translationsAt translationsHom translationPoint translationChain
  translationHom partCocharacters offUnit map_offUnit offUnit_self stepsUnit)

open scoped MonObj

namespace LanglandsTheory.UnitAssociative

/-- Morphisms out of the target of a morphism of chains with one map of operations and one of
algebras are equal when their composites are. -/
theorem eq_of_comp_left {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {C D E : ChainPoint.{u, u + 1} X G} (g : C ⟶ D)
    (a b : D ⟶ E) (ho : a.operation = b.operation) (hm : a.map = b.map) (h : g ≫ a = g ≫ b) :
    a = b :=
  (ChainPoint.existsUnique_factor g (g ≫ b) b.operation b.map rfl rfl).unique ⟨ho, hm, h⟩
    ⟨rfl, rfl, rfl⟩

/-- With one label, lifting in two stages makes the same steps. -/
theorem lift_comp_inputs {ρ ρ' ρ'' : FactorisationOperation.{u + 1}} [Subsingleton (Label ρ)]
    (f : ρ ⟶ ρ') (g : ρ' ⟶ ρ'') (n : ChainNode ρ'') :
    (n.lift (f ≫ g)).inputs = ((n.lift g).lift f).inputs := by
  refine Set.ext fun a => ?_
  by_cases ha : a ∈ heckeInputs ρ
  · exact ChainNode.mem_lift_comp_iff f g n (j := labelMap (f ≫ g) (0 : Label ρ''))
      ⟨ha.2, 0, Subsingleton.elim _ _⟩ ((colour ρ).cluster.refl _)
  · exact iff_of_false (fun h => ha ((n.lift (f ≫ g)).inputs_subset h))
      fun h => ha (((n.lift g).lift f).inputs_subset h)

/-- A morphism to the target of a morphism over a part with the same nodes, over a factor of its
map of operations, factors through that morphism when this fixes the algebra. -/
theorem exists_hom_of_bijectivePart {k : Type u} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    {C D E : ChainPoint.{u, u + 1} X G} (t : C ⟶ E) (e : D ⟶ E) [IsIso e.map]
    (he : Hecke.IsBijectivePart e.operation) (g : C.operation ⟶ D.operation)
    (hg : t.operation = g ≫ e.operation) :
    ∃ χ : C ⟶ D, χ.operation = g ∧ χ ≫ e = t := by
  let ε : D ⟶ he.back := he.toBack e (𝟙 _) (Category.id_comp _).symm
  obtain ⟨j, ⟨hjo, hjm, hji⟩, -⟩ := ChainPoint.existsUnique_factor ε (𝟙 D) (𝟙 D.operation)
    (@inv _ _ _ _ e.map ‹IsIso e.map›) (Category.comp_id _) (IsIso.hom_inv_id e.map)
  have hfrom : j ≫ e = he.fromBack :=
    eq_of_comp_left ε _ _ ((congrArg (· ≫ e.operation) hjo).trans (Category.id_comp _))
      ((congrArg (· ≫ e.map) hjm).trans (IsIso.inv_hom_id e.map))
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) hji)).trans
        ((Category.id_comp e).trans (he.toBack_comp_fromBack e _ _).symm))
  refine ⟨(he.toBack t g hg : C ⟶ he.back) ≫ j,
    (congrArg (g ≫ ·) hjo).trans (Category.comp_id _), ?_⟩
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hfrom).trans
    (he.toBack_comp_fromBack t g hg))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) {R A : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  {y : testScheme A ⟶ X} (φ : R ⟶ A) (hy : y = testHom φ ≫ x)
  {ρ₀ : FactorisationOperation.{u + 1}} {h₀ : (colour ρ₀).isHecke = true}

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- A map of chains with roots over a map of operations, read from a given chain of the source. -/
theorem exists_hom_of_isMapOver {Y M : RootedChainPoint.{u, u + 1} k H X}
    {C : ChainPoint.{u, u + 1} X (hopfGroup k H)} {σ : FactorisationOperation.{u + 1}}
    (f : C.operation ⟶ σ) (m : Y ⟶ M) (hC : Y.chain = C)
    (hm : IsMapOver (RootedChainPoint.toBase k H X) f m) :
    ∃ (hσ : M.chain.operation = σ) (hA : C.algebra = M.chain.algebra) (g : C ⟶ M.chain),
      g.operation = f ≫ eqToHom hσ.symm ∧ g.map = eqToHom hA ∧
        eqToHom hC ≫ g = RootedChainPoint.Hom.chain m := by
  subst hC
  obtain ⟨_, hσ, hA, e⟩ := hm
  exact ⟨hσ, hA, RootedChainPoint.Hom.chain m,
    (congrArg Prod.fst e).trans (Category.id_comp _), congrArg Prod.snd e, Category.id_comp _⟩

/-- The unit at the image of the point. -/
abbrev imageUnit
    (v : (PuncturedDiscData.functionsFunctor.obj ((offNode h₀).disc fun _ => x) : Type u)ˣ) :
    (PuncturedDiscData.functionsFunctor.obj ((offNode h₀).disc fun _ => y) : Type u)ˣ :=
  Units.map (PuncturedDiscData.functionsFunctor.map
    (offHom h₀ h₀ φ hy)).hom.toRingHom.toMonoidHom v

variable {ρ : FactorisationOperation.{u + 1}} [Subsingleton (Label ρ)]
  [Subsingleton (Label ρ₀)] (hρ : (colour ρ).isHecke = true)
  (v : (PuncturedDiscData.functionsFunctor.obj ((offNode h₀).disc fun _ => x) : Type u)ˣ)

omit [IsAlgClosed k] [CharZero k] [Subsingleton (Label ρ₀)] [Subsingleton (Label ρ)] in
/-- The units of an operation correspond along the change of algebra. -/
theorem map_offUnit_imageUnit :
    Units.map (PuncturedDiscData.functionsFunctor.map
      (offHom hρ hρ φ hy)).hom.toRingHom.toMonoidHom (offUnit hρ v) =
        offUnit hρ (imageUnit φ hy v) := by
  refine Units.ext ?_
  have e : offHom h₀ hρ (𝟙 R) Translations.eq_testHom_id ≫ offHom hρ hρ φ hy =
      offHom h₀ h₀ φ hy ≫ offHom h₀ hρ (𝟙 A) (x := y) Translations.eq_testHom_id :=
    PuncturedDiscData.Hom.ext ((Category.id_comp φ).trans (Category.comp_id φ).symm)
  have h := congrArg (fun f => (PuncturedDiscData.functionsFunctor.map f).hom v.val) e
  simp only [Functor.map_comp] at h
  exact h

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Subsingleton (Label ρ₀)] in
include hy in
/-- **The change of algebra of a translation chain.** -/
theorem exists_translationsBaseHom (l : Fin ρ.src.index.card → (Λ →+ ℤ)) :
    ∃ b : translationsAt P hρ v l ⟶ translationsAt P hρ (imageUnit φ hy v) l,
      b.operation = 𝟙 ρ ∧ b.map = φ :=
  ⟨Translations.loopsChainHom (𝟙 ρ) φ hy _ _ (Translations.comp_cocharacterLoops P
    (map_offUnit_imageUnit φ hy hρ v) fun n => by rw [ChainNode.lift_id]), rfl, rfl⟩

variable {p : ℕ}
  (w : (PuncturedDiscData.functionsFunctor.obj
    ((offNode (isHecke_outputPart p)).disc fun _ => x) : Type u)ˣ)
  {f : ρ ⟶ Hecke.outputPart (stepsOperation p)} {l : Fin ρ.src.index.card → (Λ →+ ℤ)} {c : Λ →+ ℤ}

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  [Subsingleton (Label ρ₀)] [Subsingleton (Label ρ)] in
/-- The loops at the translation point are those below it, up to one factor. -/
theorem exists_pointShift (hc : partCocharacters f l = fun _ => c) :
    ∃ d : Translations.Loop (G := hopfGroup k H) (isHecke_outputPart p) x,
      ∀ n : ChainNode (Hecke.outputPart (stepsOperation p)),
        d * Translations.cocharacterLoops P (fun _ => c) w n.inputs =
          functionsTestHom X (offHom hρ (isHecke_outputPart p) (𝟙 R) Translations.eq_testHom_id) ≫
            Translations.cocharacterLoops P l (offUnit hρ w) (n.lift f).inputs := by
  have h := Translations.exists_shift P hρ (isHecke_outputPart p) w hc Translations.eq_testHom_id
  rw [offUnit_self] at h
  exact h

/-- The map of a translation chain to the translation point of the sum below the output. -/
def toPointHom (hc : partCocharacters f l = fun _ => c) :
    translationsAt P hρ w l ⟶ (translationPoint P w c).1 :=
  Translations.loopsShiftHom f (𝟙 R) Translations.eq_testHom_id _ _ (exists_pointShift P hρ w hc)

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Subsingleton (Label ρ₀)] in
/-- **The translation point goes to the image of a translation chain at the output**, through the
change of algebra. -/
theorem exists_translationPoint_baseChange (hc : partCocharacters f l = fun _ => c)
    {Z : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    (hZ : Z.operation = Hecke.outputPart (stepsOperation p))
    (G : translationsAt P hρ (imageUnit φ hy w) l ⟶ Z)
    (hG : G.operation = f ≫ eqToHom hZ.symm)
    (b : translationsAt P hρ w l ⟶ translationsAt P hρ (imageUnit φ hy w) l)
    (hb : b.operation = 𝟙 ρ) (hb' : b.map = φ) :
    ∃! ν : (translationPoint P w c).1 ⟶ Z, ν.operation = eqToHom hZ.symm ∧ ν.map = φ ≫ G.map ∧
      toPointHom P hρ w hc ≫ ν = b ≫ G :=
  ChainPoint.existsUnique_factor (toPointHom P hρ w hc) (b ≫ G) (eqToHom hZ.symm)
    (φ ≫ G.map) (hG.symm.trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ G.operation) hb.symm)))
    ((Category.id_comp _).trans (congrArg (· ≫ G.map) hb'.symm))

variable {q : ℕ} {j : ρ ⟶ stepsOperation q} {L : Fin (q + 1) → (Λ →+ ℤ)}
  {w' : (PuncturedDiscData.functionsFunctor.obj
    ((offNode (isHecke_outputPart q)).disc fun _ => x) : Type u)ˣ}

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Subsingleton (Label ρ₀)] in
/-- **Translation chains of the sums go to the images in between**, compatibly with the maps at
the output. -/
theorem exists_translationChain_baseChange (hj : partCocharacters j l = L)
    (hL : ∑ a, L a = c)
    (hc : partCocharacters (j ≫ Hecke.toOutputPart (stepsOperation q)) l = fun _ => c)
    {B Z : ChainPoint.{u, u + 1} X (hopfGroup k H)} (hB : B.operation = stepsOperation q)
    (hZ : Z.operation = Hecke.outputPart (stepsOperation q))
    (G : translationsAt P hρ (imageUnit φ hy w') l ⟶ B) (hG : G.operation = j ≫ eqToHom hB.symm)
    (t : B ⟶ Z)
    (ht : t.operation = eqToHom hB ≫ Hecke.toOutputPart (stepsOperation q) ≫ eqToHom hZ.symm)
    (b : translationsAt P hρ w' l ⟶ translationsAt P hρ (imageUnit φ hy w') l)
    (hb : b.operation = 𝟙 ρ) (hb' : b.map = φ)
    (ν : (translationPoint P w' c).1 ⟶ Z) (hν₀ : ν.operation = eqToHom hZ.symm)
    (hν : toPointHom P hρ w' hc ≫ ν = b ≫ G ≫ t) :
    ∃ ψ : (translationChain P w' L).1 ⟶ B, ψ.operation = eqToHom hB.symm ∧ ψ.map = φ ≫ G.map ∧
      translationHom P w' L hL ≫ ν = ψ ≫ t := by
  let m : translationsAt P hρ w' l ⟶ (translationChain P w' L).1 :=
    translationsHom P hρ (isHecke_stepsOperation q) w' j hj
  obtain ⟨ψ, ⟨ho, hm, hψ⟩, -⟩ := ChainPoint.existsUnique_factor m (b ≫ G) (eqToHom hB.symm)
    (φ ≫ G.map) (hG.symm.trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ G.operation) hb.symm)))
    ((Category.id_comp _).trans (congrArg (· ≫ G.map) hb'.symm))
  refine ⟨ψ, ho, hm, ?_⟩
  have hm' : m ≫ translationHom P w' L hL = toPointHom P hρ w' hc :=
    Translations.loopsShiftHom_comp j (Hecke.toOutputPart (stepsOperation q))
      Translations.eq_testHom_id _ _ _ (Translations.exists_shift P hρ (isHecke_stepsOperation q)
        w' hj Translations.eq_testHom_id)
      ⟨1, fun n => (one_mul _).trans (Translations.comp_cocharacterLoops P
        (Translations.map_stepsUnit w') (fun n => hL ▸ Translations.stepsSum_lift L n) n)⟩
      (exists_pointShift P hρ w' hc) (lift_comp_inputs j _)
  have hop : (translationHom P w' L hL ≫ ν).operation = (ψ ≫ t).operation := by
    change Hecke.toOutputPart (stepsOperation q) ≫ ν.operation = ψ.operation ≫ t.operation
    have key : ∀ {a b c d : FactorisationOperation.{u + 1}} (e : b = a) (e₀ : c = d) (g : a ⟶ c),
        g ≫ eqToHom e₀ = eqToHom e.symm ≫ eqToHom e ≫ g ≫ eqToHom e₀ := by
      rintro _ _ _ _ rfl rfl g
      simp
    exact (congrArg (_ ≫ ·) hν₀).trans ((key hB hZ.symm _).trans
      (congrArg₂ (· ≫ ·) ho.symm ht.symm))
  have hmap : (translationHom P w' L hL ≫ ν).map = (ψ ≫ t).map := by
    have h₁ : ν.map = φ ≫ G.map ≫ t.map :=
      (Category.id_comp _).symm.trans ((congrArg ChainPoint.Hom.map hν).trans
        (congrArg (· ≫ G.map ≫ t.map) hb'))
    exact (Category.id_comp _).trans (h₁.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ t.map) hm.symm)))
  have e : m ≫ translationHom P w' L hL ≫ ν = m ≫ ψ ≫ t := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ ν) hm').trans (hν.trans ?_)
    refine (Category.assoc b G t).symm.trans ((congrArg (· ≫ t) hψ.symm).trans ?_)
    exact Category.assoc _ _ _
  exact eq_of_comp_left m _ _ hop hmap e

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Subsingleton (Label ρ₀)]
  [Subsingleton (Label ρ)] in
/-- **Restrictions of a translation chain with roots**, read at the smaller algebra: the
translation point goes to the restriction at the output and, whatever regrouping lies in between,
the translation chain of the sums goes to the restriction there, compatibly. -/
theorem exists_translationRestrictions {l : Fin (p + 1) → (Λ →+ ℤ)} (hlc : ∑ a, l a = c)
    {Y Z : RootedChainPoint.{u, u + 1} k H X}
    (hY : Y.chain = translationsAt P (isHecke_stepsOperation p) (imageUnit φ hy w) l)
    (mz : Y ⟶ Z)
    (hmz : IsMapOver (RootedChainPoint.toBase k H X) (Hecke.toOutputPart (stepsOperation p)) mz) :
    ∃ (hZ : Z.chain.operation = Hecke.outputPart (stepsOperation p)) (hA : A = Z.chain.algebra)
      (ν : (translationPoint P w c).1 ⟶ Z.chain),
      ν.operation = eqToHom hZ.symm ∧ ν.map = φ ≫ eqToHom hA ∧
      ∀ {q : ℕ} (j : Fin (p + 1) →o Fin (q + 1)) (hj : Function.Surjective j)
        (B : RootedChainPoint.{u, u + 1} k H X) (m : Y ⟶ B) (n : B ⟶ Z),
        IsMapOver (RootedChainPoint.toBase k H X) (regroup j hj) m →
        IsMapOver (RootedChainPoint.toBase k H X) (Hecke.toOutputPart (stepsOperation q)) n →
        m ≫ n = mz → ∀ L, partCocharacters (regroup j hj) l = L → ∀ (hL : ∑ a, L a = c),
          ∃ (hB : B.chain.operation = stepsOperation q) (hA' : A = B.chain.algebra)
            (ψ : (translationChain (p := q) P w L).1 ⟶ B.chain),
            ψ.operation = eqToHom hB.symm ∧ ψ.map = φ ≫ eqToHom hA' ∧
              translationHom (p := q) P w L hL ≫ ν =
                ψ ≫ RootedChainPoint.Hom.chain n := by
  obtain ⟨hZ, hA, G, hG, hGm, hGc⟩ := exists_hom_of_isMapOver
    (C := translationsAt P (isHecke_stepsOperation p) (imageUnit φ hy w) l)
    (Hecke.toOutputPart (stepsOperation p)) mz hY hmz
  obtain ⟨b, hb, hb'⟩ := exists_translationsBaseHom P φ hy (isHecke_stepsOperation p) w l
  have hc : partCocharacters (Hecke.toOutputPart (stepsOperation p)) l = fun _ => c :=
    hlc ▸ partCocharacters_toOutputPart l
  obtain ⟨ν, ⟨hνo, hνm, hν⟩, -⟩ :=
    exists_translationPoint_baseChange P φ hy (isHecke_stepsOperation p) w hc hZ G hG b hb hb'
  refine ⟨hZ, hA, ν, hνo, hνm.trans (congrArg (φ ≫ ·) hGm), ?_⟩
  intro q j hj B m n hm hn hmn L hjL hL
  obtain ⟨hB, hA', G', hG', hGm', hGc'⟩ := exists_hom_of_isMapOver
    (C := translationsAt P (isHecke_stepsOperation p) (imageUnit φ hy w) l) (regroup j hj) m hY hm
  obtain ⟨_, hZ', _, e⟩ := hn
  have hno : (RootedChainPoint.Hom.chain n).operation =
      eqToHom hB ≫ Hecke.toOutputPart (stepsOperation q) ≫ eqToHom hZ.symm :=
    congrArg Prod.fst e
  have hG'' : G' ≫ RootedChainPoint.Hom.chain n = G := by
    refine (cancel_epi (eqToHom hY)).1 ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ RootedChainPoint.Hom.chain n) hGc').trans ?_
    exact (congrArg RootedChainPoint.Hom.chain hmn).trans hGc.symm
  have hcj : partCocharacters (regroup j hj ≫ Hecke.toOutputPart (stepsOperation q)) l =
      fun _ => c := (congrArg (partCocharacters · l) (regroup_toOutputPart j hj)).trans hc
  have hpoint : toPointHom P (isHecke_stepsOperation p) w (p := q) hcj ≫ ν =
      b ≫ G' ≫ RootedChainPoint.Hom.chain n := by
    rw [hG'']
    refine Eq.trans (congrArg (· ≫ ν) ?_) hν
    congr 1
    exact regroup_toOutputPart j hj
  obtain ⟨ψ, hψo, hψm, hψ⟩ := exists_translationChain_baseChange P φ hy (isHecke_stepsOperation p)
    hjL hL hcj hB hZ G' hG' (RootedChainPoint.Hom.chain n) hno b hb hb' ν hνo hpoint
  exact ⟨hB, hA', ψ, hψo, hψm.trans (congrArg (φ ≫ ·) hGm'), hψ⟩

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Subsingleton (Label ρ₀)] in
/-- **Restrictions through a lift along a part with the same nodes**: if a chain with roots over
such a part lies under a restriction of a translation chain with roots, and maps onwards to steps
and their output, then the translation point and the translation chain of the sums go there,
compatibly. -/
theorem exists_translationRestrictions_backPart {σ τ : FactorisationOperation.{u + 1}}
    [Subsingleton (Label σ)] [Subsingleton (Label τ)] (hσ : (colour σ).isHecke = true)
    (hτ : (colour τ).isHecke = true) {g : ρ ⟶ τ} {o : σ ⟶ τ} (ho : Hecke.IsBijectivePart o)
    {l' : Fin σ.src.index.card → (Λ →+ ℤ)} (hl' : partCocharacters o l' = partCocharacters g l)
    {j : σ ⟶ stepsOperation p} {L : Fin (p + 1) → (Λ →+ ℤ)} (hjL : partCocharacters j l' = L)
    (hL : ∑ a, L a = c)
    (hjc : partCocharacters (j ≫ Hecke.toOutputPart (stepsOperation p)) l' = fun _ => c)
    {Y B S C Z : RootedChainPoint.{u, u + 1} k H X}
    (hY : Y.chain = translationsAt P hρ (imageUnit φ hy w) l) {r : Y ⟶ B} {e : S ⟶ B} {m : S ⟶ C}
    (n : C ⟶ Z) (hr : IsMapOver (RootedChainPoint.toBase k H X) g r)
    (he : IsMapOver (RootedChainPoint.toBase k H X) o e)
    (hm : IsMapOver (RootedChainPoint.toBase k H X) j m)
    (hn : IsMapOver (RootedChainPoint.toBase k H X) (Hecke.toOutputPart (stepsOperation p)) n) :
    ∃ (hC : C.chain.operation = stepsOperation p)
      (hZ : Z.chain.operation = Hecke.outputPart (stepsOperation p))
      (hA : A = C.chain.algebra) (hA' : A = Z.chain.algebra)
      (ψ : (translationChain P w L).1 ⟶ C.chain) (ν : (translationPoint P w c).1 ⟶ Z.chain),
      ψ.operation = eqToHom hC.symm ∧ ψ.map = φ ≫ eqToHom hA ∧ ν.operation = eqToHom hZ.symm ∧
        ν.map = φ ≫ eqToHom hA' ∧
          translationHom P w L hL ≫ ν = ψ ≫ RootedChainPoint.Hom.chain n := by
  obtain ⟨hB, hAB, G, hGo, hGm, -⟩ :=
    exists_hom_of_isMapOver (C := translationsAt P hρ (imageUnit φ hy w) l) g r hY hr
  have hAB' : A = B.chain.algebra := hAB
  obtain ⟨t₀, ⟨ht₀o, ht₀m, -⟩, -⟩ := ChainPoint.existsUnique_factor
    (translationsHom P hρ hτ (imageUnit φ hy w) g rfl) G (eqToHom hB.symm) (eqToHom hAB')
    (hGo.symm) ((Category.id_comp _).trans hGm.symm)
  obtain ⟨hS, hB', hSB, he'⟩ := he
  obtain ⟨hS', hC, hSC, hm'⟩ := hm
  obtain ⟨hC', hZ, hCZ, hn'⟩ := hn
  let e₀ := RootedChainPoint.Hom.chain e
  have heo : e₀.operation = eqToHom hS ≫ o ≫ eqToHom hB.symm := congrArg Prod.fst he'
  have hem : IsIso e₀.map := by
    rw [show e₀.map = eqToHom hSB from congrArg Prod.snd he']
    exact ⟨eqToHom hSB.symm, eqToHom_trans _ _, eqToHom_trans _ _⟩
  have hbij : ∀ {a b a' b' : FactorisationOperation.{u + 1}} (x : a = a') (y : b' = b)
      (f : a' ⟶ b'), Hecke.IsBijectivePart f →
        Hecke.IsBijectivePart (eqToHom x ≫ f ≫ eqToHom y) := by
    rintro _ _ _ _ rfl rfl f hf
    simpa using hf
  let t : translationsAt P hσ (imageUnit φ hy w) l' ⟶ B.chain :=
    translationsHom P hσ hτ (imageUnit φ hy w) o hl' ≫ t₀
  have key₁ : ∀ {a b c d : FactorisationOperation.{u + 1}} (h : b = a) (h' : c = d) (f : a ⟶ c),
      f ≫ eqToHom h' = eqToHom h.symm ≫ eqToHom h ≫ f ≫ eqToHom h' := by
    rintro a b c d rfl rfl f
    simp
  have key₂ : ∀ {a b c d e : FactorisationOperation.{u + 1}} (g : a ⟶ b) (h : b = c) (f : b ⟶ d)
      (h' : d = e), (g ≫ eqToHom h) ≫ eqToHom h.symm ≫ f ≫ eqToHom h' = (g ≫ f) ≫ eqToHom h' := by
    rintro a b c d e g rfl f rfl
    simp
  obtain ⟨χ, hχo, hχ⟩ := exists_hom_of_bijectivePart t e₀ (heo ▸ hbij hS hB.symm o ho)
    (eqToHom hS.symm) ((congrArg (o ≫ ·) ht₀o).trans
      ((key₁ hS hB.symm o).trans (congrArg (eqToHom hS.symm ≫ ·) heo.symm)))
  have hχm : @Eq (A ⟶ B.chain.algebra) (χ.map ≫ e₀.map) (eqToHom hAB') :=
    (congrArg ChainPoint.Hom.map hχ).trans ((Category.id_comp _).trans ht₀m)
  let G' : translationsAt P hσ (imageUnit φ hy w) l' ⟶ C.chain :=
    χ ≫ RootedChainPoint.Hom.chain m
  have hA : A = C.chain.algebra := hAB'.trans (hSB.symm.trans hSC)
  have key : ∀ {a b c d : CommAlgCat.{u} k} (x : a ⟶ b) (hbd : b = d) (hbc : b = c) (had : a = d),
      x ≫ eqToHom hbd = eqToHom had →
        x ≫ eqToHom hbc = eqToHom (had.trans (hbd.symm.trans hbc)) := by
    rintro a b c d x rfl rfl had h
    simpa using h
  have hG'm : G'.map = eqToHom hA :=
    (congrArg (χ.map ≫ ·) (congrArg Prod.snd hm')).trans (key χ.map hSB hSC hAB'
      ((congrArg (χ.map ≫ ·) (congrArg Prod.snd he').symm).trans hχm))
  have hG'o : G'.operation = j ≫ eqToHom hC.symm :=
    (congrArg₂ (· ≫ ·) hχo (congrArg Prod.fst hm')).trans (key₁ hS hC.symm j).symm
  obtain ⟨b, hb, hb'⟩ := exists_translationsBaseHom P φ hy hσ w l'
  have hno : (RootedChainPoint.Hom.chain n).operation =
      eqToHom hC ≫ Hecke.toOutputPart (stepsOperation p) ≫ eqToHom hZ.symm :=
    congrArg Prod.fst hn'
  let G₀ : translationsAt P hσ (imageUnit φ hy w) l' ⟶ Z.chain :=
    G' ≫ RootedChainPoint.Hom.chain n
  have hG₀o : G₀.operation =
      (j ≫ Hecke.toOutputPart (stepsOperation p)) ≫ eqToHom hZ.symm :=
    (congrArg₂ (· ≫ ·) hG'o hno).trans
      (key₂ j hC.symm (Hecke.toOutputPart (stepsOperation p)) hZ.symm)
  obtain ⟨ν, ⟨hνo, hνm, hν⟩, -⟩ :=
    exists_translationPoint_baseChange P φ hy hσ w hjc hZ G₀ hG₀o b hb hb'
  obtain ⟨ψ, hψo, hψm, hψ⟩ := exists_translationChain_baseChange P φ hy hσ hjL hL hjc hC
    hZ G' hG'o (RootedChainPoint.Hom.chain n) hno b hb hb' ν hνo hν
  refine ⟨hC, hZ, hA, hA.trans hCZ, ψ, ν, hψo, hψm.trans (congrArg (φ ≫ ·) hG'm), hνo,
    hνm.trans (congrArg (φ ≫ ·) ?_), hψ⟩
  exact (congrArg₂ (· ≫ ·) hG'm (congrArg Prod.snd hn')).trans (eqToHom_trans hA hCZ)

end LanglandsTheory.UnitAssociative

end
