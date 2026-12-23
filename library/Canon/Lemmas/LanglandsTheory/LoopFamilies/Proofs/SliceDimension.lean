import Canon.Lemmas.Hopf.UnipotentPoints
import Canon.Lemmas.LanglandsTheory.LoopFamilies.StepTransfer
import Canon.Lemmas.LanglandsTheory.Translations.Proofs.StepSlice

/-!
# Semismallness of the chains of two steps over a point of their whole

Let a family of two steps over a point `v` of the whole have its rational specialisations over one
rational point of `v`, pairwise non-isomorphic there, with steps of positions `a` and `c`.  Its
dimension is at most half of `⟨2ρ, a + c - ν⟩` for `ν` the position of the whole at that point.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 5.1.4.

## Main definitions

* `LanglandsTheory.LoopFamilies.firstStepNode`: the cut after the first of two steps.

## Main results

* `LanglandsTheory.LoopFamilies.exists_ringKrullDim_le_of_stepSlice`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral FactorisationOperation
open LanglandsTheory.Hecke LanglandsTheory.Translations LanglandsTheory.ChainMoves
open SatakeTheory.PointFibre
open scoped MonObj PowerSeries LaurentSeries

namespace LanglandsTheory.LoopFamilies

/-- The cut after the first of two steps. -/
@[reducible] def firstStepNode : ChainNode (stepsOperation.{u} 1) where
  support := Set.univ
  punctured := ∅
  inputs := ({0} : Set (Fin 2))
  isHecke := rfl
  punctured_subset := Set.empty_subset _
  inputs_subset a _ := heckeInputs_stepsOperation 1 ▸ Set.mem_univ a
  mem_of_precedes a b := by
    rintro ⟨j, -, -, h⟩ (rfl : b = (0 : Fin 2))
    exact absurd h (Fin.not_lt_zero _)

/-- Two steps have three cuts. -/
theorem cuts_stepsOperation (c : ChainNode (stepsOperation.{u} 1)) :
    aroundAll c ∅ = aroundAll (ChainPoint.startNode (isHecke_stepsOperation 1)) ∅ ∨
      aroundAll c ∅ = aroundAll firstStepNode ∅ ∨
        aroundAll c ∅ = aroundAll (ChainPoint.endNode (isHecke_stepsOperation 1)) ∅ := by
  have h : ∀ U : Set (Fin 2), ((1 : Fin 2) ∈ U → (0 : Fin 2) ∈ U) →
      U = ∅ ∨ U = {0} ∨ U = Set.univ := fun U hU => by
    by_cases h₁ : (1 : Fin 2) ∈ U
    · exact Or.inr (Or.inr (Set.eq_univ_of_forall fun a => by
        fin_cases a <;> first | exact hU h₁ | exact h₁))
    · by_cases h₀ : (0 : Fin 2) ∈ U
      · refine Or.inr (Or.inl (Set.eq_singleton_iff_unique_mem.2 ⟨h₀, fun a ha => ?_⟩))
        fin_cases a <;> first | rfl | exact absurd ha h₁
      · refine Or.inl (Set.eq_empty_of_forall_notMem fun a ha => ?_)
        fin_cases a <;> first | exact h₀ ha | exact h₁ ha
  rcases h c.inputs fun h₁ => c.mem_of_precedes _ _
    (precedes_stepsOperation (p := 1) (show (0 : Fin 2) < 1 from Nat.one_pos)) h₁ with hc | hc | hc
  · exact Or.inl (ChainNode.ext rfl rfl hc)
  · exact Or.inr (Or.inl (ChainNode.ext rfl rfl hc))
  · exact Or.inr (Or.inr (ChainNode.ext rfl rfl (hc.trans (heckeInputs_stepsOperation 1).symm)))

/-- The first and last cuts and the node with all labels punctured of the part at the output lift
to those of the operation. -/
theorem lift_toOutputPart {ρ σ σ' : FactorisationOperation.{u + 1}} {o : σ ⟶ σ'} (e : ρ = σ)
    (e' : outputPart ρ = σ') (ho : o = eqToHom e.symm ≫ toOutputPart ρ ≫ eqToHom e')
    (h : (colour ρ).isHecke = true) (h' : (colour (outputPart ρ)).isHecke = true)
    (hσ : (colour σ).isHecke = true) (hσ' : (colour σ').isHecke = true) :
    Function.Surjective (labelMap o) ∧
      (aroundAll (nodeAt e' (ChainPoint.startNode h')) ∅).lift o =
        aroundAll (nodeAt e (ChainPoint.startNode h)) ∅ ∧
      (aroundAll (nodeAt e' (ChainPoint.endNode h')) ∅).lift o =
        aroundAll (nodeAt e (ChainPoint.endNode h)) ∅ ∧
      (topNode hσ').lift o = topNode hσ := by
  subst e e'
  obtain rfl : o = toOutputPart ρ :=
    ho.trans ((Category.id_comp _).trans (Category.comp_id _))
  have hl : Function.Surjective (labelMap (toOutputPart ρ)) := fun i =>
    ⟨i, labelMap_toOutputPart ρ i⟩
  exact ⟨hl, lift_startNode (inputsBelow_toOutputPart ρ) hl h',
    lift_endNode (inputsBelow_toOutputPart ρ) hl h',
    lift_topNode_of_below (inputsBelow_toOutputPart ρ) hl hσ hσ'⟩

section Morphisms

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A B : ChainPoint.{u, u + 1} X G}

/-- Lifts compose. -/
theorem le_lift_comp {D : ChainPoint.{u, u + 1} X G} (f : ChainPoint.Hom A B)
    (g : ChainPoint.Hom B D) {a : ChainNode A.operation} {a' : ChainNode B.operation}
    {a'' : ChainNode D.operation} (h : a ≤ a'.lift f.operation) (h' : a' ≤ a''.lift g.operation) :
    a ≤ a''.lift (f.comp g).operation :=
  (h.trans (ChainNode.lift_monotone f.operation h')).trans
    (ChainNode.lift_comp_le f.operation g.operation a'').2

/-- Equal morphisms have equal images. -/
theorem imageSection_congr {f g : ChainPoint.Hom A B} (e : f = g) {n : ChainNode A.operation}
    {m : ChainNode B.operation} (h : n ≤ m.lift f.operation) (h' : n ≤ m.lift g.operation)
    (s : Disc A n ⟶ (A.torsor n).tot) (hs : s ≫ (A.torsor n).proj = 𝟙 _) :
    imageSection f h s hs = imageSection g h' s hs := by
  subst e
  rfl

/-- **Images round two squares**: two maps after `χ` agree on a section when, read through `π`,
they come from maps that agree on its preimage. -/
theorem imageSection_squares {V C T T' Y : ChainPoint.{u, u + 1} X G} {χ : ChainPoint.Hom V T}
    {π : ChainPoint.Hom C T} {τ τ' : ChainPoint.Hom T T'} {Φ Φ' : ChainPoint.Hom C Y}
    {π' : ChainPoint.Hom Y T'} (e : π.comp τ = Φ.comp π') (e' : π.comp τ' = Φ'.comp π')
    {n : ChainNode V.operation} {c : ChainNode C.operation} {m : ChainNode T.operation}
    {m' : ChainNode T'.operation} {d : ChainNode Y.operation} (hn : n ≤ m.lift χ.operation)
    (hc : c ≤ m.lift π.operation) (hm : m ≤ m'.lift τ.operation) (hm' : m ≤ m'.lift τ'.operation)
    (hd : c ≤ d.lift Φ.operation) (hd' : c ≤ d.lift Φ'.operation) (hπ : d ≤ m'.lift π'.operation)
    {s₀ : Disc V n ⟶ (V.torsor n).tot} {hs₀ : s₀ ≫ (V.torsor n).proj = 𝟙 _}
    {s : Disc C c ⟶ (C.torsor c).tot} {hs : s ≫ (C.torsor c).proj = 𝟙 _}
    (hsec : imageSection χ hn s₀ hs₀ = imageSection π hc s hs)
    (himg : imageSection Φ hd s hs = imageSection Φ' hd' s hs)
    (h₁ : n ≤ m'.lift (χ.comp τ).operation) (h₂ : n ≤ m'.lift (χ.comp τ').operation) :
    imageSection (χ.comp τ) h₁ s₀ hs₀ = imageSection (χ.comp τ') h₂ s₀ hs₀ := by
  rw [← imageSection_comp χ (h := hn) τ hm h₁, ← imageSection_comp χ (h := hn) τ' hm' h₂]
  simp only [hsec]
  rw [imageSection_comp π (h := hc) τ hm (le_lift_comp π τ hc hm), imageSection_comp π (h := hc) τ' hm' (le_lift_comp π τ' hc hm'),
    imageSection_congr e _ (le_lift_comp Φ π' hd hπ), imageSection_congr e' _ (le_lift_comp Φ' π' hd' hπ),
    ← imageSection_comp Φ (h := hd) π' hπ, ← imageSection_comp Φ' (h := hd') π' hπ]
  simp only [himg]

end Morphisms

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  (hG : IsReductive k H)

omit [CharZero k] in
/-- Maps into a reduced algebra of finite type are determined at the rational points. -/
theorem hom_eq_of_points {R B : CommAlgCat.{u} k} [Algebra.FiniteType k B]
    [_root_.IsReduced (B : Type u)] {f g : R ⟶ B}
    (h : ∀ z : B ⟶ CommAlgCat.of k k, f ≫ z = g ≫ z) : f = g :=
  CommAlgCat.hom_ext (AlgHom.ext fun r => sub_eq_zero.1
    (HopfPoint.isNilpotent_of_forall_algHom_eq_zero (k := k) k fun φ => (map_sub φ _ _).trans
      (sub_eq_zero.2 (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (h (CommAlgCat.ofHom φ))) r))
      ).eq_zero)

omit [CharZero k] [IsAlgClosed k] in
/-- Lifts of a map, read at the algebra named. -/
theorem map_comp_eqToHom {A B B' : CommAlgCat.{u} k} {m : A ⟶ B} {w : A ⟶ B'} {h₁ : A = A}
    {h₂ : B' = B} (h : m = eqToHom h₁ ≫ w ≫ eqToHom h₂) (h₃ : B = B') :
    m ≫ eqToHom h₃ = w := by
  subst h₂
  simp [h]

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- Coefficients changed by an identity. -/
theorem pointsMap_of_eq_id {A : CommAlgCat.{u} k} {f : A ⟶ A} (h : f = 𝟙 A)
    (g : LoopGroup k H (A : Type u)) :
    pointsMap k H (LaurentSeries.mapCoeffAlgHom f.hom) g = g := by
  rw [h, show CommAlgCat.Hom.hom (𝟙 A) = AlgHom.id k _ from rfl, LaurentSeries.mapCoeffAlgHom_id]
  rfl

omit [CharZero k] [IsAlgClosed k] in
/-- Maps out of an algebra isomorphic to the field agree. -/
theorem hom_eq_of_ground {R S : CommAlgCat.{u} k} (e : R ≅ CommAlgCat.of k k) (f g : R ⟶ S) :
    f = g :=
  (cancel_epi e.inv).1 (CommAlgCat.hom_ext (Subsingleton.elim _ _))

/-- The whole of a chain of two steps. -/
abbrev wholeOf (a : ChainFibre k H X (stepsOperation 1)) :
    ChainFibre k H X (outputPart (stepsOperation 1)) :=
  transportObj (chainBase k H X) chainBase_exists_lift (toOutputPart (stepsOperation 1)) a

/-- The morphism to it. -/
abbrev toWhole (a : ChainFibre k H X (stepsOperation 1)) : ChainPoint.Hom a.1 (wholeOf a).1 :=
  transportHom (chainBase k H X) chainBase_exists_lift (toOutputPart (stepsOperation 1)) a

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- It lies over the map to the output and the identity. -/
theorem toWhole_map (a : ChainFibre k H X (stepsOperation 1)) :
    (toWhole a).operation =
        eqToHom a.2 ≫ toOutputPart (stepsOperation 1) ≫ eqToHom (wholeOf a).2.symm ∧
      (toWhole a).map = eqToHom (transportObj_snd (chainBase k H X) chainBase_exists_lift
        (toOutputPart (stepsOperation 1)) a) :=
  have h := map_transportHom (chainBase k H X) chainBase_exists_lift
    (toOutputPart (stepsOperation 1)) a
  ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- Cuts lift along morphisms over one operation. -/
theorem lift_fibreHom {ρ : FactorisationOperation.{u + 1}} {a b : ChainFibre k H X ρ} (f : a ⟶ b)
    (c : ChainNode ρ) :
    (aroundAll (nodeAt b.2.symm c) ∅).lift (f.1 : ChainPoint.Hom a.1 b.1).operation =
      aroundAll (nodeAt a.2.symm c) ∅ := by
  rw [← nodeAt_nodeAt a.2.symm (a.2.trans b.2.symm) b.2.symm]
  exact lift_nodeAt _ (fiber_map_fst (chainBase k H X) f) _

variable {v : ChainFibre k H X (outputPart (stepsOperation 1))}

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- **Two specialisations agreeing on a section are related in the slice.** -/
theorem exists_sliceHom {b y y' : (stepSlice 1 v).obj} (φ : b ⟶ y) (φ' : b ⟶ y')
    (χ' : ChainPoint.Hom y.1.1 y'.1.1) (hop : χ'.operation = eqToHom (y.1.2.trans y'.1.2.symm))
    {V : ChainFibre k H X (outputPart (stepsOperation 1))} (e₀ : V.1.algebra ≅ CommAlgCat.of k k)
    {g : v ⟶ V} {χ : V ⟶ wholeOf b.1} (hgχ : g ≫ χ = b.2)
    (hn : aroundAll (nodeAt V.2.symm (ChainPoint.startNode (isHecke_outputPart 1))) ∅ ≤
      (aroundAll (nodeAt (wholeOf b.1).2.symm (ChainPoint.startNode (isHecke_outputPart 1))) ∅).lift
        (χ.1 : ChainPoint.Hom _ _).operation)
    {c : ChainNode b.1.1.operation}
    (hc : c ≤ (aroundAll (nodeAt (wholeOf b.1).2.symm
      (ChainPoint.startNode (isHecke_outputPart 1))) ∅).lift (toWhole b.1).operation)
    {d : ChainNode y'.1.1.operation}
    (hdd : d = nodeAt y'.1.2.symm (ChainPoint.startNode (isHecke_stepsOperation 1)))
    (hd : c ≤ (aroundAll d ∅).lift (ChainPoint.Hom.comp φ.1.1 χ').operation)
    (hd' : c ≤ (aroundAll d ∅).lift (φ'.1.1 : ChainPoint.Hom _ _).operation)
    {s₀ : Disc V.1 _ ⟶ (V.1.torsor _).tot} {hs₀ : s₀ ≫ (V.1.torsor _).proj = 𝟙 _}
    {s : Disc b.1.1 c ⟶ (b.1.1.torsor c).tot} {hs : s ≫ (b.1.1.torsor c).proj = 𝟙 _}
    (hsec : imageSection χ.1 hn s₀ hs₀ = imageSection (toWhole b.1) hc s hs)
    (himg : imageSection (ChainPoint.Hom.comp φ.1.1 χ') hd s hs =
      imageSection φ'.1.1 hd' s hs) :
    ∃ ψ : y ⟶ y', ψ.1.1 = χ' := by
  subst hdd
  let T := operationTransport (chainBase k H X) chainBase_exists_lift
    chainBase_existsUnique_factor (toOutputPart (stepsOperation 1))
  let η₀ : y.1 ⟶ y'.1 := ⟨χ', IsHomLift.of_fac' _ _ _ y.1.2 y'.1.2
    (hop.trans (((congrArg _ (Category.id_comp _)).trans (eqToHom_trans _ _)).symm))⟩
  refine ⟨CategoryOfElements.homMk y y' η₀ (?_ : y.2 ≫ T.map η₀ = y'.2), rfl⟩
  refine (((congrArg (· ≫ T.map η₀) φ.2.symm).trans
    (congrArg (fun m => (m ≫ T.map φ.1) ≫ T.map η₀) hgχ.symm)).trans ?_).trans
      ((congrArg (· ≫ T.map φ'.1) hgχ).trans φ'.2)
  refine ((Category.assoc _ _ _).trans (Category.assoc g χ _)).trans
    ((congrArg (g ≫ ·) (Functor.Fiber.hom_ext ?_)).trans (Category.assoc g χ _).symm)
  have nat : ∀ {a a' : ChainFibre k H X (stepsOperation 1)} (ψ : a ⟶ a'),
      ChainPoint.Hom.comp (toWhole a) (T.map ψ).1 = ChainPoint.Hom.comp ψ.1 (toWhole a') :=
    fun ψ => (existsUnique_transportMap (chainBase k H X) chainBase_exists_lift
      chainBase_existsUnique_factor (toOutputPart (stepsOperation 1)) ψ).choose_spec.1.2
  have sq : ChainPoint.Hom.comp (toWhole b.1) (T.map φ.1 ≫ T.map η₀).1 =
      ChainPoint.Hom.comp (ChainPoint.Hom.comp φ.1.1 χ') (toWhole y'.1) := by
    rw [← Functor.map_comp]
    exact nat (φ.1 ≫ η₀)
  obtain ⟨-, hstart, -, -⟩ := lift_toOutputPart y'.1.2.symm (wholeOf y'.1).2.symm
    (toWhole_map y'.1).1 (isHecke_stepsOperation 1) (isHecke_outputPart 1)
    (isHecke_of_eq y'.1.2 (isHecke_stepsOperation 1)) (isHecke_of_eq (wholeOf y'.1).2 (isHecke_outputPart 1))
  refine chainHom_eq_of_imageSection
    ((fiber_map_fst (chainBase k H X) (χ ≫ T.map φ.1 ≫ T.map η₀)).trans
      (fiber_map_fst (chainBase k H X) (χ ≫ T.map φ'.1)).symm)
    (hom_eq_of_ground e₀ _ _) (isHecke_of_eq (wholeOf y'.1).2 (isHecke_outputPart 1))
    (lift_fibreHom (χ ≫ T.map φ'.1) (ChainPoint.startNode (isHecke_outputPart 1)))
    (lift_fibreHom (χ ≫ T.map φ.1 ≫ T.map η₀) _).ge (s := s₀) (hs := hs₀) ?_
  exact imageSection_squares (τ := (T.map φ.1 ≫ T.map η₀).1) (τ' := (T.map φ'.1).1) sq (nat φ'.1)
    hn hc (lift_fibreHom (T.map φ.1 ≫ T.map η₀) _).ge (lift_fibreHom (T.map φ'.1) _).ge hd hd'
    hstart.ge hsec himg _ _

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- Moves between equal sections. -/
theorem isMove_congr {C : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    {n m N : ChainNode C.operation} {hn : n ≤ N} {hm : m ≤ N}
    {s s' : Disc C n ⟶ (C.torsor n).tot} {hs : s ≫ (C.torsor n).proj = 𝟙 _}
    {hs' : s' ≫ (C.torsor n).proj = 𝟙 _} {t t' : Disc C m ⟶ (C.torsor m).tot}
    {hτ : t ≫ (C.torsor m).proj = 𝟙 _} {hτ' : t' ≫ (C.torsor m).proj = 𝟙 _}
    {b : Disc C N ⟶ hopfGroup k H} (e : s = s') (e' : t = t') (h : IsMove hn hm hs hτ b) :
    IsMove hn hm hs' hτ' b := by
  subst e e'
  exact h

include hG in
/-- **Semismallness over a point of the whole.** -/
theorem exists_ringKrullDim_le_of_stepSlice (v : ChainFibre k H X (outputPart (stepsOperation 1)))
    (hv : ∀ i, v.1.points i = constantPoint x (v.1.algebra : Type u))
    (b : (stepSlice 1 v).obj) [Algebra.FiniteType k b.1.1.algebra]
    [_root_.IsReduced (b.1.1.algebra : Type u)] [Nontrivial b.1.1.algebra]
    (u : v.1.algebra ⟶ CommAlgCat.of k k)
    (hu : ∀ z : b.1.1.algebra ⟶ CommAlgCat.of k k,
      sliceParam (chainBase k H X) chainBase_exists_lift chainBase_existsUnique_factor
        (toOutputPart (stepsOperation 1)) v b ≫ z = u)
    {a c ν : Λ →+ ℤ} (ha : P.IsDominant a) (hc : P.IsDominant c) (hν : P.IsDominant ν)
    (hwhole : ∀ (V : ChainFibre k H X (outputPart (stepsOperation 1))) (g : v ⟶ V)
      (hV : ∀ i, V.1.points i = constantPoint x (V.1.algebra : Type u))
      (e : V.1.algebra ≅ CommAlgCat.of k k), g.1.map ≫ e.hom = u →
        HasStepPosition ht P hV e
          (nodeAt V.2.symm (ChainPoint.startNode (isHecke_outputPart 1)))
          (nodeAt V.2.symm (ChainPoint.endNode (isHecke_outputPart 1))) ν)
    (hsteps : ∀ (y : (stepSlice 1 v).obj) (_ : b ⟶ y)
      (hy : ∀ i, y.1.1.points i = constantPoint x (y.1.1.algebra : Type u))
      (e : y.1.1.algebra ≅ CommAlgCat.of k k),
        HasStepPosition ht P hy e
          (nodeAt y.1.2.symm (ChainPoint.startNode (isHecke_stepsOperation 1)))
          (nodeAt y.1.2.symm firstStepNode) a ∧
        HasStepPosition ht P hy e (nodeAt y.1.2.symm firstStepNode)
          (nodeAt y.1.2.symm (ChainPoint.endNode (isHecke_stepsOperation 1))) c)
    (hsep : ∀ (y y' : (stepSlice 1 v).obj) (φ : b ⟶ y) (φ' : b ⟶ y')
      (e : y.1.1.algebra ≅ CommAlgCat.of k k) (e' : y'.1.1.algebra ≅ CommAlgCat.of k k)
      (χ : y ⟶ y'), χ.1.1.map = e.hom ≫ e'.inv →
        φ.1.1.map ≫ e.hom = φ'.1.1.map ≫ e'.hom) :
    ∃ d : ℕ, 2 * (d : ℤ) ≤ (a + c - ν) P.twoRho ∧ ringKrullDim b.1.1.algebra ≤ d := by
  have := hG.1
  set o := toOutputPart (stepsOperation.{u} 1)
  let W := wholeOf b.1
  let π := toWhole b.1
  have : IsIso π.map := by
    rw [(toWhole_map b.1).2]
    exact (eqToIso (transportObj_snd (chainBase k H X) chainBase_exists_lift o b.1)).isIso_hom
  have hT : ∀ i, W.1.points i = constantPoint x (W.1.algebra : Type u) := points_image b.2.1 hv
  have hπop := (toWhole_map b.1).1
  have hB : (colour b.1.1.operation).isHecke = true :=
    isHecke_of_eq b.1.2 (isHecke_stepsOperation 1)
  have hW : (colour W.1.operation).isHecke = true :=
    isHecke_of_eq W.2 (isHecke_outputPart 1)
  obtain ⟨hsurj, hstart, hend, htop⟩ := lift_toOutputPart b.1.2.symm W.2.symm hπop
    (isHecke_stepsOperation 1) (isHecke_outputPart 1) hB hW
  have hC := points_of_image π hsurj hT
  -- the specialisation of `v` at `u`
  obtain ⟨V, g, hg⟩ := (operationFibre (chainBase k H X) chainBase_exists_lift
    chainBase_existsUnique_factor (outputPart (stepsOperation 1))).exists_lift v u
  have hVk : V.1.algebra = CommAlgCat.of k k := @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ u g hg
  let e₀ := eqToIso hVk
  have hge : g.1.map ≫ e₀.hom = u :=
    map_comp_eqToHom (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ u g hg) hVk
  have hV := points_image g.1 hv
  let τ := transportObj_snd (chainBase k H X) chainBase_exists_lift o b.1
  have hp : sliceParam (chainBase k H X) chainBase_exists_lift chainBase_existsUnique_factor o v b =
      u ≫ CommAlgCat.ofHom (Algebra.ofId k b.1.1.algebra) :=
    hom_eq_of_points (B := b.1.1.algebra) fun z => (hu z).trans ((Category.comp_id u).symm.trans
      ((congrArg (u ≫ ·) (CommAlgCat.hom_ext (Subsingleton.elim _ _))).trans
        (Category.assoc _ _ _).symm))
  obtain ⟨χ₀, ⟨hχ₀, hgχ⟩, -⟩ := chainBase_existsUnique_factor g.1 b.2.1
    (Prod.mkHom (eqToHom (V.2.trans W.2.symm))
      (e₀.hom ≫ CommAlgCat.ofHom (Algebra.ofId k b.1.1.algebra) ≫ eqToHom τ))
    (Prod.ext ((congrArg (· ≫ eqToHom (V.2.trans W.2.symm))
        (fiber_map_fst (chainBase k H X) g)).trans
        ((eqToHom_trans _ _).trans (fiber_map_fst (chainBase k H X) b.2).symm)) (by
      change g.1.map ≫ e₀.hom ≫ _ = b.2.1.map
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hge)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp.symm).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)))))))
  let χ : V ⟶ W := ⟨χ₀, IsHomLift.of_fac' _ _ _ V.2 W.2
    ((congrArg Prod.fst hχ₀).trans ((congrArg _ (Category.id_comp _)).trans
      (eqToHom_trans _ _)).symm)⟩
  -- sections at its ends and their images on the family
  have hV' : (colour V.1.operation).isHecke = true :=
    isHecke_of_eq V.2 (isHecke_outputPart 1)
  obtain ⟨s₀, hs₀⟩ := exists_cutSection ht hV e₀
    (nodeAt V.2.symm (ChainPoint.startNode (isHecke_outputPart 1)))
  obtain ⟨r₀, hr₀⟩ := exists_cutSection ht hV e₀
    (nodeAt V.2.symm (ChainPoint.endNode (isHecke_outputPart 1)))
  obtain ⟨b₀, hb₀, -⟩ := existsUnique_isMove (le_topNode hV' _ ∅) (le_topNode hV' _ ∅) hs₀ hr₀
  have hn₀ := lift_fibreHom χ (ChainPoint.startNode (isHecke_outputPart 1))
  have hn₂ := lift_fibreHom χ (ChainPoint.endNode (isHecke_outputPart 1))
  have hnt := lift_topNode (V.2.trans W.2.symm) (fiber_map_fst (chainBase k H X) χ) hV' hW
  obtain ⟨s, hs, hsec⟩ := exists_imageSection_eq π hstart
    (imageSection χ.1 hn₀.ge s₀ hs₀) (imageSection_proj χ.1)
  obtain ⟨r, hr, hrec⟩ := exists_imageSection_eq π hend
    (imageSection χ.1 hn₂.ge r₀ hr₀) (imageSection_proj χ.1)
  obtain ⟨w, hw, -⟩ := existsUnique_isMove (le_topNode hB _ ∅) (le_topNode hB _ ∅) hs hr
  have hwe : imageMap π htop.ge ≫ w = imageMap χ.1 hnt.ge ≫ b₀ :=
    (isMove_congr hsec hrec (isMove_image (hm₀ := le_topNode hW _ ∅) (hm₁ := le_topNode hW _ ∅) π
      hstart.ge hend.ge htop.ge hw)).unique
        (isMove_image χ.1 hn₀.ge hn₂.ge hnt.ge hb₀)
  let g₀ := pointMap ((groundLaurentSeries e₀).toAlgHom.comp (topCoordinates hV ht hV').toAlgHom) b₀
  have hconst : pointMap (topCoordinates hC ht hB).toAlgHom w =
      pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k b.1.1.algebra)) g₀ := by
    have h₁ := (pointMap_imageMap ht hC hT π htop.ge hstart.ge (eqToHom τ.symm) w).symm.trans
      ((congrArg _ hwe).trans
        (pointMap_imageMap ht hV hT χ.1 hnt.ge hn₀.ge (eqToHom τ.symm) b₀))
    refine (pointsMap_of_eq_id (f := π.map ≫ eqToHom τ.symm) ?_ _).symm.trans (h₁.trans ?_)
    · rw [(toWhole_map b.1).2]
      exact eqToHom_trans _ _
    · rw [hom_eq_of_ground e₀ (χ.1.map ≫ eqToHom τ.symm)
        (e₀.hom ≫ CommAlgCat.ofHom (Algebra.ofId k b.1.1.algebra))]
      change pointsMap k H (LaurentSeries.mapCoeffAlgHom
        ((Algebra.ofId k b.1.1.algebra).comp e₀.hom.hom)) _ = _
      rw [LaurentSeries.mapCoeffAlgHom_comp, pointsMap_comp]
      exact congrArg _ (pointMap_comp _ _ _).symm
  -- the specialisations
  choose y φ hφ using fun z : b.1.1.algebra ⟶ CommAlgCat.of k k =>
    (stepSlice 1 v).exists_lift b z
  have hyk : ∀ z, (y z).1.1.algebra = CommAlgCat.of k k := fun z =>
    @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ z (φ z) (hφ z)
  let e := fun z => eqToIso (hyk z)
  have he : ∀ z, (φ z).1.1.map ≫ (e z).hom = z := fun z =>
    map_comp_eqToHom (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ z (φ z) (hφ z)) (hyk z)
  have hy := fun z => points_image (φ z).1.1 hC
  have hop : ∀ z, b.1.1.operation = (y z).1.1.operation := fun z => b.1.2.trans (y z).1.2.symm
  have hfop : ∀ z, ((φ z).1.1 : ChainPoint.Hom _ _).operation = eqToHom (hop z) := fun z =>
    fiber_map_fst (chainBase k H X) (φ z).1
  have key : ∀ z d, nodeAt (hop z) (nodeAt b.1.2.symm d) = nodeAt (y z).1.2.symm d :=
    fun z d => nodeAt_nodeAt _ _ _ d
  refine exists_ringKrullDim_le_of_specialisations ht P hC hG hB
    (cuts_nodeAt b.1.2.symm cuts_stepsOperation) hs hr hw hconst ha hc hν
    (hwhole V g hV e₀ hge hV' _ hs₀ _ hr₀ _ hb₀) (fun z => (y z).1.1) (fun z => (φ z).1.1) hop hfop
    hy e he (fun z => ?_) (fun z => ?_) fun z z' χ' hχop hχm hle hχs => ?_
  · exact (congrFun (congrArg₂ (HasStepPosition ht P (hy z) (e z)) (key z _) (key z _)) a).mpr
      (hsteps (y z) (φ z) (hy z) (e z)).1
  · exact (congrFun (congrArg₂ (HasStepPosition ht P (hy z) (e z)) (key z _) (key z _)) c).mpr
      (hsteps (y z) (φ z) (hy z) (e z)).2
  have hle' := le_lift_comp (φ z).1.1 χ' (lift_nodeAt (hop z) (hfop z) (nodeAt b.1.2.symm
    (ChainPoint.startNode (isHecke_stepsOperation 1)))).ge hle
  obtain ⟨ψ, hψ⟩ := exists_sliceHom (φ z) (φ z') χ' hχop e₀ (χ := χ)
    (Functor.Fiber.hom_ext hgχ) hn₀.ge hstart.ge (key z' _) hle'
    (lift_nodeAt (hop z') (hfop z') _).ge hsec.symm
    ((imageSection_comp (φ z).1.1 χ' hle hle').symm.trans hχs)
  have h := hsep (y z) (y z') (φ z) (φ z') (e z) (e z') ψ (by rw [hψ]; exact hχm)
  rwa [he, he] at h

end LanglandsTheory.LoopFamilies

end
