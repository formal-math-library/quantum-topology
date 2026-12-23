import Canon.Lemmas.FurtherTheory.ProductTensor.InitialPieces
import Canon.Lemmas.FurtherTheory.RelativeTensor.ZeroSection
import Canon.Lemmas.InfinityCat.BilinearRestriction
import Canon.Lemmas.InfinityCat.CommutativeModuleRightAdjoint
import Canon.Lemmas.InfinityCat.CommutativeModules.RightAdjointLinear
import Canon.Lemmas.InfinityCat.ContractibleFibres
import Canon.Lemmas.InfinityCat.Limits.ZeroSections
import Canon.Lemmas.InfinityCat.ModuleUnit.FreeLinearFunctor
import Canon.Lemmas.InfinityCat.PointModule
import Canon.Lemmas.InfinityCat.SectionFibreRestriction
import Canon.Lemmas.InfinityCat.UnitVertexExists
import Canon.Lemmas.FurtherNotions.SelfModule.Presentable

/-!
# Zero times any module is zero

Let `N` be the zero module over a symmetric monoidal infinity-category.  A functor of pairs, with
first entry in `N`, that preserves colimits in each variable has initial values, as has every
colimit-preserving functor from the zero module.  So the linear ones to a module in presentable
infinity-categories form contractible spaces: the zero module is the tensor product of `N` and any
other one.

## Main results

* `InfinityCat.IsPresentableCommutativeModule.exists_zeroSection`: objects with initial entries are
  the values of a section over the algebra that preserves coCartesian edges.
* `InfinityCat.IsPresentableCommutativeModule.exists_isCocontinuousModuleFunctor_initial`
* `InfinityCat.isUniversalBilinear_of_zero`

## See more

* [J. Lurie, *Higher Algebra*][lurie-ha], 4.8.1 and 4.8.4
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- An object of a module *has an initial entry* if every coCartesian edge from it to an object of
the underlying infinity-category ends at an initial one. -/
def HasInitialEntry (s : M ⟶ NMarked.{u} Unit) (z : M _⦋0⦌) : Prop :=
  ∀ (x : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌) (e : Edge z x.1),
    IsCoCartesianEdge s e.edge → IsStronglyInitial x

/-- Transport keeps objects with an initial entry. -/
theorem HasInitialEntry.of_isCoCartesianEdge [Quasicategory M] (hs : InnerFibration s)
    {z z' : M _⦋0⦌} (hz : HasInitialEntry s z) (e : Edge z z')
    (he : IsCoCartesianEdge s e.edge) : HasInitialEntry s z' := fun x e' he' => by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨c, ⟨t⟩⟩ := exists_compStruct e e'
  have h := IsCoCartesianEdge.long_of_triangle hs t.simplex (by rw [t.d₂]; exact he)
    (by rw [t.d₀]; exact he')
  exact hz x c (t.d₁ ▸ h)

/-- **An object with an initial entry is initial over the algebra.** -/
theorem IsCommutativeModule.isInitialOver_of_hasInitialEntry (h : IsCommutativeModule q s r)
    {A : SSet.{u}} {p : A ⟶ NMarked.{u} Unit} {t : A ⟶ V} {ρ : M ⟶ A}
    (sq : IsPullback t p q NMarked.collapse) (hp : ρ ≫ p = s) (ht : ρ ≫ t = r)
    [InnerFibration ρ] [Quasicategory M] {z : M _⦋0⦌} (hz : HasInitialEntry s z) :
    IsInitialOver ρ z := by
  subst hp
  have hB := h.isSymmetricMonoidal.isCoCartesianFibration.of_isPullback sq
  have := hB.1
  have hs := h.isCoCartesianFibration
  have := hs.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory A := quasicategory_of_innerFibration p
  refine isInitialOver_of_isFibrewiseInitialOver hs.hasForwardTransport hB.hasForwardTransport
    (fun w => isCoCartesianEdge_σ_zero' hs.1 w) (fun e he => ?_) fun z' e he n σ τ hστ hσ hτ => ?_
  · refine IsCoCartesianEdge.of_isPullback sq ?_
    rw [← NatTrans.comp_app_apply, ht]
    exact h.isCoCartesianEdge_map e he
  · replace hz := hz.of_isCoCartesianEdge hs.1 e he
    obtain ⟨m, hm⟩ := NMarked.exists_pt_eq ((ρ ≫ p).app _ z')
    obtain ⟨F, hF, hE⟩ := h.exists_segal_over sq rfl ht m
    let v : (NMarked.{u} Unit) _⦋0⦌ := NMarked.pt m
    let y : (fibre (ρ ≫ p) v : SSet.{u}) _⦋0⦌ := ⟨z', (vertex_mem_fibre_iff _ _ _).2 hm.symm⟩
    obtain ⟨c, hc₁, hc₀, -, hc⟩ := hF.exists_isCoCartesianEdge y
    have := innerFibration_fibreMap p ρ v
    have : Quasicategory (fibre p v : SSet.{u}) := quasicategory_fibre p v
    have hτ' : τ ≫ p = SSet.const v := hτ.trans (congrArg SSet.const hm.symm)
    have hσ' : σ ≫ ρ ≫ p = SSet.const v := by
      rw [← Category.assoc, hστ, Category.assoc, hτ', comp_const]
    obtain ⟨l, hl, hlτ⟩ := FurtherTheory.isInitialOver_of_isEquivalence_lift hE
      (hz (F.app _ y) (Edge.mk c hc₁ hc₀) hc) n
      (Subcomplex.lift σ (range_le_fibre _ _ _ hσ')) (Subcomplex.lift τ (range_le_fibre _ _ _ hτ'))
      ((cancel_mono (fibre p v).ι).1 hστ) (Subtype.ext hσ)
    exact ⟨l ≫ (fibre (ρ ≫ p) v).ι, congrArg (· ≫ (fibre (ρ ≫ p) v).ι) hl,
      congrArg (· ≫ (fibre p v).ι) hlτ⟩

/-- The values of a functor that preserves coCartesian edges have an initial entry if its values in
the underlying infinity-category are initial. -/
theorem hasInitialEntry_app (hs : IsCoCartesianFibration s) [Quasicategory M] {K B : SSet.{u}}
    {σ : K ⟶ B} (hσ : IsCoCartesianFibration σ) {b : B ⟶ NMarked.{u} Unit}
    (hb : ∀ (c : B _⦋0⦌) (g : Edge (b.app _ c) (NMarked.pt 0)),
      ∃ (c' : B _⦋0⦌) (g' : Edge c c'), b.app _ g'.edge = g.edge)
    {Φ : K ⟶ M} (hΦ : Φ ≫ s = σ ≫ b)
    (hc : ∀ e, IsCoCartesianEdge σ e → IsCoCartesianEdge s (Φ.app _ e))
    (h₀ : ∀ (k : K _⦋0⦌) (x : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌), x.1 = Φ.app _ k →
      IsStronglyInitial x) (k : K _⦋0⦌) : HasInitialEntry s (Φ.app _ k) := by
  intro x e he
  have := hs.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
  have hΦ' : ∀ {n} (y : K.obj n), s.app _ (Φ.app _ y) = b.app _ (σ.app _ y) := fun y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hΦ _) y
  have hx : s.app _ x.1 = NMarked.pt 0 := (vertex_mem_fibre_iff _ _ _).1 x.2
  obtain ⟨c', g', hg⟩ := hb _ ((e.map s).ofEq (hΦ' k) hx)
  obtain ⟨e', he₁, heσ, hec⟩ := hσ.2 k g'.edge g'.src_eq
  have hse : s.app _ (Φ.app _ e') = s.app _ e.edge := by rw [hΦ', heσ, hg]; rfl
  have hy : s.app _ (Φ.app _ (K.δ 0 e')) = NMarked.pt 0 := by
    rw [δ_naturality_apply, δ_naturality_apply, hse, ← δ_naturality_apply, e.tgt_eq, hx]
  let y : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌ := ⟨_, (vertex_mem_fibre_iff _ _ _).2 hy⟩
  obtain ⟨t, ht, -⟩ := IsCoCartesianEdge.exists_fibre_comparison hs (b := y)
    (e := Edge.mk (Φ.app _ e') ((δ_naturality_apply _ _ _).symm.trans (congrArg _ he₁))
      (δ_naturality_apply _ _ _).symm) (hc e' hec) he hse
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk
    (E := (fibre s (NMarked.pt 0) : SSet.{u})) t ht
  exact (h₀ _ y rfl).of_invStruct I

/-- The action keeps initial objects. -/
theorem IsPresentableCommutativeModule.isStronglyInitial_act
    (hM : IsPresentableCommutativeModule.{w} q s r)
    {F D : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0)}
    (hF : IsAssociatedFunctor s (NMarked.forgetEdge Unit 1) F)
    (hD : IsAssociatedFunctor s (nerve.edgeMk (fun _ => MarkedPos.marked () :
      MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)) D)
    {y : (fibre s (NMarked.pt 1) : SSet.{u}) _⦋0⦌} (hy : IsStronglyInitial (F.app _ y)) :
    IsStronglyInitial (D.app _ y) := by
  have hs := hM.1.isCoCartesianFibration
  have := hs.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := fun m => quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) m)
  let P : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ underlying q :=
    fibreMapOver NMarked.collapse r hM.1.comp_eq (NMarked.pt 1)
  obtain ⟨F₁, hF₁, hE₁⟩ := hM.1.segal 1
  obtain ⟨-, -, Q, hQ, -⟩ : IsEquivalence (lift P F) := by
    have := hE₁.2.1
    exact hE₁.of_areNaturallyEquivalent ((areNaturallyEquivalent_refl _).prod_lift
      (IsAssociatedFunctor.areNaturallyEquivalent hs rfl hF₁ hF))
  have hT : AreNaturallyEquivalent D (lift P F ≫ Q ≫ D) := by
    have := hQ.comp_right D
    rwa [Category.id_comp, Category.assoc] at this
  have h := (((FurtherNotions.isPresentableCommutativeModule_iff hM.1 (P := P)
    (Subcomplex.lift_ι _ _)).1 hM).2 F D _ hF hD hT).2 (P.app _ y)
  refine FurtherTheory.isStronglyInitial_app_of_areNaturallyEquivalent hT.symm
    (isStronglyInitial_of_isHomInitial ?_)
  have := isHomInitial_app_of_preservesSmallColimits h hy.isHomInitial
  exact (congrArg (fun v => IsHomInitial _ ((Q ≫ D).app _ (v, F.app _ y)))
    (SSet.const_app_vertex (P.app _ y) (F.app _ y))).mp this

/-- Over each object of the algebra there is an object of the module with an initial entry. -/
theorem IsPresentableCommutativeModule.exists_hasInitialEntry
    (hM : IsPresentableCommutativeModule.{w} q s r) (a : (algebraOverMarked q Unit) _⦋0⦌) :
    ∃ z, hM.1.toAlgebraOver.app _ z = a ∧ HasInitialEntry s z := by
  have hq := hM.1.isSymmetricMonoidal
  have hs := hM.1.isCoCartesianFibration
  have hV := FurtherNotions.isCommutativeModule_selfModule hq
  have := hs.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory M := quasicategory_of_innerFibration s
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
  obtain ⟨-, o, ho⟩ := hM.exists_isHomInitial
  obtain ⟨v, -⟩ := hq.exists_isUnitVertex
  obtain ⟨S, ⟨-, -, G, -, -⟩, -⟩ :=
    FurtherNotions.exists_isEquivalence_sources hq.isCoCartesianFibration 0
  obtain ⟨X, hXs, hXr, -, -⟩ := hV.exists_constantSection (G.app _ v)
  obtain ⟨Φ, hΦs, hΦr, hΦc, L, -, hLF, hLD⟩ := hM.1.exists_freeLinearFunctor o
  refine ⟨Φ.app _ (X.app _ a), ?_, hasInitialEntry_app hs hV.isCoCartesianFibration
    (b := 𝟙 _) (fun c g => ⟨_, g, rfl⟩) (hΦs.trans (Category.comp_id _).symm) hΦc
    (fun k x hx => ?_) _⟩
  · have h : (X ≫ Φ) ≫ r = pullback.fst _ _ := by rw [Category.assoc, hΦr, hXr]
    have h' : (X ≫ Φ) ≫ s = pullback.snd _ _ ≫ NMarked.relabel MarkedFin.keepNone := by
      rw [Category.assoc, hΦs, hXs]
    obtain ⟨n, hn⟩ := NMarked.exists_pt_eq ((pullback.snd q NMarked.collapse).app _ a)
    refine app_ext_of_isPullback (IsPullback.of_hasPullback q NMarked.collapse) ?_ ?_
    · rw [← NatTrans.comp_app_apply, pullback.lift_fst]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) a
    · rw [← NatTrans.comp_app_apply, pullback.lift_snd]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app h' _) a).trans ?_
      exact (congrArg ((NMarked.relabel MarkedFin.keepNone).app _) hn.symm).trans
        (Eq.trans (ComposableArrows.ext₀ rfl) hn)
  · obtain ⟨F, hF⟩ := hs.exists_isAssociatedFunctor (NMarked.forgetEdge Unit 1)
    obtain ⟨D, hD⟩ : ∃ D : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0), _ :=
      hs.exists_isAssociatedFunctor (nerve.edgeMk (fun _ => MarkedPos.marked () :
        MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0))
    have hk : (selfModule.toBase q).app _ k = NMarked.pt 0 := by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hΦs _) k).symm.trans ?_
      exact (congrArg (s.app _) hx.symm).trans ((vertex_mem_fibre_iff _ _ _).1 x.2)
    let y : (fibre (selfModule.toBase q) (NMarked.pt 0) : SSet.{u}) _⦋0⦌ :=
      ⟨k, (vertex_mem_fibre_iff _ _ _).2 hk⟩
    obtain rfl : (fibreMap Φ hΦs (NMarked.pt 0)).app _ y = x := Subtype.ext hx.symm
    refine FurtherTheory.isStronglyInitial_app_of_areNaturallyEquivalent (hLD hD)
      (hM.isStronglyInitial_act hF hD ?_)
    refine FurtherTheory.isStronglyInitial_app_of_areNaturallyEquivalent (hLF hF).symm
      (k := y) ?_
    rw [SSet.const_app_vertex]
    exact isStronglyInitial_of_isHomInitial ho

/-- **The zero section.**  Objects with an initial entry are the values of a section over the
algebra, and it preserves coCartesian edges. -/
theorem IsPresentableCommutativeModule.exists_zeroSection
    (hM : IsPresentableCommutativeModule.{w} q s r) :
    ∃ S : algebraOverMarked q Unit ⟶ M, S ≫ hM.1.toAlgebraOver = 𝟙 _ ∧
      (∀ e, IsCoCartesianEdge (pullback.snd q NMarked.collapse) e →
        IsCoCartesianEdge s (S.app _ e)) ∧ ∀ a, HasInitialEntry s (S.app _ a) := by
  have hs := hM.1.isCoCartesianFibration
  have := hs.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory M := quasicategory_of_innerFibration s
  have := hM.1.isIsofibration.2.2.1
  have sq := IsPullback.of_hasPullback q (NMarked.collapse.{u} (ι := Unit))
  have hi : ∀ {z}, HasInitialEntry s z → IsInitialOver hM.1.toAlgebraOver z := fun hz =>
    hM.1.isInitialOver_of_hasInitialEntry sq hM.1.toAlgebraOver_snd (pullback.lift_fst _ _ _) hz
  choose m hm hm' using hM.exists_hasInitialEntry
  obtain ⟨S, hS, hSm⟩ := IsInitialOver.exists_section m hm fun a => hi (hm' a)
  have hS' : ∀ a, HasInitialEntry s (S.app _ a) := fun a => (hSm a).symm ▸ hm' a
  refine ⟨S, hS, fun e he => ?_, hS'⟩
  obtain ⟨f, hf₁, hf, -, hfs⟩ := hM.1.exists_edge_lift
    (S.app _ ((algebraOverMarked q Unit).δ 1 e)) e
    (ConcreteCategory.congr_hom (NatTrans.congr_app hS _) _).symm
    ((Straightening.isCoCartesianEdge_app_iff_of_isPullback
      hM.1.isSymmetricMonoidal.isCoCartesianFibration sq e).2 he)
  exact IsInitialOver.isCoCartesianEdge_app_of_lift (r := 𝟙 M) hs.1 hS (fun a => hi (hS' a)) e f hf₁
    hf hfs (hi ((hS' _).of_isCoCartesianEdge hs.1 (Edge.mk f hf₁ rfl) hfs))

/-- Maps to a module over given structure maps form a contractible space, if there is one and the
values of all have an initial entry. -/
theorem IsCommutativeModule.trivialFibrations_toUnit_of_hasInitialEntry
    (h : IsCommutativeModule q s r) {K : SSet.{u}} {a : K ⟶ NMarked.{u} Unit} {b : K ⟶ V}
    {P : Set (((ihom K).obj M) _⦋0⦌)} {C : ((ihom K).obj M).Subcomplex}
    (hC : C = fibre ((ihom K).map (lift s r)) (homVertexEquiv K _ (lift a b)) ⊓ fullSubcomplex _ P)
    (hab : b ≫ q = a ≫ NMarked.collapse) (x : (C : SSet.{u}) _⦋0⦌)
    (hP : ∀ y ∈ C.obj (op ⦋0⦌), ∀ k, HasInitialEntry s (((homVertexEquiv K M).symm y).app _ k)) :
    trivialFibrations (toUnit (C : SSet.{u})) := by
  have hs := h.isCoCartesianFibration
  have := hs.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory M := quasicategory_of_innerFibration s
  have := h.isIsofibration.2.2.1
  let j := lift (pullback.snd q (NMarked.collapse.{u} (ι := Unit)))
    (pullback.fst q NMarked.collapse)
  have : Mono j := ⟨fun f g hfg => pullback.hom_ext (by simpa [j] using congrArg (· ≫ snd _ _) hfg)
    (by simpa [j] using congrArg (· ≫ fst _ _) hfg)⟩
  have hj : C = fullSections h.toAlgebraOver (pullback.lift b a hab) P := by
    rw [hC, fullSections, ← fibre_ihom_map_comp_mono h.toAlgebraOver j]
    simp only [j, comp_lift, pullback.lift_fst, pullback.lift_snd]
  subst hj
  have hf := isFullInclusion_fullSections h.toAlgebraOver (pullback.lift b a hab) P
  refine trivialFibrations_toUnit_of_forall_isStronglyInitial x fun y n σ hσ => ?_
  obtain ⟨τ, hτ⟩ := isStronglyInitial_sections (π := h.toAlgebraOver)
    (u := pullback.lift b a hab) ⟨y.1, y.2.1⟩ (fun k => h.isInitialOver_of_hasInitialEntry
      (IsPullback.of_hasPullback _ _) h.toAlgebraOver_snd (pullback.lift_fst _ _ _) (hP _ y.2 k)) n
    (σ ≫ Subcomplex.homOfLE inf_le_left)
    (congrArg ((Subcomplex.homOfLE inf_le_left).app _) hσ)
  obtain ⟨l, hl⟩ := hf.exists_lift τ fun v => by
    have hv : v ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      simp [boundary_obj_eq_univ]
    exact ⟨σ.app _ ⟨v, hv⟩, (congrArg (fun φ => φ.app _ ⟨v, hv⟩) hτ).symm⟩
  have := hf.mono
  exact ⟨l, (cancel_mono (Subcomplex.homOfLE inf_le_left)).1 (by rw [Category.assoc, hl, hτ])⟩

/-- A map to the empty set with one marked point comes from one with two. -/
theorem NMarked.exists_edge_keepBoth (c : (NMarked.{u} (Fin 2)) _⦋0⦌)
    (g : Edge ((NMarked.relabel NMarked.keepBoth).app _ c) (NMarked.pt 0)) :
    ∃ (c' : _) (g' : Edge c c'),
      (NMarked.relabel NMarked.keepBoth).app _ g'.edge = g.edge := by
  obtain ⟨n, rfl⟩ := NMarked.exists_pt_eq c
  obtain ⟨φ, hφ⟩ := nerve.edgeMk_surjective (x := MarkedFin.of.{u} (ι := Unit) n)
    (y := MarkedFin.of 0) (g.ofEq (ComposableArrows.ext₀ rfl) rfl)
  let ψ : MarkedFin.of.{u} (ι := Fin 2) n ⟶ MarkedFin.of 0 := fun i => match φ i with
    | .base => .base
    | .marked _ => .marked 0
    | .elem j => j.elim0
  refine ⟨_, nerve.edgeMk ψ, (nerveMap_app_mk₁ _ _).trans ?_⟩
  refine (congrArg ComposableArrows.mk₁ (funext fun i => ?_)).trans (congrArg Edge.edge hφ)
  change MarkedPos.relabel NMarked.keepBoth (match φ i with
    | .base => .base
    | .marked _ => .marked 0
    | .elem j => j.elim0) = φ i
  rcases φ i with _ | _ | j
  · rfl
  · rfl
  · exact j.elim0

variable {N T E : SSet.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V} {sT : T ⟶ NMarked.{u} Unit}
  {rT : T ⟶ V} {sE : E ⟶ NMarked.{u} Unit} {rE : E ⟶ V}

/-- The values of a colimit-preserving linear functor on the zero module have an initial entry. -/
theorem IsCocontinuousModuleFunctor.hasInitialEntry (hT : IsCommutativeModule q sT rT)
    (hE : IsCommutativeModule q sE rE)
    (hT₀ : ∀ z, IsHomInitial (fibre sT (NMarked.pt 0) : SSet.{u}) z) {F : T ⟶ E}
    (hF : IsCocontinuousModuleFunctor.{w} sT rT sE rE F) (k : T _⦋0⦌) :
    HasInitialEntry sE (F.app _ k) := by
  obtain ⟨-, hFs, hFc, hFp⟩ := hF
  have hs := hE.isCoCartesianFibration
  have := hs.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory E := quasicategory_of_innerFibration sE
  have := quasicategory_fibre sE (NMarked.pt.{u} (ι := Unit) 0)
  refine hasInitialEntry_app hs hT.isCoCartesianFibration (b := 𝟙 _) (fun c g => ⟨_, g, rfl⟩)
    (hFs.trans (Category.comp_id _).symm) hFc (fun k x hx => ?_) k
  have hk : sT.app _ k = NMarked.pt 0 := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hFs _) k).symm.trans ?_
    exact (congrArg (sE.app _) hx.symm).trans ((vertex_mem_fibre_iff _ _ _).1 x.2)
  let y : (fibre sT (NMarked.pt 0) : SSet.{u}) _⦋0⦌ := ⟨k, (vertex_mem_fibre_iff _ _ _).2 hk⟩
  obtain rfl : (fibreMap F hFs (NMarked.pt 0)).app _ y = x := Subtype.ext hx.symm
  exact isStronglyInitial_of_isHomInitial (isHomInitial_app_of_preservesSmallColimits hFp (hT₀ y))

/-- The values of a bilinear functor that preserves colimits in each variable have an initial entry
if the first variable lies in the zero module. -/
theorem modulePairs.IsBilinearFunctor.hasInitialEntry (hN : IsCommutativeModule q sN rN)
    (hM : IsCommutativeModule q s r) (hE : IsCommutativeModule q sE rE)
    (hN₀ : ∀ z, IsHomInitial (fibre sN (NMarked.pt 0) : SSet.{u}) z) {F : modulePairs sN rN s r ⟶ E}
    (hF : modulePairs.IsBilinearFunctor.{w} sN rN s r sE rE F) (k : (modulePairs sN rN s r) _⦋0⦌) :
    HasInitialEntry sE (F.app _ k) := by
  obtain ⟨-, hFs, hFc, H, hH, hFH⟩ := modulePairs.isBilinearFunctor_iff.1 hF
  have hs := hE.isCoCartesianFibration
  have := hs.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory E := quasicategory_of_innerFibration sE
  have := quasicategory_fibre sE (NMarked.pt.{u} (ι := Unit) 0)
  refine hasInitialEntry_app hs (bilinearDomain.isCoCartesianFibration_toBase hN.comp_eq
    hN.isCoCartesianFibration hN.isCoCartesianEdge_map hM) NMarked.exists_edge_keepBoth hFs hFc
    (fun k x hx => ?_) k
  have hk : (bilinearDomain.toBase sN rN s r).app _ k = NMarked.pt 0 := by
    refine modulePairs.eq_pt_zero (φ := NMarked.keepBoth) ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hFs _) k).symm.trans ?_
    exact (congrArg (sE.app _) hx.symm).trans ((vertex_mem_fibre_iff _ _ _).1 x.2)
  let y : (fibre (bilinearDomain.toBase sN rN s r) (NMarked.pt 0) : SSet.{u}) _⦋0⦌ :=
    ⟨k, (vertex_mem_fibre_iff _ _ _).2 hk⟩
  obtain rfl : (fibreMapOver (NMarked.relabel NMarked.keepBoth) F hFs (NMarked.pt 0)).app _ y = x :=
    Subtype.ext hx.symm
  refine FurtherTheory.isStronglyInitial_app_of_areNaturallyEquivalent hFH.symm
    (isStronglyInitial_of_isHomInitial ?_)
  let z := (bilinearDomain.ends sN rN s r).app _ y
  have := isHomInitial_app_of_preservesSmallColimits (hH.1 z.2) (hN₀ z.1)
  exact (congrArg (fun v => IsHomInitial _ (H.app _ (z.1, v)))
    (SSet.const_app_vertex z.2 z.1)).mp this

/-- **The zero functor.**  Every module in presentable infinity-categories has a colimit-preserving
linear functor from each module whose values are initial. -/
theorem IsPresentableCommutativeModule.exists_isCocontinuousModuleFunctor_initial
    (hT : IsCommutativeModule q sT rT) (hE : IsPresentableCommutativeModule.{w} q sE rE) :
    ∃ (F : T ⟶ E) (hF : IsCocontinuousModuleFunctor.{w} sT rT sE rE F),
      ∀ x, IsHomInitial (fibre sE (NMarked.pt 0) : SSet.{u})
        ((fibreMap F hF.2.1 (NMarked.pt 0)).app _ x) := by
  obtain ⟨S, hS, hSc, hSe⟩ := hE.exists_zeroSection
  have hs := hE.1.isCoCartesianFibration
  have := hs.1
  have := hT.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory E := quasicategory_of_innerFibration sE
  have := quasicategory_fibre sE (NMarked.pt.{u} (ι := Unit) 0)
  have hFs : (hT.toAlgebraOver ≫ S) ≫ sE = sT := by
    rw [← hE.1.toAlgebraOver_snd, Category.assoc, reassoc_of% hS, hT.toAlgebraOver_snd]
  have hFr : (hT.toAlgebraOver ≫ S) ≫ rE = rT := by
    rw [← pullback.lift_fst rE sE hE.1.comp_eq, Category.assoc, reassoc_of% hS, pullback.lift_fst]
  have h₀ : ∀ x, IsHomInitial (fibre sE (NMarked.pt 0) : SSet.{u})
      ((fibreMap (hT.toAlgebraOver ≫ S) hFs (NMarked.pt 0)).app _ x) := fun x =>
    (hSe (hT.toAlgebraOver.app _ x.1) _ (Edge.id _) (isCoCartesianEdge_σ_zero' hs.1 _)).isHomInitial
  exact ⟨hT.toAlgebraOver ≫ S, ⟨hFr, hFs, fun e he => hSc _ (hT.isCoCartesianEdge_toAlgebraOver e
    (hT.toAlgebraOver_snd.symm ▸ he)), FurtherTheory.preservesSmallColimits_of_isHomInitial h₀⟩, h₀⟩

/-- **Zero is the tensor product of the zero module and every other one.** -/
theorem isUniversalBilinear_of_zero (hN : IsPresentableCommutativeModule.{w} q sN rN)
    (hM : IsPresentableCommutativeModule.{w} q s r)
    (hT : IsPresentableCommutativeModule.{w} q sT rT)
    (hN₀ : ∀ z, IsHomInitial (fibre sN (NMarked.pt 0) : SSet.{u}) z)
    (hT₀ : ∀ z, IsHomInitial (fibre sT (NMarked.pt 0) : SSet.{u}) z) {P : modulePairs sN rN s r ⟶ T}
    (hP : modulePairs.IsBilinearFunctor.{w} sN rN s r sT rT P) :
    IsUniversalBilinear.{w} q sN rN s r sT rT P := by
  refine (isUniversalBilinear_iff hP).2 ⟨hN, hM, hT, fun E sE rE hE => ?_⟩
  obtain ⟨F, hF, -⟩ := hE.exists_isCocontinuousModuleFunctor_initial hT.1
  let x : (cocontinuousModuleFunctors.{w} sT rT sE rE : SSet.{u}) _⦋0⦌ := ⟨homVertexEquiv T E F,
    (vertex_mem_fibre_iff _ _ _).2 ((homVertexEquiv T _).symm.injective (by
      rw [homVertexEquiv_symm_map_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply, comp_lift,
        hF.1, hF.2.1])),
    (vertex_mem_fullSubcomplex_iff _).2 (by
      rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply])⟩
  have hA := hE.1.trivialFibrations_toUnit_of_hasInitialEntry
    (C := cocontinuousModuleFunctors.{w} sT rT sE rE) rfl hT.1.comp_eq x fun y hy =>
      IsCocontinuousModuleFunctor.hasInitialEntry hT.1 hE.1 hT₀
        ((vertex_mem_fullSubcomplex_iff _).1 hy.2)
  have hB := hE.1.trivialFibrations_toUnit_of_hasInitialEntry
    (C := modulePairs.bilinearFunctors.{w} sN rN s r sE rE) rfl (by
      rw [← hP.1, ← hP.2.choose, Category.assoc, Category.assoc, hT.1.comp_eq])
    ((bilinearRestriction hP).app _ x) fun y hy =>
      modulePairs.IsBilinearFunctor.hasInitialEntry hN.1 hM.1 hE.1 hN₀
        ((vertex_mem_fullSubcomplex_iff _).1 hy.2)
  have : Quasicategory (𝟙_ SSet.{u}) := ⟨fun _ _ _ _ _ => ⟨toUnit _, toUnit_unique _ _⟩⟩
  have := quasicategory_of_trivialFibrations hA
  have := quasicategory_of_trivialFibrations hB
  exact ⟨inferInstance, inferInstance, SSet.const x,
    areNaturallyEquivalent_of_comp_eq hA (toUnit_unique _ _),
    areNaturallyEquivalent_of_comp_eq hB (toUnit_unique _ _)⟩

end InfinityCat
