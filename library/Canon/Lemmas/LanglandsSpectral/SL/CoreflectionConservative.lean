import Canon.Lemmas.DerivedGeometry.BaseChange.QuasiIsoEdges
import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalLegs
import Canon.Lemmas.InfinityCat.CylinderComparison
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.LanglandsSpectral.SL.CoreflectionInert

/-!
# Restriction to the ground ring detects Cartesian edges

In a symmetric monoidal infinity-category invertibility is seen on the members, and an edge
between single modules over one algebra is invertible when its restriction to the ground ring is.
So restriction to the ground ring is conservative over each algebra; hence an edge over a map of
algebras that keeps the positions is Cartesian exactly when its restriction is invertible, and
restriction reflects coCartesian edges over inert maps.

## Main results

* `LanglandsSpectral.isIso_of_map_rho`: conservativity is seen on the members.
* `LanglandsSpectral.isIso_of_coreflection`: restriction to the ground ring is conservative.
* `LanglandsSpectral.isCartesianEdge_iff_isIso_coreflection`: the criterion.
* `LanglandsSpectral.isCoCartesianEdge_of_coreflection`: inert edges.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsSpectral

/-- An edge with the class of a composite of Cartesian edges is Cartesian. -/
theorem isCartesianEdge_of_homMk_comp {E S : SSet.{u}} [Quasicategory E] [Quasicategory S]
    {q : E ⟶ S} [InnerFibration q] {x y z : E _⦋0⦌} {f : Edge x y} {g : Edge y z} {w : Edge x z}
    (h : HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated =
      HomotopyCategory.homMk w.toTruncated)
    (hf : SSet.IsCartesianEdge q f.edge) (hg : SSet.IsCartesianEdge q g.edge) :
    SSet.IsCartesianEdge q w.edge := by
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff f g w).2 h
  have := IsCartesianEdge.long_of_triangle inferInstance c.simplex (c.d₀.symm ▸ hg)
    (c.d₂.symm ▸ hf)
  rwa [c.d₁] at this

/-- An edge with an invertible class is Cartesian. -/
theorem isCartesianEdge_of_isIso_homMk {E S : SSet.{u}} [Quasicategory E] [Quasicategory S]
    {q : E ⟶ S} [InnerFibration q] {x y : E _⦋0⦌} (e : Edge x y)
    (he : IsIso (HomotopyCategory.homMk e.toTruncated)) : SSet.IsCartesianEdge q e.edge :=
  isCartesianEdge_of_isInvertibleEdge inferInstance e
    ((isInvertibleEdge_iff_edge _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk e).2 he))

/-- A map of symmetric monoidal infinity-categories that keeps coCartesian edges over the `ρ^i`
is conservative over each set of points as soon as it is over one point. -/
theorem isIso_of_map_rho {C C' : SSet.{u}} [Quasicategory C] [Quasicategory C'] {p : C ⟶ NFin.{u}}
    {p' : C' ⟶ NFin.{u}} [hp : IsSymmetricMonoidal p] (F : C ⟶ C') (hF : F ≫ p' = p)
    (hρ : ∀ {x y : C _⦋0⦌} (e : Edge x y) {n : ℕ} (i : Fin n), IsCoCartesianEdge p e.edge →
      p.app _ e.edge = (NFin.rho.{u} n i).edge → IsCoCartesianEdge p' (F.app _ e.edge))
    (h₁ : ∀ {b b' : C _⦋0⦌} (r : Edge b b'),
      p.app _ r.edge = NFin.{u}.σ 0 (NFin.pt.{u} 1) →
      IsIso (HomotopyCategory.homMk (r.map F).toTruncated) →
        IsIso (HomotopyCategory.homMk r.toTruncated))
    {a a' : C _⦋0⦌} (l : Edge a a') {n : ℕ}
    (hl : p.app _ l.edge = NFin.{u}.σ 0 (NFin.pt.{u} n))
    (h : IsIso (HomotopyCategory.homMk (l.map F).toTruncated)) :
    IsIso (HomotopyCategory.homMk l.toTruncated) := by
  obtain ⟨T, hT, heq⟩ := hp.segal n
  have hcc := hp.isCoCartesianFibration
  refine isIso_homMk_of_pi_lift (D := FinPtd.{u}) hcc.1 hT heq l hl fun i => ?_
  obtain ⟨_, hl'⟩ := arrowBelow_eq_eqToHom (D := FinPtd.{u}) hl
  have ha : p.app _ a = NFin.pt.{u} n := by
    rw [← l.src_eq, δ_naturality_apply, hl]
    exact δ_comp_σ_succ_apply 0 _
  have ha' : p.app _ a' = NFin.pt.{u} n := by
    rw [← l.tgt_eq, δ_naturality_apply, hl]
    exact δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl _
  obtain ⟨E, hE₁, hEp, hEc⟩ := hcc.2 a (NFin.rho.{u} n i).edge
    ((NFin.rho n i).src_eq.trans ha.symm)
  obtain ⟨E', hE'₁, hE'p, hE'c⟩ := hcc.2 a' (NFin.rho.{u} n i).edge
    ((NFin.rho n i).src_eq.trans ha'.symm)
  let e : Edge a (C.δ 0 E) := Edge.mk E hE₁ rfl
  let e' : Edge a' (C.δ 0 E') := Edge.mk E' hE'₁ rfl
  have hb : ∀ {Z : C _⦋1⦌}, p.app _ Z = (NFin.rho.{u} n i).edge →
      p.app _ (C.δ 0 Z) = NFin.pt.{u} 1 := fun {Z} hZ => by
    rw [δ_naturality_apply, hZ, (NFin.rho n i).tgt_eq]
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk e'.toTruncated)
  obtain ⟨cf⟩ := (TwoCells.nonempty_compStruct_iff l e' f).2 hf.symm
  have hee := homEquiv_comp_eqToHom_of_edge_eq (D := FinPtd.{u}) (e.map p) (e'.map p)
    (ha.trans ha'.symm) ((hb hEp).trans (hb hE'p).symm) (hEp.trans hE'p.symm)
  obtain ⟨r, hr, ⟨cr⟩⟩ := IsCoCartesianEdge.exists_comp_eq (D := FinPtd.{u}) (e := e) hEc f
    (eqToHom (congrArg nerveEquiv ((hb hEp).trans (hb hE'p).symm)))
    (hee.trans ((congrArg (· ≫ _) hl'.symm).trans (arrowBelow_comp (D := FinPtd.{u}) cf)))
  have hrp : p.app _ r.edge = NFin.{u}.σ 0 (NFin.pt.{u} 1) := by
    have hr' := hb hEp
    have key : ∀ {x y : (nerve FinPtd.{u}) _⦋0⦌} (g : Edge x y) (hxy : x = y),
        nerve.homEquiv g = eqToHom (congrArg nerveEquiv hxy) →
          g.edge = (nerve FinPtd.{u}).σ 0 x := by
      rintro x y g rfl hg
      exact congrArg Edge.edge (nerve.homEquiv.injective (hg.trans (nerve.homEquiv_id _).symm))
    exact (key (r.map p) ((hb hEp).trans (hb hE'p).symm) hr).trans (congrArg _ hr')
  have hsq := HomotopyCategory.homMk_comp_homMk cr.toTruncated
  refine ⟨_, _, e, e', r, hEc, hE'c, hEp, hE'p, hrp, hsq.trans hf, h₁ r hrp ?_⟩
  have hFp : ∀ (Z : C _⦋1⦌), p'.app _ (F.app _ Z) = p.app _ Z := fun Z => by
    rw [← NatTrans.comp_app_apply, hF]
  obtain ⟨hla, hla'⟩ := arrowBelow_eq_eqToHom (D := FinPtd.{u}) (p := p') (e := l.map F)
    ((hFp _).trans hl)
  obtain ⟨hrb, hrb'⟩ := arrowBelow_eq_eqToHom (D := FinPtd.{u}) (p := p') (e := r.map F)
    ((hFp _).trans hrp)
  refine (SSet.isInvertibleEdge_iff_isIso_homMk _).1
    (IsCoCartesianEdge.isInvertibleEdge_of_square (D := FinPtd.{u}) (p := p') (e := e.map F)
      (e' := e'.map F) (hρ e i hEc hEp) (hρ e' i hE'c hE'p) hla hrb hla' hrb' ?_
      ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 h))
  exact ((mapHomotopyCategory ((truncation 2).map F)).map_comp _ _).symm.trans
    ((congrArg (mapHomotopyCategory ((truncation 2).map F)).map (hsq.trans hf)).trans
      ((mapHomotopyCategory ((truncation 2).map F)).map_comp _ _))

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {G : moduleFamily k ⟶ (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1})}
  {H : moduleFamily k ⊗ Δ[1] ⟶ moduleFamily k}

/-- A Cartesian edge from a complex that keeps the positions is final among such. -/
theorem isHoFinal_of_isCartesianEdge [Quasicategory (moduleFamily k)]
    [Quasicategory (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1})] 
    {X : (moduleFamily k) _⦋0⦌}
    {v : (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}) _⦋0⦌}
    (ε : Edge ((Mod (algebraVertex (groundSemifree k))).ι.app _ v) X)
    (hε : SSet.IsCartesianEdge (moduleFamilyProj k) ε.edge) {n : ℕ}
    (hn : (moduleFamilyToNFin k).app _ ε.edge = NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} n)) :
    IsHoFinal (Mod (algebraVertex (groundSemifree k))).ι ε := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : InnerFibration (lift (moduleFamilyToAlgebra k) (moduleFamilyToNFin k)) :=
    innerFibration_moduleFamilyProj k
  refine overObjects.bijective_map_comp_of_isStronglyFinal (isStronglyFinal_pointOfEdge_fibre
    (p := moduleFamilyToAlgebra k) (isStronglyInitial_groundSemifree k) ε hε
    ((isInvertibleEdge_iff_edge _).2 ?_))
  refine ⟨(Edge.InvStruct.invStructId (NFin.pt.{u + 1} n)).ofEq ?_⟩
  exact hn.symm

variable (hH₀ : ι₀ ≫ H = G ≫ (Mod (algebraVertex (groundSemifree k))).ι) (hH₁ : ι₁ ≫ H = 𝟙 _)
  (hHq : H ≫ moduleFamilyToNFin k = fst _ _ ≫ moduleFamilyToNFin k)
  (hH : ∀ x, SSet.IsCartesianEdge (moduleFamilyProj k) (homotopyTrace H x))

omit [Algebra ℚ k] in
include hHq in
/-- A component keeps the positions. -/
theorem component_keeps_positions {x : (moduleFamily k) _⦋0⦌} {n : ℕ}
    (hn : (moduleFamilyToNFin k).app _ x = NFin.pt.{u + 1} n) :
    (moduleFamilyToNFin k).app _ (MapEdge.component H hH₀ hH₁ x).edge =
      NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} n) := by
  show (moduleFamilyToNFin k).app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) = _
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hHq, component_fst_comp, hn]

include hHq hH in
/-- The component at an object is final. -/
theorem isHoFinal_component [Quasicategory (moduleFamily k)]
    [Quasicategory (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1})] 
    {x : (moduleFamily k) _⦋0⦌} {n : ℕ}
    (hn : (moduleFamilyToNFin k).app _ x = NFin.pt.{u + 1} n) :
    IsHoFinal (Mod (algebraVertex (groundSemifree k))).ι (MapEdge.component H hH₀ hH₁ x) :=
  isHoFinal_of_isCartesianEdge _ (hH x) (component_keeps_positions hH₀ hH₁ hHq hn)

include hH₀ hH₁ hHq hH in
/-- An edge of single modules with invertible restriction, over one algebra, is invertible. -/
theorem isIso_single_of_coreflection [Quasicategory (moduleFamily k)]
    [Quasicategory (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1})]
    {b b' : (moduleFamily k) _⦋0⦌} (r : Edge b b') {A : (DGAlgebra k) _⦋0⦌}
    (hA : (moduleFamilyToAlgebra k).app _ r.edge = (DGAlgebra k).σ 0 A)
    (hN : (moduleFamilyToNFin k).app _ r.edge = NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1))
    (hG : IsIso (HomotopyCategory.homMk (r.map G).toTruncated)) :
    IsIso (HomotopyCategory.homMk r.toTruncated) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have hproj := innerFibration_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hproj
  have hone : InnerFibration (moduleOneProj k) :=
    ⟨MorphismProperty.of_isPullback (isPullback_moduleOneProj (k := k)) hproj.mem⟩
  obtain ⟨X, Y, g, hg⟩ := SemifreePair.exists_edgeOne_eq
    (⟨r.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hN⟩ : (singleModules k : SSet.{u + 1}) _⦋1⦌)
  have hg' : SemifreePair.edge g = r.edge := congrArg Subtype.val hg
  let P := SemifreePair.toFamily k
  obtain rfl : b = P.app (op ⦋0⦌) (nerveEquiv.symm X) :=
    r.src_eq.symm.trans ((congrArg _ hg'.symm).trans ((nerve.edgeMk g).map P).src_eq)
  obtain rfl : b' = P.app (op ⦋0⦌) (nerveEquiv.symm Y) :=
    r.tgt_eq.symm.trans ((congrArg _ hg'.symm).trans ((nerve.edgeMk g).map P).tgt_eq)
  obtain rfl : r = (nerve.edgeMk g).map P := Edge.ext hg'.symm
  let φ := fromGround X.alg.1
  obtain ⟨M, q, hq⟩ := DGModule.exists_semifree_resolution
    (X.module.toDGModule.restrictScalars φ.hom)
  let X₀ : SemifreePair k := ⟨groundSemifree k, M⟩
  let qp : X₀ ⟶ X := ⟨φ.hom, q⟩
  have hres := SemifreePair.restrictionEdge_eq_edge (R := groundSemifree k) (Y := X) φ M q
  have hqC : SSet.IsCartesianEdge (moduleFamilyProj k) (SemifreePair.edge qp) := by
    rw [← hres]
    exact isCartesianEdge_restrictionEdge _ _ _ fun _ => hq
  let ι := (Mod (algebraVertex (groundSemifree k))).ι
  let a : (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨P.app (op ⦋0⦌) (nerveEquiv.symm X₀), mem_fibre_of_app_eq (𝟙 _) (by
      refine ((congrArg ((moduleFamilyToAlgebra k).app _)
        ((nerve.edgeMk qp).map P).src_eq.symm).trans
        ((δ_naturality_apply (moduleFamilyToAlgebra k) 1 _).trans ?_)).trans
          (Functor.map_id_apply (DGAlgebra k) (op ⦋0⦌) _).symm
      show (DGAlgebra k).δ 1 ((moduleFamilyToAlgebra k).app _ (SemifreePair.edge qp)) = _
      rw [← hres, moduleFamilyToAlgebra_restrictionEdge]
      exact (algebraEdge (R := groundSemifree k) φ).src_eq)⟩
  let eq : Edge (ι.app _ a) (P.app (op ⦋0⦌) (nerveEquiv.symm X)) := (nerve.edgeMk qp).map P
  have hpt : ∀ Z : SemifreePair k,
      (moduleFamilyToNFin k).app _ (P.app (op ⦋0⦌) (nerveEquiv.symm Z)) = NFin.pt.{u + 1} 1 :=
      fun Z => by
    exact (congrArg (fun F : nerve (SemifreePair k) ⟶ NFin.{u + 1} =>
      F.app (op ⦋0⦌) (nerveEquiv.symm Z))
      (SemifreePair.toFamily_comp_toNFin (k := k))).trans rfl
  have heq : IsHoFinal ι eq := isHoFinal_of_isCartesianEdge eq hqC (n := 1) (by
    show (P ≫ moduleFamilyToNFin k).app _ _ = _
    exact (congrArg (fun F : nerve (SemifreePair k) ⟶ NFin.{u + 1} => F.app _ _)
      (SemifreePair.toFamily_comp_toNFin (k := k))).trans (InfinityCat.const_app_one _ _))
  obtain ⟨s, hs, hs'⟩ := exists_iso_of_final ι heq
    (isHoFinal_component hH₀ hH₁ hHq hH (hpt X))
  obtain ⟨v, hv⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (V := (truncation 2).obj (moduleFamily k)) (s.map ι).toTruncated ≫
      HomotopyCategory.homMk (V := (truncation 2).obj (moduleFamily k))
        ((((nerve.edgeMk g).map P).map G).map ι).toTruncated)
  have hsι : IsIso (HomotopyCategory.homMk (s.map ι).toTruncated) := isIso_homMk_map ι s
  have hgι : IsIso (HomotopyCategory.homMk ((((nerve.edgeMk g).map P).map G).map ι).toTruncated) :=
    isIso_homMk_map ι (((nerve.edgeMk g).map P).map G)
  have hvC : SSet.IsCartesianEdge (moduleFamilyProj k) v.edge :=
    isCartesianEdge_of_isIso_homMk v (by rw [hv]; exact IsIso.comp_isIso' hsι hgι)
  have hclass : HomotopyCategory.homMk v.toTruncated ≫
      HomotopyCategory.homMk (MapEdge.component H hH₀ hH₁
        (P.app (op ⦋0⦌) (nerveEquiv.symm Y))).toTruncated =
        HomotopyCategory.homMk ((nerve.edgeMk (qp ≫ g)).map P).toTruncated := by
    have hsquare := homMk_component_square H hH₀ hH₁ ((nerve.edgeMk g).map P)
    obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff qp g (qp ≫ g)).2 rfl
    refine Eq.trans ?_ (HomotopyCategory.homMk_comp_homMk (c.map P).toTruncated)
    refine (congrArg (· ≫ _) hv).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hsquare.symm).trans ((Category.assoc _ _ _).symm.trans ?_)))
    exact congrArg (· ≫ _) hs'
  have hcomp : SSet.IsCartesianEdge (moduleFamilyProj k) (SemifreePair.edge (qp ≫ g)) :=
    isCartesianEdge_of_homMk_comp hclass hvC (hH _)
  have hbase : ∀ {e : (singleModules k : SSet.{u + 1}) _⦋1⦌},
      SSet.IsCartesianEdge (moduleFamilyProj k) e.1 →
        SSet.IsCartesianEdge (moduleOneProj k) e := fun {e} he => by
    have : (opFunctor.{u + 1}).IsEquivalence := opEquivalence.isEquivalence_functor
    rw [isCartesianEdge_iff_isCoCartesianEdge_op] at he ⊢
    exact IsCoCartesianEdge.of_isPullback
      ((isPullback_moduleOneProj (k := k)).map opFunctor) he
  have hqg := (SemifreePair.isCartesianEdge_edgeOne_iff (qp ≫ g)).1 (hbase hcomp)
  have hgq : DGModule.quasiIsomorphisms X.alg.1.obj (DGModuleOver.Hom.map g) :=
    DGModule.of_quasiIsomorphisms_restrictHom φ.hom
      ((DGModule.quasiIsomorphisms _).of_precomp q
        (DGModule.restrictHom φ.hom (DGModuleOver.Hom.map g)) hq.quasiIsomorphisms hqg)
  have hinv := IsCartesianEdge.isInvertibleEdge_of_degenerate hone
    (Edge.mk' (SemifreePair.edgeOne g)) ((SemifreePair.isCartesianEdge_edgeOne_iff g).2 hgq)
    (s := A) hA
  have : Quasicategory (singleModules k : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (moduleOneProj k)
  have := isIso_homMk_map (singleModules k).ι (Edge.mk' (SemifreePair.edgeOne g))
    (h := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 hinv))
  exact (SSet.isInvertibleEdge_iff_isIso_homMk _).1
    ((SSet.isInvertibleEdge_iff_isIso_homMk
      ((Edge.mk' (SemifreePair.edgeOne g)).map (singleModules k).ι)).2 this)

include hH₀ hH₁ hHq hH in
/-- **Restriction to the ground ring is conservative over each algebra.** -/
theorem isIso_of_coreflection [Quasicategory (moduleFamily k)]
    [Quasicategory (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1})]
    {a a' : (moduleFamily k) _⦋0⦌} (l : Edge a a') {A : (DGAlgebra k) _⦋0⦌} {n : ℕ}
    (hA : (moduleFamilyToAlgebra k).app _ l.edge = (DGAlgebra k).σ 0 A)
    (hN : (moduleFamilyToNFin k).app _ l.edge = NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} n))
    (hG : IsIso (HomotopyCategory.homMk (l.map G).toTruncated)) :
    IsIso (HomotopyCategory.homMk l.toTruncated) := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq A
  let M := Mod (algebraVertex R)
  have : Quasicategory (M : SSet.{u + 1}) := Prestack.quasicategory_mod _
  have hmem : l.edge ∈ M.obj (op ⦋1⦌) := mem_fibre_of_app_eq (SimplexCategory.σ 0) hA
  have hends : ∀ i : Fin 2, (moduleFamily k).δ i l.edge ∈ M.obj (op ⦋0⦌) := fun i =>
    M.map (SimplexCategory.δ i).op hmem
  let a₁ : (M : SSet.{u + 1}) _⦋0⦌ := ⟨(moduleFamily k).δ 1 l.edge, hends 1⟩
  let a₂ : (M : SSet.{u + 1}) _⦋0⦌ := ⟨(moduleFamily k).δ 0 l.edge, hends 0⟩
  let z : (M : SSet.{u + 1}) _⦋1⦌ := ⟨l.edge, hmem⟩
  let l₁ : Edge a₁ a₂ := Edge.mk z rfl rfl
  have hsm := isSymmetricMonoidal_modProj R
  have hl₁ : IsIso (HomotopyCategory.homMk ((l₁.map M.ι).map G).toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1 (by
      have h := (SSet.isInvertibleEdge_iff_isIso_homMk (l.map G)).2 hG
      exact h)
  have key := isIso_of_map_rho (p := modProj (algebraVertex R))
    (p' := modProj (algebraVertex (groundSemifree k))) (M.ι ≫ G)
    (by rw [Category.assoc, vectProj_coreflection hH₀ hHq]; rfl)
    (fun {x y} e {m} i he hρ => isCoCartesianEdge_coreflection_rho hH₀ hH₁ hHq hH (e.map M.ι)
      ((Straightening.isCoCartesianEdge_app_iff_of_isPullback
        (isCoCartesianFibration_moduleFamilyProj k) (Prestack.isPullback_mod _) _).2 he)
      (eq_σ_of_mem_fibre e.edge.2) hρ)
    (fun {b b'} r hr hi => by
      have h := isIso_single_of_coreflection hH₀ hH₁ hHq hH (r.map M.ι)
        (eq_σ_of_mem_fibre r.edge.2) hr hi
      have := SemifreePair.innerFibration_toAlgebra (k := k)
      obtain ⟨f, hf, hfi⟩ := exists_invertible_fibre_edge (q := moduleFamilyToAlgebra k)
        (f := r.map M.ι) ((isInvertibleEdge_iff_isIso_class _).2 h) (eq_σ_of_mem_fibre r.edge.2)
      exact (isInvertibleEdge_iff_isIso_class _).1
        (isInvertibleEdge_of_edge_eq (f := Edge.mk' f) (Subtype.ext hf) hfi))
    l₁ hN hl₁
  have := isIso_homMk_map M.ι l₁ (h := key)
  exact (SSet.isInvertibleEdge_iff_isIso_homMk _).1 (by
    have h := (SSet.isInvertibleEdge_iff_isIso_homMk (l₁.map M.ι)).2 this
    exact h)

include hH₀ hH₁ hHq hH in
/-- An edge that keeps the positions is Cartesian exactly when its restriction is invertible. -/
theorem isCartesianEdge_iff_isIso_coreflection [Quasicategory (moduleFamily k)]
    [Quasicategory (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1})]
    {x y : (moduleFamily k) _⦋0⦌} (e : Edge x y) {n : ℕ}
    (hN : (moduleFamilyToNFin k).app _ e.edge = NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} n)) :
    SSet.IsCartesianEdge (moduleFamilyProj k) e.edge ↔
      IsIso (HomotopyCategory.homMk (e.map G).toTruncated) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  let ι := (Mod (algebraVertex (groundSemifree k))).ι
  have hy : (moduleFamilyToNFin k).app _ y = NFin.pt.{u + 1} n := by
    rw [← e.tgt_eq, δ_naturality_apply, hN]
    exact δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl _
  have hx : (moduleFamilyToNFin k).app _ x = NFin.pt.{u + 1} n := by
    rw [← e.src_eq, δ_naturality_apply, hN]
    exact δ_comp_σ_succ_apply 0 _
  have hiso : ∀ {z : (moduleFamily k) _⦋0⦌} (c : Edge z y),
      (moduleFamilyToNFin k).app _ c.edge = NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} n) →
      SSet.IsCartesianEdge (moduleFamilyProj k) c.edge →
        IsIso (HomotopyCategory.homMk (c.map G).toTruncated) := fun {z} c hc hcC => by
    have hz : (moduleFamilyToNFin k).app _ z = NFin.pt.{u + 1} n := by
      rw [← c.src_eq, δ_naturality_apply, hc]
      exact δ_comp_σ_succ_apply 0 _
    let tz : Edge (ι.app _ (G.app _ z)) z := MapEdge.component H hH₀ hH₁ z
    obtain ⟨w, hw⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk (V := (truncation 2).obj (moduleFamily k)) tz.toTruncated ≫
        HomotopyCategory.homMk c.toTruncated)
    obtain ⟨cw⟩ := (TwoCells.nonempty_compStruct_iff tz c w).2 hw.symm
    have hwN : (moduleFamilyToNFin k).app _ w.edge = NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} n) := by
      obtain ⟨h₁, h₁'⟩ := arrowBelow_eq_eqToHom (D := FinPtd.{u + 1})
        (component_keeps_positions hH₀ hH₁ hHq hz)
      obtain ⟨h₂, h₂'⟩ := arrowBelow_eq_eqToHom (D := FinPtd.{u + 1}) hc
      have h₃ := arrowBelow_comp (D := FinPtd.{u + 1}) (p := moduleFamilyToNFin k) cw
      have h₄ := ((congrArg₂ (fun a b => a ≫ b) h₁' h₂').symm.trans h₃).symm.trans
        (eqToHom_trans _ _)
      refine (congrArg Edge.edge (nerve.homEquiv.symm_apply_apply
        (w.map (moduleFamilyToNFin k))).symm).trans ?_
      show (nerve.homEquiv.symm (arrowBelow (D := FinPtd.{u + 1}) (moduleFamilyToNFin k) w)).edge =
        _
      rw [h₄]
      have key : ∀ {a b : (nerve FinPtd.{u + 1}) _⦋0⦌} (h : a = b),
          (nerve.homEquiv.symm (eqToHom (congrArg nerveEquiv h))).edge =
            (nerve FinPtd.{u + 1}).σ 0 a := by
        rintro a b rfl
        exact congrArg Edge.edge (nerve.homEquiv.symm_apply_eq.2 (nerve.homEquiv_id _).symm)
      refine (key (h₂.trans h₁).symm).trans (congrArg _ ?_)
      exact (congrArg ((moduleFamilyToNFin k).app _) tz.src_eq.symm).trans
        ((δ_naturality_apply (moduleFamilyToNFin k) 1 _).trans
          ((congrArg _ (component_keeps_positions hH₀ hH₁ hHq hz)).trans (δ_comp_σ_succ_apply 0 _)))
    have hfw := isHoFinal_of_isCartesianEdge w
      (isCartesianEdge_of_homMk_comp hw.symm (hH z) hcC) hwN
    have hfy := isHoFinal_component hH₀ hH₁ hHq hH hy
    obtain ⟨s, hs, hs'⟩ := exists_iso_of_final ι hfw hfy
    have : HomotopyCategory.homMk (c.map G).toTruncated = HomotopyCategory.homMk s.toTruncated :=
      (hfy _).1 ((homMk_component_square H hH₀ hH₁ c).symm.trans (hw.symm.trans hs'.symm))
    rw [this]
    exact hs
  refine ⟨hiso e hN, fun he => ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y : SemifreeTuple k, tupleVertex Y = y :=
    ⟨tupleOf y, (CoherentNerve.eq_vertexOf_obj.{u} (C := (moduleTuples k).Obj) y).symm⟩
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((moduleFamilyToAlgebra k).app _ x)
  have hYA : (moduleFamilyToAlgebra k).app _ y = algebraVertex Y.alg := by
    rw [← hY]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (CoherentNerve.ofNerve_comp_mapOfEnriched.{u, u + 1} (moduleTuplesToAlgebras k)) (op ⦋0⦌))
        (ComposableArrows.mk₀ (C := (moduleTuples k).Obj) Y)).trans (congrArg
          ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
            (ComposableArrows.ext₀ rfl))
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq (R := R) (S := Y.alg) (Edge.mk
    ((moduleFamilyToAlgebra k).app _ e.edge)
    ((δ_naturality_apply (moduleFamilyToAlgebra k) 1 _).symm.trans
      ((congrArg _ e.src_eq).trans hR.symm))
    ((δ_naturality_apply (moduleFamilyToAlgebra k) 0 _).symm.trans
      ((congrArg _ e.tgt_eq).trans hYA)))
  obtain ⟨C, hC₁, hC₂, hC₀, hCc, -⟩ := exists_cartesianEdge_restriction (R := R) Y φ
  have hCN : (moduleFamilyToNFin k).app _ C = NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} n) := by
    rw [hC₂]
    have hn : n = Y.index.card := by
      have h := congrArg (fun z : NFin.{u + 1} _⦋0⦌ => (z.obj 0).card)
        (hy.symm.trans ((congrArg ((moduleFamilyToNFin k).app _) hY.symm).trans
          (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k) 0
            (ComposableArrows.mk₀ Y))))
      exact h
    subst hn
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hCA : (moduleFamilyToAlgebra k).app _ C = (moduleFamilyToAlgebra k).app _ e.edge :=
    hC₁.trans hφ
  let t : (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) _⦋2⦌ :=
    ((DGAlgebra k).σ 0 ((moduleFamilyToAlgebra k).app _ e.edge),
      NFin.{u + 1}.σ 0 (NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} n)))
  obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := IsCartesianEdge.exists_two_simplex hCc e.edge
    (e.tgt_eq.trans (hY.symm.trans hC₀.symm)) t
    (Prod.ext ((δ_comp_σ_self_apply (S := DGAlgebra k) (n := 1) 0 _).trans hCA.symm)
      ((δ_comp_σ_self_apply (S := NFin.{u + 1}) (n := 1) 0 _).trans hCN.symm))
    (Prod.ext (δ_comp_σ_succ_apply (S := DGAlgebra k) (n := 1) 0 _)
      ((δ_comp_σ_succ_apply (S := NFin.{u + 1}) (n := 1) 0 _).trans hN.symm))
  let c : Edge ((moduleFamily k).δ 1 C) y := Edge.mk C rfl (hC₀.trans hY)
  let w : Edge x ((moduleFamily k).δ 1 C) := Edge.mk ((moduleFamily k).δ 2 σ)
    ((δ_comp_δ_self_apply (i := (1 : Fin 2)) σ).symm.trans
      ((congrArg _ hσ₁).trans e.src_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) σ).trans
      (congrArg _ hσ₀))
  have hcomp := HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (e₀₁ := w) (e₁₂ := c) (e₀₂ := e) σ rfl hσ₀ hσ₁).toTruncated
  have hwp : (moduleFamilyProj k).app _ w.edge =
      (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}).δ 2 t :=
    (δ_naturality_apply (moduleFamilyProj k) 2 σ).trans (congrArg _ hσ)
  have hwA : (moduleFamilyToAlgebra k).app _ w.edge =
      (DGAlgebra k).σ 0 ((DGAlgebra k).δ 1 ((moduleFamilyToAlgebra k).app _ e.edge)) :=
    (congrArg Prod.fst hwp).trans
      (δ_comp_σ_of_gt_apply (S := DGAlgebra k) (n := 0) (i := 1) (j := 0) (by decide) _)
  have hwN : (moduleFamilyToNFin k).app _ w.edge = NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} n) :=
    (congrArg Prod.snd hwp).trans
      ((δ_comp_σ_of_gt_apply (S := NFin.{u + 1}) (n := 0) (i := 1) (j := 0) (by decide) _).trans
        (congrArg _ (δ_comp_σ_succ_apply (S := NFin.{u + 1}) (n := 0) 0 _)))
  have hGc : IsIso (HomotopyCategory.homMk (c.map G).toTruncated) := hiso c hCN hCc
  have hGw : IsIso (HomotopyCategory.homMk (w.map G).toTruncated) := by
    have h := ((mapHomotopyCategory ((truncation 2).map G)).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory ((truncation 2).map G)).map hcomp)
    have : IsIso (HomotopyCategory.homMk (w.map G).toTruncated ≫
        HomotopyCategory.homMk (c.map G).toTruncated) := by
      rw [show HomotopyCategory.homMk (w.map G).toTruncated ≫
        HomotopyCategory.homMk (c.map G).toTruncated =
          HomotopyCategory.homMk (e.map G).toTruncated from h]
      exact he
    exact IsIso.of_isIso_comp_right _ (HomotopyCategory.homMk (c.map G).toTruncated)
  exact isCartesianEdge_of_homMk_comp hcomp
    (isCartesianEdge_of_isIso_homMk w (isIso_of_coreflection hH₀ hH₁ hHq hH w hwA hwN hGw)) hCc

include hH₀ hH₁ hHq hH in
/-- **Restriction reflects coCartesian edges over inert maps.** -/
theorem isCoCartesianEdge_of_coreflection [Quasicategory (moduleFamily k)]
    [Quasicategory (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1})]
    {x y : (moduleFamily k) _⦋0⦌} (e : Edge x y) {A : (DGAlgebra k) _⦋0⦌}
    (hA : (moduleFamilyToAlgebra k).app _ e.edge = (DGAlgebra k).σ 0 A)
    (hinert : NFin.IsInertEdge ((moduleFamilyToNFin k).app _ e.edge))
    (he : IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k))) (G.app _ e.edge)) :
    IsCoCartesianEdge (moduleFamilyProj k) e.edge := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have hcc := isCoCartesianFibration_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hcc.1
  have hyA : (moduleFamilyToAlgebra k).app _ y = A := by
    rw [← e.tgt_eq, δ_naturality_apply, hA]
    exact δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl _
  obtain ⟨⟨m⟩, ⟨n⟩, α, hα⟩ := ComposableArrows.mk₁_surjective
    ((moduleFamilyToNFin k).app _ e.edge)
  have hyN : (moduleFamilyToNFin k).app _ y = NFin.pt.{u + 1} n := by
    rw [← e.tgt_eq, δ_naturality_apply]
    exact (congrArg _ hα).trans (nerve.edgeMk α).tgt_eq
  obtain ⟨L, hL₁, hLp, hL⟩ := hcc.2 x ((moduleFamilyProj k).app _ e.edge)
    (((δ_naturality_apply (moduleFamilyProj k) 1 _).symm.trans (congrArg _ e.src_eq)))
  let t : (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) _⦋2⦌ :=
    (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}).σ 1 ((moduleFamilyProj k).app _ e.edge)
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hL.exists_two_simplex e.edge (e.src_eq.trans hL₁.symm) t
    ((δ_comp_σ_succ_apply 1 _).trans hLp.symm) (δ_comp_σ_self_apply 1 _)
  let l : Edge x ((moduleFamily k).δ 0 L) := Edge.mk L hL₁ rfl
  let v : Edge ((moduleFamily k).δ 0 L) y := Edge.mk ((moduleFamily k).δ 0 σ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm.trans
      (congrArg ((moduleFamily k).δ 0) hσ₂))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans
      ((congrArg ((moduleFamily k).δ 0) hσ₁).trans e.tgt_eq))
  have hvp : (moduleFamilyProj k).app _ v.edge =
      (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}).σ 0 (A, NFin.pt.{u + 1} n) := by
    refine ((δ_naturality_apply (moduleFamilyProj k) 0 σ).trans (congrArg _ hσ)).trans
      ((δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).trans (congrArg _ ?_))
    refine (δ_naturality_apply (moduleFamilyProj k) 0 _).symm.trans ?_
    rw [e.tgt_eq]
    exact Prod.ext hyA hyN
  have hcomp := HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (e₀₁ := l) (e₁₂ := v) (e₀₂ := e) σ hσ₂ rfl hσ₁).toTruncated
  have hGl : IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k))) (G.app _ L) :=
    isCoCartesianEdge_coreflection hH₀ hH₁ hHq hH L hL ((congrArg Prod.fst hLp).trans hA)
      (by rw [show (moduleFamilyToNFin k).app _ L = _ from congrArg Prod.snd hLp]; exact hinert)
  have hGp := vectProj_coreflection hH₀ hHq
  obtain ⟨hb, hb'⟩ := arrowBelow_eq_eqToHom (D := FinPtd.{u + 1})
    (p := modProj (algebraVertex (groundSemifree k))) (e := v.map G)
    (s := NFin.pt.{u + 1} n) (by
      show (modProj _).app _ (G.app _ v.edge) = _
      rw [← NatTrans.comp_app_apply, hGp]
      exact congrArg Prod.snd hvp)
  have hGv : IsIso (HomotopyCategory.homMk (v.map G).toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1
      (IsCoCartesianEdge.isInvertibleEdge_of_square (D := FinPtd.{u + 1})
        (e := l.map G) (e' := e.map G) (l := Edge.id (G.app _ x)) hGl he rfl hb
        ((arrowBelow_id (D := FinPtd.{u + 1}) _).trans rfl) hb'
        (((mapHomotopyCategory ((truncation 2).map G)).map_comp _ _).symm.trans
          ((congrArg (mapHomotopyCategory ((truncation 2).map G)).map hcomp).trans
            ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _)).symm))
        ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 (by
          rw [show HomotopyCategory.homMk (Edge.id (G.app _ x)).toTruncated = 𝟙 _ from
            HomotopyCategory.homMk_id _]
          infer_instance)))
  have hv := isIso_of_coreflection hH₀ hH₁ hHq hH v (congrArg Prod.fst hvp)
    (congrArg Prod.snd hvp) hGv
  have := IsCoCartesianEdge.long_of_triangle hcc.1 σ (hσ₂.symm ▸ hL)
    (isCoCartesianEdge_of_isInvertibleEdge hcc.1 v ((SSet.isInvertibleEdge_iff_isIso_homMk v).2 hv))
  rwa [hσ₁] at this

end LanglandsSpectral

end
