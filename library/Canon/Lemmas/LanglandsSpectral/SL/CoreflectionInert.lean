import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.NegatedSheavesEdge
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.FreeModuleArrowsRestriction
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalLegs
import Canon.Lemmas.LanglandsSpectral.SL.FinalSquares
import Canon.Lemmas.LanglandsSpectral.SL.ModuleCoreflection

/-!
# Restriction to the ground ring commutes with members

Restriction of scalars to the ground ring of a tuple of modules is taken member by member.  So a
coreflection of the family of modules onto the complexes by Cartesian edges carries coCartesian
edges over inert maps of positions to coCartesian edges.

## Main results

* `LanglandsSpectral.exists_comparison_of_isCoCartesianEdge`.
* `LanglandsSpectral.isCoCartesianEdge_of_legs`.
* `LanglandsSpectral.isCoCartesianEdge_coreflection_rho`: the case of the projections `ρ^i`.
* `LanglandsSpectral.isCoCartesianEdge_coreflection`: inert maps.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

/-- Two coCartesian edges with one source over one edge differ by an invertible edge. -/
theorem exists_comparison_of_isCoCartesianEdge {X S : SSet.{u}} [Quasicategory X]
    [Quasicategory S] {p : X ⟶ S} [InnerFibration p] {a b b₁ : X _⦋0⦌} (e : Edge a b)
    (e₁ : Edge a b₁) (he : IsCoCartesianEdge p e.edge) (he₁ : IsCoCartesianEdge p e₁.edge)
    (h : p.app _ e.edge = p.app _ e₁.edge) :
    ∃ v : Edge b b₁, IsIso (HomotopyCategory.homMk v.toTruncated) ∧
      HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk v.toTruncated =
        HomotopyCategory.homMk e₁.toTruncated := by
  obtain ⟨σ, h₂, h₁, hσ⟩ := he.exists_two_simplex e₁.edge (e₁.src_eq.trans e.src_eq.symm)
    (S.σ 1 (p.app _ e.edge)) (δ_comp_σ_succ_apply 1 _) ((δ_comp_σ_self_apply 1 _).trans h)
  let v : Edge b b₁ := Edge.mk (X.δ 0 σ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm.trans
      ((congrArg (X.δ 0) h₂).trans e.tgt_eq))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans ((congrArg (X.δ 0) h₁).trans e₁.tgt_eq))
  have hv : IsCoCartesianEdge p v.edge :=
    IsCoCartesianEdge.second_of_triangle inferInstance σ (h₂.symm ▸ he) (h₁.symm ▸ he₁)
  obtain ⟨I⟩ := hv.invStruct_of_degenerate (s := S.δ 0 (p.app _ e.edge))
    ((δ_naturality_apply p 0 σ).trans ((congrArg _ hσ).trans
      (δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _)))
  exact ⟨v, (SSet.isInvertibleEdge_iff_isIso_homMk v).1 ⟨I.ofEq rfl⟩,
    HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk σ h₂ rfl h₁).toTruncated⟩

/-- Detection of coCartesian edges along legs with jointly invertible associated functors, with
the image of the target named. -/
theorem isCoCartesianEdge_of_legs {D : Type u} [Category.{0} D] {X : SSet.{u}} [Quasicategory X]
    {p : X ⟶ nerve D} (hp : IsCoCartesianFibration p) {ι : Type} {a b : X _⦋0⦌} (e : Edge a b)
    {s : (nerve D) _⦋0⦌} (hs : p.app _ b = s) {t : ι → (nerve D) _⦋0⦌} {φ : ∀ i, Edge s (t i)}
    {F : ∀ i, (fibre p s : SSet.{u}) ⟶ fibre p (t i)}
    (hF : ∀ i, IsAssociatedFunctor p (φ i) (F i)) (hE : IsEquivalence (Limits.Pi.lift F))
    (h : ∀ i, ∃ (c : X _⦋0⦌) (g : Edge b c) (f : Edge a c), IsCoCartesianEdge p g.edge ∧
      p.app _ g.edge = (φ i).edge ∧ Nonempty (Edge.CompStruct e g f) ∧
      IsCoCartesianEdge p f.edge) :
    IsCoCartesianEdge p e.edge := by
  subst hs
  exact IsCoCartesianEdge.of_pi_lift hp e hF hE h

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- The positions of a coreflected edge. -/
theorem vectProj_coreflection
    {G : moduleFamily k ⟶ (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1})}
    {H : moduleFamily k ⊗ Δ[1] ⟶ moduleFamily k}
    (hH₀ : ι₀ ≫ H = G ≫ (Mod (algebraVertex (groundSemifree k))).ι)
    (hHq : H ≫ moduleFamilyToNFin k = fst _ _ ≫ moduleFamilyToNFin k) :
    G ≫ modProj (algebraVertex (groundSemifree k)) = moduleFamilyToNFin k := by
  rw [modProj, ← Category.assoc, ← hH₀, Category.assoc, hHq, ι₀_fst_assoc]

/-- **Restriction to the ground ring commutes with the projection to a member.** -/
theorem isCoCartesianEdge_coreflection_rho
    {G : moduleFamily k ⟶ (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1})}
    {H : moduleFamily k ⊗ Δ[1] ⟶ moduleFamily k}
    (hH₀ : ι₀ ≫ H = G ≫ (Mod (algebraVertex (groundSemifree k))).ι) (hH₁ : ι₁ ≫ H = 𝟙 _)
    (hHq : H ≫ moduleFamilyToNFin k = fst _ _ ≫ moduleFamilyToNFin k)
    (hH : ∀ x, SSet.IsCartesianEdge (moduleFamilyProj k) (homotopyTrace H x))
    {x y : (moduleFamily k) _⦋0⦌} {A : (DGAlgebra k) _⦋0⦌} {n : ℕ} {i : Fin n} (e : Edge x y)
    (he : IsCoCartesianEdge (moduleFamilyProj k) e.edge)
    (heA : (moduleFamilyToAlgebra k).app _ e.edge = (DGAlgebra k).σ 0 A)
    (heρ : (moduleFamilyToNFin k).app _ e.edge = (NFin.rho.{u + 1} n i).edge) :
    IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k))) (G.app _ e.edge) := by
  have := quasicategory_moduleFamily (k := k)
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have hq := innerFibration_moduleFamilyProj k
  have : InnerFibration (lift (moduleFamilyToAlgebra k) (moduleFamilyToNFin k)) := hq
  have : Quasicategory (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}) :=
    Prestack.quasicategory_mod _
  have : Quasicategory (fibre (moduleFamilyToAlgebra k) (algebraVertex (groundSemifree k)) :
      SSet.{u + 1}) := Prestack.quasicategory_mod _
  -- the source as a tuple
  obtain ⟨⟨R', ⟨m⟩, M'⟩, rfl⟩ : ∃ Y : SemifreeTuple k, tupleVertex Y = x :=
    ⟨tupleOf x, (CoherentNerve.eq_vertexOf_obj.{u} (C := (moduleTuples k).Obj) x).symm⟩
  obtain rfl : m = n := congrArg (fun z : NFin.{u + 1} _⦋0⦌ => (z.obj 0).card)
    ((congrArg ((moduleFamilyToNFin k).app _) e.src_eq.symm).trans
      ((δ_naturality_apply (moduleFamilyToNFin k) 1 e.edge).trans
        ((congrArg _ heρ).trans (NFin.rho.{u + 1} n i).src_eq)))
  let φ := fromGround R'.1
  choose M q hq' using fun a => DGModule.exists_semifree_resolution
    ((M' a).toDGModule.restrictScalars φ.hom)
  let N := CoherentNerve.ofNerve (moduleTuples k).Obj
  let arr {X Y : (moduleTuples k).Obj} (f : X ⟶ Y) := (nerve.edgeMk f).map N
  let f : @Quiver.Hom (moduleTuples k).Obj _ (tupleOn (groundSemifree k) m M) (tupleOn R' m M') :=
    restrictionHom (R := groundSemifree k) (Y := tupleOn R' m M') φ M q
  let f' : @Quiver.Hom (moduleTuples k).Obj _ (oneTuple (groundSemifree k) (M i))
      (oneTuple R' (M' i)) :=
    restrictionHom (R := groundSemifree k) (Y := oneTuple R' (M' i)) φ (fun _ => M i) (fun _ => q i)
  have hsq : f ≫ memberHom R' m i M' = memberHom (groundSemifree k) m i M ≫ f' := by
    refine Subtype.ext (NatTrans.ext (funext fun d => ?_))
    refine ModuleTuple.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm) fun j v => ?_
    refine (comp_memberLevel_maps R' m i M' _ j v).trans ?_
    refine Eq.symm (Eq.trans (congrArg (fun s : ℤ => s • _) ?_) (one_smul ℤ _))
    refine (congrArg (fun z : ℤ => (z.negOnePow : ℤ)) (Koszul.crossing_eq_zero _ ?_)).trans ?_
    · rintro a - b - ⟨-, l, l', -, -, h⟩
      exact absurd h (by rw [Subsingleton.elim (α := Fin 1) l l']; exact lt_irrefl _)
    · rw [Int.negOnePow_zero, Units.val_one]
  have htop : ∀ X : SemifreeTuple k,
      (moduleFamilyToAlgebra k).app _ (tupleVertex X) = algebraVertex X.alg := fun X =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (CoherentNerve.ofNerve_comp_mapOfEnriched.{u, u + 1} (moduleTuplesToAlgebras k)) (op ⦋0⦌))
        (ComposableArrows.mk₀ (C := (moduleTuples k).Obj) X)).trans (congrArg
          ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
            (ComposableArrows.ext₀ rfl))
  have hmem : ∀ X : SemifreeTuple k, X.alg = groundSemifree k → tupleVertex X ∈
      (Mod (algebraVertex (groundSemifree k))).obj (op ⦋0⦌) := fun X h =>
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, by
      rw [op_id, Functor.map_id_apply, htop, h]⟩
  let ι := (Mod (algebraVertex (groundSemifree k))).ι
  let a₁ : (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨tupleVertex (tupleOn (groundSemifree k) m M), hmem _ rfl⟩
  let a₂ : (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨tupleVertex (oneTuple (groundSemifree k) (M i)), hmem _ rfl⟩
  -- the strict square
  have hcomp : ∀ {X Y Z : (moduleTuples k).Obj} (a : X ⟶ Y) (b : Y ⟶ Z),
      HomotopyCategory.homMk ((nerve.edgeMk a).map N).toTruncated ≫
          HomotopyCategory.homMk ((nerve.edgeMk b).map N).toTruncated =
        HomotopyCategory.homMk ((nerve.edgeMk (a ≫ b)).map N).toTruncated := fun a b => by
    obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff a b (a ≫ b)).2 rfl
    exact HomotopyCategory.homMk_comp_homMk (c.map N).toTruncated
  have hfinal : ∀ {X : (moduleFamily k) _⦋0⦌}
      {v : (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}) _⦋0⦌}
      (ε : Edge (ι.app _ v) X), SSet.IsCartesianEdge (moduleFamilyProj k) ε.edge →
      IsInvertibleEdge (ε.map (moduleFamilyToNFin k)) → IsHoFinal ι ε := fun ε h h' =>
    overObjects.bijective_map_comp_of_isStronglyFinal (isStronglyFinal_pointOfEdge_fibre
      (p := moduleFamilyToAlgebra k) (isStronglyInitial_groundSemifree k) ε h h')
  -- the counit is final
  let tr (z : (moduleFamily k) _⦋0⦌) : Edge (ι.app _ (G.app _ z)) z :=
    MapEdge.component H hH₀ hH₁ z
  have htr : ∀ z, SSet.IsCartesianEdge (moduleFamilyProj k) (tr z).edge ∧
      IsInvertibleEdge ((tr z).map (moduleFamilyToNFin k)) := fun z => by
    refine ⟨hH z, (isInvertibleEdge_iff_edge _).2
      ⟨(Edge.InvStruct.invStructId ((moduleFamilyToNFin k).app _ z)).ofEq ?_⟩⟩
    show _ = (moduleFamilyToNFin k).app _ (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ H))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hHq, component_fst_comp]
    rfl
  -- restrictions of the tuple and of its member
  let ef : Edge (ι.app _ a₁) (tupleVertex (tupleOn R' m M')) := (nerve.edgeMk f).map N
  let ef' : Edge (ι.app _ a₂) (tupleVertex (oneTuple R' (M' i))) := (nerve.edgeMk f').map N
  have hff : ∀ {Y : SemifreeTuple k} (ψ : (groundSemifree k).1 ⟶ Y.alg.1)
      (L : Fin Y.index.card → SemifreeModule (groundSemifree k).1.obj) (r : ∀ b,
        (L b).toDGModule ⟶ (Y.obj b).toDGModule.restrictScalars ψ.hom),
      (∀ b, DGModule.IsAcyclicSurjection (r b)) →
      SSet.IsCartesianEdge (moduleFamilyProj k) (restrictionEdge ψ L r) ∧
        ∀ {P Q : (moduleFamily k) _⦋0⦌} (d : Edge P Q), d.edge = restrictionEdge ψ L r →
          IsInvertibleEdge (d.map (moduleFamilyToNFin k)) := fun {Y} ψ L r hr =>
    ⟨isCartesianEdge_restrictionEdge ψ L r hr, fun d hd => by
      refine (isInvertibleEdge_iff_edge _).2
        ⟨(Edge.InvStruct.invStructId (NFin.pt.{u + 1} Y.index.card)).ofEq ?_⟩
      show _ = (moduleFamilyToNFin k).app _ d.edge
      rw [hd, moduleFamilyToNFin_restrictionEdge ψ L r, Edge.id_edge]
      exact (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)⟩
  obtain ⟨hfc, hfi⟩ := hff (Y := tupleOn R' m M') φ M q hq'
  obtain ⟨hf'c, hf'i⟩ := hff (Y := oneTuple R' (M' i)) φ (fun _ => M i) (fun _ => q i)
    (fun _ => hq' i)
  have hef := hfinal ef hfc (hfi ef rfl)
  have hef' := hfinal ef' hf'c (hf'i ef' rfl)
  -- the edge is the projection to the member, up to an invertible edge
  let jm : Edge (tupleVertex (tupleOn R' m M')) (tupleVertex (oneTuple R' (M' i))) :=
    (nerve.edgeMk (memberHom R' m i M')).map N
  have hmemb : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (L : Fin m → SemifreeModule R.1.obj),
      IsCoCartesianEdge (moduleFamilyProj k)
          (N.app (op ⦋1⦌) (ComposableArrows.mk₁ (memberHom R m i L))) ∧
        (moduleFamilyToAlgebra k).app _
            (N.app (op ⦋1⦌) (ComposableArrows.mk₁ (memberHom R m i L))) =
          (DGAlgebra k).σ 0 (algebraVertex R) ∧
        (moduleFamilyToNFin k).app _ (N.app (op ⦋1⦌) (ComposableArrows.mk₁ (memberHom R m i L))) =
          (NFin.rho.{u + 1} m i).edge := fun R L => by
    refine ⟨CoherentNerve.isCoCartesianEdge_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
      (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
      (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map _
      (isStrictlyCoCartesianPair_memberHom R m i _), ?_, ?_⟩
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (CoherentNerve.ofNerve_comp_mapOfEnriched.{u, u + 1} (moduleTuplesToAlgebras k)) (op ⦋1⦌))
          (ComposableArrows.mk₁ (memberHom R m i L))).trans ?_
      refine Eq.trans (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
        (ComposableArrows.ext₁
          (G := (nerve (semifreeAlgebras k).Obj).σ 0
            (ComposableArrows.mk₀ (C := (semifreeAlgebras k).Obj) R)) rfl rfl ?_))
        (σ_naturality_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj) 0
          (ComposableArrows.mk₀ R))
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine (CoherentNerve.toNerveApp_ofOrderFunctor _ 1 _).trans
        (ComposableArrows.ext₁ rfl rfl ?_)
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain rfl : A = algebraVertex R' := by
    have h := (congrArg ((moduleFamilyToAlgebra k).app _) e.src_eq.symm).trans
      ((δ_naturality_apply (moduleFamilyToAlgebra k) 1 e.edge).trans
        ((congrArg _ heA).trans (δ_comp_σ_succ_apply 0 A)))
    rw [htop] at h
    exact h.symm
  obtain ⟨hjc, hjA, hjρ⟩ := hmemb R' M'
  obtain ⟨v, hv, hjv⟩ := exists_comparison_of_isCoCartesianEdge (p := moduleFamilyProj k) jm e hjc
    he (Prod.ext (hjA.trans heA.symm) (hjρ.trans heρ.symm))
  -- the projection of the restriction
  obtain ⟨hkc, hkA, hkρ⟩ := hmemb (groundSemifree k) M
  let mk : Edge a₁ a₂ := Edge.mk
    ⟨((nerve.edgeMk (memberHom (groundSemifree k) m i M)).map N).edge,
      (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, hkA.symm⟩⟩
    (Subtype.ext ((nerve.edgeMk (memberHom (groundSemifree k) m i M)).map N).src_eq)
    (Subtype.ext ((nerve.edgeMk (memberHom (groundSemifree k) m i M)).map N).tgt_eq)
  have hsquare : HomotopyCategory.homMk ef.toTruncated ≫ HomotopyCategory.homMk jm.toTruncated =
      HomotopyCategory.homMk (mk.map ι).toTruncated ≫ HomotopyCategory.homMk ef'.toTruncated := by
    refine (hcomp f (memberHom R' m i M')).trans (Eq.trans ?_ (hcomp _ f').symm)
    exact congrArg (fun a => HomotopyCategory.homMk ((nerve.edgeMk a).map N).toTruncated) hsq
  -- naturality
  have hnat : ∀ {z z' : (moduleFamily k) _⦋0⦌} (d : Edge z z'),
      HomotopyCategory.homMk (tr z).toTruncated ≫ HomotopyCategory.homMk d.toTruncated =
        HomotopyCategory.homMk ((d.map G).map ι).toTruncated ≫
          HomotopyCategory.homMk (tr z').toTruncated := fun d => by
    exact homMk_component_square H hH₀ hH₁ d
  -- conclusion
  have hmod : InnerFibration (modProj (algebraVertex (groundSemifree k))) :=
    (isSymmetricMonoidal_modProj (groundSemifree k)).isCoCartesianFibration.1
  have hjG : IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k))) (jm.map G).edge :=
    isCoCartesianEdge_of_final_squares ι (D := FinPtd.{u + 1}) hmod hef hef'
      (hfinal _ (htr _).1 (htr _).2) (hfinal _ (htr _).1 (htr _).2) mk (jm.map G) jm hsquare.symm
      (hnat jm).symm (IsCoCartesianEdge.of_isPullback (Prestack.isPullback_mod _) hkc)
  have hid : ∀ {c d : (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}) _⦋0⦌} (s : Edge c d),
      IsIso (HomotopyCategory.homMk s.toTruncated) →
        IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k))) s.edge := fun s hs =>
    isCoCartesianEdge_of_isInvertibleEdge hmod s ((SSet.isInvertibleEdge_iff_isIso_homMk s).2 hs)
  refine IsCoCartesianEdge.comp_of_homMk_eq (D := FinPtd.{u + 1}) hmod (f := jm.map G)
    (g := v.map G) (k := e.map G) ?_ hjG (hid _ ?_)
  · exact ((Truncated.mapHomotopyCategory ((truncation 2).map G)).map_comp _ _).symm.trans
      (congrArg (Truncated.mapHomotopyCategory ((truncation 2).map G)).map hjv)
  · exact (Truncated.mapHomotopyCategory ((truncation 2).map G)).map_isIso
      (HomotopyCategory.homMk v.toTruncated)

/-- **Restriction to the ground ring keeps inert coCartesian edges coCartesian.** -/
theorem isCoCartesianEdge_coreflection
    {G : moduleFamily k ⟶ (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1})}
    {H : moduleFamily k ⊗ Δ[1] ⟶ moduleFamily k}
    (hH₀ : ι₀ ≫ H = G ≫ (Mod (algebraVertex (groundSemifree k))).ι) (hH₁ : ι₁ ≫ H = 𝟙 _)
    (hHq : H ≫ moduleFamilyToNFin k = fst _ _ ≫ moduleFamilyToNFin k)
    (hH : ∀ x, SSet.IsCartesianEdge (moduleFamilyProj k) (homotopyTrace H x))
    {A : (DGAlgebra k) _⦋0⦌} (e : (moduleFamily k) _⦋1⦌)
    (he : IsCoCartesianEdge (moduleFamilyProj k) e)
    (heA : (moduleFamilyToAlgebra k).app _ e = (DGAlgebra k).σ 0 A)
    (hinert : NFin.IsInertEdge ((moduleFamilyToNFin k).app _ e)) :
    IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k))) (G.app _ e) := by
  let q := moduleFamilyToNFin k
  obtain ⟨⟨m⟩, ⟨n⟩, α, hα⟩ := ComposableArrows.mk₁_surjective (q.app _ e)
  rw [show q.app _ e = ComposableArrows.mk₁ α from hα] at hinert
  let Ge : Edge (G.app _ ((moduleFamily k).δ 1 e)) (G.app _ ((moduleFamily k).δ 0 e)) :=
    (Edge.mk' e).map G
  have hGq := vectProj_coreflection hH₀ hHq
  have hsm := isSymmetricMonoidal_modProj (groundSemifree k)
  obtain ⟨F, hF, hE⟩ := hsm.segal n
  have : Quasicategory (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}) :=
    Prestack.quasicategory_mod _
  refine isCoCartesianEdge_of_legs (D := FinPtd.{u + 1}) hsm.isCoCartesianFibration Ge ?_ hF hE
    fun j => ?_
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hGq _) _).trans
      ((δ_naturality_apply q 0 e).trans ((congrArg _ hα).trans (nerve.edgeMk α).tgt_eq))
  obtain ⟨t, ht, -⟩ := hinert j
  have hρ : α ≫ FinPtd.rho.{u + 1} n j = FinPtd.rho.{u + 1} m t :=
    FinPtd.IsInert.comp_rho (K := PUnit) (k := fun _ => n) (α := fun _ => α) (c := ⟨⟩) hinert ht
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have hcc := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨f, hf₁, hfp, hf⟩ := hcc.2 ((moduleFamily k).δ 1 e)
    ((DGAlgebra k).σ 0 A, ComposableArrows.mk₁ (FinPtd.rho.{u + 1} m t)) (by
      refine (Eq.trans ?_ (δ_naturality_apply (moduleFamilyProj k) 1 e).symm)
      refine Prod.ext ?_ ?_
      · exact ((congrArg ((DGAlgebra k).δ 1) heA)).symm
      · exact (NFin.rho m t).src_eq.trans ((congrArg _ hα).trans (nerve.edgeMk α).src_eq).symm)
  let τ : (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) _⦋2⦌ :=
    ((DGAlgebra k).σ 1 ((DGAlgebra k).σ 0 A),
      ComposableArrows.mk₂ α (FinPtd.rho.{u + 1} n j))
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := he.exists_two_simplex f hf₁ τ
    (Prod.ext ((δ_comp_σ_succ_apply 1 _).trans heA.symm)
      ((nerve.δ₂_mk₂_eq _ _).trans hα.symm))
    (Eq.trans (Prod.ext
      (δ_comp_σ_self_apply (S := DGAlgebra k) 1 ((DGAlgebra k).σ 0 A))
      ((nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁ hρ)) :
        (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}).δ 1 τ =
          ((DGAlgebra k).σ 0 A, ComposableArrows.mk₁ (FinPtd.rho.{u + 1} m t))) hfp.symm)
  have hg : IsCoCartesianEdge (moduleFamilyProj k) ((moduleFamily k).δ 0 σ) :=
    IsCoCartesianEdge.second_of_triangle (innerFibration_moduleFamilyProj k) σ (hσ₂.symm ▸ he)
      (hσ₁.symm ▸ hf)
  have hgp : (moduleFamilyProj k).app _ ((moduleFamily k).δ 0 σ) =
      ((DGAlgebra k).σ 0 A, (NFin.rho n j).edge) := by
    refine (δ_naturality_apply (moduleFamilyProj k) 0 σ).trans ((congrArg _ hσ).trans ?_)
    exact Prod.ext ((δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).trans
      (congrArg _ (δ_comp_σ_self_apply 0 A))) (nerve.δ₀_mk₂_eq _ _)
  let g : Edge ((moduleFamily k).δ 0 e) ((moduleFamily k).δ 0 ((moduleFamily k).δ 0 σ)) :=
    Edge.mk ((moduleFamily k).δ 0 σ)
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm.trans
        (congrArg ((moduleFamily k).δ 0) hσ₂)) rfl
  let f' : Edge ((moduleFamily k).δ 1 e) ((moduleFamily k).δ 0 ((moduleFamily k).δ 0 σ)) :=
    Edge.mk f hf₁ ((congrArg ((moduleFamily k).δ 0) hσ₁.symm).trans
      (δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).symm)
  refine ⟨_, g.map G, f'.map G,
    isCoCartesianEdge_coreflection_rho hH₀ hH₁ hHq hH g hg (congrArg Prod.fst hgp)
      (congrArg Prod.snd hgp), ?_,
    ⟨(Edge.CompStruct.mk (e₀₁ := Edge.mk' e) (e₁₂ := g) (e₀₂ := f') σ hσ₂ rfl hσ₁).map G⟩,
    isCoCartesianEdge_coreflection_rho hH₀ hH₁ hHq hH (i := t) f' hf (congrArg Prod.fst hfp)
      (congrArg Prod.snd hfp)⟩
  exact (congr_arg (fun F : moduleFamily k ⟶ NFin.{u + 1} => F.app _ g.edge) hGq).trans
    (congrArg Prod.snd hgp)

end LanglandsSpectral
