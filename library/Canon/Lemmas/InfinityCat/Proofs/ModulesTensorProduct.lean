import Canon.InfinityCat.ModuleForget
import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.InfinityCat.CommutativeModules.Over
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.FamilyFibres
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.LinearAdjoint.ActionSpan
import Canon.Lemmas.InfinityCat.Operators.PointwiseTensor
import Canon.Lemmas.InfinityCat.Proofs.ModuleTensorFold
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# The tensor product of modules over a commutative algebra

If transports of modules exist, the tensor product of the symmetric monoidal infinity-category
`Mod_A(C)^⊗` sends two modules to an object whose underlying object is their relative tensor
product: a transport along the fold is coCartesian in the fibre over `A`, so it has the end of
the associated functor, up to equivalence (Lurie, *Higher algebra*, Theorem 4.5.2.1).

## Main results

* `InfinityCat.exists_foldEdge_isRelativeTensorProduct`
* `InfinityCat.exists_foldEdge_of_isTensorProduct`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.commutativeModules

noncomputable section

namespace InfinityCat

/-- Invertible edges of a quasicategory compose. -/
theorem exists_isInvertibleEdge_trans {X : SSet.{u}} [SSet.Quasicategory X] {a b c : X _⦋0⦌}
    (e : Edge a b) (f : Edge b c) (he : IsInvertibleEdge e) (hf : IsInvertibleEdge f) :
    ∃ g : Edge a c, IsInvertibleEdge g := by
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk e.toTruncated ≫
    Truncated.HomotopyCategory.homMk f.toTruncated)
  have := (isInvertibleEdge_iff_isIso_class e).1 he
  have := (isInvertibleEdge_iff_isIso_class f).1 hf
  exact ⟨g, (isInvertibleEdge_iff_isIso_class g).2 (hg ▸ inferInstance)⟩

/-- Two coCartesian edges out of one object over one edge have equivalent ends in the fibre. -/
theorem exists_isInvertibleEdge_fibre_of_isCoCartesianEdge {D : Type u} [Category.{0} D]
    {X : SSet.{u}} {p : X ⟶ nerve D} (hp : InnerFibration p) {a : X _⦋0⦌}
    {t : (nerve D) _⦋0⦌} {x y : (fibre p t : SSet.{u}) _⦋0⦌} (e : Edge a x.1)
    (he : IsCoCartesianEdge p e.edge) (e' : Edge a y.1) (he' : IsCoCartesianEdge p e'.edge)
    (h : p.app _ e.edge = p.app _ e'.edge) : ∃ v : Edge x y, IsInvertibleEdge v := by
  have : SSet.Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨hb, s, hs, -, hiso⟩ := he.exists_comparison he' h
  have hx : p.app _ x.1 = t := (vertex_mem_fibre_iff p _ _).1 x.2
  have hsp : p.app _ s.edge = (nerve D).σ 0 t := by
    have key : ∀ {a b : (nerve D) _⦋0⦌} (f : Edge a b) (hab : b = a),
        nerve.homEquiv f = eqToHom (congrArg nerveEquiv hab.symm) →
          f.edge = (nerve D).σ 0 a := by
      rintro a b f rfl hf
      have hf' : f = Edge.id _ := nerve.homEquiv.injective (hf.trans (nerve.homEquiv_id _).symm)
      rw [hf']
      rfl
    exact (key (s.map p) hb hs).trans (congrArg ((nerve D).σ 0) hx)
  have hmem : s.edge ∈ (fibre p t).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff t _).2 ⟨SimplexCategory.σ 0, hsp.symm⟩
  let v : Edge x y := Edge.mk ⟨s.edge, hmem⟩ (Subtype.ext s.src_eq) (Subtype.ext s.tgt_eq)
  have hi : X.IsInvertibleEdge s.edge := (SSet.isInvertibleEdge_iff_isIso_homMk s).2 hiso
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre v (isCoCartesianEdge_of_invStruct p hi)
  exact ⟨v, I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- An invertible edge at the end of a coCartesian edge moves it. -/
theorem exists_coCartesian_edge_trans {D : Type u} [Category.{0} D] {X : SSet.{u}}
    {p : X ⟶ nerve D} (hp : InnerFibration p) {t : (nerve D) _⦋0⦌} {x : X _⦋0⦌}
    {y y' : (fibre p t : SSet.{u}) _⦋0⦌} (d : SSet.Edge x y.1) (hd : IsCoCartesianEdge p d.edge)
    (v : SSet.Edge y y') (hv : IsInvertibleEdge v) :
    ∃ k : SSet.Edge x y'.1, p.app _ k.edge = p.app _ d.edge ∧ IsCoCartesianEdge p k.edge := by
  have := hp
  have : SSet.Quasicategory X := quasicategory_of_innerFibration p
  let v' : SSet.Edge y.1 y'.1 := v.map (fibre p t).ι
  have hv'c : IsCoCartesianEdge p v'.edge := by
    refine isCoCartesianEdge_of_invStruct p ?_
    obtain ⟨I⟩ := (hv.map (fibre p t).ι).nonempty_invStruct
    exact ⟨I.ofEq rfl⟩
  have hv'p : p.app _ v'.edge = (nerve D).σ 0 t := by
    change ((fibre p t).ι ≫ p).app _ v.edge = _
    rw [fibre_ι_comp]
    exact const_app_one _ _
  have ht : p.app _ y.1 = t := (vertex_mem_fibre_iff p _ _).1 y.2
  have ht' : p.app _ y'.1 = t := (vertex_mem_fibre_iff p _ _).1 y'.2
  let h : SSet.Edge (p.app _ x) (p.app _ y'.1) := SSet.Edge.mk (p.app _ d.edge) (d.map p).src_eq
    ((d.map p).tgt_eq.trans (ht.trans ht'.symm))
  obtain ⟨k, hk, ⟨s⟩⟩ := exists_compStruct_over d v' (h := h)
    (SSet.Edge.CompStruct.mk ((nerve D).σ 1 (p.app _ d.edge))
      (δ_comp_σ_succ_apply (1 : Fin 2) _)
      ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans
        ((congrArg ((nerve D).σ 0) ((d.map p).tgt_eq.trans ht)).trans hv'p.symm))
      (δ_comp_σ_self_apply (1 : Fin 2) _))
  refine ⟨k, hk, ?_⟩
  have := IsCoCartesianEdge.comp_triangle ‹InnerFibration p› s.simplex
    (s.d₂.symm ▸ hd) (s.d₀.symm ▸ hv'c)
  exact s.d₁ ▸ this

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- An object over `⟨2⟩` has a coCartesian edge over the fold that is a transport, and the
underlying object of every module equivalent to its end is a relative tensor product of the pair
of the object. -/
theorem exists_foldEdge_isRelativeTensorProduct [IsSymmetricMonoidal q] (h : HasTransports q)
    (hq : HasColimitsOfShape (NDelta.{u} 1) (fibre q (NFin.pt 1) : SSet.{u}))
    (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌) :
    ∃ (Y : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌) (f : Edge X.1 Y.1),
      (commutativeModulesOver.proj q A).app _ f.edge = (NFin.fold 2).edge ∧
      IsCoCartesianEdge (commutativeModulesOver.proj q A) f.edge ∧
      LabelledSemiInert.IsTransport q (edgeFamily q f.edge.1) ∧
      ∀ (Y' : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌) (v : Edge Y Y'),
        IsInvertibleEdge v → ∃ z,
          IsRelativeTensorProduct (Limits.pullback.fst (NDelta.cut.{u} 1) q)
            (bimodulePair q A X) z ∧
          (Limits.pullback.snd (NDelta.cut.{u} 1) q).app _ z.1 =
            (commutativeModules.forget q).app _ Y'.1.1 := by
  have : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  let pA := commutativeModulesOver.proj q A
  have hX₀ : pA.app _ X.1 = NFin.pt 2 := (vertex_mem_fibre_iff _ _ _).1 X.2
  let S : SSet.{u} := (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})
  obtain ⟨e', he's, he'p, he't⟩ := exists_lift_isTransport h X.1.1
    ((S.σ 0 A, (NFin.fold 2).edge) : (S ⊗ NFin.{u}) _⦋1⦌) (Prod.ext
      ((δ_comp_σ_succ_apply (0 : Fin 1) A).trans ((vertex_mem_fibre_iff _ _ _).1 X.1.2).symm)
      ((NFin.fold 2).src_eq.trans hX₀.symm))
  let f' : (commutativeModulesOver q A : SSet.{u}) _⦋1⦌ :=
    ⟨e', edge_mem_commutativeModulesOver (congrArg Prod.fst he'p)⟩
  have hf' : IsCoCartesianEdge pA f' :=
    IsCoCartesianEdge.of_isPullback (commutativeModulesOver.isPullback_proj q A)
      (isCoCartesianEdge_of_isTransport h e' he't)
  have hf'p : pA.app _ f' = (NFin.fold 2).edge := congrArg Prod.snd he'p
  have hy : pA.app _ ((commutativeModulesOver q A : SSet.{u}).δ 0 f') = NFin.pt 1 := by
    rw [δ_naturality_apply, hf'p]
    exact (NFin.fold 2).tgt_eq
  let z₁ : (underlying pA : SSet.{u}) _⦋0⦌ := ⟨_, (vertex_mem_fibre_iff pA _ _).2 hy⟩
  have hech : CommutativeModuleSimplex.chain e' = SSet.yonedaEquiv.symm
      SemiInertOver.foldChain.{u} :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans
      (congrArg SSet.yonedaEquiv.symm (congrArg Prod.snd he'p))
  have halg : CommutativeModuleSimplex.algebra e' = SSet.const A :=
    SSet.yonedaEquiv.injective ((congrArg Prod.fst he'p).trans
      (const_app_one (A := (Δ[1] : SSet.{u})) A (SSet.stdSimplex.objEquiv.symm (𝟙 _))).symm)
  have hx : ((moduleForget q A).app _ z₁).1 =
      (CommutativeModuleSimplex.toNerve e' hech).app (op ⦋0⦌)
        (ComposableArrows.mk₀ SemiInertOver.foldTop.{u}) := by
    refine congrArg (e'.map.app _) (Subtype.ext (Prod.ext ?_ ?_))
    · exact SSet.stdSimplex.ext _ _ fun t ↦ by
        obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
        rfl
    · refine (congrArg (semiInertArrows.diagonal.app _) hy).trans ?_
      exact ComposableArrows.ext₀ rfl
  refine ⟨z₁, Edge.mk f' (Subtype.ext he's) rfl, hf'p, hf', he't,
    fun Y' v hv ↦ ?_⟩
  obtain ⟨z, hz, hzy⟩ := exists_isRelativeTensorProduct_of_fold hq X e' he's hech halg he't
    ((moduleForget q A).app _ z₁) ((moduleForget q A).app _ Y') hx
    (v.map (moduleForget q A)) (hv.map _)
  exact ⟨z, hz, hzy.trans rfl⟩

/-- **The tensor product of two modules is the end of a coCartesian edge over the fold** out of an
object over `⟨2⟩` whose members are the two modules. -/
theorem exists_foldEdge_of_isTensorProduct
    [hA : IsSymmetricMonoidal (commutativeModulesOver.proj q A)]
    {T : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⊗
      (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⟶
        (underlying (commutativeModulesOver.proj q A) : SSet.{u})}
    (hT : SymmetricMonoidalInfinityCategory.IsTensorProduct
      ⟨_, commutativeModulesOver.proj q A, hA⟩ T)
    (M N : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌) :
    ∃ (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌)
      (e₀ : Edge X.1 M.1) (e₁ : Edge X.1 N.1) (f : Edge X.1 (T.app _ (M, N)).1),
      (commutativeModulesOver.proj q A).app _ f.edge = (NFin.fold 2).edge ∧
        IsCoCartesianEdge (commutativeModulesOver.proj q A) f.edge ∧
        (commutativeModulesOver.proj q A).app _ e₀.edge = (NFin.rho 2 0).edge ∧
        IsCoCartesianEdge (commutativeModulesOver.proj q A) e₀.edge ∧
        (commutativeModulesOver.proj q A).app _ e₁.edge = (NFin.rho 2 1).edge ∧
        IsCoCartesianEdge (commutativeModulesOver.proj q A) e₁.edge := by
  have hin := hA.isCoCartesianFibration.1
  have : SSet.Quasicategory (commutativeModulesOver q A : SSet.{u}) :=
    quasicategory_of_innerFibration (commutativeModulesOver.proj q A)
  obtain ⟨F, G, hF, hG, hFT⟩ := hT
  let pA := commutativeModulesOver.proj q A
  let MN : ULift.{u} (Fin 2) → (commutativeModulesOver q A : SSet.{u}) _⦋0⦌ :=
    fun c ↦ if c.down = 0 then M.1 else N.1
  obtain ⟨X₀, hX₀, hlegs⟩ := exists_coCartesian_edges_of_partition (p := pA)
    (K := ULift.{u} (Fin 2)) (k := fun _ ↦ 1) (α := fun c ↦ FinPtd.rho 2 c.down)
    (fun c z ↦ ⟨c.down, by simp [FinPtd.rho, Subsingleton.elim (α := Fin 1) z 0], fun y hy ↦ by
      by_contra hne
      simp [FinPtd.rho, hne] at hy⟩)
    (fun j ↦ ⟨⟨j⟩, by simp [FinPtd.rho], fun c hc ↦ by
      refine ULift.ext _ _ ?_
      by_contra hne
      exact hc (by simp [FinPtd.rho, Ne.symm hne])⟩) MN (fun c ↦ by
        change pA.app _ (if c.down = 0 then M.1 else N.1) = _
        split_ifs
        · exact (vertex_mem_fibre_iff pA _ _).1 M.2
        · exact (vertex_mem_fibre_iff pA _ _).1 N.2)
  obtain ⟨e₀, he₀, he₀p⟩ := hlegs ⟨0⟩
  obtain ⟨e₁, he₁, he₁p⟩ := hlegs ⟨1⟩
  let X : (fibre pA (NFin.pt 2) : SSet.{u}) _⦋0⦌ := ⟨X₀, (vertex_mem_fibre_iff pA _ _).2 hX₀⟩
  -- the components of the functors at `X`
  have hcomp : ∀ {t : NFin.{u} _⦋0⦌} {f : Edge (NFin.pt.{u} 2) t}
      {H : (fibre pA (NFin.pt 2) : SSet.{u}) ⟶ fibre pA t}, IsAssociatedFunctor pA f H →
      ∃ d : Edge X₀ (H.app _ X).1, IsCoCartesianEdge pA d.edge ∧ pA.app _ d.edge = f.edge := by
    rintro t f H ⟨η, ⟨hη, hηc⟩, hη₀, hη₁⟩
    refine ⟨MapEdge.component η hη₀ hη₁ X, hηc X, ?_⟩
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hη]
    exact component_snd_yonedaEquiv_symm _ X
  obtain ⟨d₀, hd₀, hd₀p⟩ := hcomp (hG 0)
  obtain ⟨d₁, hd₁, hd₁p⟩ := hcomp (hG 1)
  obtain ⟨d, hd, hdp⟩ := hcomp hF
  obtain ⟨v₀, hv₀⟩ := exists_isInvertibleEdge_fibre_of_isCoCartesianEdge hin d₀ hd₀
    (y := M) e₀ he₀ (hd₀p.trans he₀p.symm)
  obtain ⟨v₁, hv₁⟩ := exists_isInvertibleEdge_fibre_of_isCoCartesianEdge hin d₁ hd₁
    (y := N) e₁ he₁ (hd₁p.trans he₁p.symm)
  have : SSet.Quasicategory (underlying pA : SSet.{u}) := quasicategory_fibre pA _
  let v : Edge (show ((underlying pA : SSet.{u}) ⊗ (underlying pA : SSet.{u})) _⦋0⦌ from
      ((G 0).app _ X, (G 1).app _ X)) (M, N) :=
    Edge.mk (v₀.edge, v₁.edge) (Prod.ext v₀.src_eq v₁.src_eq) (Prod.ext v₀.tgt_eq v₁.tgt_eq)
  have hv : IsInvertibleEdge v := Operators.isInvertibleEdge_of_fst_snd v
    (isInvertibleEdge_of_edge_eq (f := v₀) rfl hv₀) (isInvertibleEdge_of_edge_eq (f := v₁) rfl hv₁)
  obtain ⟨η, hη₀, hη₁, hη⟩ := hFT
  obtain ⟨w, hw⟩ := exists_isInvertibleEdge_trans (MapEdge.component η hη₀ hη₁ X) (v.map T)
    (isInvertibleEdge_of_edge_eq (f' := MapEdge.component η hη₀ hη₁ X) (by rfl) (hη X)) (hv.map T)
  obtain ⟨g, hgp, hg⟩ := exists_coCartesian_edge_trans (p := pA) hin
    (y := F.app _ X) (y' := T.app _ (M, N)) d hd w hw
  exact ⟨X, e₀, e₁, g, hgp.trans hdp, hg, he₀p, he₀, he₁p, he₁⟩

end InfinityCat
