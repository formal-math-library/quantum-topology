import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.StepModification
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ExtensionHom

/-!
# Points with one modification are uniquely isomorphic

Along a node extension a chain over the whole is determined by its transport and its modification
at the start: an inverse image of modifications comes from exactly one morphism of the points over
a chain of the part.

## Main results

* `LanglandsTheory.Hecke.existsUnique_hom_of_isPush_stepModification`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
open AlgebraicGeometry.SchemeTorsor (MapOver)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

section Domains

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Fintype I] {R A B : CommAlgCat.{u} k} {σ : ModuleOperation.{u + 1}}
  (N : GlobalNode σ) (y : Fin σ.tgt.size → (testScheme B ⟶ X)) (ψ : B ⟶ A) (φ : R ⟶ A)
  (x : I → (testScheme R ⟶ X))
  (hN : ∀ i ∈ N.punctured, ∃ j : I, testHom ψ ≫ y i = paramTuple x φ.hom j)

/-- When conversely every point of the tuple is a punctured point, over an isomorphism the
complement of the graphs is the part of the curve of the node. -/
theorem isIso_offToDomain [IsIso ψ]
    (hN' : ∀ j : I, ∃ i ∈ N.punctured, testHom ψ ≫ y i = paramTuple x φ.hom j) :
    IsIso (offToDomain N y ψ φ x hN) := by
  have h : ∀ j : I, ∃ p : {p // p ∈ N.puncturedPoints y},
      paramTuple x φ.hom j = testHom ψ ≫ p.1 := fun j => by
    obtain ⟨i, hi, he⟩ := hN' j
    exact ⟨⟨y i, (GlobalNode.mem_puncturedPoints y).2 ⟨i, hi, rfl⟩⟩, he.symm⟩
  choose q hq using h
  let back : N.domain y ⟶ graphsComplement (paramTuple x φ.hom) :=
    graphsComplementRelabel q (fun p => p.1) ≫
      graphsComplementMap (testHom (inv ψ)) _ _ fun j => by
        rw [hq j, ← Category.assoc, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id]
        simp [testHom]
  have hb : back ≫ graphsComplementι (paramTuple x φ.hom) =
      domainι y N ≫ X ◁ testHom (inv ψ) := by
    rw [show back = _ from rfl, Category.assoc, graphsComplementMap_ι, ← Category.assoc,
      graphsComplementRelabel_ι]
  refine ⟨back, graphsComplement.hom_ext ?_, graphsComplement.hom_ext ?_⟩
  · rw [Category.assoc, hb, ← Category.assoc, offToDomain_ι, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, ← PuncturedDiscData.testHom_comp, IsIso.inv_hom_id]
    simp [testHom]
    exact (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.comp_id _)
  · rw [Category.assoc, offToDomain_ι, ← Category.assoc, hb, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id]
    simp [testHom]

end Domains

section BundleMaps

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {I : Type u} [Fintype I] {E C C' : BunPoint X G}
  {x : I → (testScheme E.algebra ⟶ X)} {D D' : Over (Spec (CommRingCat.of k))}
  {T : SchemeTorsor G D} {T' : SchemeTorsor G D'} {φ : E.algebra ⟶ C.algebra}
  {φ' : E.algebra ⟶ C'.algebra} {ν : D' ⟶ D}
  {bs : D ⟶ X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op C.algebra)}
  {bt : D ⟶ X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op E.algebra)}
  {bs' : D' ⟶ X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op C'.algebra)}
  {bt' : D' ⟶ X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op E.algebra)}
  {s : MapOver bs T C.torsor} {t : MapOver bt T E.torsor}
  {a : graphsComplement (paramTuple x φ.hom) ⟶ D}
  {hs : a ≫ bs = graphsComplementι (paramTuple x φ.hom)} {ht : a ≫ bt = offToBase x φ.hom}
  {s' : MapOver bs' T' C'.torsor} {t' : MapOver bt' T' E.torsor}
  {a' : graphsComplement (paramTuple x φ'.hom) ⟶ D'}
  {hs' : a' ≫ bs' = graphsComplementι (paramTuple x φ'.hom)}
  {ht' : a' ≫ bt' = offToBase x φ'.hom}

/-- **An inverse image of modifications of bundle maps comes from a map of bundles** compatible
with them, when the complement of the graphs is all of their common base. -/
theorem exists_bunHom_of_isPush (g : C.algebra ⟶ C'.algebra) (n : MapOver ν T' T) [IsIso a']
    (hν : ∀ hm : g.hom.comp φ.hom = φ'.hom, a' ≫ ν = complementMap x hm ≫ a)
    (h₂ : n.hom ≫ t.hom = t'.hom)
    (h : Modification.IsPush g.hom (ofBundleMaps x φ s t a hs ht)
      (ofBundleMaps x φ' s' t' a' hs' ht')) :
    ∃ μ : C ⟶ C', BunPoint.Hom.map μ = g ∧
      s'.hom ≫ (BunPoint.Hom.torsor μ).hom = n.hom ≫ s.hom := by
  obtain ⟨hm, m, hoff⟩ := h
  let T₁ := t.lift (MapOver.ofPullback E.torsor (offToBase x φ.hom)) a ht
  let T₂ := t'.lift (MapOver.ofPullback E.torsor (offToBase x φ'.hom)) a' ht'
  have key : T₂.hom ≫ n.hom = (offMap x E.torsor hm).hom ≫ T₁.hom := by
    refine hom_eq_of_comp t (T₂.comp n) ((offMap x E.torsor hm).comp T₁) (hν hm) ?_
    rw [comp_hom, comp_hom, Category.assoc, h₂, Category.assoc]
    refine (MapOver.lift_hom_fst _ _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (MapOver.lift_hom_fst _ _ _ _)).symm
    exact (offMap_hom_fst hm).symm
  have : IsIso T₂.hom := T₂.isPullback.isIso_fst_of_isIso
  refine ⟨⟨g, (MapOver.idMap C'.torsor (f := 𝟙 _) rfl).compOver m
    ((Category.id_comp _).trans (by rw [algHomEquivSpec_eq_testHom]))⟩, rfl, ?_⟩
  rw [← cancel_epi T₂.hom]
  have h' : (T₂.hom ≫ s'.hom) ≫ m.hom =
      (offMap x E.torsor hm).hom ≫ T₁.hom ≫ s.hom := hoff
  refine (congrArg (fun z => T₂.hom ≫ s'.hom ≫ z) (Category.id_comp m.hom)).trans ?_
  rw [← Category.assoc, h', ← Category.assoc, ← key, Category.assoc]

end BundleMaps

section Bottom

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {V W W' U U' : GlobalChain.{u, u + 1} X G}
  {I : Type u} [Fintype I] {f : GlobalChain.Hom W U} {g : GlobalChain.Hom V U} [IsIso f.map]
  {d : GlobalCut W.operation} {c : GlobalCut V.operation} {N : GlobalNode U.operation}
  {h₁ : c.1 ≤ N.lift g.operation} {h₂ : d.1 ≤ N.lift f.operation}
  {φ : (V.cutBundle c.1 c.2).algebra ⟶ (W.cutBundle d.1 d.2).algebra} {hφ : φ ≫ f.map = g.map}
  {x : I → (testScheme (V.cutBundle c.1 c.2).algebra ⟶ X)}
  {hN : ∀ i ∈ N.punctured, ∃ j : I, testHom (inv f.map) ≫ U.points i = paramTuple x φ.hom j}
  (j : GlobalChain.Hom U U') (f' : GlobalChain.Hom W' U') [IsIso f'.map]
  {g' : GlobalChain.Hom V U'} {d' : GlobalCut W'.operation} {N' : GlobalNode U'.operation}
  {h₁' : c.1 ≤ N'.lift g'.operation} {h₂' : d'.1 ≤ N'.lift f'.operation}
  {φ' : (V.cutBundle c.1 c.2).algebra ⟶ (W'.cutBundle d'.1 d'.2).algebra}
  {hφ' : φ' ≫ f'.map = g'.map}
  {hN' : ∀ i ∈ N'.punctured, ∃ i₀ : I, testHom (inv f'.map) ≫ U'.points i = paramTuple x φ'.hom i₀}

/-- **An inverse image of first modifications comes from a map of bundles at the cuts** compatible
with the part, when the punctured points of the node are all the points of the tuple. -/
theorem exists_bunHom_of_isPush_bottom (ψ : W.algebra ⟶ W'.algebra) (hNN : N ≤ N'.lift j.operation)
    (hg : GlobalChain.Hom.comp g j = g') (hψ : f.map ≫ j.map = ψ ≫ f'.map)
    (hall : ∀ i₀ : I, ∃ i ∈ N'.punctured,
      testHom (inv f'.map) ≫ U'.points i = paramTuple x φ'.hom i₀)
    (h : Modification.IsPush ψ.hom (bottomModification f g d c N h₁ h₂ φ hφ x hN)
      (bottomModification f' g' d' c N' h₁' h₂' φ' hφ' x hN')) :
    ∃ μ : W.cutBundle d.1 d.2 ⟶ W'.cutBundle d'.1 d'.2, BunPoint.Hom.map μ = ψ ∧
      (sourceMap f' d' N' h₂').hom ≫ (BunPoint.Hom.torsor μ).hom =
        (nodeMap j N N' hNN).hom ≫ (sourceMap f d N h₂).hom := by
  have hg₀ : c.1 ≤ N'.lift (GlobalChain.Hom.comp g j).operation := by rw [hg]; exact h₁'
  have : IsIso (bottomDomain f' d' c N' φ' x hN') := isIso_offToDomain _ _ _ _ _ _ hall
  refine exists_bunHom_of_isPush (C := W.cutBundle d.1 d.2) (C' := W'.cutBundle d'.1 d'.2)
    ψ (nodeMap j N N' hNN) (fun hm => graphsComplement.hom_ext ?_) ?_ h
  · simp only [Category.assoc, restrictDomain_domainι, GlobalChain.liftDomain,
      GlobalNode.domainHom_ι]
    rw [offToDomain_ι, ← Category.assoc, offToDomain_ι, ← Category.assoc, complementMap_ι,
      Category.assoc, Category.assoc, algHomEquivSpec_eq_testHom,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← PuncturedDiscData.testHom_comp, ← PuncturedDiscData.testHom_comp]
    rw [show j.map ≫ inv f'.map = inv f.map ≫ ψ by
      rw [IsIso.eq_inv_comp, ← Category.assoc, hψ]; simp]
  · exact (nodeMap_sourceMap g j c N N' hNN h₁ hg₀).trans (sourceMap_congr hg c N' hg₀ h₁')

end Bottom

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ ρ' : ModuleOperation.{u + 1}} {o : ρ ⟶ ρ'} {N : GlobalNode ρ'}
  {v : (curveFibre X (hopfGroup k H) ρ').obj}

omit [IsAlgClosed k] in
/-- The map to the transport is over the map to the part. -/
theorem operation_stepSource (y : (sliceTotal (curveTransport X (hopfGroup k H) o) v).obj) :
    (stepSource y).operation = eqToHom (operation_eq (stepChain y)) ≫ o ≫
      eqToHom (operation_eq ((curveTransport X (hopfGroup k H) o).obj (stepChain y))).symm :=
  congrArg Prod.fst
    (map_transportHom (curveBase X (hopfGroup k H)) curveBase_exists_lift o (stepChain y))

omit [IsAlgClosed k] in
/-- Conversely the given points are punctured points of the node. -/
theorem exists_punctured_stepPoints
    (y : (sliceTotal (curveTransport X (hopfGroup k H) o) v).obj) (j : StepLabel N v) :
    ∃ i ∈ (nodeAt ((curveTransport X (hopfGroup k H) o).obj (stepChain y)) N).punctured,
      testHom (inv (stepSource y).map) ≫
          ((curveTransport X (hopfGroup k H) o).obj (stepChain y)).1.points i =
        paramTuple (stepPoints N v) (stepParam y).hom j := by
  obtain ⟨⟨l, hl⟩⟩ := j
  obtain ⟨i, hi, rfl⟩ : l ∈ ((nodeAt ((curveTransport X (hopfGroup k H) o).obj (stepChain y))
      N).lift (GlobalChain.Hom.operation (stepTarget y).1)).punctured :=
    nodeAt_lift (stepTarget y) N ▸ hl
  refine ⟨i, hi, ?_⟩
  rw [(stepTarget y).1.points_eq i, ← Category.assoc, ← PuncturedDiscData.testHom_comp]
  exact congrArg (· ≫ _) (algHomEquivSpec_eq_testHom (stepParam y)).symm

/-- **An inverse image of modifications over an identification of algebras comes from exactly one
morphism of points.** -/
theorem existsUnique_hom_of_isPush_stepModification (hA : IsNodeExtension o)
    (hN : N.inputs = ∅) (hN' : (GlobalCut.start ρ).1 ≤ N.lift o)
    (y y' : (sliceTotal (curveTransport X (hopfGroup k H) o) v).obj)
    (e : (stepChain y).1.algebra = (stepChain y').1.algebra)
    (h : Modification.IsPush (eqToHom e).hom (stepModification hN hN' y)
      (stepModification hN hN' y')) :
    ∃! φ : y ⟶ y', GlobalChain.Hom.map φ.1.1 = eqToHom e := by
  let f := stepSource y
  let f' := stepSource y'
  have hparam : stepParam y ≫ eqToHom e = stepParam y' := CommAlgCat.hom_ext h.1
  have hg : GlobalChain.Hom.map (stepTarget y).1 ≫ (inv f.map ≫ eqToHom e ≫ f'.map) =
      GlobalChain.Hom.map (stepTarget y').1 := by
    rw [← Category.assoc, ← Category.assoc, ← stepParam_comp y',
      ← show stepParam y ≫ eqToHom e = stepParam y' from hparam]
  obtain ⟨j, ⟨hj, hjt⟩, hju⟩ := ClassicalPrestack.existsUnique_factor
    (curveFibre X (hopfGroup k H) ρ') (stepTarget y) (stepTarget y')
    (inv f.map ≫ eqToHom e ≫ f'.map) hg
  have hjt' : GlobalChain.Hom.comp (stepTarget y).1 j.1 = (stepTarget y').1 :=
    congrArg Subtype.val hjt
  have hj' : GlobalChain.Hom.map j.1 = inv f.map ≫ eqToHom e ≫ f'.map := hj
  have hA' : IsNodeExtension f'.operation := by
    rw [operation_stepSource]
    exact hA.conj _ _
  let eρ : (stepChain y).1.operation ⟶ (stepChain y').1.operation :=
    eqToHom ((operation_eq (stepChain y)).trans (operation_eq (stepChain y')).symm)
  have hop : eρ ≫ f'.operation = f.operation ≫ GlobalChain.Hom.operation j.1 := by
    rw [operation_stepSource, operation_stepSource, hom_operation j]
    simp [eρ]
  have hmap : eqToHom e ≫ f'.map = f.map ≫ GlobalChain.Hom.map j.1 := by
    rw [hj', IsIso.hom_inv_id_assoc]
  have hN₁ := (nodeAt_lift j N).le
  obtain ⟨μ, hμ, hμs⟩ := exists_bunHom_of_isPush_bottom j.1 f' (eqToHom e) hN₁ hjt'
    (by rw [hj', IsIso.hom_inv_id_assoc]) (exists_punctured_stepPoints y') h
  obtain ⟨χ, hχo, hχm, hχ⟩ := exists_chainHom_of_comp f f' j.1 hA' hop hmap fun c hc hp => by
    obtain ⟨rfl, -⟩ := (hA'.exists_cut_lift_or_start c).resolve_left
      fun ⟨c', hc'⟩ => hc c'.1 (congrArg Subtype.val hc').symm
    have hstart : ∀ z : (curveFibre X (hopfGroup k H) ρ).obj,
        cutAt z (GlobalCut.start ρ) = GlobalCut.start z.1.operation :=
      fun z => start_lift_eqToHom (operation_eq z)
    have hD : (GlobalCut.start (stepChain y').1.operation).1.lift eρ =
        (cutAt (stepChain y) (GlobalCut.start ρ)).1 :=
      (congrArg Subtype.val (start_lift_eqToHom _)).trans
        (congrArg Subtype.val (hstart (stepChain y))).symm
    revert hc hp
    rw [← hstart (stepChain y')]
    intro hp hc
    have hD' : (cutAt (stepChain y') (GlobalCut.start ρ)).1.lift eρ =
        (cutAt (stepChain y) (GlobalCut.start ρ)).1 := by
      rw [hstart (stepChain y')]; exact hD
    obtain ⟨m, hm'⟩ := exists_mapAt_of_bunHom f f' j.1 (n := _) hD'.symm μ
      (L := GlobalChain.liftDomain eρ (eqToHom e) hp (cutAt (stepChain y') (GlobalCut.start ρ)).1)
      (by rw [hμ]; exact GlobalNode.domainHom_ι ..) (wholeStart_le hN' y') hN₁
      (wholeStart_le hN' y) hμs
    exact ⟨_, wholeStart_le hN' y', _, hN₁, _, m, hm'⟩
  let φ₀ : (stepChain y) ⟶ (stepChain y') :=
    ⟨χ, IsHomLift.of_fac' _ _ _ (stepChain y).2 (stepChain y').2 (hχo.trans (by simp [eρ]))⟩
  have hφ₀ : (curveTransport X (hopfGroup k H) o).map φ₀ = j := by
    refine Subtype.ext ((existsUnique_transportMap (curveBase X (hopfGroup k H))
      curveBase_exists_lift curveBase_existsUnique_factor o φ₀).unique
        (existsUnique_transportMap (curveBase X (hopfGroup k H))
          curveBase_exists_lift curveBase_existsUnique_factor o φ₀).choose_spec.1 ⟨?_, hχ.symm⟩)
    refine Prod.ext (fiber_map_fst (curveBase X (hopfGroup k H)) j) ?_
    refine hj'.trans ?_
    change _ = eqToHom _ ≫ GlobalChain.Hom.map χ ≫ eqToHom _
    rw [hχm, ← map_stepSource y']
    refine congrArg (· ≫ _) (IsIso.inv_eq_of_hom_inv_id ?_)
    exact (congrArg (· ≫ _) (map_stepSource y)).trans (eqToHom_trans _ _)
  refine ⟨CategoryOfElements.homMk _ _ φ₀
    ((congrArg (stepTarget y ≫ ·) hφ₀).trans hjt), hχm, fun φ hφ => ?_⟩
  refine CategoryOfElements.ext _ _ _ (Subtype.ext (chainHom_eq_of_comp f' hA' ?_ ?_ ?_))
  · exact (hom_operation φ.1).trans hχo.symm
  · exact hφ.trans hχm.symm
  · refine (stepSource_naturality φ).trans (Eq.trans (congrArg (GlobalChain.Hom.comp f) ?_) hχ.symm)
    refine congrArg Subtype.val (hju _ ⟨?_, Subtype.ext (stepTarget_naturality φ)⟩)
    have h₁ := congrArg GlobalChain.Hom.map (stepSource_naturality φ)
    refine ((IsIso.eq_inv_comp f.map).2 h₁.symm).trans (congrArg (inv f.map ≫ ·) ?_)
    exact congrArg (· ≫ f'.map) hφ

end LanglandsTheory.Hecke

end
