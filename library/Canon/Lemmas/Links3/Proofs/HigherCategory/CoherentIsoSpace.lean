/-
Maps of the walking isomorphism into a Segal space.
-/
import Canon.Lemmas.FurtherTheory.RelativeLocalization.Vertices
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreInvariants
import Canon.Lemmas.Links3.Proofs.HigherCategory.WalkingChain

/-!
# The walking isomorphism and the space of invertible edges

The maps of the walking isomorphism `SSet.coherentIso` into a discretely fibrant Segal space are
its invertible edges, up to homotopy.  For the walking chain of three edges, adjacent two of which
compose to identities, this is known.  Filling inner horns turns the walking chain into a
quasicategory, of which the walking isomorphism is a retract.  So the Segal space is complete
exactly when restriction along the map of the walking isomorphism to a point is a weak equivalence.

## Main results

* `Published3.Links.WalkingChain.exists_retract`: the walking isomorphism as a retract.
* `Published3.Links.WalkingChain.exists_rlp_coherentIso`: its maps are the invertible edges.
* `Published3.Links.WalkingChain.isWeakEquivalence_toInvertibleEdges_iff`: completeness.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite SSet
open Canon hiding IsWeakEquivalence
open Canon.SimplicialSpace
open InfinityCat (forwardEdge)

universe u

namespace Published3.Links.WalkingChain

/-- Maps into the walking isomorphism are determined by the vertices. -/
theorem coherentIso_hom_ext {Y : SSet.{u}} {f g : Y ⟶ SSet.coherentIso.{u}}
    (h : ∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) : f = g := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun y =>
    CategoryTheory.Functor.ext (fun l => ?_) fun _ _ _ => Subsingleton.elim (α := Unit) _ _
  have key : ∀ φ : Y ⟶ SSet.coherentIso.{u}, (φ.app n y).obj l =
      (φ.app (op ⦋0⦌) (Y.map (SimplexCategory.const ⦋0⦌ n.unop l).op y)).obj (0 : Fin 1) :=
    fun φ => (congrArg (fun c : SSet.coherentIso.{u} _⦋0⦌ => c.obj (0 : Fin 1))
      (NatTrans.naturality_apply φ (SimplexCategory.const ⦋0⦌ n.unop l).op y)).symm
  rw [key, key, h]

/-- The first edge of the walking chain. -/
abbrev firstEdge : Δ[1] ⟶ invertibleChainShape.{u} := SSet.stdSimplex.δ 2 ≫ chainTriangle 0

/-- The walking chain is contained in a quasicategory, by filling inner horns. -/
theorem exists_quasicategory :
    ∃ (Q : SSet.{u}) (i : invertibleChainShape.{u} ⟶ Q),
      Q.Quasicategory ∧ innerAnodyneExtensions i := by
  let F := MorphismProperty.factorizationData innerHornInclusions.{u}.rlp.llp
    innerHornInclusions.rlp (terminal.from invertibleChainShape.{u})
  exact ⟨F.Z, F.i, (quasicategory_iff_of_isTerminal F.p terminalIsTerminal).2 ⟨F.hp⟩, F.hi⟩

/-- In a quasicategory an edge is invertible if it begins a chain of three edges, adjacent two of
which compose to identities. -/
theorem isInvertibleEdge_of_triangles {Q : SSet.{u}} [Q.Quasicategory] {τ₀ τ₁ : Q _⦋2⦌}
    {a b : Q _⦋0⦌} (h : Q.δ 0 τ₀ = Q.δ 2 τ₁) (ha : Q.δ 1 τ₀ = Q.σ 0 a) (hb : Q.δ 1 τ₁ = Q.σ 0 b) :
    Q.IsInvertibleEdge (Q.δ 2 τ₀) := by
  have d₁₂ : ∀ τ : Q _⦋2⦌, Q.δ 1 (Q.δ 1 τ) = Q.δ 1 (Q.δ 2 τ) :=
    SSet.δ_comp_δ_self_apply (i := (1 : Fin 2))
  have d₀₁ : ∀ τ : Q _⦋2⦌, Q.δ 0 (Q.δ 0 τ) = Q.δ 0 (Q.δ 1 τ) :=
    SSet.δ_comp_δ_self_apply (i := (0 : Fin 2))
  have d₀₂ : ∀ τ : Q _⦋2⦌, Q.δ 0 (Q.δ 2 τ) = Q.δ 1 (Q.δ 0 τ) :=
    SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide)
  have σ₁ : ∀ x : Q _⦋0⦌, Q.δ 1 (Q.σ 0 x) = x := SSet.δ_comp_σ_succ_apply 0
  have σ₀ : ∀ x : Q _⦋0⦌, Q.δ 0 (Q.σ 0 x) = x := SSet.δ_comp_σ_self_apply 0
  have h₁ : Q.δ 1 (Q.δ 0 τ₀) = b := by rw [h, ← d₁₂, hb, σ₁]
  have h₀ : Q.δ 0 (Q.δ 0 τ₀) = a := by rw [d₀₁, ha, σ₀]
  let f : Edge a b := .mk (Q.δ 2 τ₀) (by rw [← d₁₂, ha, σ₁]) (by rw [d₀₂, h₁])
  let e : Edge b a := .mk (Q.δ 0 τ₀) h₁ h₀
  let k : Edge a b := .mk (Q.δ 0 τ₁) (by rw [← d₀₂, ← h, h₀]) (by rw [d₀₁, hb, σ₀])
  let s : Edge.CompStruct e k (Edge.id b) := .mk τ₁ h.symm rfl hb
  let t : Edge.CompStruct f e (Edge.id a) := .mk τ₀ rfl rfl ha
  have he := (isInvertibleEdge_iff_isIso_homMk e).1 (isInvertibleEdge_of_left_right e s t)
  refine (isInvertibleEdge_iff_isIso_homMk f).2 ?_
  have h2 := (Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_id _)
  rw [← IsIso.eq_comp_inv] at h2
  rw [h2]
  infer_instance

/-- The first edge of the walking chain becomes invertible in every quasicategory. -/
theorem isInvertibleEdge_firstEdge {Q : SSet.{u}} [Q.Quasicategory]
    (i : invertibleChainShape.{u} ⟶ Q) :
    Q.IsInvertibleEdge (SSet.yonedaEquiv (firstEdge ≫ i)) := by
  have hδ : ∀ (j : Fin 3) (t : Δ[2] ⟶ invertibleChainShape.{u}),
      SSet.yonedaEquiv ((SSet.stdSimplex.δ j ≫ t) ≫ i) = Q.δ j (SSet.yonedaEquiv (t ≫ i)) :=
    fun j t => by rw [Category.assoc]; exact SSet.stdSimplex.yonedaEquiv_δ_comp _ _
  have hσ : ∀ j : Fin 2, Q.δ 1 (SSet.yonedaEquiv (chainTriangle j ≫ i)) =
      Q.σ 0 (SSet.yonedaEquiv (chainVertex j ≫ i)) := fun j => by
    rw [← hδ]
    refine (congrArg (fun t => SSet.yonedaEquiv (t ≫ i)) (chainTriangle_collapsed j)).trans ?_
    rw [Category.assoc]
    exact SSet.stdSimplex.yonedaEquiv_σ_comp _ _
  rw [hδ]
  refine isInvertibleEdge_of_triangles ?_ (hσ 0) (hσ 1)
  rw [← hδ, ← hδ, chainTriangle_glued]

variable (X : SimplicialSpace.{u})

/-- Restriction along a composite. -/
theorem precomp_discreteSpaceMap_comp {K L M : SSet.{u}} (c : K ⟶ L) (d : L ⟶ M) :
    mapSpace.precomp (discreteSpaceMap (c ≫ d)) X =
      mapSpace.precomp (discreteSpaceMap d) X ≫
        mapSpace.precomp (discreteSpaceMap c) X :=
  mapSpace.precomp_comp (discreteSpaceMap c) (discreteSpaceMap d) X

/-- Maps of the walking chain are the chains of edges adjacent two of which compose to
identities. -/
theorem exists_chainsIso :
    ∃ e : mapSpace (discreteSpace invertibleChainShape.{u}) X ≅ X.invertibleChains,
      e.hom ≫ X.chainEdge = mapSpace.precomp (discreteSpaceMap firstEdge) X ≫
        (evalStd ⦋1⦌ X).hom := by
  let T := mapSpace (discreteSpace retractionShape.{u}) X
  let fT : T ⟶ X _⦋2⦌ :=
    mapSpace.precomp (discreteSpaceMap (pushout.inl _ _)) X ≫ (evalStd ⦋2⦌ X).hom
  let gT : T ⟶ X _⦋0⦌ :=
    mapSpace.precomp (discreteSpaceMap (pushout.inr _ _)) X ≫ (evalStd ⦋0⦌ X).hom
  have pbT : IsPullback fT gT (X.face₂ 1) X.deg₀ :=
    (mapSpace.isPullback_precomp (isPushout_discreteSpaceMap
        (IsPushout.of_hasPushout _ _)) X).of_iso
      (Iso.refl _) (evalStd ⦋2⦌ X) (evalStd ⦋0⦌ X) (evalStd ⦋1⦌ X) (by simp [fT]) (by simp [gT])
      (evalStd_naturality (SimplexCategory.δ (1 : Fin 3)) X)
      (evalStd_naturality (SimplexCategory.σ (0 : Fin 1)) X)
  let eT : T ≅ X.retractions := pbT.isoPullback
  have hT : ∀ i : Fin 3, mapSpace.precomp (discreteSpaceMap (retractionShapeEdge i)) X ≫
      (evalStd ⦋1⦌ X).hom = eT.hom ≫ pullback.fst _ _ ≫ X.face₂ i := fun i ↦ by
    rw [← Category.assoc eT.hom, show eT.hom ≫ pullback.fst _ _ = fT from
      pbT.isoPullback_hom_fst]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (evalStd_naturality (SimplexCategory.δ i) X))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    congr 1
  have pbQ : IsPullback
      (mapSpace.precomp (discreteSpaceMap (pushout.inl _ _)) X ≫ eT.hom)
      (mapSpace.precomp (discreteSpaceMap (pushout.inr _ _)) X ≫ eT.hom)
      X.retractionInverse X.retractionEdge :=
    (mapSpace.isPullback_precomp (isPushout_discreteSpaceMap
        (IsPushout.of_hasPushout _ _)) X).of_iso
      (Iso.refl _) eT eT (evalStd ⦋1⦌ X) (Category.id_comp _).symm (Category.id_comp _).symm
      (hT 0) (hT 2)
  refine ⟨pbQ.isoPullback, ?_⟩
  have h₁ : pbQ.isoPullback.hom ≫ pullback.fst _ _ =
      mapSpace.precomp (discreteSpaceMap (pushout.inl _ _)) X ≫ eT.hom :=
    pbQ.isoPullback_hom_fst
  have h₂ : firstEdge.{u} = retractionShapeEdge 2 ≫ pushout.inl _ _ := (Category.assoc _ _ _).symm
  rw [← Category.assoc, h₁, Category.assoc, h₂, precomp_discreteSpaceMap_comp, Category.assoc, hT]

/-- The map of the walking chain to the walking isomorphism. -/
theorem exists_chainToIso :
    ∃ c : invertibleChainShape.{u} ⟶ SSet.coherentIso.{u}, firstEdge ≫ c = forwardEdge := by
  have key : ∀ (i : Fin 4) (v : Fin 4 → Bool) (b : Bool)
      (_ : ∀ k, v ((SimplexCategory.δ i).toOrderHom ((SimplexCategory.δ 1).toOrderHom k)) = b),
      SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ SSet.stdSimplex.δ i ≫ isoSimplex.{u} v =
        SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ isoSimplex fun _ => b :=
    fun i v b hb => (congrArg (_ ≫ ·) (map_isoSimplex (SimplexCategory.δ i) v)).trans
      ((map_isoSimplex _ _).trans ((congrArg isoSimplex (funext hb)).trans
        (map_isoSimplex (SimplexCategory.σ (0 : Fin 1)) fun _ => b).symm))
  let v : Fin 4 → Bool := ![false, true, false, true]
  obtain ⟨f, hf, -, -⟩ := exists_rezkDesc (isoSimplex.{u} v) (isoSimplex fun _ => false)
    (isoSimplex fun _ => true) (key 3 v false (by decide)) (key 0 v true (by decide))
  have hv : isoSimplex.{u} (fun k => v ((SimplexCategory.δ 3).toOrderHom
      ((SimplexCategory.δ 2).toOrderHom k))) = forwardEdge := by
    apply SSet.yonedaEquiv.injective
    apply Codiscrete.equivFun.injective
    refine funext fun k => ?_
    fin_cases k <;> rfl
  refine ⟨toRezk ≫ f, Eq.trans ?_ hv⟩
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (SSet.stdSimplex.δ 2 ≫ ·) ?_)
    (map_isoSimplex (SimplexCategory.δ (2 : Fin 3))
      fun k => v ((SimplexCategory.δ 3).toOrderHom k)))
  refine Eq.trans ?_ (map_isoSimplex (SimplexCategory.δ (3 : Fin 4)) v)
  rw [← Category.assoc, chainTriangle_zero_toRezk, Category.assoc, hf]
  rfl

/-- A retract of a trivial fibration over the same base is one. -/
theorem rlp_retract {M N B : SSet.{u}} {G : N ⟶ B}
    (hG : (MorphismProperty.monomorphisms SSet.{u}).rlp G) (r : M ⟶ N) (s : N ⟶ M)
    (h : r ≫ s = 𝟙 _) (hs : s ≫ r ≫ G = G) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (r ≫ G) := fun A B j hj => ⟨fun {u v} w => by
  have := hG j hj
  have sq : CommSq (u ≫ r) j G v := ⟨(Category.assoc _ _ _).trans w.w⟩
  refine CommSq.HasLift.mk' ⟨sq.lift ≫ s, ?_, ?_⟩
  · rw [← Category.assoc, sq.fac_left, Category.assoc, h, Category.comp_id]
  · rw [Category.assoc, hs, sq.fac_right]⟩

/-- The walking isomorphism is a retract of a simplicial set obtained from the walking chain by
filling inner horns. -/
theorem exists_retract :
    ∃ (Q : SSet.{u}) (i : invertibleChainShape.{u} ⟶ Q) (φ : SSet.coherentIso.{u} ⟶ Q)
      (r : Q ⟶ SSet.coherentIso.{u}), innerAnodyneExtensions i ∧ φ ≫ r = 𝟙 _ ∧
        forwardEdge ≫ φ = firstEdge ≫ i ∧ (firstEdge ≫ i) ≫ r = forwardEdge := by
  obtain ⟨Q, i, hQ, hi⟩ := exists_quasicategory.{u}
  obtain ⟨φ, hφ⟩ :=
    InfinityCat.exists_coherentIso_of_isInvertibleEdge (isInvertibleEdge_firstEdge i)
  rw [Equiv.symm_apply_apply] at hφ
  obtain ⟨c, hc⟩ := exists_chainToIso.{u}
  have : HasLiftingProperty i (terminal.from SSet.coherentIso.{u}) := hi _
    ((quasicategory_iff_of_isTerminal (terminal.from SSet.coherentIso.{u}) terminalIsTerminal).1
      inferInstance).mem
  have sq : CommSq c i (terminal.from SSet.coherentIso.{u}) (terminal.from Q) :=
    ⟨terminal.hom_ext _ _⟩
  have hr : (firstEdge ≫ i) ≫ sq.lift = forwardEdge :=
    (Category.assoc _ _ _).trans ((congrArg (firstEdge ≫ ·) sq.fac_left).trans hc)
  have h : forwardEdge ≫ φ ≫ sq.lift = forwardEdge :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sq.lift) hφ).trans hr)
  refine ⟨Q, i, φ, sq.lift, hi, coherentIso_hom_ext fun y => ?_, hφ, hr⟩
  obtain ⟨z, hz⟩ := FurtherTheory.RelativeLocalization.surjective_forwardEdge_app_zero y
  have h' := congrArg (fun f => f.app (op ⦋0⦌) z) h
  exact hz ▸ h'

/-- Maps of the walking isomorphism into a discretely fibrant Segal space are its invertible edges,
up to homotopy. -/
theorem exists_rlp_coherentIso {X : SimplicialSpace.{u}} (hF : X.IsDiscretelyFibrant)
    (hX : X.IsSegalSpace) :
    ∃ p : mapSpace (discreteSpace SSet.coherentIso.{u}) X ⟶ X.invertibleEdges,
      p ≫ X.invertibleEdges.ι =
        mapSpace.precomp (discreteSpaceMap forwardEdge) X ≫ (evalStd ⦋1⦌ X).hom ∧
      (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
  obtain ⟨q, hq, hq'⟩ := (hF.isStrictSegal hX).exists_rlp_invertibleChains
  obtain ⟨e, he⟩ := exists_chainsIso X
  obtain ⟨Q, i, φ, r, hi, hφr, hφ, hr⟩ := exists_retract.{u}
  let G : mapSpace (discreteSpace Q) X ⟶ X.invertibleEdges :=
    mapSpace.precomp (discreteSpaceMap i) X ≫ e.hom ≫ q
  have hG : G ≫ X.invertibleEdges.ι =
      mapSpace.precomp (discreteSpaceMap (firstEdge ≫ i)) X ≫ (evalStd ⦋1⦌ X).hom := by
    rw [precomp_discreteSpaceMap_comp, Category.assoc, Category.assoc, Category.assoc, hq, he]
  have hG' : (MorphismProperty.monomorphisms SSet.{u}).rlp G :=
    MorphismProperty.comp_mem _ _ _ (restrictionEquivalences_of_innerAnodyne hF hX hi)
      (MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ e.hom) hq')
  refine ⟨mapSpace.precomp (discreteSpaceMap r) X ≫ G, ?_,
    rlp_retract hG' _ (mapSpace.precomp (discreteSpaceMap φ) X) ?_ ?_⟩
  · rw [Category.assoc, hG, ← Category.assoc]
    exact congrArg (· ≫ _) ((precomp_discreteSpaceMap_comp X _ r).symm.trans
      (congrArg (fun f => mapSpace.precomp (discreteSpaceMap f) X) hr))
  · refine (precomp_discreteSpaceMap_comp X φ r).symm.trans ?_
    rw [hφr]
    exact mapSpace.precomp_id _ _
  · have h : (firstEdge ≫ i) ≫ r ≫ φ = firstEdge ≫ i :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ) hr).trans hφ)
    rw [← cancel_mono X.invertibleEdges.ι, Category.assoc, Category.assoc, hG, ← Category.assoc,
      ← Category.assoc, ← precomp_discreteSpaceMap_comp]
    exact congrArg (· ≫ _) ((precomp_discreteSpaceMap_comp X _ (r ≫ φ)).symm.trans
      (congrArg (fun f => mapSpace.precomp (discreteSpaceMap f) X) h))

/-- A discretely fibrant Segal space is complete exactly when its maps of the walking isomorphism
are its objects. -/
theorem isWeakEquivalence_toInvertibleEdges_iff {X : SimplicialSpace.{u}}
    (hF : X.IsDiscretelyFibrant) (hX : X.IsSegalSpace) :
    Canon.IsWeakEquivalence X.toInvertibleEdges ↔ Canon.IsWeakEquivalence (mapSpace.precomp
      (discreteSpaceMap (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u})) X) := by
  obtain ⟨p, hp, hp'⟩ := exists_rlp_coherentIso hF hX
  have e : forwardEdge.{u} ≫ SSet.stdSimplex.isTerminalObj₀.from _ =
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have h : mapSpace.precomp
      (discreteSpaceMap (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u})) X ≫ p =
        (evalStd ⦋0⦌ X).hom ≫ X.toInvertibleEdges := by
    rw [← cancel_mono X.invertibleEdges.ι, Category.assoc, hp, ← Category.assoc,
      ← precomp_discreteSpaceMap_comp, e, Category.assoc]
    exact evalStd_naturality (SimplexCategory.σ (0 : Fin 1)) X
  rw [← Canon.IsWeakEquivalence.comp_iff_right (.of_isIso (evalStd ⦋0⦌ X).hom), ← h,
    Canon.IsWeakEquivalence.comp_iff_left (.of_rlp hp')]

end Published3.Links.WalkingChain
