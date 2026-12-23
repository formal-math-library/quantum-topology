import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.LanglandsSpectral.HK.Family.FamilyEdges
import Canon.Lemmas.LanglandsSpectral.HK.Family.SplitParts

/-!
# Invertible edges of a fibre of a family on correspondences

An invertible edge of the fibre of a family on correspondences over a tuple has an invertible
step from the lowest to the highest triple of levels, so its section takes each degenerate point
along that step to a coCartesian edge.

## Main results

* `LanglandsTheory.isCoCartesianEdge_app_of_invStruct`
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p] {σ₀ : ComposableArrows O 0}

/-- **An invertible edge of the fibre has coCartesian components** at the degenerate points over
the step from the lowest to the highest triple of levels. -/
theorem isCoCartesianEdge_app_of_invStruct {x : (correspondenceFamily ω β p) _⦋1⦌}
    {a b : (tupleFibre ω β p σ₀) _⦋0⦌} (g : Edge a b) (hg : Nonempty g.InvStruct)
    (hx : g.edge.1 = x) (z : (partPoints ω x.1) _⦋1⦌)
    (h₀ : tripleOf (partAt ω _ z 0) = mkTriple (n := 1) 0 0 1)
    (h₁ : tripleOf (partAt ω _ z 1) = mkTriple (n := 1) 1 1 1)
    (hv : ∃ v, (pullback.snd _ ω).app _ z = W.σ 0 v) :
    IsCoCartesianEdge p (x.2.1.app _ z) := by
  subst hx
  obtain ⟨I⟩ := hg
  obtain ⟨e, he₀, he₁⟩ := g
  obtain ⟨s, hs, rfl⟩ := exists_sectionSimplex_eq e
  obtain ⟨v, hv⟩ := hv
  -- the step is invertible
  let F := valueFunctor hs
  have hrest : ∀ {k l : ℕ} {t : partPoints ω (constantChain σ₀ l) ⟶ E}
      (ht : IsCorrespondenceSection ω β p (constantChain σ₀ l) t) (θ : ⦋k⦌ ⟶ ⦋l⦌),
      IsCorrespondenceSection ω β p (constantChain σ₀ k)
        (partsMap ω σ₀ (tripleMap θ.toOrderHom) ≫ t) := fun ht θ =>
    isCorrespondenceSection_partsMap ω β p σ₀ ht _ fun _ _ h => congrArg θ.toOrderHom h
  obtain ⟨S, hS, hS'⟩ := exists_sectionSimplex_eq I.homInvId.simplex
  obtain ⟨T, hT, hT'⟩ := exists_sectionSimplex_eq I.invHomId.simplex
  obtain ⟨s₀, hs₀, hs₀'⟩ := exists_sectionSimplex_eq a
  obtain ⟨t₀, ht₀, ht₀'⟩ := exists_sectionSimplex_eq b
  let α : mkTriple (n := 1) 0 0 1 ⟶ mkTriple 0 1 1 := homOfLE (by decide)
  let i : mkTriple (n := 1) 0 1 1 ⟶ mkTriple 1 1 1 := homOfLE (by decide)
  have hmono : IsSplitMono (F.map α) := by
    refine isSplitMono_valueFunctor_map hS hs₀ hs
      (sectionSimplex_inj (hs := hrest hS _) (hs' := hrest hs₀ (SimplexCategory.σ 0)) ?_)
      (sectionSimplex_inj (hs := hrest hS _) (hs' := hs) ?_)
    · exact (map_sectionSimplex hS _ _).symm.trans ((congrArg _ hS').trans
        (I.homInvId.d₁.trans ((congrArg _ hs₀'.symm).trans (map_sectionSimplex hs₀ _ _))))
    · exact (map_sectionSimplex hS _ _).symm.trans ((congrArg _ hS').trans I.homInvId.d₂)
  have hepi : IsSplitEpi (F.map α) := by
    refine isSplitEpi_valueFunctor_map hT ht₀ hs
      (sectionSimplex_inj (hs := hrest hT _) (hs' := hrest ht₀ (SimplexCategory.σ 0)) ?_)
      (sectionSimplex_inj (hs := hrest hT _) (hs' := hs) ?_)
    · exact (map_sectionSimplex hT _ _).symm.trans ((congrArg _ hT').trans
        (I.invHomId.d₁.trans ((congrArg _ ht₀'.symm).trans (map_sectionSimplex ht₀ _ _))))
    · exact (map_sectionSimplex hT _ _).symm.trans ((congrArg _ hT').trans I.invHomId.d₀)
  have : IsIso (F.map α) := isIso_of_mono_of_isSplitEpi _
  have : IsIso (F.map i) := isIso_valueFunctor_map hs i rfl
  have hiso : IsIso (F.map (α ≫ i)) := by
    rw [Functor.map_comp]
    infer_instance
  obtain ⟨J⟩ := SSet.nonempty_invStruct_of_isIso_homMk (valueEdge hs (α ≫ i).le) hiso
  -- its component at the point under `z`
  let k : (partPoints ω (constantChain σ₀ 0)) _⦋0⦌ :=
    (partPoints ω (constantChain σ₀ 0)).δ 1 ((collapse ω σ₀ 1).app _ z)
  refine isCoCartesianEdge_of_invStruct p ⟨(J.map
    (lift (SSet.const k) (𝟙 _) ≫ vertexFamily ω β p σ₀)).ofEq ?_⟩
  let u : (partPoints ω (constantChain σ₀ 0) ⊗ Δ[1] : SSet.{w}) _⦋1⦌ :=
    ((partPoints ω (constantChain σ₀ 0)).σ 0 k, stdSimplex.objEquiv.symm (𝟙 _))
  have hz : (insertParts ω σ₀ (pairHom (α ≫ i).le)).app _ u = z := by
    have hlast : (partAt ω _ z 0).last = (partAt ω _ z 1).last :=
      (congrArg (fun t => OrderDual.ofDual t.1.2.2) h₀).trans
        (congrArg (fun t => OrderDual.ofDual t.1.2.2) h₁).symm
    have hroot : HEq (partAt ω _ z 1).root (partAt ω _ z 0).root := by
      have f := ((pullback.fst (nerveMap (SubOperation.toOperation _)) ω).app _ z).map
        (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
      revert f
      change (partAt ω _ z 0 ⟶ partAt ω _ z 1) → HEq (partAt ω _ z 1).root (partAt ω _ z 0).root
      revert hlast
      generalize partAt ω _ z 0 = x
      generalize partAt ω _ z 1 = y
      obtain ⟨xf, xl, xla, _, _, xr⟩ := x
      obtain ⟨yf, yl, yla, _, _, yr⟩ := y
      rintro rfl f
      exact heq_of_eq (Option.some_injective _
        ((positionMap_map_self f.last_le yr).symm.trans f.map_root))
    have hk : ∀ j : Fin 2, HEq (partAt ω (constantChain σ₀ 0) u.1 j).root
        (partAt ω _ z 0).root := fun j =>
      (congr_arg_heq SubOperation.root (((partAt_map ω _ (SimplexCategory.σ 0).op k j).trans
        (congrArg (partAt ω (constantChain σ₀ 0) k) (Subsingleton.elim (α := Fin 1) _ 0))).trans
        ((partAt_map ω _ (SimplexCategory.δ (1 : Fin 2)).op _ 0).trans
          (partAt_restrict ω (constantChain σ₀ 0) (OrderHom.const _ 0) z 0)))).trans HEq.rfl
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) (chain_ext fun j => ?_) ?_
    · refine (partAt_insertParts ω σ₀ _ u j).trans ?_
      fin_cases j
      · exact part_ext h₀.symm (hk 0)
      · exact part_ext h₁.symm ((hk 1).trans hroot.symm)
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (insertParts_snd ω σ₀ _) _) u).trans ?_
      refine Eq.trans ?_ hv.symm
      change (pullback.snd _ ω).app _ ((partPoints ω (constantChain σ₀ 0)).σ 0 k) = _
      refine (NatTrans.naturality_apply (pullback.snd _ ω) (SimplexCategory.σ (0 : Fin 1)).op
        k).trans (congrArg (W.σ 0) ?_)
      refine (NatTrans.naturality_apply (pullback.snd _ ω) (SimplexCategory.δ (1 : Fin 2)).op
        _).trans ?_
      refine (congrArg (W.δ 1) ((ConcreteCategory.congr_hom (NatTrans.congr_app
        (restrict_snd ω (σ := constantChain σ₀ 0) _) _) z).trans hv)).trans ?_
      exact δ_comp_σ_succ_apply (i := (0 : Fin 1)) v
  change (vertexFamily ω β p σ₀).app _
    ((SSet.const k : _ ⟶ partPoints ω (constantChain σ₀ 0)).app _ (valueEdge hs (α ≫ i).le).edge,
      (valueEdge hs (α ≫ i).le).edge) = s.app _ z
  rw [← hz, const_app_one]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (whiskerLeft_valueSimplex ω β p σ₀ hs (pairHom (α ≫ i).le)) (op ⦋1⦌)) u)
  rfl

end LanglandsTheory

end
