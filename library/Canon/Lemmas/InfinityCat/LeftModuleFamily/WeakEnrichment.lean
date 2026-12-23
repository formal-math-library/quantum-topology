import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.InfinityCat.LeftModuleFamily.ModuleEnrichment
import Canon.Lemmas.InfinityCat.LeftModuleFamilyEquivalence
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.NFinIsofibration
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.OrderedMonoidLeftModules
import Canon.Lemmas.FurtherNotions.ModuleTensor.UnmarkedEdges

/-!
# Weak enrichments over a symmetric monoidal infinity-category

The objects of a weak enrichment whose object over the set without points lies in a given class are
a weak enrichment again, whether or not this class is closed under the action.

## Main results

* `InfinityCat.IsWeakEnrichment.fullSubcomplex_ι_comp`: full parts are weak enrichments.
* `InfinityCat.leftModuleFamily.exists_lift_fullSubcomplex`: their left modules.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

namespace InfinityCat

/-- A Cartesian edge between vertices of a full part is Cartesian for the restricted map. -/
theorem isCartesianEdge_fullSubcomplex_ι_comp {X S : SSet.{u}} (p : X ⟶ S) (P : Set (X _⦋0⦌))
    (e : (fullSubcomplex X P : SSet.{u}) _⦋1⦌) (h : SSet.IsCartesianEdge p e.1) :
    SSet.IsCartesianEdge ((fullSubcomplex X P).ι ≫ p) e := by
  intro n σ τ hσ sq
  have sq' : CommSq (σ ≫ (fullSubcomplex X P).ι) Λ[n + 2, Fin.last (n + 2)].ι p τ :=
    ⟨(Category.assoc _ _ _).trans sq.w⟩
  obtain ⟨⟨l⟩⟩ := h n (σ ≫ (fullSubcomplex X P).ι) τ (congrArg Subtype.val hσ) sq'
  have hl : Subcomplex.range l.l ≤ fullSubcomplex X P := range_le_fullSubcomplex _ fun y => by
    have hy : y ∈ (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [horn_obj_eq_univ _ 0]
      exact Set.mem_univ _
    exact congrArg (fun φ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ X => φ.app _ ⟨y, hy⟩)
      l.fac_left ▸ (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨y, hy⟩).2
  exact ⟨⟨⟨Subcomplex.lift l.l hl, (cancel_mono (fullSubcomplex X P).ι).1 l.fac_left,
    l.fac_right⟩⟩⟩

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- The objects of a weak enrichment whose object over the set without points lies in a given class
are a weak enrichment again. -/
theorem IsWeakEnrichment.fullSubcomplex_ι_comp (h : IsWeakEnrichment q s r) (P : Set (M _⦋0⦌))
    (hin' : ∀ e : M _⦋1⦌, NFin.IsInertEdge ((nerveMap MarkedFin.withMarked).app _ (s.app _ e)) →
      IsCoCartesianEdge s e → (M.δ 1 e ∈ P ↔ M.δ 0 e ∈ P)) :
    IsWeakEnrichment q ((fullSubcomplex M P).ι ≫ s) ((fullSubcomplex M P).ι ≫ r) := by
  obtain ⟨h, hq, ⟨hM, hW, hp, hlift⟩, hinert, hpair⟩ := h
  have h' : ((fullSubcomplex M P).ι ≫ r) ≫ q = ((fullSubcomplex M P).ι ≫ s) ≫ NMarked.collapse := by
    rw [Category.assoc, h, Category.assoc]
  have hp' : pullback.lift ((fullSubcomplex M P).ι ≫ r) ((fullSubcomplex M P).ι ≫ s) h' =
      (fullSubcomplex M P).ι ≫ pullback.lift r s h :=
    pullback.hom_ext ((pullback.lift_fst _ _ _).trans (by rw [Category.assoc, pullback.lift_fst]))
      ((pullback.lift_snd _ _ _).trans (by rw [Category.assoc, pullback.lift_snd]))
  have hmem : ∀ e : M _⦋1⦌, M.δ 1 e ∈ P → M.δ 0 e ∈ P → e ∈ (fullSubcomplex M P).obj (op ⦋1⦌) :=
    fun e h₁ h₀ => mem_fullSubcomplex_of_edge (Edge.mk e rfl rfl) h₁ h₀
  have hco : ∀ e : (fullSubcomplex M P : SSet.{u}) _⦋1⦌, IsCoCartesianEdge s e.1 →
      IsCoCartesianEdge ((fullSubcomplex M P).ι ≫ s) e := fun e he =>
    isCoCartesianEdge_fullSubcomplex_ι_comp s P e he
  refine ⟨h', hq, (congrArg IsIsofibration hp').mpr ⟨inferInstance, hW, ?_, ?_⟩, ?_, ?_⟩
  · exact ⟨innerFibrations.comp_mem _ _ (innerFibration_ι_fullSubcomplex _).mem hp.mem⟩
  · intro x y f hf
    obtain ⟨x', e, ⟨I⟩, hef⟩ := hlift x.1 y f hf
    have he : IsInvertibleEdge e := ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
    have hs : InnerFibration s := by
      have : InnerFibration q := hq.isCoCartesianFibration.1
      rw [← pullback.lift_snd r s h]
      exact ⟨innerFibrations.comp_mem _ _ hp.mem (innerFibrations.pullback_snd _ _ this.mem)⟩
    have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
    have hin : NFin.IsInertEdge ((nerveMap MarkedFin.withMarked).app _ (s.app _ e.edge)) := by
      have hse : IsInvertibleEdge (e.map s) :=
        ⟨(I.map s).inv, (I.map s).inv, ⟨(I.map s).homInvId⟩, ⟨(I.map s).invHomId⟩⟩
      obtain ⟨a, b, f, hf⟩ := ComposableArrows.mk₁_surjective (s.app _ e.edge)
      have := isIso_of_isInvertibleEdge_edgeMk f (isInvertibleEdge_of_edge_eq (f := e.map s) hf hse)
      exact (congrArg (fun z => NFin.IsInertEdge ((nerveMap MarkedFin.withMarked).app _ z)) hf).mpr
        (FinPtd.IsInert.of_isIso (MarkedFin.withMarked.map f))
    have hx' : x' ∈ P := by
      have hin := hin' e.edge hin
        (isCoCartesianEdge_of_isInvertibleEdge hs e ((isInvertibleEdge_iff_edge _).1 he))
      rw [e.src_eq, e.tgt_eq] at hin
      exact hin.1 ((vertex_mem_fullSubcomplex_iff _).1 x.2)
    have he : e.edge ∈ (fullSubcomplex M P).obj (op ⦋1⦌) :=
      mem_fullSubcomplex_of_edge e ((vertex_mem_fullSubcomplex_iff _).1 x.2) hx'
    refine ⟨⟨x', (vertex_mem_fullSubcomplex_iff _).2 hx'⟩, Edge.mk ⟨e.edge, he⟩
      (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq), IsInvertibleEdge.nonempty_invStruct ?_, hef⟩
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' (X := (fullSubcomplex M P : SSet.{u}))
      ⟨e.edge, he⟩) rfl (isInvertibleEdge_fullSubcomplex ⟨e.edge, he⟩
        (isInvertibleEdge_of_edge_eq (f := e) rfl ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩))
  · intro x g hg hx
    obtain ⟨e, hx', rfl, he, her, hec⟩ := hinert x.1 g hg hx
    have h₁ : M.δ 1 e ∈ P := hx' ▸ (vertex_mem_fullSubcomplex_iff _).1 x.2
    let e' : (fullSubcomplex M P : SSet.{u}) _⦋1⦌ := ⟨e, hmem e h₁ ((hin' e hg he).1 h₁)⟩
    refine ⟨e', Subtype.ext hx', rfl, hco e' he, her, ?_⟩
    rw [hp']
    exact (isCartesianEdge_iff_isCoCartesianEdge_op _).1 (isCartesianEdge_fullSubcomplex_ι_comp
      _ _ _ ((isCartesianEdge_iff_isCoCartesianEdge_op e).2 hec))
  · intro n c x hc hx
    obtain ⟨e, he₁, he₂, he₃, he⟩ := hpair n c x.1 hc hx
    have h₀ : M.δ 0 e ∈ P := he₂ ▸ (vertex_mem_fullSubcomplex_iff _).1 x.2
    let e' : (fullSubcomplex M P : SSet.{u}) _⦋1⦌ := ⟨e, hmem e
      ((hin' e (he₃ ▸ NMarked.isInertEdge_forgetEdge n) he).2 h₀) h₀⟩
    exact ⟨e', he₁, Subtype.ext he₂, he₃, hco e' he⟩

namespace leftModuleFamily

variable {K V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}

/-- Left modules whose families lie in a full part with objects that are pairs are left modules in
this part. -/
theorem exists_lift_fullSubcomplex (P : Set (M _⦋0⦌))
    (hP : IsWeakEnrichment q ((fullSubcomplex M P).ι ≫ s) ((fullSubcomplex M P).ι ≫ r))
    (h : K ⟶ leftModuleFamily q s r A)
    (hh : ∀ y, ((NDelta.{u} 1 ◁ h) ≫ evaluation q s r A ≫ fst _ _).app (op ⦋0⦌) y ∈ P) :
    ∃ h' : K ⟶ leftModuleFamily q ((fullSubcomplex M P).ι ≫ s) ((fullSubcomplex M P).ι ≫ r) A,
      h' ≫ toBase _ _ _ _ = h ≫ toBase _ _ _ _ ∧ h' ≫ toAlgebra _ _ _ _ = h ≫ toAlgebra _ _ _ _ ∧
        (NDelta.{u} 1 ◁ h') ≫ evaluation _ _ _ _ ≫ ((fullSubcomplex M P).ι ▷ _) =
          (NDelta.{u} 1 ◁ h) ≫ evaluation _ _ _ _ := by
  have hr := range_le_fullSubcomplex _ hh
  have hG := Subcomplex.lift_ι _ hr
  obtain ⟨e, he⟩ : ∃ e : NDelta.{u} 1 ⊗ K ⟶ (coCartesianArrows q : SSet.{u}) ⊗ coCartesianArrows q,
      e ≫ ((coCartesianArrows q).ι ⊗ₘ (coCartesianArrows q).ι) =
        (NDelta.{u} 1 ◁ h) ≫ evaluation q s r A ≫ snd _ _ :=
    ⟨(NDelta.{u} 1 ◁ h) ≫ (NDelta.{u} 1 ◁ (leftModuleVertices q s r A).ι) ≫
      uncurry (leftModuleData.edges q s r A), by
        simp only [evaluation, Category.assoc, lift_snd]⟩
  have hb {Z : SSet.{u}} (φ : NDelta.{u} 1 ⊗ NMarked.{u} Unit ⟶ Z) :
      (NDelta.{u} 1 ◁ h) ≫ (NDelta.{u} 1 ◁ toBase q s r A) ≫ φ =
        (NDelta.{u} 1 ◁ (h ≫ toBase q s r A)) ≫ φ := by rw [whiskerLeft_comp, Category.assoc]
  have hs : e ≫ (edgeSides q ⊗ₘ edgeSides q) = lift
      (lift (Subcomplex.lift _ hr ≫ (fullSubcomplex M P).ι ≫ r)
        (lift ((NDelta.{u} 1 ◁ (h ≫ toBase q s r A)) ≫ nervePairArrow (MarkedFin.keepSteps ()))
          (fst _ _ ≫ algebraFamily q A)))
      (lift (Subcomplex.lift _ hr ≫ (fullSubcomplex M P).ι ≫ r)
        (lift ((NDelta.{u} 1 ◁ (h ≫ toBase q s r A)) ≫ nervePairArrow (MarkedFin.forgetSteps ()))
          (snd _ _ ≫ h ≫ toAlgebra q s r A))) := by
    rw [edgeSides, ← tensorHom_comp_tensorHom, reassoc_of% he, evaluation_edges, reassoc_of% hG]
    exact (comp_lift _ _ _).trans (congrArg₂ lift
      ((comp_lift _ _ _).trans (congrArg₂ lift rfl ((comp_lift _ _ _).trans
        (congrArg₂ lift (hb _) (whiskerLeft_fst_assoc _ _ _)))))
      ((comp_lift _ _ _).trans (congrArg₂ lift rfl ((comp_lift _ _ _).trans
        (congrArg₂ lift (hb _) (whiskerLeft_snd_assoc _ _ _))))))
  obtain ⟨h', h₁, h₂, h₃⟩ := exists_lift hP (h ≫ toBase q s r A) (h ≫ toAlgebra q s r A)
    (Subcomplex.lift _ hr) (e ≫ fst _ _) (e ≫ snd _ _)
    (by rw [Category.assoc, Category.assoc, toAlgebra_comp])
    (by rw [reassoc_of% hG, evaluation_fst_comp, hb])
    ((Category.assoc _ _ _).trans ((congrArg (e ≫ ·) (tensorHom_fst _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) hs).trans (lift_fst _ _)))))
    ((Category.assoc _ _ _).trans ((congrArg (e ≫ ·) (tensorHom_snd _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) hs).trans (lift_snd _ _)))))
    fun x ε hε => by
      refine isCoCartesianEdge_fullSubcomplex_ι_comp s P _ ?_
      refine (congrArg (IsCoCartesianEdge s) ?_).mpr
        (isCoCartesianEdge_evaluation_fst (h.app _ x) hε)
      refine (congrArg (fun φ : NDelta.{u} 1 ⊗ K ⟶ M => φ.app _ (ε, K.σ 0 x)) hG).trans ?_
      exact congrArg (fun y => ((evaluation q s r A).app _ (ε, y)).1) (σ_naturality_apply h 0 x)
  refine ⟨h', h₁, h₂, ?_⟩
  rw [reassoc_of% h₃, lift_whiskerRight, hG, lift_comp_fst_snd, he, ← Category.assoc,
    ← Category.assoc, lift_comp_fst_snd]

end leftModuleFamily

namespace OrderedMonoidModule

variable (G : Type u) [CommMonoid G] [PartialOrder G] [MulLeftMono G]

omit [PartialOrder G] [MulLeftMono G] in
variable {G} in
/-- A map that sends no point to the marked one keeps the marked element of a family. -/
theorem prod_keepMap_last {m n : ℕ} (f : Fin m → MarkedPos Unit n)
    (hf : ∀ i, f i ≠ MarkedPos.marked ()) (x : Fin (m + 1) → G) :
    ∏ i with MarkedPos.keepMap f i = some (Fin.last n), x i = x (Fin.last m) := by
  refine Finset.prod_eq_single_of_mem _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lastCases_last⟩) fun i hi hne => ?_
  induction i using Fin.lastCases with
  | last => exact absurd rfl hne
  | cast i =>
    have h : (f i).keep = some (Fin.last n) :=
      (Fin.lastCases_castSucc i).symm.trans (Finset.mem_filter.1 hi).2
    rcases hi : f i with _ | b | l
    · rw [hi] at h
      exact absurd h.symm (Option.some_ne_none _)
    · exact absurd hi (hf i)
    · rw [hi] at h
      exact absurd (Option.some.inj h) (Fin.castSucc_lt_last l).ne

/-- The objects `(c₁, …, cₙ, x)` of an ordered monoid, as a module over itself, with `x` in a given
set are a weak enrichment. -/
theorem isWeakEnrichment_fullSubcomplex (S : Set G) :
    let P := fullSubcomplex (nerve (OrderedElements (actionFunctor G)))
      {v | (nerveEquiv v).val (Fin.last _) ∈ S}
    IsWeakEnrichment (proj G) (P.ι ≫ toBase G) (P.ι ≫ toAlgebra G) := by
  refine (isCommutativeModule G).isWeakEnrichment.fullSubcomplex_ι_comp _
    fun e he hc => ?_
  have hu := isUnmarkedEdge_of_isInertEdge _ he
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hf := congrFun ((OrderedElements.isCoCartesianEdge_iff _ f).1 hc) (Fin.last _)
  exact (congrArg (· ∈ S) ((prod_keepMap_last f.1 hu x.val).symm.trans hf)).to_iff

end OrderedMonoidModule

end InfinityCat
