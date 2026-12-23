import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.FamiliesInvertible
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.MarkedDescent.Sections
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Extendable pairs and equivalences of coCartesian sections

For a coCartesian fibration over a quasicategory, restriction of coCartesian sections along a
monomorphism `i : C ⟶ K` is an isofibration: inner horns are filled relative to `C` and invertible
edges are lifted by transport.  So it is an equivalence exactly when coCartesian sections extend
from the image of `i`.

## Main results

* `InfinityCat.MarkedPair.isIsofibration_restrict`.
* `InfinityCat.MarkedPair.isEquivalence_restrict_iff_extends`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MorphismProperty

namespace InfinityCat.MarkedPair

variable {X S T C K L : SSet.{u}} {q : X ⟶ S} {g : K ⊗ T ⟶ S} {g' : C ⊗ T ⟶ S} {t : T _⦋0⦌}
  {i : C ⟶ K} {v : K ⟶ S}

/-- The sections at a vertex form a quasicategory. -/
theorem quasicategory_sectionsAt (hq : InnerFibration q) :
    Quasicategory (sectionsAt q g t : SSet.{u}) :=
  haveI : InnerFibration (coCartesianSectionsProj q g) := innerFibration_familiesProj hq
  inferInstance

/-- A marked map on the union over an inner horn of parameters extends. -/
theorem exists_marked_extension_innerHorn [InnerFibration q] (A : K.Subcomplex) {n : ℕ}
    {m : Fin (n + 3)} (h0 : 0 < m) (hn : m < Fin.last (n + 2))
    (f : (rim A ⊤ (Λ[n + 2, m] : (Δ[n + 2] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X)
    (hf : IsMarkedOver q v f) :
    ∃ G : (over Δ[n + 2] (⊤ : K.Subcomplex) : SSet.{u}) ⟶ X, IsMarkedOver q v G ∧
      ∀ (Δ : SimplexCategoryᵒᵖ) (x : (K ⊗ Δ[n + 2]).obj Δ)
        (h : x ∈ (rim A ⊤ (Λ[n + 2, m] : (Δ[n + 2] : SSet.{u}).Subcomplex)).obj Δ),
        G.app Δ ⟨x, h.1⟩ = f.app Δ ⟨x, h⟩ := by
  let U := A.unionProd (Λ[n + 2, m] : (Δ[n + 2] : SSet.{u}).Subcomplex)
  have hU : ∀ {Δ} (x : (K ⊗ Δ[n + 2]).obj Δ), x ∈ U.obj Δ →
      x ∈ (rim A ⊤ (Λ[n + 2, m] : (Δ[n + 2] : SSet.{u}).Subcomplex)).obj Δ :=
    fun x hx => ⟨trivial, hx⟩
  have hlp := innerAnodyneExtensions_unionProd_ι A
    (Λ[n + 2, m] : (Δ[n + 2] : SSet.{u}).Subcomplex)
    (innerAnodyneExtensions.horn_ι h0 hn)
  let f' : (U : SSet.{u}) ⟶ X := Subcomplex.homOfLE (fun _ x hx => hU x hx) ≫ f
  have sq : CommSq f' U.ι q (fst _ _ ≫ v) := ⟨by
    simp only [f', Category.assoc, hf.comp]
    rfl⟩
  have := hlp q (mem_innerFibrations q)
  refine ⟨(over Δ[n + 2] ⊤).ι ≫ sq.lift,
    ⟨by rw [Category.assoc, sq.fac_right], ?_⟩, fun Δ x hx => ?_⟩
  · rintro ⟨⟨e, y⟩, hy⟩ ⟨s, hs⟩
    obtain rfl : y = (Δ[n + 2] : SSet.{u}).σ 0 s := hs
    have hmem : ((e, (Δ[n + 2] : SSet.{u}).σ 0 s) : (K ⊗ Δ[n + 2]) _⦋1⦌) ∈ U.obj _ := by
      refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_)
      refine (Λ[n + 2, m] : (Δ[n + 2] : SSet.{u}).Subcomplex).map _ ?_
      rw [SSet.horn_obj_zero]
      trivial
    exact (congrArg (IsCoCartesianEdge q) (ConcreteCategory.congr_hom
      (NatTrans.congr_app sq.fac_left _) ⟨_, hmem⟩)).mpr (hf.edge_pair (hU _ hmem))
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left Δ) ⟨x, hx.2⟩

variable [Mono i] {F : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q g' t : SSet.{u})}

/-- Restriction along a monomorphism is an inner fibration. -/
theorem innerFibration_restrict [InnerFibration q] (hg : i ▷ T ≫ g = g')
    (hF : C ◁ F ≫ sectionFamily q g' t = i ▷ _ ≫ sectionFamily q g t) : InnerFibration F := by
  refine ⟨?_⟩
  rintro A B j ⟨m, h0, hn⟩
  refine ⟨fun {k b} sq => ?_⟩
  obtain ⟨l, hl₁, hl₂⟩ := exists_lift_restrict hg hF _ k b sq.w fun f hf => by
    have hr : Subcomplex.range (Λ[_, m] : (Δ[_] : SSet.{u}).Subcomplex).ι = Λ[_, m] :=
      Subfunctor.range_ι _
    revert f hf
    rw [hr]
    exact fun f hf => exists_marked_extension_innerHorn _ h0 hn f hf
  exact ⟨⟨⟨l, hl₁, hl₂⟩⟩⟩

/-- A family over `Δ[1]` on `C` with coCartesian components, starting at the restriction of a
family on `K`, extends to `K` by transport. -/
theorem exists_transport_family [Quasicategory S] (hq : IsCoCartesianFibration q)
    (a : K ⊗ Δ[0] ⟶ X) (ha : a ≫ q = fst _ _ ≫ v)
    (hae : ∀ (e : K _⦋1⦌) (y : (Δ[0] : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge q (a.app _ (e, (Δ[0] : SSet.{u}).σ 0 y)))
    (G : C ⊗ Δ[1] ⟶ X) (hG : G ≫ q = fst _ _ ≫ i ≫ v)
    (hG₀ : C ◁ stdSimplex.δ (1 : Fin 2) ≫ G = i ▷ _ ≫ a)
    (hGc : ∀ c : C _⦋0⦌,
      IsCoCartesianEdge q (G.app _ (C.σ 0 c, stdSimplex.objEquiv.symm (𝟙 _)))) :
    ∃ w : K ⊗ Δ[1] ⟶ X, w ≫ q = fst _ _ ≫ v ∧
      (∀ (e : K _⦋1⦌) (s : (Δ[1] : SSet.{u}) _⦋0⦌),
        IsCoCartesianEdge q (w.app _ (e, (Δ[1] : SSet.{u}).σ 0 s))) ∧
      (∀ k : K _⦋0⦌,
        IsCoCartesianEdge q (w.app _ (K.σ 0 k, stdSimplex.objEquiv.symm (𝟙 _)))) ∧
      K ◁ stdSimplex.δ (1 : Fin 2) ≫ w = a ∧ i ▷ _ ≫ w = G := by
  have hδ : ∀ {Δ} (z : (Δ[0] : SSet.{u}).obj Δ),
      (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app Δ z = endSimplex Δ 0 :=
    fun z => SSet.stdSimplex.ext _ _ fun j =>
      congrArg ((1 : Fin 2).succAbove) (Subsingleton.elim (α := Fin 1) _ (0 : Fin 1))
  have hpt : ∀ {Δ} (z z' : (Δ[0] : SSet.{u}).obj Δ), z = z' := fun z z' =>
    SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  let a' : K ⟶ X := lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ a
  obtain ⟨l, hlp, hlG, hl₀, hlE⟩ := hq.exists_transport_of_mono i a'
    (snd (Δ[1] : SSet.{u}) K ≫ v) (lift (snd _ _) (fst _ _) ≫ G)
    (by
      simp only [a', Category.assoc, ha]
      rw [lift_fst_assoc, lift_snd_assoc])
    (by
      simp only [Category.assoc, hG]
      rw [lift_fst_assoc, whiskerLeft_snd_assoc])
    (by
      ext Δ c
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ Δ)
        ((c, (SSet.const (stdSimplex.obj₀Equiv.symm 0) : C ⟶ Δ[0]).app Δ c) :
          (C ⊗ Δ[0]).obj Δ))
      exact congrArg (G.app Δ) (Prod.ext rfl (hδ _).symm))
    (fun c => by
      refine (congrArg (IsCoCartesianEdge q) ?_).mp (hGc c)
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const]
      rfl)
  have hb : ∀ e : K _⦋1⦌, IsCoCartesianEdge q
      (l.app _ ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), e)) := by
    intro e
    refine (congrArg (IsCoCartesianEdge q) ?_).mp (hae e (stdSimplex.obj₀Equiv.symm 0))
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ _) e).symm.trans
      (congrArg (fun z => l.app _ z) (Prod.ext
        (const_app_one (A := K) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) e) rfl)))
    exact congrArg (fun z => a.app _ z) (Prod.ext rfl
      (const_app_one (A := K) (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) e).symm)
  have hc : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge q (l.app _ (stdSimplex.objEquiv.symm (𝟙 _), K.σ 0 k)) := fun k => by
    have h := hlE k
    rwa [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const] at h
  refine ⟨lift (snd _ _) (fst _ _) ≫ l, by rw [Category.assoc, hlp, lift_snd_assoc],
    fun e s => ?_, hc, ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    fin_cases j
    · exact hb e
    · exact isCoCartesianEdge_end_one hq.1 l e (fun m => hc _) (hb e)
  · ext Δ ⟨k, z⟩
    refine (congrArg (fun p => l.app Δ p) 
      (Prod.ext (x := ((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app Δ z, k))
        (y := (endSimplex Δ 0, k)) (hδ z) rfl)).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ Δ) k).trans ?_)
    exact congrArg (fun p => a.app Δ p) (Prod.ext rfl (hpt _ _))
  · ext Δ ⟨c, s⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hlG Δ)
      ((s, c) : ((Δ[1] : SSet.{u}) ⊗ C).obj Δ)

omit [Mono i] in
/-- A family over `Δ[1]` of sections at a vertex, at a vertex of `K`. -/
theorem sectionFamily_app_σ {E : (sectionsAt q g t : SSet.{u}) _⦋1⦌} (k : K _⦋0⦌) :
    (K ◁ SSet.yonedaEquiv.symm E ≫ sectionFamily q g t).app _
        (K.σ 0 k, stdSimplex.objEquiv.symm (𝟙 _)) =
      (lift (SSet.const k) (𝟙 _) ≫ MonoidalClosed.uncurry
        ((coCartesianSections q g).ι ≫ fst _ _)).app _ E.1 := by
  rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc _ (sectionsAt q g t).ι,
    MonoidalClosed.uncurry_natural_left]
  refine congrArg (fun p => (MonoidalClosed.uncurry
    ((coCartesianSections q g).ι ≫ fst _ _)).app _ p) (Prod.ext ?_ ?_)
  · exact (const_app_one (A := (coCartesianSections q g : SSet.{u})) k _).symm
  · exact congrArg Subtype.val (yonedaEquiv_symm_app_id E)

omit [Mono i] in
/-- An edge of the sections at a vertex with coCartesian components is invertible. -/
theorem nonempty_invStruct_sectionsAt [Quasicategory S] [Quasicategory T]
    (hq : InnerFibration q) (E : (sectionsAt q g t : SSet.{u}) _⦋1⦌)
    (h : ∀ k : K _⦋0⦌, IsCoCartesianEdge q
      ((K ◁ SSet.yonedaEquiv.symm E ≫ sectionFamily q g t).app _
        (K.σ 0 k, stdSimplex.objEquiv.symm (𝟙 _)))) :
    Nonempty (Edge.mk' E).InvStruct := by
  have := hq
  have hdeg : (coCartesianSectionsProj q g).app _ E.1 = T.σ 0 t :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (fibre_ι_comp (coCartesianSectionsProj q g) t) _) E).trans (const_app_one t E)
  have hcomp := (whiskerLeft_sectionFamily_spec (SSet.yonedaEquiv.symm E)).1
  have hΓ : (coCartesianSections q g : SSet.{u}).IsInvertibleEdge E.1 := by
    refine isInvertibleEdge_coCartesianFamilies_of_forall (Edge.mk' E.1) (z := t) hdeg fun k => ?_
    obtain ⟨J⟩ := (h k).invStruct_of_degenerate (s := (baseAt g t).app _ k) (by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp _) _).trans ?_
      exact σ_naturality_apply (baseAt g t) 0 k)
    exact (congrArg X.IsInvertibleEdge (sectionFamily_app_σ k)).mp ⟨J.ofEq rfl⟩
  have : InnerFibration (coCartesianSectionsProj q g) := innerFibration_familiesProj hq
  exact IsCoCartesianEdge.invStruct_fibre (p := coCartesianSectionsProj q g) (Edge.mk' E)
    (isCoCartesianEdge_of_isInvertibleEdge this (Edge.mk' E.1) hΓ)

omit [Mono i] in
/-- An invertible edge of the sections at a vertex has coCartesian components. -/
theorem isCoCartesianEdge_component_sectionsAt [Quasicategory S] (hq : InnerFibration q)
    {x y : (sectionsAt q g t : SSet.{u}) _⦋0⦌} (f : Edge x y) (hf : Nonempty f.InvStruct)
    (k : K _⦋0⦌) : IsCoCartesianEdge q
      ((K ◁ SSet.yonedaEquiv.symm f.edge ≫ sectionFamily q g t).app _
        (K.σ 0 k, stdSimplex.objEquiv.symm (𝟙 _))) := by
  obtain ⟨I⟩ := hf
  rw [sectionFamily_app_σ]
  exact isCoCartesianEdge_of_isInvertibleEdge hq (Edge.mk' _)
    (LocalizationExistence.isInvertibleEdge_app _
      (LocalizationExistence.isInvertibleEdge_app (sectionsAt q g t).ι ⟨I.ofEq rfl⟩))

/-- An invertible edge of restricted sections starting at a restriction lifts by transport. -/
theorem exists_lift_invertible [Quasicategory S] [Quasicategory T] (hq : IsCoCartesianFibration q)
    (hg : i ▷ T ≫ g = g') (hF : C ◁ F ≫ sectionFamily q g' t = i ▷ _ ≫ sectionFamily q g t)
    (x : (sectionsAt q g t : SSet.{u}) _⦋0⦌) (y : (sectionsAt q g' t : SSet.{u}) _⦋0⦌)
    (f : Edge (F.app _ x) y) (hf : Nonempty f.InvStruct) :
    ∃ (x' : (sectionsAt q g t : SSet.{u}) _⦋0⦌) (e : Edge x x'),
      Nonempty e.InvStruct ∧ F.app _ e.edge = f.edge := by
  obtain ⟨huq, -⟩ := whiskerLeft_sectionFamily_spec (SSet.yonedaEquiv.symm f.edge)
  obtain ⟨hxq, hxe⟩ := whiskerLeft_sectionFamily_spec (SSet.yonedaEquiv.symm x)
  obtain ⟨w, hwq, hwe, hwc, hw₀, hwG⟩ := exists_transport_family (i := i) hq _ hxq hxe _
    (huq.trans (by rw [← hg, baseAt_whiskerRight])) (by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, yonedaEquiv_symm_δ, f.src_eq,
        ← SSet.yonedaEquiv_symm_comp, whiskerLeft_restrict_sectionFamily hF])
    (isCoCartesianEdge_component_sectionsAt hq.1 f hf)
  obtain ⟨h, hh⟩ := exists_hom_sectionsAt w hwq hwe
  obtain ⟨E, rfl⟩ := SSet.yonedaEquiv.symm.surjective h
  have hsrc : (sectionsAt q g t : SSet.{u}).δ 1 E = x := by
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [← yonedaEquiv_symm_δ]
    refine sectionsAt_hom_ext ?_
    rw [MonoidalCategory.whiskerLeft_comp_assoc, hh, hw₀]
  obtain ⟨J⟩ := nonempty_invStruct_sectionsAt hq.1 E fun k => by
    rw [hh]
    exact hwc k
  refine ⟨_, Edge.mk E hsrc rfl, ⟨J.ofEq rfl⟩, SSet.yonedaEquiv.symm.injective ?_⟩
  rw [← SSet.yonedaEquiv_symm_comp]
  refine sectionsAt_hom_ext ?_
  rw [whiskerLeft_restrict_sectionFamily hF]
  exact (congrArg (i ▷ _ ≫ ·) hh).trans hwG

/-- Restriction along a monomorphism is an isofibration. -/
theorem isIsofibration_restrict [Quasicategory S] [Quasicategory T] (hq : IsCoCartesianFibration q)
    (hg : i ▷ T ≫ g = g') (hF : C ◁ F ≫ sectionFamily q g' t = i ▷ _ ≫ sectionFamily q g t) :
    IsIsofibration F :=
  haveI := hq.1
  ⟨quasicategory_sectionsAt hq.1, quasicategory_sectionsAt hq.1, innerFibration_restrict hg hF,
    exists_lift_invertible hq hg hF⟩

/-- **Restriction along a monomorphism is an equivalence exactly when coCartesian sections extend
from its image.** -/
theorem isEquivalence_restrict_iff_extends [Quasicategory S] [Quasicategory T]
    (hq : IsCoCartesianFibration q) (hg : i ▷ T ≫ g = g')
    (hF : C ◁ F ≫ sectionFamily q g' t = i ▷ _ ≫ sectionFamily q g t) :
    IsEquivalence F ↔ Extends q (baseAt g t) (Subcomplex.range i) ⊤ := by
  have := quasicategory_sectionsAt (g := g) (t := t) hq.1
  have := quasicategory_sectionsAt (g := g') (t := t) hq.1
  rw [← rlp_restrict_iff_extends hg hF]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨-, -, hinn, hlift⟩ := isIsofibration_restrict hq hg hF
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {a τ} sq => ?_⟩
    obtain ⟨σ, hσ, hσ'⟩ := h.exists_lift_boundary (fun x e hex hei => by
      obtain ⟨x', e', -, he'⟩ := hlift x _ (Edge.mk e hex rfl)
        (by obtain ⟨I⟩ := hei; exact ⟨I.ofEq rfl⟩)
      exact ⟨e'.edge, e'.src_eq, he'⟩) a τ sq.w
    exact ⟨⟨⟨σ, hσ, hσ'⟩⟩⟩
  exact isEquivalence_of_trivialFibration F fun n => h _ (monomorphisms.infer_property _)

end InfinityCat.MarkedPair
