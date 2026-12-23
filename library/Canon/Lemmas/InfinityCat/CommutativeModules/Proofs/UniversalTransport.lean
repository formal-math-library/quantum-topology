import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowInvertible
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.InfinityCat.UniversalArrowProd
import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.CommutativeModules.HomotopyCategory

/-!
# Universal arrows to maps of modules

By Segal's condition a map of modules over `q` is over `{1, …, n}` the product of the identity of
the fibre of `q` and of the map of underlying infinity-categories.  So an arrow to it over
`{1, …, n}` with invertible image in `q` is universal as soon as its transport along the map that
forgets all points is universal to the map of underlying infinity-categories (Lurie, *Higher
algebra*, Definition 4.5.1.3 and Proposition 7.3.2.6).

## Main results

* `InfinityCat.exists_fibre_comparison`: two coCartesian edges over one edge differ by an
  invertible edge of the fibre.
* `InfinityCat.IsCommutativeModule.isUniversalArrow_of_transport`: universality is detected on
  underlying infinity-categories.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)
open InfinityCat.LocalizationExistence (pairEdge pairCompStruct)

namespace InfinityCat

variable {D : Type u} [Category.{0} D] {X : SSet.{u}} {p : X ⟶ nerve D}

/-- Two coCartesian edges with one source over one edge into `t` differ by an invertible edge of
the fibre over `t`. -/
theorem exists_fibre_comparison (hp : IsCoCartesianFibration p) {y : X _⦋0⦌} {t : (nerve D) _⦋0⦌}
    {z z' : (fibre p t : SSet.{u}) _⦋0⦌} (e : Edge y z.1) (e' : Edge y z'.1)
    (he : IsCoCartesianEdge p e.edge) (he' : IsCoCartesianEdge p e'.edge)
    (hb : p.app _ e.edge = p.app _ e'.edge) :
    ∃ u : Edge z z', IsInvertibleEdge u ∧
      HomotopyCategory.homMk e.toTruncated ≫
          HomotopyCategory.homMk (u.map (fibre p t).ι).toTruncated =
        HomotopyCategory.homMk e'.toTruncated := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := he.exists_two_simplex e'.edge (e'.src_eq.trans e.src_eq.symm)
    ((nerve D).σ 1 (p.app _ e.edge)) (δ_comp_σ_succ_apply 1 _)
    ((δ_comp_σ_self_apply 1 _).trans hb)
  have hdeg : p.app _ (X.δ 0 σ) = (nerve D).σ 0 t := by
    rw [δ_naturality_apply, hσ]
    refine (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans ?_
    refine congrArg ((nerve D).σ 0) ?_
    rw [← δ_naturality_apply, e.tgt_eq]
    exact (vertex_mem_fibre_iff p t z.1).1 z.2
  let u₀ : Edge z.1 z'.1 := Edge.mk (X.δ 0 σ)
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) σ).symm.trans
      ((congrArg (X.δ 0) hσ₂).trans e.tgt_eq))
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl σ).symm.trans
      ((congrArg (X.δ 0) hσ₁).trans e'.tgt_eq))
  let u : Edge z z' := Edge.mk ⟨X.δ 0 σ, mem_fibre_of_app_eq (SimplexCategory.σ 0) hdeg⟩
    (Subtype.ext u₀.src_eq) (Subtype.ext u₀.tgt_eq)
  refine ⟨u, isInvertibleEdge_of_edge_eq (f := Edge.mk' u.edge) rfl
    (Straightening.isInvertibleEdge_fibre hp _
      (IsCoCartesianEdge.second_of_triangle hp.1 σ (hσ₂ ▸ he) (hσ₁ ▸ he'))), ?_⟩
  exact HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk σ hσ₂ rfl hσ₁ : Edge.CompStruct e (u.map (fibre p t).ι) e').toTruncated

/-- Edges of a fibre with equal composites after a coCartesian edge have equal classes. -/
theorem IsCoCartesianEdge.homMk_fibre_eq [Quasicategory X] {y : X _⦋0⦌} {t : (nerve D) _⦋0⦌}
    {z z' : (fibre p t : SSet.{u}) _⦋0⦌} {e : Edge y z.1} (he : IsCoCartesianEdge p e.edge)
    {u u' : Edge z z'}
    (h : HomotopyCategory.homMk e.toTruncated ≫
        HomotopyCategory.homMk (u.map (fibre p t).ι).toTruncated =
      HomotopyCategory.homMk e.toTruncated ≫
        HomotopyCategory.homMk (u'.map (fibre p t).ι).toTruncated) :
    HomotopyCategory.homMk u.toTruncated = HomotopyCategory.homMk u'.toTruncated := by
  refine homMk_eq_of_map_fibre_ι p t u u' (he.eq_of_comp_eq ?_ h)
  exact congrArg nerve.homEquiv
    (Edge.ext ((app_fibre_edge p t u.edge).trans (app_fibre_edge p t u'.edge).symm))

/-- Two coCartesian edges of a map to finite sets with a marked point with one source over one
edge differ by an invertible edge of the fibre. -/
theorem exists_fibre_comparison_marked {M : SSet.{u}} {s : M ⟶ NMarked.{u} Unit}
    (hs : IsCoCartesianFibration s) {y : M _⦋0⦌} {t : (NMarked.{u} Unit) _⦋0⦌}
    {z z' : (fibre s t : SSet.{u}) _⦋0⦌} (e : Edge y z.1) (e' : Edge y z'.1)
    (he : IsCoCartesianEdge s e.edge) (he' : IsCoCartesianEdge s e'.edge)
    (hb : s.app _ e.edge = s.app _ e'.edge) :
    ∃ u : Edge z z', IsInvertibleEdge u ∧
      HomotopyCategory.homMk e.toTruncated ≫
          HomotopyCategory.homMk (u.map (fibre s t).ι).toTruncated =
        HomotopyCategory.homMk e'.toTruncated :=
  exists_fibre_comparison (D := MarkedFin.{u} Unit) (p := s) hs e e' he he' hb

namespace IsCommutativeModule

variable {V M T : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {s' : T ⟶ NMarked.{u} Unit} {r' : T ⟶ V}

/-- **Universality is detected on underlying infinity-categories.**  An arrow with invertible
image in `q` from an object over `{1, …, n}` to the value of a map of modules is universal if its
transport along the map that forgets all points is. -/
theorem isUniversalArrow_of_transport (h : IsCommutativeModule q s r)
    (h' : IsCommutativeModule q s' r') {G : T ⟶ M} (hGs : G ≫ s = s') (hGr : G ≫ r = r')
    (hG : ∀ e, IsCoCartesianEdge s' e → IsCoCartesianEdge s (G.app _ e)) {n : ℕ}
    {y : (fibre s (NMarked.pt n) : SSet.{u}) _⦋0⦌} {x : (fibre s' (NMarked.pt n) : SSet.{u}) _⦋0⦌}
    (a : Edge y ((fibreMap G hGs (NMarked.pt n)).app _ x))
    (har : IsInvertibleEdge (a.map (fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt n))))
    {y₀ : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌}
    {x₀ : (fibre s' (NMarked.pt 0) : SSet.{u}) _⦋0⦌}
    (a₀ : Edge y₀ ((fibreMap G hGs (NMarked.pt 0)).app _ x₀)) (e : Edge y.1 y₀.1)
    (f : Edge x.1 x₀.1) (he : IsCoCartesianEdge s e.edge) (hf : IsCoCartesianEdge s' f.edge)
    (hes : s.app _ e.edge = (NMarked.forgetEdge Unit n).edge)
    (hfs : s'.app _ f.edge = (NMarked.forgetEdge Unit n).edge)
    (hsq : HomotopyCategory.homMk e.toTruncated ≫
        HomotopyCategory.homMk (a₀.map (fibre s (NMarked.pt 0)).ι).toTruncated =
      HomotopyCategory.homMk (a.map (fibre s (NMarked.pt n)).ι).toTruncated ≫
        HomotopyCategory.homMk (f.map G).toTruncated)
    (ha₀ : IsUniversalArrow (fibreMap G hGs (NMarked.pt 0)) a₀) :
    IsUniversalArrow (fibreMap G hGs (NMarked.pt n)) a := by
  have hs := h.isCoCartesianFibration
  have hs' := h'.isCoCartesianFibration
  have : Quasicategory M := h.isIsofibration.1
  have : Quasicategory T := h'.isIsofibration.1
  have : InnerFibration s := hs.1
  have : InnerFibration s' := hs'.1
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have := quasicategory_fibre s (NMarked.pt n)
  have := quasicategory_fibre s (NMarked.pt 0)
  have := quasicategory_fibre s' (NMarked.pt n)
  have := quasicategory_fibre s' (NMarked.pt 0)
  have := quasicategory_fibre q (NMarked.collapse.app _ (NMarked.pt.{u} (ι := Unit) n))
  let G₀ := fibreMap G hGs (NMarked.pt 0)
  let Gn := fibreMap G hGs (NMarked.pt n)
  let R := fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt n)
  obtain ⟨F, ⟨η, ⟨hη, hηc⟩, η₀, η₁⟩, hE⟩ := h.segal n
  obtain ⟨F', ⟨η', ⟨hη', hηc'⟩, η₀', η₁'⟩, hE'⟩ := h'.segal n
  let cy := component η η₀ η₁ y
  let cx := component η' η₀' η₁' x
  let cGx := component η η₀ η₁ (Gn.app _ x)
  -- comparisons with the chosen transports
  obtain ⟨v, hv, hv'⟩ := exists_fibre_comparison_marked (s := s')
    (z := F'.app _ x) (z' := x₀) hs' cx f (hηc' x) hf
    ((app_component_forgetEdge hη' x).trans hfs.symm)
  obtain ⟨w, hw, hw'⟩ := exists_fibre_comparison_marked (s := s)
    (z := F.app _ y) (z' := y₀) hs cy e (hηc y) he
    ((app_component_forgetEdge hη y).trans hes.symm)
  obtain ⟨a₁, ha₁⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (V := (truncation 2).obj (fibre s (NMarked.pt 0) : SSet.{u})) w.toTruncated ≫
      HomotopyCategory.homMk (V := (truncation 2).obj (fibre s (NMarked.pt 0) : SSet.{u})) a₀.toTruncated)
  have hu₁ : IsUniversalArrow G₀ a₁ := ha₀.comp_left hw ha₁.symm
  obtain ⟨Iv⟩ := hv.nonempty_invStruct
  let v' := Iv.inv
  have hv₁ := Iv.homInvId
  have hv'i : IsInvertibleEdge v' := ⟨v, v, ⟨Iv.invHomId⟩, ⟨Iv.homInvId⟩⟩
  obtain ⟨a₂, ha₂⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (V := (truncation 2).obj (fibre s (NMarked.pt 0) : SSet.{u}))
        a₁.toTruncated ≫
      HomotopyCategory.homMk (V := (truncation 2).obj (fibre s (NMarked.pt 0) : SSet.{u}))
        (v'.map G₀).toTruncated)
  obtain ⟨sa₂⟩ := (TwoCells.nonempty_compStruct_iff a₁ (v'.map G₀) a₂).2 ha₂.symm
  have hu₂ : IsUniversalArrow G₀ a₂ := hu₁.of_isInvertibleEdge v' hv'i sa₂
  let ι₀' := (fibre s (NMarked.pt 0)).ι
  have hsq₂ : HomotopyCategory.homMk cy.toTruncated ≫
      HomotopyCategory.homMk (a₂.map ι₀').toTruncated =
        HomotopyCategory.homMk (a.map (fibre s (NMarked.pt n)).ι).toTruncated ≫
          HomotopyCategory.homMk (cx.map G).toTruncated := by
    let Φ := SSet.Truncated.mapHomotopyCategory ((truncation 2).map ι₀')
    have e₂ : HomotopyCategory.homMk (a₂.map ι₀').toTruncated =
        HomotopyCategory.homMk (a₁.map ι₀').toTruncated ≫
          HomotopyCategory.homMk ((v'.map G₀).map ι₀').toTruncated :=
      (HomotopyCategory.homMk_comp_homMk (sa₂.map ι₀').toTruncated).symm
    obtain ⟨sa₁⟩ := (TwoCells.nonempty_compStruct_iff w a₀ a₁).2 ha₁.symm
    have e₁ : HomotopyCategory.homMk (a₁.map ι₀').toTruncated =
        HomotopyCategory.homMk (w.map ι₀').toTruncated ≫
          HomotopyCategory.homMk (a₀.map ι₀').toTruncated :=
      (HomotopyCategory.homMk_comp_homMk (sa₁.map ι₀').toTruncated).symm
    have e₃ : HomotopyCategory.homMk (f.map G).toTruncated ≫
        HomotopyCategory.homMk ((v'.map G₀).map ι₀').toTruncated =
          HomotopyCategory.homMk (cx.map G).toTruncated := by
      obtain ⟨sv⟩ := (TwoCells.nonempty_compStruct_iff cx
        (v.map (fibre s' (NMarked.pt 0)).ι) f).2 hv'
      refine (congrArg (· ≫ _) (HomotopyCategory.homMk_comp_homMk
        (sv.map G).toTruncated).symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)))
      refine Eq.trans ?_ (HomotopyCategory.homMk_id _)
      have := HomotopyCategory.homMk_comp_homMk
        (((hv₁.map (fibre s' (NMarked.pt 0)).ι).map G).toTruncated)
      exact this.trans (congrArg (fun t => HomotopyCategory.homMk (Edge.toTruncated t))
        ((congrArg (fun t => Edge.map t G) (Edge.map_id _ _)).trans (Edge.map_id _ _)))
    refine (congrArg (_ ≫ ·) (e₂.trans (congrArg (· ≫ _) e₁))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hw').trans hsq))).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e₃)
  -- the transports of the map commute up to an invertible transformation
  have ht : IsCoCartesianTransformation s (NMarked.forgetEdge Unit n).edge (η' ≫ G) := by
    refine ⟨by rw [Category.assoc, hGs, hη'], fun k => ?_⟩
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hG _ (hηc' k)
  have ht' : IsCoCartesianTransformation s (NMarked.forgetEdge Unit n).edge
      (Gn ▷ Δ[1] ≫ η) := by
    refine ⟨by rw [Category.assoc, hη, whiskerRight_snd_assoc], fun k => ?_⟩
    rw [lift_whiskerRight_assoc, const_comp]
    exact hηc _
  obtain ⟨m, hm₀, hm₁, hm, hmc⟩ := IsCoCartesianFibration.exists_transport_comparison
    (D := MarkedFin.{u} Unit) hs (NMarked.forgetEdge Unit n) (g := F' ≫ G₀) (g' := Gn ≫ F) ht ht'
    (by
      refine ((reassoc_of% η₀') G).trans (Eq.trans ?_ (ι₀_comp_assoc _ _).symm)
      exact (Subcomplex.lift_ι _ _).symm.trans (congrArg (Gn ≫ ·) η₀).symm)
    (by
      refine ((reassoc_of% η₁') G).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (F' ≫ ·) (Subcomplex.lift_ι _ _).symm)
    ((ι₁_comp_assoc _ _).trans ((congrArg (Gn ≫ ·) η₁).trans (Category.assoc _ _ _).symm))
  let mx := component m hm₀ hm₁ x
  have hmx : HomotopyCategory.homMk (cx.map G).toTruncated ≫
      HomotopyCategory.homMk (mx.map ι₀').toTruncated =
        HomotopyCategory.homMk cGx.toTruncated := by
    have hx₀ : (ι₀ ≫ η' ≫ G).app _ x = (Gn.app _ x).1 := by
      rw [reassoc_of% η₀']
      rfl
    let A := Edge.mk (cx.map G).edge ((cx.map G).src_eq.trans hx₀.symm) (cx.map G).tgt_eq
    let A' := Edge.mk cGx.edge (cGx.src_eq.trans hx₀.symm) cGx.tgt_eq
    have h₃ := hmc x A A' (mx.map ι₀')
      (by
        change G.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ η')) = _
        rw [← SSet.yonedaEquiv_comp, Category.assoc])
      (by
        rw [lift_whiskerRight_assoc, const_comp]
        rfl) rfl
    refine (HoCat.square_congr (c := Edge.id _) (d := A') (c' := Edge.id _) (d' := cGx)
      (h₃.trans ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _)).symm)
      rfl rfl (congrArg (fun t => (Edge.id t).edge) hx₀) rfl).trans ?_
    exact (congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _)
  have hnat := homMk_component_square η η₀ η₁ a
  have hFa : HomotopyCategory.homMk (V := (truncation 2).obj (fibre s (NMarked.pt 0) : SSet.{u}))
        a₂.toTruncated ≫
      HomotopyCategory.homMk (V := (truncation 2).obj (fibre s (NMarked.pt 0) : SSet.{u}))
        mx.toTruncated =
      HomotopyCategory.homMk (a.map F).toTruncated := by
    obtain ⟨a₃, ha₃⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk (V := (truncation 2).obj (fibre s (NMarked.pt 0) : SSet.{u}))
          a₂.toTruncated ≫
        HomotopyCategory.homMk (V := (truncation 2).obj (fibre s (NMarked.pt 0) : SSet.{u}))
          mx.toTruncated)
    obtain ⟨sa₃⟩ := (TwoCells.nonempty_compStruct_iff a₂ mx a₃).2 ha₃.symm
    refine ha₃.symm.trans (IsCoCartesianEdge.homMk_fibre_eq (D := MarkedFin.{u} Unit) (p := s)
      (e := cy) (hηc y) ?_)
    refine (congrArg (_ ≫ ·) (HomotopyCategory.homMk_comp_homMk
      (sa₃.map ι₀').toTruncated).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hsq₂).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) hmx).trans (hnat.symm.trans ?_)))))
    rfl
  -- the product
  let P : (fibre q (NMarked.collapse.app _ (NMarked.pt.{u} (ι := Unit) n)) : SSet.{u}) ⊗
      (fibre s' (NMarked.pt 0) : SSet.{u}) ⟶ _ ⊗ (fibre s (NMarked.pt 0) : SSet.{u}) := 𝟙 _ ⊗ₘ G₀
  let E := lift R F
  let E' := lift (Gn ≫ R) F'
  have hR : Gn ≫ R = fibreMapOver NMarked.collapse r' h'.comp_eq (NMarked.pt n) := by
    rw [← cancel_mono (fibre q (NMarked.collapse.app _ (NMarked.pt n))).ι]
    simp only [Gn, R, fibreMap, fibreMapOver, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, hGr]
  have hE'' : IsEquivalence E' :=
    (congrArg (fun t => IsEquivalence (lift t F')) hR).mpr hE'
  have hqP := quasicategory_tensorObj
    (fibre q (NMarked.collapse.app _ (NMarked.pt.{u} (ι := Unit) n)) : SSet.{u})
    (fibre s (NMarked.pt 0) : SSet.{u})
  have := quasicategory_tensorObj
    (fibre q (NMarked.collapse.app _ (NMarked.pt.{u} (ι := Unit) n)) : SSet.{u})
    (fibre s' (NMarked.pt 0) : SSet.{u})
  have huR : IsUniversalArrow (𝟙 _) (d := R.app _ (Gn.app _ x)) (a.map R) :=
    (isUniversalArrow_id _).comp_left har
      ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _))
  let b₀ : Edge (E.app _ y) (P.app _ (E'.app _ x)) := pairEdge (a.map R) a₂
  have hb₀ : IsUniversalArrow P (d := E'.app _ x) b₀ :=
    IsUniversalArrow.prodMk huR hu₂ rfl
  have hb₁ : IsUniversalArrow (E' ≫ P) (d := x) b₀ := hb₀.comp_of_compStruct
    (isUniversalArrow_id_of_isHomotopyEquivalence E'
      fun z => isFullyFaithful_iff.1 hE''.isFullyFaithful_mapSpace x z)
    ((Edge.map_id (E'.app _ x) P).symm ▸ Edge.CompStruct.compId b₀)
  let H := lift (fst _ _ ≫ Gn ≫ R) m
  have hb₂ : IsUniversalArrow (Gn ≫ E) (d := x) (a.map E) := by
    let ηe : Edge ((E' ≫ P).app _ x) ((Gn ≫ E).app _ x) :=
      pairEdge (Edge.id (R.app _ (Gn.app _ x))) mx
    refine @IsUniversalArrow.of_isInvertibleTransformation _ _ hqP _ (E' ≫ P) (Gn ≫ E) H ?_ ?_
      (hm.lift _) (E.app _ y) x b₀ hb₁ ηe ?_ (a.map E) ?_
    · refine (comp_lift _ _ _).trans ((congrArg₂ lift (ι₀_fst_assoc _ _) hm₀).trans ?_)
      exact ((lift_map (Gn ≫ R) F' (𝟙 _) G₀).trans
        (congrArg (fun t => lift t (F' ≫ G₀)) (Category.comp_id (Gn ≫ R)))).symm
    · exact (comp_lift _ _ _).trans ((congrArg₂ lift (ι₁_fst_assoc _ _) hm₁).trans
        (comp_lift _ _ _).symm)
    · exact Prod.ext (component_fst_comp (Gn ≫ R) x).symm rfl
    · obtain ⟨sF⟩ := (TwoCells.nonempty_compStruct_iff a₂ mx (a.map F)).2 hFa
      have sE := pairCompStruct (Edge.CompStruct.compId (a.map R)) sF
      exact HomotopyCategory.homMk_comp_homMk sE.toTruncated
  exact IsUniversalArrow.of_comp (e₁ := Edge.id (E.app _ y)) (e₂ := a)
    (isUniversalArrow_id_of_isHomotopyEquivalence E fun z =>
      isFullyFaithful_iff.1 hE.isFullyFaithful_mapSpace y z)
    hb₂ (Edge.CompStruct.idComp _)

end IsCommutativeModule

end InfinityCat
