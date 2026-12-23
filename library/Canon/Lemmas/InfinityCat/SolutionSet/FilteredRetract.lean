import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.OverSliceRightFibration
import Canon.Lemmas.InfinityCat.PresentableLimits.FinalVertex
import Canon.Lemmas.InfinityCat.PullbackSliceColimit
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces
import Canon.Lemmas.InfinityCat.SolutionSet.ColimitClosure

/-!
# Objects as retracts of filtered colimits

In a presentable infinity-category `D` there is, for every regular cardinal `κ`, a small set `T`
of objects such that every object `d` is a retract in the homotopy category of the colimit of a
small `κ`-filtered diagram with values in `T`.  The diagram lives over `d`: it is a small
simplicial subset of the slice over `d` that contains a cocone of generators with vertex `d` and
is closed under colimits with fewer than `κ` cells and under inner horns.

## Main results

* `InfinityCat.exists_filtered_retract`: the set `T`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open MapEdge (cls)
open SSet.Truncated (HomotopyCategory)

variable {D : SSet.{u}} [Quasicategory D]

/-- Diagrams with fewer than `κ` cells over `d` with objects in a simplicial subset `L` of `D`
closed under colimits and inner horns lie in a small `κ`-filtered one. -/
theorem exists_filtered_overObjects {κ : Cardinal.{w}} (hκ : κ.IsRegular) {d : D _⦋0⦌}
    {L : D.Subcomplex}
    (hL : ∀ (n : ℕ) (i : Fin (n + 3)) (σ : (Λ[n + 2, i] : SSet.{u}) ⟶ D), 0 < i →
      i < Fin.last (n + 2) → Subcomplex.range σ ≤ L →
        ∃ τ : Δ[n + 2] ⟶ D, (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ τ = σ ∧
          Subcomplex.range τ ≤ L)
    (hLc : ∀ (A : SSet.{u}) (g : A ⟶ D), HasCardinalLT (Σ n, A.nonDegenerate n) κ →
      Subcomplex.range g ≤ L → ∃ (B : SSet.{u}) (φ : A ≅ B) (h : B ⊗ Δ[1] ⟶ D) (x : D _⦋0⦌),
        ι₀ ≫ h = φ.inv ≫ g ∧ IsColimitCocone h x ∧ Subcomplex.range h ≤ L ∧
          x ∈ L.obj (op ⦋0⦌))
    (J₀ : (overObjects (𝟙 D) d).Subcomplex) (h₀ : ∀ e, Small.{w} (J₀.obj e))
    (h₀L : J₀ ≤ L.preimage (overObjects.base (𝟙 D) d)) :
    ∃ J : (overObjects (𝟙 D) d).Subcomplex, J₀ ≤ J ∧ (∀ e, Small.{w} (J.obj e)) ∧
      J ≤ L.preimage (overObjects.base (𝟙 D) d) ∧
      IsCardinalFiltered.{w} κ (J : SSet.{u}) := by
  classical
  let E : SSet.{u} := overObjects (𝟙 D) d
  let b : E ⟶ D := overObjects.base (𝟙 D) d
  let M : E.Subcomplex := L.preimage b
  have hbot : ∀ e, Small.{w} ((⊥ : E.Subcomplex).obj e) := fun e => by
    have : IsEmpty ((⊥ : E.Subcomplex).obj e) := ⟨fun z => z.2⟩
    infer_instance
  have hrange : ∀ {Y : SSet.{u}} (f : Y ⟶ E), (∀ e, Small.{w} (Y.obj e)) →
      ∀ e, Small.{w} ((Subcomplex.range f).obj e) := fun {Y} f hY e => by
    have := hY e
    exact small_range _
  -- cocones
  have hcocone : ∀ A : E.Subcomplex, ∃ Z : E.Subcomplex, (∀ e, Small.{w} (Z.obj e)) ∧ Z ≤ M ∧
      (HasCardinalLT (Σ n, (A : SSet.{u}).nonDegenerate n) κ → A ≤ M →
        ∃ (h : (A : SSet.{u}) ⊗ Δ[1] ⟶ E) (x : E _⦋0⦌), ι₀ ≫ h = A.ι ∧
          ι₁ ≫ h = SSet.const x ∧ Subcomplex.range h ≤ Z ∧ x ∈ Z.obj (op ⦋0⦌)) := fun A => by
    by_cases hA : HasCardinalLT (Σ n, (A : SSet.{u}).nonDegenerate n) κ ∧ A ≤ M
    · obtain ⟨B, φ, hB, x₀, hB₀, hB₁, hBL, hx₀⟩ := hLc _ (A.ι ≫ b) hA.1 (by
        rintro e _ ⟨a, rfl⟩
        exact hA.2 e a.2)
      obtain ⟨h, x, hh₀, hh, hhb, hxb⟩ := exists_isColimitCocone_of_isPullback
        (a := overObjects.base (𝟙 D) d) (b := Limits.pullback.snd _ _) (F := 𝟙 D)
        (IsPullback.of_hasPullback (𝟙 D) (altSliceOver.forget (SSet.yonedaEquiv.symm d)))
        (φ.inv ≫ A.ι) (hB₀.trans (Category.assoc _ _ _).symm) hB₁
        (by rw [Category.comp_id]; exact hB₁)
      let h' : (A : SSet.{u}) ⊗ Δ[1] ⟶ E := (φ.hom ▷ Δ[1]) ≫ h
      refine ⟨Subcomplex.range h' ⊔ Subcomplex.ofSimplex x, fun e => ?_, sup_le ?_ ?_,
        fun _ _ => ⟨h', x, ?_, ?_, le_sup_left,
          le_sup_right (a := Subcomplex.range h') _ (Subcomplex.mem_ofSimplex_obj x)⟩⟩
      · have := hrange h' (fun e => by
          have := small_obj_of_hasCardinalLT hA.1 e
          have : Small.{w} ((Δ[1] : SSet.{u}).obj e) := Countable.toSmall _
          change Small.{w} ((A : SSet.{u}).obj e × (Δ[1] : SSet.{u}).obj e)
          infer_instance) e
        have := small_ofSimplex_obj.{w} x e
        exact small_union.{w} _ _
      · rintro e _ ⟨z, rfl⟩
        exact hBL e ⟨_, (congrArg (fun ψ : B ⊗ Δ[1] ⟶ D => ψ.app e ((φ.hom ▷ Δ[1]).app e z))
          hhb).symm⟩
      · refine (Subcomplex.ofSimplex_le_iff _ _).2 ?_
        change b.app _ x ∈ L.obj _
        rw [hxb]
        exact hx₀
      · rw [ι₀_comp_assoc, hh₀, φ.hom_inv_id_assoc]
      · rw [ι₁_comp_assoc, hh.choose, comp_const]
    · exact ⟨⊥, hbot, bot_le, fun h₁ h₂ => (hA ⟨h₁, h₂⟩).elim⟩
  choose C hCs hCM hC using hcocone
  -- fillers
  have : InnerFibration b :=
    (overObjects.liftsHomotopiesFromOne_base (𝟙 D) d).isRightFibration.innerFibration
  have hhorn : ∀ (n : ℕ) (i : Fin (n + 3)) (σ : (Λ[n + 2, i] : SSet.{u}) ⟶ E),
      ∃ Z : E.Subcomplex, (∀ e, Small.{w} (Z.obj e)) ∧ Z ≤ M ∧
        (0 < i → i < Fin.last (n + 2) → Subcomplex.range σ ≤ M →
          ∃ τ : Δ[n + 2] ⟶ E, (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ τ = σ ∧
            Subcomplex.range τ ≤ Z) := fun n i σ => by
    by_cases hi : 0 < i ∧ i < Fin.last (n + 2) ∧ Subcomplex.range σ ≤ M
    · obtain ⟨τ₀, hτ₀, hτ₀L⟩ := hL n i (σ ≫ b) hi.1 hi.2.1 (by
        rintro e _ ⟨z, rfl⟩
        exact hi.2.2 e ⟨z, rfl⟩)
      have := mem_innerFibrations b _ (horn_ι_mem_innerHornInclusions hi.1 hi.2.1)
      have sq : CommSq σ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι b τ₀ := ⟨hτ₀.symm⟩
      refine ⟨Subcomplex.range sq.lift, hrange _ fun _ => Countable.toSmall _, ?_,
        fun _ _ _ => ⟨sq.lift, sq.fac_left, le_rfl⟩⟩
      rintro e _ ⟨z, rfl⟩
      exact hτ₀L e ⟨z, (congrArg (fun ψ : Δ[n + 2] ⟶ D => ψ.app e z) sq.fac_right).symm⟩
    · exact ⟨⊥, hbot, bot_le, fun h₁ h₂ h₃ => (hi ⟨h₁, h₂, h₃⟩).elim⟩
  choose F hFs hFM hF using hhorn
  let Horn (A : E.Subcomplex) :=
    Σ n : ℕ, Σ i : Fin (n + 3), (Λ[n + 2, i] : SSet.{u}) ⟶ (A : SSet.{u})
  obtain ⟨J₁, hJ₀₁, hJ₁s, hJ₁⟩ := exists_closed_of_hasCardinalLT hκ J₀ h₀
    (fun A => C A ⊔ ⨆ q : Horn A, F q.1 q.2.1 (q.2.2 ≫ A.ι)) fun A hA e => by
      have hAs := small_obj_of_hasCardinalLT hA
      have : Small.{w} (Horn A) := by
        have h1 : ∀ n (i : Fin (n + 3)),
            Small.{w} ((Λ[n + 2, i] : SSet.{u}) ⟶ (A : SSet.{u})) :=
          fun n i => small_hom_of_finite hAs
        infer_instance
      have := hCs A e
      have := small_iSup_obj.{w} (fun q : Horn A => F q.1 q.2.1 (q.2.2 ≫ A.ι))
        (fun q => hFs _ _ _) e
      exact small_union.{w} _ _
  let J : E.Subcomplex := J₁ ⊓ M
  refine ⟨J, le_inf hJ₀₁ h₀L, fun e => ?_, inf_le_right, ⟨⟨fun n i σ h0 hn => ?_⟩,
    fun A p hA => ?_⟩⟩
  · have := hJ₁s e
    exact small_subset (Set.inter_subset_left (s := J₁.obj e) (t := M.obj e))
  · let A := Subcomplex.range (σ ≫ J.ι)
    have hA : A ≤ J := by
      rintro e _ ⟨z, rfl⟩
      exact (σ.app e z).2
    have hle := hJ₁ A (hA.trans inf_le_left)
      (hasCardinalLT_nonDegenerate_range _ (hasCardinalLT_nonDegenerate_of_finite hκ))
    obtain ⟨τ, hτ, hτF⟩ := hF n i (Subcomplex.toRange (σ ≫ J.ι) ≫ A.ι) h0 hn (by
      rw [Subcomplex.toRange_ι]
      exact hA.trans inf_le_right)
    have hτJ : Subcomplex.range τ ≤ J := hτF.trans (le_inf
      (((le_iSup (fun q : Horn A => F q.1 q.2.1 (q.2.2 ≫ A.ι))
        ⟨n, i, Subcomplex.toRange (σ ≫ J.ι)⟩).trans le_sup_right).trans hle) (hFM _ _ _))
    exact ⟨Subcomplex.lift τ hτJ, by
      rw [← cancel_mono J.ι, Category.assoc, Subcomplex.lift_ι, hτ, Subcomplex.toRange_ι]⟩
  · let B := Subcomplex.range (p ≫ J.ι)
    have hB : B ≤ J := by
      rintro e _ ⟨z, rfl⟩
      exact (p.app e z).2
    have hBκ := hasCardinalLT_nonDegenerate_range (p ≫ J.ι) hA
    have hle := hJ₁ B (hB.trans inf_le_left) hBκ
    obtain ⟨h, x, hh₀, hh₁, hhC, hxC⟩ := hC B hBκ (hB.trans inf_le_right)
    have hCJ : C B ≤ J := le_inf (le_sup_left.trans hle) (hCM B)
    let h' : A ⊗ Δ[1] ⟶ E := (Subcomplex.toRange (p ≫ J.ι) ▷ Δ[1]) ≫ h
    have hh' : Subcomplex.range h' ≤ J := by
      rintro e _ ⟨z, rfl⟩
      exact hCJ e (hhC e ⟨_, rfl⟩)
    obtain ⟨c, -⟩ := exists_coconeCylinder_eq (p := p) (Subcomplex.lift h' hh')
      (⟨x, hCJ _ hxC⟩ : (J : SSet.{u}) _⦋0⦌)
      (by rw [← cancel_mono J.ι, Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc, hh₀,
        Subcomplex.toRange_ι])
      (by rw [← cancel_mono J.ι, Category.assoc, Subcomplex.lift_ι, ι₁_comp_assoc, hh₁,
        comp_const]; rfl)
    exact ⟨c⟩

/-- In a presentable quasicategory a small set of objects is such that every object is a retract
in the homotopy category of the colimit of a small `κ`-filtered diagram with values in it. -/
theorem exists_filtered_retract [UnivLE.{w, u}] (hD : IsPresentable.{w} D) {κ : Cardinal.{w}}
    (hκ : κ.IsRegular) :
    ∃ T : Set (D _⦋0⦌), Small.{w} T ∧ ∀ d : D _⦋0⦌,
      ∃ (J : SSet.{u}) (P : J ⊗ Δ[1] ⟶ D) (x : D _⦋0⦌) (f : Edge x d) (i : Edge d x),
        (∀ n, Small.{w} (J.obj n)) ∧ IsCardinalFiltered.{w} κ J ∧ IsColimitCocone P x ∧
          (∀ j : J _⦋0⦌, (ι₀ ≫ P).app _ j ∈ T) ∧
          HomotopyCategory.homMk i.toTruncated ≫ HomotopyCategory.homMk f.toTruncated = 𝟙 _ := by
  have hcolim : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K D :=
    fun K hK => hD.hasColimitsOfShape hK
  obtain ⟨κ₀, S, -, hSmall, -, hgen⟩ := hD.2.2
  obtain ⟨L₀, hL₀, hL₀v, hmodel⟩ :=
    (hasSmallFillers_of_locallySmall hD.2.1).exists_smallModel_of_vertices S
  obtain ⟨L, hL₀L, hLs, hLh, hLc⟩ := exists_small_colimitClosed_subcomplex hκ hcolim L₀ hL₀
  refine ⟨L.obj (op ⦋0⦌), hLs _, fun d => ?_⟩
  obtain ⟨K, hK, q, c, -, hqS, hc, hcx⟩ := hgen d
  let h : K ⊗ Δ[1] ⟶ D := coconeCylinder c
  have h₀ : ι₀ ≫ h = q := ι₀_coconeCylinder c
  have hh : IsColimitCocone h d := by
    rw [← hcx]
    exact isColimitCocone_of_sset hc
  have h₁ : ι₁ ≫ h = SSet.const d := hh.choose
  -- the generators move into `L`
  obtain ⟨g, hg, H, H₀, H₁, HA⟩ := hmodel K (constantSimplices K) mem_constantSimplices q
    (range_constantSimplices_le _ _ fun k => (hL₀v _).2 (hqS k))
  have hH : IsInvertibleTransformation H := fun k => by
    obtain ⟨P⟩ := nonempty_invStruct_of_eq (homotopyTrace_of_rel HA (mem_constantSimplices k))
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl
      ⟨P.inv, P.inv, ⟨P.homInvId⟩, ⟨P.invHomId⟩⟩
  have := MapEdge.isIso_cls H H₀ H₁ hH
  obtain ⟨R, R₀, R₁, hR⟩ := MapEdge.exists_cls_eq (inv (cls H H₀ H₁) ≫ cls h h₀ h₁)
  let g' : K ⟶ overObjects (𝟙 D) d :=
    overObjects.mk g R (R₀.trans (Category.comp_id g).symm) R₁
  have hg' : g' ≫ overObjects.base _ _ = g := overObjects.mk_base _ _ _ _
  obtain ⟨J, hJ₀, hJs, hJL, hJ⟩ := exists_filtered_overObjects hκ hLh hLc (Subcomplex.range g')
    (fun e => by
      have := hK e
      exact small_range _) (by
      rintro e _ ⟨k, rfl⟩
      exact hL₀L e (hg e ⟨k, congrArg (fun ψ : K ⟶ D => ψ.app e k) hg'.symm⟩))
  -- the colimit of `J` and the two maps
  let p : (J : SSet.{u}) ⟶ D := J.ι ≫ overObjects.base _ _
  obtain ⟨P, x, hP₀, hP⟩ := hcolim _ hJs p
  have hP₁ : ι₁ ≫ P = SSet.const x := hP.choose
  let T : (J : SSet.{u}) ⊗ Δ[1] ⟶ D := overObjects.homotopy J.ι
  have T₀ : ι₀ ≫ T = p := (overObjects.ι₀_homotopy _).trans (Category.comp_id _)
  have T₁ : ι₁ ≫ T = SSet.const d := overObjects.ι₁_homotopy _
  obtain ⟨f, hf⟩ := hP.exists_cls_comp_constCls_eq hP₀ hP₁ (cls T T₀ T₁)
  let gJ : K ⟶ (J : SSet.{u}) := Subcomplex.lift g' hJ₀
  have hgJ : gJ ≫ J.ι = g' := Subcomplex.lift_ι _ _
  have Q₀ : ι₀ ≫ (gJ ▷ Δ[1]) ≫ P = g := by
    rw [ι₀_comp_assoc, hP₀, ← Category.assoc, hgJ, hg']
  have Q₁ : ι₁ ≫ (gJ ▷ Δ[1]) ≫ P = SSet.const x := by
    rw [ι₁_comp_assoc, hP₁, comp_const]
  obtain ⟨i, hi⟩ := hh.exists_cls_comp_constCls_eq h₀ h₁
    (cls H H₀ H₁ ≫ cls ((gJ ▷ Δ[1]) ≫ P) Q₀ Q₁)
  have hfK : cls ((gJ ▷ Δ[1]) ≫ P) Q₀ Q₁ ≫ constCls K f = cls R R₀ R₁ := by
    obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hf
    refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨(gJ ▷ Δ[2]) ≫ σ, ?_, ?_, ?_⟩
    · rw [whisker_exchange_assoc, hσ₂]
    · rw [whisker_exchange_assoc, hσ₀]
      exact congrArg (· ≫ SSet.yonedaEquiv.symm f.edge) (whiskerRight_snd _ _)
    · rw [whisker_exchange_assoc, hσ₁, ← overObjects.homotopy_comp, hgJ,
        overObjects.homotopy_mk]
  refine ⟨_, P, x, f, i, hJs, hJ, hP, fun j => ?_, ?_⟩
  · rw [hP₀]
    exact hJL _ j.2
  · obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk i.toTruncated ≫ HomotopyCategory.homMk f.toTruncated)
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff i f e).2 he.symm
    rw [← he, hh.homMk_eq_of_cls_comp_eq h₀ h₁ e (Edge.id d) ?_]
    · exact HomotopyCategory.homMk_id _
    rw [constCls_id, Category.comp_id, ← constCls_comp s, ← Category.assoc, hi, Category.assoc,
      hfK, hR, IsIso.hom_inv_id_assoc]

end InfinityCat
