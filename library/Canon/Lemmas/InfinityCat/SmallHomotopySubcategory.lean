import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.DerivedCategory.LocallySmall
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.EquivalenceOfHomotopyCategory
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.SmallModelSubcomplex
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.SSet.CodiscreteHomotopy
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

/-!
# Mapping spaces are small when the homotopy category is locally small

Let a quasicategory have colimits of the boundaries of simplices and small sets of morphisms in
its homotopy category.  Close two objects under inner horn fillers, fillers of boundaries,
representatives of homotopy classes of edges, colimit cocones of boundaries and the fillers that
witness their universality.  The result is a small quasicategory with these colimits whose
inclusion into the full subcategory on its objects preserves them and is an equivalence of
homotopy categories, so is an equivalence: mapping spaces are essentially small.

See more: Nguyen, Raptis and Schrade, *Adjoint functor theorems for ∞-categories*, Theorem 3.3.1;
Lurie, *Higher topos theory*, Proposition 5.4.1.7.

## Main results

* `InfinityCat.exists_small_subcomplex_closed_operations`: closure under operations on finite
  diagrams with finite values.
* `InfinityCat.exists_small_homSpace_of_small_hom`: the statement.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-- A small simplicial subset lies in a small one that contains the values of countably many
operations which take maps out of finite simplicial sets to small sets of such maps. -/
theorem exists_small_subcomplex_closed_operations {ι : Type*} [Countable ι] [Nonempty ι]
    (J₀ : C.Subcomplex) (h₀ : ∀ d, Small.{w} (J₀.obj d)) (T B : ι → SSet.{u})
    [∀ i, (T i).Finite] [∀ i, (B i).Finite] (out : ∀ i, (T i ⟶ C) → Set (B i ⟶ C))
    (hout : ∀ i σ, Small.{w} (out i σ)) :
    ∃ J : C.Subcomplex, J₀ ≤ J ∧ (∀ d, Small.{w} (J.obj d)) ∧
      ∀ i (σ : T i ⟶ C), Subcomplex.range σ ≤ J → ∀ τ ∈ out i σ, Subcomplex.range τ ≤ J := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  obtain ⟨J, hJ₀, hJ, hclosed⟩ := exists_closed_subcomplex.{w} J₀ h₀ (fun j => T (e j))
    (fun j σ => Set.range fun p : out (e j) σ × (B (e j)).N =>
      (⟨p.2.dim, p.1.1.app _ p.2.simplex⟩ : Σ n, C _⦋n⦌))
    fun j σ => by
      have := hout (e j) σ
      have : Small.{w} (B (e j)).N := Countable.toSmall _
      exact small_range _
  refine ⟨J, hJ₀, hJ, fun i σ hσ τ hτ => ?_⟩
  obtain ⟨j, rfl⟩ := he i
  rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
  obtain ⟨l, φ, -, y, rfl⟩ := (B (e j)).exists_nonDegenerate (n := n) x
  rw [NatTrans.naturality_apply τ φ.op]
  exact J.map φ.op (hclosed j σ hσ _ ⟨(⟨τ, hτ⟩, N.mk y.1 y.2), rfl⟩)

/-- The boundary of a simplex maps into a simplicial subset as soon as its faces do. -/
theorem range_boundary_ι_comp_le {n : ℕ} (J : C.Subcomplex) (s : C _⦋n + 1⦌)
    (h : ∀ i, C.δ i s ∈ J.obj (op ⦋n⦌)) :
    Subcomplex.range (∂Δ[n + 1].ι ≫ SSet.yonedaEquiv.symm s) ≤ J := by
  rintro d _ ⟨z, rfl⟩
  suffices hle : (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) ≤
      J.preimage (SSet.yonedaEquiv.symm s) from hle d z.2
  rw [boundary_eq_iSup]
  refine iSup_le fun i => ?_
  rw [stdSimplex.face_singleton_compl, Subcomplex.ofSimplex_le_iff]
  change (SSet.yonedaEquiv.symm s).app _ (stdSimplex.objEquiv.symm (SimplexCategory.δ i)) ∈
    J.obj _
  rw [yonedaEquiv_symm_app_objEquiv_symm]
  exact h i

/-- **A quasicategory with colimits of boundaries and locally small homotopy category has
essentially small mapping spaces.** -/
theorem exists_small_homSpace_of_small_hom [Quasicategory C]
    (hC : ∀ n : ℕ, HasColimitsOfShape (∂Δ[n + 1] : SSet.{u}) C)
    (hsmall : ∀ a b : C _⦋0⦌, Small.{w} (Truncated.HomotopyCategory.mk
      (V := (truncation 2).obj C) a ⟶ Truncated.HomotopyCategory.mk b))
    (a b : C _⦋0⦌) :
    ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n)) (f : Y ⟶ homSpace C a b),
      SSet.IsWeakEquivalence f := by
  classical
  -- the operations
  let ι := (Σ n : ℕ, Fin (n + 3)) ⊕ ℕ ⊕ ℕ ⊕ (ℕ × ℕ) ⊕ PUnit.{1}
  let T : ι → SSet.{u} := Sum.elim (fun p => (Λ[p.1 + 2, p.2] : SSet.{u}))
    (Sum.elim (fun n => (∂Δ[n + 1] : SSet.{u})) (Sum.elim (fun n => (∂Δ[n + 1] : SSet.{u}))
      (Sum.elim (fun p => ((∂Δ[p.1 + 1] : SSet.{u}) ⊗ (∂Δ[p.2 + 1] : SSet.{u})) ⊗ Δ[1])
        fun _ => (∂Δ[1] : SSet.{u}))))
  let B : ι → SSet.{u} := Sum.elim (fun p => Δ[p.1 + 2]) (Sum.elim (fun n => Δ[n + 1])
    (Sum.elim (fun n => (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1])
      (Sum.elim (fun p => ((∂Δ[p.1 + 1] : SSet.{u}) ⊗ Δ[p.2 + 1]) ⊗ Δ[1]) fun _ => Δ[1])))
  have hTfin : ∀ i, (T i).Finite := by
    rintro (p | n | n | p | _) <;> dsimp only [T, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have hBfin : ∀ i, (B i).Finite := by
    rintro (p | n | n | p | _) <;> dsimp only [B, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let pick : ∀ {A : Type u}, (A → Prop) → Set A := fun P => {τ | ∃ h : ∃ τ', P τ', τ = h.choose}
  have hpick : ∀ {A : Type u} (P : A → Prop), Small.{w} (pick P) := fun P =>
    have : Subsingleton (pick P) := ⟨fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => Subtype.ext (h.trans h'.symm)⟩
    small_subsingleton _
  have hpick' : ∀ {A : Type u} (P : A → Prop), (∃ τ, P τ) → ∃ τ ∈ pick P, P τ :=
    fun P h => ⟨h.choose, ⟨h, rfl⟩, h.choose_spec⟩
  let v : Fin 2 → (∂Δ[1] : SSet.{u}) _⦋0⦌ := boundaryVertex 0
  let reps : ((∂Δ[1] : SSet.{u}) ⟶ C) → Set (Δ[1] ⟶ C) := fun σ => Set.range
    fun m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) (σ.app _ (v 0)) ⟶
      Truncated.HomotopyCategory.mk (σ.app _ (v 1)) =>
        SSet.yonedaEquiv.symm (TwoCells.exists_homMk_eq m).choose.edge
  let out : ∀ i, (T i ⟶ C) → Set (B i ⟶ C) := fun i => match i with
    | .inl p => fun σ => pick fun τ => (Λ[p.1 + 2, p.2] : (Δ[p.1 + 2] : SSet.{u}).Subcomplex).ι ≫
        τ = σ
    | .inr (.inl n) => fun σ => pick fun τ => ∂Δ[n + 1].ι ≫ τ = σ
    | .inr (.inr (.inl n)) => fun σ => pick fun τ => ι₀ ≫ τ = σ ∧ ∃ x, IsColimitCocone τ x
    | .inr (.inr (.inr (.inl p))) => fun σ => pick fun τ =>
        ((_ ◁ ∂Δ[p.2 + 1].ι) ▷ Δ[1]) ≫ τ = σ ∧
          ∃ (q : (∂Δ[p.1 + 1] : SSet.{u}) ⟶ C) (r : Δ[p.2 + 1] ⟶ C),
            ι₀ ≫ τ = fst _ _ ≫ q ∧ ι₁ ≫ τ = snd _ _ ≫ r
    | .inr (.inr (.inr (.inr _))) => reps
  have hout : ∀ i σ, Small.{w} (out i σ) := by
    rintro (p | n | n | p | _) σ
    · exact hpick _
    · exact hpick _
    · exact hpick _
    · exact hpick _
    · have := hsmall (σ.app _ (v 0)) (σ.app _ (v 1))
      exact small_range _
  obtain ⟨J, hJ₀, hJ, hclosed⟩ := exists_small_subcomplex_closed_operations
    (Subcomplex.ofSimplex a ⊔ Subcomplex.ofSimplex b)
    (fun d => by
      have := small_ofSimplex_obj.{w} a d
      have := small_ofSimplex_obj.{w} b d
      exact small_union.{w} ((Subcomplex.ofSimplex a).obj d) ((Subcomplex.ofSimplex b).obj d))
    T B out hout
  have ha : a ∈ J.obj (op ⦋0⦌) := hJ₀ _ (Or.inl (Subcomplex.mem_ofSimplex_obj _))
  have hb : b ∈ J.obj (op ⦋0⦌) := hJ₀ _ (Or.inr (Subcomplex.mem_ofSimplex_obj _))
  -- inner horns
  have : Quasicategory (J : SSet.{u}) := ⟨fun n i σ h0 hn => by
    obtain ⟨τ₀, hτ₀⟩ := Quasicategory.hornFilling h0 hn (σ ≫ J.ι)
    obtain ⟨τ, hτ, hτσ⟩ := hpick' (fun τ => (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ τ =
      σ ≫ J.ι) ⟨τ₀, hτ₀.symm⟩
    have hr : Subcomplex.range τ ≤ J := hclosed (.inl ⟨n, i⟩) (σ ≫ J.ι)
      (by rintro d _ ⟨y, rfl⟩; exact (σ.app d y).2) τ hτ
    refine ⟨Subcomplex.lift τ hr, ?_⟩
    rw [← cancel_mono J.ι, Category.assoc, Subcomplex.lift_ι, hτσ]⟩
  let P : Set (C _⦋0⦌) := J.obj (op ⦋0⦌)
  let F : C.Subcomplex := InfinityCat.fullSubcomplex C P
  let i : (J : SSet.{u}) ⟶ F := Subcomplex.homOfLE (fun d x hx w => J.map w.op hx)
  have hiι : i ≫ F.ι = J.ι := Subcomplex.homOfLE_ι _
  have hlift : ∀ {A : SSet.{u}} (σ : A ⟶ (J : SSet.{u})), Subcomplex.range (σ ≫ J.ι) ≤ J :=
    fun σ => by rintro d _ ⟨y, rfl⟩; exact (σ.app d y).2
  -- colimits of boundaries, computed as in the ambient quasicategory
  have hcolim : ∀ (n : ℕ) (p : (∂Δ[n + 1] : SSet.{u}) ⟶ J),
      ∃ (h : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ J) (x : (J : SSet.{u}) _⦋0⦌),
        ι₀ ≫ h = p ∧ IsColimitCocone h x ∧ IsColimitCocone (h ≫ i) (i.app _ x) := by
    intro n p
    let k₀ : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n 0
    obtain ⟨h₀, x₀, hh₀, hx₀⟩ := hC n (p ≫ J.ι)
    obtain ⟨h, hh, hp, x, hx⟩ := hpick' (fun τ => ι₀ ≫ τ = p ≫ J.ι ∧ ∃ x, IsColimitCocone τ x)
      ⟨h₀, hh₀, x₀, hx₀⟩
    have hr : Subcomplex.range h ≤ J := hclosed (.inr (.inr (.inl n))) (p ≫ J.ι) (hlift p) h hh
    have hxJ : x ∈ J.obj (op ⦋0⦌) := by
      refine hr _ ⟨(ι₁ : (∂Δ[n + 1] : SSet.{u}) ⟶ _).app _ k₀, ?_⟩
      exact (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ C => φ.app (op ⦋0⦌) k₀) hx.1).trans
        (SSet.const_app_vertex _ _)
    let h' : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ J := Subcomplex.lift h hr
    let x' : (J : SSet.{u}) _⦋0⦌ := ⟨x, hxJ⟩
    have hh'ι : h' ≫ J.ι = h := Subcomplex.lift_ι _ _
    have hx' : ι₁ ≫ h' = SSet.const x' := by
      rw [← cancel_mono J.ι, Category.assoc, hh'ι, hx.1, const_comp]
      rfl
    refine ⟨h', x', by rw [← cancel_mono J.ι, Category.assoc, hh'ι, hp], ⟨hx', ?_⟩,
      isColimitCocone_of_comp_fullSubcomplex_ι _ _ ?_⟩
    · intro m σ hσ
      have hxC : ι₁ ≫ h' ≫ J.ι = SSet.const x := by rw [hh'ι, hx.1]
      have hcc : IsColimitCocone (h' ≫ J.ι) x := hh'ι.symm ▸ hx
      let Φ := altSlice.postcomp J.ι (Category.assoc ι₀ h' J.ι)
      obtain ⟨τ, hτ⟩ := hcc.2 m (σ ≫ Φ) (by
        change Φ.app _ (σ.app _ (boundaryVertex m 0)) = _
        rw [hσ]
        exact altSlice.postcomp_app_coconeVertex _ h' x' hx' hxC)
      obtain ⟨G, w, g₀, g₁, rfl⟩ := altSlice.exists_lift_eq τ
      obtain ⟨G', w', k₁, k₂, rfl⟩ := altSlice.exists_lift_eq σ
      rw [altSlice.lift_postcomp, altSlice.comp_lift] at hτ
      obtain ⟨hG, hw⟩ := altSlice.eq_of_lift_eq hτ
      obtain ⟨τ', hτ', hτσ, q, r, hq, hrr⟩ := hpick' (fun τ' : ((∂Δ[n + 1] : SSet.{u}) ⊗
          Δ[m + 1]) ⊗ Δ[1] ⟶ C => ((_ ◁ ∂Δ[m + 1].ι) ▷ Δ[1]) ≫ τ' = G' ≫ J.ι ∧
          ∃ (q : (∂Δ[n + 1] : SSet.{u}) ⟶ C) (r : Δ[m + 1] ⟶ C),
            ι₀ ≫ τ' = fst _ _ ≫ q ∧ ι₁ ≫ τ' = snd _ _ ≫ r)
        ⟨G, hG, _, w, g₀, g₁⟩
      have hr' : Subcomplex.range τ' ≤ J :=
        hclosed (.inr (.inr (.inr (.inl (n, m))))) (G' ≫ J.ι) (hlift G') τ' hτ'
      let j₀ : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex m 0
      have hqp : q = ι₀ ≫ h' ≫ J.ι := by
        have e₁ := congrArg (ι₀ ≫ ·) hτσ
        simp only [ι₀_comp_assoc] at e₁
        rw [hq, whiskerLeft_fst_assoc, reassoc_of% k₁] at e₁
        have e₂ := congrArg (lift (𝟙 (∂Δ[n + 1] : SSet.{u})) (SSet.const j₀) ≫ ·) e₁
        simpa only [lift_fst_assoc, Category.id_comp] using e₂
      have hrw : ∂Δ[m + 1].ι ≫ r = w' ≫ J.ι := by
        have e₁ := congrArg (ι₁ ≫ ·) hτσ
        simp only [ι₁_comp_assoc] at e₁
        rw [hrr, whiskerLeft_snd_assoc, reassoc_of% k₂] at e₁
        have e₂ := congrArg (lift (SSet.const k₀) (𝟙 (∂Δ[m + 1] : SSet.{u})) ≫ ·) e₁
        simpa only [lift_snd_assoc, Category.id_comp] using e₂
      have hrJ : Subcomplex.range r ≤ J := by
        have e₁ : r = lift (SSet.const k₀) (𝟙 _) ≫ ι₁ ≫ τ' := by
          rw [hrr, lift_snd_assoc, Category.id_comp]
        rw [e₁]
        rintro d _ ⟨y, rfl⟩
        exact hr' d ⟨_, rfl⟩
      refine ⟨altSlice.lift (Subcomplex.lift τ' hr') (Subcomplex.lift r hrJ) ?_ ?_, ?_⟩
      · rw [← cancel_mono J.ι, Category.assoc, Subcomplex.lift_ι, hq, hqp, Category.assoc,
          Category.assoc]
      · rw [← cancel_mono J.ι, Category.assoc, Category.assoc, Subcomplex.lift_ι, hrr,
          Subcomplex.lift_ι]
      · rw [altSlice.comp_lift]
        congr 1
        · rw [← cancel_mono J.ι, Category.assoc, Subcomplex.lift_ι, hτσ]
        · rw [← cancel_mono J.ι, Category.assoc, Subcomplex.lift_ι, hrw]
    · rw [Category.assoc, hiι, hh'ι]
      exact hx
  have hJC : ∀ n : ℕ, HasColimitsOfShape (∂Δ[n + 1] : SSet.{u}) (J : SSet.{u}) := fun n p => by
    obtain ⟨h, x, h₁, h₂, -⟩ := hcolim n p
    exact ⟨h, x, h₁, h₂⟩
  have hiP : ∀ n : ℕ, PreservesColimitsOfShape (∂Δ[n + 1] : SSet.{u}) i := fun n =>
    preservesColimitsOfShape_of_exists i (hcolim n)
  -- the homotopy categories
  have hedge : ∀ {x y : (J : SSet.{u}) _⦋0⦌} (e : Edge x.1 y.1), ∃ e' : Edge x y,
      Truncated.HomotopyCategory.homMk (e'.map J.ι).toTruncated =
        Truncated.HomotopyCategory.homMk e.toTruncated := by
    intro x y e
    let σ : (∂Δ[1] : SSet.{u}) ⟶ C := ∂Δ[1].ι ≫ SSet.yonedaEquiv.symm e.edge
    have hσ : Subcomplex.range σ ≤ J := range_boundary_ι_comp_le J e.edge (fun j => by
      obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
      · exact Set.mem_of_eq_of_mem e.tgt_eq y.2
      · exact Set.mem_of_eq_of_mem e.src_eq x.2)
    have h₀ : σ.app _ (v 0) = x.1 := Edge.yonedaEquiv_symm_app_zero e
    have h₁ : σ.app _ (v 1) = y.1 := Edge.yonedaEquiv_symm_app_one e
    have key : ∀ (x₁ y₁ : C _⦋0⦌) (hx : σ.app _ (v 0) = x₁) (hy : σ.app _ (v 1) = y₁)
        (m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x₁ ⟶
          Truncated.HomotopyCategory.mk y₁),
        ∃ f : Edge x₁ y₁, f.edge ∈ J.obj (op ⦋1⦌) ∧
          Truncated.HomotopyCategory.homMk f.toTruncated = m := by
      rintro _ _ rfl rfl m
      refine ⟨_, ?_, (TwoCells.exists_homMk_eq m).choose_spec⟩
      refine hclosed (.inr (.inr (.inr (.inr PUnit.unit)))) σ hσ _ ⟨m, rfl⟩ _
        ⟨stdSimplex.objEquiv.symm (𝟙 _), ?_⟩
      exact (yonedaEquiv_symm_app_objEquiv_symm _ _).trans (by simp)
    obtain ⟨f, hf, hfm⟩ := key _ _ h₀ h₁ (Truncated.HomotopyCategory.homMk e.toTruncated)
    exact ⟨Edge.mk ⟨f.edge, hf⟩ (Subtype.ext f.src_eq) (Subtype.ext f.tgt_eq), hfm⟩
  let L := Truncated.mapHomotopyCategory ((truncation 2).map i)
  have hιF := faithful_mapHomotopyCategory_ι (C := C) (P := P)
  let Lι := Truncated.mapHomotopyCategory ((truncation 2).map F.ι)
  have : L.Faithful := ⟨fun {X Y} f g hfg => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g
    have hC' : Truncated.HomotopyCategory.homMk (e.map J.ι).toTruncated =
        Truncated.HomotopyCategory.homMk (e'.map J.ι).toTruncated := congrArg Lι.map hfg
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (e.map J.ι) (Edge.id _) (e'.map J.ι)).2 (by
      rw [show Truncated.HomotopyCategory.homMk (Edge.id (J.ι.app _ y)).toTruncated = 𝟙 _ from
        Truncated.HomotopyCategory.homMk_id _, Category.comp_id]
      exact hC')
    have hs : Subcomplex.range (∂Δ[2].ι ≫ SSet.yonedaEquiv.symm s.simplex) ≤ J :=
      range_boundary_ι_comp_le J s.simplex fun j => by
        fin_cases j
        · exact Set.mem_of_eq_of_mem s.d₀ ((J : SSet.{u}).σ 0 y).2
        · exact Set.mem_of_eq_of_mem s.d₁ e'.edge.2
        · exact Set.mem_of_eq_of_mem s.d₂ e.edge.2
    obtain ⟨τ, hτ, hτs⟩ := hpick' (fun τ => ∂Δ[2].ι ≫ τ = ∂Δ[2].ι ≫ SSet.yonedaEquiv.symm
      s.simplex) ⟨_, rfl⟩
    have hτJ : Subcomplex.range τ ≤ J := hclosed (.inr (.inl 1)) _ hs τ hτ
    have hd : ∀ j, C.δ j (SSet.yonedaEquiv τ) = C.δ j s.simplex := fun j => by
      have h := congrArg (fun φ => boundary.ι j ≫ φ) hτs
      simp only [boundary.ι_ι_assoc] at h
      rw [← stdSimplex.yonedaEquiv_δ_comp, h, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply]
    let t : Edge.CompStruct (X := (J : SSet.{u})) e (Edge.id (X := (J : SSet.{u})) y) e' :=
      Edge.CompStruct.mk ⟨SSet.yonedaEquiv τ, by
        refine hτJ _ ⟨stdSimplex.objEquiv.symm (𝟙 _), ?_⟩
        rfl⟩ (Subtype.ext ((hd 2).trans s.d₂)) (Subtype.ext ((hd 0).trans s.d₀))
        (Subtype.ext ((hd 1).trans s.d₁))
    have h := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩
    exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
      (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj (J : SSet.{u})) y).symm).trans
        h)⟩
  have : L.Full := ⟨fun {X Y} m => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (x := i.app _ x) (y := i.app _ y) m
    obtain ⟨e', he'⟩ := hedge (x := x) (y := y) (e.map F.ι)
    exact ⟨Truncated.HomotopyCategory.homMk e'.toTruncated, Lι.map_injective he'⟩⟩
  have : L.EssSurj := ⟨fun Y => by
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    exact ⟨Truncated.HomotopyCategory.mk ⟨y.1, (vertex_mem_fullSubcomplex_iff _).1 y.2⟩,
      ⟨Iso.refl _⟩⟩⟩
  have hi : IsEquivalence i := isEquivalence_of_homotopyCategory
    (C := ⟨(J : SSet.{u}), inferInstance⟩) (D := ⟨(F : SSet.{u}), inferInstance⟩)
    (ObjectProperty.homMk i) hJC hiP ({ } : L.IsEquivalence)
  have hJF : IsFullyFaithful J.ι := hiι ▸ isFullyFaithful_comp_of_quasicategory
    hi.isFullyFaithful_mapSpace (isFullyFaithful_fullSubcomplex_ι P)
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := isFullyFaithful_iff.1 hJF ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨homSpace (J : SSet.{u}) ⟨a, ha⟩ ⟨b, hb⟩, fun d => small_homSpace_obj _ _ (fun n => ?_) d,
    mapSpaceMap J.ι ⟨a, ha⟩ ⟨b, hb⟩, isWeakEquivalence_of_simplicialHomotopyEquiv _ g H₁ H₂⟩
  have := hJ (op ⦋n⦌)
  exact small_of_injective (β := J.obj (op ⦋n⦌)) (f := fun σ => σ.1) fun _ _ h => Subtype.ext h

end InfinityCat
