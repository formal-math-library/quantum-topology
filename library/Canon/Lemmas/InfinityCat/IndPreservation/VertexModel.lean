import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.Filtered.LexElements
import Canon.Lemmas.InfinityCat.LocalObjects.Cone
import Canon.Lemmas.InfinityCat.OverSliceRightFibration
import Canon.Lemmas.InfinityCat.PrLDuality.InvertibleExtension
import Canon.Lemmas.InfinityCat.SmallModel
import Canon.Lemmas.SSet.CoconeSpaceAltSlice

/-!
# Small filtered models of full subcategories

Let `P` be a set of vertices of a quasicategory with small fillers up to homotopy, each joined by
an invertible edge to a vertex in a small set `S' ⊆ P`.  If every finite diagram with values in
`P` has a cocone with apex in `P`, then a small filtered simplicial subset `J` on the vertices of
`S'` is a deformation retract of the full subcategory on `P`: every cocone on `J` extends to it.

## Main results

* `InfinityCat.exists_cardinalFiltered_model_vertices`, `InfinityCat.exists_cardinalFiltered_model`:
  the model, for diagrams with fewer than `κ` cells.
* `InfinityCat.exists_filtered_model`: the model for finite diagrams.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {R : SSet.{u}} [Quasicategory R]

/-- A cocone on a simplicial subset `J` extends to the full subcategory on a set `P` of vertices
as soon as the latter deforms into `J`: along invertible edges at the vertices and then relative
to `J`. -/
theorem exists_cocone_extension_of_model (P : Set (R _⦋0⦌)) (J : R.Subcomplex)
    (hJP : J ≤ fullSubcomplex R P)
    (hrep : ∀ v ∈ P, ∃ (v' : R _⦋0⦌) (e : Edge v v'),
      v' ∈ J.obj (op ⦋0⦌) ∧ Nonempty e.InvStruct)
    (hmodel : ∀ (B : SSet.{u}) (A : B.Subcomplex), (∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) →
      ∀ f : B ⟶ R, Subcomplex.range (A.ι ≫ f) ≤ J →
        ∃ g : B ⟶ R, Subcomplex.range g ≤ J ∧ RelHomotopic A f g)
    {u : R _⦋0⦌} (σ : (J : SSet.{u}) ⊗ Δ[1] ⟶ R) (hσ₀ : ι₀ ≫ σ = J.ι)
    (hσ₁ : ι₁ ≫ σ = SSet.const u) :
    ∃ c : (fullSubcomplex R P : SSet.{u}) ⊗ Δ[1] ⟶ R,
      ι₀ ≫ c = (fullSubcomplex R P).ι ∧ ι₁ ≫ c = SSet.const u ∧
        Subcomplex.homOfLE hJP ▷ Δ[1] ≫ c = σ := by
  classical
  let D : SSet.{u} := (fullSubcomplex R P : R.Subcomplex)
  let j : D ⟶ R := (fullSubcomplex R P).ι
  have hv : ∀ v : D _⦋0⦌, v.1 ∈ P := fun v => by
    have h := v.2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h
  choose ρ e hρ he using fun v : D _⦋0⦌ => hrep v.1 (hv v)
  -- the simplices in `J` and the degenerate ones
  let A : D.Subcomplex :=
    { obj := fun d => {b | b.1 ∈ J.obj d ∨
        ∃ v : D _⦋0⦌, b = D.map (SimplexCategory.const d.unop ⦋0⦌ 0).op v}
      map := fun {d d'} φ b hb => by
        obtain hb | ⟨v, rfl⟩ := hb
        · exact Or.inl (J.map φ hb)
        · refine Or.inr ⟨v, ?_⟩
          refine ((Functor.map_comp_apply D _ _ v).symm).trans ?_
          exact congrArg (fun g => D.map g v) (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) }
  have hA : ∀ b : D _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => Or.inr ⟨b, by
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]⟩
  let vert : ∀ (d : SimplexCategoryᵒᵖ), D.obj d → D _⦋0⦌ := fun d b =>
    D.map (SimplexCategory.const ⦋0⦌ d.unop 0).op b
  have hdeg : ∀ d (b : (A : SSet.{u}).obj d), b.1.1 ∉ J.obj d →
      b.1 = D.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vert d b.1) := by
    intro d b hb
    obtain h | ⟨v, h⟩ := b.2
    · exact absurd h hb
    · have hvert : vert d b.1 = v := by
        rw [h]
        refine ((Functor.map_comp_apply D _ _ v).symm).trans ?_
        refine (congrArg (fun g => D.map g v) (Quiver.Hom.unop_inj
          (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ (𝟙 _)))).trans ?_
        exact Functor.map_id_apply D _ v
      rw [hvert, ← h]
  let et : D _⦋0⦌ → ((Δ[1] : SSet.{u}) ⟶ R) := fun v => SSet.yonedaEquiv.symm (e v).edge
  let G : Δ[1] ⊗ (A : SSet.{u}) ⟶ R :=
    { app := fun d => ↾fun z => if z.2.1.1 ∈ J.obj d then z.2.1.1
        else (et (vert d z.2.1)).app d z.1
      naturality := fun d d' φ => by
        ext ⟨t, b⟩
        change ite ((R.map φ b.1.1) ∈ J.obj d') (R.map φ b.1.1) _ = R.map φ (ite _ _ _)
        by_cases hb : b.1.1 ∈ J.obj d
        · rw [if_pos hb, if_pos (show R.map φ b.1.1 ∈ J.obj d' from J.map φ hb)]
        · have hd : b.1.1 = R.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vert d b.1).1 :=
            congrArg Subtype.val (hdeg d b hb)
          have hb' : R.map φ b.1.1 ∉ J.obj d' := fun h => hb (by
            have key : R.map (SimplexCategory.const ⦋0⦌ d'.unop 0).op (R.map φ b.1.1) =
                (vert d b.1).1 := by
              rw [hd, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
              refine (congrArg (fun g => R.map g (vert d b.1).1) (Quiver.Hom.unop_inj
                (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ (𝟙 _)))).trans ?_
              exact Functor.map_id_apply _ (op ⦋0⦌) _
            have h' := J.map (SimplexCategory.const ⦋0⦌ d'.unop 0).op h
            exact Set.mem_of_eq_of_mem hd (J.map _ (Set.mem_of_eq_of_mem key.symm h')))
          rw [if_neg hb, if_neg hb']
          have hvert : vert d' ((A : SSet.{u}).map φ b).1 = vert d b.1 := by
            change D.map _ (D.map φ b.1) = _
            conv_lhs => rw [hdeg d b hb]
            rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
            exact (congrArg (fun g => D.map g (vert d b.1)) (Quiver.Hom.unop_inj
              (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ (𝟙 _)))).trans
              (Functor.map_id_apply D (op ⦋0⦌) _)
          change (et (vert d' ((A : SSet.{u}).map φ b).1)).app d' ((Δ[1] : SSet.{u}).map φ t) = _
          rw [hvert]
          exact NatTrans.naturality_apply (et (vert d b.1)) φ t }
  have het : ∀ (d : SimplexCategoryᵒᵖ) (v : D _⦋0⦌) (i : Fin 2),
      (et v).app d (endSimplex d i) = R.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        ((et v).app _ (stdSimplex.obj₀Equiv.symm i)) := fun d v i => by
    rw [← NatTrans.naturality_apply (et v)]
    exact congrArg ((et v).app d) (SSet.stdSimplex.ext _ _ fun _ => rfl)
  obtain ⟨l, hlA, hl₀⟩ := exists_extension_zero_of_invertible A hA G j (by
      ext d b
      change ite (b.1.1 ∈ J.obj d) b.1.1 ((et (vert d b.1)).app d (endSimplex d 0)) = b.1.1
      split_ifs with hb
      · rfl
      · rw [het, Edge.yonedaEquiv_symm_app_zero]
        exact (congrArg Subtype.val (hdeg d b hb)).symm)
    (fun n b hb hbA => by
      let v : (A : SSet.{u}) _⦋0⦌ :=
        ⟨D.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hA _⟩
      change R.IsInvertibleEdge (SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const v) ≫ G))
      by_cases hvJ : v.1.1 ∈ J.obj (op ⦋0⦌)
      · refine ⟨(Edge.InvStruct.invStructId v.1.1).ofEq ?_⟩
        change R.σ 0 v.1.1 = ite _ _ _
        have hσv : R.σ 0 v.1.1 ∈ J.obj (op ⦋1⦌) := J.map _ hvJ
        refine ((congrArg (fun z : R _⦋1⦌ => z) ?_)).trans (if_pos ?_).symm
        · exact congrArg (fun g => R.map g v.1.1) (congrArg Quiver.Hom.op
            (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))
        · exact J.map _ hvJ
      · obtain ⟨I⟩ := he v.1
        refine ⟨I.ofEq ?_⟩
        change (e v.1).edge = ite _ _ _
        rw [if_neg]
        · have hvert : vert (op ⦋1⦌) ((SSet.const v : Δ[1] ⟶ (A : SSet.{u})).app _
              (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).1 = v.1 := by
            change D.map _ (D.map _ v.1) = _
            rw [← Functor.map_comp_apply]
            exact (congrArg (fun g => D.map g v.1) (Quiver.Hom.unop_inj
              (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ (𝟙 _)))).trans
              (by exact Functor.map_id_apply _ (op ⦋0⦌) _)
          change (e v.1).edge = (et (vert (op ⦋1⦌) ((SSet.const v : Δ[1] ⟶ (A : SSet.{u})).app _
            (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).1)).app _ (SSet.yonedaEquiv (𝟙 _))
          rw [hvert, ← SSet.yonedaEquiv_comp, Category.id_comp]
          exact (Equiv.apply_symm_apply _ _).symm
        · intro h
          have key : R.map (SimplexCategory.δ (1 : Fin 2)).op
              (R.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v.1.1) = v.1.1 := by
            rw [← Functor.map_comp_apply]
            refine (congrArg (fun g => R.map g v.1.1) (Quiver.Hom.unop_inj
              (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ (𝟙 _)))).trans ?_
            exact Functor.map_id_apply _ (op ⦋0⦌) _
          exact hvJ (Set.mem_of_eq_of_mem key.symm
            (J.map (SimplexCategory.δ (1 : Fin 2)).op h)))
  let g₁ : D ⟶ R := CartesianMonoidalCategory.lift
    (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 D) ≫ l
  have hg₁ : ∀ d (b : (A : SSet.{u}).obj d), g₁.app d b.1 = G.app d (endSimplex d 1, b) :=
    fun d b => congrArg (fun φ : Δ[1] ⊗ (A : SSet.{u}) ⟶ R => φ.app d (endSimplex d 1, b)) hlA
  obtain ⟨g₂, hg₂, K, hK₀, hK₁, hKA⟩ := hmodel D A hA g₁ (by
    rintro d _ ⟨b, rfl⟩
    change g₁.app d b.1 ∈ _
    rw [hg₁]
    change ite (b.1.1 ∈ J.obj d) b.1.1 ((et (vert d b.1)).app d (endSimplex d 1)) ∈ _
    split_ifs with hb
    · exact hb
    · rw [het, Edge.yonedaEquiv_symm_app_one]
      exact J.map _ (hρ _))
  -- lift the deformation to the fat slice over the apex
  obtain ⟨fσ, hfσ, hfσπ⟩ := exists_lift_of_cocone J.ι σ hσ₀ hσ₁
  let π := altSliceOver.forget (SSet.yonedaEquiv.symm u : Δ[0] ⟶ R)
  have hπ := LiftsHomotopiesFromOne.altSliceOver_forget u
  let A' : D.Subcomplex := J.preimage j
  let f₂ : D ⟶ altSliceOver (SSet.yonedaEquiv.symm u) := Subcomplex.lift g₂ hg₂ ≫ fσ
  have hf₂ : f₂ ≫ π = g₂ := by rw [Category.assoc, hfσπ, Subcomplex.lift_ι]
  have hA' : A' ≤ A := fun d b hb => Or.inl hb
  have hg₂A : A.ι ≫ g₂ = A.ι ≫ g₁ := by
    have h := congrArg (ι₁ ≫ ·) hKA
    simpa [ι₁_comp_assoc, hK₁] using h
  have hg₁A' : ∀ d (b : (A' : SSet.{u}).obj d), g₁.app d b.1 = b.1.1 := fun d b =>
    (hg₁ d ⟨b.1, hA' d b.2⟩).trans (if_pos b.2)
  have hg₂A' : A'.ι ≫ g₂ = A'.ι ≫ g₁ := by
    rw [← Subcomplex.homOfLE_ι hA', Category.assoc, hg₂A, Category.assoc]
  obtain ⟨L₂, hL₂A, hL₂₁, hL₂⟩ := hπ A' K (fst _ _ ≫ A'.ι ≫ f₂) f₂
    (by
      rw [Category.assoc, Category.assoc, hf₂, hg₂A', ← Subcomplex.homOfLE_ι hA',
        comp_whiskerRight_assoc, hKA, whiskerRight_fst_assoc, Category.assoc])
    (by rw [hf₂, hK₁]) (ι₁_fst_assoc _ _)
  let H₁ : D ⊗ Δ[1] ⟶ R := CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫ l
  have hH₁₁ : ι₁ ≫ H₁ = g₁ := rfl
  have hH₁₀ : ι₀ ≫ H₁ = j := hl₀
  have hH₁A : A'.ι ▷ Δ[1] ≫ H₁ = fst _ _ ≫ A'.ι ≫ g₁ := by
    ext d ⟨b, t⟩
    refine (congrArg (fun φ : Δ[1] ⊗ (A : SSet.{u}) ⟶ R => φ.app d (t, ⟨b.1, hA' d b.2⟩))
      hlA).trans ?_
    exact (if_pos b.2).trans (hg₁A' d b).symm
  obtain ⟨L₁, hL₁A, -, hL₁⟩ := hπ A' H₁ (fst _ _ ≫ A'.ι ≫ f₂) (ι₀ ≫ L₂)
    (by rw [Category.assoc, Category.assoc, hf₂, hg₂A', hH₁A])
    (by rw [Category.assoc, hL₂, hK₀, hH₁₁])
    (by rw [ι₁_fst_assoc, ← ι₀_comp_assoc, hL₂A, ι₀_fst_assoc])
  refine ⟨(ι₀ ≫ L₁) ▷ Δ[1] ≫ altSliceOver.cocone u, ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone, Category.assoc, hL₁, hH₁₀]
  · rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  · rw [← comp_whiskerRight_assoc]
    refine Eq.trans ?_ hfσ
    refine congrArg (fun φ : (J : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm u) =>
      φ ▷ Δ[1] ≫ altSliceOver.cocone u) ?_
    ext d b
    let b' : (A' : SSet.{u}).obj d := ⟨⟨b.1, hJP d b.2⟩, b.2⟩
    refine (congrArg (fun φ : (A' : SSet.{u}) ⊗ Δ[1] ⟶ altSliceOver (SSet.yonedaEquiv.symm u) =>
      φ.app d (b', endSimplex d 0)) hL₁A).trans ?_
    refine congrArg (fσ.app d) (Subtype.ext ?_)
    exact (congrArg (fun φ : (A' : SSet.{u}) ⟶ R => φ.app d b') hg₂A').trans (hg₁A' d b')

/-- **Small filtered models.**  A small `κ`-filtered simplicial subset `J` on vertices in `P`, to
whose cocones the full subcategory on `P` extends, as soon as diagrams with fewer than `κ` cells
have cocones in `P`.  It has the vertices of `S'` and an edge wherever `R` has one. -/
theorem exists_cardinalFiltered_model_vertices (κ : Cardinal.{w}) (hR : HasSmallFillers.{w} R)
    (P S' : Set (R _⦋0⦌)) [Small.{w} S'] (hS' : S' ⊆ P)
    (hrep : ∀ v ∈ P, ∃ (v' : R _⦋0⦌) (e : Edge v v'), v' ∈ S' ∧ Nonempty e.InvStruct)
    (hfin : ∀ (N : SSet.{u}), HasCardinalLT (Σ n, N.nonDegenerate n) κ → ∀ p : N ⟶ R,
      (∀ k : N _⦋0⦌, p.app _ k ∈ P) →
      ∃ (h : N ⊗ Δ[1] ⟶ R) (x : R _⦋0⦌), ι₀ ≫ h = p ∧ ι₁ ≫ h = SSet.const x ∧ x ∈ P) :
    ∃ (J : R.Subcomplex) (hJP : J ≤ fullSubcomplex R P), (∀ d, Small.{w} (J.obj d)) ∧
      SSet.IsCardinalFiltered.{w} κ (J : SSet.{u}) ∧ (∀ v ∈ S', v ∈ J.obj (op ⦋0⦌)) ∧
      (∀ a b : (J : SSet.{u}) _⦋0⦌, Edge a.1 b.1 → Nonempty (Edge a b)) ∧
        ∀ (u : R _⦋0⦌) (σ : (J : SSet.{u}) ⊗ Δ[1] ⟶ R), ι₀ ≫ σ = J.ι → ι₁ ≫ σ = SSet.const u →
          ∃ c : (fullSubcomplex R P : SSet.{u}) ⊗ Δ[1] ⟶ R,
            ι₀ ≫ c = (fullSubcomplex R P).ι ∧ ι₁ ≫ c = SSet.const u ∧
              Subcomplex.homOfLE hJP ▷ Δ[1] ≫ c = σ := by
  obtain ⟨J, hJ, hJS, hmodel⟩ := hR.exists_smallModel_of_vertices S'
  have hJP : J ≤ fullSubcomplex R P := fun d x hx v => hS' ((hJS _).1 (J.map v.op hx))
  refine ⟨J, hJP, hJ, ⟨?_, fun N p hN => ?_⟩, fun v hv => (hJS v).2 hv,
    fun a b e => ?_, fun u σ hσ₀ hσ₁ =>
    exists_cocone_extension_of_model P J hJP
      (fun v hv => let ⟨v', e, h, I⟩ := hrep v hv; ⟨v', e, (hJS _).2 h, I⟩) hmodel σ hσ₀ hσ₁⟩
  · exact ⟨fun n i σ₀ h0 hn => by
      obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ J.ι)
      have hτJ : Subcomplex.range (Λ[n + 2, i].ι ≫ τ) ≤ J := by
        rw [← hτ]
        rintro d _ ⟨z, rfl⟩
        exact (σ₀.app d z).2
      obtain ⟨g, hg, hrel⟩ := hmodel _ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex)
        (fun b => by
          rw [horn_obj_zero]
          exact Set.mem_univ _) τ hτJ
      refine ⟨Subcomplex.lift g hg, ?_⟩
      rw [← cancel_mono J.ι, Category.assoc, Subcomplex.lift_ι, hrel.comp_eq, hτ]⟩
  · obtain ⟨h, x, h₀, h₁, hx⟩ := hfin N hN (p ≫ J.ι) fun k => hS' ((hJS _).1 (p.app _ k).2)
    obtain ⟨x', e, hx', -⟩ := hrep x hx
    obtain ⟨h', h'₀, h'₁, -⟩ := MapEdge.exists_cls_eq (MapEdge.cls h h₀ h₁ ≫ constCls N e)
    let A : (N ⊗ Δ[1] : SSet.{u}).Subcomplex :=
      (⊥ : N.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
    have hend : ∀ d (k : N.obj d) (i : Fin 2), (k, endSimplex d i) ∈ A.obj d := fun d k i =>
      (Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
    obtain ⟨g, hg, hrel⟩ := hmodel _ A (fun b => (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl (by simp [boundary_obj_eq_univ]))) h' (by
        rintro d _ ⟨⟨⟨k, t⟩, hk⟩, rfl⟩
        obtain ht | ht := (Subcomplex.mem_unionProd_iff _ _ _).1 hk
        · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
          fin_cases i
          · refine Set.mem_of_eq_of_mem (congrArg (fun φ : N ⟶ R => φ.app d k) h'₀) ?_
            exact (p.app d k).2
          · refine Set.mem_of_eq_of_mem (congrArg (fun φ : N ⟶ R => φ.app d k) h'₁) ?_
            exact J.map _ ((hJS _).2 hx')
        · exact ht.elim)
    have hgA : ∀ d k i, g.app d (k, endSimplex d i) = h'.app d (k, endSimplex d i) := fun d k i =>
      congrArg (fun φ : (A : SSet.{u}) ⟶ R => φ.app d ⟨_, hend d k i⟩) hrel.comp_eq
    obtain ⟨c, -, -⟩ := exists_coconeCylinder_eq (p := p) (Subcomplex.lift g hg)
      ⟨x', (hJS _).2 hx'⟩
      (by
        ext d k
        exact Subtype.ext ((hgA d k 0).trans (congrArg (fun φ : N ⟶ R => φ.app d k) h'₀)))
      (by
        ext d k
        exact Subtype.ext ((hgA d k 1).trans (congrArg (fun φ : N ⟶ R => φ.app d k) h'₁)))
    exact ⟨c⟩
  · obtain ⟨g, hg, hrel⟩ := hmodel _ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
      (fun z => by rw [boundary_obj_eq_univ 0 1 Nat.one_pos]; exact Set.mem_univ z)
      (SSet.yonedaEquiv.symm e.edge) (by
        rintro d _ ⟨⟨t, ht⟩, rfl⟩
        obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
        refine Set.mem_of_eq_of_mem (NatTrans.naturality_apply (SSet.yonedaEquiv.symm e.edge)
          (SimplexCategory.const d.unop ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm i)) (J.map _ ?_)
        fin_cases i
        · exact Set.mem_of_eq_of_mem (SSet.Edge.yonedaEquiv_symm_app_zero e) a.2
        · exact Set.mem_of_eq_of_mem (SSet.Edge.yonedaEquiv_symm_app_one e) b.2)
    let l := Subcomplex.lift g hg
    have hl : ∀ i, (l.app _ (stdSimplex.obj₀Equiv.symm i)).1 =
        (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm i) := fun i =>
      congrArg (fun φ : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ R => φ.app (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm i, by rw [boundary_obj_eq_univ 0 1 Nat.one_pos]; exact Set.mem_univ _⟩)
        hrel.comp_eq
    let E := SSet.Edge.mk' (SSet.yonedaEquiv l)
    have hE : SSet.yonedaEquiv.symm E.edge = l := Equiv.symm_apply_apply _ _
    have hsrc := SSet.Edge.yonedaEquiv_symm_app_zero E
    have htgt := SSet.Edge.yonedaEquiv_symm_app_one E
    rw [hE] at hsrc htgt
    exact ⟨E.ofEq
      (hsrc.symm.trans (Subtype.ext ((hl 0).trans (SSet.Edge.yonedaEquiv_symm_app_zero e))))
      (htgt.symm.trans (Subtype.ext ((hl 1).trans (SSet.Edge.yonedaEquiv_symm_app_one e))))⟩

/-- The small filtered model, forgetting its edges. -/
theorem exists_cardinalFiltered_model (κ : Cardinal.{w}) (hR : HasSmallFillers.{w} R)
    (P S' : Set (R _⦋0⦌)) [Small.{w} S'] (hS' : S' ⊆ P)
    (hrep : ∀ v ∈ P, ∃ (v' : R _⦋0⦌) (e : Edge v v'), v' ∈ S' ∧ Nonempty e.InvStruct)
    (hfin : ∀ (N : SSet.{u}), HasCardinalLT (Σ n, N.nonDegenerate n) κ → ∀ p : N ⟶ R,
      (∀ k : N _⦋0⦌, p.app _ k ∈ P) →
      ∃ (h : N ⊗ Δ[1] ⟶ R) (x : R _⦋0⦌), ι₀ ≫ h = p ∧ ι₁ ≫ h = SSet.const x ∧ x ∈ P) :
    ∃ (J : R.Subcomplex) (hJP : J ≤ fullSubcomplex R P), (∀ d, Small.{w} (J.obj d)) ∧
      SSet.IsCardinalFiltered.{w} κ (J : SSet.{u}) ∧
        ∀ (u : R _⦋0⦌) (σ : (J : SSet.{u}) ⊗ Δ[1] ⟶ R), ι₀ ≫ σ = J.ι → ι₁ ≫ σ = SSet.const u →
          ∃ c : (fullSubcomplex R P : SSet.{u}) ⊗ Δ[1] ⟶ R,
            ι₀ ≫ c = (fullSubcomplex R P).ι ∧ ι₁ ≫ c = SSet.const u ∧
              Subcomplex.homOfLE hJP ▷ Δ[1] ≫ c = σ :=
  let ⟨J, hJP, hJ, hJfilt, _, _, hext⟩ :=
    exists_cardinalFiltered_model_vertices κ hR P S' hS' hrep hfin
  ⟨J, hJP, hJ, hJfilt, hext⟩

/-- The small filtered model for finite diagrams. -/
theorem exists_filtered_model (hR : HasSmallFillers.{w} R) (P S' : Set (R _⦋0⦌))
    [Small.{w} S'] (hS' : S' ⊆ P)
    (hrep : ∀ v ∈ P, ∃ (v' : R _⦋0⦌) (e : Edge v v'), v' ∈ S' ∧ Nonempty e.InvStruct)
    (hfin : ∀ (N : SSet.{u}) [N.Finite] (p : N ⟶ R), (∀ k : N _⦋0⦌, p.app _ k ∈ P) →
      ∃ (h : N ⊗ Δ[1] ⟶ R) (x : R _⦋0⦌), ι₀ ≫ h = p ∧ ι₁ ≫ h = SSet.const x ∧ x ∈ P) :
    ∃ (J : R.Subcomplex) (hJP : J ≤ fullSubcomplex R P), (∀ d, Small.{w} (J.obj d)) ∧
      SSet.IsCardinalFiltered.{w} Cardinal.aleph0 (J : SSet.{u}) ∧
        ∀ (u : R _⦋0⦌) (σ : (J : SSet.{u}) ⊗ Δ[1] ⟶ R), ι₀ ≫ σ = J.ι → ι₁ ≫ σ = SSet.const u →
          ∃ c : (fullSubcomplex R P : SSet.{u}) ⊗ Δ[1] ⟶ R,
            ι₀ ≫ c = (fullSubcomplex R P).ι ∧ ι₁ ≫ c = SSet.const u ∧
              Subcomplex.homOfLE hJP ▷ Δ[1] ≫ c = σ :=
  exists_cardinalFiltered_model Cardinal.aleph0 hR P S' hS' hrep fun N hN p hp =>
    have := finite_of_lift_mk_lt hN
    hfin N p hp

end InfinityCat
