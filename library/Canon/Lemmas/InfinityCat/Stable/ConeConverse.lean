import Canon.Lemmas.InfinityCat.Stable.SquareColimit

/-!
# Initial extensions give colimit cocones

This is the converse of `InfinityCat.isInitialExtension_of_isColimitCocone`: let a simplicial set
`B` contract onto a vertex `v` by `θ`, let `S ⊆ B` omit `v` and contain every simplex that does not
end at `v`.  If a diagram `z : B ⟶ C` in a quasicategory is an initial extension of its restriction
to `S`, the cocone on `S` given by `θ` is a colimit cocone.  Only extensions of the constant family
on `S` are needed, and no colimit is assumed to exist.

A family of cocones is first turned into a family of diagrams on `B`, by extending its cylinder
backwards from the apex; the family of diagrams extends by initiality, and the cylinder of the
extension is corrected on the boundary by a second extension backwards from the apex.

## Main results

* `InfinityCat.isColimitCocone_of_fillers`: the converse, from fillers over the constant family.
* `InfinityCat.isPushoutSquare_iff_isInitialExtension`: pushout squares are the squares that are
  initial over their spans.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {B C : SSet.{u}} [Quasicategory C]

/-- **A diagram whose boundaries of extensions of the constant diagram on `S` fill has a colimit
cocone as contraction.** -/
theorem isColimitCocone_of_fillers (S : B.Subcomplex) (v : B _⦋0⦌)
    (θ : B ⊗ Δ[1] ⟶ B) (hθ₀ : ι₀ ≫ θ = 𝟙 B) (hθ₁ : ι₁ ≫ θ = const v)
    (hθv : lift (const v) (𝟙 Δ[1]) ≫ θ = const v) (hvS : v ∉ S.obj (op ⦋0⦌))
    (hlast : ∀ (m : ℕ) (b : B _⦋m⦌), b ∉ S.obj (op ⦋m⦌) →
      B.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op b = v)
    (z : B ⟶ C)
    (hz : ∀ (n : ℕ) (f : (S.unionProd
        (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ C),
      Subcomplex.unionProd.ι₂ _ _ ≫ f = fst _ _ ≫ S.ι ≫ z →
        lift (𝟙 B) (const (boundaryVertex n 0)) ≫ Subcomplex.unionProd.ι₁ _ _ ≫ f = z →
          ∃ F : B ⊗ Δ[n + 1] ⟶ C, Subfunctor.ι _ ≫ F = f) :
    IsColimitCocone ((S.ι ▷ Δ[1]) ≫ θ ≫ z) (z.app _ v) := by
  have hx : ι₁ ≫ (S.ι ▷ Δ[1]) ≫ θ ≫ z = const (z.app _ v) := by
    rw [ι₁_comp_assoc, ← Category.assoc ι₁, hθ₁, const_comp, comp_const]
  refine ⟨hx, fun n σ hσ => ?_⟩
  obtain ⟨G, w, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq σ
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let p₀ : (D : SSet.{u}) _⦋0⦌ := boundaryVertex n 0
  have e₀ : ∀ d (b : B.obj d), θ.app d (b, endSimplex d 0) = b := fun d b =>
    congrArg (fun φ : B ⟶ B => φ.app d b) hθ₀
  have e₁ : ∀ d (b : B.obj d), θ.app d (b, endSimplex d 1) =
      (const v : B ⟶ B).app d b := fun d b => congrArg (fun φ : B ⟶ B => φ.app d b) hθ₁
  have hG₀ : ∀ d (b : (S : SSet.{u}).obj d) (t : (Δ[1] : SSet.{u}).obj d),
      G.app d ((b, (D : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op p₀), t) =
        z.app d (θ.app d (b.1, t)) := by
    intro d b t
    have e := congrArg (fun s => lift (𝟙 (S : SSet.{u}))
      (const (stdSimplex.obj₀Equiv.symm 0) : (S : SSet.{u}) ⟶ Δ[0]) ▷ Δ[1] ≫ s.1.1) hσ
    have e' : lift (𝟙 (S : SSet.{u}))
        (const (stdSimplex.obj₀Equiv.symm 0) : (S : SSet.{u}) ⟶ Δ[0]) ▷ Δ[1] ≫
          (altSlice.coconeVertex ((S.ι ▷ Δ[1]) ≫ θ ≫ z) (z.app _ v) hx).1.1 =
        (S.ι ▷ Δ[1]) ≫ θ ≫ z := by
      rw [altSlice.coconeVertex, ← comp_whiskerRight_assoc, lift_fst, id_whiskerRight,
        Category.id_comp]
    refine Eq.trans ?_ (congrArg (fun φ : (S : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d (b, t))
      (e.trans e'))
    refine congrArg (G.app d) (Prod.ext (Prod.ext rfl ?_) rfl)
    exact congrArg (fun φ => (D : SSet.{u}).map (Quiver.Hom.op φ) p₀)
      (SimplexCategory.isTerminalZero.hom_ext _ _)
  have hw₀ : w.app _ p₀ = z.app _ v := by
    have e := congrArg (fun s => SSet.yonedaEquiv s.1.2) hσ
    refine Eq.trans ?_ (e.trans (SSet.yonedaEquiv_const _))
    exact ((SSet.yonedaEquiv_comp _ _).trans
      (congrArg (w.app _) (Equiv.apply_symm_apply _ _))).symm
  -- the cylinder on the subset of `B ⊗ D`
  let V : B.Subcomplex := Subcomplex.ofSimplex v
  let P : (D : SSet.{u}).Subcomplex := Subcomplex.ofSimplex p₀
  have hV : ∀ {d} {b : B.obj d}, b ∈ V.obj d → b = (const v : B ⟶ B).app d b := by
    intro d b hb
    obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hb
    exact congrArg (fun φ => B.map φ v)
      (congrArg Quiver.Hom.op (SimplexCategory.eq_const_to_zero f))
  have hP : ∀ {d} {y : (D : SSet.{u}).obj d}, y ∈ P.obj d →
      y = (D : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op p₀ := by
    intro d y hy
    obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hy
    exact congrArg (fun φ => (D : SSet.{u}).map φ p₀)
      (congrArg Quiver.Hom.op (SimplexCategory.eq_const_to_zero f))
  let X₀ : SSet.{u} := (B ⊗ (D : SSet.{u})) ⊗ Δ[1]
  let QS : X₀.Subcomplex := S.preimage (fst _ _ ≫ fst _ _)
  let QV : X₀.Subcomplex := V.preimage (fst _ _ ≫ fst _ _)
  let QP : X₀.Subcomplex := P.preimage (fst _ _ ≫ snd _ _)
  obtain ⟨gSV, hgS, hgV⟩ := exists_glue QS QV (QS ⊔ QV) le_rfl
    (lift (lift (Subcomplex.lift (QS.ι ≫ fst _ _ ≫ fst _ _)
        (by rintro d _ ⟨x, rfl⟩; exact x.2)) (QS.ι ≫ fst _ _ ≫ snd _ _))
      (QS.ι ≫ snd _ _) ≫ G)
    (QV.ι ≫ fst _ _ ≫ snd _ _ ≫ w) (fun d x hS hV' => by
      refine absurd ?_ hvS
      have hS' := S.map (SimplexCategory.const ⦋0⦌ d.unop 0).op hS
      rw [Set.mem_preimage] at hS'
      have e := hV hV'
      have := congrArg (B.map (SimplexCategory.const ⦋0⦌ d.unop 0).op) e
      rw [this] at hS'
      convert hS' using 1
      exact ((const v : B ⟶ B).naturality_apply _ _).symm.trans (const_app_vertex _ _) |>.symm)
  obtain ⟨g, hg₁, hgP⟩ := exists_glue (QS ⊔ QV) QP (QS ⊔ QV ⊔ QP) le_rfl gSV
    (QP.ι ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ θ ≫ z) (by
      rintro d ⟨⟨b, y⟩, t⟩ hx' hy
      rcases hx' with hS | hb
      · refine (hgS d _ (Or.inl hS) hS).trans ?_
        obtain rfl := hP hy
        exact hG₀ d ⟨b, hS⟩ t
      · refine (hgV d _ (Or.inr hb) hb).trans ?_
        obtain rfl := hP hy
        obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hb
        obtain rfl : B.map φ.op v = b := hφ
        obtain rfl : φ = SimplexCategory.const d.unop ⦋0⦌ 0 :=
          SimplexCategory.isTerminalZero.hom_ext _ _
        refine (NatTrans.naturality_apply w _ p₀).trans ?_
        refine Eq.trans ?_ (congrArg (z.app d)
          (congrArg (fun φ : Δ[1] ⟶ B => φ.app d t) hθv)).symm
        rw [hw₀]
        exact (NatTrans.naturality_apply z _ v).symm)
  let U₁ : (B ⊗ (D : SSet.{u}) : SSet.{u}).Subcomplex :=
    S.preimage (fst _ _) ⊔ V.preimage (fst _ _) ⊔ P.preimage (snd _ _)
  let H₁ : (U₁ : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    Subcomplex.lift (U₁.ι ▷ Δ[1]) (by
      rintro d _ ⟨x, rfl⟩
      exact x.1.2) ≫ g
  have H₁S : ∀ d (x : (U₁ : SSet.{u}).obj d) (t : (Δ[1] : SSet.{u}).obj d)
      (h : x.1.1 ∈ S.obj d), H₁.app d (x, t) = G.app d ((⟨x.1.1, h⟩, x.1.2), t) := fun d x t h =>
    (hg₁ d ((x.1, t) : X₀.obj d) (Or.inl (Or.inl h)) (Or.inl h)).trans (hgS d _ (Or.inl h) h)
  have H₁V : ∀ d (x : (U₁ : SSet.{u}).obj d) (t : (Δ[1] : SSet.{u}).obj d)
      (h : x.1.1 ∈ V.obj d), H₁.app d (x, t) = w.app d x.1.2 := fun d x t h =>
    (hg₁ d ((x.1, t) : X₀.obj d) (Or.inl (Or.inr h)) (Or.inr h)).trans (hgV d _ (Or.inr h) h)
  have H₁P : ∀ d (x : (U₁ : SSet.{u}).obj d) (t : (Δ[1] : SSet.{u}).obj d)
      (h : x.1.2 ∈ P.obj d), H₁.app d (x, t) = z.app d (θ.app d (x.1.1, t)) := fun d x t h =>
    hgP d ((x.1, t) : X₀.obj d) (Or.inr h) h
  have hSV : ∀ b : B _⦋0⦌, b ∈ S.obj (op ⦋0⦌) ∨ b ∈ V.obj (op ⦋0⦌) := fun b => by
    by_cases hb : b ∈ S.obj (op ⦋0⦌)
    · exact Or.inl hb
    · right
      have e := hlast 0 b hb
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0) = 𝟙 _ from
        SimplexCategory.isTerminalZero.hom_ext _ _, op_id, Functor.map_id_apply] at e
      rw [e]
      exact Subcomplex.mem_ofSimplex_obj _
  obtain ⟨K, hK, hK₁⟩ := exists_cylinder_extension U₁
    (fun x => Or.inl ((hSV x.1).imp id id)) H₁ (snd _ _ ≫ w)
    (by
      ext d x
      rcases x.2 with (h | h) | h
      · refine (H₁S d x _ h).trans ?_
        exact congrArg (fun φ : (S : SSet.{u}) ⊗ (D : SSet.{u}) ⟶ C =>
          φ.app d (⟨x.1.1, h⟩, x.1.2)) h₁
      · exact H₁V d x _ h
      · refine (H₁P d x _ h).trans ((congrArg (z.app d) (e₁ d _)).trans ?_)
        refine (NatTrans.naturality_apply z _ v).trans ?_
        rw [← hw₀]
        exact (NatTrans.naturality_apply w _ p₀).symm.trans (congrArg (w.app d) (hP h).symm))
    (fun m b _ hb => by
      have hbS : b.1 ∉ S.obj (op ⦋m + 1⦌) := fun h => hb (Or.inl (Or.inl h))
      let q := (D : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.2
      refine ⟨(Edge.InvStruct.invStructId (w.app _ q)).ofEq ?_⟩
      rw [Edge.id_edge]
      refine Eq.trans (NatTrans.naturality_apply w (SimplexCategory.σ (0 : Fin 1)).op q).symm
        (Eq.symm ?_)
      refine (H₁V (op ⦋1⦌) _ _ ?_).trans (congrArg (w.app _) ?_)
      · refine V.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ?_
        change B.map _ b.1 ∈ _
        rw [hlast (m + 1) b.1 hbS]
        exact Subcomplex.mem_ofSimplex_obj _
      · exact congrArg (fun φ => (D : SSet.{u}).map (Quiver.Hom.op φ) q)
          (Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)))
  have hKU : ∀ d (x : (U₁ : SSet.{u}).obj d) (t : (Δ[1] : SSet.{u}).obj d),
      K.app d (x.1, t) = H₁.app d (x, t) := fun d x t =>
    congrArg (fun φ : (U₁ : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d (x, t)) hK
  -- the family of diagrams, extended
  obtain ⟨f, hf₁, hf₂⟩ : ∃ f : (S.unionProd D : SSet.{u}) ⟶ C,
      Subcomplex.unionProd.ι₁ S D ≫ f = ι₀ ≫ K ∧
        Subcomplex.unionProd.ι₂ S D ≫ f = fst _ _ ≫ S.ι ≫ z := by
    refine ⟨(Subcomplex.unionProd.isPushout S D).desc (ι₀ ≫ K) (fst _ _ ≫ S.ι ≫ z) ?_,
      (Subcomplex.unionProd.isPushout S D).inl_desc _ _ _,
      (Subcomplex.unionProd.isPushout S D).inr_desc _ _ _⟩
    ext d ⟨b, y⟩
    refine (hKU d ⟨(b.1, y), Or.inl (Or.inl b.2)⟩ (endSimplex d 0)).trans ?_
    refine (H₁S d _ _ b.2).trans ?_
    refine (congrArg (fun φ : (S : SSet.{u}) ⊗ (D : SSet.{u}) ⟶ C =>
      φ.app d (b, y)) h₀).trans ?_
    exact congrArg (z.app d) (e₀ d b.1)
  obtain ⟨Q, hQ⟩ := hz n f hf₂ (by
    rw [hf₁]
    ext d b
    refine (hKU d ⟨(b, _), Or.inr ?_⟩ (endSimplex d 0)).trans ((H₁P d _ _ ?_).trans ?_)
    · exact P.map _ (Subcomplex.mem_ofSimplex_obj p₀)
    · exact P.map _ (Subcomplex.mem_ofSimplex_obj p₀)
    · exact congrArg (z.app d) (e₀ d b))
  have hQ₁ : ∀ d (b : B.obj d) (y : (D : SSet.{u}).obj d),
      Q.app d (b, y.1) = K.app d ((b, y), endSimplex d 0) := fun d b y =>
    congrArg (fun φ : B ⊗ (D : SSet.{u}) ⟶ C => φ.app d (b, y))
      (((Subcomplex.unionProd.ι₁_ι_assoc S D Q).symm.trans (congrArg (_ ≫ ·) hQ)).trans hf₁)
  have hQ₂ : ∀ d (b : (S : SSet.{u}).obj d) (y : (Δ[n + 1] : SSet.{u}).obj d),
      Q.app d (b.1, y) = z.app d b.1 := fun d b y =>
    congrArg (fun φ : (S : SSet.{u}) ⊗ Δ[n + 1] ⟶ C => φ.app d (b, y))
      (((Subcomplex.unionProd.ι₂_ι_assoc S D Q).symm.trans (congrArg (_ ≫ ·) hQ)).trans hf₂)
  let w' : Δ[n + 1] ⟶ C := lift (const v) (𝟙 _) ≫ Q
  have hKv : ∀ d (b : B.obj d) (y : (D : SSet.{u}).obj d) (t : (Δ[1] : SSet.{u}).obj d),
      K.app d (((const v : B ⟶ B).app d b, y), t) = w.app d y := fun d b y t => by
    have hm : (const v : B ⟶ B).app d b ∈ V.obj d := V.map _ (Subcomplex.mem_ofSimplex_obj v)
    exact (hKU d ⟨((const v : B ⟶ B).app d b, y), Or.inl (Or.inr hm)⟩ t).trans (H₁V d _ t hm)
  have hw' : ∀ d (y : (D : SSet.{u}).obj d), w'.app d y.1 = w.app d y := fun d y => by
    have hm : (const v : (Δ[n + 1] : SSet.{u}) ⟶ B).app d y.1 ∈ V.obj d :=
      V.map _ (Subcomplex.mem_ofSimplex_obj v)
    refine (hQ₁ d ((const v : (Δ[n + 1] : SSet.{u}) ⟶ B).app d y.1) y).trans ?_
    exact (hKU d ⟨(_, y), Or.inl (Or.inr hm)⟩ _).trans (H₁V d _ _ hm)
  -- the cylinder on the extension, corrected
  let Y : SSet.{u} := ((S : SSet.{u}) ⊗ Δ[n + 1]) ⊗ Δ[1]
  let SD : ((S : SSet.{u}) ⊗ Δ[n + 1] : SSet.{u}).Subcomplex := D.preimage (snd _ _)
  let SD' : (((S : SSet.{u}) ⊗ Δ[n + 1]) ⊗ Δ[1] : SSet.{u}).Subcomplex := SD.preimage (fst _ _)
  obtain ⟨f₂, hf₂₀, hf₂₁, hf₂D⟩ := exists_glueEnds SD'
    (lift (lift
        (lift (fst _ _ ≫ SD'.ι ≫ fst _ _ ≫ fst _ _ ≫ S.ι) (fst _ _ ≫ SD'.ι ≫ snd _ _) ≫ θ)
        (fst _ _ ≫ Subcomplex.lift (SD'.ι ≫ fst _ _ ≫ snd _ _)
          (by rintro d _ ⟨x, rfl⟩; exact x.2)))
      (snd _ _) ≫ K)
    (lift (lift (fst _ _ ≫ fst _ _ ≫ S.ι) (snd _ _) ≫ θ) (fst _ _ ≫ snd _ _) ≫ Q)
    (fst _ _ ≫ snd _ _ ≫ w')
    (by
      ext d x
      exact (hQ₁ d _ ⟨x.1.1.2, x.2⟩).symm)
    (by
      ext d x
      refine (congrArg (fun φ : B ⊗ (D : SSet.{u}) ⟶ C => φ.app d (_, ⟨x.1.1.2, x.2⟩)) hK₁).trans ?_
      exact (hw' d ⟨x.1.1.2, x.2⟩).symm)
  -- `t` is the last factor of `Y`, the new direction is exchanged with it
  let A : Y.Subcomplex := SD.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let r : (A : SSet.{u}) ⊗ Δ[1] ⟶
      (SD'.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) :=
    Subcomplex.lift (lift (lift (fst _ _ ≫ A.ι ≫ fst _ _) (snd _ _)) (fst _ _ ≫ A.ι ≫ snd _ _))
      (by
        rintro d _ ⟨x, rfl⟩
        exact (Subcomplex.mem_unionProd_iff _ _ _).2
          (((Subcomplex.mem_unionProd_iff _ _ _).1 x.1.2).imp id id))
  have hA : ∀ y : Y _⦋0⦌, y ∈ A.obj (op ⦋0⦌) := fun y =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  obtain ⟨M, hM, -⟩ := exists_cylinder_extension A hA (r ≫ f₂) (fst _ _ ≫ snd _ _ ≫ w')
    (by
      ext d x
      rcases (Subcomplex.mem_unionProd_iff SD (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) x.1).1 x.2
        with h | h
      · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · refine (hf₂₀ d _ hi).trans ?_
          exact congrArg (Q.app d) (Prod.ext (e₁ d _) rfl)
        · exact hf₂₁ d _ hi
      · refine (hf₂D d _ ?_).trans ?_
        · exact h
        refine (congrArg (fun b => K.app d ((b, _), _)) (e₁ d _)).trans ?_
        exact (hKv d _ _ _).trans (hw' d ⟨x.1.1.2, h⟩).symm)
    (fun m b _ hb => by
      obtain ⟨hbE, -⟩ := not_or.1 fun e => hb ((Subcomplex.mem_unionProd_iff _ _ b).2 e)
      obtain ⟨i, hi⟩ := not_not.1 hbE 1
      let q := (Δ[n + 1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.1.2
      refine ⟨(Edge.InvStruct.invStructId (w'.app _ q)).ofEq ?_⟩
      rw [Edge.id_edge]
      refine Eq.trans (NatTrans.naturality_apply w' (SimplexCategory.σ (0 : Fin 1)).op q).symm
        (Eq.symm ?_)
      refine (hf₂₁ (op ⦋1⦌) _ ?_).trans (congrArg (w'.app _) ?_)
      · refine SSet.stdSimplex.ext _ _ fun _ => ?_
        exact le_antisymm (Fin.le_last _)
          (hi.ge.trans ((SSet.stdSimplex.asOrderHom b.2).monotone (Fin.le_last i)))
      · exact congrArg (fun φ => (Δ[n + 1] : SSet.{u}).map (Quiver.Hom.op φ) q)
          (Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)))
  have hMA : ∀ d (y : (A : SSet.{u}).obj d) (t : (Δ[1] : SSet.{u}).obj d),
      M.app d (y.1, t) = f₂.app d (r.app d (y, t)) := fun d y t =>
    congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d (y, t)) hM
  have hend : ∀ (i : Fin 2) d (x : ((S : SSet.{u}) ⊗ Δ[n + 1] : SSet.{u}).obj d),
      ((x, endSimplex d i) : Y.obj d) ∈ A.obj d := fun i d x =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  refine ⟨altSlice.lift (ι₀ ≫ M) w' ?_ ?_, ?_⟩
  · ext d x
    refine (hMA d ⟨_, hend 0 d x⟩ _).trans ((hf₂₀ d _ rfl).trans ?_)
    refine (congrArg (fun b => Q.app d (b, x.2)) (e₀ d x.1.1)).trans ((hQ₂ d x.1 x.2).trans ?_)
    exact (congrArg (z.app d) (e₀ d x.1.1)).symm
  · ext d x
    exact (hMA d ⟨_, hend 1 d x⟩ _).trans (hf₂₁ d _ rfl)
  · rw [altSlice.comp_lift]
    have hw'' : D.ι ≫ w' = w := by
      ext d y
      exact hw' d y
    have hG' : (((S : SSet.{u}) ◁ D.ι) ▷ Δ[1]) ≫ ι₀ ≫ M = G := by
      ext d ⟨⟨b, y⟩, t⟩
      refine (hMA d ⟨((b, y.1), t), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr y.2)⟩
        _).trans ((hf₂D d _ ?_).trans ?_)
      · exact y.2
      refine (congrArg (fun c => K.app d ((c, y), t)) (e₀ d b.1)).trans ?_
      exact (hKU d ⟨(b.1, y), Or.inl (Or.inl b.2)⟩ t).trans (H₁S d _ t b.2)
    simp only [D] at hw'' hG'
    simp only [hw'', hG']

/-- A square is a pushout square when the boundaries of squares over its constant span, with the
square at the first vertex, fill. -/
theorem isPushoutSquare_of_fillers (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h : ∀ (n : ℕ) (f : (squareSpan.unionProd
        (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ C),
      Subcomplex.unionProd.ι₂ _ _ ≫ f = fst _ _ ≫ squareSpan.ι ≫ z →
        lift (𝟙 _) (const (boundaryVertex n 0)) ≫ Subcomplex.unionProd.ι₁ _ _ ≫ f = z →
          ∃ F : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 1] ⟶ C, Subfunctor.ι _ ≫ F = f) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  rw [isPushoutSquare_iff_squareSpan]
  refine isColimitCocone_of_fillers squareSpan (unitSquareVertex 1 1) squareCollapse
    ι₀_squareCollapse ι₁_squareCollapse ?_ ?_ (fun m b hb => ?_) z h
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    · ext d t
      refine SSet.stdSimplex.ext _ _ fun l => ?_
      exact max_eq_left (Fin.le_last _)
  · rintro (h | h) <;> exact absurd (h 0) (by decide)
  · obtain ⟨h₁, h₂⟩ := not_or.1 hb
    obtain ⟨i, hi⟩ := not_forall.1 h₁
    obtain ⟨j, hj⟩ := not_forall.1 h₂
    have key : ∀ a a' : Fin 2, a ≠ 0 → a ≤ a' → a' = 1 := by decide
    refine Prod.ext ?_ ?_ <;> refine SSet.stdSimplex.ext _ _ fun _ => ?_
    · exact key _ _ hi ((SSet.stdSimplex.asOrderHom b.1).monotone (Fin.le_last i))
    · exact key _ _ hj ((SSet.stdSimplex.asOrderHom b.2).monotone (Fin.le_last j))

/-- **A square is a pushout square exactly when it is initial over its span.** -/
theorem isPushoutSquare_iff_isInitialExtension (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
      IsInitialExtension squareSpan.ι z :=
  ⟨isInitialExtension_squareSpan_of_isPushoutSquare z, fun h => isPushoutSquare_of_fillers z
    fun n f _ hf => isInitialExtension_iff_unionProd.1 h n f hf⟩

end InfinityCat
