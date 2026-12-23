import Canon.Lemmas.InfinityCat.MarkedSubcomplexExtension

/-!
# Extension of marked sections with a prescribed part

The pairs along which sections that send marked edges to coCartesian edges extend, when only the
sections with a prescribed value on a part of the smaller member are considered. Unlike
`InfinityCat.MarkedPair.Extends` any set of edges may be marked, as for sections over the parts of
a chain of operators, which are coCartesian only where the level stays. They compose, pass to
unions, cancel on the left and are carried forward along maps that are injective outside the
smaller member. An edge that is
universal for a correspondence gives such a pair which is not one without the prescribed part.

## Main definitions and results

* `LanglandsSpectral.ExtendsFixing`: the extension property.
* `LanglandsSpectral.ExtendsFixing.trans`, `.sup`, `.cancel`, `.image`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityCat.MarkedPair

namespace LanglandsSpectral

variable {X S C T : SSet.{u}}

/-- A map on a part of `C ⊗ T` whose values over `P₀` are those prescribed by `d`. -/
def IsFixedOn {P₀ : C.Subcomplex} (d : (P₀ : SSet.{u}) ⟶ X) {R : (C ⊗ T).Subcomplex}
    (f : (R : SSet.{u}) ⟶ X) : Prop :=
  ∀ (Δ : SimplexCategoryᵒᵖ) (x : (R : SSet.{u}).obj Δ) (h₀ : x.1.1 ∈ P₀.obj Δ),
    f.app Δ x = d.app Δ ⟨x.1.1, h₀⟩

/-- A map on a part of `C ⊗ T` that lies over `v` and sends the marked edges with degenerate
second component to coCartesian ones. -/
structure IsMarkedSection (p : X ⟶ S) (v : C ⟶ S) (M : Set (C _⦋1⦌)) {R : (C ⊗ T).Subcomplex}
    (f : (R : SSet.{u}) ⟶ X) : Prop where
  /-- The map lies over `v`. -/
  comp : f ≫ p = R.ι ≫ fst C T ≫ v
  /-- The marked edges in the direction of `C` go to coCartesian edges. -/
  edge : ∀ e : (R : SSet.{u}) _⦋1⦌, e.1.1 ∈ M → (∃ t, e.1.2 = T.σ 0 t) →
    IsCoCartesianEdge p (f.app _ e)

namespace IsMarkedSection

variable {p : X ⟶ S} {v : C ⟶ S} {M : Set (C _⦋1⦌)}

/-- A marked map lies over `v` at each simplex. -/
theorem app_eq {R : (C ⊗ T).Subcomplex} {f : (R : SSet.{u}) ⟶ X}
    (hf : IsMarkedSection p v M f) {Δ : SimplexCategoryᵒᵖ} (x : (R : SSet.{u}).obj Δ) :
    p.app Δ (f.app Δ x) = v.app Δ x.1.1 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app hf.comp Δ) x

/-- Marked maps restrict to smaller parts. -/
theorem of_le {R R' : (C ⊗ T).Subcomplex} (h : R ≤ R') {f : (R' : SSet.{u}) ⟶ X}
    (hf : IsMarkedSection p v M f) : IsMarkedSection p v M (Subcomplex.homOfLE h ≫ f) where
  comp := by rw [Category.assoc, hf.comp, Subcomplex.homOfLE_ι_assoc]
  edge e hM he := hf.edge ⟨e.1, h _ e.2⟩ hM he

/-- Marked maps that agree on the common part are glued to a marked map. -/
theorem exists_glue {R R' : (C ⊗ T).Subcomplex} {f : (R : SSet.{u}) ⟶ X}
    {g : (R' : SSet.{u}) ⟶ X} (hf : IsMarkedSection p v M f) (hg : IsMarkedSection p v M g)
    (h : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj Δ) (hx : x ∈ R.obj Δ) (hx' : x ∈ R'.obj Δ),
      f.app Δ ⟨x, hx⟩ = g.app Δ ⟨x, hx'⟩) :
    ∃ k : ((R ⊔ R' : (C ⊗ T).Subcomplex) : SSet.{u}) ⟶ X, IsMarkedSection p v M k ∧
      (∀ (Δ : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj Δ) (hx : x ∈ R.obj Δ),
        k.app Δ ⟨x, Or.inl hx⟩ = f.app Δ ⟨x, hx⟩) ∧
      ∀ (Δ : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj Δ) (hx : x ∈ R'.obj Δ),
        k.app Δ ⟨x, Or.inr hx⟩ = g.app Δ ⟨x, hx⟩ := by
  obtain ⟨k, hk, hk'⟩ := exists_desc_sup R R' f g h
  refine ⟨k, ⟨?_, fun e hM he => ?_⟩, hk, hk'⟩
  · ext Δ ⟨x, hx | hx⟩
    · exact (congrArg (p.app Δ) (hk Δ x hx)).trans (hf.app_eq ⟨x, hx⟩)
    · exact (congrArg (p.app Δ) (hk' Δ x hx)).trans (hg.app_eq ⟨x, hx⟩)
  · obtain ⟨x, hx | hx⟩ := e
    · exact (congrArg (IsCoCartesianEdge p) (hk _ x hx)).mpr (hf.edge ⟨x, hx⟩ hM he)
    · exact (congrArg (IsCoCartesianEdge p) (hk' _ x hx)).mpr (hg.edge ⟨x, hx⟩ hM he)

end IsMarkedSection

/-- Marked sections over `P` with prescribed values over `P₀` extend to `Q`, relative to
every inclusion of parameters. -/
structure ExtendsFixing (p : X ⟶ S) (v : C ⟶ S) (M : Set (C _⦋1⦌))
    {P₀ : C.Subcomplex} (d : (P₀ : SSet.{u}) ⟶ X)
    (P Q : C.Subcomplex) : Prop where
  /-- The prescribed part is contained in the smaller member. -/
  base : P₀ ≤ P
  /-- The pair is increasing. -/
  le : P ≤ Q
  /-- The extensions exist. -/
  extend : ∀ (T : SSet.{u}) (T' : T.Subcomplex) (f : (rim P Q T' : SSet.{u}) ⟶ X),
    IsMarkedSection p v M f → IsFixedOn d f →
      ∃ F : (over T Q : SSet.{u}) ⟶ X, IsMarkedSection p v M F ∧
      ∀ (Δ : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj Δ) (h : x ∈ (rim P Q T').obj Δ),
        F.app Δ ⟨x, h.1⟩ = f.app Δ ⟨x, h⟩

namespace ExtendsFixing

variable {p : X ⟶ S} {v : C ⟶ S} {M : Set (C _⦋1⦌)} {P₀ P Q R : C.Subcomplex}
  {d : (P₀ : SSet.{u}) ⟶ X}

/-- The pairs compose. -/
theorem trans (h₁ : ExtendsFixing p v M d P Q) (h₂ : ExtendsFixing p v M d Q R) :
    ExtendsFixing p v M d P R := by
  refine ⟨h₁.base, h₁.le.trans h₂.le, fun T T' f hf hfd => ?_⟩
  have hPQ : rim P Q T' ≤ rim P R T' := fun _ _ hx => ⟨h₂.le _ hx.1, hx.2⟩
  obtain ⟨F, hF, hFf⟩ := h₁.extend T T' _ (hf.of_le hPQ) fun _ _ h₀ => hfd _ _ h₀
  obtain ⟨k, hk, hkF, hkf⟩ := hF.exists_glue hf fun Δ x h h' => hFf Δ x ⟨h, h'.2⟩
  have hQR : rim Q R T' ≤ over T Q ⊔ rim P R T' := fun Δ x hx => by
    rcases (mem_rim.1 hx).2 with h | h
    · exact Or.inr (mem_rim.2 ⟨hx.1, Or.inl h⟩)
    · exact Or.inl h
  obtain ⟨G, hG, hGk⟩ := h₂.extend T T' _ (hk.of_le hQR) fun Δ x h₀ => by
    have hx : x.1 ∈ (rim P R T').obj Δ :=
      mem_rim.2 ⟨x.2.1, Or.inr (h₁.base _ h₀)⟩
    exact (hkf Δ _ hx).trans (hfd Δ ⟨x.1, hx⟩ h₀)
  refine ⟨G, hG, fun Δ x hx => ?_⟩
  have hx' : x ∈ (rim Q R T').obj Δ :=
    mem_rim.2 ⟨hx.1, (mem_rim.1 hx).2.imp id (h₁.le _ ·)⟩
  exact (hGk Δ x hx').trans (hkf Δ x hx)

/-- A pair stays extendable after a union with a part that meets the larger member inside the
smaller one. -/
theorem sup (h : ExtendsFixing p v M d (P ⊓ R) R) : ExtendsFixing p v M d P (P ⊔ R) := by
  refine ⟨h.base.trans inf_le_left, le_sup_left, fun T T' f hf hfd => ?_⟩
  have hR : rim (P ⊓ R) R T' ≤ rim P (P ⊔ R) T' := fun Δ x hx =>
    mem_rim.2 ⟨Or.inr hx.1, (mem_rim.1 hx).2.imp id fun h => h.1⟩
  obtain ⟨F, hF, hFf⟩ := h.extend T T' _ (hf.of_le hR) fun _ _ h₀ => hfd _ _ h₀
  obtain ⟨k, hk, hkF, hkf⟩ := hF.exists_glue hf fun Δ x hx hx' => hFf Δ x
    (mem_rim.2 ⟨hx, (mem_rim.1 hx').2.imp id fun h => ⟨h, hx⟩⟩)
  have hle : over T (P ⊔ R) ≤ over T R ⊔ rim P (P ⊔ R) T' := by
    intro Δ x hx
    rcases hx with hP | hR
    · exact Or.inr (mem_rim.2 ⟨Or.inl hP, Or.inr hP⟩)
    · exact Or.inl hR
  exact ⟨_, hk.of_le hle, fun Δ x hx => hkf Δ x hx⟩

/-- The pairs cancel on the left: two extensions of the same data are joined by a homotopy with
invertible components, along which one of them is corrected by transport. -/
theorem cancel [Quasicategory S] (hp : IsCoCartesianFibration p) (h₁ : ExtendsFixing p v M d P Q)
    (h₂ : ExtendsFixing p v M d P R) (hQR : Q ≤ R) : ExtendsFixing p v M d Q R := by
  refine ⟨h₁.base.trans h₁.le, hQR, fun T T' f hf hfd => ?_⟩
  have hPR : rim P R T' ≤ rim Q R T' := fun _ _ hx =>
    mem_rim.2 ⟨hx.1, (mem_rim.1 hx).2.imp id (h₁.le _ ·)⟩
  obtain ⟨F, hF, hFf⟩ := h₂.extend T T' _ (hf.of_le hPR) fun _ _ h₀ => hfd _ _ h₀
  have hQf : over T Q ≤ rim Q R T' := fun _ _ hx => mem_rim.2 ⟨hQR _ hx, Or.inr hx⟩
  have hQF : over T Q ≤ over T R := fun _ _ hx => hQR _ hx
  -- the two extensions are joined over the two points
  let e₀ := Subcomplex.ofSimplex (twoPoint.{u} false)
  let e₁ := Subcomplex.ofSimplex (twoPoint.{u} true)
  let T₂' : (T ⊗ twoPoints.{u}).Subcomplex := T'.unionProd (e₀ ⊔ e₁)
  have hT₂' : ∀ {Δ : SimplexCategoryᵒᵖ} {y : (T ⊗ twoPoints.{u}).obj Δ}, y ∈ T₂'.obj Δ ↔
      ((y.2 ∈ e₀.obj Δ ∨ y.2 ∈ e₁.obj Δ) ∨ y.1 ∈ T'.obj Δ) :=
    fun {Δ y} => Subcomplex.mem_unionProd_iff _ _ _
  let forget : C ⊗ (T ⊗ twoPoints.{u}) ⟶ C ⊗ T := C ◁ fst T twoPoints
  let R₀ : (C ⊗ (T ⊗ twoPoints.{u})).Subcomplex :=
    over _ Q ⊓ (P.unionProd (T'.unionProd e₀))
  let R₁ : (C ⊗ (T ⊗ twoPoints.{u})).Subcomplex :=
    over _ Q ⊓ ((⊥ : C.Subcomplex).unionProd ((⊥ : T.Subcomplex).unionProd e₁))
  let g₀ : (R₀ : SSet.{u}) ⟶ X :=
    Subcomplex.lift (R₀.ι ≫ forget) (by rintro Δ _ ⟨x, rfl⟩; exact hQF _ x.2.1) ≫ F
  let g₁ : (R₁ : SSet.{u}) ⟶ X :=
    Subcomplex.lift (R₁.ι ≫ forget) (by rintro Δ _ ⟨x, rfl⟩; exact hQf _ x.2.1) ≫ f
  have hedge : ∀ {x : (C ⊗ (T ⊗ twoPoints.{u})) _⦋1⦌},
      (∃ t, x.2 = (T ⊗ twoPoints.{u}).σ 0 t) → ∃ t, (forget.app _ x).2 = T.σ 0 t :=
    fun ⟨t, ht⟩ => ⟨t.1, congrArg Prod.fst ht⟩
  have hg₀ : IsMarkedSection p v M g₀ :=
    ⟨by rw [Category.assoc, hF.comp]; rfl, fun e hM he => hF.edge ⟨_, _⟩ hM (hedge he)⟩
  have hg₁ : IsMarkedSection p v M g₁ :=
    ⟨by rw [Category.assoc, hf.comp]; rfl, fun e hM he => hf.edge ⟨_, _⟩ hM (hedge he)⟩
  obtain ⟨k, hk, hk₀, hk₁⟩ := hg₀.exists_glue hg₁ fun Δ x h₀ h₁' => by
    have h₁'' : x.2.2 ∈ e₁.obj Δ := ((Subcomplex.mem_unionProd_iff _ _ _).1
      (((Subcomplex.mem_unionProd_iff _ _ _).1 h₁'.2).resolve_right fun h => h)).resolve_right
        fun h => h
    refine hFf Δ (forget.app Δ x) (mem_rim.2 ⟨hQR _ h₀.1, ?_⟩)
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h₀.2 with hy | hy
    · exact Or.inl (((Subcomplex.mem_unionProd_iff _ _ _).1 hy).resolve_left
        fun h => notMem_point_true h h₁'')
    · exact Or.inr hy
  have hle : rim P Q T₂' ≤ R₀ ⊔ R₁ := fun Δ x hx => by
    rcases (mem_rim.1 hx).2 with hy | hy
    · rcases hT₂'.1 hy with (hy | hy) | hy
      · exact Or.inl ⟨hx.1, (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hy)))⟩
      · exact Or.inr ⟨hx.1, (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hy)))⟩
      · exact Or.inl ⟨hx.1, (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hy)))⟩
    · exact Or.inl ⟨hx.1, (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hy)⟩
  obtain ⟨H, hH, hHk⟩ := h₁.extend _ T₂' _ (hk.of_le hle) fun Δ x h₀ => by
    rcases hle _ x.2 with hx | hx
    · refine (hk₀ Δ _ hx).trans ?_
      have hr : forget.app Δ x.1 ∈ (rim P R T').obj Δ :=
        mem_rim.2 ⟨hQR _ hx.1, Or.inr (h₁.base _ h₀)⟩
      exact (hFf Δ _ hr).trans (hfd Δ ⟨_, hPR _ hr⟩ h₀)
    · exact (hk₁ Δ _ hx).trans
        (hfd Δ ⟨forget.app Δ x.1, hQf _ (hx.1 : x.1.1 ∈ Q.obj Δ)⟩ h₀)
  -- the homotopy on the data of `f`, which is constant over `T'`
  let N := rim Q R T'
  let jmap : (Δ[1] : SSet.{u}) ⟶ twoPoints := SSet.yonedaEquiv.symm (pointEdge false true).edge
  let Qpart : (Δ[1] ⊗ (N : SSet.{u})).Subcomplex := (over T Q).preimage (snd _ _ ≫ N.ι)
  let Tpart : (Δ[1] ⊗ (N : SSet.{u})).Subcomplex :=
    T'.preimage (snd _ _ ≫ N.ι ≫ snd C T)
  let toH : (Qpart : SSet.{u}) ⟶ (over (T ⊗ twoPoints.{u}) Q : SSet.{u}) :=
    Subcomplex.lift (lift (Qpart.ι ≫ snd _ _ ≫ N.ι ≫ fst C T)
      (lift (Qpart.ι ≫ snd _ _ ≫ N.ι ≫ snd C T) (Qpart.ι ≫ fst _ _ ≫ jmap)))
      (by rintro Δ _ ⟨x, rfl⟩; exact x.2)
  obtain ⟨G', hG'Q, hG'T⟩ := exists_desc_sup Qpart Tpart (toH ≫ H)
    (Tpart.ι ≫ snd _ _ ≫ f) fun Δ x hq ht => by
    have hz : (toH.app Δ ⟨x, hq⟩).1 ∈ (rim P Q T₂').obj Δ := by
      refine mem_rim.2 ⟨hq, Or.inl (hT₂'.2 ?_)⟩
      exact Or.inr ht
    have hz₀ : (toH.app Δ ⟨x, hq⟩).1 ∈ R₀.obj Δ := by
      refine ⟨hq, (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_)⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ht)
    refine (hHk Δ _ hz).trans ((hk₀ Δ _ hz₀).trans ?_)
    exact hFf Δ x.2.1 (mem_rim.2 ⟨hQR _ hq, Or.inl (ht : x.2.1.2 ∈ T'.obj Δ)⟩)
  have hcover : ∀ {Δ : SimplexCategoryᵒᵖ} (x : (Δ[1] ⊗ (N : SSet.{u})).obj Δ),
      x ∈ (Qpart ⊔ Tpart).obj Δ := fun {Δ} x => by
    rcases (mem_rim.1 x.2.2).2 with h | h
    · exact Or.inr h
    · exact Or.inl h
  let G : Δ[1] ⊗ (N : SSet.{u}) ⟶ X :=
    Subcomplex.lift (𝟙 _) (fun Δ x _ => hcover x) ≫ G'
  have hend : ∀ (ε : Fin 2) (c : Bool),
      jmap.app _ (stdSimplex.obj₀Equiv.symm ε) = twoPoint c →
      ∀ (Δ : SimplexCategoryᵒᵖ) (x : (N : SSet.{u}).obj Δ),
        jmap.app Δ ((const (stdSimplex.obj₀Equiv.symm ε) :
          (N : SSet.{u}) ⟶ Δ[1]).app Δ x) ∈ (Subcomplex.ofSimplex (twoPoint.{u} c)).obj Δ := by
    intro ε c hc Δ x
    have hcomp : (const (stdSimplex.obj₀Equiv.symm ε) : (N : SSet.{u}) ⟶ Δ[1]) ≫ jmap =
        const (twoPoint c) := by
      rw [const_comp, hc]
    exact (congrArg (fun w => w ∈ (Subcomplex.ofSimplex (twoPoint.{u} c)).obj Δ)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp Δ) x)).mpr
      ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩)
  have hG₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ G =
      Subcomplex.homOfLE (S₁ := N) (S₂ := over T R) (fun _ _ hx => hx.1) ≫ F := by
    ext Δ x
    rcases hcover ((lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)).app Δ x) with h | h
    · refine (hG'Q Δ _ h).trans ?_
      have h₀ := hend 0 false ((yonedaEquiv_symm_app_zero _).trans
        (pointEdge false true).src_eq) Δ x
      have hq : x.1.1 ∈ Q.obj Δ := h
      exact (hHk Δ _ (mem_rim.2 ⟨hq, Or.inl (hT₂'.2 (Or.inl (Or.inl h₀)))⟩)).trans
        (hk₀ Δ _ ⟨hq, (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h₀)))⟩)
    · exact (hG'T Δ _ h).trans (hFf Δ x.1 (mem_rim.2 ⟨x.2.1, Or.inl h⟩)).symm
  have hG₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ G = f := by
    ext Δ x
    rcases hcover ((lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)).app Δ x) with h | h
    · refine (hG'Q Δ _ h).trans ?_
      have h₁' := hend 1 true ((yonedaEquiv_symm_app_one _).trans
        (pointEdge false true).tgt_eq) Δ x
      have hq : x.1.1 ∈ Q.obj Δ := h
      exact (hHk Δ _ (mem_rim.2 ⟨hq, Or.inl (hT₂'.2 (Or.inl (Or.inr h₁')))⟩)).trans
        (hk₁ Δ _ ⟨hq, (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h₁')))⟩)
    · exact hG'T Δ _ h
  have hGp : G ≫ p = Δ[1] ◁ N.ι ≫ snd _ _ ≫ fst C T ≫ v := by
    ext Δ x
    rcases hcover x with h | h
    · exact (congrArg (p.app Δ) (hG'Q Δ _ h)).trans (hH.app_eq _)
    · exact (congrArg (p.app Δ) (hG'T Δ _ h)).trans (hf.app_eq x.2)
  -- the components are invertible, so coCartesian
  have hGe : ∀ q : (N : SSet.{u}) _⦋0⦌, IsCoCartesianEdge p
      (G.app _ (stdSimplex.objEquiv.symm (𝟙 _), (N : SSet.{u}).σ 0 q)) := by
    intro q
    rcases (mem_rim.1 q.2).2 with h | h
    · have hk' : (stdSimplex.objEquiv.symm (𝟙 _), (N : SSet.{u}).σ 0 q) ∈ Tpart.obj _ :=
        T'.map _ h
      refine (congrArg (IsCoCartesianEdge p) (hG'T _ _ hk')).mpr ?_
      exact isCoCartesianEdge_app_σ hp.1 f q
    · have hk' : (stdSimplex.objEquiv.symm (𝟙 _), (N : SSet.{u}).σ 0 q) ∈ Qpart.obj _ :=
        (over T Q).map _ h
      let ψ : twoPoints ⟶ X := Subcomplex.lift
        (lift (const q.1.1) (lift (const q.1.2) (𝟙 twoPoints.{u})))
        (by
          rintro Δ _ ⟨x, rfl⟩
          exact Q.map _ h) ≫ H
      obtain ⟨I⟩ := nonempty_invStruct_pointEdge.{u} false true
      refine (congrArg (IsCoCartesianEdge p) (hG'Q _ _ hk')).mpr ?_
      refine (congrArg (IsCoCartesianEdge p) ?_).mp (isCoCartesianEdge_of_isInvertibleEdge hp.1
        ((pointEdge false true).map ψ) ⟨(I.map ψ).ofEq rfl⟩)
      refine congrArg (fun w => H.app _ w) (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · exact const_app_one (A := twoPoints.{u}) q.1.1 (pointEdge false true).edge
      · exact const_app_one (A := twoPoints.{u}) q.1.2 (pointEdge false true).edge
      · exact (yonedaEquiv_symm_app_id _).symm
  -- the correction
  have hNR : N ≤ over T R := fun _ _ hx => hx.1
  have : Mono (Subcomplex.homOfLE hNR) := inferInstance
  obtain ⟨l, hlp, hlN, hl₀, hlE⟩ := hp.exists_transport_of_mono
    (Subcomplex.homOfLE hNR) F
    (snd _ _ ≫ (over T R).ι ≫ fst C T ≫ v) G
    (by rw [hF.comp]; rfl) (by rw [hGp]; rfl) hG₀
    (fun q => by
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const]
      exact hGe q)
  refine ⟨lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l,
    ⟨by rw [Category.assoc, hlp]; rfl, fun e hM he => ?_⟩, fun Δ x hx => ?_⟩
  · have hb : IsCoCartesianEdge p
        (l.app _ ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), e)) := by
      have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ _) e
      refine (congrArg (IsCoCartesianEdge p) ?_).mp (hF.edge e hM he)
      refine h0.symm.trans (congrArg (fun w => l.app _ w) (Prod.ext ?_ rfl))
      exact const_app_one (A := (over T R : SSet.{u}))
        (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) e
    have hv' := isCoCartesianEdge_end_one hp.1 l e (fun i => by
      have h0 := hlE ((over T R : SSet.{u}).δ i e)
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const] at h0
      exact h0) hb
    refine (congrArg (fun w => IsCoCartesianEdge p (l.app _ w)) (Prod.ext ?_ rfl)).mp hv'
    exact (const_app_one (A := (over T R : SSet.{u}))
      (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) e).symm
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hlN Δ)
      ((lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (N : SSet.{u}))).app Δ ⟨x, hx⟩)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hG₁ Δ) ⟨x, hx⟩)


/-- The pairs are carried forward along a map that is injective outside the smaller member. -/
theorem image {C' : SSet.{u}} (φ : C' ⟶ C) {P' Q' : C'.Subcomplex} (hQ : Q = P ⊔ Q'.image φ)
    (hP' : Q' ⊓ P.preimage φ ≤ P') (hP : P' ≤ P.preimage φ)
    (hinj : ∀ (Δ : SimplexCategoryᵒᵖ) (x y : C'.obj Δ), x ∈ Q'.obj Δ → y ∈ Q'.obj Δ →
      φ.app Δ x = φ.app Δ y → x ∉ P'.obj Δ → x = y)
    (h₀ : P₀ ≤ P) {P₀' : C'.Subcomplex} {d' : (P₀' : SSet.{u}) ⟶ X}
    (hd : ∀ (Δ : SimplexCategoryᵒᵖ) (x : C'.obj Δ) (hx : x ∈ P₀'.obj Δ),
      ∃ hx' : φ.app Δ x ∈ P₀.obj Δ, d'.app Δ ⟨x, hx⟩ = d.app Δ ⟨φ.app Δ x, hx'⟩)
    {M' : Set (C' _⦋1⦌)} (hM' : ∀ e, e ∈ M' ↔ φ.app _ e ∈ M)
    (h : ExtendsFixing p (φ ≫ v) M' d' P' Q') : ExtendsFixing p v M d P Q := by
  subst hQ
  refine ⟨h₀, le_sup_left, fun T T' f hf hfd => ?_⟩
  let r : (rim P' Q' T' : SSet.{u}) ⟶ (rim P (P ⊔ Q'.image φ) T' : SSet.{u}) :=
    Subcomplex.lift ((rim P' Q' T').ι ≫ φ ▷ T) (by
      rintro Δ _ ⟨x, rfl⟩
      exact mem_rim.2 ⟨Or.inr ⟨x.1.1, x.2.1, rfl⟩, (mem_rim.1 x.2).2.imp id (hP _ ·)⟩)
  have hr : IsMarkedSection p (φ ≫ v) M' (r ≫ f) :=
    ⟨by rw [Category.assoc, hf.comp]; rfl, fun e hM he => hf.edge (r.app _ e) ((hM' _).1 hM) he⟩
  obtain ⟨F', hF', hF'f⟩ := h.extend T T' _ hr fun Δ x hx => by
    obtain ⟨hx', he⟩ := hd Δ x.1.1 hx
    exact (hfd Δ (r.app Δ x) hx').trans he.symm
  have hQ' : ∀ {Δ} (x : (over T (P ⊔ Q'.image φ) : SSet.{u}).obj Δ), x.1.1 ∉ P.obj Δ →
      ∃ y : (over T Q' : SSet.{u}).obj Δ, φ.app Δ y.1.1 = x.1.1 ∧ y.1.2 = x.1.2 := by
    rintro Δ ⟨⟨c, t⟩, hx⟩ hn
    obtain ⟨y, hy, rfl⟩ := (hx.resolve_left hn : c ∈ (Q'.image φ).obj Δ)
    exact ⟨⟨(y, t), hy⟩, rfl, rfl⟩
  choose pre hpre₁ hpre₂ using @hQ'
  -- the value is independent of the preimage
  have huniq : ∀ {Δ} (y y' : (over T Q' : SSet.{u}).obj Δ), φ.app Δ y.1.1 ∉ P.obj Δ →
      φ.app Δ y.1.1 = φ.app Δ y'.1.1 → y.1.2 = y'.1.2 → y = y' := fun {Δ} y y' hn h₁ h₂ =>
    Subtype.ext (Prod.ext (hinj Δ _ _ y.2 y'.2 h₁ fun hy => hn (hP _ hy)) h₂)
  -- over `P` the extension is the given map
  have hPval : ∀ {Δ} (y : (over T Q' : SSet.{u}).obj Δ) (hy : φ.app Δ y.1.1 ∈ P.obj Δ)
      (hr' : (φ.app Δ y.1.1, y.1.2) ∈ (rim P (P ⊔ Q'.image φ) T').obj Δ),
      F'.app Δ y = f.app Δ ⟨_, hr'⟩ := fun {Δ} y hy _ =>
    hF'f Δ y.1 (mem_rim.2 ⟨y.2, Or.inr (hP' _ ⟨y.2, hy⟩)⟩)
  classical
  let val : ∀ Δ, (over T (P ⊔ Q'.image φ) : SSet.{u}).obj Δ → X.obj Δ := fun Δ x =>
    if hx : x.1.1 ∈ P.obj Δ then f.app Δ ⟨x.1, mem_rim.2 ⟨x.2, Or.inr hx⟩⟩
    else F'.app Δ (pre x hx)
  let F : (over T (P ⊔ Q'.image φ) : SSet.{u}) ⟶ X :=
    { app := fun Δ => ↾(val Δ)
      naturality := fun Δ Δ' θ => by
        ext x
        change val Δ' ((over T (P ⊔ Q'.image φ) : SSet.{u}).map θ x) = X.map θ (val Δ x)
        by_cases hx : x.1.1 ∈ P.obj Δ
        · have hθ : ((over T (P ⊔ Q'.image φ) : SSet.{u}).map θ x).1.1 ∈ P.obj Δ' := P.map θ hx
          simp only [val, dif_pos hx, dif_pos hθ]
          exact NatTrans.naturality_apply f θ ⟨x.1, mem_rim.2 ⟨x.2, Or.inr hx⟩⟩
        · simp only [val, dif_neg hx]
          rw [← NatTrans.naturality_apply F' θ]
          let y := (over T Q' : SSet.{u}).map θ (pre x hx)
          have hy₁ : φ.app Δ' y.1.1 = ((over T (P ⊔ Q'.image φ) : SSet.{u}).map θ x).1.1 :=
            (NatTrans.naturality_apply φ θ _).trans (congrArg (C.map θ) (hpre₁ x hx))
          have hy₂ : y.1.2 = ((over T (P ⊔ Q'.image φ) : SSet.{u}).map θ x).1.2 :=
            congrArg (T.map θ) (hpre₂ x hx)
          split_ifs with hθ
          · refine Eq.trans ?_ (hPval y (hy₁ ▸ hθ) (mem_rim.2
              ⟨Or.inl (hy₁ ▸ hθ), Or.inr (hy₁ ▸ hθ)⟩)).symm
            exact congrArg (fun z => f.app Δ' z) (Subtype.ext (Prod.ext hy₁.symm hy₂.symm))
          · refine congrArg (fun z => F'.app Δ' z) (huniq _ y ?_ ?_ ?_)
            · exact (hpre₁ _ hθ).symm ▸ hθ
            · exact (hpre₁ _ hθ).trans hy₁.symm
            · exact (hpre₂ _ hθ).trans hy₂.symm }
  refine ⟨F, ⟨?_, fun e hM he => ?_⟩, fun Δ x hx => ?_⟩
  · ext Δ x
    change p.app Δ (val Δ x) = v.app Δ x.1.1
    simp only [val]
    split_ifs with h
    · exact hf.app_eq _
    · exact (hF'.app_eq _).trans (congrArg (v.app Δ) (hpre₁ x h))
  · change IsCoCartesianEdge p (val _ e)
    simp only [val]
    split_ifs with h
    · exact hf.edge _ hM he
    · exact hF'.edge _ ((hM' _).2 (by rwa [hpre₁ e h]))
        (he.imp fun t ht => (hpre₂ e h).trans ht)
  · change val Δ ⟨x, hx.1⟩ = _
    simp only [val]
    split_ifs with h
    · rfl
    · have hT : x.2 ∈ T'.obj Δ := (mem_rim.1 hx).2.resolve_right h
      refine (hF'f Δ _ (mem_rim.2 ⟨(pre ⟨x, hx.1⟩ h).2,
        Or.inl ((hpre₂ ⟨x, hx.1⟩ h).symm ▸ hT)⟩)).trans ?_
      exact congrArg (fun z => f.app Δ z)
        (Subtype.ext (Prod.ext (hpre₁ ⟨x, hx.1⟩ h) (hpre₂ ⟨x, hx.1⟩ h)))

end ExtendsFixing

end LanglandsSpectral
