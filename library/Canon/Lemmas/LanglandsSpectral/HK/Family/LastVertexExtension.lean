import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.CoCartesianMarkedFibrewise
import Canon.Lemmas.InfinityCat.LeftStraighten.Deformation
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.Segal.PointsLift
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique

/-!
# Extension over a simplex from the fibre over its last vertex

Let `p : X ⟶ S` be a coCartesian fibration over a quasicategory and `g : B ⊗ Δ[m + 1] ⟶ S`.
Only the edges in the direction of `B` being marked, a marked map on
`(A ⊗ Δ[m + 1]) ∪ (B ⊗ ∂Δ[m + 1])` extends over `g` as soon as marked maps extend stably from `A`
to `B` over the last vertex: it is transported to the last vertex, extended there and carried back
along the transport, whose components over the last vertex are invertible. For a star this also
shows that the edge at the centre is coCartesian when those at the leaves and along the rays are.

## Main results

* `LanglandsSpectral.hasMarkedExtensions_unionProd_boundary_of_last`
* `LanglandsSpectral.isCoCartesianEdge_end_zero`
* `LanglandsSpectral.isCoCartesianEdge_centre`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace LanglandsSpectral

variable {X S B : SSet.{u}}

/-- The vertex `m` of the simplex of dimension `m`. -/
noncomputable abbrev lastPoint (m : ℕ) : (Δ[m] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm (Fin.last m)

/-- The contraction of `B ⊗ Δ[m]` onto the last vertex of the simplex. -/
noncomputable def toLastEnd (B : SSet.{u}) (m : ℕ) : Δ[1] ⊗ (B ⊗ Δ[m]) ⟶ B ⊗ Δ[m] :=
  lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _) ≫ toLastVertex m)

/-- The contraction starts at the identity. -/
theorem lift_zero_toLastEnd (B : SSet.{u}) (m : ℕ) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (B ⊗ Δ[m])) ≫ toLastEnd B m = 𝟙 _ := by
  ext Δ x
  · rfl
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_toLastVertex m) Δ) x.2

/-- The contraction ends at the last vertex. -/
theorem lift_one_toLastEnd (B : SSet.{u}) (m : ℕ) :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (B ⊗ Δ[m])) ≫ toLastEnd B m =
      fst _ _ ≫ lift (𝟙 B) (const (lastPoint m)) := by
  ext Δ x
  · rfl
  · exact SSet.stdSimplex.ext _ _ fun k => by
      change (if (1 : Fin 2) = 0 then stdSimplex.asOrderHom x.2 k else Fin.last m) = Fin.last m
      exact if_neg (by decide)

/-- The component of the contraction at a point over the last vertex is degenerate. -/
theorem toLastEnd_component {m : ℕ} (k : (B ⊗ (Δ[m] : SSet.{u})) _⦋0⦌) (hk : k.2 = lastPoint m) :
    (toLastEnd B m).app _ (stdSimplex.objEquiv.symm (𝟙 _), (B ⊗ (Δ[m] : SSet.{u})).σ 0 k) =
      (B ⊗ (Δ[m] : SSet.{u})).σ 0 k :=
  Prod.ext rfl (toLastVertex_of_mem _ (fun l => by
    change stdSimplex.asOrderHom ((Δ[m] : SSet.{u}).σ 0 k.2) l = _
    rw [hk]
    rfl) _)

/-- The first edge of a triangle is coCartesian if the long one is and the last one is
invertible. -/
theorem isCoCartesianEdge_first [Quasicategory S] {p : X ⟶ S} (hp : InnerFibration p) (t : X _⦋2⦌)
    (h₀ : X.IsInvertibleEdge (X.δ 0 t)) (h₁ : IsCoCartesianEdge p (X.δ 1 t)) :
    IsCoCartesianEdge p (X.δ 2 t) := by
  have := hp
  have : Quasicategory X := quasicategory_of_innerFibration p
  -- the first edge is the long one followed by the inverse of the last one
  let f : Edge (X.δ 1 (X.δ 2 t)) (X.δ 0 (X.δ 2 t)) := Edge.mk' _
  let v : Edge (X.δ 0 (X.δ 2 t)) (X.δ 0 (X.δ 0 t)) := Edge.mk (X.δ 0 t)
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) t).symm rfl
  let d : Edge (X.δ 1 (X.δ 2 t)) (X.δ 0 (X.δ 0 t)) := Edge.mk (X.δ 1 t)
    (δ_comp_δ_self_apply (i := (1 : Fin 2)) t) (δ_comp_δ_self_apply (i := (0 : Fin 2)) t).symm
  obtain ⟨I₀⟩ := h₀
  let I : v.InvStruct := I₀.ofEq rfl
  have := quasicategory₂_truncation (E := X)
  obtain ⟨s'⟩ : Nonempty (Truncated.Edge.CompStruct d.toTruncated I.inv.toTruncated
    f.toTruncated) :=
    Truncated.Quasicategory₂.fill31
      (Edge.CompStruct.mk t rfl rfl rfl : Edge.CompStruct f v d).toTruncated
      I.homInvId.toTruncated (Edge.CompStruct.compId f).toTruncated
  let s := Edge.CompStruct.ofTruncated s'
  exact (congrArg (IsCoCartesianEdge p) s.d₁).mp (IsCoCartesianEdge.long_of_triangle hp s.simplex
    ((congrArg (IsCoCartesianEdge p) s.d₂).mpr h₁) ((congrArg (IsCoCartesianEdge p) s.d₀).mpr
      (isCoCartesianEdge_of_isInvertibleEdge hp I.inv ⟨(Edge.InvStruct.invStructInv I).ofEq rfl⟩)))

/-- For a homotopy with coCartesian component at the source of an edge `e` and invertible
component at its target, the edge at the start over `e` is coCartesian when that at the end is. -/
theorem isCoCartesianEdge_end_zero [Quasicategory S] {p : X ⟶ S} (hp : InnerFibration p)
    {K : SSet.{u}} (l : Δ[1] ⊗ K ⟶ X) (e : K _⦋1⦌)
    (hsrc : IsCoCartesianEdge p
      (l.app _ (stdSimplex.objEquiv.symm (𝟙 _), K.σ 0 (K.δ 1 e))))
    (htgt : X.IsInvertibleEdge
      (l.app _ (stdSimplex.objEquiv.symm (𝟙 _), K.σ 0 (K.δ 0 e))))
    (htop : IsCoCartesianEdge p
      (l.app _ ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 1), e))) :
    IsCoCartesianEdge p (l.app _ ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), e)) := by
  let s₀₁ : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  -- the two triangles of the square
  let t₁ : X _⦋2⦌ := l.app _ ((Δ[1] : SSet.{u}).σ 1 s₀₁, K.σ 0 e)
  let t₂ : X _⦋2⦌ := l.app _ ((Δ[1] : SSet.{u}).σ 0 s₀₁, K.σ 1 e)
  have h₁₂ : X.δ 2 t₁ = l.app _ (s₀₁, K.σ 0 (K.δ 1 e)) := by
    refine (δ_naturality_apply l (2 : Fin 3) _).symm.trans
      (congrArg (fun w => l.app _ w) (Prod.ext ?_ ?_))
    · exact SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl
    · exact δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) e
  have h₁₀ : X.δ 0 t₁ =
      l.app _ ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 1), e) := by
    refine (δ_naturality_apply l (0 : Fin 3) _).symm.trans
      (congrArg (fun w => l.app _ w) (Prod.ext ?_ ?_))
    · exact SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl
    · exact δ_comp_σ_self_apply (i := 0) e
  have h₁₁ : X.δ 1 t₁ = l.app _ (s₀₁, e) := by
    refine (δ_naturality_apply l (1 : Fin 3) _).symm.trans
      (congrArg (fun w => l.app _ w) (Prod.ext ?_ ?_))
    · exact SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl
    · exact δ_comp_σ_succ_apply (i := 0) e
  have h₂₂ : X.δ 2 t₂ =
      l.app _ ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), e) := by
    refine (δ_naturality_apply l (2 : Fin 3) _).symm.trans
      (congrArg (fun w => l.app _ w) (Prod.ext ?_ ?_))
    · exact SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl
    · exact δ_comp_σ_succ_apply (i := 1) e
  have h₂₀ : X.δ 0 t₂ = l.app _ (s₀₁, K.σ 0 (K.δ 0 e)) := by
    refine (δ_naturality_apply l (0 : Fin 3) _).symm.trans
      (congrArg (fun w => l.app _ w) (Prod.ext ?_ ?_))
    · exact SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl
    · exact δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl e
  have h₂₁ : X.δ 1 t₂ = l.app _ (s₀₁, e) := by
    refine (δ_naturality_apply l (1 : Fin 3) _).symm.trans
      (congrArg (fun w => l.app _ w) (Prod.ext ?_ ?_))
    · exact SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl
    · exact δ_comp_σ_self_apply (i := 1) e
  refine (congrArg (IsCoCartesianEdge p) h₂₂).mp (isCoCartesianEdge_first hp t₂ ?_ ?_)
  · rwa [h₂₀]
  · rw [h₂₁, ← h₁₁]
    exact IsCoCartesianEdge.long_of_triangle hp t₁ (by rwa [h₁₂]) (by rwa [h₁₀])

/-- The component of a transported homotopy at a vertex over the last vertex is invertible. -/
theorem isInvertibleEdge_component [Quasicategory S] {p : X ⟶ S} (hp : InnerFibration p) {m : ℕ}
    {g : B ⊗ Δ[m] ⟶ S} {R : SSet.{u}} (ι : R ⟶ B ⊗ Δ[m]) (l : Δ[1] ⊗ R ⟶ X)
    (hl : l ≫ p = Δ[1] ◁ ι ≫ toLastEnd B m ≫ g) (k : R _⦋0⦌)
    (hk : (ι.app _ k).2 = lastPoint m)
    (hc : IsCoCartesianEdge p (l.app _ (stdSimplex.objEquiv.symm (𝟙 _), R.σ 0 k))) :
    X.IsInvertibleEdge (l.app _ (stdSimplex.objEquiv.symm (𝟙 _), R.σ 0 k)) := by
  have hb : p.app _ (l.app _ (stdSimplex.objEquiv.symm (𝟙 _), R.σ 0 k)) =
      S.σ 0 (g.app _ (ι.app _ k)) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hl _) _).trans ?_
    change g.app _ ((toLastEnd B m).app _ (stdSimplex.objEquiv.symm (𝟙 _), ι.app _ (R.σ 0 k))) = _
    rw [σ_naturality_apply ι]
    erw [toLastEnd_component _ hk]
    exact σ_naturality_apply g 0 _
  exact IsCoCartesianEdge.isInvertibleEdge_of_base hp
    (Edge.mk' (l.app _ (stdSimplex.objEquiv.symm (𝟙 _), R.σ 0 k))) hc (by
      rw [Edge.mk'_edge, hb]
      exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩)

/-- **Extension from the fibre over the last vertex.** A marked map on
`(A ⊗ Δ[m + 1]) ∪ (B ⊗ ∂Δ[m + 1])`, the edges of the simplex being unmarked, extends to
`B ⊗ Δ[m + 1]` when marked maps extend stably from `A` to `B` over the last vertex. -/
theorem hasMarkedExtensions_unionProd_boundary_of_last [Quasicategory S] {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) {A : B.Subcomplex} {M : Set (B _⦋1⦌)} {m : ℕ}
    (g : B ⊗ Δ[m + 1] ⟶ S)
    (h : IsStablyExtendable p A M (lift (𝟙 B) (const (lastPoint (m + 1))) ≫ g)) :
    HasMarkedExtensions p (A.unionProd ∂Δ[m + 1])
      (markProd M (∅ : Set ((Δ[m + 1] : SSet.{u}) _⦋1⦌))) g := by
  intro f hf hfM
  have := hp.1
  let N : (B ⊗ (Δ[m + 1] : SSet.{u})).Subcomplex := A.unionProd ∂Δ[m + 1]
  have hvert : ∀ k : (B ⊗ (Δ[m + 1] : SSet.{u})) _⦋0⦌, k ∈ N.obj (op ⦋0⦌) := fun k => by
    refine (Subcomplex.mem_unionProd_iff A _ k).2 (Or.inl ?_)
    rw [show (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) = Set.univ from
      boundary_obj_eq_univ 0 (m + 1) (by omega)]
    trivial
  obtain ⟨l, hlp, hl₀, hlE⟩ := hp.exists_transport_homotopy f (Δ[1] ◁ N.ι ≫ toLastEnd B _ ≫ g)
    (by rw [lift_whiskerLeft_assoc, Category.id_comp, hf]
        conv_rhs => rw [← Category.id_comp g, ← lift_zero_toLastEnd B (m + 1)]
        rfl)
  have hcomp : ∀ k : (N : SSet.{u}) _⦋0⦌, IsCoCartesianEdge p
      (l.app _ (stdSimplex.objEquiv.symm (𝟙 _), (N : SSet.{u}).σ 0 k)) := fun k => by
    have h' := hlE k
    rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const] at h'
    exact h'
  -- the map over the last vertex, and its extension
  obtain ⟨F, hF, hFp, -⟩ := h Δ[m + 1] ∂Δ[m + 1]
    (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l)
    (by
      rw [Category.assoc, hlp, lift_whiskerLeft_assoc, Category.id_comp,
        ← Category.assoc (fst B _), ← lift_one_toLastEnd B (m + 1)]
      rfl)
    (fun e he => by
      have hb : IsCoCartesianEdge p
          (l.app _ ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), e)) := by
        refine (congrArg (IsCoCartesianEdge p) ?_).mp (hfM e he)
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ _) e).symm.trans ?_
        refine congrArg (fun w => l.app _ w) (Prod.ext ?_ rfl)
        exact const_app_one (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) e
      have h' := isCoCartesianEdge_end_one hp.1 l e (fun i => hcomp _) hb
      refine (congrArg (fun w => IsCoCartesianEdge p (l.app _ w)) (Prod.ext ?_ rfl)).mp h'
      exact (const_app_one (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) e).symm)
  -- back along the transport
  obtain ⟨L, hLN, -, hLp⟩ := exists_lift_homotopy_one (p := p) N hvert l F (toLastEnd B _ ≫ g)
    hF.symm hlp
    (by rw [hFp, ← Category.assoc (lift _ _), lift_one_toLastEnd, Category.assoc])
    (fun n b _ hbN => by
      let k : (N : SSet.{u}) _⦋0⦌ :=
        ⟨(B ⊗ Δ[m + 1]).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b, hvert _⟩
      have hk : (N.ι.app _ k).2 = lastPoint (m + 1) := by
        have hb : b.2 ∉ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj _ :=
          fun hb => hbN ((Subcomplex.mem_unionProd_iff A _ b).2 (Or.inl hb))
        obtain ⟨i, hi⟩ : ∃ i, stdSimplex.asOrderHom b.2 i = Fin.last (m + 1) := not_not.1 hb _
        refine stdSimplex.obj₀Equiv.injective (le_antisymm (Fin.le_last _) ?_)
        rw [Equiv.apply_symm_apply]
        exact hi.symm.le.trans ((stdSimplex.asOrderHom b.2).monotone (Fin.le_last i))
      obtain ⟨I⟩ := isInvertibleEdge_component hp.1 N.ι l hlp k hk (hcomp k)
      exact ⟨I.ofEq ((SSet.yonedaEquiv_comp _ l).trans
        (congrArg (fun z => l.app _ z) (yonedaEquiv_lift_id_const k))).symm⟩)
  refine ⟨lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ L, ?_, ?_, fun e he => ?_⟩
  · rw [← hl₀, ← hLN]
    rfl
  · rw [Category.assoc, hLp, ← Category.assoc, lift_zero_toLastEnd, Category.id_comp]
  · have hN : e ∈ N.obj _ := by
      rcases he with ⟨-, t, ht⟩ | he
      · refine (Subcomplex.mem_unionProd_iff A _ e).2 (Or.inl ?_)
        rw [ht]
        refine (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).map _ ?_
        rw [show (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) = Set.univ from
          boundary_obj_eq_univ 0 (m + 1) (by omega)]
        trivial
      · exact absurd he.1 (Set.notMem_empty _)
    refine (congrArg (IsCoCartesianEdge p) ?_).mp (hfM ⟨e, hN⟩ he)
    rw [← hl₀]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hLN _)
      ((lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (N : SSet.{u}))).app _ ⟨e, hN⟩)).symm

/-- The edge at the centre of a family over a star and an edge is coCartesian when the edges at
the leaves and along the rays are, and marked maps extend stably from the leaves over the second
vertex. -/
theorem isCoCartesianEdge_centre [Quasicategory S] {p : X ⟶ S} (hp : IsCoCartesianFibration p)
    {N : ℕ} (g : Star.{u} N ⊗ Δ[1] ⟶ S)
    (h : IsStablyExtendable p (Star.points Star.leaf) Set.univ
      (lift (𝟙 (Star.{u} N)) (const (lastPoint 1)) ≫ g))
    (F : Star.{u} N ⊗ Δ[1] ⟶ X) (hF : F ≫ p = g)
    (hray : ∀ i t, IsCoCartesianEdge p
      (F.app _ ((Star.rayEdge i).edge, (Δ[1] : SSet.{u}).σ 0 t)))
    (hleaf : ∀ i, IsCoCartesianEdge p
      (F.app _ ((Star.{u} N).σ 0 (Star.leaf i), stdSimplex.objEquiv.symm (𝟙 _)))) :
    IsCoCartesianEdge p
      (F.app _ ((Star.{u} N).σ 0 (Star.centre N), stdSimplex.objEquiv.symm (𝟙 _))) := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  let K : SSet.{u} := Star.{u} N ⊗ Δ[1]
  obtain ⟨l, hlp, hl₀, hlE⟩ := hp.exists_transport_homotopy F (toLastEnd _ 1 ≫ g)
    (by rw [← Category.assoc, lift_zero_toLastEnd, Category.id_comp, hF])
  have hcomp : ∀ k : K _⦋0⦌, IsCoCartesianEdge p
      (l.app _ (stdSimplex.objEquiv.symm (𝟙 _), K.σ 0 k)) := fun k => by
    have h' := hlE k
    rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const] at h'
    exact h'
  have hend : ∀ e : K _⦋1⦌, IsCoCartesianEdge p (F.app _ e) → IsCoCartesianEdge p
      ((lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ l).app _ e) := fun e he => by
    have hb : IsCoCartesianEdge p
        (l.app _ ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), e)) := by
      refine (congrArg (IsCoCartesianEdge p) ?_).mp he
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ _) e).symm.trans ?_
      refine congrArg (fun w => l.app _ w) (Prod.ext ?_ rfl)
      exact const_app_one (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) e
    have h' := isCoCartesianEdge_end_one hp.1 l e (fun i => hcomp _) hb
    refine (congrArg (fun w => IsCoCartesianEdge p (l.app _ w)) (Prod.ext ?_ rfl)).mp h'
    exact (const_app_one (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) e).symm
  let w := lift (𝟙 (Star.{u} N)) (const (lastPoint 1)) ≫ g
  let φ := lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ l
  have hφ : φ ≫ p = fst _ _ ≫ w := by
    rw [Category.assoc, hlp, ← Category.assoc, lift_one_toLastEnd, Category.assoc]
  obtain ⟨s, hs⟩ := Star.exists_sections_hom hp.1 φ hφ fun i t => by
    rw [Star.component_alongRay]
    exact hend _ (hray i t)
  -- the edge of sections is invertible, its values at the leaves being so
  have : Quasicategory (Star.sections p w) := quasicategory_coCartesianSections_point p _
  let e : (Star.sections p w) _⦋1⦌ := SSet.yonedaEquiv s
  have hval : ∀ x : (Star.{u} N) _⦋0⦌, ((Star.evalVertex p w x).app _ e).1 =
      φ.app _ ((Star.{u} N).σ 0 x, stdSimplex.objEquiv.symm (𝟙 _)) := fun x => by
    refine (SSet.yonedaEquiv_comp s (Star.evalVertex p w x ≫ (fibre p _).ι)).symm.trans ?_
    rw [Star.comp_evalVertex_ι, hs, SSet.yonedaEquiv_comp]
    exact congrArg (fun z => φ.app _ z)
      (Prod.ext (const_app_one (A := (Δ[1] : SSet.{u})) x _) rfl)
  have hlift := Star.trivialFibrations_evalLeaves_of_isStablyExtendable hp.1 h
  have heq : IsEquivalence (Star.evalLeaves p w) :=
    isEquivalence_of_trivialFibration _ fun n =>
      hlift _ (MorphismProperty.monomorphisms.infer_property _)
  have hinv : InfinityCat.IsInvertibleEdge (Edge.mk' e) := heq.isInvertibleEdge_of_map _
    (isInvertibleEdge_pi _ fun i => by
      refine isInvertibleEdge_of_edge_eq
        (f := Edge.mk' ((Star.evalVertex p w (Star.leaf i)).app _ e)) ?_
        (Straightening.isInvertibleEdge_fibre hp _ ?_)
      · change _ = (Pi.π (fun i => (fibre p (w.app _ (Star.leaf i)) : SSet.{u})) i).app _
          ((Star.evalLeaves p w).app _ e)
        rw [← NatTrans.comp_app_apply, Star.evalLeaves, Pi.lift_π]
        rfl
      · rw [hval]
        exact hend _ (hleaf i))
  have htop : IsCoCartesianEdge p
      (φ.app _ ((Star.{u} N).σ 0 (Star.centre N), stdSimplex.objEquiv.symm (𝟙 _))) := by
    rw [← hval]
    have hc := hinv.map ((Star.evalVertex p w (Star.centre N)) ≫ (fibre p _).ι)
    exact isCoCartesianEdge_of_isInvertibleEdge hp.1 _ ((isInvertibleEdge_iff_edge _).1 hc)
  let c : K _⦋1⦌ := ((Star.{u} N).σ 0 (Star.centre N), stdSimplex.objEquiv.symm (𝟙 _))
  have htgt : X.IsInvertibleEdge (l.app _ (stdSimplex.objEquiv.symm (𝟙 _), K.σ 0 (K.δ 0 c))) :=
    isInvertibleEdge_component hp.1 (𝟙 K) l (by rw [whiskerLeft_id, Category.id_comp, hlp]) _
      (stdSimplex.obj₀Equiv.injective rfl) (hcomp _)
  have hbot := isCoCartesianEdge_end_zero hp.1 l c (hcomp _) htgt ((congrArg
    (fun z => IsCoCartesianEdge p (l.app _ z)) (Prod.ext
      (const_app_one (A := K) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) c) rfl)).mp htop)
  refine (congrArg (IsCoCartesianEdge p) ?_).mp hbot
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ _) c)
  exact congrArg (fun z => l.app _ z)
    (Prod.ext (const_app_one (A := K) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) c).symm rfl)

end LanglandsSpectral
