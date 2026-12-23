import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.PrismLifting

/-!
# Left fibrations over invertible edges

In a left fibration over a quasicategory an edge is invertible as soon as its image is, vertices
lift backwards along invertible edges, and homotopies whose components in the base are invertible
lift from the end `1`, relative to any simplicial subset.

## Main results

* `SSet.leftFibrations.isInvertibleEdge_of_map`: left fibrations are conservative.
* `SSet.leftFibrations.exists_edge_to_of_invertible`: backwards lifting of vertices.
* `SSet.leftFibrations.exists_homotopy_lift_one`: backwards lifting of homotopies.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

variable {X B : SSet.{u}} {q : X ⟶ B}

/-- An edge over an edge with a left inverse has a left inverse over it. -/
theorem leftFibrations.exists_left_inverse_over (hq : leftFibrations q) {x y : X _⦋0⦌}
    (e : Edge x y) {g : Edge (q.app _ y) (q.app _ x)}
    (s : Edge.CompStruct (e.map q) g (Edge.id (q.app _ x))) :
    ∃ g' : Edge y x, q.app _ g'.edge = g.edge ∧ Nonempty (Edge.CompStruct e g' (Edge.id x)) := by
  let σ : B _⦋2⦌ := s.simplex
  have hσ₂ : B.δ 2 σ = q.app _ e.edge := s.d₂
  have hσ₀ : B.δ 0 σ = g.edge := s.d₀
  have hσ₁ : B.δ 1 σ = (Edge.id (q.app _ x)).edge := s.d₁
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hq.exists_triangle e.edge (Edge.id x).edge σ
    (by rw [e.src_eq, (Edge.id x).src_eq]) hσ₂ (by
      rw [hσ₁, Edge.id_edge, Edge.id_edge]
      exact (σ_naturality_apply q 0 x).symm)
  refine ⟨Edge.mk (X.δ 0 τ) ?_ ?_, ?_, ⟨Edge.CompStruct.mk τ hτ₂ rfl hτ₁⟩⟩
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) hτ₂).trans e.tgt_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) hτ₁).trans (Edge.id x).tgt_eq)
  · change q.app _ (X.δ 0 τ) = _
    rw [δ_naturality_apply, hτ, hσ₀]

open Truncated in
/-- An edge of a left fibration over a quasicategory is invertible as soon as its image is. -/
theorem leftFibrations.isInvertibleEdge_of_map [Quasicategory B] (hq : leftFibrations q)
    {e : X _⦋1⦌} (h : B.IsInvertibleEdge (q.app _ e)) : X.IsInvertibleEdge e := by
  have := hq.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration q
  obtain ⟨I⟩ := h
  let e' : Edge (X.δ 1 e) (X.δ 0 e) := Edge.mk' e
  let I' : (e'.map q).InvStruct := I.ofEq rfl
  obtain ⟨g, hg, ⟨s⟩⟩ := hq.exists_left_inverse_over e' I'.homInvId
  have hgi : (g.map q).edge = I'.inv.edge := hg
  obtain ⟨f', -, ⟨t⟩⟩ := hq.exists_left_inverse_over g (g := e'.map q)
    (Edge.CompStruct.mk I'.invHomId.simplex (I'.invHomId.d₂.trans hgi.symm) I'.invHomId.d₀
      I'.invHomId.d₁)
  refine (isInvertibleEdge_iff_isIso_homMk e').2 ?_
  have hg' := (isInvertibleEdge_iff_isIso_homMk g).1 (isInvertibleEdge_of_left_right g t s)
  have hs := (HomotopyCategory.homMk_comp_homMk s.toTruncated).trans (HomotopyCategory.homMk_id _)
  rw [(IsIso.eq_inv_of_inv_hom_id hs : HomotopyCategory.homMk e'.toTruncated = inv _)]
  infer_instance

/-- A vertex of a left fibration lifts backwards along an invertible edge of the base. -/
theorem leftFibrations.exists_edge_to_of_invertible (hq : leftFibrations q) (y : X _⦋0⦌)
    (f : B _⦋1⦌) (hf : B.δ 0 f = q.app _ y) (hinv : B.IsInvertibleEdge f) :
    ∃ e : X _⦋1⦌, X.δ 0 e = y ∧ q.app _ e = f := by
  obtain ⟨I⟩ := hinv
  let σ : B _⦋2⦌ := I.invHomId.simplex
  have hσ₂ : B.δ 2 σ = I.inv.edge := I.invHomId.d₂
  have hσ₀ : B.δ 0 σ = f := I.invHomId.d₀
  have hσ₁ : B.δ 1 σ = (Edge.id (B.δ 0 f)).edge := I.invHomId.d₁
  have := hq _ (leftHornInclusions.intro (n := 0) (0 : Fin 2) (by decide))
  have sq : CommSq ((Λ[1, (0 : Fin 2)] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ SSet.const y)
      (Λ[1, (0 : Fin 2)] : (Δ[1] : SSet.{u}).Subcomplex).ι q
      (yonedaEquiv.symm I.inv.edge) := ⟨horn.hom_ext' fun j hj ↦ by
    obtain rfl : j = 1 := by fin_cases j <;> simp_all
    rw [horn.ι_ι_assoc, Category.assoc, const_comp, comp_const, comp_const]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, I.inv.src_eq,
      hf]⟩
  let g := yonedaEquiv sq.lift
  have hg : X.δ 1 g = y := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (0 : Fin 2) 1 (by decide), Category.assoc,
      sq.fac_left, comp_const, comp_const, yonedaEquiv_const]
  have hg' : q.app _ g = I.inv.edge := by
    rw [← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  obtain ⟨τ, -, hτ₁, hτ⟩ := hq.exists_triangle g (Edge.id y).edge σ
    (by rw [hg, (Edge.id y).src_eq]) (hσ₂.trans hg'.symm) (by
      rw [hσ₁, Edge.id_edge, Edge.id_edge, hf]
      exact (σ_naturality_apply q 0 y).symm)
  refine ⟨X.δ 0 τ, ?_, ?_⟩
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) hτ₁).trans (Edge.id y).tgt_eq)
  · rw [δ_naturality_apply, hτ, hσ₀]

/-- The first vertex of a simplex. -/
abbrev firstVertex {Y : SSet.{u}} {m : SimplexCategoryᵒᵖ} (x : Y.obj m) : Y _⦋0⦌ :=
  Y.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x

/-- The constant simplices on a vertex. -/
abbrev constantSimplexAt {Y : SSet.{u}} (m : SimplexCategoryᵒᵖ) (b : Y _⦋0⦌) : Y.obj m :=
  Y.map (SimplexCategory.const m.unop ⦋0⦌ 0).op b

/-- A constant simplex restricts to a constant simplex. -/
theorem map_constantSimplexAt {Y : SSet.{u}} {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (b : Y _⦋0⦌) :
    Y.map θ (constantSimplexAt m b) = constantSimplexAt m' b := by
  rw [constantSimplexAt, constantSimplexAt, ← Functor.map_comp_apply]
  congr 2

/-- The vertex of a constant simplex. -/
theorem firstVertex_constantSimplexAt {Y : SSet.{u}} (m : SimplexCategoryᵒᵖ) (b : Y _⦋0⦌) :
    firstVertex (constantSimplexAt m b) = b := by
  rw [firstVertex, map_constantSimplexAt, constantSimplexAt,
    show (SimplexCategory.const (op ⦋0⦌).unop ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
    Quiver.Hom.unop_inj (Subsingleton.elim _ _), Functor.map_id_apply]

/-- A constant simplex lies in a simplicial subset exactly when its vertex does. -/
theorem constantSimplexAt_mem_iff {Y : SSet.{u}} (A : Y.Subcomplex) (m : SimplexCategoryᵒᵖ)
    (b : Y _⦋0⦌) : constantSimplexAt m b ∈ A.obj m ↔ b ∈ A.obj (op ⦋0⦌) :=
  ⟨fun h => firstVertex_constantSimplexAt m b ▸ A.map _ h, fun h => A.map _ h⟩

/-- A simplicial subset together with all the vertices. -/
def withVertices {Y : SSet.{u}} (A : Y.Subcomplex) : Y.Subcomplex where
  obj m := {x | x ∈ A.obj m ∨ ∃ b, constantSimplexAt m b = x}
  map θ := by
    rintro x (h | ⟨b, rfl⟩)
    · exact Or.inl (A.map θ h)
    · exact Or.inr ⟨b, (map_constantSimplexAt θ b).symm⟩

section extendValue

variable {Y : SSet.{u}} (A : Y.Subcomplex) (g : Δ[1] ⊗ (A : SSet.{u}) ⟶ X)
  (e : Y _⦋0⦌ → X _⦋1⦌)

open Classical in
/-- The value of the extended homotopy. -/
noncomputable def extendValue {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj m) (y : Y.obj m) :
    X.obj m :=
  if h : y ∈ A.obj m then g.app m (t, ⟨y, h⟩)
  else (yonedaEquiv.symm (e (firstVertex y))).app m t

/-- The extended homotopy on the given simplicial subset. -/
theorem extendValue_of_mem {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj m) (y : Y.obj m)
    (h : y ∈ A.obj m) : extendValue A g e t y = g.app m (t, ⟨y, h⟩) := by
  rw [extendValue, dif_pos h]

/-- The extended homotopy on a further vertex. -/
theorem extendValue_constantSimplexAt {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj m)
    (b : Y _⦋0⦌) (hb : b ∉ A.obj (op ⦋0⦌)) :
    extendValue A g e t (constantSimplexAt m b) = (yonedaEquiv.symm (e b)).app m t := by
  rw [extendValue, dif_neg (mt (constantSimplexAt_mem_iff A m b).1 hb), firstVertex_constantSimplexAt]

/-- A homotopy on a simplicial subset and one edge for each further vertex give a homotopy on
the subset with all the vertices. -/
noncomputable def extendVertices : Δ[1] ⊗ (withVertices A : SSet.{u}) ⟶ X where
  app m := ↾fun z => extendValue A g e z.1 z.2.1
  naturality m m' θ := by
    ext ⟨t, ⟨x, hx⟩⟩
    change extendValue A g e ((Δ[1] : SSet.{u}).map θ t) (Y.map θ x) =
      X.map θ (extendValue A g e t x)
    by_cases hA : x ∈ A.obj m
    · rw [extendValue_of_mem A g e _ _ hA, extendValue_of_mem A g e _ _ (A.map θ hA)]
      exact NatTrans.naturality_apply g θ ((t, (⟨x, hA⟩ : (A : SSet.{u}).obj m)) :
        (Δ[1] ⊗ (A : SSet.{u})).obj m)
    · obtain ⟨b, rfl⟩ := hx.resolve_left hA
      have hb := mt (constantSimplexAt_mem_iff A m b).2 hA
      rw [map_constantSimplexAt, extendValue_constantSimplexAt A g e _ _ hb,
        extendValue_constantSimplexAt A g e _ _ hb]
      exact NatTrans.naturality_apply (yonedaEquiv.symm (e b)) θ t

end extendValue

/-- In a left fibration over a quasicategory, a homotopy in the base whose components are
invertible lifts from the end `1`, relative to any simplicial subset. -/
theorem leftFibrations.exists_homotopy_lift_one [Quasicategory B] (hq : leftFibrations q)
    {Y : SSet.{u}} (A : Y.Subcomplex) (H : Δ[1] ⊗ Y ⟶ B) (g : Δ[1] ⊗ (A : SSet.{u}) ⟶ X)
    (w : Y ⟶ X) (hgv : g ≫ q = Δ[1] ◁ A.ι ≫ H)
    (hgw : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (A : SSet.{u})) ≫ g = A.ι ≫ w)
    (hwv : w ≫ q = lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Y) ≫ H)
    (hinv : ∀ b : Y _⦋0⦌, B.IsInvertibleEdge (yonedaEquiv (lift (𝟙 Δ[1]) (const b) ≫ H))) :
    ∃ l : Δ[1] ⊗ Y ⟶ X, Δ[1] ◁ A.ι ≫ l = g ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Y) ≫ l = w ∧ l ≫ q = H := by
  have := hq.innerFibration
  have he : ∀ b : Y _⦋0⦌, ∃ e : X _⦋1⦌, X.δ 0 e = w.app _ b ∧
      q.app _ e = yonedaEquiv (lift (𝟙 Δ[1]) (const b) ≫ H) := fun b =>
    hq.exists_edge_to_of_invertible _ _ (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← NatTrans.comp_app_apply, hwv]
      have h₁ : stdSimplex.δ (0 : Fin 2) =
          (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ (Δ[1] : SSet.{u})) := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_const]
        refine stdSimplex.ext _ _ fun i => ?_
        fin_cases i
        rfl
      rw [h₁, ← Category.assoc, comp_lift, Category.comp_id, comp_const, yonedaEquiv_comp]
      refine congrArg (H.app _) (Prod.ext ?_ ?_)
      · change yonedaEquiv (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) = _
        exact (yonedaEquiv_const _).trans (stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
      · change yonedaEquiv (const b : Δ[0] ⟶ Y) = b
        exact yonedaEquiv_const b) (hinv b)
  choose e he₀ he₁ using he
  let g' := extendVertices A g e
  have hA : ∀ b : Y _⦋0⦌, b ∈ (withVertices A).obj (op ⦋0⦌) := fun b =>
    Or.inr ⟨b, by
      rw [constantSimplexAt, show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
        Quiver.Hom.unop_inj (Subsingleton.elim _ _), Functor.map_id_apply]⟩
  have hgv' : g' ≫ q = Δ[1] ◁ (withVertices A).ι ≫ H := by
    ext m ⟨t, ⟨x, hx⟩⟩
    change q.app m (extendValue A g e t x) = H.app m (t, x)
    by_cases hA : x ∈ A.obj m
    · rw [extendValue_of_mem A g e _ _ hA]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hgv m) ((t, (⟨x, hA⟩ : (A : SSet.{u}).obj m)) :
        (Δ[1] ⊗ (A : SSet.{u})).obj m)
    · obtain ⟨b, rfl⟩ := hx.resolve_left hA
      rw [extendValue_constantSimplexAt A g e _ _ (mt (constantSimplexAt_mem_iff A m b).2 hA),
        ← NatTrans.comp_app_apply, yonedaEquiv_symm_comp, he₁, Equiv.symm_apply_apply]
      rfl
  have hgw' : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (withVertices A : SSet.{u})) ≫ g' =
      (withVertices A).ι ≫ w := by
    ext m ⟨x, hx⟩
    change extendValue A g e
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 1))
      x = w.app m x
    by_cases hA : x ∈ A.obj m
    · rw [extendValue_of_mem A g e _ _ hA]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hgw m) ⟨x, hA⟩
    · obtain ⟨b, rfl⟩ := hx.resolve_left hA
      rw [extendValue_constantSimplexAt A g e _ _ (mt (constantSimplexAt_mem_iff A m b).2 hA),
        NatTrans.naturality_apply, constantSimplexAt, NatTrans.naturality_apply, ← he₀ b]
      refine congrArg (X.map _) ?_
      conv_rhs => rw [← Equiv.apply_symm_apply yonedaEquiv (e b), ← stdSimplex.yonedaEquiv_δ_comp,
        yonedaEquiv_comp]
      refine congrArg ((yonedaEquiv.symm (e b)).app _) (stdSimplex.ext _ _ fun i => ?_)
      fin_cases i
      rfl
  obtain ⟨l, hl, hlw, hlv⟩ := InfinityCat.exists_lift_homotopy_one (withVertices A) hA g' w H hgw'
    hgv' hwv fun n b _ _ => hq.isInvertibleEdge_of_map (by
      rw [← yonedaEquiv_comp, Category.assoc, hgv', lift_whiskerLeft_assoc]
      simp only [const_comp]
      exact hinv _)
  refine ⟨l, ?_, hlw, hlv⟩
  rw [← Subcomplex.homOfLE_ι (show A ≤ withVertices A from fun _ _ => Or.inl),
    MonoidalCategory.whiskerLeft_comp, Category.assoc, hl]
  ext m ⟨t, x⟩
  exact extendValue_of_mem A g e t x.1 x.2

end SSet
