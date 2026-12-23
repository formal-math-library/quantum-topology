import Canon.Lemmas.InfinityCat.CoCartesianInitialExtension
import Canon.Lemmas.InfinityCat.PrismLifting

/-!
# Extensions from an initial object along coCartesian edges

For an inner fibration `p : X ⟶ S` a homotopy with coCartesian components, given on any simplicial
subset, extends over a homotopy of the base from its start as soon as the edges needed at the
missing vertices have coCartesian lifts; no other lifts are assumed.  With the contraction of a
nerve with an initial object this extends families along the nerve that are prescribed on a
simplicial subset containing the initial object: the relative left Kan extensions from a point
(Lurie, *Higher topos theory*, Proposition 4.3.2.15).

## Main results

* `InfinityCat.exists_homotopy_extension_of_edges`: extension of homotopies along given edges.
* `InfinityCat.exists_homotopy_lifting_edges`: maps to the total space move along given edges.
* `InfinityCat.exists_coCartesian_homotopy_extension`: extension of homotopies.
* `InfinityCat.exists_extension_of_isInitial`: extension of families from an initial object.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S B : SSet.{u}} {p : X ⟶ S}

/-- The first vertex of a simplex. -/
def initialVertexOf {Δ : SimplexCategoryᵒᵖ} (x : B.obj Δ) : B _⦋0⦌ :=
  B.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x

/-- A simplex of the skeleton of dimension `0` is degenerate on its first vertex, so the first
vertex of a face of it is the same. -/
theorem firstVertex_map {Δ Δ' : SimplexCategoryᵒᵖ} (φ : Δ ⟶ Δ') {x : B.obj Δ}
    (h : x = B.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op (initialVertexOf x)) :
    initialVertexOf (B.map φ x) = initialVertexOf x := by
  conv_lhs => rw [h]
  unfold initialVertexOf
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
  rfl

open Classical in
/-- A homotopy with coCartesian components, given on a simplicial subset, extends from the start
over a homotopy of the base, with given coCartesian edges at the other vertices. -/
theorem exists_homotopy_extension_of_edges [InnerFibration p] (A : B.Subcomplex)
    (g : (A : SSet.{u}) ⊗ Δ[1] ⟶ X) (a : B ⟶ X) (v : B ⊗ Δ[1] ⟶ S)
    (hg₀ : ι₀ ≫ g = A.ι ≫ a) (hgv : g ≫ p = A.ι ▷ Δ[1] ≫ v) (hav : a ≫ p = ι₀ ≫ v)
    (hedge : ∀ k : (A : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g)))
    (e : ∀ b : B _⦋0⦌, b ∉ A.obj (op ⦋0⦌) → X _⦋1⦌) (he₀ : ∀ b hb, X.δ 1 (e b hb) = a.app _ b)
    (hep : ∀ b hb, p.app _ (e b hb) = SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ v))
    (hec : ∀ b hb, IsCoCartesianEdge p (e b hb)) :
    ∃ G : B ⊗ Δ[1] ⟶ X, A.ι ▷ Δ[1] ≫ G = g ∧ ι₀ ≫ G = a ∧ G ≫ p = v ∧
      ∀ b hb, SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ G) = e b hb := by
  -- the vertices are added to the subset
  let V : B.Subcomplex :=
    { obj := fun Δ => {x | x ∈ A.obj Δ ∨
        x = B.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op (initialVertexOf x)}
      map := fun {Δ Δ'} φ x hx => by
        rcases hx with hx | hx
        · exact Or.inl (A.map φ hx)
        · refine Or.inr ?_
          change B.map φ x = _
          rw [firstVertex_map φ hx]
          conv_lhs => rw [hx]
          rw [← Functor.map_comp_apply]
          rfl }
  have hAV : A ≤ V := fun _ _ hx => Or.inl hx
  have hV : ∀ b : B _⦋0⦌, b ∈ V.obj (op ⦋0⦌) := fun b => Or.inr (by
    unfold initialVertexOf
    rw [← Functor.map_comp_apply, ← op_comp]
    exact ((congrArg (fun φ => B.map (Quiver.Hom.op φ) b) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
      (Functor.map_id_apply B _ b)).symm)
  have hout : ∀ {Δ : SimplexCategoryᵒᵖ} (x : (V : SSet.{u}).obj Δ), x.1 ∉ A.obj Δ →
      initialVertexOf x.1 ∉ A.obj (op ⦋0⦌) := fun {Δ} x hx h => hx (by
    rw [x.2.resolve_left hx]
    exact A.map _ h)
  have heq : ∀ {b b' : B _⦋0⦌}, b = b' → ∀ hb hb', e b hb = e b' hb' := by
    rintro _ _ rfl _ _
    rfl
  let g' : (V : SSet.{u}) ⊗ Δ[1] ⟶ X :=
    { app := fun Δ => TypeCat.ofHom fun z =>
        if h : z.1.1 ∈ A.obj Δ then g.app Δ (⟨z.1.1, h⟩, z.2)
        else (SSet.yonedaEquiv.symm (e _ (hout z.1 h))).app Δ z.2
      naturality := fun {Δ Δ'} φ => by
        refine ConcreteCategory.hom_ext _ _ fun z => ?_
        by_cases h : z.1.1 ∈ A.obj Δ
        · have h' : B.map φ z.1.1 ∈ A.obj Δ' := A.map φ h
          change dite (B.map φ z.1.1 ∈ A.obj Δ') _ _ = X.map φ (dite _ _ _)
          refine (dif_pos h').trans ((NatTrans.naturality_apply g φ
            ((⟨z.1.1, h⟩, z.2) : ((A : SSet.{u}) ⊗ Δ[1]).obj Δ)).trans ?_)
          rw [dif_pos h]
        · have hv : initialVertexOf (B.map φ z.1.1) = initialVertexOf z.1.1 :=
            firstVertex_map φ (z.1.2.resolve_left h)
          have h' : B.map φ z.1.1 ∉ A.obj Δ' := fun h' =>
            hout z.1 h (hv ▸ A.map _ h')
          change dite (B.map φ z.1.1 ∈ A.obj Δ') _ _ = X.map φ (dite _ _ _)
          refine (dif_neg h').trans (Eq.trans ?_ (congrArg (X.map φ) (dif_neg h).symm))
          rw [← NatTrans.naturality_apply]
          congr 3
          exact congrArg SSet.yonedaEquiv.symm (heq hv _ _) }
  have hg' : (Subcomplex.homOfLE hAV) ▷ Δ[1] ≫ g' = g := by
    ext Δ ⟨x, t⟩
    exact dif_pos x.2
  have hg'₀ : ι₀ ≫ g' = V.ι ≫ a := by
    ext Δ x
    change dite _ _ _ = a.app Δ x.1
    split_ifs with h
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hg₀ Δ) ⟨x.1, h⟩
    · conv_rhs => rw [x.2.resolve_left h, NatTrans.naturality_apply, ← he₀ _ (hout x h),
        ← yonedaEquiv_symm_app_zero, ← NatTrans.naturality_apply]
      rfl
  have hg'v : g' ≫ p = V.ι ▷ Δ[1] ≫ v := by
    ext Δ ⟨x, t⟩
    change p.app Δ (dite _ _ _) = v.app Δ (x.1, t)
    split_ifs with h
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hgv Δ)
        ((⟨x.1, h⟩, t) : ((A : SSet.{u}) ⊗ Δ[1]).obj Δ)
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((SSet.yonedaEquiv_symm_comp _ p).trans (congrArg SSet.yonedaEquiv.symm (hep _ (hout x h))))
          Δ) t).trans ?_
      rw [Equiv.symm_apply_apply]
      exact congrArg (v.app Δ) (Prod.ext (x.2.resolve_left h).symm rfl)
  have hcomp : ∀ (k : (V : SSet.{u}) _⦋0⦌) (h : k.1 ∉ A.obj (op ⦋0⦌)),
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g') = e k.1 h := fun k h => by
    have hk : initialVertexOf k.1 = k.1 :=
      congrArg (fun φ => B.map φ k.1) (congrArg Quiver.Hom.op
        (Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _))) |>.trans
          (Functor.map_id_apply B _ k.1)
    have h' : B.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op k.1 ∉ A.obj (op ⦋1⦌) := fun h' => by
      have := A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op h'
      change B.map _ (B.map _ k.1) ∈ A.obj (op ⦋0⦌) at this
      rw [← Functor.map_comp_apply, ← op_comp] at this
      exact h ((congrArg (fun φ => B.map (Quiver.Hom.op φ) k.1) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
        (Functor.map_id_apply B _ k.1) ▸ this)
    rw [component_eq]
    refine (dif_neg h').trans ?_
    refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _)
    exact congrArg (fun c => SSet.yonedaEquiv (SSet.yonedaEquiv.symm c))
      (heq ((firstVertex_map _ (k.2.resolve_left h)).trans hk) _ _)
  have hedge' : ∀ k : (V : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g')) := fun k => by
    by_cases h : k.1 ∈ A.obj (op ⦋0⦌)
    · refine (congrArg (IsCoCartesianEdge p) (congrArg SSet.yonedaEquiv ?_)).mp (hedge ⟨k.1, h⟩)
      rw [← hg', lift_whiskerRight_assoc]
      rfl
    · exact hcomp k h ▸ hec k.1 h
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_lift_homotopy_zero (p := p) V hV
    (lift (snd _ _) (fst _ _) ≫ g') a (lift (snd _ _) (fst _ _) ≫ v)
    (by rw [comp_lift_assoc, lift_snd, lift_fst]; exact hg'₀)
    (by rw [Category.assoc, hg'v]; rfl)
    (by rw [comp_lift_assoc, lift_snd, lift_fst]; exact hav)
    (fun n b hb _ => by rw [comp_lift_assoc, lift_snd, lift_fst]; exact hedge' _)
  have hG : V.ι ▷ Δ[1] ≫ lift (snd B Δ[1]) (fst B Δ[1]) ≫ l = g' := by
    calc _ = lift (snd _ _) (fst _ _) ≫ Δ[1] ◁ V.ι ≫ l := rfl
      _ = _ := by rw [hl₁, ← Category.assoc, comp_lift, lift_snd, lift_fst, lift_fst_snd,
                    Category.id_comp]
  refine ⟨lift (snd _ _) (fst _ _) ≫ l, ?_, ?_, ?_, fun b hb => ?_⟩
  · rw [← hg', ← hG, ← comp_whiskerRight_assoc]
    rfl
  · rw [comp_lift_assoc, ι₀_snd, ι₀_fst]
    exact hl₂
  · rw [Category.assoc, hl₃, ← Category.assoc, comp_lift, lift_snd, lift_fst, lift_fst_snd,
      Category.id_comp]
  · refine (congrArg SSet.yonedaEquiv ?_).trans (hcomp ⟨b, hV b⟩ hb)
    rw [← hG, lift_whiskerRight_assoc]
    rfl

/-- A map to the total space moves along given coCartesian edges over a homotopy of the base. -/
theorem exists_homotopy_lifting_edges [InnerFibration p] (a : B ⟶ X) (v : B ⊗ Δ[1] ⟶ S)
    (hav : a ≫ p = ι₀ ≫ v) (e : B _⦋0⦌ → X _⦋1⦌) (he₀ : ∀ b, X.δ 1 (e b) = a.app _ b)
    (hep : ∀ b, p.app _ (e b) = SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ v))
    (hec : ∀ b, IsCoCartesianEdge p (e b)) :
    ∃ G : B ⊗ Δ[1] ⟶ X, ι₀ ≫ G = a ∧ G ≫ p = v ∧
      ∀ b, SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ G) = e b := by
  obtain ⟨G, -, h₀, hp, hG⟩ := exists_homotopy_extension_of_edges (⊥ : B.Subcomplex)
    (fst _ _ ≫ Subcomplex.isInitialBot.to X) a v (Subcomplex.isInitialBot.hom_ext _ _)
    (by ext d ⟨x, _⟩; exact x.2.elim) hav (fun k => k.2.elim) (fun b _ => e b) (fun b _ => he₀ b)
    (fun b _ => hep b) fun b _ => hec b
  exact ⟨G, h₀, hp, fun b => hG b id⟩

/-- A homotopy with coCartesian components, given on a simplicial subset, extends from the start
over a homotopy of the base when the edges at the other vertices have coCartesian lifts. -/
theorem exists_coCartesian_homotopy_extension [InnerFibration p] (A : B.Subcomplex)
    (g : (A : SSet.{u}) ⊗ Δ[1] ⟶ X) (a : B ⟶ X) (v : B ⊗ Δ[1] ⟶ S)
    (hg₀ : ι₀ ≫ g = A.ι ≫ a) (hgv : g ≫ p = A.ι ▷ Δ[1] ≫ v) (hav : a ≫ p = ι₀ ≫ v)
    (hedge : ∀ k : (A : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g)))
    (hlift : ∀ b : B _⦋0⦌, b ∉ A.obj (op ⦋0⦌) → ∃ e : X _⦋1⦌, X.δ 1 e = a.app _ b ∧
      p.app _ e = SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ v) ∧ IsCoCartesianEdge p e) :
    ∃ G : B ⊗ Δ[1] ⟶ X, A.ι ▷ Δ[1] ≫ G = g ∧ ι₀ ≫ G = a ∧ G ≫ p = v ∧
      ∀ b : B _⦋0⦌, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ G)) := by
  choose e he₀ hep hec using hlift
  obtain ⟨G, hA, h₀, hp, hG⟩ :=
    exists_homotopy_extension_of_edges A g a v hg₀ hgv hav hedge e he₀ hep hec
  refine ⟨G, hA, h₀, hp, fun b => ?_⟩
  by_cases h : b ∈ A.obj (op ⦋0⦌)
  · refine (congrArg (IsCoCartesianEdge p) (congrArg SSet.yonedaEquiv ?_)).mp (hedge ⟨b, h⟩)
    rw [← hA, lift_whiskerRight_assoc]
    rfl
  · exact hG b h ▸ hec b h

variable {J : Type u} [Category.{0} J] {j₀ : J} {L : SSet.{u}}

/-- The contraction of `N(J) × L` to the initial object, constant in `L`. -/
noncomputable def familyContraction (h₀ : IsInitial j₀) (L : SSet.{u}) :
    (nerve J ⊗ L) ⊗ Δ[1] ⟶ nerve J ⊗ L :=
  lift (fst _ _ ▷ Δ[1] ≫ initialContraction h₀) (fst _ _ ≫ snd _ _)

/-- The inclusion of the initial object. -/
noncomputable abbrev atInitial (j₀ : J) (L : SSet.{u}) : L ⟶ nerve J ⊗ L :=
  lift (SSet.const (nerveEquiv.symm j₀)) (𝟙 L)

theorem ι₀_familyContraction (h₀ : IsInitial j₀) :
    ι₀ ≫ familyContraction h₀ L = snd _ _ ≫ atInitial j₀ L := by
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
  exact Prod.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_initialContraction h₀) Δ) z.1)
    rfl

theorem ι₁_familyContraction (h₀ : IsInitial j₀) : ι₁ ≫ familyContraction h₀ L = 𝟙 _ := by
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
  refine Prod.ext ?_ rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_initialContraction h₀) Δ)
    (z : (nerve J).obj Δ × L.obj Δ).1

/-- The component of the contraction at an object is the arrow from the initial object. -/
theorem component_familyContraction (h₀ : IsInitial j₀) (j : J) (l : L _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const ((nerveEquiv.symm j, l) : (nerve J ⊗ L) _⦋0⦌)) (𝟙 Δ[1]) ≫
      familyContraction h₀ L) =
      (((nerve.edgeMk (h₀.to j)).edge, L.σ 0 l) : (nerve J ⊗ L) _⦋1⦌) := by
  refine (component_eq_app_σ _ _).trans (Prod.ext ?_ rfl)
  exact ((component_nerveHomotopy ({ app := h₀.to, naturality := fun _ _ _ => h₀.hom_ext _ _ } :
    (Functor.const J).obj j₀ ⟶ 𝟭 J) j).symm.trans (component_eq_app_σ _ _)).symm

/-- A family over a nerve with an initial object that is given on a simplicial subset, joined to
its values at the initial object by coCartesian edges there, extends to all objects when the
missing edges have coCartesian lifts, again with coCartesian edges from the initial values. -/
theorem exists_extension_of_isInitial [InnerFibration p] (h₀ : IsInitial j₀)
    (A : (nerve J ⊗ L).Subcomplex) (f : nerve J ⊗ L ⟶ S) (x : L ⟶ X)
    (u : (A : SSet.{u}) ⟶ X) (g : (A : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hx : x ≫ p = atInitial j₀ L ≫ f) (hgp : g ≫ p = A.ι ▷ Δ[1] ≫ familyContraction h₀ L ≫ f)
    (hg₀ : ι₀ ≫ g = A.ι ≫ snd _ _ ≫ x) (hg₁ : ι₁ ≫ g = u)
    (hedge : ∀ k : (A : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g)))
    (hlift : ∀ (j : J) (l : L _⦋0⦌), (nerveEquiv.symm j, l) ∉ A.obj (op ⦋0⦌) →
      ∃ e : X _⦋1⦌, X.δ 1 e = x.app _ l ∧
        p.app _ e = f.app _ (((nerve.edgeMk (h₀.to j)).edge, L.σ 0 l) : (nerve J ⊗ L) _⦋1⦌) ∧
          IsCoCartesianEdge p e) :
    ∃ (w : nerve J ⊗ L ⟶ X) (G : (nerve J ⊗ L) ⊗ Δ[1] ⟶ X),
      A.ι ≫ w = u ∧ w ≫ p = f ∧ A.ι ▷ Δ[1] ≫ G = g ∧ G ≫ p = familyContraction h₀ L ≫ f ∧
      ι₀ ≫ G = snd _ _ ≫ x ∧ ι₁ ≫ G = w ∧
      ∀ z : (nerve J ⊗ L) _⦋0⦌,
        IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ G)) := by
  obtain ⟨G, hG₁, hG₂, hG₃, hG₄⟩ := exists_coCartesian_homotopy_extension A g
    (snd _ _ ≫ x) (familyContraction h₀ L ≫ f) hg₀ hgp
    (by rw [Category.assoc, hx, ← Category.assoc ι₀, ι₀_familyContraction, Category.assoc])
    hedge fun z hz => by
      obtain ⟨a, l⟩ := z
      obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective a
      obtain ⟨e, he₀, hep, he⟩ := hlift j l hz
      refine ⟨e, he₀, hep.trans ?_, he⟩
      rw [← Category.assoc, SSet.yonedaEquiv_comp, component_familyContraction]
  refine ⟨ι₁ ≫ G, G, ?_, ?_, hG₁, hG₃, hG₂, rfl, hG₄⟩
  · rw [← hg₁, ← hG₁, ι₁_comp_assoc]
  · rw [Category.assoc, hG₃, ← Category.assoc, ι₁_familyContraction, Category.id_comp]

end InfinityCat
